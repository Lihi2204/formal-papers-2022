module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Hendrik Lorenz, Florian Wörz, "Towards
   an Understanding of Long-Tailed Runtimes of SLS Algorithms", arXiv:2210.13159 (v1),
   https://arxiv.org/abs/2210.13159. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.Literal
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import Mathlib.Data.Finset.Prod

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# Boolean CNF Logic, Width-Bounded Resolution, and Generating Models

Foundational Boolean CNF logic, width-$w$ restricted resolution, and unsatisfied-clause partitions
under standard Lean axioms, reusing `BooleanFunction.Literal`,
`BooleanFunction.Term.HasDistinctVars`, `BooleanFunction.evalClause`, `BooleanFunction.boolConj`,
and `BooleanFunction.flipCoord`.

## Main declarations

- `Clause`, `CNFFormula`, `IsProperClause`, `IsProperCNF`, `clauseVars`, `formulaVars`,
  `clauseWidth`, `IsKCNF`, `PartialAssign`, `partialDom`, `IsCompletePartial`, `partialRestrict`.
- `evalCNF`, `SatisfiableCNF`, `EntailsClause`, `EntailsSet`, `LogicallyEquivCNF`, `flipVar`.
- `IsResolventOn`, `IsResolvent`, `resStep`, `resIter`, `resClosureSet`, `resClosure`.
- `unsatClauses`, `unsatClausesWithVar`, `unsatClausesWithoutVar`,
  `exampleBaseFormula_nonvacuity`.

## Source correspondence

`main.tex`: `\label{sec:NotationsBooleanLogic}`,
`\label{def:width-w-res}`, `\label{algo:main}`, `\label{algo:res}`,
`\label{algo:generating_model}`, `\label{def:UNSAT}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_13159

open BooleanFunction

section BasicLogic

/-- A disjunctive Boolean clause on $n$ variables, modeled as a finite set of literals. -/
abbrev Clause (n : ℕ) : Type := Finset (Literal n)
/-- A CNF Boolean formula on $n$ variables, modeled as a finite set of clauses. -/
abbrev CNFFormula (n : ℕ) : Type := Finset (Clause n)
/-- A partial Boolean assignment on $n$ variables mapping selected indices to truth values. -/
abbrev PartialAssign (n : ℕ) : Type := Fin n → Option Bool

variable {n : ℕ}

/-- A clause is proper when its literals have pairwise distinct variables (no tautologies). -/
def IsProperClause (C : Clause n) : Prop := Term.HasDistinctVars C
lemma isProperClause_def (C : Clause n) :
    IsProperClause C = Term.HasDistinctVars C := by rw [IsProperClause]
@[simp, grind =] lemma isProperClause_iff (C : Clause n) :
    IsProperClause C ↔ Term.HasDistinctVars C := by rw [isProperClause_def]
/-- Decidability of `IsProperClause` on finite clauses. -/
instance instDecidablePredIsProperClause : DecidablePred (@IsProperClause n) :=
  fun C ↦ decidable_of_iff (Term.HasDistinctVars C) (isProperClause_iff C).symm

/-- A CNF formula is proper when every clause in it has pairwise distinct variables. -/
def IsProperCNF (F : CNFFormula n) : Prop := ∀ C ∈ F, Term.HasDistinctVars C
lemma isProperCNF_def (F : CNFFormula n) :
    IsProperCNF F = ∀ C ∈ F, Term.HasDistinctVars C := by rw [IsProperCNF]
@[simp, grind =] lemma isProperCNF_iff (F : CNFFormula n) :
    IsProperCNF F ↔ ∀ C ∈ F, Term.HasDistinctVars C := by rw [isProperCNF_def]
/-- Decidability of `IsProperCNF` on finite CNF formulas. -/
instance instDecidablePredIsProperCNF : DecidablePred (@IsProperCNF n) :=
  fun F ↦ decidable_of_iff (∀ C ∈ F, Term.HasDistinctVars C) (isProperCNF_iff F).symm

/-- The set of variables occurring in a clause $C$. -/
def clauseVars (C : Clause n) : Finset (Fin n) := C.image Literal.var
lemma clauseVars_def (C : Clause n) : clauseVars C = C.image Literal.var := by rw [clauseVars]
@[simp, grind =] lemma mem_clauseVars_iff {C : Clause n} {x : Fin n} :
    x ∈ clauseVars C ↔ ∃ l ∈ C, l.var = x := by rw [clauseVars_def, Finset.mem_image]

/-- The set of variables occurring in any clause of a CNF formula $F$. -/
def formulaVars (F : CNFFormula n) : Finset (Fin n) := F.biUnion clauseVars
lemma formulaVars_def (F : CNFFormula n) :
    formulaVars F = F.biUnion clauseVars := by rw [formulaVars]
@[simp, grind =] lemma mem_formulaVars_iff {F : CNFFormula n} {x : Fin n} :
    x ∈ formulaVars F ↔ ∃ C ∈ F, x ∈ clauseVars C := by
  rw [formulaVars_def, Finset.mem_biUnion]

/-- The width of a clause $C$, defined as the number of distinct variables appearing in $C$. -/
def clauseWidth (C : Clause n) : ℕ := (clauseVars C).card
lemma clauseWidth_def (C : Clause n) : clauseWidth C = (clauseVars C).card := by rw [clauseWidth]
/-- On a distinct-variable clause, `clauseWidth C` equals `C.card`. -/
lemma clauseWidth_eq_card_of_hasDistinctVars {C : Clause n} (hD : Term.HasDistinctVars C) :
    clauseWidth C = C.card := by
  rw [clauseWidth_def, clauseVars_def, (Term.hasDistinctVars_iff_card_image_var C).mp hD]

/-- A CNF formula $F$ is a $k$-CNF when it is proper and every clause has width at most $k$. -/
def IsKCNF (k : ℕ) (F : CNFFormula n) : Prop := IsProperCNF F ∧ ∀ C ∈ F, clauseWidth C ≤ k
lemma isKCNF_def (k : ℕ) (F : CNFFormula n) :
    IsKCNF k F = (IsProperCNF F ∧ ∀ C ∈ F, clauseWidth C ≤ k) := by rw [IsKCNF]
@[simp, grind =] lemma isKCNF_iff (k : ℕ) (F : CNFFormula n) :
    IsKCNF k F ↔ IsProperCNF F ∧ ∀ C ∈ F, clauseWidth C ≤ k := by rw [isKCNF_def]
/-- Decidability of `IsKCNF` on finite CNF formulas. -/
instance instDecidableIsKCNF (k : ℕ) (F : CNFFormula n) : Decidable (IsKCNF k F) :=
  decidable_of_iff (IsProperCNF F ∧ ∀ C ∈ F, clauseWidth C ≤ k) (isKCNF_iff k F).symm

/-- The domain of variables assigned by a partial assignment $\alpha$. -/
def partialDom (α : PartialAssign n) : Finset (Fin n) := Finset.univ.filter fun x ↦ (α x).isSome
lemma partialDom_def (α : PartialAssign n) :
    partialDom α = Finset.univ.filter fun x ↦ (α x).isSome := by rw [partialDom]
@[simp, grind =] lemma mem_partialDom_iff {α : PartialAssign n} {x : Fin n} :
    x ∈ partialDom α ↔ (α x).isSome = true := by simp [partialDom_def]

/-- A partial assignment $\alpha$ is complete for $F$ when its domain equals `formulaVars F`. -/
def IsCompletePartial (F : CNFFormula n) (α : PartialAssign n) : Prop :=
  partialDom α = formulaVars F
lemma isCompletePartial_def (F : CNFFormula n) (α : PartialAssign n) :
    IsCompletePartial F α = (partialDom α = formulaVars F) := by rw [IsCompletePartial]
@[simp, grind =] lemma isCompletePartial_iff (F : CNFFormula n) (α : PartialAssign n) :
    IsCompletePartial F α ↔ partialDom α = formulaVars F := by rw [isCompletePartial_def]

/-- Restricts a total Boolean assignment $\alpha$ to the variables occurring in $F$. -/
def partialRestrict (F : CNFFormula n) (α : Fin n → Bool) : PartialAssign n :=
  fun x ↦ if x ∈ formulaVars F then some (α x) else none
lemma partialRestrict_def (F : CNFFormula n) (α : Fin n → Bool) :
    partialRestrict F α = fun x ↦ if x ∈ formulaVars F then some (α x) else none := by
  ext x; rw [partialRestrict]
@[simp, grind =] lemma partialRestrict_apply (F : CNFFormula n) (α : Fin n → Bool) (x : Fin n) :
    partialRestrict F α x = if x ∈ formulaVars F then some (α x) else none := by
  rw [partialRestrict_def]
/-- Restricting a total Boolean assignment to `formulaVars F` gives a complete assignment. -/
lemma isCompletePartial_partialRestrict (F : CNFFormula n) (α : Fin n → Bool) :
    IsCompletePartial F (partialRestrict F α) := by
  rw [isCompletePartial_iff]; ext x; by_cases hx : x ∈ formulaVars F <;> simp [hx]

/-- Evaluates a CNF formula $F$ at $\alpha : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def evalCNF (F : CNFFormula n) (α : Fin n → Bool) : Bool :=
  decide (∀ C ∈ F, evalClause C α = true)
lemma evalCNF_def (F : CNFFormula n) :
    evalCNF F = fun α ↦ decide (∀ C ∈ F, evalClause C α = true) := by ext α; rw [evalCNF]
lemma evalCNF_apply (F : CNFFormula n) (α : Fin n → Bool) :
    evalCNF F α = decide (∀ C ∈ F, evalClause C α = true) := by rw [evalCNF_def]
/-- Bridge connecting `evalCNF` to `BooleanFunction.boolConj`. -/
lemma evalCNF_eq_boolConj (F : CNFFormula n) : evalCNF F = boolConj (F.image evalClause) := by
  ext α; simp [evalCNF_apply, boolConj_apply]
@[simp, grind =] lemma evalCNF_eq_true_iff {F : CNFFormula n} {α : Fin n → Bool} :
    evalCNF F α = true ↔ ∀ C ∈ F, evalClause C α = true := by
  rw [evalCNF_apply, decide_eq_true_iff]
@[simp, grind =] lemma evalCNF_eq_false_iff {F : CNFFormula n} {α : Fin n → Bool} :
    evalCNF F α = false ↔ ∃ C ∈ F, evalClause C α = false := by simp [evalCNF_apply]
@[simp] lemma evalCNF_empty : evalCNF (∅ : CNFFormula n) = fun _ ↦ true := by ext α; simp
@[simp] lemma evalCNF_singleton (C : Clause n) : evalCNF ({C} : CNFFormula n) = evalClause C := by
  ext α; exact Bool.eq_iff_iff.mpr (by simp)
lemma evalCNF_union (F G : CNFFormula n) (α : Fin n → Bool) :
    evalCNF (F ∪ G) α = (evalCNF F α && evalCNF G α) :=
  Bool.eq_iff_iff.mpr (by simp [or_imp, forall_and])

/-- A CNF formula $F$ is satisfiable when some assignment satisfies all of its clauses. -/
def SatisfiableCNF (F : CNFFormula n) : Prop := ∃ α : Fin n → Bool, evalCNF F α = true
lemma satisfiableCNF_def (F : CNFFormula n) :
    SatisfiableCNF F = ∃ α : Fin n → Bool, evalCNF F α = true := by rw [SatisfiableCNF]
@[simp, grind =] lemma satisfiableCNF_iff (F : CNFFormula n) :
    SatisfiableCNF F ↔ ∃ α : Fin n → Bool, evalCNF F α = true := by rw [satisfiableCNF_def]

/-- A formula $F$ semantically entails a clause $C$. -/
def EntailsClause (F : CNFFormula n) (C : Clause n) : Prop :=
  ∀ α : Fin n → Bool, evalCNF F α = true → evalClause C α = true
lemma entailsClause_def (F : CNFFormula n) (C : Clause n) :
    EntailsClause F C = ∀ α : Fin n → Bool, evalCNF F α = true → evalClause C α = true := by
  rw [EntailsClause]
@[simp, grind =] lemma entailsClause_iff (F : CNFFormula n) (C : Clause n) :
    EntailsClause F C ↔ ∀ α : Fin n → Bool, evalCNF F α = true → evalClause C α = true := by
  rw [entailsClause_def]
lemma entailsClause_of_mem {F : CNFFormula n} {C : Clause n} (hC : C ∈ F) : EntailsClause F C :=
  (entailsClause_iff F C).mpr fun _ hα ↦ evalCNF_eq_true_iff.mp hα C hC

/-- A formula $F$ entails a set of clauses $L$ when it entails every clause in $L$. -/
def EntailsSet (F L : CNFFormula n) : Prop := ∀ C ∈ L, EntailsClause F C
lemma entailsSet_def (F L : CNFFormula n) :
    EntailsSet F L = ∀ C ∈ L, EntailsClause F C := by rw [EntailsSet]
@[simp, grind =] lemma entailsSet_iff (F L : CNFFormula n) :
    EntailsSet F L ↔ ∀ C ∈ L, EntailsClause F C := by rw [entailsSet_def]
lemma entailsSet_subset {F L₁ L₂ : CNFFormula n} (h : EntailsSet F L₂) (hsub : L₁ ⊆ L₂) :
    EntailsSet F L₁ := (entailsSet_iff F L₁).mpr fun C hC ↦ (entailsSet_iff F L₂).mp h C (hsub hC)

/-- Two CNF formulas $F$ and $G$ are logically equivalent when they agree on every assignment. -/
def LogicallyEquivCNF (F G : CNFFormula n) : Prop :=
  ∀ α : Fin n → Bool, evalCNF F α = evalCNF G α
lemma logicallyEquivCNF_def (F G : CNFFormula n) :
    LogicallyEquivCNF F G = ∀ α : Fin n → Bool, evalCNF F α = evalCNF G α := by
  rw [LogicallyEquivCNF]
@[simp, grind =] lemma logicallyEquivCNF_iff (F G : CNFFormula n) :
    LogicallyEquivCNF F G ↔ ∀ α : Fin n → Bool, evalCNF F α = evalCNF G α := by
  rw [logicallyEquivCNF_def]
/-- Adding an entailed set $L$ to $F$ yields a formula logically equivalent to $F$. -/
lemma logicallyEquivCNF_union_of_entailsSet {F L : CNFFormula n} (h : EntailsSet F L) :
    LogicallyEquivCNF F (F ∪ L) := by
  rw [logicallyEquivCNF_iff]; intro α; apply Bool.eq_iff_iff.mpr
  rw [evalCNF_union, Bool.and_eq_true]
  refine ⟨fun hF ↦ ⟨hF, evalCNF_eq_true_iff.mpr fun C hC ↦ ?_⟩, fun ⟨hF, _⟩ ↦ hF⟩
  exact (entailsClause_iff F C).mp ((entailsSet_iff F L).mp h C hC) α hF

/-- Flips variable $x$ of a complete assignment $\alpha$, reusing `BooleanFunction.flipCoord`. -/
def flipVar (α : Fin n → Bool) (x : Fin n) : Fin n → Bool := flipCoord x α
lemma flipVar_def (α : Fin n → Bool) (x : Fin n) :
    flipVar α x = Function.update α x (!(α x)) := by rw [flipVar, flipCoord_def]
lemma flipVar_eq_flipCoord (α : Fin n → Bool) (x : Fin n) :
    flipVar α x = flipCoord x α := by rw [flipVar]
lemma flipVar_apply (α : Fin n → Bool) (x y : Fin n) :
    flipVar α x y = if y = x then !(α x) else α y := by rw [flipVar_eq_flipCoord, flipCoord_apply]
@[simp, grind =] lemma flipVar_self (α : Fin n → Bool) (x : Fin n) :
    flipVar α x x = !(α x) := by rw [flipVar_eq_flipCoord, flipCoord_same]
@[simp, grind =] lemma flipVar_of_ne (α : Fin n → Bool) {x y : Fin n} (h : y ≠ x) :
    flipVar α x y = α y := by rw [flipVar_eq_flipCoord, flipCoord_of_ne α h]
@[simp, grind =] lemma flipVar_flipVar (α : Fin n → Bool) (x : Fin n) :
    flipVar (flipVar α x) x = α := by
  rw [flipVar_eq_flipCoord, flipVar_eq_flipCoord, flipCoord_flipCoord]
lemma flipVar_ne_self (α : Fin n → Bool) (x : Fin n) : flipVar α x ≠ α := by
  intro h; have hx := congrFun h x; rw [flipVar_self] at hx; cases hb : α x <;> simp [hb] at hx
lemma flipVar_injective (x : Fin n) :
    Function.Injective (fun α : Fin n → Bool ↦ flipVar α x) := fun α₁ α₂ h ↦ by
  simpa using congrArg (fun γ ↦ flipVar γ x) h
lemma eq_of_flipVar_eq {α : Fin n → Bool} {x y : Fin n} (h : flipVar α x = flipVar α y) :
    x = y := by
  by_contra hxy; have hx := congrFun h x; rw [flipVar_self, flipVar_of_ne α hxy] at hx
  cases hb : α x <;> simp [hb] at hx
/-- Characterization of `β = flipVar α x` in terms of coordinate values. -/
lemma eq_flipVar_iff {α β : Fin n → Bool} {x : Fin n} :
    β = flipVar α x ↔ β x = !(α x) ∧ ∀ y, y ≠ x → β y = α y := by
  refine ⟨?_, fun ⟨hx, hne⟩ ↦ ?_⟩
  · rintro rfl; exact ⟨flipVar_self α x, fun y hy ↦ flipVar_of_ne α hy⟩
  · ext y; by_cases hy : y = x
    · subst hy; rw [hx, flipVar_self]
    · rw [hne y hy, flipVar_of_ne α hy]
lemma evalClause_flipVar_of_notMem {D : Clause n} {x : Fin n} (hx : x ∉ clauseVars D)
    (α : Fin n → Bool) : evalClause D (flipVar α x) = evalClause D α := by
  have hlne : ∀ l ∈ D, l.eval (flipVar α x) = l.eval α := fun l hl ↦ by
    have hlx : l.var ≠ x := fun heq ↦ hx (mem_clauseVars_iff.mpr ⟨l, hl, heq⟩)
    rw [Literal.eval_def, Literal.eval_def, flipVar_of_ne α hlx]
  apply Bool.eq_iff_iff.mpr; simp only [evalClause_eq_true_iff]; constructor
  · rintro ⟨l, hl, hval⟩; exact ⟨l, hl, (hlne l hl).symm.trans hval⟩
  · rintro ⟨l, hl, hval⟩; exact ⟨l, hl, (hlne l hl).trans hval⟩

end BasicLogic

section Resolution

variable {n : ℕ}

/-- Clause $R$ is the resolvent of $B$ and $C$ on pivot $x$. -/
def IsResolventOn (x : Fin n) (B C R : Clause n) : Prop :=
  Literal.mk x true ∈ B ∧ Literal.mk x false ∈ C ∧ Term.HasDistinctVars R ∧
    R = B.erase (Literal.mk x true) ∪ C.erase (Literal.mk x false)
lemma isResolventOn_def (x : Fin n) (B C R : Clause n) :
    IsResolventOn x B C R =
      (Literal.mk x true ∈ B ∧ Literal.mk x false ∈ C ∧ Term.HasDistinctVars R ∧
        R = B.erase (Literal.mk x true) ∪ C.erase (Literal.mk x false)) := by
  rw [IsResolventOn]
@[simp, grind =] lemma isResolventOn_iff (x : Fin n) (B C R : Clause n) :
    IsResolventOn x B C R ↔
      Literal.mk x true ∈ B ∧ Literal.mk x false ∈ C ∧ Term.HasDistinctVars R ∧
        R = B.erase (Literal.mk x true) ∪ C.erase (Literal.mk x false) := by
  rw [isResolventOn_def]

/-- Clause $R$ is a resolvent of clauses $B$ and $C$ if it is their resolvent on some pivot. -/
def IsResolvent (B C R : Clause n) : Prop := ∃ x : Fin n, IsResolventOn x B C R
lemma isResolvent_def (B C R : Clause n) :
    IsResolvent B C R = ∃ x : Fin n, IsResolventOn x B C R := by rw [IsResolvent]
@[simp, grind =] lemma isResolvent_iff (B C R : Clause n) :
    IsResolvent B C R ↔ ∃ x : Fin n, IsResolventOn x B C R := by rw [isResolvent_def]
lemma IsResolvent.hasDistinctVars {B C R : Clause n} (h : IsResolvent B C R) :
    Term.HasDistinctVars R := by
  rcases (isResolvent_iff B C R).mp h with ⟨x, hx⟩
  exact (isResolventOn_iff x B C R).mp hx |>.2.2.1

/-- Soundness of the resolution rule: any assignment satisfying $B$ and $C$ satisfies $R$. -/
lemma entailsClause_of_isResolvent {B C R : Clause n} {α : Fin n → Bool}
    (hB : evalClause B α = true) (hC : evalClause C α = true) (hR : IsResolvent B C R) :
    evalClause R α = true := by
  rcases (isResolvent_iff B C R).mp hR with ⟨x, hx⟩
  rcases (isResolventOn_iff x B C R).mp hx with ⟨_, _, _, rfl⟩
  rw [evalClause_eq_true_iff] at hB hC ⊢
  cases hα : α x
  · rcases hB with ⟨l, hlB, hlval⟩
    refine ⟨l, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hlB⟩), hlval⟩
    intro heq; subst heq; simp [hα] at hlval
  · rcases hC with ⟨l, hlC, hlval⟩
    refine ⟨l, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hlC⟩), hlval⟩
    intro heq; subst heq; simp [hα] at hlval

/-- Width-$w$ restricted resolution step $\mathrm{Res}_w(F)$. -/
def resStep (w : ℕ) (F : CNFFormula n) : CNFFormula n :=
  F ∪ (((F ×ˢ F).biUnion fun p ↦
    ((Finset.univ : Finset (Fin n)).filter
      fun x ↦ Literal.mk x true ∈ p.1 ∧ Literal.mk x false ∈ p.2).image
        fun x ↦ p.1.erase (Literal.mk x true) ∪ p.2.erase (Literal.mk x false)).filter
      fun R ↦ Term.HasDistinctVars R ∧ R.card ≤ w)
lemma resStep_def (w : ℕ) (F : CNFFormula n) :
    resStep w F = F ∪ (((F ×ˢ F).biUnion fun p ↦
      ((Finset.univ : Finset (Fin n)).filter
        fun x ↦ Literal.mk x true ∈ p.1 ∧ Literal.mk x false ∈ p.2).image
          fun x ↦ p.1.erase (Literal.mk x true) ∪ p.2.erase (Literal.mk x false)).filter
        fun R ↦ Term.HasDistinctVars R ∧ R.card ≤ w) := by rw [resStep]
@[simp, grind =] lemma mem_resStep_iff {w : ℕ} {F : CNFFormula n} {R : Clause n} :
    R ∈ resStep w F ↔ R ∈ F ∨ ((∃ B ∈ F, ∃ C ∈ F, IsResolvent B C R) ∧ R.card ≤ w) := by
  rw [resStep_def]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, isResolvent_iff, isResolventOn_iff]
  refine ⟨?_, ?_⟩
  · rintro (hRF | ⟨⟨B, C, ⟨hB, hC⟩, x, ⟨hxB, hxC⟩, rfl⟩, hD, hcard⟩)
    · exact Or.inl hRF
    · exact Or.inr ⟨⟨B, hB, C, hC, x, hxB, hxC, hD, rfl⟩, hcard⟩
  · rintro (hRF | ⟨⟨B, hB, C, hC, x, hxB, hxC, hD, hEq⟩, hcard⟩)
    · exact Or.inl hRF
    · exact Or.inr ⟨⟨B, C, ⟨hB, hC⟩, x, ⟨hxB, hxC⟩, hEq.symm⟩, hD, hcard⟩
lemma subset_resStep (w : ℕ) (F : CNFFormula n) : F ⊆ resStep w F :=
  fun _ hC ↦ mem_resStep_iff.mpr (Or.inl hC)
lemma isProperCNF_resStep (w : ℕ) {F : CNFFormula n} (hF : IsProperCNF F) :
    IsProperCNF (resStep w F) := by
  rw [isProperCNF_iff] at hF ⊢; intro R hR
  rcases mem_resStep_iff.mp hR with hRF | ⟨⟨_, _, _, _, hres⟩, _⟩
  · exact hF R hRF
  · exact hres.hasDistinctVars
lemma entailsSet_resStep (w : ℕ) (F : CNFFormula n) : EntailsSet F (resStep w F) := by
  rw [entailsSet_iff]; intro R hR; rw [entailsClause_iff]; intro α hα
  rcases mem_resStep_iff.mp hR with hRF | ⟨⟨B, hB, C, hC, hres⟩, _⟩
  · exact evalCNF_eq_true_iff.mp hα R hRF
  · exact entailsClause_of_isResolvent
      (evalCNF_eq_true_iff.mp hα B hB) (evalCNF_eq_true_iff.mp hα C hC) hres

/-- $k$-fold iteration of width-$w$ restricted resolution $\mathrm{Res}_w^k(F)$. -/
def resIter (w : ℕ) : ℕ → CNFFormula n → CNFFormula n
  | 0, F => F
  | k + 1, F => resStep w (resIter w k F)
@[simp, grind =] lemma resIter_zero (w : ℕ) (F : CNFFormula n) :
    resIter w 0 F = F := by rw [resIter]
@[simp, grind =] lemma resIter_succ (w k : ℕ) (F : CNFFormula n) :
    resIter w (k + 1) F = resStep w (resIter w k F) := by rw [resIter]
/-- `resIter w k F` is monotone in the step count $k$. -/
lemma resIter_mono (w : ℕ) {j k : ℕ} (hjk : j ≤ k) (F : CNFFormula n) :
    resIter w j F ⊆ resIter w k F := by
  induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (subset_resStep w (resIter w k F))
/-- `resIter w k` preserves `IsProperCNF`. -/
lemma isProperCNF_resIter (w k : ℕ) {F : CNFFormula n} (hF : IsProperCNF F) :
    IsProperCNF (resIter w k F) := by
  induction k with | zero => exact hF | succ k ih => exact isProperCNF_resStep w ih
/-- Every clause in `resIter w k F` is entailed by $F$. -/
lemma entailsSet_resIter (w k : ℕ) (F : CNFFormula n) : EntailsSet F (resIter w k F) := by
  induction k with
  | zero => exact (entailsSet_iff F F).mpr fun _ hC ↦ entailsClause_of_mem hC
  | succ k ih =>
    rw [entailsSet_iff] at ih ⊢; intro R hR; rw [entailsClause_iff]; intro α hα
    refine (entailsClause_iff _ R).mp
      ((entailsSet_iff _ _).mp (entailsSet_resStep w (resIter w k F)) R hR) α ?_
    exact evalCNF_eq_true_iff.mpr fun C hC ↦ (entailsClause_iff F C).mp (ih C hC) α hα

/-- Set-theoretic width-$w$ resolution closure $\bigcup_{k \ge 0} \mathrm{Res}_w^k(F)$. -/
def resClosureSet (w : ℕ) (F : CNFFormula n) : Set (Clause n) :=
  ⋃ k : ℕ, (resIter w k F : Set (Clause n))
lemma resClosureSet_def (w : ℕ) (F : CNFFormula n) :
    resClosureSet w F = ⋃ k : ℕ, (resIter w k F : Set (Clause n)) := by rw [resClosureSet]
@[simp, grind =] lemma mem_resClosureSet_iff {w : ℕ} {F : CNFFormula n} {R : Clause n} :
    R ∈ resClosureSet w F ↔ ∃ k : ℕ, R ∈ resIter w k F := by
  rw [resClosureSet_def, Set.mem_iUnion]; simp only [Finset.mem_coe]
/-- `resClosureSet w F` is finite because `Clause n` is finite. -/
lemma finite_resClosureSet (w : ℕ) (F : CNFFormula n) : (resClosureSet w F).Finite :=
  Set.toFinite (resClosureSet w F)
/-- Every clause in `resClosureSet w F` is entailed by $F$. -/
lemma entailsSet_resClosureSet (w : ℕ) (F : CNFFormula n) :
    ∀ C ∈ resClosureSet w F, EntailsClause F C := by
  intro C hC; rcases mem_resClosureSet_iff.mp hC with ⟨k, hk⟩
  exact (entailsSet_iff F _).mp (entailsSet_resIter w k F) C hk

private def resFixpoint (w : ℕ) : ℕ → CNFFormula n → CNFFormula n
  | 0, G => G
  | fuel + 1, G => let G' := resStep w G; if G' = G then G else resFixpoint w fuel G'

private lemma resIter_succ_comm (w k : ℕ) (G : CNFFormula n) :
    resIter w (k + 1) G = resIter w k (resStep w G) := by
  induction k with | zero => rfl | succ k ih => rw [resIter_succ, ih, resIter_succ]

private lemma resFixpoint_eq_resIter (w fuel : ℕ) (G : CNFFormula n) :
    resFixpoint w fuel G = resIter w fuel G := by
  induction fuel generalizing G with
  | zero => rfl
  | succ fuel ih =>
    change (if resStep w G = G then G else resFixpoint w fuel (resStep w G)) =
      resIter w (fuel + 1) G
    split_ifs with hfix
    · have hst : ∀ t : ℕ, resIter w t G = G := fun t ↦ by
        induction t with | zero => rfl | succ t iht => rw [resIter_succ, iht, hfix]
      exact (hst (fuel + 1)).symm
    · rw [ih (resStep w G), ← resIter_succ_comm]

private lemma exists_resIter_fixpoint (w : ℕ) (F : CNFFormula n) :
    ∃ j < 2 ^ (2 * n), resStep w (resIter w j F) = resIter w j F := by
  by_cases hF : F = ∅
  · subst hF; refine ⟨0, Nat.two_pow_pos (2 * n), ?_⟩; ext R; simp
  · by_contra hno; push Not at hno
    have hcard : ∀ m ≤ 2 ^ (2 * n), F.card + m ≤ (resIter w m F).card := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hss : resIter w m F ⊂ resIter w (m + 1) F :=
          (subset_resStep w (resIter w m F)).ssubset_of_ne (Ne.symm (hno m hm))
        have hstep := Finset.card_lt_card hss; have ihm := ih (Nat.le_of_lt hm); omega
    have hbound : (resIter w (2 ^ (2 * n)) F).card ≤ 2 ^ (2 * n) :=
      (Finset.card_le_univ (resIter w (2 ^ (2 * n)) F)).trans_eq
        (by rw [Fintype.card_finset, Literal.card])
    have hpos : 0 < F.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hF)
    have hle := hcard (2 ^ (2 * n)) le_rfl; omega

/-- Computable finite-set realization of the width-$w$ resolution closure. -/
def resClosure (w : ℕ) (F : CNFFormula n) : CNFFormula n := resFixpoint w (2 ^ (2 * n)) F
lemma resClosure_eq_resIter (w : ℕ) (F : CNFFormula n) :
    resClosure w F = resIter w (2 ^ (2 * n)) F := by rw [resClosure, resFixpoint_eq_resIter]
lemma resIter_subset_resClosure (w k : ℕ) (F : CNFFormula n) :
    resIter w k F ⊆ resClosure w F := by
  rw [resClosure_eq_resIter]
  rcases le_or_gt k (2 ^ (2 * n)) with hk | hk
  · exact resIter_mono w hk F
  · rcases exists_resIter_fixpoint w F with ⟨j, hj, hfix⟩
    have hadd : ∀ t : ℕ, resIter w (j + t) F = resIter w j F := fun t ↦ by
      induction t with | zero => rfl | succ t ih => rw [← Nat.add_assoc, resIter_succ, ih, hfix]
    rw [show resIter w k F = resIter w j F by
        rw [← Nat.add_sub_cancel' (Nat.le_of_lt (hj.trans hk)), hadd],
      show resIter w (2 ^ (2 * n)) F = resIter w j F by
        rw [← Nat.add_sub_cancel' (Nat.le_of_lt hj), hadd]]
@[simp, grind =] lemma mem_resClosure_iff {w : ℕ} {F : CNFFormula n} {R : Clause n} :
    R ∈ resClosure w F ↔ ∃ k : ℕ, R ∈ resIter w k F := by
  refine ⟨fun hR ↦ ⟨2 ^ (2 * n), ?_⟩, fun ⟨k, hk⟩ ↦ resIter_subset_resClosure w k F hk⟩
  rwa [← resClosure_eq_resIter]
lemma coe_resClosure (w : ℕ) (F : CNFFormula n) :
    (resClosure w F : Set (Clause n)) = resClosureSet w F := by
  ext R; simp [mem_resClosure_iff, mem_resClosureSet_iff]
lemma entailsSet_resClosure (w : ℕ) (F : CNFFormula n) : EntailsSet F (resClosure w F) := by
  rw [resClosure_eq_resIter]; exact entailsSet_resIter w (2 ^ (2 * n)) F
/-- Adjoining any subset of `resClosure w F \ F` to $F$ yields a logically equivalent formula. -/
lemma logicallyEquivCNF_of_subset_resClosure {w : ℕ} {F L : CNFFormula n}
    (hL : L ⊆ resClosure w F \ F) : LogicallyEquivCNF F (F ∪ L) :=
  logicallyEquivCNF_union_of_entailsSet
    (entailsSet_subset (entailsSet_resClosure w F) (hL.trans Finset.sdiff_subset))

end Resolution

section UnsatClauses

variable {n : ℕ}

/-- The subformula of clauses in $G$ that evaluate to `false` under assignment $\beta$. -/
def unsatClauses (G : CNFFormula n) (β : Fin n → Bool) : CNFFormula n :=
  G.filter fun D ↦ !evalClause D β
lemma unsatClauses_def (G : CNFFormula n) (β : Fin n → Bool) :
    unsatClauses G β = G.filter fun D ↦ !evalClause D β := by rw [unsatClauses]
@[simp, grind =] lemma mem_unsatClauses_iff {G : CNFFormula n} {β : Fin n → Bool} {D : Clause n} :
    D ∈ unsatClauses G β ↔ D ∈ G ∧ evalClause D β = false := by simp [unsatClauses_def]
lemma unsatClauses_subset (G : CNFFormula n) (β : Fin n → Bool) : unsatClauses G β ⊆ G := by
  rw [unsatClauses_def]; exact Finset.filter_subset _ G
/-- On disjoint formulas $F$ and $L$, `unsatClauses (F ∪ L) β` splits into a disjoint union. -/
lemma unsatClauses_union_of_disjoint {F L : CNFFormula n} (hdisj : Disjoint F L)
    (β : Fin n → Bool) :
    Disjoint (unsatClauses F β) (unsatClauses L β) ∧
      unsatClauses (F ∪ L) β = unsatClauses F β ∪ unsatClauses L β := by
  refine ⟨Finset.disjoint_left.mpr fun _ hF hL ↦
    Finset.disjoint_left.mp hdisj (unsatClauses_subset F β hF) (unsatClauses_subset L β hL), ?_⟩
  ext D; simp [or_and_right]
/-- Cardinality of `unsatClauses` splits additively over disjoint formulas. -/
lemma card_unsatClauses_union_of_disjoint {F L : CNFFormula n} (hdisj : Disjoint F L)
    (β : Fin n → Bool) :
    (unsatClauses (F ∪ L) β).card = (unsatClauses F β).card + (unsatClauses L β).card := by
  rcases unsatClauses_union_of_disjoint hdisj β with ⟨hd, hu⟩
  rw [hu, Finset.card_union_of_disjoint hd]

/-- The subformula of clauses in $G$ falsified by $\beta$ that contain variable $x$. -/
def unsatClausesWithVar (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) : CNFFormula n :=
  (unsatClauses G β).filter fun D ↦ x ∈ clauseVars D
lemma unsatClausesWithVar_def (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) :
    unsatClausesWithVar G β x = (unsatClauses G β).filter fun D ↦ x ∈ clauseVars D := by
  rw [unsatClausesWithVar]
@[simp, grind =] lemma mem_unsatClausesWithVar_iff {G : CNFFormula n} {β : Fin n → Bool}
    {x : Fin n} {D : Clause n} :
    D ∈ unsatClausesWithVar G β x ↔ D ∈ G ∧ evalClause D β = false ∧ x ∈ clauseVars D := by
  simp [unsatClausesWithVar_def, and_assoc]

/-- The subformula of clauses in $G$ falsified by $\beta$ that do not contain variable $x$. -/
def unsatClausesWithoutVar (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) : CNFFormula n :=
  (unsatClauses G β).filter fun D ↦ x ∉ clauseVars D
lemma unsatClausesWithoutVar_def (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) :
    unsatClausesWithoutVar G β x = (unsatClauses G β).filter fun D ↦ x ∉ clauseVars D := by
  rw [unsatClausesWithoutVar]
@[simp, grind =] lemma mem_unsatClausesWithoutVar_iff {G : CNFFormula n} {β : Fin n → Bool}
    {x : Fin n} {D : Clause n} :
    D ∈ unsatClausesWithoutVar G β x ↔ D ∈ G ∧ evalClause D β = false ∧ x ∉ clauseVars D := by
  simp [unsatClausesWithoutVar_def, and_assoc]

/-- `unsatClausesWithVar` and `unsatClausesWithoutVar` are disjoint. -/
lemma disjoint_unsatClausesWithVar_withoutVar (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) :
    Disjoint (unsatClausesWithVar G β x) (unsatClausesWithoutVar G β x) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    (mem_unsatClausesWithoutVar_iff.mp h₂).2.2 (mem_unsatClausesWithVar_iff.mp h₁).2.2
/-- `unsatClausesWithVar` and `unsatClausesWithoutVar` partition `unsatClauses G β`. -/
lemma unsatClausesWithVar_union_withoutVar (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) :
    unsatClausesWithVar G β x ∪ unsatClausesWithoutVar G β x = unsatClauses G β := by
  ext D; simp only [Finset.mem_union, mem_unsatClausesWithVar_iff, mem_unsatClausesWithoutVar_iff,
    mem_unsatClauses_iff]
  by_cases hx : x ∈ clauseVars D <;> simp [hx]
/-- Cardinality decomposition of `unsatClauses G β` by occurrence of variable $x$. -/
lemma card_unsatClauses_eq_add (G : CNFFormula n) (β : Fin n → Bool) (x : Fin n) :
    (unsatClauses G β).card =
      (unsatClausesWithVar G β x).card + (unsatClausesWithoutVar G β x).card := by
  rw [← unsatClausesWithVar_union_withoutVar G β x,
    Finset.card_union_of_disjoint (disjoint_unsatClausesWithVar_withoutVar G β x)]
/-- A formula evaluates to `false` under $\beta$ iff `unsatClauses G β` is nonempty. -/
lemma evalCNF_eq_false_iff_unsatClauses_nonempty (G : CNFFormula n) (β : Fin n → Bool) :
    evalCNF G β = false ↔ (unsatClauses G β).Nonempty := by simp [Finset.Nonempty]
/-- Any clause falsified by $\beta$ without variable $x$ stays falsified after flipping $x$. -/
lemma mem_unsatClauses_flipVar_of_evalClause_false {G : CNFFormula n} {β : Fin n → Bool}
    {x : Fin n} {D : Clause n} (hDG : D ∈ G) (hfalse : evalClause D β = false)
    (hx : x ∉ clauseVars D) : D ∈ unsatClauses G (flipVar β x) := by
  rw [mem_unsatClauses_iff, evalClause_flipVar_of_notMem hx]; exact ⟨hDG, hfalse⟩
/-- Every clause in `unsatClauses G β` of a proper CNF formula has distinct variables. -/
lemma hasDistinctVars_unsat {G : CNFFormula n} {β : Fin n → Bool} {D : Clause n}
    (hG : IsProperCNF G) (hD : D ∈ unsatClauses G β) : Term.HasDistinctVars D :=
  (isProperCNF_iff G).mp hG D (unsatClauses_subset G β hD)
/-- On a proper CNF formula, every clause in `unsatClauses G β` has `D.card = clauseWidth D`. -/
lemma card_eq_clauseWidth_of_mem_unsatClauses {G : CNFFormula n} {β : Fin n → Bool} {D : Clause n}
    (hG : IsProperCNF G) (hD : D ∈ unsatClauses G β) : D.card = clauseWidth D :=
  (clauseWidth_eq_card_of_hasDistinctVars (hasDistinctVars_unsat hG hD)).symm

end UnsatClauses

section NonVacuity

/-- Concrete non-vacuity 2-CNF formula `{(x ∨ y), (¬x ∨ y), (x ∨ ¬y)}` on two variables. -/
def exampleBaseFormula : CNFFormula 2 :=
  { {⟨0, true⟩, ⟨1, true⟩}, {⟨0, false⟩, ⟨1, true⟩}, {⟨0, true⟩, ⟨1, false⟩} }
lemma exampleBaseFormula_def :
    exampleBaseFormula =
      { {⟨0, true⟩, ⟨1, true⟩}, {⟨0, false⟩, ⟨1, true⟩}, {⟨0, true⟩, ⟨1, false⟩} } := by
  rw [exampleBaseFormula]
/-- Concrete non-vacuity witness: `exampleBaseFormula` is a proper, satisfiable $2$-CNF whose
width-$2$ single-step resolution yields the two unit clauses `(x)` and `(y)` as entailed new
clauses. -/
theorem exampleBaseFormula_nonvacuity :
    IsProperCNF exampleBaseFormula ∧ IsKCNF 2 exampleBaseFormula ∧
      SatisfiableCNF exampleBaseFormula ∧
      {⟨0, true⟩} ∈ resIter 2 1 exampleBaseFormula \ exampleBaseFormula ∧
      {⟨1, true⟩} ∈ resIter 2 1 exampleBaseFormula \ exampleBaseFormula ∧
      EntailsSet exampleBaseFormula {{⟨0, true⟩}, {⟨1, true⟩}} := by
  have hproper : IsProperCNF exampleBaseFormula := by decide
  have hkcnf : IsKCNF 2 exampleBaseFormula := by decide
  have hsat : SatisfiableCNF exampleBaseFormula := ⟨fun _ ↦ true, by decide⟩
  have hx : {⟨0, true⟩} ∈ resIter 2 1 exampleBaseFormula \ exampleBaseFormula := by decide
  have hy : {⟨1, true⟩} ∈ resIter 2 1 exampleBaseFormula \ exampleBaseFormula := by decide
  have hent : EntailsSet exampleBaseFormula {{⟨0, true⟩}, {⟨1, true⟩}} := by
    rw [entailsSet_iff]; intro C hC; rw [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;>
      exact (entailsSet_iff _ _).mp (entailsSet_resIter 2 1 exampleBaseFormula) _
        (by first | exact (Finset.mem_sdiff.mp hx).1 | exact (Finset.mem_sdiff.mp hy).1)
  exact ⟨hproper, hkcnf, hsat, hx, hy, hent⟩

end NonVacuity

end Papers.arxiv_2210_13159
