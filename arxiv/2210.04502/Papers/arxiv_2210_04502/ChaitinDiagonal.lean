module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "A Reunion of Gödel,
   Tarski, Carnap, and Rosser", arXiv:2210.04502 (v1), https://arxiv.org/abs/2210.04502.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.ModelTheory.Decidability.StrictArithmetic
public import Papers.arxiv_2210_04502.Coding
public import TauCeti.Computability.SingleOracle.Code

import PaperLib.ModelTheory.Decidability.RosserGuard
import TauCeti.Computability.SingleOracle.Recursion
import TauCeti.Computability.SingleOracle.Stage

/-!
# Tarski's Theorem and the Weak Syntactic Diagonal Lemma, à la Chaitin

Chaitin-style complexity proofs over strict Robinson arithmetic $\mathsf{Q}_<$
(`FirstOrder.StrictArithmetic.robinsonQLt` in `FirstOrder.Language.strictArithmetic`
$= \{0, 1, <, +, \times\}$) for Gödel–Tarski's Truth-Undefinability Theorem and Gödel–Carnap's
Weak Syntactic Diagonal Lemma from Section 3 of Saeed Salehi,
*A Reunion of Gödel, Tarski, Carnap, and Rosser* (`arXiv:2210.04502v1`).

Oracle computations relative to any unary formula $\Upsilon(x)$ are modeled on single-oracle
programs (`TauCeti.Oracle.Single.Code`) via stage-bounded finite oracle strings
(`TauCeti.Oracle.Single.Code.evalStage`) inside a Rosser-guarded computation graph
`chaitinCompFormula Υ` that is unconditionally single-valued across all models of `robinsonQLt`.
Rogers's oracle fixed-point theorem (`TauCeti.Oracle.Single.Code.fixed_point`) yields a searcher
index $\mathfrak{c}$, and finite pigeonhole on $\{0, \dots, \mathfrak{c}+1\}$ yields the shared
contradiction `chaitin_contradiction_of_finite_truth`.

## Main declarations

- `Papers.arxiv_2210_04502.strictQuoteTerm`,
  `Papers.arxiv_2210_04502.tarskiTruthSetStrict`,
  `Papers.arxiv_2210_04502.formulaOracle`.
- `Papers.arxiv_2210_04502.chaitinCompFormula`,
  `Papers.arxiv_2210_04502.chaitinGtFormula`,
  `Papers.arxiv_2210_04502.chaitinSentence`,
  `Papers.arxiv_2210_04502.chaitinCompFormula_unique`,
  `Papers.arxiv_2210_04502.realize_chaitinCompFormula_of_mem_eval`,
  `Papers.arxiv_2210_04502.computable₂_codeSentence_chaitinSentence`,
  `Papers.arxiv_2210_04502.kolmogorovChaitinComplexity`,
  `Papers.arxiv_2210_04502.realize_nat_chaitinSentence_iff`,
  `Papers.arxiv_2210_04502.not_recursiveIn_kolmogorovChaitinComplexity`,
  `Papers.arxiv_2210_04502.recursiveIn_min_chaitinSentence`,
  `Papers.arxiv_2210_04502.chaitinFixedPointIndex`,
  `Papers.arxiv_2210_04502.mem_eval_chaitinFixedPoint_iff`.
- `Papers.arxiv_2210_04502.chaitin_contradiction_of_finite_truth`,
  `Papers.arxiv_2210_04502.not_isSatisfiable_robinsonQLt_union_tarskiTruthSetStrict`,
  `Papers.arxiv_2210_04502.tarski_undefinability_chaitin`,
  `Papers.arxiv_2210_04502.not_exists_truthFormula_of_models_robinsonQLt`,
  `Papers.arxiv_2210_04502.provable_chaitin_weak_diagonal`,
  `Papers.arxiv_2210_04502.weak_diagonal_lemma_chaitin`,
  `Papers.arxiv_2210_04502.chaitin_standard_witness`.

## Source correspondence (`main.tex`)

- : `formulaOracle`, `chaitinCompFormula`, `chaitinGtFormula`, `chaitinSentence`,
  `kolmogorovChaitinComplexity`, `realize_nat_chaitinSentence_iff`,
  `not_recursiveIn_kolmogorovChaitinComplexity`, `recursiveIn_min_chaitinSentence`,
  `chaitinFixedPointIndex`, `chaitin_contradiction_of_finite_truth`.
- : `not_isSatisfiable_robinsonQLt_union_tarskiTruthSetStrict`,
  `tarski_undefinability_chaitin`, `not_exists_truthFormula_of_models_robinsonQLt`.
- : `provable_chaitin_weak_diagonal`, `weak_diagonal_lemma_chaitin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04502

open FirstOrder FirstOrder.Language

attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt
/-! ### 1. Gödel Codings and Quotation in `Language.strictArithmetic` -/

section StrictArithmeticCoding

/-- Closed strict-arithmetic numeral term $\overline{\ulcorner \sigma \urcorner}$ quoting a
sentence `σ : Language.strictArithmetic.Sentence` under `G`. -/
def strictQuoteTerm {α : Type*} (G : GodelCoding Language.strictArithmetic)
    (σ : Language.strictArithmetic.Sentence) : Language.strictArithmetic.Term α :=
  StrictArithmetic.numeralTerm (G.codeSentence σ)
/-- Definitional equation unfolding `strictQuoteTerm`. -/
theorem strictQuoteTerm_def {α : Type*} (G : GodelCoding Language.strictArithmetic)
    (σ : Language.strictArithmetic.Sentence) :
    (strictQuoteTerm G σ : Language.strictArithmetic.Term α) =
      StrictArithmetic.numeralTerm (G.codeSentence σ) := rfl
@[simp, grind =] theorem realize_strictQuoteTerm {α M : Type*}
    [Language.strictArithmetic.Structure M] (G : GodelCoding Language.strictArithmetic)
    (σ : Language.strictArithmetic.Sentence) (v : α → M) :
    (strictQuoteTerm G σ : Language.strictArithmetic.Term α).realize v =
      StrictArithmetic.evalNumeral M (G.codeSentence σ) := by
  rw [strictQuoteTerm_def, StrictArithmetic.realize_numeralTerm_eq_evalNumeral]

/-- Tarski's biconditional truth-schema set $\{\Upsilon(\overline{\ulcorner \sigma \urcorner})
\leftrightarrow \sigma \mid \sigma \text{ a sentence}\}$ in `Language.strictArithmetic` relative
to Gödel coding `G`. -/
def tarskiTruthSetStrict (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) : Language.strictArithmetic.Theory :=
  {τ | ∃ σ : Language.strictArithmetic.Sentence, τ = (Υ.substLast (strictQuoteTerm G σ) ⇔ σ)}
/-- Definitional equation unfolding `tarskiTruthSetStrict`. -/
theorem tarskiTruthSetStrict_def (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    tarskiTruthSetStrict G Υ =
      {τ | ∃ σ : Language.strictArithmetic.Sentence,
        τ = (Υ.substLast (strictQuoteTerm G σ) ⇔ σ)} := rfl
@[simp, grind =] theorem mem_tarskiTruthSetStrict_iff (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1)
    (τ : Language.strictArithmetic.Sentence) :
    τ ∈ tarskiTruthSetStrict G Υ ↔
      ∃ σ : Language.strictArithmetic.Sentence, τ = (Υ.substLast (strictQuoteTerm G σ) ⇔ σ) :=
  Iff.rfl

/-- Total $\{0, 1\}$-valued oracle induced by evaluating a unary formula `Υ` at standard numerals
in a `Language.strictArithmetic`-structure `M`. -/
@[no_expose]
noncomputable def formulaOracle (M : Type*) [Language.strictArithmetic.Structure M]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) : ℕ := by
  classical
  exact if Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M n] then 1 else 0
/-- Unfolding equation for `formulaOracle`. -/
theorem formulaOracle_def (M : Type*) [Language.strictArithmetic.Structure M]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) :
    formulaOracle M Υ n =
      have _ : Decidable (Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M n]) :=
        Classical.propDecidable _
      if Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M n] then 1 else 0 := by
  classical
  rfl
@[simp, grind =] theorem formulaOracle_eq_one_iff (M : Type*)
    [Language.strictArithmetic.Structure M]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) :
    formulaOracle M Υ n = 1 ↔ Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M n] := by
  classical
  rw [formulaOracle_def]; split_ifs with h <;> simp [h]
@[simp, grind =] theorem formulaOracle_eq_zero_iff (M : Type*)
    [Language.strictArithmetic.Structure M]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) :
    formulaOracle M Υ n = 0 ↔ ¬ Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M n] := by
  classical
  rw [formulaOracle_def]; split_ifs with h <;> simp [h]
theorem formulaOracle_ne_zero_iff (M : Type*) [Language.strictArithmetic.Structure M]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) :
    formulaOracle M Υ n ≠ 0 ↔ Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M n] := by
  rw [ne_eq, formulaOracle_eq_zero_iff, not_not]
end StrictArithmeticCoding

/-! ### 2. Computability of Numeral-Substituted Prefix Expressions -/

section PrefixSubstComputability
private abbrev LArith : Language.{0, 0} := Language.strictArithmetic
private abbrev StrictSym : Type := SyntaxSym Language.strictArithmetic
private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl
private lemma fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_2 {α : Type*} (a b c : α) :
    Fin.snoc ![a, b] c = ![a, b, c] := by ext i; fin_cases i <;> rfl
private lemma fin_snoc_3 {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl
private lemma exprTerm_var_inr {L : Language.{0, 0}} {k : ℕ} (i : Fin k) :
    exprTerm (.var (.inr i) : L.Term (Empty ⊕ Fin k)) = [.var i.val] := rfl
private lemma exprTerm_func {L : Language.{0, 0}} {k n : ℕ} (f : L.Functions n)
    (ts : Fin n → L.Term (Empty ⊕ Fin k)) :
    exprTerm (.func f ts) = .func n f :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten := rfl
private lemma exprFormula_falsum {L : Language.{0, 0}} {k : ℕ} :
    exprFormula (.falsum : L.BoundedFormula Empty k) = [.falsum] := rfl
private lemma exprFormula_equal {L : Language.{0, 0}} {k : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin k)) :
    exprFormula (.equal t₁ t₂ : L.BoundedFormula Empty k) =
      .equal :: (exprTerm t₁ ++ exprTerm t₂) := rfl
private lemma exprFormula_rel {L : Language.{0, 0}} {k n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.Term (Empty ⊕ Fin k)) :
    exprFormula (.rel R ts : L.BoundedFormula Empty k) =
      .rel n R :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten := rfl
private lemma exprFormula_all {L : Language.{0, 0}} {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)) :
    exprFormula φ.all = .all :: exprFormula φ := rfl
private lemma exprFormula_imp_ne_falsum {L : Language.{0, 0}} {k : ℕ}
    (ψ χ : L.BoundedFormula Empty k) (hχ : χ ≠ .falsum) :
    exprFormula (ψ.imp χ) = .imp :: (exprFormula ψ ++ exprFormula χ) := by
  cases χ with | falsum => exact absurd rfl hχ | _ => rfl
private def strictNumeralExpr : ℕ → List StrictSym
  | 0 => [.func 0 StrictArithmetic.zeroFunc] | 1 => [.func 0 StrictArithmetic.oneFunc]
  | n + 2 => .func 2 StrictArithmetic.addFunc ::
      (strictNumeralExpr (n + 1) ++ [.func 0 StrictArithmetic.oneFunc])
private lemma strictNumeralTerm_relabel {α β : Type*} (g : α → β) :
    ∀ m : ℕ, (StrictArithmetic.numeralTerm m : LArith.Term α).relabel g =
      StrictArithmetic.numeralTerm m
  | 0 => by
    rw [StrictArithmetic.numeralTerm_zero, StrictArithmetic.zero_def, Constants.term, Term.relabel]
    exact congrArg (Term.func StrictArithmetic.zeroFunc) (Subsingleton.elim _ _)
  | 1 => by
    rw [StrictArithmetic.numeralTerm_one, StrictArithmetic.one_def, Constants.term, Term.relabel]
    exact congrArg (Term.func StrictArithmetic.oneFunc) (Subsingleton.elim _ _)
  | m + 2 => by
    rw [StrictArithmetic.numeralTerm_succ_succ, StrictArithmetic.numeralTerm_succ_succ,
      StrictArithmetic.add_def, StrictArithmetic.add_def, Functions.apply₂, Functions.apply₂,
      Term.relabel]
    refine congrArg (Term.func StrictArithmetic.addFunc) (funext fun i ↦ ?_)
    fin_cases i; · exact strictNumeralTerm_relabel g (m + 1)
    · exact strictNumeralTerm_relabel g 1

private lemma exprTerm_strictNumeralTerm {k : ℕ} :
    ∀ m : ℕ, exprTerm (StrictArithmetic.numeralTerm m : LArith.Term (Empty ⊕ Fin k)) =
      strictNumeralExpr m
  | 0 => by
    rw [StrictArithmetic.numeralTerm_zero, StrictArithmetic.zero_def, Constants.term,
      exprTerm_func, List.ofFn_zero, List.flatten_nil]; rfl
  | 1 => by
    rw [StrictArithmetic.numeralTerm_one, StrictArithmetic.one_def, Constants.term,
      exprTerm_func, List.ofFn_zero, List.flatten_nil]; rfl
  | m + 2 => by
    rw [StrictArithmetic.numeralTerm_succ_succ, StrictArithmetic.add_def, Functions.apply₂,
      exprTerm_func, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero, List.flatten_cons,
      List.flatten_cons, List.flatten_nil, List.append_nil, ← StrictArithmetic.numeralTerm_one,
      exprTerm_strictNumeralTerm (m + 1), exprTerm_strictNumeralTerm 1]; rfl

private def substVarIdxSym (k : ℕ) (uExpr : List StrictSym) : StrictSym → List StrictSym
  | .var i => if i < k then [.var i] else if i = k then uExpr else [.var (i - 1)]
  | s => [s]

private lemma flatten_ofFn_flatMap {α β : Type*} (g : α → List β) :
    ∀ {l : ℕ} (f : Fin l → List α),
      ((List.ofFn f).flatten).flatMap g = (List.ofFn fun i ↦ (f i).flatMap g).flatten
  | 0, _ => rfl
  | _ + 1, f => by
    rw [List.ofFn_succ, List.flatten_cons, List.flatMap_append, List.ofFn_succ,
      List.flatten_cons, flatten_ofFn_flatMap g (fun i ↦ f i.succ)]

private lemma exprTerm_substIdx_numeralTerm {k n : ℕ} (hk : k ≤ n) (m : ℕ)
    (t : LArith.Term (Empty ⊕ Fin (n + 1))) :
    exprTerm (t.substIdx hk (StrictArithmetic.numeralTerm m)) =
      (exprTerm t).flatMap (substVarIdxSym k (strictNumeralExpr m)) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    · rw [Term.substIdx_var_inr, exprTerm_var_inr, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]; dsimp only [substVarIdxSym]; split_ifs with hlt heq
      · rfl
      · rw [strictNumeralTerm_relabel, exprTerm_strictNumeralTerm]
      · rfl
  | func f ts ih =>
    rw [Term.substIdx_func, exprTerm_func, exprTerm_func, List.flatMap_cons, flatten_ofFn_flatMap]
    simp only [substVarIdxSym, List.singleton_append, ih]

private lemma substIdx_ne_falsum {L : Language.{0, 0}} {k n : ℕ} (hk : k ≤ n)
    {χ : L.BoundedFormula Empty (n + 1)} (hχ : χ ≠ .falsum) (u : L.Term (Empty ⊕ Fin k)) :
    χ.substIdx hk u ≠ .falsum := by
  cases χ with
  | falsum => exact absurd rfl hχ
  | equal _ _ => intro h; rw [BoundedFormula.substIdx_equal] at h; cases h
  | rel _ _ => intro h; rw [BoundedFormula.substIdx_rel] at h; cases h
  | imp _ _ => intro h; rw [BoundedFormula.substIdx_imp] at h; cases h
  | all _ => intro h; rw [BoundedFormula.substIdx_all] at h; cases h

private lemma exprFormula_substIdx_numeralTerm {k : ℕ} (m : ℕ) :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : LArith.BoundedFormula Empty (n + 1)),
      exprFormula (φ.substIdx hk (StrictArithmetic.numeralTerm m)) =
        (exprFormula φ).flatMap (substVarIdxSym k (strictNumeralExpr m)) := by
  have hgen : ∀ (l : ℕ) (ψ : LArith.BoundedFormula Empty l) (n : ℕ) (hl : l = n + 1) (hk : k ≤ n),
      exprFormula ((hl ▸ ψ).substIdx hk (StrictArithmetic.numeralTerm m)) =
        (exprFormula (hl ▸ ψ)).flatMap (substVarIdxSym k (strictNumeralExpr m)) := by
    intro l ψ; induction ψ with
    | falsum =>
      intro n hl hk; subst hl; dsimp only; rw [BoundedFormula.substIdx_falsum, exprFormula_falsum]
      rfl
    | equal t₁ t₂ =>
      intro n hl hk; subst hl; dsimp only
      rw [BoundedFormula.substIdx_equal, exprFormula_equal, exprFormula_equal, List.flatMap_cons,
        List.flatMap_append, exprTerm_substIdx_numeralTerm, exprTerm_substIdx_numeralTerm]; rfl
    | rel R ts =>
      intro n hl hk; subst hl; dsimp only
      rw [BoundedFormula.substIdx_rel, exprFormula_rel, exprFormula_rel, List.flatMap_cons,
        flatten_ofFn_flatMap]
      simp only [substVarIdxSym, List.singleton_append, exprTerm_substIdx_numeralTerm]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      classical
      intro n hl hk; subst hl; dsimp only; by_cases hψ₂ : ψ₂ = .falsum
      · subst hψ₂; rw [BoundedFormula.substIdx_imp, BoundedFormula.substIdx_falsum]
        change exprFormula (∼(ψ₁.substIdx hk (StrictArithmetic.numeralTerm m))) =
          (exprFormula (∼ψ₁)).flatMap (substVarIdxSym k (strictNumeralExpr m))
        rw [exprFormula_not, exprFormula_not, List.flatMap_cons, ih₁ n rfl hk]; rfl
      · rw [BoundedFormula.substIdx_imp,
          exprFormula_imp_ne_falsum _ _ (substIdx_ne_falsum hk hψ₂ _),
          exprFormula_imp_ne_falsum _ _ hψ₂, List.flatMap_cons, List.flatMap_append,
          ih₁ n rfl hk, ih₂ n rfl hk]; rfl
    | all ψ ih =>
      intro n hl hk; subst hl; dsimp only
      rw [BoundedFormula.substIdx_all, exprFormula_all, exprFormula_all, List.flatMap_cons,
        ih (n + 1) rfl (hk.trans (Nat.le_succ n))]; rfl
  intro n hk φ; exact hgen (n + 1) φ n rfl hk

private def strictNumeralExprSucc : ℕ → List StrictSym
  | 0 => [.func 0 StrictArithmetic.oneFunc]
  | n + 1 => .func 2 StrictArithmetic.addFunc ::
      (strictNumeralExprSucc n ++ [.func 0 StrictArithmetic.oneFunc])

private lemma strictNumeralExpr_succ_eq :
    ∀ n : ℕ, strictNumeralExpr (n + 1) = strictNumeralExprSucc n
  | 0 => rfl
  | n + 1 => by
    change .func 2 StrictArithmetic.addFunc ::
        (strictNumeralExpr (n + 1) ++ [.func 0 StrictArithmetic.oneFunc]) =
      .func 2 StrictArithmetic.addFunc ::
        (strictNumeralExprSucc n ++ [.func 0 StrictArithmetic.oneFunc])
    rw [strictNumeralExpr_succ_eq n]

private lemma primrec_strictNumeralExpr : Primrec strictNumeralExpr := by
  let oneL : List StrictSym := [.func 0 StrictArithmetic.oneFunc]
  let addSym : StrictSym := .func 2 StrictArithmetic.addFunc
  have hsucc : Primrec strictNumeralExprSucc :=
    (Primrec.nat_rec' Primrec.id (Primrec.const oneL)
      ((Primrec.list_cons.comp (Primrec.const addSym)
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.const oneL))).to₂)).of_eq fun n ↦ by
      induction n with
      | zero => rfl
      | succ _ ih => exact congrArg (fun l ↦ addSym :: (l ++ oneL)) ih
  refine (Primrec.nat_casesOn Primrec.id (Primrec.const [.func 0 StrictArithmetic.zeroFunc])
    (hsucc.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
  cases n with | zero => rfl | succ m => exact (strictNumeralExpr_succ_eq m).symm

private lemma primrec₂_substVarIdxSym (k : ℕ) : Primrec₂ (substVarIdxSym k) := by
  have hvarBranch : Primrec₂ (fun (p : List StrictSym × StrictSym) (i : ℕ) ↦
      if i < k then [SyntaxSym.var (L := LArith) i]
      else if i = k then p.1 else [SyntaxSym.var (L := LArith) (i - 1)]) := by
    dsimp only [Primrec₂]
    have hi : Primrec fun q : (List StrictSym × StrictSym) × ℕ ↦ q.2 := Primrec.snd
    have hu : Primrec fun q : (List StrictSym × StrictSym) × ℕ ↦ q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hmk (f : ((List StrictSym × StrictSym) × ℕ) → ℕ) (hf : Primrec f) :
        Primrec fun q ↦ [SyntaxSym.var (L := LArith) (f q)] :=
      Primrec.list_cons.comp (primrec_syntaxSym_var.comp hf) (Primrec.const [])
    exact Primrec.ite (Primrec.nat_lt.comp hi (Primrec.const k)) (hmk _ hi)
      (Primrec.ite (Primrec.eq.comp hi (Primrec.const k)) hu
        (hmk _ (Primrec.nat_sub.comp hi (Primrec.const 1))))
  have hotherBranch : Primrec₂ (fun (p : List StrictSym × StrictSym)
      (_ : (Σ n, LArith.Functions n) ⊕ (Σ n, LArith.Relations n) ⊕ Fin 5 ⊕ ℕ) ↦ [p.2]) :=
    (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])).to₂
  refine (Primrec.sumCasesOn (primrec_syntaxSymEquiv.comp Primrec.snd)
    hvarBranch hotherBranch).of_eq fun ⟨_, s⟩ ↦ ?_
  cases s <;> rfl

private lemma list_flatMap_eq_foldr {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = l.foldr (fun x acc ↦ f x ++ acc) [] := by
  induction l with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]

private lemma primrec_flatMap_substVarIdxSym (k : ℕ) :
    Primrec₂ fun (l : List StrictSym) (m : ℕ) ↦
      l.flatMap (substVarIdxSym k (strictNumeralExpr m)) := by
  dsimp only [Primrec₂]
  have hstep : Primrec₂ (fun (p : List StrictSym × ℕ) (q : StrictSym × List StrictSym) ↦
      substVarIdxSym k (strictNumeralExpr p.2) q.1 ++ q.2) :=
    (Primrec.list_append.comp ((primrec₂_substVarIdxSym k).comp
      (primrec_strictNumeralExpr.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  exact (Primrec.list_foldr Primrec.fst (Primrec.const []) hstep).of_eq fun ⟨l, _⟩ ↦
    (list_flatMap_eq_foldr _ l).symm
end PrefixSubstComputability

/-! ### 3. Rosser-Guarded Stage Oracle Computation and $\mathscr{K}^\Upsilon$ Syntax -/

section ChaitinFormulas
open TauCeti.Oracle.Single (Code)

private lemma computablePred_option_eq_some {α : Type*} [Primcodable α]
    {f : α → Option ℕ} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    ComputablePred fun a ↦ f a = some (g a) := by
  have hbool : Primrec fun a ↦ (f a).isSome && decide ((f a).getD 0 = g a) :=
    Primrec.and.comp (Primrec.option_isSome.comp hf)
      ((Primrec.eq (α := ℕ)).decide.comp (Primrec.option_getD.comp hf (Primrec.const 0)) hg)
  refine (Computable.computablePred
    (p := fun a ↦ ((f a).isSome && decide ((f a).getD 0 = g a)) = true)
    (hbool.to_comp.of_eq fun _ ↦ (Bool.decide_coe _).symm)).of_eq fun a ↦ ?_
  cases h : f a <;> simp [eq_comm]

private def inRangePred (p : ℕ × ℕ) : Prop := p.1 < p.2.unpair.2
private def listAnsPred (val : ℕ) (p : ℕ × ℕ) : Prop :=
  (Denumerable.ofNat (List ℕ) p.2.unpair.1)[p.1]? = some val
private def stageRun (p : (ℕ × ℕ) × ℕ) : Option Code.Halt :=
  Code.evalStage (fun z ↦ (Denumerable.ofNat (List ℕ) p.1.1.unpair.1)[z]?)
    p.1.1.unpair.2 (Denumerable.ofNat Code p.1.2) 0
private def stageOutPred (p : (ℕ × ℕ) × ℕ) : Prop := (stageRun p).map Code.Halt.output = some p.2
private lemma stageOutPred_iff (w i u : ℕ) :
    stageOutPred ((w, i), u) ↔ ∃ d : Code.Halt,
      Code.evalStage (fun z ↦ (Denumerable.ofNat (List ℕ) w.unpair.1)[z]?)
        w.unpair.2 (Denumerable.ofNat Code i) 0 = some d ∧ d.output = u := Option.map_eq_some_iff
private lemma computablePred_inRangePred : ComputablePred inRangePred :=
  (Primrec.nat_lt.comp Primrec.fst
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).computablePred
private lemma computablePred_listAnsPred (val : ℕ) : ComputablePred (listAnsPred val) :=
  computablePred_option_eq_some (Primrec.list_getElem?.comp
    ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
    Primrec.fst) (Primrec.const val)
private lemma primrec_stageRun : Primrec stageRun := by
  have hw : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun p : (ℕ × ℕ) × ℕ ↦ Denumerable.ofNat (List ℕ) p.1.1.unpair.1 :=
    (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp (Primrec.unpair.comp hw))
  have hs : Primrec fun p : (ℕ × ℕ) × ℕ ↦ p.1.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp hw)
  have hc : Primrec fun p : (ℕ × ℕ) × ℕ ↦ Denumerable.ofNat Code p.1.2 :=
    (Primrec.ofNat Code).comp (Primrec.snd.comp Primrec.fst)
  exact Code.primrec_evalStage_list.comp (hl.pair (hs.pair (hc.pair (Primrec.const 0))))
private lemma computablePred_stageOutPred : ComputablePred stageOutPred :=
  computablePred_option_eq_some
    (Primrec.option_map primrec_stageRun (Code.Halt.primrec_output.comp Primrec.snd).to₂)
    Primrec.snd

private noncomputable def inRangeFormula : LArith.BoundedFormula Empty 2 :=
  StrictArithmetic.strongRep₂Formula computablePred_inRangePred
private lemma realize_inRangeFormula_evalNumeral (M : Type*) [LArith.Structure M]
    [M ⊨ StrictArithmetic.robinsonQLt] (q w : ℕ) :
    inRangeFormula.Realize Empty.elim
      ![StrictArithmetic.evalNumeral M q, StrictArithmetic.evalNumeral M w] ↔ inRangePred (q, w) :=
  StrictArithmetic.realize_strongRep₂Formula_evalNumeral_iff _ q w
private noncomputable def listOneFormula : LArith.BoundedFormula Empty 2 :=
  StrictArithmetic.strongRep₂Formula (computablePred_listAnsPred 1)
private lemma realize_listOneFormula_evalNumeral (M : Type*) [LArith.Structure M]
    [M ⊨ StrictArithmetic.robinsonQLt] (q w : ℕ) :
    listOneFormula.Realize Empty.elim
      ![StrictArithmetic.evalNumeral M q, StrictArithmetic.evalNumeral M w] ↔
      listAnsPred 1 (q, w) :=
  StrictArithmetic.realize_strongRep₂Formula_evalNumeral_iff _ q w
private noncomputable def listZeroFormula : LArith.BoundedFormula Empty 2 :=
  StrictArithmetic.strongRep₂Formula (computablePred_listAnsPred 0)
private lemma realize_listZeroFormula_evalNumeral (M : Type*) [LArith.Structure M]
    [M ⊨ StrictArithmetic.robinsonQLt] (q w : ℕ) :
    listZeroFormula.Realize Empty.elim
      ![StrictArithmetic.evalNumeral M q, StrictArithmetic.evalNumeral M w] ↔
      listAnsPred 0 (q, w) :=
  StrictArithmetic.realize_strongRep₂Formula_evalNumeral_iff _ q w
private noncomputable def stageOutFormula : LArith.BoundedFormula Empty 3 :=
  StrictArithmetic.strongRep₃Formula computablePred_stageOutPred
private lemma realize_stageOutFormula_evalNumeral (M : Type*) [LArith.Structure M]
    [M ⊨ StrictArithmetic.robinsonQLt] (w i u : ℕ) :
    stageOutFormula.Realize Empty.elim
      ![StrictArithmetic.evalNumeral M w, StrictArithmetic.evalNumeral M i,
        StrictArithmetic.evalNumeral M u] ↔ stageOutPred ((w, i), u) :=
  StrictArithmetic.realize_strongRep₃Formula_evalNumeral_iff _ w i u

private noncomputable def oracleBoundBody (Υ : LArith.BoundedFormula Empty 1) :
    LArith.BoundedFormula Empty 3 :=
  ((&1 : LArith.Term _).bdLe &2) ⊓
    ∃' (((&3 : LArith.Term _).bdLe &2) ⊓ stageOutFormula.substBound ![&3, &0, &1] ⊓
      ∀' ((&4 : LArith.Term _).bdLe &3 ⟹ (inRangeFormula.substBound ![&4, &3] ⟹
        ((listOneFormula.substBound ![&4, &3] ⊓ Υ.substBound ![&4]) ⊔
          (listZeroFormula.substBound ![&4, &3] ⊓ ∼(Υ.substBound ![&4]))))))

/-- Rosser-guarded binary formula $\langle\langle \boldsymbol{\varphi}_i^\Upsilon(0) = u
\rangle\rangle$ in `Language.strictArithmetic`, expressing that single-oracle program `i` (`&0`)
halts on input `0` with output `u` (`&1`) relative to the unary formula oracle `Υ`. -/
@[no_expose]
noncomputable def chaitinCompFormula
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  let B := oracleBoundBody Υ
  ∃' (B ⊓
    (∀' ((&3 : LArith.Term _).bdLt &2 ⟹
      ∀' ((&4 : LArith.Term _).bdLe &3 ⟹ ∼(B.substBound ![&0, &4, &3])))) ⊓
    (∀' ((&3 : LArith.Term _).bdLe &2 ⟹ (B.substBound ![&0, &3, &2] ⟹ (&3 =' &1)))))

/-- Arithmetical formula $\langle\langle \mathscr{K}^\Upsilon(x) > y \rangle\rangle$ in
`Language.strictArithmetic`, asserting that no oracle program `i ≤ y` (`&1`) outputs `x` (`&0`)
on input `0` relative to `Υ`. -/
@[no_expose]
noncomputable def chaitinGtFormula
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  ∀' ((&2 : LArith.Term _).bdLe &1 ⟹ ∼((chaitinCompFormula Υ).substBound ![&2, &0]))

/-- Closed sentence $\langle\langle \mathscr{K}^\Upsilon(\overline{z}) > \overline{c}
\rangle\rangle$ obtained by substituting standard numerals `c` (for `y`) and `z` (for `x`) into
`chaitinGtFormula Υ`. -/
noncomputable def chaitinSentence
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (c z : ℕ) :
    Language.strictArithmetic.Sentence :=
  ((chaitinGtFormula Υ).substLast (StrictArithmetic.numeralTerm c)).substLast
    (StrictArithmetic.numeralTerm z)
/-- Definitional equation unfolding `chaitinSentence`. -/
theorem chaitinSentence_def (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (c z : ℕ) :
    chaitinSentence Υ c z =
      ((chaitinGtFormula Υ).substLast (StrictArithmetic.numeralTerm c)).substLast
        (StrictArithmetic.numeralTerm z) := rfl

private lemma realize_bdLt_strict {M : Type*} [LArith.Structure M] {k : ℕ}
    (t₁ t₂ : LArith.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (t₁.bdLt t₂).Realize Empty.elim xs ↔
      Structure.RelMap (ltSymb : LArith.Relations 2)
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  let instLT : LT M := Language.ltOfStructure LArith M
  have hord : LArith.StrictOrderedStructure M :=
    Language.strictOrderedStructure_ltOfStructure LArith M
  rw [Term.realize_bdLt]; rfl
private lemma realize_bdLe_strict {M : Type*} [LArith.Structure M] {k : ℕ}
    (t₁ t₂ : LArith.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (t₁.bdLe t₂).Realize Empty.elim xs ↔
      Structure.RelMap (ltSymb : LArith.Relations 2)
        ![t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] ∨
      t₁.realize (Sum.elim Empty.elim xs) = t₂.realize (Sum.elim Empty.elim xs) := by
  rw [Term.bdLe_def, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_bdLt_strict]
private lemma realize_subst1 {M : Type*} [LArith.Structure M] {k : ℕ}
    (φ : LArith.BoundedFormula Empty 1) (t₀ : LArith.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl))
private lemma realize_subst2 {M : Type*} [LArith.Structure M] {k : ℕ}
    (φ : LArith.BoundedFormula Empty 2) (t₀ t₁ : LArith.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim
        ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))
private lemma realize_subst3 {M : Type*} [LArith.Structure M] {k : ℕ}
    (φ : LArith.BoundedFormula Empty 3) (t₀ t₁ t₂ : LArith.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl))
private lemma realize_oracleBoundBody_le {M : Type*} [LArith.Structure M]
    {Υ : LArith.BoundedFormula Empty 1} {i u v : M}
    (h : (oracleBoundBody Υ).Realize Empty.elim ![i, u, v]) :
    Structure.RelMap (ltSymb : LArith.Relations 2) ![u, v] ∨ u = v := by
  rw [oracleBoundBody, BoundedFormula.realize_inf, realize_bdLe_strict] at h; exact h.1
private lemma realize_chaitinCompFormula_iff {M : Type*} [LArith.Structure M]
    (Υ : LArith.BoundedFormula Empty 1) (i u : M) :
    (chaitinCompFormula Υ).Realize Empty.elim ![i, u] ↔
      ∃ v : M, (oracleBoundBody Υ).Realize Empty.elim ![i, u, v] ∧
        (∀ v' : M, Structure.RelMap (ltSymb : LArith.Relations 2) ![v', v] →
          ∀ u' : M, (Structure.RelMap (ltSymb : LArith.Relations 2) ![u', v'] ∨ u' = v') →
            ¬ (oracleBoundBody Υ).Realize Empty.elim ![i, u', v']) ∧
        (∀ u' : M, (Structure.RelMap (ltSymb : LArith.Relations 2) ![u', v] ∨ u' = v) →
          (oracleBoundBody Υ).Realize Empty.elim ![i, u', v] → u' = u) := by
  rw [chaitinCompFormula, BoundedFormula.realize_ex]; refine exists_congr fun v ↦ ?_
  simp only [fin_snoc_2, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_bdLt_strict, realize_bdLe_strict,
    BoundedFormula.realize_not, realize_subst3, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, and_assoc]; rfl

/-- Unconditional single-valuedness of `chaitinCompFormula Υ` in every model of `robinsonQLt`
(including at nonstandard elements). -/
theorem chaitinCompFormula_unique {M : Type*} [Language.strictArithmetic.Structure M]
    [M ⊨ StrictArithmetic.robinsonQLt]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (i u₁ u₂ : M)
    (h₁ : (chaitinCompFormula Υ).Realize Empty.elim ![i, u₁])
    (h₂ : (chaitinCompFormula Υ).Realize Empty.elim ![i, u₂]) : u₁ = u₂ := by
  obtain ⟨v₁, hB₁, hmin₁, huniq₁⟩ := (realize_chaitinCompFormula_iff Υ i u₁).mp h₁
  obtain ⟨v₂, hB₂, hmin₂, _⟩ := (realize_chaitinCompFormula_iff Υ i u₂).mp h₂
  rcases StrictArithmetic.relMap_lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact False.elim (hmin₂ v₁ hlt u₁ (realize_oracleBoundBody_le hB₁) hB₁)
  · exact (huniq₁ u₂ (realize_oracleBoundBody_le hB₂) hB₂).symm
  · exact False.elim (hmin₁ v₂ hgt u₂ (realize_oracleBoundBody_le hB₂) hB₂)

private def goodStageWitness (M : Type*) [LArith.Structure M]
    (Υ : LArith.BoundedFormula Empty 1) (i u w : ℕ) : Prop :=
  stageOutPred ((w, i), u) ∧ ∀ q ≤ w, inRangePred (q, w) →
    (listAnsPred 1 (q, w) ∧ Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M q]) ∨
      (listAnsPred 0 (q, w) ∧ ¬ Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M q])
private lemma mem_coe_fn_iff (O : ℕ → ℕ) (z y : ℕ) :
    y ∈ (O : ℕ →. ℕ) z ↔ y = O z := Part.mem_some_iff

private lemma realize_oracleBoundBody_evalNumeral_iff (M : Type*) [LArith.Structure M]
    [M ⊨ StrictArithmetic.robinsonQLt] (Υ : LArith.BoundedFormula Empty 1) (i u v : ℕ) :
    (oracleBoundBody Υ).Realize Empty.elim ![StrictArithmetic.evalNumeral M i,
        StrictArithmetic.evalNumeral M u, StrictArithmetic.evalNumeral M v] ↔
      u ≤ v ∧ ∃ w ≤ v, goodStageWitness M Υ i u w := by
  rw [oracleBoundBody, BoundedFormula.realize_inf, realize_bdLe_strict, BoundedFormula.realize_ex]
  change (Structure.RelMap (ltSymb : LArith.Relations 2)
      ![StrictArithmetic.evalNumeral M u, StrictArithmetic.evalNumeral M v] ∨
      StrictArithmetic.evalNumeral M u = StrictArithmetic.evalNumeral M v) ∧ _ ↔ _
  rw [StrictArithmetic.evalNumeral_le_evalNumeral_iff]
  refine and_congr Iff.rfl ⟨fun ⟨w', hw'⟩ ↦ ?_, fun ⟨w, hw_le, hgood⟩ ↦ ?_⟩
  · rw [fin_snoc_3, BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_bdLe_strict,
      realize_subst3, BoundedFormula.realize_all] at hw'
    obtain ⟨⟨hw'_le, hstage⟩, hall⟩ := hw'
    obtain ⟨w, hw_le, rfl⟩ := (StrictArithmetic.relMap_le_evalNumeral_iff w' v).mp hw'_le
    refine ⟨w, hw_le, (realize_stageOutFormula_evalNumeral M w i u).mp hstage, fun q hq hr ↦ ?_⟩
    have hq' := hall (StrictArithmetic.evalNumeral M q)
    rw [fin_snoc_4, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_bdLe_strict, realize_subst2, realize_subst2,
      realize_subst2, realize_subst1] at hq'
    rcases hq' ((StrictArithmetic.evalNumeral_le_evalNumeral_iff q w).mpr hq)
        ((realize_inRangeFormula_evalNumeral M q w).mpr hr) with ⟨h1, hΥ⟩ | ⟨h0, hnΥ⟩
    · exact Or.inl ⟨(realize_listOneFormula_evalNumeral M q w).mp h1, hΥ⟩
    · exact Or.inr ⟨(realize_listZeroFormula_evalNumeral M q w).mp h0, hnΥ⟩
  · refine ⟨StrictArithmetic.evalNumeral M w, ?_⟩
    rw [fin_snoc_3, BoundedFormula.realize_inf, BoundedFormula.realize_inf, realize_bdLe_strict,
      realize_subst3, BoundedFormula.realize_all]
    refine ⟨⟨(StrictArithmetic.evalNumeral_le_evalNumeral_iff w v).mpr hw_le,
      (realize_stageOutFormula_evalNumeral M w i u).mpr hgood.1⟩, fun q' ↦ ?_⟩
    rw [fin_snoc_4, BoundedFormula.realize_imp, BoundedFormula.realize_imp,
      BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, realize_bdLe_strict, realize_subst2, realize_subst2,
      realize_subst2, realize_subst1]
    intro hq'_le hrange'
    obtain ⟨q, hq_le, rfl⟩ := (StrictArithmetic.relMap_le_evalNumeral_iff q' w).mp hq'_le
    rcases hgood.2 q hq_le ((realize_inRangeFormula_evalNumeral M q w).mp hrange') with
      ⟨h1, hΥ⟩ | ⟨h0, hnΥ⟩
    · exact Or.inl ⟨(realize_listOneFormula_evalNumeral M q w).mpr h1, hΥ⟩
    · exact Or.inr ⟨(realize_listZeroFormula_evalNumeral M q w).mpr h0, hnΥ⟩

private lemma mem_eval_of_goodStageWitness (M : Type*) [LArith.Structure M]
    (Υ : LArith.BoundedFormula Empty 1) {i u w : ℕ} (h : goodStageWitness M Υ i u w) :
    u ∈ Code.eval (formulaOracle M Υ : ℕ →. ℕ) (Denumerable.ofNat Code i) 0 := by
  obtain ⟨⟨d, hd, rfl⟩, hlist⟩ := (stageOutPred_iff w i u).mp h.1, h.2
  have huse : d.use ≤ w.unpair.2 := Code.evalStage_use_le hd
  refine Code.evalStage_sound hd fun z hz y hy ↦ ?_
  have hzr : inRangePred (z, w) := lt_of_lt_of_le hz huse
  rw [mem_coe_fn_iff]
  rcases hlist z (le_trans (le_of_lt hzr) (Nat.unpair_right_le w)) hzr with ⟨h1, hΥ⟩ | ⟨h0, hnΥ⟩
  · rw [listAnsPred, hy, Option.some.injEq] at h1
    rw [h1, (formulaOracle_eq_one_iff M Υ z).mpr hΥ]
  · rw [listAnsPred, hy, Option.some.injEq] at h0
    rw [h0, (formulaOracle_eq_zero_iff M Υ z).mpr hnΥ]

private lemma exists_goodStageWitness_of_mem_eval (M : Type*) [LArith.Structure M]
    (Υ : LArith.BoundedFormula Empty 1) {i u : ℕ}
    (h : u ∈ Code.eval (formulaOracle M Υ : ℕ →. ℕ) (Denumerable.ofNat Code i) 0) :
    ∃ w : ℕ, goodStageWitness M Υ i u w := by
  classical
  have hσ : ∀ z y : ℕ, some (formulaOracle M Υ z) = some y ↔
      y ∈ (formulaOracle M Υ : ℕ →. ℕ) z := fun z y ↦ by
    rw [Option.some.injEq, mem_coe_fn_iff, eq_comm]
  obtain ⟨s, d, hd, rfl⟩ := (Code.mem_eval_iff_exists_evalStage hσ).mp h
  let l : List ℕ := (List.range s).map (formulaOracle M Υ)
  let w : ℕ := Nat.pair (Encodable.encode l) s
  have hw_list : Denumerable.ofNat (List ℕ) w.unpair.1 = l := by simp [w]
  have hw2 : w.unpair.2 = s := by simp [w]
  have heqOn : Set.EqOn (fun z ↦ some (formulaOracle M Υ z))
      (fun z ↦ (Denumerable.ofNat (List ℕ) w.unpair.1)[z]?) (Set.Iio d.use) := fun z hz ↦ by
    have hzs : z < s := lt_of_lt_of_le hz (Code.evalStage_use_le hd)
    simp only [hw_list, l, List.getElem?_map, List.getElem?_range hzs, Option.map_some]
  have hd' : Code.evalStage (fun z ↦ (Denumerable.ofNat (List ℕ) w.unpair.1)[z]?)
      w.unpair.2 (Denumerable.ofNat Code i) 0 = some d := by
    rw [hw2]; exact Code.evalStage_eq_some_of_eqOn hd heqOn le_rfl
  refine ⟨w, (stageOutPred_iff w i d.output).mpr ⟨d, hd', rfl⟩, fun q _ hrange ↦ ?_⟩
  have hqs : q < s := by simpa only [inRangePred, hw2] using hrange
  have hget : (Denumerable.ofNat (List ℕ) w.unpair.1)[q]? = some (formulaOracle M Υ q) := by
    simp only [hw_list, l, List.getElem?_map, List.getElem?_range hqs, Option.map_some]
  by_cases hΥ : Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M q]
  · exact Or.inl ⟨by rw [listAnsPred, hget, (formulaOracle_eq_one_iff M Υ q).mpr hΥ], hΥ⟩
  · exact Or.inr ⟨by rw [listAnsPred, hget, (formulaOracle_eq_zero_iff M Υ q).mpr hΥ], hΥ⟩

/-- Every converging standard computation `u ∈ eval (formulaOracle M Υ) (ofNat Code i) 0` is
certified inside every model `M ⊨ robinsonQLt` by `chaitinCompFormula Υ`. -/
theorem realize_chaitinCompFormula_of_mem_eval (M : Type*)
    [Language.strictArithmetic.Structure M] [M ⊨ StrictArithmetic.robinsonQLt]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) {i u : ℕ}
    (h : u ∈ TauCeti.Oracle.Single.Code.eval (formulaOracle M Υ : ℕ →. ℕ)
      (Denumerable.ofNat TauCeti.Oracle.Single.Code i) 0) :
    (chaitinCompFormula Υ).Realize Empty.elim
      ![StrictArithmetic.evalNumeral M i, StrictArithmetic.evalNumeral M u] := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_goodStageWitness_of_mem_eval M Υ h
  let Q (v : ℕ) : Prop := ∃ u' ≤ v, ∃ w ≤ v, goodStageWitness M Υ i u' w
  have hQ : ∃ v : ℕ, Q v := ⟨max u w₀, u, le_max_left _ _, w₀, le_max_right _ _, hw₀⟩
  let vmin : ℕ := Nat.find hQ
  obtain ⟨u₁, hu₁_le, w₁, hw₁_le, hw₁⟩ := Nat.find_spec hQ
  have hu₁_eq : u₁ = u := Part.mem_unique (mem_eval_of_goodStageWitness M Υ hw₁) h
  subst u₁; rw [realize_chaitinCompFormula_iff]
  refine ⟨StrictArithmetic.evalNumeral M vmin,
    (realize_oracleBoundBody_evalNumeral_iff M Υ i u vmin).mpr ⟨hu₁_le, w₁, hw₁_le, hw₁⟩,
    fun v' hv' u' hu' hB' ↦ ?_, fun u' hu' hB' ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := (StrictArithmetic.relMap_lt_evalNumeral_iff v' vmin).mp hv'
    obtain ⟨u'', hu'', rfl⟩ := (StrictArithmetic.relMap_le_evalNumeral_iff u' k).mp hu'
    obtain ⟨_, w'', hw'', hgood''⟩ := (realize_oracleBoundBody_evalNumeral_iff M Υ i u'' k).mp hB'
    exact Nat.find_min hQ hk ⟨u'', hu'', w'', hw'', hgood''⟩
  · obtain ⟨u'', _, rfl⟩ := (StrictArithmetic.relMap_le_evalNumeral_iff u' vmin).mp hu'
    obtain ⟨_, _, _, hgood''⟩ := (realize_oracleBoundBody_evalNumeral_iff M Υ i u'' vmin).mp hB'
    exact congrArg (StrictArithmetic.evalNumeral M)
      (Part.mem_unique (mem_eval_of_goodStageWitness M Υ hgood'') h)

/-- Semantic evaluation of `chaitinSentence Υ c z` in any model `M ⊨ robinsonQLt`: no standard
program index `i ≤ c` satisfies `chaitinCompFormula Υ` at `(evalNumeral M i, evalNumeral M z)`. -/
theorem realize_chaitinSentence_iff (M : Type*)
    [Language.strictArithmetic.Structure M] [M ⊨ StrictArithmetic.robinsonQLt]
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (c z : ℕ) :
    M ⊨ chaitinSentence Υ c z ↔
      ∀ i ≤ c, ¬ (chaitinCompFormula Υ).Realize Empty.elim
        ![StrictArithmetic.evalNumeral M i, StrictArithmetic.evalNumeral M z] := by
  have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  rw [chaitinSentence_def, Sentence.Realize, Formula.Realize, hv, BoundedFormula.realize_substLast,
    fin_snoc_default1, BoundedFormula.realize_substLast, fin_snoc_1,
    StrictArithmetic.realize_numeralTerm_eq_evalNumeral,
    StrictArithmetic.realize_numeralTerm_eq_evalNumeral, chaitinGtFormula,
    BoundedFormula.realize_all]
  refine ⟨fun hall i hi ↦ ?_, fun hall x ↦ ?_⟩
  · have hx := hall (StrictArithmetic.evalNumeral M i)
    rw [fin_snoc_2, BoundedFormula.realize_imp, realize_bdLe_strict, BoundedFormula.realize_not,
      realize_subst2] at hx
    exact hx ((StrictArithmetic.evalNumeral_le_evalNumeral_iff i c).mpr hi)
  · rw [fin_snoc_2, BoundedFormula.realize_imp, realize_bdLe_strict, BoundedFormula.realize_not,
      realize_subst2]
    intro hx; obtain ⟨i, hi, rfl⟩ := (StrictArithmetic.relMap_le_evalNumeral_iff x c).mp hx
    exact hall i hi

/-- For every Gödel coding `G` and unary formula `Υ`, the two-variable Gödel code map
`(c, z) ↦ G.codeSentence (chaitinSentence Υ c z)` is computable. -/
theorem computable₂_codeSentence_chaitinSentence
    (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Computable₂ fun c z : ℕ ↦ G.codeSentence (chaitinSentence Υ c z) := by
  let baseTokens : List StrictSym := exprFormula (chaitinGtFormula Υ)
  have h1 : Primrec fun p : ℕ × ℕ ↦
      baseTokens.flatMap (substVarIdxSym 1 (strictNumeralExpr p.1)) :=
    (primrec_flatMap_substVarIdxSym 1).comp (Primrec.const baseTokens) Primrec.fst
  have h2 : Primrec fun p : ℕ × ℕ ↦
      (baseTokens.flatMap (substVarIdxSym 1 (strictNumeralExpr p.1))).flatMap
        (substVarIdxSym 0 (strictNumeralExpr p.2)) :=
    (primrec_flatMap_substVarIdxSym 0).comp h1 Primrec.snd
  refine (G.computable_toNat.comp h2.to_comp).of_eq fun ⟨c, z⟩ ↦ ?_
  dsimp only [baseTokens]
  rw [GodelCoding.codeSentence_def, chaitinSentence_def]
  dsimp only [BoundedFormula.substLast]
  rw [BoundedFormula.substIdxLast_def, BoundedFormula.substIdxLast_def, exprSentence_def,
    exprFormula_substIdx_numeralTerm z (le_rfl : 0 ≤ 0),
    exprFormula_substIdx_numeralTerm c (le_rfl : 1 ≤ 1)]
end ChaitinFormulas

/-! ### 4. Kleene Fixed-Point Searcher and Shared Finite-Truth Contradiction -/

section ChaitinFixedPoint
open TauCeti.Oracle.Single (Code)

private lemma bind_some_pfun (x : ℕ) (g : ℕ →. ℕ) : (Part.some x >>= g) = g x := Part.bind_some x g
private lemma coe_fn_apply (O : ℕ → ℕ) (n : ℕ) : (O : ℕ →. ℕ) n = Part.some (O n) := rfl

private lemma exists_program_output_on_zero (O : ℕ → ℕ) (n : ℕ) :
    ∃ i : ℕ, n ∈ Code.eval (O : ℕ →. ℕ) (Denumerable.ofNat Code i) 0 := by
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp (Computable.const n).partrec)
  exact ⟨Encodable.encode c, by
    rw [Denumerable.ofNat_encode, congrFun (hc (O : ℕ →. ℕ)) 0]; exact Part.mem_some_iff.mpr rfl⟩

/-- Semantic oracle Kolmogorov–Chaitin complexity $\mathscr{K}^O(n) = \min\{i \mid
\boldsymbol{\varphi}_i^O(0) = n\}$ relative to a total oracle `O : ℕ → ℕ`. -/
@[no_expose]
noncomputable def kolmogorovChaitinComplexity (O : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_program_output_on_zero O n)

/-- Program `kolmogorovChaitinComplexity O n` outputs `n` on input `0` relative to `O`. -/
theorem mem_eval_kolmogorovChaitinComplexity (O : ℕ → ℕ) (n : ℕ) :
    n ∈ TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ)
      (Denumerable.ofNat TauCeti.Oracle.Single.Code (kolmogorovChaitinComplexity O n)) 0 := by
  classical
  exact Nat.find_spec (exists_program_output_on_zero O n)

/-- Minimality of `kolmogorovChaitinComplexity O n` among oracle programs outputting `n` on `0`. -/
theorem kolmogorovChaitinComplexity_le_of_mem_eval {O : ℕ → ℕ} {i n : ℕ}
    (h : n ∈ TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ)
      (Denumerable.ofNat TauCeti.Oracle.Single.Code i) 0) :
    kolmogorovChaitinComplexity O n ≤ i := by
  classical
  exact Nat.find_min' (exists_program_output_on_zero O n) h

/-- Characterization of `c < kolmogorovChaitinComplexity O n`: no index `i ≤ c` outputs `n` on
input `0` relative to `O`. -/
theorem lt_kolmogorovChaitinComplexity_iff (O : ℕ → ℕ) (c n : ℕ) :
    c < kolmogorovChaitinComplexity O n ↔
      ∀ i ≤ c, n ∉ TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ)
        (Denumerable.ofNat TauCeti.Oracle.Single.Code i) 0 := by
  classical
  refine ⟨fun hlt i hi hmem ↦ by
    exact absurd (kolmogorovChaitinComplexity_le_of_mem_eval hmem) (not_le_of_gt (hi.trans_lt hlt)),
    fun hall ↦ not_le.mp fun hle ↦ hall _ hle (mem_eval_kolmogorovChaitinComplexity O n)⟩

private lemma realize_nat_chaitinCompFormula_iff (Υ : LArith.BoundedFormula Empty 1) (i u : ℕ) :
    (chaitinCompFormula Υ).Realize Empty.elim ![i, u] ↔
      u ∈ Code.eval (formulaOracle ℕ Υ : ℕ →. ℕ) (Denumerable.ofNat Code i) 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨v, hB, _, _⟩ := (realize_chaitinCompFormula_iff Υ i u).mp h
    rw [← StrictArithmetic.evalNumeral_nat i, ← StrictArithmetic.evalNumeral_nat u,
      ← StrictArithmetic.evalNumeral_nat v] at hB
    obtain ⟨_, _, _, hgood⟩ := (realize_oracleBoundBody_evalNumeral_iff ℕ Υ i u v).mp hB
    exact mem_eval_of_goodStageWitness ℕ Υ hgood
  · simpa only [StrictArithmetic.evalNumeral_nat] using
      realize_chaitinCompFormula_of_mem_eval ℕ Υ h

/-- Over `ℕ`, `chaitinSentence Υ c z` holds if and only if `c` is strictly below the semantic
`Υ`-Kolmogorov–Chaitin complexity `kolmogorovChaitinComplexity (formulaOracle ℕ Υ) z`. -/
theorem realize_nat_chaitinSentence_iff
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (c z : ℕ) :
    ℕ ⊨ chaitinSentence Υ c z ↔ c < kolmogorovChaitinComplexity (formulaOracle ℕ Υ) z := by
  rw [realize_chaitinSentence_iff ℕ Υ c z, lt_kolmogorovChaitinComplexity_iff]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ not_congr ?_
  simpa only [StrictArithmetic.evalNumeral_nat] using realize_nat_chaitinCompFormula_iff Υ i z

private lemma exists_chaitinSearchCode (G : GodelCoding LArith)
    (Υ : LArith.BoundedFormula Empty 1) :
    ∃ searchCode : Code, ∀ (O : ℕ → ℕ) (c x : ℕ),
      Code.eval (O : ℕ →. ℕ) (Code.curry searchCode c) x =
        Nat.rfind fun z ↦ Part.some (decide (O (G.codeSentence (chaitinSentence Υ c z)) ≠ 0)) := by
  have hsent : Computable fun n : ℕ ↦ G.codeSentence (chaitinSentence Υ n.unpair.1 n.unpair.2) :=
    (computable₂_codeSentence_chaitinSentence G Υ).comp
      (Primrec.fst.comp Primrec.unpair).to_comp (Primrec.snd.comp Primrec.unpair).to_comp
  obtain ⟨codeSent, hcodeSent⟩ :=
    Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hsent.partrec)
  have hflip : Primrec fun m : ℕ ↦ if m = 0 then (1 : ℕ) else 0 :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨codeFlip, hcodeFlip⟩ :=
    Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hflip.to_comp.partrec)
  let testCode : Code := .comp codeFlip (.comp .oracle codeSent)
  let searchCode : Code := .comp (.rfind' testCode) (.pair .left .zero)
  refine ⟨searchCode, fun O c x ↦ ?_⟩
  dsimp only [searchCode]
  have hsent_eval : ∀ n : ℕ, Code.eval (O : ℕ →. ℕ) codeSent n =
      Part.some (G.codeSentence (chaitinSentence Υ n.unpair.1 n.unpair.2)) :=
    fun n ↦ congrFun (hcodeSent _) n
  have hflip_eval : ∀ m : ℕ, Code.eval (O : ℕ →. ℕ) codeFlip m =
      Part.some (if m = 0 then 1 else 0) := fun m ↦ congrFun (hcodeFlip _) m
  have hpair : Code.eval (O : ℕ →. ℕ) (.pair .left .zero) (Nat.pair c x) =
      Part.some (Nat.pair c 0) := by simp [Seq.seq]
  have htest : ∀ z : ℕ, Code.eval (O : ℕ →. ℕ) testCode (Nat.pair c z) =
      Part.some (if O (G.codeSentence (chaitinSentence Υ c z)) = 0 then 1 else 0) := fun z ↦ by
    dsimp only [testCode]
    rw [Code.eval_comp, Code.eval_comp, hsent_eval, Nat.unpair_pair, bind_some_pfun,
      Code.eval_oracle, coe_fn_apply, bind_some_pfun, hflip_eval]
  rw [Code.eval_curry, Code.eval_comp, hpair, bind_some_pfun, Code.eval_rfind']
  have hpred : (fun n : ℕ ↦ (fun m : ℕ ↦ decide (m = 0)) <$>
      Code.eval (O : ℕ →. ℕ) testCode (Nat.pair c (n + 0))) =
      fun n : ℕ ↦ Part.some (decide (O (G.codeSentence (chaitinSentence Υ c n)) ≠ 0)) := by
    funext n; rw [Nat.add_zero, htest n, Part.map_eq_map, Part.map_some]
    by_cases h0 : O (G.codeSentence (chaitinSentence Υ c n)) = 0 <;> simp [h0]
  rw [hpred]
  ext u; simp

/-- **Footnote 2 (positive clause)**: for every fixed constant `c : ℕ`, the search function
`x ↦ min z : O(⌜⟨⟨K^Υ(z̄) > c̄⟩⟩⌝) ≠ 0` is partial recursive relative to `O`. -/
theorem recursiveIn_min_chaitinSentence (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (O : ℕ → ℕ) (c : ℕ) :
    Nat.RecursiveIn {(O : ℕ →. ℕ)}
      (fun _ : ℕ ↦ Nat.rfind fun z ↦
        Part.some (decide (O (G.codeSentence (chaitinSentence Υ c z)) ≠ 0))) := by
  obtain ⟨searchCode, hsearch⟩ := exists_chaitinSearchCode G Υ
  exact Code.exists_code.mpr ⟨Code.curry searchCode c, funext fun x ↦ hsearch O c x⟩

/-- **Footnote 2 (uncomputability clause)**: for every total oracle `O : ℕ → ℕ`, the unary
complexity function `z ↦ kolmogorovChaitinComplexity O z` is not `O`-computable. -/
theorem not_recursiveIn_kolmogorovChaitinComplexity (O : ℕ → ℕ) :
    ¬ Nat.RecursiveIn {(O : ℕ →. ℕ)} (kolmogorovChaitinComplexity O : ℕ →. ℕ) := by
  classical
  intro hrec
  obtain ⟨pK, hpK⟩ := Code.exists_code.mp hrec
  have hgt : Primrec fun p : ℕ ↦ if p.unpair.1 < p.unpair.2 then (0 : ℕ) else 1 :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1)
  obtain ⟨codeGt, hcodeGt⟩ :=
    Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.mp hgt.to_comp.partrec)
  let testK : Code := .comp codeGt (.pair .left (.comp pK .right))
  let searchK : Code := .comp (.rfind' testK) (.pair .left .zero)
  obtain ⟨p₀, hp₀⟩ := Code.fixed_point
    (Code.primrec₂_curry.comp (Primrec.const searchK) Primrec.encode).to_comp
  let c : ℕ := Encodable.encode p₀
  have hex : ∃ z : ℕ, z ≤ c + 1 ∧ c < kolmogorovChaitinComplexity O z := by
    by_contra hnone; push Not at hnone
    let g : Fin (c + 2) → Fin (c + 1) := fun z ↦
      ⟨kolmogorovChaitinComplexity O z.val, Nat.lt_succ_of_le (hnone z.val (by omega))⟩
    have hg_inj : Function.Injective g := fun z₁ z₂ heq ↦ by
      have hk : kolmogorovChaitinComplexity O z₁.val = kolmogorovChaitinComplexity O z₂.val :=
        congrArg Fin.val heq
      have h₁ := mem_eval_kolmogorovChaitinComplexity O z₁.val
      have h₂ := mem_eval_kolmogorovChaitinComplexity O z₂.val
      rw [hk] at h₁; exact Fin.ext (Part.mem_unique h₁ h₂)
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard; omega
  let u : ℕ := Nat.find hex
  have hu_gt : c < kolmogorovChaitinComplexity O u := (Nat.find_spec hex).2
  have hlt : ∀ z < u, ¬ (c < kolmogorovChaitinComplexity O z) := fun z hz hgtz ↦
    Nat.find_min hex hz ⟨(le_of_lt hz).trans (Nat.find_spec hex).1, hgtz⟩
  have htest : ∀ z : ℕ, Code.eval (O : ℕ →. ℕ) testK (Nat.pair c z) =
      Part.some (if c < kolmogorovChaitinComplexity O z then 0 else 1) := fun z ↦ by
    have hr : Code.eval (O : ℕ →. ℕ) (.comp pK .right) (Nat.pair c z) =
        Part.some (kolmogorovChaitinComplexity O z) := by
      rw [Code.eval_comp, Code.eval_right, Nat.unpair_pair, bind_some_pfun, congrFun hpK z]; rfl
    have hp : Code.eval (O : ℕ →. ℕ) (.pair .left (.comp pK .right)) (Nat.pair c z) =
        Part.some (Nat.pair c (kolmogorovChaitinComplexity O z)) := by
      rw [Code.eval_pair, Code.eval_left, hr]; simp [Seq.seq]
    dsimp only [testK]
    rw [Code.eval_comp, hp, bind_some_pfun, congrFun (hcodeGt _) _, coe_fn_apply, Nat.unpair_pair]
  have hpair0 : Code.eval (O : ℕ →. ℕ) (.pair .left .zero) (Nat.pair c 0) =
      Part.some (Nat.pair c 0) := by simp [Seq.seq]
  have hpred : (fun n : ℕ ↦ (fun m : ℕ ↦ decide (m = 0)) <$>
      Code.eval (O : ℕ →. ℕ) testK (Nat.pair c (n + 0))) =
      fun n : ℕ ↦ Part.some (decide (c < kolmogorovChaitinComplexity O n)) := by
    funext n; rw [Nat.add_zero, htest n, Part.map_eq_map, Part.map_some]
    by_cases hn : c < kolmogorovChaitinComplexity O n <;> simp [hn]
  have hu_mem : u ∈ Code.eval (O : ℕ →. ℕ) (Denumerable.ofNat Code c) 0 := by
    rw [show Denumerable.ofNat Code c = p₀ from Denumerable.ofNat_encode p₀, ← hp₀ O]
    dsimp only [searchK]
    rw [Code.eval_curry, Code.eval_comp, hpair0, bind_some_pfun, Code.eval_rfind', hpred,
      Part.mem_map_iff]
    exact ⟨u, Nat.mem_rfind.mpr ⟨by simp [hu_gt], fun {z} hz ↦ by simp [hlt z hz]⟩, Nat.add_zero u⟩
  exact absurd (kolmogorovChaitinComplexity_le_of_mem_eval hu_mem) (not_le_of_gt hu_gt)

private theorem exists_chaitinFixedPoint (G : GodelCoding LArith)
    (Υ : LArith.BoundedFormula Empty 1) :
    ∃ c : ℕ, ∀ (O : ℕ → ℕ) (u : ℕ),
      u ∈ Code.eval (O : ℕ →. ℕ) (Denumerable.ofNat Code c) 0 ↔
        O (G.codeSentence (chaitinSentence Υ c u)) ≠ 0 ∧
          ∀ z < u, O (G.codeSentence (chaitinSentence Υ c z)) = 0 := by
  obtain ⟨searchCode, hsearch⟩ := exists_chaitinSearchCode G Υ
  obtain ⟨p₀, hp₀⟩ := Code.fixed_point
    (Code.primrec₂_curry.comp (Primrec.const searchCode) Primrec.encode).to_comp
  refine ⟨Encodable.encode p₀, fun O u ↦ ?_⟩
  rw [Denumerable.ofNat_encode, ← hp₀ O, hsearch O (Encodable.encode p₀) 0]
  refine ⟨fun h ↦ ?_,
    fun ⟨h1, h2⟩ ↦ Nat.mem_rfind.mpr ⟨by simp [h1], fun {z} hz ↦ by simp [h2 z hz]⟩⟩
  obtain ⟨h1, h2⟩ := Nat.mem_rfind.mp h
  exact ⟨by simpa using h1, fun z hz ↦ by simpa using h2 hz⟩

/-- Kleene fixed-point program index $\mathfrak{c} \in \mathbb{N}$ such that, for every total
oracle `O`, program $\mathfrak{c}$ on input `0` searches for the least $z$ with
`O (G.codeSentence (chaitinSentence Υ c z)) ≠ 0`. -/
@[no_expose]
noncomputable def chaitinFixedPointIndex
    (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) : ℕ :=
  (exists_chaitinFixedPoint G Υ).choose

/-- Semantic fixed-point specification of `chaitinFixedPointIndex G Υ` across all total oracles
`O : ℕ → ℕ`. -/
theorem mem_eval_chaitinFixedPoint_iff
    (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) (O : ℕ → ℕ) (u : ℕ) :
    u ∈ TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ)
        (Denumerable.ofNat TauCeti.Oracle.Single.Code (chaitinFixedPointIndex G Υ)) 0 ↔
      O (G.codeSentence (chaitinSentence Υ (chaitinFixedPointIndex G Υ) u)) ≠ 0 ∧
        ∀ z < u, O (G.codeSentence (chaitinSentence Υ (chaitinFixedPointIndex G Υ) z)) = 0 :=
  (exists_chaitinFixedPoint G Υ).choose_spec O u

private lemma realize_substLast_strictQuoteTerm_iff {M : Type*} [LArith.Structure M]
    (G : GodelCoding LArith) (Υ : LArith.BoundedFormula Empty 1) (σ : LArith.Sentence) :
    M ⊨ Υ.substLast (strictQuoteTerm G σ) ↔
      Υ.Realize Empty.elim ![StrictArithmetic.evalNumeral M (G.codeSentence σ)] := by
  have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  rw [Sentence.Realize, Formula.Realize, hv, BoundedFormula.realize_substLast,
    fin_snoc_default1, realize_strictQuoteTerm]

/-- **Shared Chaitin Finite-Truth Contradiction**: no model `M ⊨ robinsonQLt` can satisfy the
Tarski biconditional $\Upsilon(\overline{\ulcorner A_z \urcorner}) \leftrightarrow A_z$
simultaneously for all $z \le \mathfrak{c} + 1$, where $A_z$ is
`chaitinSentence Υ (chaitinFixedPointIndex G Υ) z`. -/
theorem chaitin_contradiction_of_finite_truth (M : Type*)
    [Language.strictArithmetic.Structure M] [M ⊨ StrictArithmetic.robinsonQLt]
    (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1)
    (hTruth : ∀ z ≤ chaitinFixedPointIndex G Υ + 1,
      M ⊨ Υ.substLast (strictQuoteTerm G
          (chaitinSentence Υ (chaitinFixedPointIndex G Υ) z)) ↔
        M ⊨ chaitinSentence Υ (chaitinFixedPointIndex G Υ) z) :
    False := by
  classical
  let c : ℕ := chaitinFixedPointIndex G Υ
  let A : ℕ → LArith.Sentence := chaitinSentence Υ c
  have hex : ∃ z : ℕ, z ≤ c + 1 ∧ M ⊨ A z := by
    by_contra hnone
    have hall : ∀ z : Fin (c + 2), ∃ i : Fin (c + 1),
        (chaitinCompFormula Υ).Realize Empty.elim
          ![StrictArithmetic.evalNumeral M i.val, StrictArithmetic.evalNumeral M z.val] := by
      intro z
      have hnotA : ¬ M ⊨ A z.val := fun hz ↦ hnone ⟨z.val, Nat.le_of_lt_succ z.isLt, hz⟩
      rw [realize_chaitinSentence_iff] at hnotA; push Not at hnotA
      obtain ⟨i, hi, hcomp⟩ := hnotA; exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, hcomp⟩
    let g : Fin (c + 2) → Fin (c + 1) := fun z ↦ (hall z).choose
    have hg_inj : Function.Injective g := by
      intro z₁ z₂ heq
      have h₁ := (hall z₁).choose_spec
      have h₂ := (hall z₂).choose_spec
      change (chaitinCompFormula Υ).Realize Empty.elim
        ![StrictArithmetic.evalNumeral M (g z₁).val, StrictArithmetic.evalNumeral M z₁.val] at h₁
      change (chaitinCompFormula Υ).Realize Empty.elim
        ![StrictArithmetic.evalNumeral M (g z₂).val, StrictArithmetic.evalNumeral M z₂.val] at h₂
      rw [heq] at h₁
      exact Fin.ext
        (StrictArithmetic.evalNumeral_injective (chaitinCompFormula_unique Υ _ _ _ h₁ h₂))
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard; omega
  let u : ℕ := Nat.find hex
  obtain ⟨hu_le, hu_true⟩ := Nat.find_spec hex
  have hu_oracle : formulaOracle M Υ (G.codeSentence (A u)) ≠ 0 := by
    rw [formulaOracle_ne_zero_iff, ← realize_substLast_strictQuoteTerm_iff, hTruth u hu_le]
    exact hu_true
  have hlt_oracle : ∀ z < u, formulaOracle M Υ (G.codeSentence (A z)) = 0 := by
    intro z hz
    have hz_le : z ≤ c + 1 := le_trans (le_of_lt hz) hu_le
    rw [formulaOracle_eq_zero_iff, ← realize_substLast_strictQuoteTerm_iff, hTruth z hz_le]
    exact fun hzA ↦ Nat.find_min hex hz ⟨hz_le, hzA⟩
  have hu_eval : u ∈ Code.eval (formulaOracle M Υ : ℕ →. ℕ) (Denumerable.ofNat Code c) 0 :=
    (mem_eval_chaitinFixedPoint_iff G Υ (formulaOracle M Υ) u).mpr ⟨hu_oracle, hlt_oracle⟩
  exact ((realize_chaitinSentence_iff M Υ c u).mp hu_true c le_rfl)
    (realize_chaitinCompFormula_of_mem_eval M Υ hu_eval)
end ChaitinFixedPoint

/-! ### 5. Truth Undefinability & Weak Diagonal -/
section MainPropositions
/-- **Gödel–Tarski Truth-Undefinability Theorem (, semantic form)**:
for every Gödel coding `G` and unary formula `Υ`, `robinsonQLt ∪ tarskiTruthSetStrict G Υ` has
no model. -/
theorem not_isSatisfiable_robinsonQLt_union_tarskiTruthSetStrict
    (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    ¬ (StrictArithmetic.robinsonQLt ∪ tarskiTruthSetStrict G Υ).IsSatisfiable := by
  rintro ⟨M⟩
  have hMQ : M ⊨ StrictArithmetic.robinsonQLt := M.is_model.mono Set.subset_union_left
  refine chaitin_contradiction_of_finite_truth M G Υ fun z _ ↦ ?_
  let σ := chaitinSentence Υ (chaitinFixedPointIndex G Υ) z
  exact (Sentence.realize_iff M).mp (Theory.realize_sentence_of_mem
    (StrictArithmetic.robinsonQLt ∪ tarskiTruthSetStrict G Υ) (Set.subset_union_right ⟨σ, rfl⟩))

/-- **Gödel–Tarski Truth-Undefinability Theorem**:
for every Gödel coding `G` and unary formula `Υ`, Robinson's arithmetic `robinsonQLt` is
syntactically inconsistent with `tarskiTruthSetStrict G Υ`. -/
theorem tarski_undefinability_chaitin (G : GodelCoding Language.strictArithmetic)
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Theory.Provable (StrictArithmetic.robinsonQLt ∪ tarskiTruthSetStrict G Υ)
      (⊥ : Language.strictArithmetic.Sentence) := by
  by_contra hnot
  exact not_isSatisfiable_robinsonQLt_union_tarskiTruthSetStrict G Υ
    ((Theory.isSatisfiable_iff_not_provable_bot _).mpr hnot)

/-- Semantic undefinability of truth in every model `M ⊨ robinsonQLt`: no unary formula `Υ`
satisfies `M ⊨ Υ(⌜σ⌝) ↔ M ⊨ σ` for all sentences `σ`. -/
theorem not_exists_truthFormula_of_models_robinsonQLt (M : Type*)
    [Language.strictArithmetic.Structure M] [M ⊨ StrictArithmetic.robinsonQLt]
    (G : GodelCoding Language.strictArithmetic) :
    ¬ ∃ Υ : Language.strictArithmetic.BoundedFormula Empty 1,
      ∀ σ : Language.strictArithmetic.Sentence,
        M ⊨ Υ.substLast (strictQuoteTerm G σ) ↔ M ⊨ σ := by
  rintro ⟨Υ, hΥ⟩; exact chaitin_contradiction_of_finite_truth M G Υ fun z _ ↦ hΥ _

/-- **Explicit Chaitin Disjunction for the Weak Syntactic Diagonal Lemma**:
setting $\Upsilon := \neg \Lambda$ and
$\mathfrak{c} := \mathrm{chaitinFixedPointIndex}\ G\ (\neg\Lambda)$, Robinson's arithmetic
`robinsonQLt` proves the finite disjunction
$\bigvee_{i \le \mathfrak{c}+1} (\Lambda(\overline{\ulcorner A_i \urcorner}) \leftrightarrow A_i)$
where $A_i = \langle\langle \mathscr{K}^{\neg\Lambda}(\overline{i}) > \overline{\mathfrak{c}}
\rangle\rangle$. -/
theorem provable_chaitin_weak_diagonal (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    let c := chaitinFixedPointIndex G (∼Λ)
    let l := (List.range (c + 2)).map (chaitinSentence (∼Λ) c)
    Theory.Provable StrictArithmetic.robinsonQLt
      (BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (strictQuoteTerm G A) ⇔ A)) := by
  dsimp only
  let c := chaitinFixedPointIndex G (∼Λ)
  let l := (List.range (c + 2)).map (chaitinSentence (∼Λ) c)
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]; intro M
  rw [Sentence.Realize, Formula.Realize, BoundedFormula.realize_listSup]; by_contra hnone
  refine chaitin_contradiction_of_finite_truth M G (∼Λ) fun z hz ↦ ?_
  let A := chaitinSentence (∼Λ) c z
  have hAl : A ∈ l := List.mem_map.mpr ⟨z, List.mem_range.mpr (Nat.lt_succ_of_le hz), rfl⟩
  have hnotIff : ¬ (M ⊨ (Λ.substLast (strictQuoteTerm G A) ⇔ A)) := fun hA ↦
    hnone ⟨Λ.substLast (strictQuoteTerm G A) ⇔ A, List.mem_map.mpr ⟨A, hAl, rfl⟩, hA⟩
  rw [Sentence.realize_iff] at hnotIff
  rw [realize_substLast_strictQuoteTerm_iff G (∼Λ) A, BoundedFormula.realize_not,
    ← realize_substLast_strictQuoteTerm_iff G Λ A]; tauto

/-- **Weak Syntactic Gödel–Carnap Diagonal Lemma, à la Chaitin**:
for every Gödel coding `G` and unary formula `Λ` in `Language.strictArithmetic`, there exist
finitely many sentences `l` such that `robinsonQLt` proves
$\bigvee_{A \in l} (\Lambda(\overline{\ulcorner A \urcorner}) \leftrightarrow A)$. -/
theorem weak_diagonal_lemma_chaitin (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    ∃ l : List Language.strictArithmetic.Sentence,
      Theory.Provable StrictArithmetic.robinsonQLt
        (BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (strictQuoteTerm G A) ⇔ A)) :=
  ⟨_, provable_chaitin_weak_diagonal G Λ⟩

/-- Concrete intended-domain non-vacuity check on `ℕ` for
`standardGodelCoding Language.strictArithmetic`: `ℕ` models `robinsonQLt` (hence `robinsonQLt` is
consistent), `ℕ` admits no unary truth formula, every `tarskiTruthSetStrict` extension of
`robinsonQLt` derives `⊥`, and every unary formula `Λ` admits a finite fixed-point disjunction
provable in `robinsonQLt`. -/
theorem chaitin_standard_witness :
    let G := standardGodelCoding Language.strictArithmetic
    (ℕ ⊨ StrictArithmetic.robinsonQLt) ∧
      ¬ Theory.Provable StrictArithmetic.robinsonQLt (⊥ : Language.strictArithmetic.Sentence) ∧
      (¬ ∃ Υ : Language.strictArithmetic.BoundedFormula Empty 1,
        ∀ σ : Language.strictArithmetic.Sentence,
          ℕ ⊨ Υ.substLast (strictQuoteTerm G σ) ↔ ℕ ⊨ σ) ∧
      (∀ Υ : Language.strictArithmetic.BoundedFormula Empty 1,
        Theory.Provable (StrictArithmetic.robinsonQLt ∪ tarskiTruthSetStrict G Υ)
          (⊥ : Language.strictArithmetic.Sentence)) ∧
      (∀ Λ : Language.strictArithmetic.BoundedFormula Empty 1,
        ∃ l : List Language.strictArithmetic.Sentence,
          Theory.Provable StrictArithmetic.robinsonQLt
            (BoundedFormula.listSup (l.map fun A ↦ Λ.substLast (strictQuoteTerm G A) ⇔ A))) :=
  let G := standardGodelCoding Language.strictArithmetic
  ⟨Nat.models_robinsonQLt,
    (Theory.isSatisfiable_iff_not_provable_bot _).mp StrictArithmetic.robinsonQLt_isSatisfiable,
    not_exists_truthFormula_of_models_robinsonQLt ℕ G, tarski_undefinability_chaitin G,
    weak_diagonal_lemma_chaitin G⟩
end MainPropositions

end Papers.arxiv_2210_04502
