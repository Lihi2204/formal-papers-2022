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

public import PaperLib.ModelTheory.Decidability.RosserGuard
public import Papers.arxiv_2210_04502.Coding

/-!
# Constructive Strong Syntactic Gödel–Carnap Diagonal Lemma

Constructive proof of the strong syntactic Gödel–Carnap Diagonal Lemma over Robinson's arithmetic
$Q$ (`FirstOrder.StrictArithmetic.robinsonQLt`) in the language of strict arithmetic
$\{0, 1, <, +, \times\}$ (`FirstOrder.Language.strictArithmetic`) from Section 4 (Appendix) of
Saeed Salehi, *A Reunion of Gödel, Tarski, Carnap, and Rosser* (`arXiv:2210.04502v1`).

For $m, n \in \mathbb{N}$ and a Gödel coding $G$ on `Language.strictArithmetic`, the sentence
$\boldsymbol{\delta}(\overline{m}, \overline{n})$ (`deltaSentence G m n`) asserts
$\forall x\,[\varphi(x) \leftrightarrow x = \overline{n}]$ when $m = \ulcorner \varphi \urcorner$
is the code of a unary formula $\varphi(x)$. Given any unary formula $\Lambda(x)$, we construct a
binary formula $\boldsymbol{\sigma}(x, y)$ (`constructiveDiagFormula G`) strongly representing the
partial diagonal function in `robinsonQLt`, form the auxiliary formulas $\zeta(x, y)$, $\tau(y)$,
and $\kappa(x)$, and effectively compute $m = \ulcorner \kappa \urcorner$ and
$n = \ulcorner \tau \urcorner$ (`constructiveDiagonalWitness G Λ`, with total computable extractors
`constructiveDiagonalFromExpr G` and `constructiveDiagonalFromCode G` and partial recursive
extractor `constructiveDiagonalPartrec G` on `G`-codes) such that
$$Q \vdash \boldsymbol{\delta}(\overline{m}, \overline{n}) \leftrightarrow
  \Lambda\bigl(\overline{\ulcorner \boldsymbol{\delta}(\overline{m},
  \overline{n}) \urcorner}\bigr).$$

## Main declarations

- `Papers.arxiv_2210_04502.constructiveStandardCoding`: canonical Gödel coding on
  `Language.strictArithmetic`.
- `Papers.arxiv_2210_04502.deltaSentence`, `deltaSentence_codeFormula1`,
  `deltaSentence_codeSentence`, `realize_deltaSentence_codeFormula1_nat`: the syntactic sentence
  family $\boldsymbol{\delta}(\overline{m}, \overline{n})$.
- `Papers.arxiv_2210_04502.constructiveDiagRel`, `rePred_constructiveDiagRel`,
  `constructiveDiagFormula`, `realize_constructiveDiagFormula_evalNumeral_iff`,
  `provable_constructiveDiagFormula_iff`: the partial diagonal relation and its strong functional
  representation $\boldsymbol{\sigma}(x, y)$ in `robinsonQLt`.
- `Papers.arxiv_2210_04502.constructiveZeta`, `constructiveTau`, `constructiveKappa`,
  `constructiveDiagonalWitness`, `deltaSentence_constructiveDiagonalWitness_eq`: explicit auxiliary
  formulas $\zeta(x, y)$, $\tau(y)$, $\kappa(x)$, witness pair $(m, n)$, and syntactic identity
  $\boldsymbol{\delta}(\overline{m}, \overline{n}) = \tau(\overline{n})$.
- `Papers.arxiv_2210_04502.constructiveDiagonalFromExpr`,
  `computable_constructiveDiagonalFromExpr`, `constructiveDiagonalFromCode`,
  `computable_constructiveDiagonalFromCode`, `constructiveDiagonalPartrec`,
  `partrec_constructiveDiagonalPartrec`: effective computability of $(m, n)$ from $\Lambda(x)$.
- `Papers.arxiv_2210_04502.constructiveDiagonal_provable`, `strong_syntactic_diagonal_lemma`,
  `strong_syntactic_diagonal_lemma_code`, `exists_deltaSentence_fixed_point`,
  `realize_nat_constructiveDiagonal`, `strong_syntactic_diagonal_lemma_standard`,
  `realize_deltaSentence_standard_benchmark`, `constructive_no_truth_predicate_robinsonQLt`: the
  strong syntactic Gödel–Carnap Diagonal Lemma in `robinsonQLt` and intended-domain benchmarks.

## Source correspondence (`main.tex`)

- : `deltaSentence`, `constructiveDiagRel`, `constructiveDiagFormula`,
  `constructiveZeta`, `constructiveTau`, `constructiveKappa`, `constructiveDiagonalWitness`.
- : `constructiveDiagonal_provable`, `computable_constructiveDiagonalFromExpr`,
  `computable_constructiveDiagonalFromCode`, `partrec_constructiveDiagonalPartrec`,
  `strong_syntactic_diagonal_lemma`, `strong_syntactic_diagonal_lemma_code`,
  `exists_deltaSentence_fixed_point`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04502

open FirstOrder FirstOrder.Language

attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt
/-! ### 1. Canonical Coding and Prefix Serialization Compiler on `Language.strictArithmetic` -/

section SymbolEncoding

/-- Standard Gödel coding on `Language.strictArithmetic` induced by `Encodable.encode`. -/
def constructiveStandardCoding : GodelCoding Language.strictArithmetic :=
  standardGodelCoding Language.strictArithmetic

end SymbolEncoding

section SyntaxCompiler

private abbrev SArith : Language.{0, 0} := Language.strictArithmetic
private abbrev SSym : Type := SyntaxSym Language.strictArithmetic

private lemma fin_snoc_default1 {α : Type*} (x : α) :
    Fin.snoc (default : Fin 0 → α) x = ![x] := by ext i; fin_cases i; rfl

private lemma sentence_realize_iff_empty {M : Type*} [SArith.Structure M] (φ : SArith.Sentence) :
    M ⊨ φ ↔ BoundedFormula.Realize φ Empty.elim (default : Fin 0 → M) := by
  have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  simp only [Sentence.Realize, Formula.Realize, hv]

private lemma realize_substLast_sentence {M : Type*} [SArith.Structure M]
    (φ : SArith.BoundedFormula Empty 1) (t : SArith.Term (Empty ⊕ Fin 0)) :
    M ⊨ φ.substLast t ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim (default : Fin 0 → M))] := by
  rw [sentence_realize_iff_empty, BoundedFormula.realize_substLast, fin_snoc_default1]

private lemma relabel_zero_strict {α β : Type*} (f : α → β) :
    (0 : SArith.Term α).relabel f = 0 := by
  rw [StrictArithmetic.zero_def, StrictArithmetic.zero_def]
  exact congrArg (Term.func StrictArithmetic.zeroFunc) (funext fun i ↦ i.elim0)

private lemma relabel_one_strict {α β : Type*} (f : α → β) :
    (1 : SArith.Term α).relabel f = 1 := by
  rw [StrictArithmetic.one_def, StrictArithmetic.one_def]
  exact congrArg (Term.func StrictArithmetic.oneFunc) (funext fun i ↦ i.elim0)

private lemma relabel_strictNumeralTerm {α β : Type*} (f : α → β) :
    ∀ a : ℕ, (StrictArithmetic.numeralTerm a : SArith.Term α).relabel f =
      StrictArithmetic.numeralTerm a
  | 0 => relabel_zero_strict f
  | 1 => relabel_one_strict f
  | a + 2 => by
    rw [StrictArithmetic.numeralTerm_succ_succ, StrictArithmetic.numeralTerm_succ_succ,
      StrictArithmetic.add_def, StrictArithmetic.add_def]
    change Term.func StrictArithmetic.addFunc
        (fun i ↦ (![StrictArithmetic.numeralTerm (a + 1), 1] i).relabel f) =
      Term.func StrictArithmetic.addFunc ![StrictArithmetic.numeralTerm (a + 1), 1]
    congr 1; funext i; fin_cases i
    · exact relabel_strictNumeralTerm f (a + 1)
    · exact relabel_one_strict f

private lemma realize_substIdx_zero_term {M : Type*} [SArith.Structure M] {n : ℕ} (a : ℕ)
    (t : SArith.Term (Empty ⊕ Fin (n + 1))) (xs : Fin n → M) :
    (t.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)).realize
        (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim (Fin.cons (StrictArithmetic.evalNumeral M a) xs)) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Term.substIdx_var_inr]
        simp [relabel_strictNumeralTerm, StrictArithmetic.realize_numeralTerm_eq_evalNumeral]
      · rw [Term.substIdx_var_inr]
        simp only [Fin.val_succ, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, Term.realize_var, Sum.elim_inr, Fin.cons_succ]
  | func f ts ih =>
    rw [Term.substIdx_func, Term.realize_func, Term.realize_func]
    exact congrArg (Structure.funMap f) (funext ih)

private lemma realize_substIdx_zero_aux {M : Type*} [SArith.Structure M] (a : ℕ) :
    ∀ {m : ℕ} (ψ : SArith.BoundedFormula Empty m),
      match m, ψ with
      | 0, _ => True
      | n + 1, φ => ∀ xs : Fin n → M,
          (φ.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)).Realize Empty.elim xs ↔
            φ.Realize Empty.elim (Fin.cons (StrictArithmetic.evalNumeral M a) xs)
  | 0, _ => trivial
  | n + 1, .falsum => fun _ ↦ by simp [BoundedFormula.Realize]
  | n + 1, .equal t₁ t₂ => fun xs ↦ by
    simp only [BoundedFormula.substIdx_equal, BoundedFormula.Realize,
      realize_substIdx_zero_term a _ xs]
  | n + 1, .rel R ts => fun xs ↦ by
    simp only [BoundedFormula.substIdx_rel, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (Structure.RelMap R)
      (funext fun i ↦ realize_substIdx_zero_term a (ts i) xs))
  | n + 1, .imp ψ₁ ψ₂ => fun xs ↦ by
    have ih₁ := realize_substIdx_zero_aux (M := M) a (m := n + 1) ψ₁ xs
    have ih₂ := realize_substIdx_zero_aux (M := M) a (m := n + 1) ψ₂ xs
    simp only [BoundedFormula.substIdx_imp, BoundedFormula.realize_imp, ih₁, ih₂]
  | n + 1, .all ψ => fun xs ↦ by
    simp only [BoundedFormula.substIdx_all, BoundedFormula.realize_all]
    refine forall_congr' fun b ↦ ?_
    have ih := realize_substIdx_zero_aux (M := M) a (m := n + 2) ψ (Fin.snoc xs b)
    have hcons : @Fin.cons (n + 1) (fun _ ↦ M) (StrictArithmetic.evalNumeral M a) (Fin.snoc xs b) =
        @Fin.snoc (n + 1) (fun _ ↦ M)
          (@Fin.cons n (fun _ ↦ M) (StrictArithmetic.evalNumeral M a) xs) b := by
      ext i; refine Fin.lastCases (by simp) (fun j ↦ Fin.cases (by simp) (fun k ↦ ?_) j) i
      have hk : k.castSucc.succ = k.succ.castSucc := Fin.ext (by simp)
      rw [Fin.snoc_castSucc, Fin.cons_succ, ← hk, Fin.cons_succ, Fin.snoc_castSucc]
    rwa [hcons] at ih

private lemma realize_substIdx_zero_one {M : Type*} [SArith.Structure M] (a : ℕ)
    (φ : SArith.BoundedFormula Empty 2) (x : M) :
    (φ.substIdx (Nat.zero_le 1) (StrictArithmetic.numeralTerm a)).Realize Empty.elim ![x] ↔
      φ.Realize Empty.elim ![StrictArithmetic.evalNumeral M a, x] :=
  realize_substIdx_zero_aux a (m := 2) φ ![x]

private lemma exprTerm_var_inr {k : ℕ} (i : Fin k) :
    exprTerm (.var (.inr i) : SArith.Term (Empty ⊕ Fin k)) = [.var i.val] := rfl
private lemma exprTerm_func {k m : ℕ} (f : SArith.Functions m)
    (ts : Fin m → SArith.Term (Empty ⊕ Fin k)) :
    exprTerm (.func f ts) = .func m f :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten := rfl
private lemma exprFormula_falsum {k : ℕ} :
    exprFormula (.falsum : SArith.BoundedFormula Empty k) = [.falsum] := rfl
private lemma exprFormula_equal {k : ℕ} (t₁ t₂ : SArith.Term (Empty ⊕ Fin k)) :
    exprFormula (.equal t₁ t₂) = .equal :: (exprTerm t₁ ++ exprTerm t₂) := rfl
private lemma exprFormula_rel {k m : ℕ} (R : SArith.Relations m)
    (ts : Fin m → SArith.Term (Empty ⊕ Fin k)) :
    exprFormula (.rel R ts) = .rel m R :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten := rfl
private lemma exprFormula_all {k : ℕ} (φ : SArith.BoundedFormula Empty (k + 1)) :
    exprFormula (.all φ) = .all :: exprFormula φ := rfl
private lemma exprFormula_imp_ne_falsum {k : ℕ} (ψ χ : SArith.BoundedFormula Empty k)
    (hχ : χ ≠ .falsum) : exprFormula (ψ.imp χ) = .imp :: (exprFormula ψ ++ exprFormula χ) := by
  cases χ with | falsum => exact absurd rfl hχ | _ => rfl
private lemma substIdx_eq_falsum_iff {k n : ℕ} (hk : k ≤ n) (u : SArith.Term (Empty ⊕ Fin k))
    (χ : SArith.BoundedFormula Empty (n + 1)) : χ.substIdx hk u = .falsum ↔ χ = .falsum := by
  cases χ <;> simp
private lemma substBound_eq_falsum_iff {k m : ℕ} (σ : Fin k → SArith.Term (Empty ⊕ Fin m))
    (χ : SArith.BoundedFormula Empty k) : χ.substBound σ = .falsum ↔ χ = .falsum := by
  cases χ with
  | falsum => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | _ => exact ⟨(fun h ↦ by cases h), (fun h ↦ by cases h)⟩

private def exprNumeral : ℕ → List SSym
  | 0 => [.func 0 StrictArithmetic.zeroFunc] | 1 => [.func 0 StrictArithmetic.oneFunc]
  | a + 2 => .func 2 StrictArithmetic.addFunc ::
      (exprNumeral (a + 1) ++ [.func 0 StrictArithmetic.oneFunc])

private lemma exprNumeral_eq_exprTerm {k : ℕ} :
    ∀ a : ℕ, exprNumeral a = exprTerm (StrictArithmetic.numeralTerm a : SArith.Term (Empty ⊕ Fin k))
  | 0 => by rw [exprNumeral, StrictArithmetic.numeralTerm_zero, StrictArithmetic.zero_def]; rfl
  | 1 => by rw [exprNumeral, StrictArithmetic.numeralTerm_one, StrictArithmetic.one_def]; rfl
  | a + 2 => by
    rw [exprNumeral, StrictArithmetic.numeralTerm_succ_succ, StrictArithmetic.add_def]
    change _ = exprTerm (Term.func StrictArithmetic.addFunc
      ![StrictArithmetic.numeralTerm (a + 1), 1])
    rw [exprTerm_func, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [← exprNumeral_eq_exprTerm (a + 1), StrictArithmetic.one_def]; rfl

private def substZeroSym (uExpr : List SSym) : SSym → List SSym
  | .var 0 => uExpr | .var (i + 1) => [.var i] | s => [s]

private def substZeroExpr (uExpr l : List SSym) : List SSym := l.flatMap (substZeroSym uExpr)

private lemma flatMap_flatten_ofFn {α β : Type*} {m : ℕ} (f : Fin m → List α) (g : α → List β) :
    ((List.ofFn f).flatten).flatMap g = (List.ofFn fun i ↦ (f i).flatMap g).flatten := by
  induction m with | zero => simp | succ m ih => simp [List.ofFn_succ, ih]

private lemma substZeroExpr_exprTerm {n : ℕ} (a : ℕ) (t : SArith.Term (Empty ⊕ Fin (n + 1))) :
    substZeroExpr (exprNumeral a) (exprTerm t) =
      exprTerm (t.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [exprTerm_var_inr, Term.substIdx_var_inr]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, relabel_strictNumeralTerm,
          substZeroExpr, List.flatMap_cons, List.flatMap_nil, List.append_nil, substZeroSym]
        exact exprNumeral_eq_exprTerm a
      · rw [exprTerm_var_inr, Term.substIdx_var_inr]
        simp only [Fin.val_succ, Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceDIte,
          Nat.add_sub_cancel, substZeroExpr, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          substZeroSym, exprTerm_var_inr]
  | func f ts ih =>
    rw [exprTerm_func, Term.substIdx_func, exprTerm_func]
    simp only [substZeroExpr, List.flatMap_cons, substZeroSym, List.singleton_append]
    exact congrArg (List.cons _)
      (flatMap_flatten_ofFn (fun i ↦ exprTerm (ts i)) (substZeroSym (exprNumeral a)) |>.trans
        (congrArg List.flatten (List.ofFn_inj.mpr (funext ih))))

private lemma substZeroExpr_exprFormula_aux (a : ℕ) :
    ∀ {m : ℕ} (ψ : SArith.BoundedFormula Empty m),
      match m, ψ with
      | 0, _ => True
      | n + 1, φ => substZeroExpr (exprNumeral a) (exprFormula φ) =
          exprFormula (φ.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a))
  | 0, _ => trivial
  | n + 1, .falsum => by dsimp only; rw [BoundedFormula.substIdx_falsum]; rfl
  | n + 1, .equal t₁ t₂ => by
    dsimp only; simp only [BoundedFormula.substIdx_equal, exprFormula_equal, substZeroExpr,
      List.flatMap_cons, List.flatMap_append, substZeroSym, List.singleton_append]
    rw [← substZeroExpr_exprTerm a t₁, ← substZeroExpr_exprTerm a t₂]; rfl
  | n + 1, .rel R ts => by
    dsimp only; simp only [BoundedFormula.substIdx_rel, exprFormula_rel, substZeroExpr,
      List.flatMap_cons, substZeroSym, List.singleton_append]
    exact congrArg (List.cons _)
      (flatMap_flatten_ofFn (fun i ↦ exprTerm (ts i)) (substZeroSym (exprNumeral a)) |>.trans
        (congrArg List.flatten
          (List.ofFn_inj.mpr (funext fun i ↦ substZeroExpr_exprTerm a (ts i)))))
  | n + 1, .imp ψ₁ ψ₂ => by
    dsimp only
    have ih₁ : substZeroExpr (exprNumeral a) (exprFormula ψ₁) =
        exprFormula (ψ₁.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)) :=
      substZeroExpr_exprFormula_aux a (m := n + 1) ψ₁
    have ih₂ : substZeroExpr (exprNumeral a) (exprFormula ψ₂) =
        exprFormula (ψ₂.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)) :=
      substZeroExpr_exprFormula_aux a (m := n + 1) ψ₂
    by_cases h₂ : ψ₂ = .falsum
    · subst h₂
      rw [BoundedFormula.substIdx_imp, BoundedFormula.substIdx_falsum,
        show (ψ₁ ⟹ .falsum) = ∼ψ₁ from rfl,
        show (ψ₁.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a) ⟹ .falsum) =
          ∼(ψ₁.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)) from rfl]
      simp only [exprFormula_not, substZeroExpr, List.flatMap_cons, substZeroSym,
        List.singleton_append]
      exact congrArg (List.cons .neg) ih₁
    · have h₂' : ψ₂.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a) ≠ .falsum :=
        fun h ↦ h₂ ((substIdx_eq_falsum_iff (Nat.zero_le n) _ ψ₂).mp h)
      rw [BoundedFormula.substIdx_imp, exprFormula_imp_ne_falsum _ _ h₂,
        exprFormula_imp_ne_falsum _ _ h₂']
      simp only [substZeroExpr, List.flatMap_cons, List.flatMap_append, substZeroSym,
        List.singleton_append]
      exact congrArg (List.cons .imp) (congrArg₂ List.append ih₁ ih₂)
  | n + 1, .all ψ => by
    dsimp only
    have ih : substZeroExpr (exprNumeral a) (exprFormula ψ) =
        exprFormula (ψ.substIdx (Nat.zero_le (n + 1)) (StrictArithmetic.numeralTerm a)) :=
      substZeroExpr_exprFormula_aux a (m := n + 2) ψ
    simp only [BoundedFormula.substIdx_all, exprFormula_all, substZeroExpr, List.flatMap_cons,
      substZeroSym, List.singleton_append]
    exact congrArg (List.cons .all) ih

private lemma substZeroExpr_exprFormula (a : ℕ) {n : ℕ} (φ : SArith.BoundedFormula Empty (n + 1)) :
    substZeroExpr (exprNumeral a) (exprFormula φ) =
      exprFormula (φ.substIdx (Nat.zero_le n) (StrictArithmetic.numeralTerm a)) :=
  substZeroExpr_exprFormula_aux a (m := n + 1) φ

private def shiftVarSym : SSym → SSym | .var i => .var (i + 1) | s => s

private lemma map_shiftVarSym_flatten_ofFn {m : ℕ} (f : Fin m → List SSym) :
    ((List.ofFn f).flatten).map shiftVarSym =
      (List.ofFn fun i ↦ (f i).map shiftVarSym).flatten := by
  induction m with | zero => simp | succ m ih => simp [List.ofFn_succ, ih]

private lemma shiftVarSym_exprTerm {d : ℕ}
    (σ : Fin (d + 1) → SArith.Term (Empty ⊕ Fin (d + 2)))
    (hσ : ∀ i : Fin (d + 1), σ i = Term.var (.inr i.succ))
    (t : SArith.Term (Empty ⊕ Fin (d + 1))) :
    (exprTerm t).map shiftVarSym = exprTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  induction t with
  | var x => rcases x with e | i; · exact e.elim
             · simp [exprTerm_var_inr, shiftVarSym, hσ i]
  | func f ts ih =>
    simp only [Term.subst, exprTerm_func, List.map_cons, shiftVarSym]
    exact congrArg (List.cons _)
      (map_shiftVarSym_flatten_ofFn (fun i ↦ exprTerm (ts i)) |>.trans
        (congrArg List.flatten (List.ofFn_inj.mpr (funext ih))))

private lemma shiftVarSym_exprFormula_aux :
    ∀ {m : ℕ} (ψ : SArith.BoundedFormula Empty m),
      match m, ψ with
      | 0, _ => True
      | d + 1, φ => ∀ σ : Fin (d + 1) → SArith.Term (Empty ⊕ Fin (d + 2)),
          (∀ i : Fin (d + 1), σ i = Term.var (.inr i.succ)) →
          (exprFormula φ).map shiftVarSym = exprFormula (φ.substBound σ)
  | 0, _ => trivial
  | d + 1, .falsum => fun _ _ ↦ rfl
  | d + 1, .equal t₁ t₂ => fun σ hσ ↦ by
    change (exprFormula (.equal t₁ t₂)).map shiftVarSym =
      exprFormula (.equal (t₁.subst _) (t₂.subst _))
    simp only [exprFormula_equal, List.map_cons, List.map_append, shiftVarSym]
    rw [← shiftVarSym_exprTerm σ hσ t₁, ← shiftVarSym_exprTerm σ hσ t₂]
  | d + 1, .rel R ts => fun σ hσ ↦ by
    change (exprFormula (.rel R ts)).map shiftVarSym =
      exprFormula (.rel R fun i ↦ (ts i).subst (Sum.elim (Term.var ∘ Sum.inl) σ))
    simp only [exprFormula_rel, List.map_cons, shiftVarSym]
    exact congrArg (List.cons _)
      (map_shiftVarSym_flatten_ofFn (fun i ↦ exprTerm (ts i)) |>.trans
        (congrArg List.flatten
          (List.ofFn_inj.mpr (funext fun i ↦ shiftVarSym_exprTerm σ hσ (ts i)))))
  | d + 1, .imp ψ₁ ψ₂ => fun σ hσ ↦ by
    have ih₁ := shiftVarSym_exprFormula_aux (m := d + 1) ψ₁ σ hσ
    have ih₂ := shiftVarSym_exprFormula_aux (m := d + 1) ψ₂ σ hσ
    by_cases h₂ : ψ₂ = .falsum
    · subst h₂
      change (exprFormula (∼ψ₁)).map shiftVarSym = exprFormula (∼(ψ₁.substBound σ))
      simp only [exprFormula_not, List.map_cons, shiftVarSym]; exact congrArg (List.cons .neg) ih₁
    · have h₂' : ψ₂.substBound σ ≠ .falsum := fun h ↦ h₂ ((substBound_eq_falsum_iff σ ψ₂).mp h)
      rw [show (ψ₁.imp ψ₂).substBound σ = (ψ₁.substBound σ).imp (ψ₂.substBound σ) from rfl,
        exprFormula_imp_ne_falsum _ _ h₂, exprFormula_imp_ne_falsum _ _ h₂']
      simp only [List.map_cons, List.map_append, shiftVarSym]
      exact congrArg (List.cons .imp) (congrArg₂ List.append ih₁ ih₂)
  | d + 1, .all ψ => fun σ hσ ↦ by
    change (exprFormula ψ.all).map shiftVarSym = exprFormula (ψ.substBound _).all
    simp only [exprFormula_all, List.map_cons, shiftVarSym]
    refine congrArg (List.cons .all) (shiftVarSym_exprFormula_aux (m := d + 2) ψ _ fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]; exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))
    · rw [Fin.snoc_castSucc, hσ j]; exact congrArg (Term.var ∘ Sum.inr) (Fin.ext (by simp))

private lemma exprFormula_substBound_var1 (Λ : SArith.BoundedFormula Empty 1) :
    exprFormula (Λ.substBound ![(&1 : SArith.Term (Empty ⊕ Fin 2))]) =
      (exprFormula Λ).map shiftVarSym :=
  (shiftVarSym_exprFormula_aux (m := 1) Λ ![(&1 : SArith.Term (Empty ⊕ Fin 2))]
    fun i ↦ by fin_cases i; rfl).symm

private def exprImp (l₁ l₂ : List SSym) : List SSym :=
  if l₂ = [.falsum] then .neg :: l₁ else .imp :: (l₁ ++ l₂)

private lemma exprImp_exprFormula {k : ℕ} (φ₁ φ₂ : SArith.BoundedFormula Empty k) :
    exprImp (exprFormula φ₁) (exprFormula φ₂) = exprFormula (φ₁.imp φ₂) := by
  by_cases h₂ : φ₂ = .falsum
  · subst h₂; simp only [exprImp, exprFormula_falsum, ↓reduceIte]; exact (exprFormula_not φ₁).symm
  · have hne : exprFormula φ₂ ≠ [.falsum] := fun h ↦ h₂ (exprFormula_injective h)
    simp only [exprImp, hne, ↓reduceIte, exprFormula_imp_ne_falsum φ₁ φ₂ h₂]

private def exprIff (l₁ l₂ : List SSym) : List SSym :=
  .neg :: .imp :: (exprImp l₁ l₂ ++ (.neg :: exprImp l₂ l₁))

private lemma exprIff_exprFormula {k : ℕ} (φ₁ φ₂ : SArith.BoundedFormula Empty k) :
    exprIff (exprFormula φ₁) (exprFormula φ₂) = exprFormula (φ₁ ⇔ φ₂) := by
  have hnot_ne : ∼(φ₂.imp φ₁) ≠ .falsum := by rintro ⟨⟩
  change exprIff (exprFormula φ₁) (exprFormula φ₂) =
    exprFormula (((φ₁.imp φ₂).imp ((φ₂.imp φ₁).imp .falsum)).imp .falsum)
  rw [show (((φ₁.imp φ₂).imp ((φ₂.imp φ₁).imp .falsum)).imp .falsum) =
      ∼((φ₁.imp φ₂).imp (∼(φ₂.imp φ₁))) from rfl,
    exprFormula_not, exprFormula_imp_ne_falsum _ _ hnot_ne, exprFormula_not,
    ← exprImp_exprFormula, ← exprImp_exprFormula]
  rfl

private def codeToExprTerm (c : ℕ) : List SSym :=
  let body := c.unpair.2
  let zS := ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.zeroFunc
  let aS := ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.addFunc
  match c.unpair.1 with
  | 0 => [.var (body / 2)]
  | 1 =>
    let n := body.unpair.1
    let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    if n = 0 then
      if f = zS then [.func 0 StrictArithmetic.zeroFunc] else [.func 0 StrictArithmetic.oneFunc]
    else
      let u₀ := if _h₀ : l.getD 0 0 < c then codeToExprTerm (l.getD 0 0) else []
      let u₁ := if _h₁ : l.getD 1 0 < c then codeToExprTerm (l.getD 1 0) else []
      (if f = aS then SyntaxSym.func 2 StrictArithmetic.addFunc
        else SyntaxSym.func 2 StrictArithmetic.mulFunc) :: (u₀ ++ u₁)
  | _ => []
termination_by c

private lemma codeToExprTerm_binop {k : ℕ} (fn : SArith.Functions 2)
    (ts : Fin 2 → SArith.Term (Empty ⊕ Fin k))
    (ih : ∀ a : Fin 2, codeToExprTerm (Language.encodeTerm (ts a)) = exprTerm (ts a))
    (hfn : (if ComputableLanguage.encodeFunc fn =
        ComputableLanguage.encodeFunc StrictArithmetic.addFunc
        then SyntaxSym.func 2 StrictArithmetic.addFunc
        else SyntaxSym.func 2 StrictArithmetic.mulFunc) = .func 2 fn) :
    codeToExprTerm (Language.encodeTerm (Term.func fn ts)) = exprTerm (Term.func fn ts) := by
  let l := List.ofFn fun i : Fin 2 ↦ Language.encodeTerm (ts i)
  have hlt₀ := Language.lt_funcCode_of_mem (n := 2) (f := ComputableLanguage.encodeFunc fn)
    (l := l) (x := Language.encodeTerm (ts 0)) (by simp [l])
  have hlt₁ := Language.lt_funcCode_of_mem (n := 2) (f := ComputableLanguage.encodeFunc fn)
    (l := l) (x := Language.encodeTerm (ts 1)) (by simp [l])
  have hg₀ : l.getD 0 0 = Language.encodeTerm (ts 0) := by simp [l, List.ofFn_succ]
  have hg₁ : l.getD 1 0 = Language.encodeTerm (ts 1) := by simp [l, List.ofFn_succ]
  rw [Language.funcCode_def] at hlt₀ hlt₁
  rw [Language.encodeTerm_func, show (List.ofFn fun i ↦ Language.encodeTerm (ts i)) = l from rfl,
    Language.funcCode_def, codeToExprTerm, exprTerm_func]
  dsimp only; rw [Nat.unpair_pair]; dsimp only
  rw [Nat.unpair_pair]; dsimp only; rw [Nat.unpair_pair]; dsimp only
  rw [Denumerable.ofNat_encode, hg₀, hg₁]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hlt₀, hlt₁, ↓reduceDIte, hfn, ih 0, ih 1,
    List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

private lemma codeToExprTerm_encodeTerm {k : ℕ} (t : SArith.Term (Empty ⊕ Fin k)) :
    codeToExprTerm (Language.encodeTerm t) = exprTerm t := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rw [Language.encodeTerm_var, Language.varCode_def, codeToExprTerm, exprTerm_var_inr]
      have hdiv : Encodable.encode (Sum.inr i : Empty ⊕ Fin k) / 2 = i.val := by
        change (2 * i.val + 1) / 2 = i.val; omega
      dsimp only; rw [Nat.unpair_pair]; dsimp only; rw [hdiv]; rfl
  | @func m fn ts ih =>
    rcases fn with f | g
    · cases f with
      | zero =>
        change codeToExprTerm (Language.encodeTerm (Term.func StrictArithmetic.zeroFunc ts)) =
          exprTerm (Term.func StrictArithmetic.zeroFunc ts)
        rw [Language.encodeTerm_func, Language.funcCode_def, codeToExprTerm, exprTerm_func]
        simp [Nat.unpair_pair]
      | one =>
        change codeToExprTerm (Language.encodeTerm (Term.func StrictArithmetic.oneFunc ts)) =
          exprTerm (Term.func StrictArithmetic.oneFunc ts)
        have hne : ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.oneFunc ≠
          ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.zeroFunc := by
          rw [ne_eq, Language.encodeFunc_inj]; rintro ⟨⟩
        rw [Language.encodeTerm_func, Language.funcCode_def, codeToExprTerm, exprTerm_func]
        simp [Nat.unpair_pair, hne]
      | add => exact codeToExprTerm_binop StrictArithmetic.addFunc ts ih (by simp)
      | mul =>
        have hne : ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.mulFunc ≠
          ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.addFunc := by
          rw [ne_eq, Language.encodeFunc_inj]; rintro ⟨⟩
        exact codeToExprTerm_binop StrictArithmetic.mulFunc ts ih (by simp [hne])
    · exact Empty.elim g

private def codeToExprFormula (c : ℕ) : List SSym :=
  let body := c.unpair.2
  match c.unpair.1 with
  | 0 => [.falsum]
  | 1 => .equal :: (codeToExprTerm body.unpair.1 ++ codeToExprTerm body.unpair.2)
  | 2 =>
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    .rel 2 Language.ltSymb :: (codeToExprTerm (l.getD 0 0) ++ codeToExprTerm (l.getD 1 0))
  | 3 =>
    let u₁ := if _h₁ : body.unpair.1 < c then codeToExprFormula body.unpair.1 else []
    let u₂ := if _h₂ : body.unpair.2 < c then codeToExprFormula body.unpair.2 else []
    if body.unpair.2 = Language.falsumCode then .neg :: u₁ else .imp :: (u₁ ++ u₂)
  | 4 => .all :: (if _h : body < c then codeToExprFormula body else [])
  | _ => []
termination_by c

private lemma codeToExprFormula_encodeBoundedFormula {k : ℕ} (φ : SArith.BoundedFormula Empty k) :
    codeToExprFormula (Language.encodeBoundedFormula φ) = exprFormula φ := by
  induction φ with
  | falsum =>
    rw [Language.encodeBoundedFormula_falsum, Language.falsumCode_def, codeToExprFormula,
      exprFormula_falsum]; simp [Nat.unpair_pair]
  | equal t₁ t₂ =>
    rw [Language.encodeBoundedFormula_equal, Language.equalCode_def, codeToExprFormula,
      exprFormula_equal]; simp [Nat.unpair_pair, codeToExprTerm_encodeTerm]
  | rel R ts =>
    rcases R with e | r
    · exact Empty.elim e
    · cases r
      change codeToExprFormula (Language.encodeBoundedFormula
        (BoundedFormula.rel (Language.ltSymb : SArith.Relations 2) ts)) =
        exprFormula (BoundedFormula.rel (Language.ltSymb : SArith.Relations 2) ts)
      rw [Language.encodeBoundedFormula_rel, Language.relCode_def, codeToExprFormula,
        exprFormula_rel]
      dsimp only; rw [Nat.unpair_pair]; dsimp only
      rw [Nat.unpair_pair]; dsimp only; rw [Nat.unpair_pair]; dsimp only
      rw [Denumerable.ofNat_encode]; simp [List.ofFn_succ, codeToExprTerm_encodeTerm]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hlt₁ := Language.lt_impCode_left (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    have hlt₂ := Language.lt_impCode_right (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    rw [Language.impCode_def] at hlt₁ hlt₂
    rw [Language.encodeBoundedFormula_imp, Language.impCode_def, codeToExprFormula]
    dsimp only; rw [Nat.unpair_pair]; dsimp only; rw [Nat.unpair_pair]; dsimp only
    simp only [hlt₁, hlt₂, ↓reduceDIte, ih₁, ih₂]
    by_cases h₂ : φ₂ = .falsum
    · subst h₂; simp only [Language.encodeBoundedFormula_falsum, ↓reduceIte]
      exact (exprFormula_not φ₁).symm
    · have hne : Language.encodeBoundedFormula φ₂ ≠ Language.falsumCode := by
        rw [← Language.encodeBoundedFormula_falsum (L := SArith) (α := Empty) (k := _),
          ne_eq, Language.encodeBoundedFormula_inj]; exact h₂
      simp [hne, exprFormula_imp_ne_falsum φ₁ φ₂ h₂]
  | all ψ ih =>
    have hlt := Language.lt_allCode (Language.encodeBoundedFormula ψ)
    rw [Language.allCode_def] at hlt
    rw [Language.encodeBoundedFormula_all, Language.allCode_def, codeToExprFormula, exprFormula_all]
    dsimp only; rw [Nat.unpair_pair]; dsimp only; simp [hlt, ih]

private lemma list_getElem?_range_getD {α : Type*} (f : ℕ → List α) (c x : ℕ) :
    (((List.range c).map f)[x]?).getD [] = if x < c then f x else [] := by
  by_cases hx : x < c
  · simp [hx]
  · simp only [hx, ↓reduceIte,
      List.getElem?_eq_none (show ((List.range c).map f).length ≤ x by simp; omega),
      Option.getD_none]

private lemma computable_nat_strong_rec_list (f : ℕ → List SSym)
    {step : List (List SSym) → Option (List SSym)} (hstep : Computable step)
    (H : ∀ c, step ((List.range c).map f) = some (f c)) : Computable f :=
  (Computable.nat_strong_rec (fun (_ : PUnit.{1}) (c : ℕ) ↦ f c) (hstep.comp Computable.snd).to₂
    fun _ c ↦ H c).comp (Computable.const PUnit.unit) Computable.id

private lemma computable_exprNumeral : Computable exprNumeral := by
  have hget : Primrec₂ fun (hist : List (List SSym)) (i : ℕ) ↦ (hist[i]?).getD [] :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const [])).to₂
  have hlen : Primrec fun hist : List (List SSym) ↦ hist.length := Primrec.list_length
  have hprev := hget.comp Primrec.id (Primrec.pred.comp hlen)
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0))
      (Primrec.const ([.func 0 StrictArithmetic.zeroFunc] : List SSym))
      (Primrec.ite (Primrec.eq.comp hlen (Primrec.const 1))
        (Primrec.const ([.func 0 StrictArithmetic.oneFunc] : List SSym))
        (Primrec.list_cons.comp (Primrec.const (SyntaxSym.func 2 StrictArithmetic.addFunc))
          (Primrec.list_append.comp hprev
            (Primrec.const ([.func 0 StrictArithmetic.oneFunc] : List SSym))))))
  refine computable_nat_strong_rec_list exprNumeral hstep.to_comp fun c ↦ ?_
  simp only [List.length_map, List.length_range, id_eq, Option.some.injEq]
  rcases c with _ | _ | m <;> [rfl; rfl; simp [exprNumeral] ]

private lemma primrec₂_substZeroSym : Primrec₂ substZeroSym := by
  let Rest := (Σ n, SArith.Functions n) ⊕ (Σ n, SArith.Relations n) ⊕ Fin 5 ⊕ ℕ
  have hEqv : Primrec fun p : List SSym × SSym ↦ syntaxSymEquiv SArith p.2 :=
    primrec_syntaxSymEquiv.comp Primrec.snd
  have hInl : Primrec fun p : (List SSym × SSym) × ℕ ↦
      if p.2 = 0 then p.1.1 else [SyntaxSym.var (L := SArith) (p.2 - 1)] :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp (primrec_syntaxSym_var.comp (Primrec.pred.comp Primrec.snd))
        (Primrec.const []))
  have hInr : Primrec fun p : (List SSym × SSym) × Rest ↦ [p.1.2] :=
    Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])
  refine (Primrec.sumCasesOn hEqv hInl.to₂ hInr.to₂).to₂.of_eq fun _ s ↦ ?_
  cases s with | var i => cases i <;> rfl | _ => rfl

private lemma primrec₂_substZeroExpr : Primrec₂ substZeroExpr := by
  have hfold : Primrec fun p : List SSym × List SSym ↦
      p.2.foldr (fun s acc ↦ substZeroSym p.1 s ++ acc) ([] : List SSym) :=
    Primrec.list_foldr Primrec.snd (Primrec.const [])
      (Primrec.list_append.comp
        (primrec₂_substZeroSym.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.to₂.of_eq fun _ l ↦ ?_
  induction l with | nil => rfl | cons a t ih => simp [substZeroExpr, List.flatMap_cons, ih]

private lemma primrec_shiftVarSym : Primrec shiftVarSym := by
  let Rest := (Σ n, SArith.Functions n) ⊕ (Σ n, SArith.Relations n) ⊕ Fin 5 ⊕ ℕ
  have hInr : Primrec fun p : SSym × Rest ↦ p.1 := Primrec.fst
  refine (Primrec.sumCasesOn primrec_syntaxSymEquiv
    (primrec_syntaxSym_var.comp (Primrec.succ.comp Primrec.snd)).to₂ hInr.to₂).of_eq fun s ↦ ?_
  cases s <;> rfl

private lemma primrec₂_exprImp : Primrec₂ exprImp :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const ([.falsum] : List SSym)))
    (Primrec.list_cons.comp (Primrec.const (SyntaxSym.neg : SSym)) Primrec.fst)
    (Primrec.list_cons.comp (Primrec.const (SyntaxSym.imp : SSym))
      (Primrec.list_append.comp Primrec.fst Primrec.snd))).to₂

private lemma primrec₂_exprIff : Primrec₂ exprIff :=
  (Primrec.list_cons.comp (Primrec.const (SyntaxSym.neg : SSym))
    (Primrec.list_cons.comp (Primrec.const (SyntaxSym.imp : SSym))
      (Primrec.list_append.comp (primrec₂_exprImp.comp Primrec.fst Primrec.snd)
        (Primrec.list_cons.comp (Primrec.const (SyntaxSym.neg : SSym))
          (primrec₂_exprImp.comp Primrec.snd Primrec.fst))))).to₂

private lemma computable_codeToExprTerm : Computable codeToExprTerm := by
  let zS := ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.zeroFunc
  let aS := ComputableLanguage.encodeFunc (L := SArith) StrictArithmetic.addFunc
  have hlen : Primrec fun hist : List (List SSym) ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hn := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hf := Primrec.fst.comp (Primrec.unpair.comp hb2)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hget : Primrec₂ fun (hist : List (List SSym)) (i : ℕ) ↦ (hist[i]?).getD [] :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const [])).to₂
  have hu₀ := hget.comp Primrec.id ((Primrec.list_getD 0).comp hl (Primrec.const 0))
  have hu₁ := hget.comp Primrec.id ((Primrec.list_getD 0).comp hl (Primrec.const 1))
  have hvarB : Primrec fun hist : List (List SSym) ↦
      [SyntaxSym.var (L := SArith) (hist.length.unpair.2 / 2)] :=
    Primrec.list_cons.comp (primrec_syntaxSym_var.comp (Primrec.nat_div.comp hbody
      (Primrec.const 2))) (Primrec.const [])
  have hfunc0 := Primrec.ite (Primrec.eq.comp hf (Primrec.const zS))
    (Primrec.const ([.func 0 StrictArithmetic.zeroFunc] : List SSym))
    (Primrec.const ([.func 0 StrictArithmetic.oneFunc] : List SSym))
  have hsym2 := Primrec.ite (Primrec.eq.comp hf (Primrec.const aS))
    (Primrec.const (SyntaxSym.func 2 StrictArithmetic.addFunc : SSym))
    (Primrec.const (SyntaxSym.func 2 StrictArithmetic.mulFunc : SSym))
  have hfuncB := Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) hfunc0
    (Primrec.list_cons.comp hsym2 (Primrec.list_append.comp hu₀ hu₁))
  have hstep := Primrec.option_some.comp
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hvarB
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hfuncB (Primrec.const [])))
  refine computable_nat_strong_rec_list codeToExprTerm hstep.to_comp fun c ↦ ?_
  conv_rhs => rw [codeToExprTerm]
  simp only [List.length_map, List.length_range, id_eq, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, list_getElem?_range_getD]
    split_ifs <;> rfl
  · simp

private lemma computable_codeToExprFormula : Computable codeToExprFormula := by
  have hlen : Computable fun hist : List (List SSym) ↦ hist.length := Computable.list_length
  have htag := Computable.fst.comp (Computable.unpair.comp hlen)
  have hbody := Computable.snd.comp (Computable.unpair.comp hlen)
  have hb1 := Computable.fst.comp (Computable.unpair.comp hbody)
  have hb2 := Computable.snd.comp (Computable.unpair.comp hbody)
  have hl := (Primrec.ofNat (List ℕ)).to_comp.comp
    (Computable.snd.comp (Computable.unpair.comp hb2))
  have hget : Primrec₂ fun (hist : List (List SSym)) (i : ℕ) ↦ (hist[i]?).getD [] :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const [])).to₂
  have heqB := Primrec.list_cons.to_comp.comp (Computable.const (SyntaxSym.equal : SSym))
    (Primrec.list_append.to_comp.comp
      (computable_codeToExprTerm.comp hb1) (computable_codeToExprTerm.comp hb2))
  have hrelB := Primrec.list_cons.to_comp.comp
    (Computable.const (SyntaxSym.rel 2 Language.ltSymb : SSym))
    (Primrec.list_append.to_comp.comp
      (computable_codeToExprTerm.comp ((Primrec.list_getD 0).to_comp.comp hl (Computable.const 0)))
      (computable_codeToExprTerm.comp ((Primrec.list_getD 0).to_comp.comp hl (Computable.const 1))))
  have hu₁ := hget.to_comp.comp Computable.id hb1
  have hu₂ := hget.to_comp.comp Computable.id hb2
  have himpB := Computable.cond
    (Primrec.eq.decide.to_comp.comp hb2 (Computable.const Language.falsumCode))
    (Primrec.list_cons.to_comp.comp (Computable.const (SyntaxSym.neg : SSym)) hu₁)
    (Primrec.list_cons.to_comp.comp (Computable.const (SyntaxSym.imp : SSym))
      (Primrec.list_append.to_comp.comp hu₁ hu₂))
  have hallB := Primrec.list_cons.to_comp.comp (Computable.const (SyntaxSym.all : SSym))
    (hget.to_comp.comp Computable.id hbody)
  have hstep := Computable.option_some.comp
    (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 0))
      (Computable.const ([.falsum] : List SSym))
      (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 1)) heqB
        (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 2)) hrelB
          (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 3)) himpB
            (Computable.cond (Primrec.eq.decide.to_comp.comp htag (Computable.const 4)) hallB
              (Computable.const []))))))
  refine computable_nat_strong_rec_list codeToExprFormula hstep fun c ↦ ?_
  conv_rhs => rw [codeToExprFormula]
  simp only [Bool.cond_decide, List.length_map, List.length_range, id_eq, Option.some.injEq]
  rcases h : c.unpair.1 with _ | _ | _ | _ | _ | _
  · simp
  · simp
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, list_getElem?_range_getD]; split_ifs <;> rfl
  · simp only [Nat.reduceEqDiff, ↓reduceIte, list_getElem?_range_getD]; split_ifs <;> rfl
  · simp

private lemma computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred fun a ↦ p a ∧ q a := by
  classical
  exact (Computable.computablePred (p := fun a ↦ (decide (p a) && decide (q a)) = true)
    (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq fun _ ↦ by simp

private lemma computablePred_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a := by
  classical
  exact Computable.computablePred (p := fun a ↦ f a = g a)
    ((Primrec.eq (α := β)).decide.to_comp.comp hf hg)

private lemma rePred_exists_nat {α : Type*} [Primcodable α] {p : α × ℕ → Prop}
    (hp : ComputablePred p) : REPred fun a ↦ ∃ c : ℕ, p (a, c) := by
  classical
  have hf : Computable₂ fun (a : α) (c : ℕ) ↦ cond (decide (p (a, c))) (some ()) none :=
    (Computable.cond hp.decide (Computable.const (some ())) (Computable.const none)).to₂
  refine (Partrec.rfindOpt hf).dom_re.of_eq fun a ↦ ?_
  rw [Nat.rfindOpt_dom]
  exact ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, by cases h : decide (p (a, c)) <;> simp_all⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, (), by simp [hc]⟩⟩

end SyntaxCompiler

/-! ### 2. Sentence Family `deltaSentence` and Diagonal Representation -/

section DiagonalRepresentation

/-- Syntactic sentence $\boldsymbol{\delta}(\overline{m}, \overline{n})$ associated with a Gödel
coding `G` on `Language.strictArithmetic`: when `m = G.codeFormula1 φ` for a unary formula `φ(x)`,
returns $\forall x\,[\varphi(x) \leftrightarrow x = \overline{n}]$, and `⊥` otherwise. -/
noncomputable def deltaSentence (G : GodelCoding Language.strictArithmetic) (m n : ℕ) :
    Language.strictArithmetic.Sentence := by
  classical
  exact if h : ∃ φ : Language.strictArithmetic.BoundedFormula Empty 1, G.codeFormula1 φ = m
    then ∀' (h.choose ⇔ (&0 =' StrictArithmetic.numeralTerm n)) else ⊥

/-- Definitional equation unfolding `deltaSentence`. -/
theorem deltaSentence_def (G : GodelCoding Language.strictArithmetic) (m n : ℕ) :
    deltaSentence G m n = by
      classical
      exact if h : ∃ φ : Language.strictArithmetic.BoundedFormula Empty 1, G.codeFormula1 φ = m
        then ∀' (h.choose ⇔ (&0 =' StrictArithmetic.numeralTerm n)) else ⊥ := rfl

@[simp, grind =]
theorem deltaSentence_codeFormula1 (G : GodelCoding Language.strictArithmetic)
    (φ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) :
    deltaSentence G (G.codeFormula1 φ) n = ∀' (φ ⇔ (&0 =' StrictArithmetic.numeralTerm n)) := by
  classical
  have hex : ∃ ψ, G.codeFormula1 ψ = G.codeFormula1 φ := ⟨φ, rfl⟩
  simp only [deltaSentence, hex, ↓reduceDIte]
  rw [G.codeFormula1_injective hex.choose_spec]

/-- Whenever `m` is not in the range of `G.codeFormula1`, `deltaSentence G m n = ⊥`. -/
theorem deltaSentence_of_forall_ne (G : GodelCoding Language.strictArithmetic) {m : ℕ} (n : ℕ)
    (hm : ∀ φ : Language.strictArithmetic.BoundedFormula Empty 1, G.codeFormula1 φ ≠ m) :
    deltaSentence G m n = ⊥ := by
  classical
  have hnot : ¬ ∃ φ, G.codeFormula1 φ = m := fun ⟨φ, hφ⟩ ↦ hm φ hφ
  simp only [deltaSentence, hnot, ↓reduceDIte]

@[simp, grind =]
theorem deltaSentence_codeSentence (G : GodelCoding Language.strictArithmetic)
    (σ : Language.strictArithmetic.Sentence) (n : ℕ) :
    deltaSentence G (G.codeSentence σ) n = ⊥ :=
  deltaSentence_of_forall_ne G n fun φ hEq ↦ G.codeSentence_ne_codeFormula1 σ φ hEq.symm

/-- Over the standard model `ℕ`, `deltaSentence G (G.codeFormula1 φ) n` holds if and only if `φ(x)`
defines the single natural number `n`. -/
theorem realize_deltaSentence_codeFormula1_nat (G : GodelCoding Language.strictArithmetic)
    (φ : Language.strictArithmetic.BoundedFormula Empty 1) (n : ℕ) :
    (ℕ ⊨ deltaSentence G (G.codeFormula1 φ) n) ↔
      ∀ x : ℕ, φ.Realize Empty.elim ![x] ↔ x = n := by
  rw [deltaSentence_codeFormula1, sentence_realize_iff_empty]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    StrictArithmetic.realize_numeralTerm, Nat.cast_id, fin_snoc_default1, Matrix.cons_val_zero]

/-- Partial functional relation of syntactic diagonalization under Gödel coding `G`, pairing the
code `a = G.codeFormula1 α` of each unary formula `α(x)` with `G.codeSentence (α(ā))`. -/
def constructiveDiagRel (G : GodelCoding Language.strictArithmetic) (a b : ℕ) : Prop :=
  ∃ α : Language.strictArithmetic.BoundedFormula Empty 1,
    G.codeFormula1 α = a ∧ G.codeSentence (α.substLast (StrictArithmetic.numeralTerm a)) = b

/-- Definitional equation unfolding `constructiveDiagRel`. -/
theorem constructiveDiagRel_def (G : GodelCoding Language.strictArithmetic) (a b : ℕ) :
    constructiveDiagRel G a b =
      (∃ α : Language.strictArithmetic.BoundedFormula Empty 1,
        G.codeFormula1 α = a ∧
          G.codeSentence (α.substLast (StrictArithmetic.numeralTerm a)) = b) := rfl

@[simp, grind =]
theorem constructiveDiagRel_iff (G : GodelCoding Language.strictArithmetic) (a b : ℕ) :
    constructiveDiagRel G a b ↔
      ∃ α : Language.strictArithmetic.BoundedFormula Empty 1,
        G.codeFormula1 α = a ∧
          G.codeSentence (α.substLast (StrictArithmetic.numeralTerm a)) = b := Iff.rfl

/-- Diagonal evaluation on the code of a unary formula `α`. -/
theorem constructiveDiagRel_codeFormula1 (G : GodelCoding Language.strictArithmetic)
    (α : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveDiagRel G (G.codeFormula1 α)
      (G.codeSentence (α.substLast (StrictArithmetic.numeralTerm (G.codeFormula1 α)))) :=
  ⟨α, rfl, rfl⟩

/-- Single-valuedness of `constructiveDiagRel G`. -/
theorem constructiveDiagRel_unique (G : GodelCoding Language.strictArithmetic) {a b₁ b₂ : ℕ}
    (h₁ : constructiveDiagRel G a b₁) (h₂ : constructiveDiagRel G a b₂) : b₁ = b₂ := by
  obtain ⟨α₁, rfl, rfl⟩ := h₁; obtain ⟨α₂, hEq, rfl⟩ := h₂; rw [G.codeFormula1_injective hEq]

/-- The partial diagonal relation `constructiveDiagRel G` is computably enumerable (`REPred`). -/
theorem rePred_constructiveDiagRel (G : GodelCoding Language.strictArithmetic) :
    REPred fun p : ℕ × ℕ ↦ constructiveDiagRel G p.1 p.2 := by
  let ctx0 : SyntaxSym Language.strictArithmetic := .ctx 0
  have hvalid : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
      Language.isBoundedFormulaCode Language.strictArithmetic 1 q.2 := by
    classical
    exact Computable.computablePred
      ((Language.computablePred_isBoundedFormulaCode Language.strictArithmetic).decide.comp
        ((Computable.const 1).pair Computable.snd))
  have hcode1 : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
      G.toNat (ctx0 :: codeToExprFormula q.2) = q.1.1 :=
    computablePred_eq (G.computable_toNat.comp (Primrec.list_cons.to_comp.comp
      (Computable.const ctx0) (computable_codeToExprFormula.comp Computable.snd)))
      (Computable.fst.comp Computable.fst)
  have hcodeS : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦
      G.toNat (substZeroExpr (exprNumeral q.1.1) (codeToExprFormula q.2)) = q.1.2 :=
    computablePred_eq (G.computable_toNat.comp (primrec₂_substZeroExpr.to_comp.comp
      (computable_exprNumeral.comp (Computable.fst.comp Computable.fst))
      (computable_codeToExprFormula.comp Computable.snd))) (Computable.snd.comp Computable.fst)
  refine (rePred_exists_nat (computablePred_and hvalid (computablePred_and hcode1 hcodeS))).of_eq
    fun ⟨a, b⟩ ↦ ?_
  simp only [Language.isBoundedFormulaCode_iff, constructiveDiagRel_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, ⟨α, rfl⟩, ha, hb⟩
    rw [codeToExprFormula_encodeBoundedFormula] at ha hb
    refine ⟨α, ha, ?_⟩
    rw [G.codeSentence_def, exprSentence_def]
    dsimp only [BoundedFormula.substLast]
    rw [BoundedFormula.substIdxLast_def, ← substZeroExpr_exprFormula a α]; exact hb
  · rintro ⟨α, rfl, rfl⟩
    exact ⟨Language.encodeBoundedFormula α, ⟨α, rfl⟩,
      by rw [codeToExprFormula_encodeBoundedFormula, G.codeFormula1_def, exprFormula1_def],
      by
        rw [codeToExprFormula_encodeBoundedFormula, substZeroExpr_exprFormula _ α,
          G.codeSentence_def, exprSentence_def]
        dsimp only [BoundedFormula.substLast]
        rw [BoundedFormula.substIdxLast_def]⟩

/-- Binary formula $\boldsymbol{\sigma}(x, y)$ strongly representing the partial diagonal function
in `robinsonQLt` via the Rosser guard construction. -/
@[no_expose]
noncomputable def constructiveDiagFormula (G : GodelCoding Language.strictArithmetic) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  StrictArithmetic.rePred₂GraphFormula (rePred_constructiveDiagRel G)

/-- Single-valuedness of `constructiveDiagFormula G` across every model `M ⊨ robinsonQLt`. -/
theorem constructiveDiagFormula_unique (G : GodelCoding Language.strictArithmetic)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ StrictArithmetic.robinsonQLt]
    (a y₁ y₂ : M)
    (h₁ : (constructiveDiagFormula G).Realize Empty.elim ![a, y₁])
    (h₂ : (constructiveDiagFormula G).Realize Empty.elim ![a, y₂]) : y₁ = y₂ :=
  StrictArithmetic.rePred₂GraphFormula_unique (rePred_constructiveDiagRel G) a y₁ y₂ h₁ h₂

/-- Exact evaluation of `constructiveDiagFormula G` at `a = G.codeFormula1 α` in every model
`M ⊨ robinsonQLt`. -/
theorem realize_constructiveDiagFormula_evalNumeral_iff
    (G : GodelCoding Language.strictArithmetic)
    (α : Language.strictArithmetic.BoundedFormula Empty 1)
    {M : Type*} [Language.strictArithmetic.Structure M] [M ⊨ StrictArithmetic.robinsonQLt]
    (x : M) :
    (constructiveDiagFormula G).Realize Empty.elim
        ![StrictArithmetic.evalNumeral M (G.codeFormula1 α), x] ↔
      x = StrictArithmetic.evalNumeral M
        (G.codeSentence (α.substLast (StrictArithmetic.numeralTerm (G.codeFormula1 α)))) :=
  StrictArithmetic.realize_rePred₂GraphFormula_evalNumeral_iff (rePred_constructiveDiagRel G)
    (fun _ _ _ ↦ constructiveDiagRel_unique G) (constructiveDiagRel_codeFormula1 G α) x

/-- Strong syntactic representability of the diagonal function in `robinsonQLt`: for every unary
formula `α(y)` with `a = G.codeFormula1 α`, `robinsonQLt ⊢ ∀ x, [σ(ā, x) ↔ x = ⌜α(ā)⌝]`. -/
theorem provable_constructiveDiagFormula_iff (G : GodelCoding Language.strictArithmetic)
    (α : Language.strictArithmetic.BoundedFormula Empty 1) :
    StrictArithmetic.robinsonQLt.Provable
      (∀' ((constructiveDiagFormula G).substBound
          ![StrictArithmetic.numeralTerm (G.codeFormula1 α), &0] ⇔
        (&0 =' StrictArithmetic.numeralTerm
          (G.codeSentence (α.substLast (StrictArithmetic.numeralTerm (G.codeFormula1 α)))))) :
        Language.strictArithmetic.Sentence) := by
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]
  intro M; rw [sentence_realize_iff_empty]
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_substBound, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, StrictArithmetic.realize_numeralTerm_eq_evalNumeral,
    fin_snoc_default1, Matrix.cons_val_zero]
  intro x
  have harg : (fun i : Fin 2 ↦ Term.realize (Sum.elim Empty.elim ![x])
      (![StrictArithmetic.numeralTerm (G.codeFormula1 α), Term.var (Sum.inr (0 : Fin 1))] i)) =
      ![StrictArithmetic.evalNumeral M (G.codeFormula1 α), x] := by
    ext i; fin_cases i <;> simp [StrictArithmetic.realize_numeralTerm_eq_evalNumeral]
  rw [harg, realize_constructiveDiagFormula_evalNumeral_iff]

end DiagonalRepresentation

/-! ### 3. Constructive Strong Syntactic Gödel–Carnap Diagonal Lemma -/

section StrongDiagonalLemma

/-- Auxiliary binary formula $\zeta(x, y) := [\boldsymbol{\sigma}(y, x) \rightarrow \Lambda(x)]
\leftrightarrow (x = y)$ (with bound variable `&0` representing $y$ and `&1` representing $x$). -/
noncomputable def constructiveZeta (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Language.strictArithmetic.BoundedFormula Empty 2 :=
  (constructiveDiagFormula G ⟹ Λ.substBound ![&1]) ⇔
    ((&1 : Language.strictArithmetic.Term (Empty ⊕ Fin 2)) =' &0)

/-- Definitional equation unfolding `constructiveZeta`. -/
theorem constructiveZeta_def (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveZeta G Λ =
      ((constructiveDiagFormula G ⟹ Λ.substBound ![&1]) ⇔
        ((&1 : Language.strictArithmetic.Term (Empty ⊕ Fin 2)) =' &0)) := rfl

/-- Auxiliary unary formula $\tau(y) := \forall x\,[\zeta(x, y) \leftrightarrow x = y]$. -/
noncomputable def constructiveTau (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Language.strictArithmetic.BoundedFormula Empty 1 :=
  ∀' (constructiveZeta G Λ ⇔ ((&1 : Language.strictArithmetic.Term (Empty ⊕ Fin 2)) =' &0))

/-- Definitional equation unfolding `constructiveTau`. -/
theorem constructiveTau_def (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveTau G Λ =
      ∀' (constructiveZeta G Λ ⇔
        ((&1 : Language.strictArithmetic.Term (Empty ⊕ Fin 2)) =' &0)) := rfl

/-- Auxiliary unary formula $\kappa(x) := \zeta(x, \overline{n})$ where
$n = \ulcorner \tau \urcorner$. -/
noncomputable def constructiveKappa (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    Language.strictArithmetic.BoundedFormula Empty 1 :=
  (constructiveZeta G Λ).substIdx (Nat.zero_le 1)
    (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ)))

/-- Definitional equation unfolding `constructiveKappa`. -/
theorem constructiveKappa_def (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveKappa G Λ =
      (constructiveZeta G Λ).substIdx (Nat.zero_le 1)
        (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ))) := rfl

/-- Explicit witness pair $(m, n) = (\ulcorner \kappa \urcorner, \ulcorner \tau \urcorner)$ for a
unary formula $\Lambda(x)$. -/
noncomputable def constructiveDiagonalWitness (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) : ℕ × ℕ :=
  (G.codeFormula1 (constructiveKappa G Λ), G.codeFormula1 (constructiveTau G Λ))

/-- Definitional equation unfolding `constructiveDiagonalWitness`. -/
theorem constructiveDiagonalWitness_def (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveDiagonalWitness G Λ =
      (G.codeFormula1 (constructiveKappa G Λ), G.codeFormula1 (constructiveTau G Λ)) := rfl

@[simp, grind =]
theorem constructiveDiagonalWitness_fst (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    (constructiveDiagonalWitness G Λ).1 = G.codeFormula1 (constructiveKappa G Λ) := rfl

@[simp, grind =]
theorem constructiveDiagonalWitness_snd (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    (constructiveDiagonalWitness G Λ).2 = G.codeFormula1 (constructiveTau G Λ) := rfl

private lemma substIdx_iff_formula {k m : ℕ} (hk : k ≤ m)
    (u : Language.strictArithmetic.Term (Empty ⊕ Fin k))
    (φ₁ φ₂ : Language.strictArithmetic.BoundedFormula Empty (m + 1)) :
    (φ₁ ⇔ φ₂).substIdx hk u = (φ₁.substIdx hk u ⇔ φ₂.substIdx hk u) := by
  change (((φ₁.imp φ₂).imp ((φ₂.imp φ₁).imp .falsum)).imp .falsum).substIdx hk u = _
  simp only [BoundedFormula.substIdx_imp, BoundedFormula.substIdx_falsum]; rfl

/-- Syntactic identity $\boldsymbol{\delta}(\overline{m}, \overline{n}) =
\forall x\,[\kappa(x) \leftrightarrow x = \overline{n}] = \tau(\overline{n})$ (the diagonal of
$\tau$). -/
theorem deltaSentence_constructiveDiagonalWitness_eq (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    deltaSentence G (constructiveDiagonalWitness G Λ).1 (constructiveDiagonalWitness G Λ).2 =
      (constructiveTau G Λ).substLast
        (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ))) := by
  rw [constructiveDiagonalWitness_fst, constructiveDiagonalWitness_snd, deltaSentence_codeFormula1]
  have htau : (constructiveTau G Λ).substLast
      (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ))) =
      ∀' ((constructiveZeta G Λ ⇔
        ((&1 : Language.strictArithmetic.Term (Empty ⊕ Fin 2)) =' &0)).substIdx (Nat.zero_le 1)
          (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ)))) := by
    nth_rw 1 [constructiveTau_def]
    dsimp only [BoundedFormula.substLast]
    rw [BoundedFormula.substIdxLast_def, BoundedFormula.substIdx_all]
  rw [htau, substIdx_iff_formula, ← constructiveKappa_def]
  congr 2
  change _ = (BoundedFormula.equal (&1) (&0)).substIdx (Nat.zero_le 1)
    (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ)))
  rw [BoundedFormula.substIdx_equal]
  have hv1 : ((&1 : Language.strictArithmetic.Term (Empty ⊕ Fin 2))).substIdx (Nat.zero_le 1)
      (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ))) = &0 := by
    change (Term.var (.inr (1 : Fin 2))).substIdx (Nat.zero_le 1) _ = Term.var (.inr 0)
    rw [Term.substIdx_var_inr]; simp
  have hv0 : ((&0 : Language.strictArithmetic.Term (Empty ⊕ Fin 2))).substIdx (Nat.zero_le 1)
      (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ))) =
      StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ)) := by
    change (Term.var (.inr (0 : Fin 2))).substIdx (Nat.zero_le 1) _ = _
    rw [Term.substIdx_var_inr]; simp [relabel_strictNumeralTerm]
  rw [hv1, hv0]; rfl

/-- Total computable function extracting the witness pair $(m, n)$ directly from the prefix
serialization `exprFormula1 Λ` of a unary formula $\Lambda(x)$. -/
@[no_expose]
noncomputable def constructiveDiagonalFromExpr (G : GodelCoding Language.strictArithmetic)
    (l : List (SyntaxSym Language.strictArithmetic)) : ℕ × ℕ :=
  let eq10 : List (SyntaxSym Language.strictArithmetic) := [.equal, .var 1, .var 0]
  let lZeta := exprIff
    (exprImp (exprFormula (constructiveDiagFormula G)) (l.tail.map shiftVarSym)) eq10
  let lTau := SyntaxSym.all :: exprIff lZeta eq10
  let n := G.toNat (.ctx 0 :: lTau)
  (G.toNat (.ctx 0 :: substZeroExpr (exprNumeral n) lZeta), n)

/-- `constructiveDiagonalFromExpr G` is a total computable function on prefix expressions. -/
theorem computable_constructiveDiagonalFromExpr (G : GodelCoding Language.strictArithmetic) :
    Computable (constructiveDiagonalFromExpr G) := by
  let eq10 : List SSym := [.equal, .var 1, .var 0]
  let allSym : SSym := .all
  let ctx0 : SSym := .ctx 0
  have hlShift : Primrec fun l : List SSym ↦ l.tail.map shiftVarSym :=
    Primrec.list_map Primrec.list_tail (primrec_shiftVarSym.comp Primrec.snd).to₂
  have hlZeta := primrec₂_exprIff.comp
    (primrec₂_exprImp.comp (Primrec.const (exprFormula (constructiveDiagFormula G))) hlShift)
    (Primrec.const eq10)
  have hlTau := Primrec.list_cons.comp (Primrec.const allSym)
    (primrec₂_exprIff.comp hlZeta (Primrec.const eq10))
  have hn := G.computable_toNat.comp
    (Primrec.list_cons.to_comp.comp (Computable.const ctx0) hlTau.to_comp)
  have hlKappa :=
    primrec₂_substZeroExpr.to_comp.comp (computable_exprNumeral.comp hn) hlZeta.to_comp
  exact (G.computable_toNat.comp
    (Primrec.list_cons.to_comp.comp (Computable.const ctx0) hlKappa)).pair hn

@[simp, grind =]
theorem constructiveDiagonalFromExpr_exprFormula1 (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveDiagonalFromExpr G (exprFormula1 Λ) = constructiveDiagonalWitness G Λ := by
  have heq10 : ([.equal, .var 1, .var 0] : List SSym) =
      exprFormula ((&1 : SArith.Term (Empty ⊕ Fin 2)) =' &0) := rfl
  have hlZeta : exprIff
      (exprImp (exprFormula (constructiveDiagFormula G)) ((exprFormula Λ).map shiftVarSym))
      [.equal, .var 1, .var 0] = exprFormula (constructiveZeta G Λ) := by
    rw [← exprFormula_substBound_var1 Λ, exprImp_exprFormula, heq10, exprIff_exprFormula,
      ← constructiveZeta_def]
  have hlTau : (SyntaxSym.all :: exprIff (exprFormula (constructiveZeta G Λ))
      [.equal, .var 1, .var 0]) = exprFormula (constructiveTau G Λ) := by
    rw [heq10, exprIff_exprFormula, ← exprFormula_all, ← constructiveTau_def]
  rw [constructiveDiagonalFromExpr, exprFormula1_def]
  dsimp only [List.tail_cons]
  rw [hlZeta, hlTau, ← exprFormula1_def, ← G.codeFormula1_def,
    substZeroExpr_exprFormula _ (constructiveZeta G Λ), ← constructiveKappa_def,
    ← exprFormula1_def, ← G.codeFormula1_def, ← constructiveDiagonalWitness_def]

/-- Total computable function extracting $(m, n)$ from the `ComputableLanguage` syntax code
`Language.encodeBoundedFormula Λ`. -/
@[no_expose]
noncomputable def constructiveDiagonalFromCode (G : GodelCoding Language.strictArithmetic)
    (c : ℕ) : ℕ × ℕ :=
  constructiveDiagonalFromExpr G (.ctx 0 :: codeToExprFormula c)

/-- `constructiveDiagonalFromCode G` is a total computable function `ℕ → ℕ × ℕ`. -/
theorem computable_constructiveDiagonalFromCode (G : GodelCoding Language.strictArithmetic) :
    Computable (constructiveDiagonalFromCode G) :=
  (computable_constructiveDiagonalFromExpr G).comp
    (Primrec.list_cons.to_comp.comp (Computable.const (.ctx 0 : SSym)) computable_codeToExprFormula)

@[simp, grind =]
theorem constructiveDiagonalFromCode_encodeBoundedFormula
    (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveDiagonalFromCode G (Language.encodeBoundedFormula Λ) =
      constructiveDiagonalWitness G Λ := by
  rw [constructiveDiagonalFromCode, codeToExprFormula_encodeBoundedFormula,
    ← exprFormula1_def, constructiveDiagonalFromExpr_exprFormula1]

/-- Partial recursive function extracting $(m, n)$ directly from the `G`-code `G.codeFormula1 Λ`
of any unary formula $\Lambda(x)$. -/
@[no_expose]
noncomputable def constructiveDiagonalPartrec (G : GodelCoding Language.strictArithmetic)
    (a : ℕ) : Part (ℕ × ℕ) := by
  classical
  exact Nat.rfindOpt fun c ↦
    cond (decide (Language.isBoundedFormulaCode Language.strictArithmetic 1 c ∧
        G.toNat (.ctx 0 :: codeToExprFormula c) = a))
      (some (constructiveDiagonalFromCode G c)) none

/-- `constructiveDiagonalPartrec G` is partial recursive (`Partrec`). -/
theorem partrec_constructiveDiagonalPartrec (G : GodelCoding Language.strictArithmetic) :
    Partrec (constructiveDiagonalPartrec G) := by
  classical
  let ctx0 : SSym := .ctx 0
  have hvalid : ComputablePred fun p : ℕ × ℕ ↦
      Language.isBoundedFormulaCode Language.strictArithmetic 1 p.2 :=
    Computable.computablePred
      ((Language.computablePred_isBoundedFormulaCode Language.strictArithmetic).decide.comp
        ((Computable.const 1).pair Computable.snd))
  have heq : ComputablePred fun p : ℕ × ℕ ↦ G.toNat (ctx0 :: codeToExprFormula p.2) = p.1 :=
    computablePred_eq (G.computable_toNat.comp (Primrec.list_cons.to_comp.comp
      (Computable.const ctx0) (computable_codeToExprFormula.comp Computable.snd))) Computable.fst
  exact Partrec.rfindOpt ((Computable.cond (computablePred_and hvalid heq).decide
    (Computable.option_some.comp ((computable_constructiveDiagonalFromCode G).comp Computable.snd))
    (Computable.const none)).to₂)

@[simp, grind =]
theorem constructiveDiagonalPartrec_codeFormula1 (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    constructiveDiagonalPartrec G (G.codeFormula1 Λ) =
      Part.some (constructiveDiagonalWitness G Λ) := by
  classical
  let g : ℕ → Option (ℕ × ℕ) := fun c ↦
    cond (decide (Language.isBoundedFormulaCode Language.strictArithmetic 1 c ∧
        G.toNat (.ctx 0 :: codeToExprFormula c) = G.codeFormula1 Λ))
      (some (constructiveDiagonalFromCode G c)) none
  have hiff : ∀ c : ℕ,
      (Language.isBoundedFormulaCode Language.strictArithmetic 1 c ∧
        G.toNat (.ctx 0 :: codeToExprFormula c) = G.codeFormula1 Λ) ↔
      c = Language.encodeBoundedFormula Λ := fun c ↦
    ⟨by rintro ⟨⟨φ, rfl⟩, hc⟩
        rw [codeToExprFormula_encodeBoundedFormula, ← exprFormula1_def, ← G.codeFormula1_def,
          G.codeFormula1_inj] at hc; rw [hc],
     by rintro rfl; exact ⟨⟨Λ, rfl⟩, by
        rw [codeToExprFormula_encodeBoundedFormula, ← exprFormula1_def, ← G.codeFormula1_def]⟩⟩
  have hg_mem : ∀ {c x}, x ∈ g c ↔
      c = Language.encodeBoundedFormula Λ ∧ x = constructiveDiagonalWitness G Λ := fun {c x} ↦ by
    simp only [g, Bool.cond_decide, Option.mem_def, Option.ite_none_right_eq_some,
      Option.some.injEq, hiff]
    exact ⟨fun ⟨hc, hx⟩ ↦ ⟨hc, by rw [← hx, hc, constructiveDiagonalFromCode_encodeBoundedFormula]⟩,
      fun ⟨hc, hx⟩ ↦ ⟨hc, by rw [hc, constructiveDiagonalFromCode_encodeBoundedFormula, hx]⟩⟩
  change Nat.rfindOpt g = Part.some (constructiveDiagonalWitness G Λ)
  refine Part.ext fun x ↦ ?_; rw [Part.mem_some_iff]
  refine ⟨fun hx ↦ (hg_mem.mp (Nat.rfindOpt_spec hx).choose_spec).2, fun hx ↦ ?_⟩
  subst hx
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr
    ⟨Language.encodeBoundedFormula Λ, constructiveDiagonalWitness G Λ, hg_mem.mpr ⟨rfl, rfl⟩⟩)
  exact (hg_mem.mp (Nat.rfindOpt_spec hy).choose_spec).2 ▸ hy

/-- Explicit fixed-point provability for `constructiveDiagonalWitness G Λ` in `robinsonQLt`:
$$Q \vdash \boldsymbol{\delta}(\overline{m}, \overline{n}) \leftrightarrow
  \Lambda\bigl(\overline{\ulcorner \boldsymbol{\delta}(\overline{m},
  \overline{n}) \urcorner}\bigr).$$ -/
theorem constructiveDiagonal_provable (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    StrictArithmetic.robinsonQLt.Provable
      (deltaSentence G (constructiveDiagonalWitness G Λ).1
          (constructiveDiagonalWitness G Λ).2 ⇔
        Λ.substLast (StrictArithmetic.numeralTerm (G.codeSentence
          (deltaSentence G (constructiveDiagonalWitness G Λ).1
            (constructiveDiagonalWitness G Λ).2)))) := by
  let m := (constructiveDiagonalWitness G Λ).1
  let n := (constructiveDiagonalWitness G Λ).2
  let D := deltaSentence G m n
  have hD_tau : D = (constructiveTau G Λ).substLast
      (StrictArithmetic.numeralTerm (G.codeFormula1 (constructiveTau G Λ))) :=
    deltaSentence_constructiveDiagonalWitness_eq G Λ
  have hD_all : D = ∀' (constructiveKappa G Λ ⇔ (&0 =' StrictArithmetic.numeralTerm n)) :=
    deltaSentence_codeFormula1 G (constructiveKappa G Λ) n
  rw [Theory.provable_iff_models, Theory.models_sentence_iff]
  intro M
  change M ⊨ (D ⇔ Λ.substLast (StrictArithmetic.numeralTerm (G.codeSentence D)))
  rw [sentence_realize_iff_empty, BoundedFormula.realize_iff,
    ← sentence_realize_iff_empty D, ← sentence_realize_iff_empty (Λ.substLast _),
    realize_substLast_sentence]
  simp only [StrictArithmetic.realize_numeralTerm_eq_evalNumeral]
  have hLHS : (M ⊨ D) ↔ ∀ x : M,
      ((constructiveDiagFormula G).Realize Empty.elim ![StrictArithmetic.evalNumeral M n, x] →
        Λ.Realize Empty.elim ![x]) := by
    rw [hD_all, sentence_realize_iff_empty]
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      StrictArithmetic.realize_numeralTerm_eq_evalNumeral, fin_snoc_default1, Matrix.cons_val_zero]
    refine forall_congr' fun x ↦ ?_
    rw [constructiveKappa_def, realize_substIdx_zero_one, constructiveZeta_def,
      ← constructiveDiagonalWitness_snd G Λ]
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, BoundedFormula.realize_substBound, Function.comp_apply,
      Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (fun i : Fin 1 ↦ Term.realize (L := SArith)
        (Sum.elim Empty.elim ![StrictArithmetic.evalNumeral M (constructiveDiagonalWitness G Λ).2,
          x]) (![Term.var (Sum.inr (1 : Fin 2))] i)) = ![x] := by ext i; fin_cases i; rfl
    rw [h1]; tauto
  rw [hLHS]
  have hσ : ∀ x : M,
      (constructiveDiagFormula G).Realize Empty.elim ![StrictArithmetic.evalNumeral M n, x] ↔
        x = StrictArithmetic.evalNumeral M (G.codeSentence D) := fun x ↦ by
    have h := realize_constructiveDiagFormula_evalNumeral_iff G (constructiveTau G Λ) (M := M) x
    rwa [← hD_tau] at h
  simp_rw [hσ, forall_eq]

/-- **Strong Syntactic Gödel–Carnap Diagonal Lemma** (Constructive Expression Form): for every
Gödel coding `G` on `Language.strictArithmetic`, there exists a total computable function `findMN`
on prefix formula expressions such that for every unary formula `Λ(x)`, letting
`(m, n) := findMN (exprFormula1 Λ)` yields `robinsonQLt ⊢ δ(m̄, n̄) ↔ Λ(⌜δ(m̄, n̄)⌝)`. -/
theorem strong_syntactic_diagonal_lemma (G : GodelCoding Language.strictArithmetic) :
    ∃ findMN : List (SyntaxSym Language.strictArithmetic) → ℕ × ℕ,
      Computable findMN ∧
      ∀ Λ : Language.strictArithmetic.BoundedFormula Empty 1,
        StrictArithmetic.robinsonQLt.Provable
          (deltaSentence G (findMN (exprFormula1 Λ)).1 (findMN (exprFormula1 Λ)).2 ⇔
            Λ.substLast (StrictArithmetic.numeralTerm (G.codeSentence
              (deltaSentence G (findMN (exprFormula1 Λ)).1 (findMN (exprFormula1 Λ)).2)))) :=
  ⟨constructiveDiagonalFromExpr G, computable_constructiveDiagonalFromExpr G, fun Λ ↦ by
    rw [constructiveDiagonalFromExpr_exprFormula1]; exact constructiveDiagonal_provable G Λ⟩

/-- **Strong Syntactic Gödel–Carnap Diagonal Lemma** (Constructive Syntax-Code Form): for every
Gödel coding `G` on `Language.strictArithmetic`, there exists a total computable function
`findMN : ℕ → ℕ × ℕ` on `Language.encodeBoundedFormula` codes producing $(m, n)$ with
`robinsonQLt ⊢ δ(m̄, n̄) ↔ Λ(⌜δ(m̄, n̄)⌝)`. -/
theorem strong_syntactic_diagonal_lemma_code (G : GodelCoding Language.strictArithmetic) :
    ∃ findMN : ℕ → ℕ × ℕ,
      Computable findMN ∧
      ∀ Λ : Language.strictArithmetic.BoundedFormula Empty 1,
        StrictArithmetic.robinsonQLt.Provable
          (deltaSentence G (findMN (Language.encodeBoundedFormula Λ)).1
              (findMN (Language.encodeBoundedFormula Λ)).2 ⇔
            Λ.substLast (StrictArithmetic.numeralTerm (G.codeSentence
              (deltaSentence G (findMN (Language.encodeBoundedFormula Λ)).1
                (findMN (Language.encodeBoundedFormula Λ)).2)))) :=
  ⟨constructiveDiagonalFromCode G, computable_constructiveDiagonalFromCode G, fun Λ ↦ by
    rw [constructiveDiagonalFromCode_encodeBoundedFormula]
    exact constructiveDiagonal_provable G Λ⟩

/-- Existential corollary of the strong syntactic Gödel–Carnap Diagonal Lemma: for every unary
formula `Λ(x)`, there exist `m, n : ℕ` such that `robinsonQLt ⊢ δ(m̄, n̄) ↔ Λ(⌜δ(m̄, n̄)⌝)`. -/
theorem exists_deltaSentence_fixed_point (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    ∃ m n : ℕ, StrictArithmetic.robinsonQLt.Provable
      (deltaSentence G m n ⇔
        Λ.substLast (StrictArithmetic.numeralTerm (G.codeSentence (deltaSentence G m n)))) :=
  ⟨(constructiveDiagonalWitness G Λ).1, (constructiveDiagonalWitness G Λ).2,
    constructiveDiagonal_provable G Λ⟩

/-- Semantic fixed-point specialization over the standard model `ℕ` for
`constructiveDiagonalWitness G Λ`. -/
theorem realize_nat_constructiveDiagonal (G : GodelCoding Language.strictArithmetic)
    (Λ : Language.strictArithmetic.BoundedFormula Empty 1) :
    (ℕ ⊨ deltaSentence G (constructiveDiagonalWitness G Λ).1
        (constructiveDiagonalWitness G Λ).2) ↔
      Λ.Realize Empty.elim
        ![G.codeSentence (deltaSentence G (constructiveDiagonalWitness G Λ).1
          (constructiveDiagonalWitness G Λ).2)] := by
  have hmod : ℕ ⊨
      (deltaSentence G (constructiveDiagonalWitness G Λ).1
          (constructiveDiagonalWitness G Λ).2 ⇔
        Λ.substLast (StrictArithmetic.numeralTerm (G.codeSentence
          (deltaSentence G (constructiveDiagonalWitness G Λ).1
            (constructiveDiagonalWitness G Λ).2)))) :=
    (constructiveDiagonal_provable G Λ).models.realize_sentence ℕ
  rw [sentence_realize_iff_empty, BoundedFormula.realize_iff,
    ← sentence_realize_iff_empty (deltaSentence G _ _),
    ← sentence_realize_iff_empty (Λ.substLast _), realize_substLast_sentence] at hmod
  simpa [StrictArithmetic.realize_numeralTerm] using hmod

end StrongDiagonalLemma

/-! ### 4. Intended-Domain Specialization and Non-Vacuity Benchmarks -/

section IntendedDomainBenchmarks

/-- Concrete specialization of `strong_syntactic_diagonal_lemma` at `constructiveStandardCoding`. -/
theorem strong_syntactic_diagonal_lemma_standard :
    ∃ findMN : List (SyntaxSym Language.strictArithmetic) → ℕ × ℕ,
      Computable findMN ∧
      ∀ Λ : Language.strictArithmetic.BoundedFormula Empty 1,
        StrictArithmetic.robinsonQLt.Provable
          (deltaSentence constructiveStandardCoding
              (findMN (exprFormula1 Λ)).1 (findMN (exprFormula1 Λ)).2 ⇔
            Λ.substLast (StrictArithmetic.numeralTerm
              (constructiveStandardCoding.codeSentence
                (deltaSentence constructiveStandardCoding
                  (findMN (exprFormula1 Λ)).1 (findMN (exprFormula1 Λ)).2)))) :=
  strong_syntactic_diagonal_lemma constructiveStandardCoding

/-- Positive and negative intended-domain benchmark checks on `deltaSentence`: the formula
`&0 =' numeralTerm 7` defines `7` on `ℕ`, does not define `8` on `ℕ`, and sentence codes fall
outside unary-formula codes (`deltaSentence ... = ⊥`). -/
theorem realize_deltaSentence_standard_benchmark :
    let φ : Language.strictArithmetic.BoundedFormula Empty 1 :=
      &0 =' StrictArithmetic.numeralTerm 7
    (ℕ ⊨ deltaSentence constructiveStandardCoding
        (constructiveStandardCoding.codeFormula1 φ) 7) ∧
      ¬ (ℕ ⊨ deltaSentence constructiveStandardCoding
        (constructiveStandardCoding.codeFormula1 φ) 8) ∧
      deltaSentence constructiveStandardCoding
        (constructiveStandardCoding.codeSentence ⊥) 7 = ⊥ := by
  refine ⟨?_, ?_, deltaSentence_codeSentence constructiveStandardCoding ⊥ 7⟩
  · rw [realize_deltaSentence_codeFormula1_nat]; intro x; simp
  · rw [realize_deltaSentence_codeFormula1_nat]; intro hall
    have h7 := (hall 7).mp (by simp); omega

/-- Concrete application of the constructive strong diagonal lemma at `constructiveStandardCoding`:
no unary formula `Υ(x)` can provably satisfy Tarski's biconditional scheme across all sentences in
`robinsonQLt`. -/
theorem constructive_no_truth_predicate_robinsonQLt
    (Υ : Language.strictArithmetic.BoundedFormula Empty 1) :
    ¬ ∀ σ : Language.strictArithmetic.Sentence,
      StrictArithmetic.robinsonQLt.Provable
        (Υ.substLast (StrictArithmetic.numeralTerm
          (constructiveStandardCoding.codeSentence σ)) ⇔ σ) := by
  intro htruth
  let Λ : Language.strictArithmetic.BoundedFormula Empty 1 := ∼Υ
  let mn := constructiveDiagonalWitness constructiveStandardCoding Λ
  let D := deltaSentence constructiveStandardCoding mn.1 mn.2
  have hdiag_nat : ℕ ⊨ (D ⇔ Λ.substLast (StrictArithmetic.numeralTerm
      (constructiveStandardCoding.codeSentence D))) :=
    (constructiveDiagonal_provable constructiveStandardCoding Λ).models.realize_sentence ℕ
  have htarski_nat : ℕ ⊨ (Υ.substLast (StrictArithmetic.numeralTerm
      (constructiveStandardCoding.codeSentence D)) ⇔ D) :=
    (htruth D).models.realize_sentence ℕ
  rw [sentence_realize_iff_empty, BoundedFormula.realize_iff,
    ← sentence_realize_iff_empty D, ← sentence_realize_iff_empty (Λ.substLast _),
    realize_substLast_sentence] at hdiag_nat
  rw [sentence_realize_iff_empty, BoundedFormula.realize_iff,
    ← sentence_realize_iff_empty (Υ.substLast _), ← sentence_realize_iff_empty D,
    realize_substLast_sentence] at htarski_nat
  simp only [Λ, BoundedFormula.realize_not] at hdiag_nat htarski_nat
  tauto

end IntendedDomainBenchmarks

end Papers.arxiv_2210_04502
