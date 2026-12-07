module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Salehi, "A Reunion of Gödel,
   Tarski, Carnap, and Rosser", arXiv:2210.04502 (v2), https://arxiv.org/abs/2210.04502.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2210_04502.AckermannCoding
public import Papers.arxiv_2210_04502.Unification

import PaperLib.ModelTheory.Arithmetic.PresburgerDecidability

/-!
# Parity-Modified Ackermann Countermodel Refuting Gödel, Tarski, Carnap, and Rosser on $T^*$

Constructs $\nu^* : \mathbb{N} \to \mathbb{N}$, the compatible $\mathcal{L}^*$-structure
$\mathfrak{M}^*$ on $\mathbb{N}$, its complete decidable theory $T^*$, the witness formulas
$\Psi^*, \Upsilon^*, \Lambda^*, \Theta^*$, and the parity-modified Ackermann coding
$\llcorner \cdot \lrcorner$ (`newCoding`) from Saeed Salehi, *A Reunion of Gödel, Tarski, Carnap,
and Rosser* (`arXiv:2210.04502v2`), proving $T^* \supseteq Q^-$ and refuting all four syntactic
principles on $T^*$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_04502.nuStar`, `mStarCompatible`, `mStarStructure`, `TStar`,
  `tStar_isComplete`, `tStar_syntacticComplete`, `provable_tStar_iff`, `tStar_isDecidable`.
- `Papers.arxiv_2210_04502.psiStar`, `upsilonStar`, `lambdaStar`, `thetaStar`.
- `Papers.arxiv_2210_04502.newCode`, `newCode_injective`, `computable_newCode`, `newCoding`,
  `newQuoteTerm`, `even_newCoding_codeSentence_iff`.
- `Papers.arxiv_2210_04502.nuStar_codeSentence`, `nuStar_newCode_ne_of_not_sentence`,
  `nuStar_newCode_add_one_of_ne_nil_of_not_sentence`, `nuStar_newCode_nil_ne`.
- `Papers.arxiv_2210_04502.qMinus_subset_tStar`, `not_godelProp_tStar`, `not_tarskiProp_tStar`,
  `not_carnapProp_tStar`, `not_rosserProp_tStar`, `tStar_countermodel_theorem`.

## Source correspondence (`main.tex`)

- : `nuStar`, `mStarCompatible`, `mStarStructure`, `TStar`, `psiStar`,
  `upsilonStar`, `lambdaStar`, `thetaStar`, `tStar_isDecidable`, `newCode`, `newCoding`,
  `newQuoteTerm`.
- : `nuStar_codeSentence`, `not_sentence_neg_cons`,
  `nuStar_newCode_ne_of_not_sentence`, `nuStar_newCode_add_one_of_ne_nil_of_not_sentence`,
  `nuStar_newCode_nil_ne`.
- : `qMinus_subset_tStar`, `not_godelProp_tStar`, `not_tarskiProp_tStar`,
  `not_carnapProp_tStar`, `not_rosserProp_tStar`, `tStar_countermodel_theorem`.

## Formalization Notes

- The remark after  in `arXiv:2210.04502v2` states $\nu^*(\llcorner \eta \lrcorner)
  + 1 = \llcorner \neg \eta \lrcorner$ for every non-sentence $\eta$. Inequality holds for all
  non-sentences (`nuStar_newCode_ne_of_not_sentence`) and $+1$ holds for $\eta \ne []$
  (`nuStar_newCode_add_one_of_ne_nil_of_not_sentence`), whereas at $\eta = []$ we have
  $\nu^*(\llcorner [] \lrcorner) + 1 = 65 \ne 33 = \llcorner [\neg] \lrcorner$
  (`nuStar_newCode_nil_ne`).
-/

@[expose] public section
namespace Papers.arxiv_2210_04502
open FirstOrder FirstOrder.Language

attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt
/-! ### 1. Structure $\mathfrak{M}^*$, Complete Theory $T^*$, and Witness Formulas -/

/-- Piecewise linear function $\nu^*(n) = 33 + 16n$ for even $n$ and $16 + 16n$ for odd $n$. -/
def nuStar (n : ℕ) : ℕ := if n % 2 = 0 then 33 + 16 * n else 16 + 16 * n
theorem nuStar_def (n : ℕ) : nuStar n = if n % 2 = 0 then 33 + 16 * n else 16 + 16 * n := rfl
/-- Evaluation of `nuStar` on even arguments. -/
theorem nuStar_of_even {n : ℕ} (h : n % 2 = 0) : nuStar n = 33 + 16 * n := by simp [nuStar, h]
@[simp, grind =] theorem nuStar_two_mul (k : ℕ) : nuStar (2 * k) = 33 + 32 * k := by
  rw [nuStar_of_even (by omega)]; omega
/-- Evaluation of `nuStar` on odd arguments. -/
theorem nuStar_of_odd {n : ℕ} (h : n % 2 = 1) : nuStar n = 16 + 16 * n := by
  simp [nuStar, show n % 2 ≠ 0 by omega]
@[simp, grind =] theorem nuStar_one_add_two_mul (k : ℕ) : nuStar (1 + 2 * k) = 32 + 32 * k := by
  rw [nuStar_of_odd (by omega)]; omega
/-- Compatible $\mathcal{L}^*$-structure $\mathfrak{M}^*$ on `ℕ` interpreting `ν` as `nuStar`. -/
@[instance_reducible] def mStarCompatible : CompatibleLStar ℕ := compatibleLStarOf ℕ nuStar
/-- Underlying `LStar.Structure ℕ` of $\mathfrak{M}^*$. -/
@[instance_reducible] def mStarStructure : LStar.Structure ℕ := mStarCompatible.toStructure
/-- Complete $\mathcal{L}^*$-theory $T^* = \mathrm{Th}(\mathfrak{M}^*)$. -/
def TStar : LStar.Theory := @Language.completeTheory LStar ℕ mStarStructure
theorem tStar_def : TStar = @Language.completeTheory LStar ℕ mStarStructure := rfl
@[simp, grind =] theorem mem_tStar_iff (σ : LStar.Sentence) :
    σ ∈ TStar ↔ @Sentence.Realize LStar ℕ mStarStructure σ :=
  @Language.mem_completeTheory LStar ℕ mStarStructure σ
/-- `TStar` is deductively closed. -/
theorem tStar_isDeductivelyClosed : TStar.IsDeductivelyClosed :=
  @Theory.completeTheory_isDeductivelyClosed LStar ℕ inferInstance mStarStructure
/-- `TStar` is semantically satisfiable (witnessed by $\mathfrak{M}^*$ on `ℕ`). -/
theorem tStar_isSatisfiable : TStar.IsSatisfiable := by
  let _ : LStar.Structure ℕ := mStarStructure; exact Language.completeTheory.isSatisfiable LStar ℕ
/-- `TStar` is syntactically consistent (`¬ Theory.Provable TStar ⊥`). -/
theorem tStar_syntacticConsistent : SyntacticConsistent TStar :=
  (syntacticConsistent_iff_isSatisfiable TStar).2 tStar_isSatisfiable
/-- `TStar` is semantically complete (`Theory.IsComplete TStar`). -/
theorem tStar_isComplete : TStar.IsComplete := by
  let _ : LStar.Structure ℕ := mStarStructure; exact Language.completeTheory.isComplete LStar ℕ
/-- `TStar` is syntactically complete (`SyntacticComplete TStar`). -/
theorem tStar_syntacticComplete : SyntacticComplete TStar :=
  (syntacticComplete_iff_isComplete tStar_syntacticConsistent).2 tStar_isComplete
/-- Provability from `TStar` coincides with truth in $\mathfrak{M}^*$. -/
theorem provable_tStar_iff (σ : LStar.Sentence) :
    Theory.Provable TStar σ ↔ @Sentence.Realize LStar ℕ mStarStructure σ := by
  let _ : LStar.Structure ℕ := mStarStructure
  have _ : ℕ ⊨ TStar := (Theory.model_iff TStar).2 fun _ h ↦ h
  exact ⟨fun h ↦ (Theory.Provable.models h).realize_sentence ℕ,
    fun hM ↦ Theory.Provable.ax ((mem_tStar_iff σ).2 hM)⟩
/-- Unary witness formula $\Psi^*(x) := \exists y\,(x = y + y)$ in `LStar`. -/
def psiStar : LStar.BoundedFormula Empty 1 := ∃' (&0 =' (&1 + &1))
theorem psiStar_def : psiStar = ∃' (&0 =' (&1 + &1)) := rfl
/-- Unary witness formula $\Upsilon^*(x) := \Psi^*(x)$ in `LStar`. -/
def upsilonStar : LStar.BoundedFormula Empty 1 := psiStar
theorem upsilonStar_def : upsilonStar = psiStar := rfl
/-- Unary witness formula $\Lambda^*(x) := \neg\Psi^*(x)$ in `LStar`. -/
def lambdaStar : LStar.BoundedFormula Empty 1 := ∼psiStar
theorem lambdaStar_def : lambdaStar = ∼psiStar := rfl
/-- Binary witness formula $\Theta^*(x, y) := \Psi^*(y) \wedge (x = x)$ with `(x, y) = (&0, &1)`. -/
def thetaStar : LStar.BoundedFormula Empty 2 := (∃' (&1 =' (&2 + &2))) ⊓ (&0 =' &0)
theorem thetaStar_def : thetaStar = (∃' (&1 =' (&2 + &2))) ⊓ (&0 =' &0) := rfl
private lemma fin_snoc_zero_eq {α : Type*} (f : Fin 0 → α) (a : α) : Fin.snoc f a = ![a] := by
  ext i; fin_cases i; rfl
private lemma fin_snoc_one_two {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma sentence_realize_iff_empty {L : Language} {M : Type*} [L.Structure M]
    (φ : L.Sentence) :
    Sentence.Realize M φ ↔ BoundedFormula.Realize (M := M) φ Empty.elim Fin.elim0 := by
  have hv : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
  have hx : (default : Fin 0 → M) = Fin.elim0 := funext fun i ↦ i.elim0
  simp only [Sentence.Realize, Formula.Realize, hv, hx]
@[simp, grind =] theorem realize_psiStar (n : ℕ) :
    @BoundedFormula.Realize LStar ℕ mStarStructure Empty 1 psiStar Empty.elim ![n] ↔
      ∃ y : ℕ, n = y + y := by let _ : CompatibleLStar ℕ := mStarCompatible; simp [psiStar]
@[simp, grind =] theorem realize_psiStar_substLast (G : GodelCoding LStar) (σ : LStar.Sentence) :
    @Sentence.Realize LStar ℕ mStarStructure (psiStar.substLast (quoteTerm G σ)) ↔
      ∃ y : ℕ, G.codeSentence σ = y + y := by
  let _ : CompatibleLStar ℕ := mStarCompatible
  rw [sentence_realize_iff_empty, BoundedFormula.realize_substLast, fin_snoc_zero_eq]; simp
@[simp, grind =] theorem realize_upsilonStar_substLast (G : GodelCoding LStar)
    (σ : LStar.Sentence) :
    @Sentence.Realize LStar ℕ mStarStructure (upsilonStar.substLast (quoteTerm G σ)) ↔
      ∃ y : ℕ, G.codeSentence σ = y + y := realize_psiStar_substLast G σ
@[simp, grind =] theorem realize_lambdaStar (n : ℕ) :
    @BoundedFormula.Realize LStar ℕ mStarStructure Empty 1 lambdaStar Empty.elim ![n] ↔
      ¬ ∃ y : ℕ, n = y + y := by let _ : CompatibleLStar ℕ := mStarCompatible; simp [lambdaStar]
theorem realize_lambdaStar_iff_odd (n : ℕ) :
    @BoundedFormula.Realize LStar ℕ mStarStructure Empty 1 lambdaStar Empty.elim ![n] ↔
      n % 2 = 1 := by
  rw [realize_lambdaStar]
  exact ⟨fun h ↦ by by_contra h0; exact h ⟨n / 2, by omega⟩, fun h ⟨y, hy⟩ ↦ by omega⟩
@[simp, grind =] theorem realize_lambdaStar_substLast (G : GodelCoding LStar)
    (σ : LStar.Sentence) :
    @Sentence.Realize LStar ℕ mStarStructure (lambdaStar.substLast (quoteTerm G σ)) ↔
      ¬ ∃ y : ℕ, G.codeSentence σ = y + y := by
  let _ : CompatibleLStar ℕ := mStarCompatible
  rw [sentence_realize_iff_empty, BoundedFormula.realize_substLast, fin_snoc_zero_eq]; simp
@[simp, grind =] theorem realize_thetaStar_substLast (G : GodelCoding LStar) (σ : LStar.Sentence)
    (m : ℕ) :
    @Sentence.Realize LStar ℕ mStarStructure
      ((thetaStar.substLast (quoteTerm G σ)).substLast (numeralTerm m)) ↔
      (∃ y : ℕ, G.codeSentence σ = y + y) ∧ m = m := by
  let _ : CompatibleLStar ℕ := mStarCompatible
  rw [sentence_realize_iff_empty, BoundedFormula.realize_substLast, fin_snoc_zero_eq,
    BoundedFormula.realize_substLast, fin_snoc_one_two]; simp [thetaStar]

/-! ### 2. Decidability of $T^*$ via $\{1, +\}$-Elimination of $\nu^*$ to Ordered Presburger -/

private lemma exprTerm_var_inr {k : ℕ} (i : Fin k) :
    exprTerm (.var (.inr i) : LStar.Term (Empty ⊕ Fin k)) = [.var i.val] := rfl
private lemma exprTerm_func {k n : ℕ} (f : LStar.Functions n)
    (ts : Fin n → LStar.Term (Empty ⊕ Fin k)) :
    exprTerm (.func f ts) = .func n f :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten := rfl
private lemma exprFormula_falsum {k : ℕ} :
    exprFormula (.falsum : LStar.BoundedFormula Empty k) = [.falsum] := rfl
private lemma exprFormula_equal {k : ℕ} (t₁ t₂ : LStar.Term (Empty ⊕ Fin k)) :
    exprFormula (.equal t₁ t₂) = .equal :: (exprTerm t₁ ++ exprTerm t₂) := rfl
private lemma exprFormula_rel {k n : ℕ} (R : LStar.Relations n)
    (ts : Fin n → LStar.Term (Empty ⊕ Fin k)) :
    exprFormula (.rel R ts) = .rel n R :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten := rfl
private lemma exprFormula_all {k : ℕ} (φ : LStar.BoundedFormula Empty (k + 1)) :
    exprFormula φ.all = .all :: exprFormula φ := rfl
private lemma exprFormula_imp_ne_falsum {k : ℕ} (φ₁ φ₂ : LStar.BoundedFormula Empty k)
    (h₂ : φ₂ ≠ .falsum) :
    exprFormula (φ₁.imp φ₂) = .imp :: (exprFormula φ₁ ++ exprFormula φ₂) := by
  cases φ₂ with | falsum => exact absurd rfl h₂ | _ => rfl
private def buildHist {α : Type*} (step : List α → α) : ℕ → List α
  | 0 => [] | c + 1 => let h := buildHist step c; h ++ [step h]
private lemma buildHist_length {α : Type*} (step : List α → α) (c : ℕ) :
    (buildHist step c).length = c := by
  induction c with | zero => rfl | succ c ih => simp [buildHist, ih]
private lemma buildHist_getElem? {α : Type*} (step : List α → α) {c i : ℕ} (hi : i < c) :
    (buildHist step c)[i]? = some (step (buildHist step i)) := by
  induction c with
  | zero => omega
  | succ c ih =>
    simp only [buildHist]; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · rw [List.getElem?_append_left (by rw [buildHist_length]; exact hlt)]; exact ih hlt
    · rw [List.getElem?_append_right (by rw [buildHist_length]), buildHist_length, Nat.sub_self]
      rfl
private lemma primrec_buildHist {α : Type*} [Primcodable α] {step : List α → α}
    (hstep : Primrec step) : Primrec (buildHist step) := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const [])
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (hstep.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const []))).to₂).of_eq fun c ↦ ?_
  change Nat.rec [] (fun _ IH ↦ IH ++ [step IH]) c = buildHist step c
  induction c with | zero => rfl | succ c ih => simp [buildHist, ← ih]
private lemma primrec_ite_nat {α β : Type*} [Primcodable α] [Primcodable β] {t : α → ℕ}
    (ht : Primrec t) (n : ℕ) {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ if t a = n then f a else g a :=
  Primrec.ite (Primrec.eq.comp ht (Primrec.const n)) hf hg
private def symTag (s : SyntaxSym LStar) : ℕ × ℕ :=
  if s = .func 0 .zero then (0, 0) else if s = .func 0 .one then (1, 0)
  else if s = .func 1 .nu then (2, 0) else if s = .func 2 .add then (3, 0)
  else if s = .falsum then (4, 0) else if s = .equal then (5, 0)
  else if s = .rel 2 .lt then (6, 0) else if s = .neg then (7, 0)
  else if s = .imp then (8, 0) else if s = .all then (9, 0)
  else match syntaxSymEquiv LStar s with | .inl i => (10, i) | .inr _ => (11, 0)
private lemma symTag_var (i : ℕ) : symTag (.var i) = (10, i) := by simp [symTag]; rfl
private lemma primrec_symTag : Primrec symTag := by
  let Sym := SyntaxSym LStar
  let Rest := (Σ n, LStar.Functions n) ⊕ (Σ n, LStar.Relations n) ⊕ Fin 5 ⊕ ℕ
  have hfall : Primrec fun s : Sym ↦
      match syntaxSymEquiv LStar s with | .inl i => (10, i) | .inr _ => (11, 0) :=
    (Primrec.sumCasesOn (primrec_syntaxSymEquiv (L := LStar))
      (Primrec.pair (Primrec.const 10) Primrec.snd : Primrec fun q : Sym × ℕ ↦ (10, q.2)).to₂
      (Primrec.const (11, 0) : Primrec fun _ : Sym × Rest ↦ (11, 0)).to₂).of_eq
      fun s ↦ by cases syntaxSymEquiv LStar s <;> rfl
  have eqS (c : Sym) {f g : Sym → ℕ × ℕ} :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const c)) (f := f) (g := g)
  exact eqS (.func 0 .zero) (Primrec.const (0, 0)) (eqS (.func 0 .one) (Primrec.const (1, 0))
    (eqS (.func 1 .nu) (Primrec.const (2, 0)) (eqS (.func 2 .add) (Primrec.const (3, 0))
    (eqS .falsum (Primrec.const (4, 0)) (eqS .equal (Primrec.const (5, 0))
    (eqS (.rel 2 .lt) (Primrec.const (6, 0)) (eqS .neg (Primrec.const (7, 0))
    (eqS .imp (Primrec.const (8, 0)) (eqS .all (Primrec.const (9, 0)) hfall)))))))))
private def codeTermStep (hist : List (List (SyntaxSym LStar))) : List (SyntaxSym LStar) :=
  let c := hist.length; let body := c.unpair.2
  let zC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.zero
  if c.unpair.1 = 0 then [.var (body / 2)]
  else if c.unpair.1 = 1 then
    let n := body.unpair.1; let f := body.unpair.2.unpair.1
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    if n = 0 then if f = zC then [.func 0 .zero] else [.func 0 .one]
    else if n = 2 then
      .func 2 .add :: (((hist[l.getD 0 0]?).getD []) ++ ((hist[l.getD 1 0]?).getD []))
    else .func 1 .nu :: ((hist[l.getD 0 0]?).getD [])
  else []
private def codeToExprTerm (c : ℕ) : List (SyntaxSym LStar) :=
  codeTermStep (buildHist codeTermStep c)
private lemma codeTermStep_buildHist (c : ℕ) :
    codeTermStep (buildHist codeTermStep c) = codeToExprTerm c := rfl
private lemma codeToExprTerm_encodeTerm {k : ℕ} (t : LStar.Term (Empty ⊕ Fin k)) :
    codeToExprTerm (Language.encodeTerm t) = exprTerm t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    · have hdiv : (2 * Encodable.encode i + 1) / 2 = i.val := by
        change (2 * i.val + 1) / 2 = i.val; omega
      simp [codeToExprTerm, codeTermStep, buildHist_length, Language.encodeTerm_var,
        Language.varCode_def, Nat.unpair_pair, hdiv, exprTerm_var_inr]
  | @func l f ts ih =>
    cases f with
    | zero => simp [codeToExprTerm, codeTermStep, buildHist_length, Language.encodeTerm_func,
        Language.funcCode_def, Nat.unpair_pair, exprTerm_func]
    | one =>
      have hne : ComputableLanguage.encodeFunc (L := LStar) LStarFunc.one ≠
          ComputableLanguage.encodeFunc (L := LStar) LStarFunc.zero := by
        rw [ne_eq, Language.encodeFunc_inj]; rintro ⟨⟩
      simp [codeToExprTerm, codeTermStep, buildHist_length, Language.encodeTerm_func,
        Language.funcCode_def, Nat.unpair_pair, hne, exprTerm_func]
    | add =>
      let args := List.ofFn fun i : Fin 2 ↦ Language.encodeTerm (ts i)
      have hlt0 := Language.lt_funcCode_of_mem (n := 2) (f := ComputableLanguage.encodeFunc
        (L := LStar) LStarFunc.add) (l := args) (x := Language.encodeTerm (ts 0)) (by simp [args])
      have hlt1 := Language.lt_funcCode_of_mem (n := 2) (f := ComputableLanguage.encodeFunc
        (L := LStar) LStarFunc.add) (l := args) (x := Language.encodeTerm (ts 1)) (by simp [args])
      have hg0 : args.getD 0 0 = Language.encodeTerm (ts 0) := by simp [args, List.ofFn_succ]
      have hg1 : args.getD 1 0 = Language.encodeTerm (ts 1) := by simp [args, List.ofFn_succ]
      rw [Language.encodeTerm_func, show (List.ofFn fun i ↦ Language.encodeTerm (ts i)) = args
        from rfl, codeToExprTerm, codeTermStep]
      simp only [buildHist_length]; simp only [Language.funcCode_def, Nat.unpair_pair,
        Denumerable.ofNat_encode, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, hg0, hg1]
      rw [Language.funcCode_def] at hlt0 hlt1
      simp [buildHist_getElem? codeTermStep hlt0, buildHist_getElem? codeTermStep hlt1,
        codeTermStep_buildHist, ih 0, ih 1, exprTerm_func, List.ofFn_succ,
        show (Fin.succ 0 : Fin 2) = 1 from rfl]
    | nu =>
      let args := List.ofFn fun i : Fin 1 ↦ Language.encodeTerm (ts i)
      have hlt0 := Language.lt_funcCode_of_mem (n := 1) (f := ComputableLanguage.encodeFunc
        (L := LStar) LStarFunc.nu) (l := args) (x := Language.encodeTerm (ts 0)) (by simp [args])
      have hg0 : args.getD 0 0 = Language.encodeTerm (ts 0) := by simp [args, List.ofFn_succ]
      rw [Language.encodeTerm_func, show (List.ofFn fun i ↦ Language.encodeTerm (ts i)) = args
        from rfl, codeToExprTerm, codeTermStep]
      simp only [buildHist_length]; simp only [Language.funcCode_def, Nat.unpair_pair,
        Denumerable.ofNat_encode, one_ne_zero, Nat.reduceEqDiff, ↓reduceIte, hg0]
      rw [Language.funcCode_def] at hlt0
      simp [buildHist_getElem? codeTermStep hlt0, codeTermStep_buildHist, ih 0, exprTerm_func,
        List.ofFn_succ]
private def codeFormStep (hist : List (List (SyntaxSym LStar))) : List (SyntaxSym LStar) :=
  let c := hist.length; let body := c.unpair.2
  if c.unpair.1 = 0 then [.falsum]
  else if c.unpair.1 = 1 then
    .equal :: (codeToExprTerm body.unpair.1 ++ codeToExprTerm body.unpair.2)
  else if c.unpair.1 = 2 then
    let l := Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2
    .rel 2 .lt :: (codeToExprTerm (l.getD 0 0) ++ codeToExprTerm (l.getD 1 0))
  else if c.unpair.1 = 3 then
    let u₁ := (hist[body.unpair.1]?).getD []; let u₂ := (hist[body.unpair.2]?).getD []
    if body.unpair.2 = Language.falsumCode then .neg :: u₁ else .imp :: (u₁ ++ u₂)
  else if c.unpair.1 = 4 then .all :: ((hist[body]?).getD []) else []
private def codeToExprFormula (c : ℕ) : List (SyntaxSym LStar) :=
  codeFormStep (buildHist codeFormStep c)
private lemma codeFormStep_buildHist (c : ℕ) :
    codeFormStep (buildHist codeFormStep c) = codeToExprFormula c := rfl
private lemma codeToExprFormula_encodeBoundedFormula {k : ℕ} (φ : LStar.BoundedFormula Empty k) :
    codeToExprFormula (Language.encodeBoundedFormula φ) = exprFormula φ := by
  induction φ with
  | falsum => simp [codeToExprFormula, codeFormStep, buildHist_length,
      Language.encodeBoundedFormula_falsum, Language.falsumCode_def, Nat.unpair_pair,
      exprFormula_falsum]
  | equal t₁ t₂ => simp [codeToExprFormula, codeFormStep, buildHist_length,
      Language.encodeBoundedFormula_equal, Language.equalCode_def, Nat.unpair_pair,
      codeToExprTerm_encodeTerm, exprFormula_equal]
  | rel R ts =>
    cases R; rw [Language.encodeBoundedFormula_rel, codeToExprFormula, codeFormStep]
    simp [buildHist_length, Language.relCode_def, Nat.unpair_pair, List.ofFn_succ,
      codeToExprTerm_encodeTerm, exprFormula_rel, show (Fin.succ 0 : Fin 2) = 1 from rfl]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    have hlt₁ := Language.lt_impCode_left (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    have hlt₂ := Language.lt_impCode_right (Language.encodeBoundedFormula φ₁)
      (Language.encodeBoundedFormula φ₂)
    rw [Language.impCode_def] at hlt₁ hlt₂
    rw [Language.encodeBoundedFormula_imp, Language.impCode_def, codeToExprFormula, codeFormStep]
    simp only [buildHist_length, Nat.unpair_pair, Nat.reduceEqDiff, ↓reduceIte,
      buildHist_getElem? codeFormStep hlt₁, buildHist_getElem? codeFormStep hlt₂,
      Option.getD_some, codeFormStep_buildHist, ih₁, ih₂]
    by_cases h₂ : φ₂ = .falsum
    · subst h₂; simp [Language.encodeBoundedFormula_falsum]; rfl
    · have hne : Language.encodeBoundedFormula φ₂ ≠ Language.falsumCode := by
        rw [← Language.encodeBoundedFormula_falsum (L := LStar) (α := Empty) (k := _),
          ne_eq, Language.encodeBoundedFormula_inj]; exact h₂
      simp [hne, exprFormula_imp_ne_falsum φ₁ φ₂ h₂]
  | all ψ ih =>
    have hlt := Language.lt_allCode (Language.encodeBoundedFormula ψ)
    rw [Language.allCode_def] at hlt
    rw [Language.encodeBoundedFormula_all, Language.allCode_def, codeToExprFormula, codeFormStep]
    simp [buildHist_length, Nat.unpair_pair, buildHist_getElem? codeFormStep hlt,
      codeFormStep_buildHist, ih, exprFormula_all]
private lemma primrec_codeToExprFormula : Primrec codeToExprFormula := by
  let Sym := SyntaxSym LStar; let zC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.zero
  let pC := @Primrec.const; let pCons := @Primrec.list_cons; let pApp := @Primrec.list_append
  have hget : Primrec₂ fun (hist : List (List Sym)) (i : ℕ) ↦ (hist[i]?).getD [] :=
    (Primrec.option_getD.comp Primrec.list_getElem? (pC [])).to₂
  have hlen : Primrec fun hist : List (List Sym) ↦ hist.length := Primrec.list_length
  have htag := Primrec.fst.comp (Primrec.unpair.comp hlen)
  have hbody := Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hb1 := Primrec.fst.comp (Primrec.unpair.comp hbody)
  have hb2 := Primrec.snd.comp (Primrec.unpair.comp hbody)
  have hl := (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp (Primrec.unpair.comp hb2))
  have hu₀ := hget.comp Primrec.id ((Primrec.list_getD 0).comp hl (pC 0))
  have hu₁ := hget.comp Primrec.id ((Primrec.list_getD 0).comp hl (pC 1))
  have hTstep : Primrec codeTermStep :=
    primrec_ite_nat htag 0 (pCons.comp ((primrec_syntaxSym_var (L := LStar)).comp
        (Primrec.nat_div.comp hbody (pC 2))) (pC []))
      (primrec_ite_nat htag 1 (primrec_ite_nat hb1 0
        (primrec_ite_nat (Primrec.fst.comp (Primrec.unpair.comp hb2)) zC
          (pC ([.func 0 .zero] : List Sym)) (pC ([.func 0 .one] : List Sym)))
        (primrec_ite_nat hb1 2 (pCons.comp (pC (.func 2 .add : Sym)) (pApp.comp hu₀ hu₁))
          (pCons.comp (pC (.func 1 .nu : Sym)) hu₀))) (pC []))
  have hcT : Primrec codeToExprTerm := hTstep.comp (primrec_buildHist hTstep)
  have hFstep : Primrec codeFormStep :=
    primrec_ite_nat htag 0 (pC ([.falsum] : List Sym))
      (primrec_ite_nat htag 1 (pCons.comp (pC (.equal : Sym)) (pApp.comp (hcT.comp hb1)
        (hcT.comp hb2)))
      (primrec_ite_nat htag 2 (pCons.comp (pC (.rel 2 .lt : Sym)) (pApp.comp
        (hcT.comp ((Primrec.list_getD 0).comp hl (pC 0)))
        (hcT.comp ((Primrec.list_getD 0).comp hl (pC 1)))))
      (primrec_ite_nat htag 3 (primrec_ite_nat hb2 Language.falsumCode
        (pCons.comp (pC (.neg : Sym)) (hget.comp Primrec.id hb1))
        (pCons.comp (pC (.imp : Sym)) (pApp.comp (hget.comp Primrec.id hb1)
          (hget.comp Primrec.id hb2))))
      (primrec_ite_nat htag 4 (pCons.comp (pC (.all : Sym)) (hget.comp Primrec.id hbody))
        (pC [])))))
  exact hFstep.comp (primrec_buildHist hFstep)

private abbrev LOp := Language.orderedPresburger
private def sixteenMulTerm {α : Type*} (t : LOp.Term α) : LOp.Term α :=
  let t2 := t + t; let t4 := t2 + t2; let t8 := t4 + t4; t8 + t8
private def sixteenTerm {α : Type*} : LOp.Term α := sixteenMulTerm 1
private def thirtyThreeTerm {α : Type*} : LOp.Term α := sixteenTerm + sixteenTerm + 1
private lemma realize_sixteenMulTerm {α : Type*} (v : α → ℕ) (t : LOp.Term α) :
    Term.realize v (sixteenMulTerm t) = 16 * Term.realize v t := by
  simp only [sixteenMulTerm, OrderedPresburger.realize_add]; omega
private def nuDefFormula (p : ℕ) (inp out : Fin p) : LOp.BoundedFormula Empty p :=
  (∃' ((&(inp.castSucc) =' (&(Fin.last p) + &(Fin.last p))) ⊓
      (&(out.castSucc) =' (thirtyThreeTerm + sixteenMulTerm &(inp.castSucc))))) ⊔
    (∃' ((&(inp.castSucc) =' (&(Fin.last p) + &(Fin.last p) + 1)) ⊓
      (&(out.castSucc) =' (sixteenTerm + sixteenMulTerm &(inp.castSucc)))))
private lemma realize_nuDefFormula (p : ℕ) (inp out : Fin p) (ys : Fin p → ℕ) :
    (nuDefFormula p inp out).Realize Empty.elim ys ↔ ys out = nuStar (ys inp) := by
  simp only [nuDefFormula, thirtyThreeTerm, sixteenTerm, BoundedFormula.realize_sup,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
    OrderedPresburger.realize_add, OrderedPresburger.realize_one, realize_sixteenMulTerm]
  by_cases hev : ys inp % 2 = 0
  · rw [nuStar_of_even hev]; refine ⟨?_, fun _ ↦ Or.inl ⟨ys inp / 2, by omega, by omega⟩⟩
    rintro (⟨z, _, hy⟩ | ⟨z, hz, _⟩) <;> omega
  · rw [nuStar_of_odd (by omega)]; refine ⟨?_, fun _ ↦ Or.inr ⟨ys inp / 2, by omega, by omega⟩⟩
    rintro (⟨z, hz, _⟩ | ⟨z, _, hy⟩) <;> omega
private def termEq {k : ℕ} :
    LStar.Term (Empty ⊕ Fin k) → ∀ (m : ℕ), Fin m → k ≤ m → LOp.BoundedFormula Empty m
  | .var (.inl e), _, _, _ => e.elim
  | .var (.inr i), _, out, hk => &out =' &(i.castLE hk)
  | .func .zero _, _, out, _ => &out =' 0
  | .func .one _, _, out, _ => &out =' 1
  | .func .add ts, m, out, hk =>
      ∃' ∃' ((termEq (ts 0) (m + 2) ⟨m, by omega⟩ (by omega) ⊓
          termEq (ts 1) (m + 2) ⟨m + 1, by omega⟩ (by omega)) ⊓
        (&(out.castLE (by omega)) =' (&⟨m, by omega⟩ + &⟨m + 1, by omega⟩)))
  | .func .nu ts, m, out, hk =>
      ∃' (termEq (ts 0) (m + 1) (Fin.last m) (by omega) ⊓
        nuDefFormula (m + 1) (Fin.last m) out.castSucc)
private lemma snoc_lt_nat {m : ℕ} (ys : Fin m → ℕ) (a : ℕ) (i : Fin (m + 1)) (hi : i.val < m) :
    (Fin.snoc ys a : Fin (m + 1) → ℕ) i = ys ⟨i.val, hi⟩ := by
  simpa using Fin.snoc_castSucc (α := fun _ ↦ ℕ) a ys ⟨i.val, hi⟩
private lemma snoc_eq_nat {m : ℕ} (ys : Fin m → ℕ) (a : ℕ) (i : Fin (m + 1)) (hi : i.val = m) :
    (Fin.snoc ys a : Fin (m + 1) → ℕ) i = a := by
  have heq : i = Fin.last m := Fin.ext hi; rw [heq]; exact Fin.snoc_last (α := fun _ ↦ ℕ) a ys
private lemma snoc2_lt {m : ℕ} (ys : Fin m → ℕ) (a b : ℕ) (i : Fin (m + 2)) (hi : i.val < m) :
    (Fin.snoc (Fin.snoc ys a) b : Fin (m + 2) → ℕ) i = ys ⟨i.val, hi⟩ := by
  rw [snoc_lt_nat _ _ _ (hi.trans (Nat.lt_succ_self m)), snoc_lt_nat _ _ _ hi]
private lemma snoc2_fst {m : ℕ} (ys : Fin m → ℕ) (a b : ℕ) :
    (Fin.snoc (Fin.snoc ys a) b : Fin (m + 2) → ℕ) ⟨m, by omega⟩ = a := by
  rw [snoc_lt_nat _ _ _ (show (⟨m, by omega⟩ : Fin (m + 2)).val < m + 1 by simp),
    snoc_eq_nat _ _ _ rfl]
private lemma snoc2_snd {m : ℕ} (ys : Fin m → ℕ) (a b : ℕ) :
    (Fin.snoc (Fin.snoc ys a) b : Fin (m + 2) → ℕ) ⟨m + 1, by omega⟩ = b := snoc_eq_nat _ _ _ rfl
private lemma realize_termEq {k : ℕ} (t : LStar.Term (Empty ⊕ Fin k)) :
    ∀ (m : ℕ) (out : Fin m) (hk : k ≤ m) (ys : Fin m → ℕ),
      (termEq t m out hk).Realize Empty.elim ys ↔
        ys out = @Term.realize LStar ℕ mStarStructure _
          (Sum.elim Empty.elim fun i ↦ ys (i.castLE hk)) t := by
  let _ : CompatibleLStar ℕ := mStarCompatible
  induction t with
  | var x => rcases x with e | i; · exact e.elim
             · intro _ _ _ _; simp [termEq]
  | @func l f ts ih =>
    intro m out hk ys; cases f with
    | zero => simp [termEq, OrderedPresburger.realize_zero]
    | one => simp [termEq, OrderedPresburger.realize_one]
    | add =>
      simp only [termEq, BoundedFormula.realize_ex, BoundedFormula.realize_inf, ih,
        BoundedFormula.realize_bdEqual, OrderedPresburger.realize_add, Function.comp_apply,
        Term.realize_var, Sum.elim_inr, Term.realize_func, funMap_add, snoc2_fst, snoc2_snd]
      have hout (a b : ℕ) :
          (Fin.snoc (Fin.snoc ys a) b : Fin (m + 2) → ℕ) (out.castLE (by omega)) = ys out :=
        snoc2_lt ys a b _ out.isLt
      have hsub (a b : ℕ) : (fun i : Fin k ↦ (Fin.snoc (Fin.snoc ys a) b : Fin (m + 2) → ℕ)
          (i.castLE (by omega))) = fun i ↦ ys (i.castLE hk) :=
        funext fun i ↦ snoc2_lt ys a b _ (i.isLt.trans_le hk)
      simp only [hout, hsub]
      exact ⟨fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ ↦ by rw [← h₁, ← h₂]; exact h,
        fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
    | nu =>
      simp only [termEq, BoundedFormula.realize_ex, BoundedFormula.realize_inf, ih,
        realize_nuDefFormula, Fin.snoc_last, Fin.snoc_castSucc, Term.realize_func]
      have hsub (a : ℕ) : (fun i : Fin k ↦ (Fin.snoc ys a : Fin (m + 1) → ℕ)
          (i.castLE (by omega))) = fun i ↦ ys (i.castLE hk) :=
        funext fun i ↦ snoc_lt_nat ys a _ (i.isLt.trans_le hk)
      simp only [hsub]
      have hnu : Structure.funMap (L := LStar) LStarFunc.nu
          (fun i ↦ (ts i).realize (Sum.elim Empty.elim fun j ↦ ys (j.castLE hk))) =
          nuStar ((ts 0).realize (Sum.elim Empty.elim fun j ↦ ys (j.castLE hk))) := rfl
      rw [hnu]; exact ⟨fun ⟨_, h₁, h₂⟩ ↦ h₂.trans (congrArg nuStar h₁), fun h ↦ ⟨_, rfl, h⟩⟩
private def transFormula : ∀ {k : ℕ}, LStar.BoundedFormula Empty k → LOp.BoundedFormula Empty k
  | _, .falsum => .falsum
  | k, .equal t₁ t₂ =>
      ∃' (termEq t₁ (k + 1) (Fin.last k) (Nat.le_succ k) ⊓
        termEq t₂ (k + 1) (Fin.last k) (Nat.le_succ k))
  | k, .rel .lt ts =>
      ∃' ∃' ((termEq (ts 0) (k + 2) ⟨k, by omega⟩ (by omega) ⊓
          termEq (ts 1) (k + 2) ⟨k + 1, by omega⟩ (by omega)) ⊓
        Term.lt (L := LOp) &⟨k, by omega⟩ &⟨k + 1, by omega⟩)
  | _, .imp φ₁ φ₂ => (transFormula φ₁).imp (transFormula φ₂)
  | _, .all φ => (transFormula φ).all
private lemma realize_transFormula {k : ℕ} (φ : LStar.BoundedFormula Empty k) (ys : Fin k → ℕ) :
    (transFormula φ).Realize Empty.elim ys ↔
      @BoundedFormula.Realize LStar ℕ mStarStructure Empty k φ Empty.elim ys := by
  let _ : CompatibleLStar ℕ := mStarCompatible
  induction φ with
  | falsum => rfl
  | @equal k t₁ t₂ =>
    rw [transFormula]; simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_termEq, Fin.snoc_last]
    have hsub (a : ℕ) : (fun i : Fin k ↦ (Fin.snoc ys a : Fin (k + 1) → ℕ)
        (i.castLE (Nat.le_succ k))) = ys := funext fun i ↦ snoc_lt_nat ys a _ i.isLt
    simp only [hsub]
    change _ ↔ Term.realize (Sum.elim Empty.elim ys) t₁ = Term.realize (Sum.elim Empty.elim ys) t₂
    exact ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁.symm.trans h₂, fun h ↦ ⟨_, rfl, h⟩⟩
  | @rel k _ R ts =>
    cases R; rw [transFormula]; simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_termEq, Term.realize_lt, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      snoc2_fst, snoc2_snd]
    have hsub (a b : ℕ) : (fun i : Fin k ↦ (Fin.snoc (Fin.snoc ys a) b : Fin (k + 2) → ℕ)
        (i.castLE (by omega))) = ys := funext fun i ↦ snoc2_lt ys a b _ i.isLt
    simp only [hsub]
    change _ ↔
      Term.realize (Sum.elim Empty.elim ys) (ts 0) < Term.realize (Sum.elim Empty.elim ys) (ts 1)
    exact ⟨fun ⟨_, _, ⟨h₁, h₂⟩, h⟩ ↦ by rw [← h₁, ← h₂]; exact h,
      fun h ↦ ⟨_, _, ⟨rfl, rfl⟩, h⟩⟩
  | imp _ _ ih₁ ih₂ => simp only [transFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all _ ih => simp only [transFormula, BoundedFormula.Realize, ih]

private def opVarCode (idx : ℕ) : ℕ := Language.varCode (2 * idx + 1)
private def opZeroCode : ℕ := Language.encodeTerm (0 : LOp.Term (Empty ⊕ Fin 0))
private def opOneCode : ℕ := Language.encodeTerm (1 : LOp.Term (Empty ⊕ Fin 0))
private def opAddSym : ℕ := ComputableLanguage.encodeFunc (L := LOp) OrderedPresburger.addFunc
private def opAddCode (c₁ c₂ : ℕ) : ℕ := Language.funcCode 2 opAddSym (Encodable.encode [c₁, c₂])
private def opLeSym : ℕ :=
  ComputableLanguage.encodeRel (L := LOp) (Language.leSymb : LOp.Relations 2)
private def opLeCode (c₁ c₂ : ℕ) : ℕ := Language.relCode 2 opLeSym (Encodable.encode [c₁, c₂])
private def opLtCode (c₁ c₂ : ℕ) : ℕ :=
  Language.andCode (opLeCode c₁ c₂) (Language.negCode (opLeCode c₂ c₁))
private def opSixteenMulCode (c : ℕ) : ℕ :=
  let c2 := opAddCode c c; let c4 := opAddCode c2 c2; let c8 := opAddCode c4 c4; opAddCode c8 c8
private def opSixteenCode : ℕ := opSixteenMulCode opOneCode
private def opThirtyThreeCode : ℕ := opAddCode (opAddCode opSixteenCode opSixteenCode) opOneCode
private def opNuDefCode (p inp out : ℕ) : ℕ :=
  let vp := opVarCode p; let vin := opVarCode inp; let vout := opVarCode out
  let twoVp := opAddCode vp vp; let mulIn := opSixteenMulCode vin
  Language.orCode
    (Language.exCode (Language.andCode (Language.equalCode vin twoVp)
      (Language.equalCode vout (opAddCode opThirtyThreeCode mulIn))))
    (Language.exCode (Language.andCode (Language.equalCode vin (opAddCode twoVp opOneCode))
      (Language.equalCode vout (opAddCode opSixteenCode mulIn))))
private lemma encode_fin_val {m : ℕ} (i : Fin m) : Encodable.encode i = i.val := rfl
private lemma encodeTerm_op_zero {m : ℕ} :
    Language.encodeTerm (0 : LOp.Term (Empty ⊕ Fin m)) = opZeroCode := by
  simp [opZeroCode, OrderedPresburger.zero_def, Constants.term, Language.encodeTerm_func]
private lemma encodeTerm_op_one {m : ℕ} :
    Language.encodeTerm (1 : LOp.Term (Empty ⊕ Fin m)) = opOneCode := by
  simp [opOneCode, OrderedPresburger.one_def, Constants.term, Language.encodeTerm_func]
private lemma encodeTerm_op_add {m : ℕ} (t₁ t₂ : LOp.Term (Empty ⊕ Fin m)) :
    Language.encodeTerm (t₁ + t₂) =
      opAddCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  simp [opAddCode, opAddSym, OrderedPresburger.add_def, Functions.apply₂,
    Language.encodeTerm_func, List.ofFn_succ]
private lemma encodeBoundedFormula_op_lt {m : ℕ} (t₁ t₂ : LOp.Term (Empty ⊕ Fin m)) :
    Language.encodeBoundedFormula (Term.lt t₁ t₂) =
      opLtCode (Language.encodeTerm t₁) (Language.encodeTerm t₂) := by
  simp [Term.lt, Term.le, Relations.boundedFormula₂, Relations.boundedFormula, opLtCode,
    opLeCode, opLeSym, List.ofFn_succ]
private lemma encodeBoundedFormula_nuDefFormula (p : ℕ) (inp out : Fin p) :
    Language.encodeBoundedFormula (nuDefFormula p inp out) = opNuDefCode p inp.val out.val := by
  simp [nuDefFormula, opNuDefCode, opThirtyThreeCode, opSixteenCode, opSixteenMulCode,
    thirtyThreeTerm, sixteenTerm, sixteenMulTerm, opVarCode, encode_fin_val, encodeTerm_op_add,
    encodeTerm_op_one]
private def matGet (T : List (List ℕ)) (m out : ℕ) : ℕ := (((T[m]?).getD [])[out]?).getD 0
private def mkT (B : ℕ) (cell : ℕ → ℕ → ℕ) : List (List ℕ) :=
  (List.range B).map fun m ↦ (List.range B).map fun o ↦ cell m o
private def mkF (B : ℕ) (cell : ℕ → ℕ) : List ℕ := (List.range B).map cell
private lemma matGet_mkT {B m o : ℕ} (cell : ℕ → ℕ → ℕ) (hm : m < B) (ho : o < B) :
    matGet (mkT B cell) m o = cell m o := by
  simp [matGet, mkT, List.getElem?_range hm, List.getElem?_range ho]
private lemma getD_mkF {B k : ℕ} (cell : ℕ → ℕ) (hk : k < B) :
    (mkF B cell).getD k 0 = cell k := by
  simp [mkF, List.getD_eq_getElem?_getD, List.getElem?_range hk]
private def cellNu (T0 : List (List ℕ)) (m o : ℕ) : ℕ :=
  Language.exCode (Language.andCode (matGet T0 (m + 1) m) (opNuDefCode (m + 1) m o))
private def cellAdd (T0 T1 : List (List ℕ)) (m o : ℕ) : ℕ :=
  Language.exCode (Language.exCode (Language.andCode
    (Language.andCode (matGet T0 (m + 2) m) (matGet T1 (m + 2) (m + 1)))
    (Language.equalCode (opVarCode o) (opAddCode (opVarCode m) (opVarCode (m + 1))))))
private def cellEq (T0 T1 : List (List ℕ)) (k : ℕ) : ℕ :=
  Language.exCode (Language.andCode (matGet T0 (k + 1) k) (matGet T1 (k + 1) k))
private def cellLt (T0 T1 : List (List ℕ)) (k : ℕ) : ℕ :=
  Language.exCode (Language.exCode (Language.andCode
    (Language.andCode (matGet T0 (k + 2) k) (matGet T1 (k + 2) (k + 1)))
    (opLtCode (opVarCode k) (opVarCode (k + 1)))))
private abbrev FullSt := List (ℕ × List (List ℕ)) × List (ℕ × List ℕ)
private def fullStep (B : ℕ) (s : SyntaxSym LStar) (st : FullSt) : FullSt :=
  let ts := st.1; let fs := st.2; let tg := (symTag s).1; let idx := (symTag s).2
  let (t0, T0) := ts.getD 0 (0, []); let (t1, T1) := ts.getD 1 (0, [])
  let (f0, F0) := fs.getD 0 (0, []); let (f1, F1) := fs.getD 1 (0, [])
  let zC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.zero
  let oC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.one
  let aC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.add
  let nC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.nu
  let ltC := ComputableLanguage.encodeRel (L := LStar) LStarRel.lt
  if tg = 0 then ((Language.funcCode 0 zC (Encodable.encode ([] : List ℕ)),
      mkT B fun _ o ↦ Language.equalCode (opVarCode o) opZeroCode) :: ts, fs)
  else if tg = 1 then ((Language.funcCode 0 oC (Encodable.encode ([] : List ℕ)),
      mkT B fun _ o ↦ Language.equalCode (opVarCode o) opOneCode) :: ts, fs)
  else if tg = 2 then
    ((Language.funcCode 1 nC (Encodable.encode [t0]), mkT B (cellNu T0)) :: ts.tail, fs)
  else if tg = 3 then
    ((Language.funcCode 2 aC (Encodable.encode [t0, t1]), mkT B (cellAdd T0 T1)) :: ts.tail.tail,
      fs)
  else if tg = 4 then (ts, (Language.falsumCode, mkF B fun _ ↦ Language.falsumCode) :: fs)
  else if tg = 5 then (ts.tail.tail, (Language.equalCode t0 t1, mkF B (cellEq T0 T1)) :: fs)
  else if tg = 6 then
    (ts.tail.tail, (Language.relCode 2 ltC (Encodable.encode [t0, t1]), mkF B (cellLt T0 T1)) :: fs)
  else if tg = 7 then (ts, (Language.negCode f0,
      mkF B fun k ↦ Language.impCode (F0.getD k 0) Language.falsumCode) :: fs.tail)
  else if tg = 8 then (ts, (Language.impCode f0 f1,
      mkF B fun k ↦ Language.impCode (F0.getD k 0) (F1.getD k 0)) :: fs.tail.tail)
  else if tg = 9 then
    (ts, (Language.allCode f0, mkF B fun k ↦ Language.allCode (F0.getD (k + 1) 0)) :: fs.tail)
  else if tg = 10 then
    ((opVarCode idx, mkT B fun _ o ↦ Language.equalCode (opVarCode o) (opVarCode idx)) :: ts, fs)
  else st
private def runFull (η : List (SyntaxSym LStar)) : ℕ × ℕ :=
  let top := ((η.foldr (fullStep (2 * η.length + 1)) ([], [])).2).getD 0 (0, [])
  (top.1, top.2.getD 0 0)
private lemma foldr_fullStep_exprTerm (B : ℕ) {k : ℕ} (t : LStar.Term (Empty ⊕ Fin k)) :
    ∀ (rest : List (SyntaxSym LStar)) (st : FullSt),
      ∃ T : List (List ℕ),
        (exprTerm t ++ rest).foldr (fullStep B) st =
          ((Language.encodeTerm t, T) :: (rest.foldr (fullStep B) st).1,
            (rest.foldr (fullStep B) st).2) ∧
        ∀ (m : ℕ) (out : Fin m) (hk : k ≤ m), m + 2 * (exprTerm t).length + 1 ≤ B →
          matGet T m out.val = Language.encodeBoundedFormula (termEq t m out hk) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    · intro rest st
      refine ⟨mkT B fun _ o ↦ Language.equalCode (opVarCode o) (opVarCode i.val),
        by simp [exprTerm_var_inr, fullStep, symTag_var, Language.encodeTerm_var, opVarCode,
          encode_fin_val], fun m out hk hB ↦ ?_⟩
      have hm : m < B := by simp only [exprTerm_var_inr, List.length_singleton] at hB; omega
      rw [matGet_mkT _ hm (out.isLt.trans hm)]; simp [termEq, opVarCode, encode_fin_val]
  | @func l f ts ih =>
    intro rest st; cases f with
    | zero =>
      refine ⟨mkT B fun _ o ↦ Language.equalCode (opVarCode o) opZeroCode,
        by simp [exprTerm_func, fullStep, symTag, Language.encodeTerm_func], fun m out hk hB ↦ ?_⟩
      have hm : m < B := by simp [exprTerm_func] at hB; omega
      rw [matGet_mkT _ hm (out.isLt.trans hm)]
      simp [termEq, opVarCode, encode_fin_val, encodeTerm_op_zero]
    | one =>
      refine ⟨mkT B fun _ o ↦ Language.equalCode (opVarCode o) opOneCode,
        by simp [exprTerm_func, fullStep, symTag, Language.encodeTerm_func], fun m out hk hB ↦ ?_⟩
      have hm : m < B := by simp [exprTerm_func] at hB; omega
      rw [matGet_mkT _ hm (out.isLt.trans hm)]
      simp [termEq, opVarCode, encode_fin_val, encodeTerm_op_one]
    | add =>
      obtain ⟨T1, hT1, hEq1⟩ := ih 1 rest st
      obtain ⟨T0, hT0, hEq0⟩ := ih 0 (exprTerm (ts 1) ++ rest) st
      refine ⟨mkT B (cellAdd T0 T1), ?_, fun m out hk hB ↦ ?_⟩
      · simp only [exprTerm_func, List.ofFn_succ, show (Fin.succ 0 : Fin 2) = 1 from rfl,
          List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
          List.append_assoc, List.foldr_cons, hT0, hT1]
        simp [fullStep, symTag, Language.encodeTerm_func, List.ofFn_succ,
          show (Fin.succ 0 : Fin 2) = 1 from rfl]
      · have hlen : (exprTerm (Term.func LStarFunc.add ts)).length =
            (exprTerm (ts 0)).length + (exprTerm (ts 1)).length + 1 := by
          simp only [exprTerm_func, List.ofFn_succ, show (Fin.succ 0 : Fin 2) = 1 from rfl,
            List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
            List.length_append]
        rw [matGet_mkT _ (by omega) (out.isLt.trans (by omega)), cellAdd,
          hEq0 (m + 2) ⟨m, by omega⟩ (by omega) (by omega),
          hEq1 (m + 2) ⟨m + 1, by omega⟩ (by omega) (by omega)]
        simp [termEq, opVarCode, encode_fin_val, encodeTerm_op_add]
    | nu =>
      obtain ⟨T0, hT0, hEq0⟩ := ih 0 rest st
      refine ⟨mkT B (cellNu T0), ?_, fun m out hk hB ↦ ?_⟩
      · simp only [exprTerm_func, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.cons_append, List.foldr_cons, hT0]
        simp [fullStep, symTag, Language.encodeTerm_func, List.ofFn_succ]
      · have hlen : (exprTerm (Term.func LStarFunc.nu ts)).length =
            (exprTerm (ts 0)).length + 1 := by simp [exprTerm_func, List.ofFn_succ]
        have eq0 := hEq0 (m + 1) (Fin.last m) (by omega) (by omega)
        rw [show (Fin.last m).val = m from rfl] at eq0
        rw [matGet_mkT _ (by omega) (out.isLt.trans (by omega)), cellNu, eq0]
        simp [termEq, encodeBoundedFormula_nuDefFormula]
private lemma foldr_fullStep_exprFormula (B : ℕ) :
    ∀ {k : ℕ} (φ : LStar.BoundedFormula Empty k) (rest : List (SyntaxSym LStar)) (st : FullSt),
      ∃ F : List ℕ,
        (exprFormula φ ++ rest).foldr (fullStep B) st =
          ((rest.foldr (fullStep B) st).1,
            (Language.encodeBoundedFormula φ, F) :: (rest.foldr (fullStep B) st).2) ∧
        (k + 2 * (exprFormula φ).length + 1 ≤ B →
          F.getD k 0 = Language.encodeBoundedFormula (transFormula φ))
  | k, .falsum, rest, st =>
    ⟨mkF B fun _ ↦ Language.falsumCode, by simp [exprFormula_falsum, fullStep, symTag], fun hB ↦ by
      have hk : k < B := by simp only [exprFormula_falsum, List.length_singleton] at hB; omega
      rw [getD_mkF _ hk]; simp [transFormula]⟩
  | k, .equal t₁ t₂, rest, st => by
    obtain ⟨T2, hT2, hEq2⟩ := foldr_fullStep_exprTerm B t₂ rest st
    obtain ⟨T1, hT1, hEq1⟩ := foldr_fullStep_exprTerm B t₁ (exprTerm t₂ ++ rest) st
    refine ⟨mkF B (cellEq T1 T2), ?_, fun hB ↦ ?_⟩
    · simp only [exprFormula_equal, List.cons_append, List.append_assoc, List.foldr_cons, hT1, hT2]
      simp [fullStep, symTag]
    · have hlen : (exprFormula (BoundedFormula.equal t₁ t₂)).length =
          (exprTerm t₁).length + (exprTerm t₂).length + 1 := by
        simp only [exprFormula_equal, List.length_cons, List.length_append]
      have eq1 := hEq1 (k + 1) (Fin.last k) (Nat.le_succ k) (by omega)
      have eq2 := hEq2 (k + 1) (Fin.last k) (Nat.le_succ k) (by omega)
      rw [show (Fin.last k).val = k from rfl] at eq1 eq2
      rw [getD_mkF _ (by omega), cellEq, eq1, eq2]; simp [transFormula]
  | k, .rel .lt ts, rest, st => by
    obtain ⟨T1, hT1, hEq1⟩ := foldr_fullStep_exprTerm B (ts 1) rest st
    obtain ⟨T0, hT0, hEq0⟩ := foldr_fullStep_exprTerm B (ts 0) (exprTerm (ts 1) ++ rest) st
    refine ⟨mkF B (cellLt T0 T1), ?_, fun hB ↦ ?_⟩
    · simp only [exprFormula_rel, List.ofFn_succ, show (Fin.succ 0 : Fin 2) = 1 from rfl,
        List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append,
        List.append_assoc, List.foldr_cons, hT0, hT1]
      simp [fullStep, symTag, Language.encodeBoundedFormula_rel, List.ofFn_succ,
        show (Fin.succ 0 : Fin 2) = 1 from rfl]
    · have hlen : (exprFormula (BoundedFormula.rel LStarRel.lt ts)).length =
          (exprTerm (ts 0)).length + (exprTerm (ts 1)).length + 1 := by
        simp only [exprFormula_rel, List.ofFn_succ, show (Fin.succ 0 : Fin 2) = 1 from rfl,
          List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_cons,
          List.length_append]
      rw [getD_mkF _ (by omega), cellLt, hEq0 (k + 2) ⟨k, by omega⟩ (by omega) (by omega),
        hEq1 (k + 2) ⟨k + 1, by omega⟩ (by omega) (by omega)]
      simp [transFormula, encodeBoundedFormula_op_lt, opVarCode, encode_fin_val]
  | k, .imp φ₁ φ₂, rest, st => by
    by_cases h₂ : φ₂ = .falsum
    · subst h₂; obtain ⟨F1, hF1, hEq1⟩ := foldr_fullStep_exprFormula B φ₁ rest st
      refine ⟨mkF B fun x ↦ Language.impCode (F1.getD x 0) Language.falsumCode, ?_, fun hB ↦ ?_⟩
      · change (exprFormula (∼φ₁) ++ rest).foldr (fullStep B) st = _
        simp only [exprFormula_not, List.cons_append, List.foldr_cons, hF1]
        simp [fullStep, symTag, Language.negCode_def]
      · have hlen : (exprFormula (φ₁.imp .falsum)).length = (exprFormula φ₁).length + 1 := rfl
        rw [getD_mkF _ (by omega), hEq1 (by omega)]; simp [transFormula]
    · obtain ⟨F2, hF2, hEq2⟩ := foldr_fullStep_exprFormula B φ₂ rest st
      obtain ⟨F1, hF1, hEq1⟩ := foldr_fullStep_exprFormula B φ₁ (exprFormula φ₂ ++ rest) st
      refine ⟨mkF B fun x ↦ Language.impCode (F1.getD x 0) (F2.getD x 0), ?_, fun hB ↦ ?_⟩
      · rw [exprFormula_imp_ne_falsum φ₁ φ₂ h₂]
        simp only [List.cons_append, List.append_assoc, List.foldr_cons, hF1, hF2]
        simp [fullStep, symTag]
      · have hlen : (exprFormula (φ₁.imp φ₂)).length =
            (exprFormula φ₁).length + (exprFormula φ₂).length + 1 := by
          rw [exprFormula_imp_ne_falsum φ₁ φ₂ h₂]; simp only [List.length_cons, List.length_append]
        rw [getD_mkF _ (by omega), hEq1 (by omega), hEq2 (by omega)]; simp [transFormula]
  | k, .all φ, rest, st => by
    obtain ⟨F0, hF0, hEq0⟩ := foldr_fullStep_exprFormula B φ rest st
    refine ⟨mkF B fun x ↦ Language.allCode (F0.getD (x + 1) 0), ?_, fun hB ↦ ?_⟩
    · simp only [exprFormula_all, List.cons_append, List.foldr_cons, hF0]; simp [fullStep, symTag]
    · have hlen : (exprFormula φ.all).length = (exprFormula φ).length + 1 := rfl
      rw [getD_mkF _ (by omega), hEq0 (by omega)]; simp [transFormula]
private lemma runFull_exprSentence (σ : LStar.Sentence) :
    runFull (exprSentence σ) =
      (Language.encodeSentence σ, Language.encodeSentence (transFormula σ)) := by
  rw [exprSentence_def]
  obtain ⟨F, hF, hEq⟩ := foldr_fullStep_exprFormula (2 * (exprFormula σ).length + 1) σ [] ([], [])
  simp only [List.append_nil, List.foldr_nil] at hF
  rw [runFull, hF]; change (Language.encodeBoundedFormula σ, F.getD 0 0) = _
  rw [hEq (by omega), Language.encodeSentence_def, Language.encodeFormula_def,
    Language.encodeSentence_def, Language.encodeFormula_def]

private lemma primrec_runFull : Primrec runFull := by
  let Sym := SyntaxSym LStar; let P := ℕ × (Sym × FullSt)
  let pC := @Primrec.const; let pP := @Primrec.pair; let p1 := @Primrec.fst; let p2 := @Primrec.snd
  let pEx := Language.primrec_exCode; let pAnd := Language.primrec₂_andCode
  let pEq := Language.primrec₂_equalCode; let pImp := Language.primrec₂_impCode
  let zC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.zero
  let oC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.one
  let aC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.add
  let nC := ComputableLanguage.encodeFunc (L := LStar) LStarFunc.nu
  let ltC := ComputableLanguage.encodeRel (L := LStar) LStarRel.lt
  have pv : Primrec opVarCode := Language.primrec_varCode.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (pC 2) Primrec.id) (pC 1))
  have pa : Primrec₂ opAddCode :=
    (Language.primrec_funcCode.comp (pP (pC (2, opAddSym))
      (Primrec.encode.comp (Primrec.list_cons.comp p1 (Primrec.list_cons.comp p2 (pC [])))))).to₂
  have plt : Primrec₂ opLtCode := by
    have hle : Primrec₂ opLeCode := (Language.primrec_relCode.comp (pP (pC (2, opLeSym))
      (Primrec.encode.comp (Primrec.list_cons.comp p1 (Primrec.list_cons.comp p2 (pC [])))))).to₂
    exact (pAnd.comp (hle.comp p1 p2) (Language.primrec_negCode.comp (hle.comp p2 p1))).to₂
  have pnu : Primrec fun p : (ℕ × ℕ) × ℕ ↦ opNuDefCode p.1.1 p.1.2 p.2 := by
    have h2 := pa.comp Primrec.id Primrec.id; have h4 := pa.comp h2 h2
    have hsix : Primrec opSixteenMulCode := pa.comp (pa.comp h4 h4) (pa.comp h4 h4)
    have hvp : Primrec fun p : (ℕ × ℕ) × ℕ ↦ opVarCode p.1.1 := pv.comp (p1.comp p1)
    have hvin : Primrec fun p : (ℕ × ℕ) × ℕ ↦ opVarCode p.1.2 := pv.comp (p2.comp p1)
    have hvout : Primrec fun p : (ℕ × ℕ) × ℕ ↦ opVarCode p.2 := pv.comp p2
    have htwo := pa.comp hvp hvp; have hmul := hsix.comp hvin
    exact Language.primrec₂_orCode.comp
      (pEx.comp (pAnd.comp (pEq.comp hvin htwo) (pEq.comp hvout (pa.comp (pC opThirtyThreeCode)
        hmul))))
      (pEx.comp (pAnd.comp (pEq.comp hvin (pa.comp htwo (pC opOneCode)))
        (pEq.comp hvout (pa.comp (pC opSixteenCode) hmul))))
  have hmat : Primrec fun q : (List (List ℕ) × ℕ) × ℕ ↦ matGet q.1.1 q.1.2 q.2 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (p1.comp p1) (p2.comp p1)) (pC [])) p2) (pC 0)
  have hB : Primrec fun p : P ↦ p.1 := p1
  have hs : Primrec fun p : P ↦ p.2.1 := p1.comp p2
  have hst : Primrec fun p : P ↦ p.2.2 := p2.comp p2
  have hts := p1.comp hst; have hfs := p2.comp hst
  have htg := p1.comp (primrec_symTag.comp hs); have hidx := p2.comp (primrec_symTag.comp hs)
  have hpT0 := (Primrec.list_getD (0, [])).comp hts (pC 0)
  have hpT1 := (Primrec.list_getD (0, [])).comp hts (pC 1)
  have hpF0 := (Primrec.list_getD (0, [])).comp hfs (pC 0)
  have hpF1 := (Primrec.list_getD (0, [])).comp hfs (pC 1)
  have ht0 := p1.comp hpT0; have hT0 := p2.comp hpT0
  have ht1 := p1.comp hpT1; have hT1 := p2.comp hpT1
  have hf0 := p1.comp hpF0; have hF0 := p2.comp hpF0
  have hf1 := p1.comp hpF1; have hF1 := p2.comp hpF1
  have hts1 := Primrec.list_tail.comp hts; have hts2 := Primrec.list_tail.comp hts1
  have hfs1 := Primrec.list_tail.comp hfs; have hfs2 := Primrec.list_tail.comp hfs1
  have henc1 := Primrec.encode.comp (Primrec.list_cons.comp ht0 (pC []))
  have henc2 := Primrec.encode.comp
    (Primrec.list_cons.comp ht0 (Primrec.list_cons.comp ht1 (pC [])))
  have pMkT {c : (P × ℕ) × ℕ → ℕ} (hc : Primrec c) :
      Primrec fun p : P ↦ mkT p.1 fun m o ↦ c ((p, m), o) :=
    Primrec.list_map (Primrec.list_range.comp hB)
      (Primrec.list_map (Primrec.list_range.comp (hB.comp p1)) hc.to₂).to₂
  have pMkF {c : P × ℕ → ℕ} (hc : Primrec c) : Primrec fun p : P ↦ mkF p.1 (c ⟨p, ·⟩) :=
    Primrec.list_map (Primrec.list_range.comp hB) hc.to₂
  have hp2 : Primrec fun q : (P × ℕ) × ℕ ↦ q.1.1 := p1.comp p1
  have hm2 : Primrec fun q : (P × ℕ) × ℕ ↦ q.1.2 := p2.comp p1
  have ho2 : Primrec fun q : (P × ℕ) × ℕ ↦ q.2 := p2
  have hm2_1 := Primrec.succ.comp hm2; have hm2_2 := Primrec.succ.comp hm2_1
  have hp1 : Primrec fun q : P × ℕ ↦ q.1 := p1; have hk1 : Primrec fun q : P × ℕ ↦ q.2 := p2
  have hk1_1 := Primrec.succ.comp hk1; have hk1_2 := Primrec.succ.comp hk1_1
  have pushT {fc : P → ℕ} {fm : P → List (List ℕ)} {ft : P → List (ℕ × List (List ℕ))}
      (hc : Primrec fc) (hM : Primrec fm) (htl : Primrec ft) :=
    pP (Primrec.list_cons.comp (pP hc hM) htl) hfs
  have pushF {ft : P → List (ℕ × List (List ℕ))} {fc : P → ℕ} {fv : P → List ℕ}
      {ff : P → List (ℕ × List ℕ)} (htlT : Primrec ft) (hc : Primrec fc) (hV : Primrec fv)
      (htlF : Primrec ff) := pP htlT (Primrec.list_cons.comp (pP hc hV) htlF)
  have b0 := pushT (pC (Language.funcCode 0 zC (Encodable.encode ([] : List ℕ))))
    (pMkT (pEq.comp (pv.comp ho2) (pC opZeroCode))) hts
  have b1 := pushT (pC (Language.funcCode 0 oC (Encodable.encode ([] : List ℕ))))
    (pMkT (pEq.comp (pv.comp ho2) (pC opOneCode))) hts
  have b2 := pushT (Language.primrec_funcCode.comp (pP (pC (1, nC)) henc1))
    (pMkT (pEx.comp (pAnd.comp (hmat.comp (pP (pP (hT0.comp hp2) hm2_1) hm2))
      (pnu.comp (pP (pP hm2_1 hm2) ho2))))) hts1
  have b3 := pushT (Language.primrec_funcCode.comp (pP (pC (2, aC)) henc2))
    (pMkT (pEx.comp (pEx.comp (pAnd.comp (pAnd.comp (hmat.comp (pP (pP (hT0.comp hp2) hm2_2) hm2))
      (hmat.comp (pP (pP (hT1.comp hp2) hm2_2) hm2_1)))
      (pEq.comp (pv.comp ho2) (pa.comp (pv.comp hm2) (pv.comp hm2_1))))))) hts2
  have b4 := pushF hts (pC Language.falsumCode) (pMkF (pC Language.falsumCode)) hfs
  have b5 := pushF hts2 (pEq.comp ht0 ht1) (pMkF (pEx.comp (pAnd.comp
    (hmat.comp (pP (pP (hT0.comp hp1) hk1_1) hk1))
    (hmat.comp (pP (pP (hT1.comp hp1) hk1_1) hk1))))) hfs
  have b6 := pushF hts2 (Language.primrec_relCode.comp (pP (pC (2, ltC)) henc2))
    (pMkF (pEx.comp (pEx.comp (pAnd.comp (pAnd.comp (hmat.comp (pP (pP (hT0.comp hp1) hk1_2) hk1))
      (hmat.comp (pP (pP (hT1.comp hp1) hk1_2) hk1_1)))
      (plt.comp (pv.comp hk1) (pv.comp hk1_1)))))) hfs
  have b7 := pushF hts (Language.primrec_negCode.comp hf0) (pMkF (pImp.comp
    ((Primrec.list_getD 0).comp (hF0.comp hp1) hk1) (pC Language.falsumCode))) hfs1
  have b8 := pushF hts (pImp.comp hf0 hf1) (pMkF (pImp.comp
    ((Primrec.list_getD 0).comp (hF0.comp hp1) hk1)
    ((Primrec.list_getD 0).comp (hF1.comp hp1) hk1))) hfs2
  have b9 := pushF hts (Language.primrec_allCode.comp hf0) (pMkF (Language.primrec_allCode.comp
    ((Primrec.list_getD 0).comp (hF0.comp hp1) hk1_1))) hfs1
  have b10 := pushT (pv.comp hidx) (pMkT (pEq.comp (pv.comp ho2) (pv.comp (hidx.comp hp2)))) hts
  have hstep : Primrec fun p : P ↦ fullStep p.1 p.2.1 p.2.2 :=
    primrec_ite_nat htg 0 b0 (primrec_ite_nat htg 1 b1 (primrec_ite_nat htg 2 b2
      (primrec_ite_nat htg 3 b3 (primrec_ite_nat htg 4 b4 (primrec_ite_nat htg 5 b5
        (primrec_ite_nat htg 6 b6 (primrec_ite_nat htg 7 b7 (primrec_ite_nat htg 8 b8
          (primrec_ite_nat htg 9 b9 (primrec_ite_nat htg 10 b10 hst))))))))))
  have hBlen : Primrec fun η : List Sym ↦ 2 * η.length + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (pC 2) Primrec.list_length) (pC 1)
  have htop := (Primrec.list_getD (0, [])).comp (p2.comp (Primrec.list_foldr Primrec.id
    (pC ([], [])) (hstep.comp (pP (hBlen.comp p1) p2)).to₂)) (pC 0)
  exact pP (p1.comp htop) ((Primrec.list_getD 0).comp (p2.comp htop) (pC 0))
/-- **Decidability of $T^*$**: $T^*$ is decidable via computable $\{1, +\}$-elimination of $\nu^*$
to ordered Presburger arithmetic on `ℕ`. -/
theorem tStar_isDecidable : TStar.IsDecidable := by
  refine Theory.isDecidable_of_computable_reduction (fun σ ↦ transFormula σ)
    ⟨fun c ↦ (runFull (codeToExprFormula c)).2,
      (Primrec.snd.comp (primrec_runFull.comp primrec_codeToExprFormula)).to_comp, fun σ ↦ ?_⟩
    (fun σ ↦ ?_) OrderedPresburger.completeTheory_nat_isDecidable
  · dsimp only; rw [Language.encodeSentence_def, Language.encodeFormula_def,
      codeToExprFormula_encodeBoundedFormula, ← exprSentence_def, runFull_exprSentence]
  · let _ : LStar.Structure ℕ := mStarStructure
    rw [tStar_isDeductivelyClosed.models_iff_mem, mem_tStar_iff,
      (Theory.completeTheory_isDeductivelyClosed ℕ).models_iff_mem, Language.mem_completeTheory,
      sentence_realize_iff_empty, sentence_realize_iff_empty]
    exact (realize_transFormula σ Fin.elim0).symm

/-! ### 3. Parity-Modified Ackermann Coding $\llcorner \cdot \lrcorner$ -/

private lemma computablePred_trueSentenceExpr :
    ComputablePred fun η : List (SyntaxSym LStar) ↦
      ∃ σ : LStar.Sentence, exprSentence σ = η ∧ σ ∈ TStar := by
  classical
  let parseCand (η : List (SyntaxSym LStar)) : ℕ := (runFull η).1
  have hpC : Primrec parseCand := Primrec.fst.comp primrec_runFull
  have hd1 :=
    (tStar_isDeductivelyClosed.isDecidable_iff.1 tStar_isDecidable).decide.comp hpC.to_comp
  have hd2 := (Primrec.eq (α := List (SyntaxSym LStar))).decide.comp
    (primrec_codeToExprFormula.comp hpC) Primrec.id |>.to_comp
  have hand : ComputablePred fun η : List (SyntaxSym LStar) ↦
      Language.theoryCodes LStar TStar (parseCand η) ∧ codeToExprFormula (parseCand η) = η :=
    (Computable.computablePred (p := fun η ↦ (decide (Language.theoryCodes LStar TStar
      (parseCand η)) && decide (codeToExprFormula (parseCand η) = η)) = true)
      (Primrec.and.to_comp.comp hd1 hd2)).of_eq fun _ ↦ by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine hand.of_eq fun η ↦ ⟨?_, ?_⟩
  · rintro ⟨⟨σ, hσT, hcode⟩, hexpr⟩
    rw [← hcode, Language.encodeSentence_def, Language.encodeFormula_def,
      codeToExprFormula_encodeBoundedFormula] at hexpr; exact ⟨σ, hexpr, hσT⟩
  · rintro ⟨σ, rfl, hσT⟩
    rw [show parseCand (exprSentence σ) = Language.encodeSentence σ from
      congrArg Prod.fst (runFull_exprSentence σ)]
    exact ⟨⟨σ, hσT, rfl⟩, codeToExprFormula_encodeBoundedFormula σ⟩
/-- Parity-modified Ackermann coding $\llcorner \eta \lrcorner$ on $\mathcal{L}^*$. -/
noncomputable def newCode (η : List (SyntaxSym LStar)) : ℕ := by
  classical
  exact if ∃ σ : LStar.Sentence, exprSentence σ = η ∧ σ ∈ TStar
    then 2 * ackermannCode η else 1 + 2 * ackermannCode η
theorem newCode_def (η : List (SyntaxSym LStar)) :
    newCode η = by
      classical
      exact if ∃ σ : LStar.Sentence, exprSentence σ = η ∧ σ ∈ TStar
        then 2 * ackermannCode η else 1 + 2 * ackermannCode η := rfl
/-- Evaluation of `newCode` on expressions representing a `TStar`-true sentence. -/
theorem newCode_of_exists_mem_tStar {η : List (SyntaxSym LStar)}
    (h : ∃ σ : LStar.Sentence, exprSentence σ = η ∧ σ ∈ TStar) :
    newCode η = 2 * ackermannCode η := by
  classical
  exact ite_eq_left_iff.2 fun hn ↦ (hn h).elim
/-- Evaluation of `newCode` on expressions not representing a `TStar`-true sentence. -/
theorem newCode_of_not_exists_mem_tStar {η : List (SyntaxSym LStar)}
    (h : ¬ ∃ σ : LStar.Sentence, exprSentence σ = η ∧ σ ∈ TStar) :
    newCode η = 1 + 2 * ackermannCode η := by
  classical
  exact ite_eq_right_iff.2 fun hp ↦ (h hp).elim
@[simp, grind =] theorem newCode_div_two (η : List (SyntaxSym LStar)) :
    newCode η / 2 = ackermannCode η := by
  by_cases h : ∃ σ : LStar.Sentence, exprSentence σ = η ∧ σ ∈ TStar
  · rw [newCode_of_exists_mem_tStar h]; omega
  · rw [newCode_of_not_exists_mem_tStar h]; omega
/-- `newCode` is injective on `List (SyntaxSym LStar)`. -/
theorem newCode_injective : Function.Injective newCode := fun η₁ η₂ h ↦
  ackermannCode_injective (by rw [← newCode_div_two η₁, h, newCode_div_two η₂])
/-- `newCode` is computable on `List (SyntaxSym LStar)`. -/
theorem computable_newCode : Computable newCode := by
  classical
  have hbr1 : Computable fun η : List (SyntaxSym LStar) ↦ 2 * ackermannCode η :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) computable_ackermannCode
  have hbr2 : Computable fun η : List (SyntaxSym LStar) ↦ 1 + 2 * ackermannCode η :=
    Primrec.nat_add.to_comp.comp (Computable.const 1) hbr1
  exact (Computable.cond computablePred_trueSentenceExpr.decide hbr1 hbr2).of_eq fun η ↦ by
    simp only [Bool.cond_decide, newCode_def]
/-- Parity-modified Ackermann coding $\llcorner \cdot \lrcorner$ bundled as a
`GodelCoding LStar`. -/
noncomputable def newCoding : GodelCoding LStar where
  toNat := newCode; toNat_injective := newCode_injective; computable_toNat := computable_newCode
@[simp, grind =] theorem newCoding_toNat (η : List (SyntaxSym LStar)) :
    newCoding.toNat η = newCode η := rfl
/-- Closed numeral term $\overline{\llcorner \sigma \lrcorner}$ quoting `σ` under `newCoding`. -/
noncomputable def newQuoteTerm {α : Type*} (σ : LStar.Sentence) : LStar.Term α :=
  quoteTerm newCoding σ
theorem newQuoteTerm_def {α : Type*} (σ : LStar.Sentence) :
    (newQuoteTerm σ : LStar.Term α) = quoteTerm newCoding σ := rfl
private lemma exists_exprSentence_eq_and_mem_tStar_iff (σ : LStar.Sentence) :
    (∃ τ : LStar.Sentence, exprSentence τ = exprSentence σ ∧ τ ∈ TStar) ↔ σ ∈ TStar :=
  ⟨fun ⟨_, heq, hT⟩ ↦ exprSentence_injective heq ▸ hT, fun hT ↦ ⟨σ, rfl, hT⟩⟩
/-- For every `TStar`-true sentence `σ`, `newCoding.codeSentence σ = 2 * ackermannCode ...`. -/
theorem newCoding_codeSentence_of_mem_tStar {σ : LStar.Sentence} (hσ : σ ∈ TStar) :
    newCoding.codeSentence σ = 2 * ackermannCode (exprSentence σ) :=
  newCode_of_exists_mem_tStar ((exists_exprSentence_eq_and_mem_tStar_iff σ).2 hσ)
/-- For every `TStar`-false sentence `σ`, `newCoding.codeSentence σ = 1 + 2 * ackermannCode ...`. -/
theorem newCoding_codeSentence_of_not_mem_tStar {σ : LStar.Sentence} (hσ : σ ∉ TStar) :
    newCoding.codeSentence σ = 1 + 2 * ackermannCode (exprSentence σ) :=
  newCode_of_not_exists_mem_tStar (mt (exists_exprSentence_eq_and_mem_tStar_iff σ).1 hσ)
/-- `newCoding.codeSentence σ` is even if and only if `σ ∈ TStar`. -/
theorem even_newCoding_codeSentence_iff (σ : LStar.Sentence) :
    (∃ y : ℕ, newCoding.codeSentence σ = y + y) ↔ σ ∈ TStar := by
  by_cases hσ : σ ∈ TStar
  · rw [newCoding_codeSentence_of_mem_tStar hσ]
    exact ⟨fun _ ↦ hσ, fun _ ↦ ⟨ackermannCode (exprSentence σ), by omega⟩⟩
  · rw [newCoding_codeSentence_of_not_mem_tStar hσ]
    exact ⟨fun ⟨y, hy⟩ ↦ by omega, fun h ↦ absurd h hσ⟩

/-! ### 4. Negation Law and Non-Sentence Behavior -/

/-- $\nu^*$ calculates sentence negation under `newCoding`. -/
theorem nuStar_codeSentence (σ : LStar.Sentence) :
    nuStar (newCoding.codeSentence σ) = newCoding.codeSentence (∼σ) := by
  have hneg := ackermannCode_neg_cons (exprSentence_ne_nil σ)
  by_cases hσ : σ ∈ TStar
  · have hnot : (∼σ) ∉ TStar := by
      let _ : LStar.Structure ℕ := mStarStructure
      rw [mem_tStar_iff, Sentence.realize_not]; exact not_not_intro ((mem_tStar_iff σ).1 hσ)
    rw [newCoding_codeSentence_of_mem_tStar hσ, newCoding_codeSentence_of_not_mem_tStar hnot,
      exprSentence_not, hneg, nuStar_two_mul]; omega
  · have hnot : (∼σ) ∈ TStar := by
      let _ : LStar.Structure ℕ := mStarStructure
      rw [mem_tStar_iff, Sentence.realize_not]; exact mt (mem_tStar_iff σ).2 hσ
    rw [newCoding_codeSentence_of_not_mem_tStar hσ, newCoding_codeSentence_of_mem_tStar hnot,
      exprSentence_not, hneg, nuStar_one_add_two_mul]; omega
/-- Prepending `.neg` to a non-sentence expression preserves non-sentencehood. -/
theorem not_sentence_neg_cons {η : List (SyntaxSym LStar)}
    (hη : ∀ σ : LStar.Sentence, exprSentence σ ≠ η) :
    ∀ τ : LStar.Sentence, exprSentence τ ≠ .neg :: η := by
  intro τ hτ; cases τ with
  | imp φ χ => cases χ with
    | falsum => change .neg :: exprSentence φ = .neg :: η at hτ; exact hη φ (List.cons.inj hτ).2
    | _ => cases hτ
  | _ => cases hτ
/-- For every non-sentence expression `η`, `nuStar (newCode η) ≠ newCode (.neg :: η)`. -/
theorem nuStar_newCode_ne_of_not_sentence {η : List (SyntaxSym LStar)}
    (hη : ∀ σ : LStar.Sentence, exprSentence σ ≠ η) :
    nuStar (newCode η) ≠ newCode (.neg :: η) := by
  rw [newCode_of_not_exists_mem_tStar (fun ⟨σ, h, _⟩ ↦ hη σ h),
    newCode_of_not_exists_mem_tStar (fun ⟨τ, h, _⟩ ↦ not_sentence_neg_cons hη τ h),
    nuStar_one_add_two_mul]; omega
/-- For every nonempty non-sentence expression `η ≠ []`, `nuStar (newCode η) + 1 =
newCode (.neg :: η)`. -/
theorem nuStar_newCode_add_one_of_ne_nil_of_not_sentence {η : List (SyntaxSym LStar)}
    (hne : η ≠ []) (hη : ∀ σ : LStar.Sentence, exprSentence σ ≠ η) :
    nuStar (newCode η) + 1 = newCode (.neg :: η) := by
  rw [newCode_of_not_exists_mem_tStar (fun ⟨σ, h, _⟩ ↦ hη σ h),
    newCode_of_not_exists_mem_tStar (fun ⟨τ, h, _⟩ ↦ not_sentence_neg_cons hη τ h),
    nuStar_one_add_two_mul, ackermannCode_neg_cons hne]; omega
/-- Empty-string counterexample to the non-sentence shift identity. -/
theorem nuStar_newCode_nil_ne :
    (∀ σ : LStar.Sentence, exprSentence σ ≠ []) ∧
      nuStar (newCode []) + 1 = 65 ∧ newCode [.neg] = 33 ∧
      nuStar (newCode []) + 1 ≠ newCode [.neg] := by
  have hnil : ∀ σ : LStar.Sentence, exprSentence σ ≠ [] := exprSentence_ne_nil
  have hc1 : newCode [] = 3 := by
    rw [newCode_of_not_exists_mem_tStar (fun ⟨σ, h, _⟩ ↦ hnil σ h), ackermannCode_nil]
  have hc2 : newCode [.neg] = 33 := by
    rw [newCode_of_not_exists_mem_tStar (fun ⟨τ, h, _⟩ ↦ not_sentence_neg_cons hnil τ h),
      ackermannCode_neg_singleton_ne.1]
  have hnu : nuStar (newCode []) + 1 = 65 := by rw [hc1, nuStar_of_odd (by omega)]
  exact ⟨hnil, hnu, hc2, by omega⟩

/-! ### 5. Refutation of Gödel, Tarski, Carnap, and Rosser on $T^*$ -/

/-- $\mathfrak{M}^*$ models `QMinus newCoding`. -/
theorem nat_models_qMinus_newCoding :
    @Theory.Model LStar ℕ mStarStructure (QMinus newCoding) :=
  nat_models_qMinus_of_nu newCoding nuStar nuStar_codeSentence
/-- `TStar` extends `QMinus newCoding`. -/
theorem qMinus_subset_tStar : QMinus newCoding ⊆ TStar := by
  let _ : LStar.Structure ℕ := mStarStructure
  have _ : ℕ ⊨ QMinus newCoding := nat_models_qMinus_newCoding
  exact fun σ hσ ↦ (mem_tStar_iff σ).2 (Theory.realize_sentence_of_mem (QMinus newCoding) hσ)
/-- `psiStar` bi-represents `TStar`-provability inside `TStar`. -/
theorem tStar_provable_iff_psiStar (σ : LStar.Sentence) :
    Theory.Provable TStar σ ↔ Theory.Provable TStar (psiStar.substLast (newQuoteTerm σ)) := by
  rw [provable_tStar_iff, provable_tStar_iff, newQuoteTerm_def, realize_psiStar_substLast,
    even_newCoding_codeSentence_iff, mem_tStar_iff]
/-- Refutation of $\mathrm{Godel}_{T^*}$ witnessed at `U = TStar` and `Ψ = psiStar`. -/
theorem not_godelProp_tStar : ¬ GodelProp newCoding TStar := fun hG ↦
  hG TStar Set.Subset.rfl tStar_syntacticConsistent psiStar tStar_provable_iff_psiStar
    tStar_syntacticComplete
/-- `TStar` proves every Tarski biconditional `upsilonStar(⌜σ⌝) ↔ σ` under `newCoding`. -/
theorem tStar_provable_upsilonStar_iff (σ : LStar.Sentence) :
    Theory.Provable TStar (upsilonStar.substLast (newQuoteTerm σ) ⇔ σ) := by
  let _ : LStar.Structure ℕ := mStarStructure
  rw [provable_tStar_iff, Sentence.realize_iff, upsilonStar_def,
    ← provable_tStar_iff, ← provable_tStar_iff]; exact (tStar_provable_iff_psiStar σ).symm
/-- `TStar ∪ tarskiTruthSet newCoding upsilonStar` is syntactically consistent. -/
theorem not_provable_bot_tStar_union_tarskiTruthSet :
    ¬ Theory.Provable (TStar ∪ tarskiTruthSet newCoding upsilonStar) (⊥ : LStar.Sentence) := by
  have hsub : TStar ∪ tarskiTruthSet newCoding upsilonStar ⊆ TStar := by
    rintro τ (hT | ⟨σ, rfl⟩); · exact hT
    · exact (mem_tStar_iff _).2 ((provable_tStar_iff _).1 (tStar_provable_upsilonStar_iff σ))
  exact fun hbot ↦ tStar_syntacticConsistent (hbot.mono hsub)
/-- Refutation of $\mathrm{Tarski}_{T^*}$ witnessed at `Υ = upsilonStar`. -/
theorem not_tarskiProp_tStar : ¬ TarskiProp newCoding TStar := fun hT ↦
  not_provable_bot_tStar_union_tarskiTruthSet (hT upsilonStar)
/-- `TStar` refutes every finite disjunction of `lambdaStar` fixed-point biconditionals. -/
theorem tStar_provable_not_lambdaStar_listSup (l : List LStar.Sentence) :
    Theory.Provable TStar
      (∼(BoundedFormula.listSup (l.map fun A ↦ lambdaStar.substLast (newQuoteTerm A) ⇔ A))) := by
  let _ : LStar.Structure ℕ := mStarStructure
  rw [provable_tStar_iff, Sentence.realize_not, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_listSup]
  rintro ⟨τ, hmem, hτ⟩; rcases List.mem_map.1 hmem with ⟨A, _, rfl⟩
  have hiff : @Sentence.Realize LStar ℕ mStarStructure (lambdaStar.substLast (newQuoteTerm A)) ↔
      @Sentence.Realize LStar ℕ mStarStructure A := (Sentence.realize_iff ℕ).1 hτ
  rw [newQuoteTerm_def, realize_lambdaStar_substLast, even_newCoding_codeSentence_iff,
    mem_tStar_iff] at hiff; exact not_iff_self hiff
/-- `TStar` never derives any finite disjunction of `lambdaStar` fixed-point biconditionals. -/
theorem not_provable_tStar_lambdaStar_listSup (l : List LStar.Sentence) :
    ¬ Theory.Provable TStar
      (BoundedFormula.listSup (l.map fun A ↦ lambdaStar.substLast (newQuoteTerm A) ⇔ A)) := by
  let _ : LStar.Structure ℕ := mStarStructure
  intro hprov; exact ((Sentence.realize_not ℕ).1 ((provable_tStar_iff _).1
    (tStar_provable_not_lambdaStar_listSup l))) ((provable_tStar_iff _).1 hprov)
/-- Refutation of $\mathrm{Carnap}_{T^*}$ witnessed at `Λ = lambdaStar`. -/
theorem not_carnapProp_tStar : ¬ CarnapProp newCoding TStar := fun hC ↦
  let ⟨l, hl⟩ := hC lambdaStar; not_provable_tStar_lambdaStar_listSup l hl
/-- Positive Rosser bi-representability clause for `thetaStar` over `TStar`. -/
theorem tStar_provable_thetaStar_of_provable (σ : LStar.Sentence) (hσ : Theory.Provable TStar σ)
    (m : ℕ) :
    Theory.Provable TStar ((thetaStar.substLast (newQuoteTerm σ)).substLast (numeralTerm m)) := by
  rw [provable_tStar_iff, newQuoteTerm_def, realize_thetaStar_substLast,
    even_newCoding_codeSentence_iff, mem_tStar_iff, ← provable_tStar_iff]; exact ⟨hσ, rfl⟩
/-- Negative Rosser bi-representability clause for `thetaStar` over `TStar`. -/
theorem tStar_provable_not_thetaStar_of_not_provable (σ : LStar.Sentence)
    (hσ : ¬ Theory.Provable TStar σ) (n : ℕ) :
    Theory.Provable TStar
      (∼((thetaStar.substLast (newQuoteTerm σ)).substLast (numeralTerm n))) := by
  let _ : LStar.Structure ℕ := mStarStructure
  rw [provable_tStar_iff, Sentence.realize_not, newQuoteTerm_def, realize_thetaStar_substLast,
    even_newCoding_codeSentence_iff, mem_tStar_iff, ← provable_tStar_iff]
  exact fun ⟨h, _⟩ ↦ hσ h
/-- Refutation of $\mathrm{Rosser}_{T^*}$ witnessed at `U = TStar` and `Θ = thetaStar`. -/
theorem not_rosserProp_tStar : ¬ RosserProp newCoding TStar := fun hR ↦
  hR TStar Set.Subset.rfl tStar_syntacticConsistent thetaStar
    (fun σ hσ ↦ ⟨0, tStar_provable_thetaStar_of_provable σ hσ 0⟩)
    tStar_provable_not_thetaStar_of_not_provable tStar_syntacticComplete
/-- **Countermodel Theorem**: the complete decidable theory $T^*$ contains $Q^-$ relative to
`newCoding`, yet none of $\mathrm{Godel}_{T^*}$, $\mathrm{Tarski}_{T^*}$, $\mathrm{Carnap}_{T^*}$,
or $\mathrm{Rosser}_{T^*}$ holds, refuted explicitly at $U = T^*$ and `psiStar`, `upsilonStar`,
`lambdaStar`, and `thetaStar`. -/
theorem tStar_countermodel_theorem :
    TStar.IsComplete ∧ TStar.IsDecidable ∧ SyntacticConsistent TStar ∧ SyntacticComplete TStar ∧
      QMinus newCoding ⊆ TStar ∧
      (∀ σ : LStar.Sentence,
        Theory.Provable TStar σ ↔ Theory.Provable TStar (psiStar.substLast (newQuoteTerm σ))) ∧
      ¬ Theory.Provable (TStar ∪ tarskiTruthSet newCoding upsilonStar) (⊥ : LStar.Sentence) ∧
      (∀ l : List LStar.Sentence, ¬ Theory.Provable TStar
        (BoundedFormula.listSup (l.map fun A ↦ lambdaStar.substLast (newQuoteTerm A) ⇔ A))) ∧
      ((∀ σ : LStar.Sentence, Theory.Provable TStar σ → ∀ m : ℕ,
          Theory.Provable TStar
            ((thetaStar.substLast (newQuoteTerm σ)).substLast (numeralTerm m))) ∧
        (∀ σ : LStar.Sentence, ¬ Theory.Provable TStar σ → ∀ n : ℕ,
          Theory.Provable TStar
            (∼((thetaStar.substLast (newQuoteTerm σ)).substLast (numeralTerm n))))) ∧
      ¬ GodelProp newCoding TStar ∧ ¬ TarskiProp newCoding TStar ∧
      ¬ CarnapProp newCoding TStar ∧ ¬ RosserProp newCoding TStar :=
  ⟨tStar_isComplete, tStar_isDecidable, tStar_syntacticConsistent, tStar_syntacticComplete,
    qMinus_subset_tStar, tStar_provable_iff_psiStar, not_provable_bot_tStar_union_tarskiTruthSet,
    not_provable_tStar_lambdaStar_listSup,
    ⟨tStar_provable_thetaStar_of_provable, tStar_provable_not_thetaStar_of_not_provable⟩,
    not_godelProp_tStar, not_tarskiProp_tStar, not_carnapProp_tStar, not_rosserProp_tStar⟩

end Papers.arxiv_2210_04502
