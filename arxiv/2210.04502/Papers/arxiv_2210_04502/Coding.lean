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

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.ProofSystem
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy

/-!
# Prefix Syntactic Serialization, Gödel Codings, $\mathcal{L}^*$, and $Q^-$

Syntactic expression alphabet, Polish prefix serialization, abstract Gödel codings,
$\mathcal{L}^* = \{0, 1, <, +, \nu\}$, compatible $\mathcal{L}^*$-structures, and $Q^-$ from
Definitions  and  of Saeed Salehi,
*A Reunion of Gödel, Tarski, Carnap, and Rosser* (`arXiv:2210.04502v1`).

## Main declarations

- `Papers.arxiv_2210_04502.SyntaxSym`, `syntaxSymEquiv`, `instPrimcodableSyntaxSym`, `exprTerm`,
  `exprFormula`, `exprSentence`, `exprFormula1`, `exprFormula2`, `exprTerm_prefix_inj`,
  `exprFormula_prefix_inj`.
- `Papers.arxiv_2210_04502.GodelCoding`, `GodelCoding.codeSentence`, `GodelCoding.codeFormula1`,
  `GodelCoding.codeFormula2`, `GodelCoding.codeNeg`, `standardGodelCoding`.
- `Papers.arxiv_2210_04502.LStarFunc`, `LStarRel`, `LStar`, `nuTerm`, `ltFormula`, `leFormula`,
  `numeralTerm`, `quoteTerm`, `CompatibleLStar`, `compatibleLStarOf`, `evalNumeral`.
- `Papers.arxiv_2210_04502.axiomA1`, `axiomA2`, `axiomA3`, `nuOfCoding`, `QMinus`,
  `nat_models_qMinus_of_nu`, `nat_models_qMinus`, `qMinus_isSatisfiable`, `qMinus_consistent`.

## Source correspondence (`main.tex`)

- : `SyntaxSym`, `exprTerm`, `exprFormula`, `exprSentence`, `GodelCoding`,
  `LStarFunc`, `LStarRel`, `LStar`, `numeralTerm`, `CompatibleLStar`, `nuOfCoding`.
- : `quoteTerm`, `axiomA1`, `axiomA2`, `axiomA3`, `QMinus`,
  `nat_models_qMinus_of_nu`, `nat_models_qMinus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_04502

open FirstOrder FirstOrder.Language

/-! ### 1. Syntactic Expression Alphabet and Prefix Serialization -/

section PrefixSyntax

/-- Syntactic expression tokens over `L : Language.{0, 0}` for Polish prefix serialization. -/
inductive SyntaxSym (L : Language.{0, 0})
  | var (idx : ℕ)                             -- bound de Bruijn variable
  | func (arity : ℕ) (f : L.Functions arity)  -- arity-tagged function symbol
  | rel (arity : ℕ) (r : L.Relations arity)   -- arity-tagged relation symbol
  | falsum | equal | neg | imp | all          -- logical connectives and quantifier
  | ctx (depth : ℕ)                           -- context tag for open bounded formulas

/-- Explicit equivalence between `SyntaxSym L` and a sum of `Primcodable` types. -/
def syntaxSymEquiv (L : Language.{0, 0}) :
    SyntaxSym L ≃ ℕ ⊕ (Σ n, L.Functions n) ⊕ (Σ n, L.Relations n) ⊕ Fin 5 ⊕ ℕ where
  toFun
    | .var i => .inl i | .func n f => .inr (.inl ⟨n, f⟩)
    | .rel n r => .inr (.inr (.inl ⟨n, r⟩)) | .falsum => .inr (.inr (.inr (.inl 0)))
    | .equal => .inr (.inr (.inr (.inl 1))) | .neg => .inr (.inr (.inr (.inl 2)))
    | .imp => .inr (.inr (.inr (.inl 3))) | .all => .inr (.inr (.inr (.inl 4)))
    | .ctx d => .inr (.inr (.inr (.inr d)))
  invFun
    | .inl i => .var i | .inr (.inl ⟨n, f⟩) => .func n f
    | .inr (.inr (.inl ⟨n, r⟩)) => .rel n r | .inr (.inr (.inr (.inl ⟨0, _⟩))) => .falsum
    | .inr (.inr (.inr (.inl ⟨1, _⟩))) => .equal | .inr (.inr (.inr (.inl ⟨2, _⟩))) => .neg
    | .inr (.inr (.inr (.inl ⟨3, _⟩))) => .imp | .inr (.inr (.inr (.inl ⟨4, _⟩))) => .all
    | .inr (.inr (.inr (.inr d))) => .ctx d
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | i | _ <;> first | rfl | (fin_cases i <;> rfl)

/-- Decidable equality on `SyntaxSym L` via `syntaxSymEquiv L`. -/
instance instDecidableEqSyntaxSym (L : Language.{0, 0})
    [DecidableEq (Σ n, L.Functions n)] [DecidableEq (Σ n, L.Relations n)] :
    DecidableEq (SyntaxSym L) := (syntaxSymEquiv L).injective.decidableEq
/-- Canonical `Primcodable` instance on `SyntaxSym L` transported along `syntaxSymEquiv L`. -/
instance instPrimcodableSyntaxSym (L : Language.{0, 0})
    [Primcodable (Σ n, L.Functions n)] [Primcodable (Σ n, L.Relations n)] :
    Primcodable (SyntaxSym L) := Primcodable.ofEquiv _ (syntaxSymEquiv L)
section PrimrecSyntaxSym
variable {L : Language.{0, 0}} [Primcodable (Σ n, L.Functions n)]
  [Primcodable (Σ n, L.Relations n)]
/-- `syntaxSymEquiv L` is primitive recursive. -/
theorem primrec_syntaxSymEquiv : Primrec (syntaxSymEquiv L) := Primrec.of_equiv
/-- `(syntaxSymEquiv L).symm` is primitive recursive. -/
theorem primrec_syntaxSymEquiv_symm : Primrec (syntaxSymEquiv L).symm := Primrec.of_equiv_symm
/-- `SyntaxSym.var` is primitive recursive. -/
theorem primrec_syntaxSym_var : Primrec (SyntaxSym.var (L := L)) :=
  primrec_syntaxSymEquiv_symm.comp Primrec.sumInl
/-- `SyntaxSym.func` (uncurried on `Σ n, L.Functions n`) is primitive recursive. -/
theorem primrec_syntaxSym_func : Primrec (fun p : Σ n, L.Functions n ↦ SyntaxSym.func p.1 p.2) :=
  primrec_syntaxSymEquiv_symm.comp (Primrec.sumInr.comp Primrec.sumInl)
/-- `SyntaxSym.rel` (uncurried on `Σ n, L.Relations n`) is primitive recursive. -/
theorem primrec_syntaxSym_rel : Primrec (fun p : Σ n, L.Relations n ↦ SyntaxSym.rel p.1 p.2) :=
  primrec_syntaxSymEquiv_symm.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))
/-- `SyntaxSym.ctx` is primitive recursive. -/
theorem primrec_syntaxSym_ctx : Primrec (SyntaxSym.ctx (L := L)) :=
  primrec_syntaxSymEquiv_symm.comp
    (Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr)))
end PrimrecSyntaxSym

variable {L : Language.{0, 0}}

/-- Polish prefix serialization of a bound `L`-term `L.Term (Empty ⊕ Fin k)`. -/
def exprTerm {k : ℕ} : L.Term (Empty ⊕ Fin k) → List (SyntaxSym L)
  | .var (.inl e) => e.elim
  | .var (.inr i) => [.var i.val]
  | .func (l := n) f ts => .func n f :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten

/-- Polish prefix serialization of `L.BoundedFormula Empty k`, mapping `φ.imp .falsum` to
`.neg :: exprFormula φ` before general implications. -/
def exprFormula : ∀ {k : ℕ}, L.BoundedFormula Empty k → List (SyntaxSym L)
  | _, .falsum => [.falsum]
  | _, .equal t₁ t₂ => .equal :: (exprTerm t₁ ++ exprTerm t₂)
  | _, .rel (l := n) R ts => .rel n R :: (List.ofFn fun i ↦ exprTerm (ts i)).flatten
  | _, .imp φ .falsum => .neg :: exprFormula φ
  | _, .imp φ₁ φ₂ => .imp :: (exprFormula φ₁ ++ exprFormula φ₂)
  | _, .all φ => .all :: exprFormula φ

/-- Prefix syntactic expression of an `L`-sentence `σ : L.Sentence`. -/
def exprSentence (σ : L.Sentence) : List (SyntaxSym L) := exprFormula σ
/-- Definitional equation unfolding `exprSentence`. -/
theorem exprSentence_def (σ : L.Sentence) : exprSentence σ = exprFormula σ := rfl
/-- Prefix syntactic expression of a unary bounded formula `L.BoundedFormula Empty 1`. -/
def exprFormula1 (φ : L.BoundedFormula Empty 1) : List (SyntaxSym L) := .ctx 0 :: exprFormula φ
/-- Definitional equation unfolding `exprFormula1`. -/
theorem exprFormula1_def (φ : L.BoundedFormula Empty 1) :
    exprFormula1 φ = .ctx 0 :: exprFormula φ := rfl
/-- Prefix syntactic expression of a binary bounded formula `L.BoundedFormula Empty 2`. -/
def exprFormula2 (φ : L.BoundedFormula Empty 2) : List (SyntaxSym L) := .ctx 1 :: exprFormula φ
/-- Definitional equation unfolding `exprFormula2`. -/
theorem exprFormula2_def (φ : L.BoundedFormula Empty 2) :
    exprFormula2 φ = .ctx 1 :: exprFormula φ := rfl
@[simp] theorem exprFormula_not {k : ℕ} (φ : L.BoundedFormula Empty k) :
    exprFormula (∼φ) = .neg :: exprFormula φ := rfl
@[simp] theorem exprSentence_not (σ : L.Sentence) :
    exprSentence (∼σ) = .neg :: exprSentence σ := rfl

private lemma exprFormula_imp_of_ne_falsum {k : ℕ} (ψ χ : L.BoundedFormula Empty k)
    (hχ : χ ≠ .falsum) : exprFormula (ψ.imp χ) = .imp :: (exprFormula ψ ++ exprFormula χ) := by
  cases χ with | falsum => exact absurd rfl hχ | _ => rfl

private lemma flatten_ofFn_exprTerm_prefix_inj {k : ℕ} :
    ∀ {n : ℕ} {ts₁ ts₂ : Fin n → L.Term (Empty ⊕ Fin k)} {r₁ r₂ : List (SyntaxSym L)},
      (∀ i, ∀ t₂ r₁ r₂, exprTerm (ts₁ i) ++ r₁ = exprTerm t₂ ++ r₂ → ts₁ i = t₂ ∧ r₁ = r₂) →
      (List.ofFn fun i ↦ exprTerm (ts₁ i)).flatten ++ r₁ =
        (List.ofFn fun i ↦ exprTerm (ts₂ i)).flatten ++ r₂ → ts₁ = ts₂ ∧ r₁ = r₂
  | 0, _, _, _, _, _, h => by
    simp only [List.ofFn_zero, List.flatten_nil, List.nil_append] at h
    exact ⟨funext fun i ↦ i.elim0, h⟩
  | n + 1, ts₁, ts₂, _, _, ih, h => by
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at h
    obtain ⟨h0, htail⟩ := ih 0 (ts₂ 0) _ _ h
    obtain ⟨hsucc, hr⟩ := flatten_ofFn_exprTerm_prefix_inj (fun i ↦ ih i.succ) htail
    exact ⟨funext fun i ↦ Fin.cases h0 (fun j ↦ congrFun hsucc j) i, hr⟩
/-- Prefix unique-readability for `exprTerm`. -/
theorem exprTerm_prefix_inj {k : ℕ} (t₁ : L.Term (Empty ⊕ Fin k)) :
    ∀ (t₂ : L.Term (Empty ⊕ Fin k)) (r₁ r₂ : List (SyntaxSym L)),
      exprTerm t₁ ++ r₁ = exprTerm t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  induction t₁ with
  | var x₁ =>
    rcases x₁ with e | i; · exact e.elim
    · intro t₂ r₁ r₂ h; cases t₂ with
      | var x₂ =>
        rcases x₂ with e | j; · exact e.elim
        · simp only [exprTerm, List.cons_append, List.nil_append, List.cons.injEq,
            SyntaxSym.var.injEq] at h
          exact ⟨congrArg (Term.var ∘ Sum.inr) (Fin.ext h.1), h.2⟩
      | func _ _ => cases h
  | func f₁ ts₁ ih =>
    intro t₂ r₁ r₂ h; cases t₂ with
    | var x₂ => rcases x₂ with e | _; · exact e.elim
                · cases h
    | func f₂ ts₂ =>
      simp only [exprTerm, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hfeq⟩ := SyntaxSym.func.inj h.1; obtain rfl : f₁ = f₂ := eq_of_heq hfeq
      obtain ⟨hts, hr⟩ := flatten_ofFn_exprTerm_prefix_inj ih h.2
      exact ⟨congrArg (Term.func f₁) hts, hr⟩

/-- Prefix unique-readability for `exprFormula`. -/
theorem exprFormula_prefix_inj :
    ∀ {k : ℕ} (φ₁ φ₂ : L.BoundedFormula Empty k) (r₁ r₂ : List (SyntaxSym L)),
      exprFormula φ₁ ++ r₁ = exprFormula φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂
  | _, .falsum, φ₂, _, _, h => by
    cases φ₂ with
    | falsum => simpa [exprFormula] using h
    | imp _ χ₂ => cases χ₂ <;> cases h | _ => cases h
  | _, .equal t₁ t₂, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | equal s₁ s₂ =>
      simp only [exprFormula, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨ht₁, htail⟩ := exprTerm_prefix_inj t₁ s₁ _ _ h
      obtain ⟨ht₂, hr⟩ := exprTerm_prefix_inj t₂ s₂ r₁ r₂ htail
      exact ⟨congrArg₂ BoundedFormula.equal ht₁ ht₂, hr⟩
    | imp _ χ₂ => cases χ₂ <;> cases h | _ => cases h
  | _, .rel R₁ ts₁, φ₂, _, _, h => by
    cases φ₂ with
    | rel R₂ ts₂ =>
      simp only [exprFormula, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, hReq⟩ := SyntaxSym.rel.inj h.1; obtain rfl : R₁ = R₂ := eq_of_heq hReq
      obtain ⟨hts, hr⟩ :=
        flatten_ofFn_exprTerm_prefix_inj (fun i ↦ exprTerm_prefix_inj (ts₁ i)) h.2
      exact ⟨congrArg (BoundedFormula.rel R₁) hts, hr⟩
    | imp _ χ₂ => cases χ₂ <;> cases h | _ => cases h
  | _, .imp ψ₁ χ₁, φ₂, r₁, r₂, h => by
    classical
    cases φ₂ with
    | imp ψ₂ χ₂ =>
      by_cases hχ₁ : χ₁ = .falsum <;> by_cases hχ₂ : χ₂ = .falsum
      · subst hχ₁ hχ₂; change exprFormula (∼ψ₁) ++ r₁ = exprFormula (∼ψ₂) ++ r₂ at h
        simp only [exprFormula_not, List.cons_append, List.cons.injEq, true_and] at h
        obtain ⟨hψ, hr⟩ := exprFormula_prefix_inj ψ₁ ψ₂ r₁ r₂ h
        exact ⟨congrArg (fun x ↦ BoundedFormula.imp x .falsum) hψ, hr⟩
      · subst hχ₁; change exprFormula (∼ψ₁) ++ r₁ = _ at h
        rw [exprFormula_not, exprFormula_imp_of_ne_falsum _ _ hχ₂] at h; cases h
      · subst hχ₂; change _ = exprFormula (∼ψ₂) ++ r₂ at h
        rw [exprFormula_imp_of_ne_falsum _ _ hχ₁, exprFormula_not] at h; cases h
      · rw [exprFormula_imp_of_ne_falsum _ _ hχ₁, exprFormula_imp_of_ne_falsum _ _ hχ₂] at h
        simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
        obtain ⟨hψ, htail⟩ := exprFormula_prefix_inj ψ₁ ψ₂ _ _ h
        obtain ⟨hχ, hr⟩ := exprFormula_prefix_inj χ₁ χ₂ r₁ r₂ htail
        exact ⟨congrArg₂ BoundedFormula.imp hψ hχ, hr⟩
    | _ => cases χ₁ <;> cases h
  | _, .all ψ₁, φ₂, r₁, r₂, h => by
    cases φ₂ with
    | all ψ₂ =>
      simp only [exprFormula, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hψ, hr⟩ := exprFormula_prefix_inj ψ₁ ψ₂ r₁ r₂ h
      exact ⟨congrArg BoundedFormula.all hψ, hr⟩
    | imp _ χ₂ => cases χ₂ <;> cases h | _ => cases h

/-- `exprTerm` is injective on `L.Term (Empty ⊕ Fin k)`. -/
theorem exprTerm_injective {k : ℕ} : Function.Injective (exprTerm (L := L) (k := k)) :=
  fun t₁ t₂ h ↦ (exprTerm_prefix_inj t₁ t₂ [] [] (by simpa using h)).1
/-- `exprFormula` is injective on `L.BoundedFormula Empty k` for each fixed `k`. -/
theorem exprFormula_injective {k : ℕ} : Function.Injective (exprFormula (L := L) (k := k)) :=
  fun φ₁ φ₂ h ↦ (exprFormula_prefix_inj φ₁ φ₂ [] [] (by simpa using h)).1
/-- `exprSentence` is injective on `L.Sentence`. -/
theorem exprSentence_injective : Function.Injective (exprSentence (L := L)) := exprFormula_injective
/-- `exprFormula1` is injective on `L.BoundedFormula Empty 1`. -/
theorem exprFormula1_injective : Function.Injective (exprFormula1 (L := L)) :=
  fun _ _ h ↦ exprFormula_injective ((List.cons_eq_cons.mp h).2)
/-- `exprFormula2` is injective on `L.BoundedFormula Empty 2`. -/
theorem exprFormula2_injective : Function.Injective (exprFormula2 (L := L)) :=
  fun _ _ h ↦ exprFormula_injective ((List.cons_eq_cons.mp h).2)

private lemma exprFormula_head {k : ℕ} (φ : L.BoundedFormula Empty k) (d : ℕ) :
    ∃ s l, exprFormula φ = s :: l ∧ s ≠ .ctx d := by
  cases φ with
  | falsum => exact ⟨.falsum, [], rfl, by simp⟩
  | equal _ _ => exact ⟨.equal, _, rfl, by simp⟩
  | rel R _ => exact ⟨.rel _ R, _, rfl, by simp⟩
  | all _ => exact ⟨.all, _, rfl, by simp⟩
  | imp _ χ => cases χ with
    | falsum => exact ⟨.neg, _, rfl, by simp⟩ | _ => exact ⟨.imp, _, rfl, by simp⟩
/-- `exprFormula φ` is always nonempty. -/
theorem exprFormula_ne_nil {k : ℕ} (φ : L.BoundedFormula Empty k) : exprFormula φ ≠ [] := by
  obtain ⟨_, _, heq, _⟩ := exprFormula_head φ 0; simp [heq]
/-- Every serialized sentence `exprSentence σ` is nonempty. -/
theorem exprSentence_ne_nil (σ : L.Sentence) : exprSentence σ ≠ [] := exprFormula_ne_nil σ
/-- `exprFormula` never begins with a context tag `.ctx d`. -/
theorem exprFormula_ne_ctx_cons {k : ℕ} (φ : L.BoundedFormula Empty k) (d : ℕ)
    (l : List (SyntaxSym L)) : exprFormula φ ≠ .ctx d :: l := by
  obtain ⟨_, _, heq, hne⟩ := exprFormula_head φ d
  intro h; rw [heq] at h; exact hne (List.cons.inj h).1
/-- Sentence expressions and unary-formula expressions are disjoint. -/
theorem exprSentence_ne_exprFormula1 (σ : L.Sentence) (φ : L.BoundedFormula Empty 1) :
    exprSentence σ ≠ exprFormula1 φ := exprFormula_ne_ctx_cons σ 0 (exprFormula φ)
/-- Sentence expressions and binary-formula expressions are disjoint. -/
theorem exprSentence_ne_exprFormula2 (σ : L.Sentence) (φ : L.BoundedFormula Empty 2) :
    exprSentence σ ≠ exprFormula2 φ := exprFormula_ne_ctx_cons σ 1 (exprFormula φ)
/-- Unary-formula expressions and binary-formula expressions are disjoint. -/
theorem exprFormula1_ne_exprFormula2 (φ : L.BoundedFormula Empty 1)
    (ψ : L.BoundedFormula Empty 2) : exprFormula1 φ ≠ exprFormula2 ψ := by intro h; cases h
end PrefixSyntax

/-! ### 2. Abstract Gödel Codings -/
/-- A Gödel coding on `L` is a computable injection `List (SyntaxSym L) → ℕ`. -/
@[ext]
structure GodelCoding (L : Language.{0, 0}) [Primcodable (SyntaxSym L)] where
  /-- Encoding function mapping finite syntactic symbol lists to natural numbers. -/
  toNat : List (SyntaxSym L) → ℕ
  /-- Injectivity of the encoding on finite syntactic symbol lists. -/
  toNat_injective : Function.Injective toNat
  /-- Computability of the encoding on `List (SyntaxSym L)`. -/
  computable_toNat : Computable toNat

namespace GodelCoding
variable {L : Language.{0, 0}} [Primcodable (SyntaxSym L)]
/-- Gödel code of an `L`-sentence `σ` under coding `G`. -/
def codeSentence (G : GodelCoding L) (σ : L.Sentence) : ℕ := G.toNat (exprSentence σ)
/-- Definitional equation unfolding `GodelCoding.codeSentence`. -/
theorem codeSentence_def (G : GodelCoding L) (σ : L.Sentence) :
    G.codeSentence σ = G.toNat (exprSentence σ) := rfl
/-- Gödel code of a unary formula `L.BoundedFormula Empty 1` under coding `G`. -/
def codeFormula1 (G : GodelCoding L) (φ : L.BoundedFormula Empty 1) : ℕ := G.toNat (exprFormula1 φ)
/-- Definitional equation unfolding `GodelCoding.codeFormula1`. -/
theorem codeFormula1_def (G : GodelCoding L) (φ : L.BoundedFormula Empty 1) :
    G.codeFormula1 φ = G.toNat (exprFormula1 φ) := rfl
/-- Gödel code of a binary formula `L.BoundedFormula Empty 2` under coding `G`. -/
def codeFormula2 (G : GodelCoding L) (φ : L.BoundedFormula Empty 2) : ℕ := G.toNat (exprFormula2 φ)
/-- Definitional equation unfolding `GodelCoding.codeFormula2`. -/
theorem codeFormula2_def (G : GodelCoding L) (φ : L.BoundedFormula Empty 2) :
    G.codeFormula2 φ = G.toNat (exprFormula2 φ) := rfl
/-- Gödel code of prepending `.neg` to an expression `l`. -/
def codeNeg (G : GodelCoding L) (l : List (SyntaxSym L)) : ℕ := G.toNat (.neg :: l)
/-- Definitional equation unfolding `GodelCoding.codeNeg`. -/
theorem codeNeg_def (G : GodelCoding L) (l : List (SyntaxSym L)) :
    G.codeNeg l = G.toNat (.neg :: l) := rfl
/-- `G.codeSentence` is injective on `L.Sentence`. -/
theorem codeSentence_injective (G : GodelCoding L) : Function.Injective G.codeSentence :=
  G.toNat_injective.comp exprSentence_injective
/-- `G.codeFormula1` is injective on `L.BoundedFormula Empty 1`. -/
theorem codeFormula1_injective (G : GodelCoding L) : Function.Injective G.codeFormula1 :=
  G.toNat_injective.comp exprFormula1_injective
/-- `G.codeFormula2` is injective on `L.BoundedFormula Empty 2`. -/
theorem codeFormula2_injective (G : GodelCoding L) : Function.Injective G.codeFormula2 :=
  G.toNat_injective.comp exprFormula2_injective
@[simp, grind =] theorem codeSentence_inj (G : GodelCoding L) {σ₁ σ₂ : L.Sentence} :
    G.codeSentence σ₁ = G.codeSentence σ₂ ↔ σ₁ = σ₂ := G.codeSentence_injective.eq_iff
@[simp, grind =] theorem codeFormula1_inj (G : GodelCoding L) {φ₁ φ₂ : L.BoundedFormula Empty 1} :
    G.codeFormula1 φ₁ = G.codeFormula1 φ₂ ↔ φ₁ = φ₂ := G.codeFormula1_injective.eq_iff
@[simp, grind =] theorem codeFormula2_inj (G : GodelCoding L) {φ₁ φ₂ : L.BoundedFormula Empty 2} :
    G.codeFormula2 φ₁ = G.codeFormula2 φ₂ ↔ φ₁ = φ₂ := G.codeFormula2_injective.eq_iff
@[simp, grind =] theorem codeSentence_not (G : GodelCoding L) (σ : L.Sentence) :
    G.codeSentence (∼σ) = G.codeNeg (exprSentence σ) := rfl
/-- Sentence codes and unary-formula codes are disjoint under every coding `G`. -/
theorem codeSentence_ne_codeFormula1 (G : GodelCoding L) (σ : L.Sentence)
    (φ : L.BoundedFormula Empty 1) : G.codeSentence σ ≠ G.codeFormula1 φ :=
  fun h ↦ exprSentence_ne_exprFormula1 σ φ (G.toNat_injective h)
/-- Sentence codes and binary-formula codes are disjoint under every coding `G`. -/
theorem codeSentence_ne_codeFormula2 (G : GodelCoding L) (σ : L.Sentence)
    (φ : L.BoundedFormula Empty 2) : G.codeSentence σ ≠ G.codeFormula2 φ :=
  fun h ↦ exprSentence_ne_exprFormula2 σ φ (G.toNat_injective h)
end GodelCoding

/-- Canonical Gödel coding on `L` induced by `Encodable.encode`. -/
def standardGodelCoding (L : Language.{0, 0}) [Primcodable (SyntaxSym L)] : GodelCoding L :=
  ⟨Encodable.encode, Encodable.encode_injective, Primrec.encode.to_comp⟩

/-! ### 3. The Expanded Arithmetic Language $\mathcal{L}^* = \{0, 1, <, +, \nu\}$ -/

/-- Function symbols of $\mathcal{L}^* = \{0, 1, <, +, \nu\}$. -/
inductive LStarFunc : ℕ → Type
  | zero : LStarFunc 0 | one : LStarFunc 0 | add : LStarFunc 2 | nu : LStarFunc 1
  deriving DecidableEq
/-- Relation symbols of $\mathcal{L}^* = \{0, 1, <, +, \nu\}$. -/
inductive LStarRel : ℕ → Type | lt : LStarRel 2 deriving DecidableEq
/-- The first-order language $\mathcal{L}^* = \{0, 1, <, +, \nu\}$. -/
abbrev LStar : Language.{0, 0} := { Functions := LStarFunc, Relations := LStarRel }
/-- Bijection between the function symbols of `LStar` and `Fin 4`. -/
def lStarFuncEquiv : (Σ n, LStarFunc n) ≃ Fin 4 where
  toFun | ⟨0, .zero⟩ => 0 | ⟨0, .one⟩ => 1 | ⟨2, .add⟩ => 2 | ⟨1, .nu⟩ => 3
  invFun | 0 => ⟨0, .zero⟩ | 1 => ⟨0, .one⟩ | 2 => ⟨2, .add⟩ | 3 => ⟨1, .nu⟩
  left_inv | ⟨0, .zero⟩ => rfl | ⟨0, .one⟩ => rfl | ⟨2, .add⟩ => rfl | ⟨1, .nu⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
/-- Bijection between the relation symbols of `LStar` and `Fin 1`. -/
def lStarRelEquiv : (Σ n, LStarRel n) ≃ Fin 1 where
  toFun | ⟨2, .lt⟩ => 0
  invFun | 0 => ⟨2, .lt⟩
  left_inv | ⟨2, .lt⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl
/-- Canonical `Primcodable` instance on `Σ n, LStarFunc n`. -/
instance instPrimcodableSigmaLStarFunc : Primcodable (Σ n, LStarFunc n) :=
  Primcodable.ofEquiv (Fin 4) lStarFuncEquiv
/-- Canonical `Primcodable` instance on `Σ n, LStarRel n`. -/
instance instPrimcodableSigmaLStarRel : Primcodable (Σ n, LStarRel n) :=
  Primcodable.ofEquiv (Fin 1) lStarRelEquiv
/-- Explicit bijection between `LStar.Symbols` and `Fin 5`. -/
def lStarSymbolsEquiv : LStar.Symbols ≃ Fin 5 where
  toFun | .inl ⟨0, .zero⟩ => 0 | .inl ⟨0, .one⟩ => 1 | .inl ⟨2, .add⟩ => 2
        | .inl ⟨1, .nu⟩ => 3 | .inr ⟨2, .lt⟩ => 4
  invFun | 0 => .inl ⟨0, LStarFunc.zero⟩ | 1 => .inl ⟨0, LStarFunc.one⟩
         | 2 => .inl ⟨2, LStarFunc.add⟩ | 3 => .inl ⟨1, LStarFunc.nu⟩
         | 4 => .inr ⟨2, LStarRel.lt⟩
  left_inv | .inl ⟨0, .zero⟩ => rfl | .inl ⟨0, .one⟩ => rfl | .inl ⟨2, .add⟩ => rfl
           | .inl ⟨1, .nu⟩ => rfl | .inr ⟨2, .lt⟩ => rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
/-- Finite enumeration of the symbol set of `LStar`. -/
instance instFintypeLStarSymbols : Fintype LStar.Symbols :=
  Fintype.ofEquiv (Fin 5) lStarSymbolsEquiv.symm
@[simp, grind =] theorem fintypeCard_lStar_symbols : Fintype.card LStar.Symbols = 5 := by
  rw [Fintype.card_congr lStarSymbolsEquiv, Fintype.card_fin]
@[simp, grind =] theorem card_lStar : LStar.card = 5 := by
  simp [Language.card, fintypeCard_lStar_symbols]

/-- `LStar` is a computable first-order language. -/
@[no_expose]
instance instComputableLanguageLStar : ComputableLanguage LStar where
  encodeFunc {n} f := match f with | .zero => 0 | .one => 1 | .add => 2 | .nu => 3
  encodeFunc_injective {n} f₁ f₂ h := by cases f₁ <;> cases f₂ <;> first | rfl | cases h
  encodeRel {n} r := match r with | .lt => 0
  encodeRel_injective {n} r₁ r₂ _ := by cases r₁; cases r₂; rfl
  computablePred_funcRange := by
    have heq (a b : ℕ) : Primrec fun p : ℕ × ℕ ↦ decide (p = (a, b)) :=
      Primrec.eq.decide.comp Primrec.id (Primrec.const (a, b))
    have hb := Primrec.or.comp (heq 0 0)
      (Primrec.or.comp (heq 0 1) (Primrec.or.comp (heq 2 2) (heq 1 3)))
    refine (Computable.computablePred (p := fun p : ℕ × ℕ ↦
      (decide (p = (0, 0)) || (decide (p = (0, 1)) ||
        (decide (p = (2, 2)) || decide (p = (1, 3))))) = true)
      (hb.to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    refine ⟨?_, by rintro ⟨f, rfl⟩; cases f <;> simp⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      first | exact ⟨.zero, rfl⟩ | exact ⟨.one, rfl⟩ | exact ⟨.add, rfl⟩ | exact ⟨.nu, rfl⟩
  computablePred_relRange := by
    have hb := Primrec.eq.decide.comp Primrec.id (Primrec.const (2, 0))
    refine (Computable.computablePred (p := fun p : ℕ × ℕ ↦ decide (p = (2, 0)) = true)
      (hb.to_comp.of_eq fun _ ↦ by simp)).of_eq fun ⟨n, c⟩ ↦ ?_
    simp only [decide_eq_true_eq, Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨.lt, rfl⟩, by rintro ⟨r, h⟩; cases r; exact ⟨rfl, h.symm⟩⟩

section LStarSyntax
variable {α : Type*}
/-- Canonical zero term `0` in `LStar.Term α`. -/
instance instZeroLStarTerm : Zero (LStar.Term α) :=
  ⟨Language.Constants.term (LStarFunc.zero : LStar.Constants)⟩
/-- Definitional equation unfolding `0 : LStar.Term α`. -/
theorem lStar_zero_def :
    (0 : LStar.Term α) = Language.Constants.term (LStarFunc.zero : LStar.Constants) := rfl
/-- Canonical unit term `1` in `LStar.Term α`. -/
instance instOneLStarTerm : One (LStar.Term α) :=
  ⟨Language.Constants.term (LStarFunc.one : LStar.Constants)⟩
/-- Definitional equation unfolding `1 : LStar.Term α`. -/
theorem lStar_one_def :
    (1 : LStar.Term α) = Language.Constants.term (LStarFunc.one : LStar.Constants) := rfl
/-- Canonical addition of terms in `LStar.Term α`. -/
instance instAddLStarTerm : Add (LStar.Term α) := ⟨Functions.apply₂ (L := LStar) LStarFunc.add⟩
/-- Definitional equation unfolding `t₁ + t₂` in `LStar.Term α`. -/
theorem lStar_add_def (t₁ t₂ : LStar.Term α) :
    t₁ + t₂ = Functions.apply₂ (L := LStar) LStarFunc.add t₁ t₂ := rfl
/-- Application of the unary symbol `ν` to an `LStar`-term. -/
def nuTerm (t : LStar.Term α) : LStar.Term α := Functions.apply₁ (L := LStar) LStarFunc.nu t
/-- Definitional equation unfolding `nuTerm`. -/
theorem nuTerm_def (t : LStar.Term α) :
    nuTerm t = Functions.apply₁ (L := LStar) LStarFunc.nu t := rfl
/-- Atomic strict inequality formula `t₁ < t₂` in `LStar`. -/
def ltFormula {n : ℕ} (t₁ t₂ : LStar.Term (α ⊕ Fin n)) : LStar.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := LStar) LStarRel.lt t₁ t₂
/-- Definitional equation unfolding `ltFormula`. -/
theorem ltFormula_def {n : ℕ} (t₁ t₂ : LStar.Term (α ⊕ Fin n)) :
    ltFormula t₁ t₂ = Relations.boundedFormula₂ (L := LStar) LStarRel.lt t₁ t₂ := rfl
/-- Non-strict inequality formula `t₁ ≤ t₂` abbreviated as `(t₁ < t₂) ∨ (t₁ = t₂)`. -/
def leFormula {n : ℕ} (t₁ t₂ : LStar.Term (α ⊕ Fin n)) : LStar.BoundedFormula α n :=
  ltFormula t₁ t₂ ⊔ (t₁ =' t₂)
/-- Definitional equation unfolding `leFormula`. -/
theorem leFormula_def {n : ℕ} (t₁ t₂ : LStar.Term (α ⊕ Fin n)) :
    leFormula t₁ t₂ = (ltFormula t₁ t₂ ⊔ (t₁ =' t₂)) := rfl
/-- Standard closed numeral term $\overline{n}$ in `LStar` (`0 ↦ 0`, `1 ↦ 1`,
`n + 2 ↦ numeralTerm (n + 1) + 1`). -/
def numeralTerm : ℕ → LStar.Term α
  | 0 => 0 | 1 => 1 | n + 2 => numeralTerm (n + 1) + 1
@[simp, grind =] theorem numeralTerm_zero : (numeralTerm 0 : LStar.Term α) = 0 := rfl
@[simp, grind =] theorem numeralTerm_one : (numeralTerm 1 : LStar.Term α) = 1 := rfl
@[simp, grind =] theorem numeralTerm_add_two (n : ℕ) :
    (numeralTerm (n + 2) : LStar.Term α) = numeralTerm (n + 1) + 1 := rfl
/-- Closed numeral term $\overline{\ulcorner \sigma \urcorner}$ quoting `σ` under `G`. -/
def quoteTerm (G : GodelCoding LStar) (σ : LStar.Sentence) : LStar.Term α :=
  numeralTerm (G.codeSentence σ)
/-- Definitional equation unfolding `quoteTerm`. -/
theorem quoteTerm_def (G : GodelCoding LStar) (σ : LStar.Sentence) :
    (quoteTerm G σ : LStar.Term α) = numeralTerm (G.codeSentence σ) := rfl
end LStarSyntax

section CompatibleLStar

/-- A type `M` with `[Zero M] [One M] [Add M] [LT M]` is a `CompatibleLStar` when its
`LStar.Structure` interprets `0, 1, +, <` via those operations. -/
class CompatibleLStar (M : Type*) [Zero M] [One M] [Add M] [LT M]
    extends LStar.Structure M where
  /-- Interpretation of `LStarFunc.zero` agrees with `0`. -/
  funMap_zero : ∀ x, funMap (LStarFunc.zero : LStar.Constants) x = 0
  /-- Interpretation of `LStarFunc.one` agrees with `1`. -/
  funMap_one : ∀ x, funMap (LStarFunc.one : LStar.Constants) x = 1
  /-- Interpretation of `LStarFunc.add` agrees with `+`. -/
  funMap_add : ∀ x, funMap (LStarFunc.add : LStar.Functions 2) x = x 0 + x 1
  /-- Interpretation of `LStarRel.lt` agrees with `<`. -/
  relMap_lt : ∀ x, RelMap (LStarRel.lt : LStar.Relations 2) x ↔ x 0 < x 1

export CompatibleLStar (funMap_zero funMap_one funMap_add relMap_lt)
attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt

/-- Interpretation of the unary symbol `ν` extracted from any `LStar.Structure M`. -/
def nuMap (M : Type*) [LStar.Structure M] (x : M) : M :=
  Structure.funMap (L := LStar) LStarFunc.nu ![x]
/-- Definitional equation unfolding `nuMap`. -/
theorem nuMap_def (M : Type*) [LStar.Structure M] (x : M) :
    nuMap M x = Structure.funMap (L := LStar) LStarFunc.nu ![x] := rfl
/-- Canonical `CompatibleLStar M` built from `[Zero M] [One M] [Add M] [LT M]` and `nuFun`. -/
@[instance_reducible]
def compatibleLStarOf (M : Type*) [Zero M] [One M] [Add M] [LT M] (nuFun : M → M) :
    CompatibleLStar M where
  funMap {_}
    | .zero => fun _ ↦ 0 | .one => fun _ ↦ 1
    | .add => fun x ↦ x 0 + x 1 | .nu => fun x ↦ nuFun (x 0)
  RelMap {_} | .lt => fun x ↦ x 0 < x 1
  funMap_zero _ := rfl; funMap_one _ := rfl; funMap_add _ := rfl; relMap_lt _ := Iff.rfl
/-- Under `compatibleLStarOf M nuFun`, `nuMap M x` reduces to `nuFun x`. -/
theorem nuMap_compatibleLStarOf (M : Type*) [Zero M] [One M] [Add M] [LT M]
    (nuFun : M → M) (x : M) :
    @nuMap M (compatibleLStarOf M nuFun).toStructure x = nuFun x := rfl
/-- Evaluation of `numeralTerm n` inside any type `M` carrying `[Zero M] [One M] [Add M]`. -/
def evalNumeral (M : Type*) [Zero M] [One M] [Add M] : ℕ → M
  | 0 => 0 | 1 => 1 | n + 2 => evalNumeral M (n + 1) + 1
@[simp, grind =] theorem evalNumeral_zero (M : Type*) [Zero M] [One M] [Add M] :
    evalNumeral M 0 = 0 := rfl
@[simp, grind =] theorem evalNumeral_one (M : Type*) [Zero M] [One M] [Add M] :
    evalNumeral M 1 = 1 := rfl
@[simp, grind =] theorem evalNumeral_add_two (M : Type*) [Zero M] [One M] [Add M] (n : ℕ) :
    evalNumeral M (n + 2) = evalNumeral M (n + 1) + 1 := rfl
@[simp, grind =] theorem evalNumeral_nat (n : ℕ) : evalNumeral ℕ n = n := by
  match n with | 0 => rfl | 1 => rfl | n + 2 => simp [evalNumeral_nat (n + 1)]
section Realize
variable {α M : Type*}
@[simp, grind =] theorem realize_nuTerm [LStar.Structure M] (t : LStar.Term α) (v : α → M) :
    (nuTerm t).realize v = nuMap M (t.realize v) := by
  simp only [nuTerm, Functions.apply₁, Term.realize_func, nuMap]
  congr 1; funext i; fin_cases i; rfl
variable [Zero M] [One M] [Add M] [LT M] [CompatibleLStar M]
@[simp, grind =] theorem realize_zero (v : α → M) : (0 : LStar.Term α).realize v = 0 := by
  simp [lStar_zero_def, constantMap]
@[simp, grind =] theorem realize_one (v : α → M) : (1 : LStar.Term α).realize v = 1 := by
  simp [lStar_one_def, constantMap]
@[simp, grind =] theorem realize_add (t₁ t₂ : LStar.Term α) (v : α → M) :
    (t₁ + t₂).realize v = t₁.realize v + t₂.realize v := by simp [lStar_add_def, Functions.apply₂]
@[simp, grind =] theorem realize_numeralTerm (n : ℕ) (v : α → M) :
    (numeralTerm n : LStar.Term α).realize v = evalNumeral M n := by
  match n with | 0 => simp | 1 => simp | n + 2 => simp [realize_numeralTerm (n + 1)]
@[simp, grind =] theorem realize_quoteTerm (G : GodelCoding LStar) (σ : LStar.Sentence)
    (v : α → M) :
    (quoteTerm G σ : LStar.Term α).realize v = evalNumeral M (G.codeSentence σ) := by
  simp [quoteTerm]
@[simp, grind =] theorem realize_ltFormula {k : ℕ} (t₁ t₂ : LStar.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (ltFormula t₁ t₂).Realize v xs ↔ t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := by
  simp [ltFormula, Relations.boundedFormula₂]
@[simp, grind =] theorem realize_leFormula {k : ℕ} (t₁ t₂ : LStar.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (leFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) ∨
        t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := by
  simp [leFormula]
end Realize
end CompatibleLStar
attribute [local simp] funMap_zero funMap_one funMap_add relMap_lt

/-! ### 4. The Weak Base Theory $Q^-$ and Intended-Domain Consistency -/

section TheoryQMinus
/-- Axiom scheme $({\sf A}_1)$ of $Q^-$: $\forall x\,(x < \overline{n} \vee x = \overline{n} \vee
\overline{n} < x)$. -/
def axiomA1 (n : ℕ) : LStar.Sentence :=
  ∀' (ltFormula (&0) (numeralTerm n) ⊔ (&0 =' numeralTerm n) ⊔ ltFormula (numeralTerm n) (&0))
/-- Axiom scheme $({\sf A}_2)$ of $Q^-$: $\forall x\,\bigl(x < \overline{n} \leftrightarrow
\bigvee_{i < n} x = \overline{i}\bigr)$. -/
def axiomA2 (n : ℕ) : LStar.Sentence :=
  ∀' (ltFormula (&0) (numeralTerm n) ⇔
    BoundedFormula.listSup (List.ofFn fun i : Fin n ↦ &0 =' numeralTerm i.1))
/-- Axiom scheme $({\sf A}_3)$ of $Q^-$: $\boldsymbol{\nu}(\overline{\ulcorner \sigma \urcorner})
= \overline{\ulcorner \neg\sigma \urcorner}$. -/
def axiomA3 (G : GodelCoding LStar) (σ : LStar.Sentence) : LStar.Sentence :=
  nuTerm (quoteTerm G σ) =' quoteTerm G (∼σ)
/-- The $\mathcal{L}^*$-theory $Q^-$ axiomatized by $({\sf A}_1)$, $({\sf A}_2)$, and $({\sf A}_3)$
relative to `G`. -/
def QMinus (G : GodelCoding LStar) : LStar.Theory :=
  {σ | (∃ n, σ = axiomA1 n) ∨ (∃ n, σ = axiomA2 n) ∨ (∃ τ, σ = axiomA3 G τ)}
/-- Definitional equation unfolding `QMinus`. -/
theorem qMinus_def (G : GodelCoding LStar) :
    QMinus G = {σ | (∃ n, σ = axiomA1 n) ∨ (∃ n, σ = axiomA2 n) ∨ (∃ τ, σ = axiomA3 G τ)} := rfl
@[simp, grind =] theorem mem_qMinus_iff (G : GodelCoding LStar) (σ : LStar.Sentence) :
    σ ∈ QMinus G ↔ (∃ n, σ = axiomA1 n) ∨ (∃ n, σ = axiomA2 n) ∨ (∃ τ, σ = axiomA3 G τ) :=
  Iff.rfl
/-- Every instance of $({\sf A}_1)$ belongs to `QMinus G`. -/
theorem axiomA1_mem_qMinus (G : GodelCoding LStar) (n : ℕ) : axiomA1 n ∈ QMinus G := Or.inl ⟨n, rfl⟩
/-- Every instance of $({\sf A}_2)$ belongs to `QMinus G`. -/
theorem axiomA2_mem_qMinus (G : GodelCoding LStar) (n : ℕ) : axiomA2 n ∈ QMinus G :=
  Or.inr (Or.inl ⟨n, rfl⟩)
/-- Every instance of $({\sf A}_3)$ belongs to `QMinus G`. -/
theorem axiomA3_mem_qMinus (G : GodelCoding LStar) (σ : LStar.Sentence) :
    axiomA3 G σ ∈ QMinus G := Or.inr (Or.inr ⟨σ, rfl⟩)

section RealizeQMinus
variable {M : Type*} [Zero M] [One M] [Add M] [LT M] [CompatibleLStar M]
private lemma fin_snoc_default_eq {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by ext i; fin_cases i; rfl
@[simp, grind =] theorem realize_axiomA1_iff (n : ℕ) :
    (M ⊨ axiomA1 n) ↔
      ∀ x : M, x < evalNumeral M n ∨ x = evalNumeral M n ∨ evalNumeral M n < x := by
  simp only [axiomA1, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_sup, realize_ltFormula, BoundedFormula.realize_bdEqual,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, realize_numeralTerm,
    fin_snoc_default_eq, Matrix.cons_val_zero, or_assoc]
@[simp, grind =] theorem realize_axiomA2_iff (n : ℕ) :
    (M ⊨ axiomA2 n) ↔ ∀ x : M, x < evalNumeral M n ↔ ∃ i : Fin n, x = evalNumeral M i.1 := by
  simp only [axiomA2, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, realize_ltFormula, BoundedFormula.realize_listSup,
    List.mem_ofFn, exists_exists_eq_and, BoundedFormula.realize_bdEqual, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, realize_numeralTerm, fin_snoc_default_eq, Matrix.cons_val_zero]
@[simp, grind =] theorem realize_axiomA3_iff (G : GodelCoding LStar) (σ : LStar.Sentence) :
    (M ⊨ axiomA3 G σ) ↔
      nuMap M (evalNumeral M (G.codeSentence σ)) = evalNumeral M (G.codeSentence (∼σ)) := by
  simp only [axiomA3, Sentence.Realize, Formula.Realize, BoundedFormula.realize_bdEqual,
    realize_nuTerm, realize_quoteTerm]
end RealizeQMinus

/-- Intended interpretation of `ν` on `ℕ` associated with `G`, sending `G.codeSentence σ` to
`G.codeSentence (∼σ)` and `0` elsewhere. -/
noncomputable def nuOfCoding (G : GodelCoding LStar) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ σ : LStar.Sentence, G.codeSentence σ = n then G.codeSentence (∼h.choose) else 0
/-- On sentence codes `G.codeSentence σ`, `nuOfCoding G` returns `G.codeSentence (∼σ)`. -/
@[simp, grind =] theorem nuOfCoding_codeSentence (G : GodelCoding LStar) (σ : LStar.Sentence) :
    nuOfCoding G (G.codeSentence σ) = G.codeSentence (∼σ) := by
  classical
  have hex : ∃ τ : LStar.Sentence, G.codeSentence τ = G.codeSentence σ := ⟨σ, rfl⟩
  simp only [nuOfCoding, hex, ↓reduceDIte]; rw [G.codeSentence_injective hex.choose_spec]
/-- Every `ν : ℕ → ℕ` sending `G.codeSentence σ` to `G.codeSentence (∼σ)` for every
`LStar`-sentence `σ` makes `ℕ` a model of `QMinus G`. -/
theorem nat_models_qMinus_of_nu (G : GodelCoding LStar) (ν : ℕ → ℕ)
    (hν : ∀ σ : LStar.Sentence, ν (G.codeSentence σ) = G.codeSentence (∼σ)) :
    @Theory.Model LStar ℕ (compatibleLStarOf ℕ ν).toStructure (QMinus G) := by
  let _ : CompatibleLStar ℕ := compatibleLStarOf ℕ ν
  rw [Theory.model_iff]
  rintro σ (⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨τ, rfl⟩)
  · rw [realize_axiomA1_iff]; intro x; simpa using lt_trichotomy x n
  · rw [realize_axiomA2_iff]; intro x
    simpa using ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  · rw [realize_axiomA3_iff]; simp [nuMap_compatibleLStarOf, hν]
/-- The standard structure on `ℕ` with `nuOfCoding G` models `QMinus G`. -/
theorem nat_models_qMinus (G : GodelCoding LStar) :
    @Theory.Model LStar ℕ (compatibleLStarOf ℕ (nuOfCoding G)).toStructure (QMinus G) :=
  nat_models_qMinus_of_nu G (nuOfCoding G) (nuOfCoding_codeSentence G)

/-- Standard $\mathcal{L}^*$-carrier on $\mathbb{N}$ associated with a Gödel coding `G`,
interpreting `0, 1, +, <` via standard arithmetic and `ν` via
`nuOfCoding G` without fixing a global `ν` on bare `ℕ`. -/
def StandardLStarNat (_ : GodelCoding LStar) : Type := ℕ
/-- `StandardLStarNat G` is nonempty (inhabited by `0`). -/
instance instNonemptyStandardLStarNat (G : GodelCoding LStar) : Nonempty (StandardLStarNat G) :=
  ⟨(0 : ℕ)⟩
/-- Standard zero on `StandardLStarNat G`. -/
instance instZeroStandardLStarNat (G : GodelCoding LStar) : Zero (StandardLStarNat G) :=
  inferInstanceAs (Zero ℕ)
/-- Standard unit on `StandardLStarNat G`. -/
instance instOneStandardLStarNat (G : GodelCoding LStar) : One (StandardLStarNat G) :=
  inferInstanceAs (One ℕ)
/-- Standard addition on `StandardLStarNat G`. -/
instance instAddStandardLStarNat (G : GodelCoding LStar) : Add (StandardLStarNat G) :=
  inferInstanceAs (Add ℕ)
/-- Standard strict order on `StandardLStarNat G`. -/
instance instLTStandardLStarNat (G : GodelCoding LStar) : LT (StandardLStarNat G) :=
  inferInstanceAs (LT ℕ)
/-- Canonical `CompatibleLStar` instance on `StandardLStarNat G` interpreting `ν` via
`nuOfCoding G`. -/
noncomputable instance instCompatibleLStarStandardLStarNat (G : GodelCoding LStar) :
    CompatibleLStar (StandardLStarNat G) :=
  compatibleLStarOf ℕ (nuOfCoding G)
/-- `StandardLStarNat G` models `QMinus G`. -/
instance instModelsQMinusStandardLStarNat (G : GodelCoding LStar) :
    StandardLStarNat G ⊨ QMinus G :=
  nat_models_qMinus G

/-- `QMinus G` is satisfiable on the intended domain `ℕ`. -/
theorem qMinus_isSatisfiable (G : GodelCoding LStar) : (QMinus G).IsSatisfiable :=
  Theory.Model.isSatisfiable (StandardLStarNat G)
/-- `QMinus G` is syntactically consistent (`¬ Theory.Provable (QMinus G) ⊥`). -/
theorem qMinus_consistent (G : GodelCoding LStar) :
    ¬ Theory.Provable (QMinus G) (⊥ : LStar.Sentence) :=
  (Theory.isSatisfiable_iff_not_provable_bot (QMinus G)).1 (qMinus_isSatisfiable G)
end TheoryQMinus

end Papers.arxiv_2210_04502
