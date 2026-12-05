module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "Embedding Kozen-Tiuryn Logic into Residuated One-Sorted Kleene Algebra with Tests",
   arXiv:2209.10610, https://arxiv.org/abs/2209.10610, DOI:
   https://doi.org/10.1007/978-3-031-15298-6_14. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10610.LeftHandedKA
public import Papers.arxiv_2209_10610.Models

/-!
# Kozen-Tiuryn Substructural Logic $\mathsf{S}$

This module formalizes the syntax, binary relational semantics, sequent calculus (Figure 1,
`fig:S`), soundness, derived proof rules, and the induced left-handed KAT structure on programs
from Section 2.2 of Sedlár and Wannenburg (`arXiv:2209.10610`, `main.tex:142-216`):

- Multi-sorted syntax (`STest`, `SProg`, `SForm`, `SItem`, `SEnv`) respecting the subsorting
  `STest ⊆ SProg ∩ SForm` with exact identification in `SItem` (`SProg ∪_{STest} SForm`).
- Binary relational Kozen-Tiuryn models (`KozenTiurynModel`, Definition 3, `main.tex:158-177`)
  and validity (`ValidIn`, `Valid`).
- The 16-rule sequent calculus `Provable` (Figure 1, `fig:S`, `main.tex:188-214`).
- Relational soundness (`soundness : Provable Γ f → Valid Γ f`).
- Derived proof rules: reflexivity `f ⊢ f`, arbitrary left weakening, formula exchange and
  contraction, equivalence `f ⊣⊢ f.toNegProg ⇒ 0`, and formula conjunction.
- The program preorder `ProgLe` and quotient `SProgQuot` forming a `LeftHandedKA` with a Boolean
  algebra of tests.

## Main definitions

- `Papers.arxiv_2209_10610.STest`, `SProg`, `SForm`, `SItem`, `SEnv`
- `Papers.arxiv_2209_10610.KozenTiurynModel`, `ValidIn`, `Valid`
- `Papers.arxiv_2209_10610.Provable`
- `Papers.arxiv_2209_10610.ProgLe`, `SProgQuot`

## Main results

- `Papers.arxiv_2209_10610.soundness`: every sequent provable in `S` is valid in all models.
- `Papers.arxiv_2209_10610.SProgQuot.instLeftHandedKA`: `S` induces a left-handed Kleene
  algebra (with tests) on programs.
-/

public section

namespace Papers.arxiv_2209_10610

open scoped Computability

universe u

/-! ### Multi-sorted syntax of $\mathsf{S}$ (`main.tex:144-155`) -/

/-- Tests of $\mathsf{S}$: `b, c ::= b_i | 0 | b ⇒ c`. -/
inductive STest : Type where
  /-- Test variable `b_i`. -/
  | var (n : ℕ)
  /-- Falsum test `0`. -/
  | zero
  /-- Test implication `b ⇒ c`. -/
  | imp (b c : STest)
  deriving DecidableEq

-- Abbreviations `1 := 0 ⇒ 0` and `¬b := b ⇒ 0` (`main.tex:154`).
namespace STest

/-- Truth test `1 := 0 ⇒ 0`. -/
@[expose] def one : STest := .imp .zero .zero

/-- Test negation `b̄ := b ⇒ 0`. -/
@[expose] def neg (b : STest) : STest := .imp b .zero

/-- Test disjunction `b ∨ c := b̄ ⇒ c`. -/
@[expose] def disj (b c : STest) : STest := .imp b.neg c

/-- Test conjunction `b ∧ c := (b ⇒ c̄)̄`. -/
@[expose] def conj (b c : STest) : STest := (STest.imp b c.neg).neg

end STest

/-- Programs of $\mathsf{S}$: `p, q ::= p_i | b | p ⊕ q | p ⊗ q | p⁺`. -/
inductive SProg : Type where
  /-- Program variable `p_i`. -/
  | var (n : ℕ)
  /-- Test embedded as a program. -/
  | ofTest (b : STest)
  /-- Nondeterministic choice `p ⊕ q`. -/
  | choice (p q : SProg)
  /-- Sequential composition `p ⊗ q`. -/
  | seq (p q : SProg)
  /-- Nonempty iteration `p⁺`. -/
  | plus (p : SProg)
  deriving DecidableEq

/-- Kleene star abbreviation `p∗ := 1 ⊕ p⁺` (`main.tex:154`). -/
@[expose] def SProg.star (p : SProg) : SProg := .choice (.ofTest .one) (.plus p)

/-- Formulas of $\mathsf{S}$: `f, g ::= b | p ⇒ f`, where test implication `b ⇒ c` is identified
with `(ofTest b) ⇒ c`. -/
inductive SForm : Type where
  /-- Test variable `b_i` as a formula. -/
  | testVar (n : ℕ)
  /-- Falsum `0` as a formula. -/
  | zero
  /-- Partial correctness implication `p ⇒ f`. -/
  | imp (p : SProg) (f : SForm)
  deriving DecidableEq

/-- Canonical injection of tests into formulas (`STest ↪ SForm`). -/
@[expose] def STest.toForm : STest → SForm
  | .var n => .testVar n
  | .zero => .zero
  | .imp b c => .imp (.ofTest b) c.toForm

/-- Test variable conversion to formula. -/
@[simp] theorem STest.toForm_var (n : ℕ) : (STest.var n).toForm = .testVar n := by rfl

/-- Falsum test conversion to formula. -/
@[simp] theorem STest.toForm_zero : STest.zero.toForm = .zero := by rfl

/-- Test implication conversion to formula. -/
@[simp] theorem STest.toForm_imp (b c : STest) :
    (STest.imp b c).toForm = .imp (.ofTest b) c.toForm := by rfl

/-- Environment items: the pushout `SProg ∪_{STest} SForm` identifying tests across programs and
formulas. -/
inductive SItem : Type where
  /-- Program variable `p_i`. -/
  | progVar (n : ℕ)
  /-- Test variable `b_i`. -/
  | testVar (n : ℕ)
  /-- Falsum `0`. -/
  | zero
  /-- Choice program `p ⊕ q`. -/
  | choice (p q : SProg)
  /-- Sequential program `p ⊗ q`. -/
  | seq (p q : SProg)
  /-- Plus program `p⁺`. -/
  | plus (p : SProg)
  /-- Implication formula `p ⇒ f` (including test implications `b ⇒ c`). -/
  | imp (p : SProg) (f : SForm)
  deriving DecidableEq

/-- Embedding of tests into `SItem`. -/
@[expose] def STest.toItem : STest → SItem
  | .var n => .testVar n
  | .zero => .zero
  | .imp b c => .imp (.ofTest b) c.toForm

/-- Embedding of programs into `SItem`. -/
@[expose] def SProg.toItem : SProg → SItem
  | .var n => .progVar n
  | .ofTest b => b.toItem
  | .choice p q => .choice p q
  | .seq p q => .seq p q
  | .plus p => .plus p

/-- Embedding of formulas into `SItem`. -/
@[expose] def SForm.toItem : SForm → SItem
  | .testVar n => .testVar n
  | .zero => .zero
  | .imp p f => .imp p f

/-- Test variable conversion to environment item. -/
@[simp] theorem STest.toItem_var (n : ℕ) : (STest.var n).toItem = .testVar n := by rfl

/-- Falsum test conversion to environment item. -/
@[simp] theorem STest.toItem_zero : STest.zero.toItem = .zero := by rfl

/-- Test implication conversion to environment item. -/
@[simp] theorem STest.toItem_imp (b c : STest) :
    (STest.imp b c).toItem = .imp (.ofTest b) c.toForm := by rfl

/-- Program test coercion agrees with test item embedding. -/
@[simp] theorem SProg.toItem_ofTest (b : STest) : (SProg.ofTest b).toItem = b.toItem := by rfl

/-- Formula test variable conversion to environment item. -/
@[simp] theorem SForm.toItem_testVar (n : ℕ) : (SForm.testVar n).toItem = .testVar n := by rfl

/-- Formula falsum conversion to environment item. -/
@[simp] theorem SForm.toItem_zero : SForm.zero.toItem = .zero := by rfl

/-- Formula implication conversion to environment item. -/
@[simp] theorem SForm.toItem_imp (p : SProg) (f : SForm) :
    (SForm.imp p f).toItem = .imp p f := by rfl

/-- Formula test coercion agrees with test item embedding. -/
@[simp] theorem SForm.toItem_toForm (b : STest) : b.toForm.toItem = b.toItem := by
  cases b <;> rfl

/-- Environments of $\mathsf{S}$: finite lists of programs and formulas (`main.tex:150`). -/
abbrev SEnv : Type := List SItem

/-! ### Binary relational semantics (`main.tex:158-177`) -/

/-- A Kozen-Tiuryn model `M = (W, V)` over a type `W` (Definition 3, `main.tex:158-159`), where
`W` is non-empty (enforced at validity quantification) and `V(b_i) ⊆ id_W`. -/
structure KozenTiurynModel (W : Type u) where
  /-- Interpretation of test variables `b_i`. -/
  testVal : ℕ → Set (W × W)
  /-- Interpretation of program variables `p_i`. -/
  progVal : ℕ → Set (W × W)
  /-- Every test variable is interpreted as a subset of the identity relation. -/
  testVal_subset_id (n : ℕ) : testVal n ⊆ SetRel.id

section Semantics

variable {W : Type u}

/-- Interpretation `⟦b⟧_M` of a test `b` in a Kozen-Tiuryn model `M`. -/
@[expose] def evalTest (M : KozenTiurynModel W) : STest → Set (W × W)
  | .var n => M.testVal n
  | .zero => ∅
  | .imp b c => { p | p.1 = p.2 ∧ ((p.1, p.1) ∉ evalTest M b ∨ (p.1, p.1) ∈ evalTest M c) }

/-- Interpretation `⟦p⟧_M` of a program `p` in a Kozen-Tiuryn model `M`. -/
@[expose] def evalProg (M : KozenTiurynModel W) : SProg → Set (W × W)
  | .var n => M.progVal n
  | .ofTest b => evalTest M b
  | .choice p q => evalProg M p ∪ evalProg M q
  | .seq p q => SetRel.comp (evalProg M p) (evalProg M q)
  | .plus p => relPlus (evalProg M p)

/-- Interpretation `⟦f⟧_M` of a formula `f` in a Kozen-Tiuryn model `M`. -/
@[expose] def evalForm (M : KozenTiurynModel W) : SForm → Set (W × W)
  | .testVar n => M.testVal n
  | .zero => ∅
  | .imp p f => relImp (evalProg M p) (evalForm M f)

/-- Interpretation `⟦x⟧_M` of an environment item `x : SItem`. -/
@[expose] def evalItem (M : KozenTiurynModel W) : SItem → Set (W × W)
  | .progVar n => M.progVal n
  | .testVar n => M.testVal n
  | .zero => ∅
  | .choice p q => evalProg M p ∪ evalProg M q
  | .seq p q => SetRel.comp (evalProg M p) (evalProg M q)
  | .plus p => relPlus (evalProg M p)
  | .imp p f => relImp (evalProg M p) (evalForm M f)

/-- Interpretation `⟦Γ⟧_M` of an environment `Γ : SEnv` (`main.tex:171-172`). -/
@[expose] def evalEnv (M : KozenTiurynModel W) : SEnv → Set (W × W)
  | [] => SetRel.id
  | x :: xs => SetRel.comp (evalItem M x) (evalEnv M xs)

/-- Evaluation of a test variable. -/
theorem evalTest_var (M : KozenTiurynModel W) (n : ℕ) : evalTest M (.var n) = M.testVal n := by rfl

/-- Evaluation of the falsum test. -/
theorem evalTest_zero (M : KozenTiurynModel W) : evalTest M .zero = ∅ := by rfl

/-- Membership characterization for test implication. -/
theorem mem_evalTest_imp (M : KozenTiurynModel W) (b c : STest) (p : W × W) :
    p ∈ evalTest M (.imp b c) ↔
      p.1 = p.2 ∧ ((p.1, p.1) ∉ evalTest M b ∨ (p.1, p.1) ∈ evalTest M c) := by rfl

/-- Evaluation of a program variable. -/
theorem evalProg_var (M : KozenTiurynModel W) (n : ℕ) : evalProg M (.var n) = M.progVal n := by rfl

/-- Evaluation of an embedded test program. -/
theorem evalProg_ofTest (M : KozenTiurynModel W) (b : STest) :
    evalProg M (.ofTest b) = evalTest M b := by rfl

/-- Evaluation of a nondeterministic choice program. -/
theorem evalProg_choice (M : KozenTiurynModel W) (p q : SProg) :
    evalProg M (.choice p q) = evalProg M p ∪ evalProg M q := by rfl

/-- Evaluation of a sequential composition program. -/
theorem evalProg_seq (M : KozenTiurynModel W) (p q : SProg) :
    evalProg M (.seq p q) = SetRel.comp (evalProg M p) (evalProg M q) := by rfl

/-- Evaluation of a nonempty iteration program. -/
theorem evalProg_plus (M : KozenTiurynModel W) (p : SProg) :
    evalProg M (.plus p) = relPlus (evalProg M p) := by rfl

/-- Evaluation of a test-variable formula. -/
theorem evalForm_testVar (M : KozenTiurynModel W) (n : ℕ) :
    evalForm M (.testVar n) = M.testVal n := by rfl

/-- Evaluation of the falsum formula. -/
theorem evalForm_zero (M : KozenTiurynModel W) : evalForm M .zero = ∅ := by rfl

/-- Evaluation of an implication formula. -/
theorem evalForm_imp (M : KozenTiurynModel W) (p : SProg) (f : SForm) :
    evalForm M (.imp p f) = relImp (evalProg M p) (evalForm M f) := by rfl

/-- Evaluation of a cons environment. -/
theorem evalEnv_cons (M : KozenTiurynModel W) (x : SItem) (xs : SEnv) :
    evalEnv M (x :: xs) = SetRel.comp (evalItem M x) (evalEnv M xs) := by rfl

/-- Every test denotes a subset of the identity relation. -/
theorem evalTest_subset_id (M : KozenTiurynModel W) (b : STest) :
    evalTest M b ⊆ SetRel.id := by
  cases b with
  | var n => exact M.testVal_subset_id n
  | zero => exact Set.empty_subset _
  | imp b c => rintro ⟨s, t⟩ ⟨h, _⟩; exact h

/-- Every formula denotes a subset of the identity relation (`main.tex:179`). -/
theorem evalForm_subset_id (M : KozenTiurynModel W) (f : SForm) :
    evalForm M f ⊆ SetRel.id := by
  cases f with
  | testVar n => exact M.testVal_subset_id n
  | zero => exact Set.empty_subset _
  | imp p f =>
    intro ⟨s, t⟩ h
    exact (mem_relImp.mp h).1

/-- Test interpretation agrees with formula interpretation on `b.toForm`. -/
@[simp]
theorem evalForm_toForm (M : KozenTiurynModel W) (b : STest) :
    evalForm M b.toForm = evalTest M b := by
  induction b with
  | var n => rfl
  | zero => rfl
  | imp b c _ ihc =>
    ext ⟨s, t⟩
    simp only [STest.toForm_imp, evalForm, evalProg, ihc, evalTest, mem_relImp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, ?_⟩
      by_cases hb : (s, s) ∈ evalTest M b
      · exact Or.inr (h s hb)
      · exact Or.inl hb
    · rintro ⟨rfl, h⟩
      refine ⟨rfl, fun v hv ↦ ?_⟩
      have hsv : s = v := evalTest_subset_id M b hv
      subst hsv
      exact h.resolve_left (not_not.mpr hv)

/-- Item interpretation agrees with program interpretation on `p.toItem`. -/
@[simp]
theorem evalItem_ofProg (M : KozenTiurynModel W) (p : SProg) :
    evalItem M p.toItem = evalProg M p := by
  cases p with
  | var n => rfl
  | ofTest b =>
    cases b with
    | var n => rfl
    | zero => rfl
    | imp b c =>
      have h := evalForm_toForm M (.imp b c)
      simpa only [STest.toForm_imp, evalForm, evalProg, SProg.toItem, STest.toItem,
        evalItem] using h
  | choice p q => rfl
  | seq p q => rfl
  | plus p => rfl

/-- Item interpretation agrees with formula interpretation on `f.toItem`. -/
@[simp]
theorem evalItem_ofForm (M : KozenTiurynModel W) (f : SForm) :
    evalItem M f.toItem = evalForm M f := by
  cases f <;> rfl

/-- Item interpretation agrees with test interpretation on `b.toItem`. -/
@[simp]
theorem evalItem_ofTest (M : KozenTiurynModel W) (b : STest) :
    evalItem M b.toItem = evalTest M b := by
  rw [← SProg.toItem_ofTest, evalItem_ofProg]
  rfl

/-- Environment interpretation sends list concatenation to relational composition. -/
@[simp]
theorem evalEnv_append (M : KozenTiurynModel W) (Γ Δ : SEnv) :
    evalEnv M (Γ ++ Δ) = SetRel.comp (evalEnv M Γ) (evalEnv M Δ) := by
  induction Γ with
  | nil =>
    simp only [List.nil_append, evalEnv, SetRel.id_comp]
  | cons x xs ih =>
    simp only [List.cons_append, evalEnv, ih, SetRel.comp_assoc]

/-- The empty environment denotes the identity relation. -/
@[simp]
theorem evalEnv_nil (M : KozenTiurynModel W) : evalEnv M [] = SetRel.id := by rfl

/-- A singleton environment denotes the interpretation of its item. -/
@[simp]
theorem evalEnv_singleton (M : KozenTiurynModel W) (x : SItem) :
    evalEnv M [x] = evalItem M x := by
  simp only [evalEnv, SetRel.comp_id]

/-- Validity of a sequent `Γ ⊢ f` in a single Kozen-Tiuryn model `M` (Definition 3,
`main.tex:176`). -/
@[expose] def ValidIn (M : KozenTiurynModel W) (Γ : SEnv) (f : SForm) : Prop :=
  ∀ s t : W, (s, t) ∈ evalEnv M Γ → (t, t) ∈ evalForm M f

/-- Validity of a sequent `Γ ⊢ f` in all Kozen-Tiuryn models over non-empty carriers in
universe `u` (Theorem 1, `main.tex:183-185`). -/
@[expose] def Valid (Γ : SEnv) (f : SForm) : Prop :=
  ∀ (W : Type u) [Nonempty W] (M : KozenTiurynModel W), ValidIn M Γ f

end Semantics

/-! ### The sequent proof system for $\mathsf{S}$ (Figure 1, `fig:S`, `main.tex:188-214`) -/

/-- Provability `Γ ⊢ f` in Kozen and Tiuryn's sequent calculus $\mathsf{S}$ (Figure 1, `fig:S`,
`main.tex:188-214`). -/
inductive Provable : SEnv → SForm → Prop where
  /-- `(Id)`: `b ⊢ b`. -/
  | id (b : STest) : Provable [b.toItem] b.toForm
  /-- `(I0)`: `Γ, 0, Δ ⊢ f`. -/
  | i0 (Γ Δ : SEnv) (f : SForm) : Provable (Γ ++ [SItem.zero] ++ Δ) f
  /-- `(TC)`: from `Γ, b, Δ ⊢ f` and `Γ, b̄, Δ ⊢ f` infer `Γ, Δ ⊢ f`. -/
  | tc (Γ Δ : SEnv) (b : STest) (f : SForm) :
      Provable (Γ ++ [b.toItem] ++ Δ) f →
      Provable (Γ ++ [b.neg.toItem] ++ Δ) f →
      Provable (Γ ++ Δ) f
  /-- `(cut)`: from `Γ ⊢ g` and `Γ, g, Δ ⊢ f` infer `Γ, Δ ⊢ f`. -/
  | cut (Γ Δ : SEnv) (g f : SForm) :
      Provable Γ g →
      Provable (Γ ++ [g.toItem] ++ Δ) f →
      Provable (Γ ++ Δ) f
  /-- `(R⇒)`: from `Γ, p ⊢ f` infer `Γ ⊢ p ⇒ f`. -/
  | rImp (Γ : SEnv) (p : SProg) (f : SForm) :
      Provable (Γ ++ [p.toItem]) f →
      Provable Γ (.imp p f)
  /-- `(I⇒)`: from `Γ, p, f, Δ ⊢ g` infer `Γ, p ⇒ f, p, Δ ⊢ g`. -/
  | iImp (Γ Δ : SEnv) (p : SProg) (f g : SForm) :
      Provable (Γ ++ [p.toItem, f.toItem] ++ Δ) g →
      Provable (Γ ++ [(SForm.imp p f).toItem, p.toItem] ++ Δ) g
  /-- `(I⊗)`: from `Γ, p, q, Δ ⊢ f` infer `Γ, p ⊗ q, Δ ⊢ f`. -/
  | iSeq (Γ Δ : SEnv) (p q : SProg) (f : SForm) :
      Provable (Γ ++ [p.toItem, q.toItem] ++ Δ) f →
      Provable (Γ ++ [(SProg.seq p q).toItem] ++ Δ) f
  /-- `(E⊗)`: from `Γ, p ⊗ q, Δ ⊢ f` infer `Γ, p, q, Δ ⊢ f`. -/
  | eSeq (Γ Δ : SEnv) (p q : SProg) (f : SForm) :
      Provable (Γ ++ [(SProg.seq p q).toItem] ++ Δ) f →
      Provable (Γ ++ [p.toItem, q.toItem] ++ Δ) f
  /-- `(I⊕)`: from `Γ, p, Δ ⊢ f` and `Γ, q, Δ ⊢ f` infer `Γ, p ⊕ q, Δ ⊢ f`. -/
  | iChoice (Γ Δ : SEnv) (p q : SProg) (f : SForm) :
      Provable (Γ ++ [p.toItem] ++ Δ) f →
      Provable (Γ ++ [q.toItem] ++ Δ) f →
      Provable (Γ ++ [(SProg.choice p q).toItem] ++ Δ) f
  /-- `(E⊕₁)`: from `Γ, p ⊕ q, Δ ⊢ f` infer `Γ, p, Δ ⊢ f`. -/
  | eChoice1 (Γ Δ : SEnv) (p q : SProg) (f : SForm) :
      Provable (Γ ++ [(SProg.choice p q).toItem] ++ Δ) f →
      Provable (Γ ++ [p.toItem] ++ Δ) f
  /-- `(E⊕₂)`: from `Γ, p ⊕ q, Δ ⊢ f` infer `Γ, q, Δ ⊢ f`. -/
  | eChoice2 (Γ Δ : SEnv) (p q : SProg) (f : SForm) :
      Provable (Γ ++ [(SProg.choice p q).toItem] ++ Δ) f →
      Provable (Γ ++ [q.toItem] ++ Δ) f
  /-- `(I⁺)`: from `g, p ⊢ f` and `g, p ⊢ g` infer `g, p⁺ ⊢ f`. -/
  | iPlus (g f : SForm) (p : SProg) :
      Provable [g.toItem, p.toItem] f →
      Provable [g.toItem, p.toItem] g →
      Provable [g.toItem, (SProg.plus p).toItem] f
  /-- `(E⁺)`: from `Γ, p⁺, Δ ⊢ f` infer `Γ, p, Δ ⊢ f`. -/
  | ePlus (Γ Δ : SEnv) (p : SProg) (f : SForm) :
      Provable (Γ ++ [(SProg.plus p).toItem] ++ Δ) f →
      Provable (Γ ++ [p.toItem] ++ Δ) f
  /-- `(CC⁺)`: from `Γ, p⁺, Δ ⊢ f` infer `Γ, p⁺, p⁺, Δ ⊢ f`. -/
  | ccPlus (Γ Δ : SEnv) (p : SProg) (f : SForm) :
      Provable (Γ ++ [(SProg.plus p).toItem] ++ Δ) f →
      Provable (Γ ++ [(SProg.plus p).toItem, (SProg.plus p).toItem] ++ Δ) f
  /-- `(Wf)`: from `Γ, Δ ⊢ g` infer `Γ, f, Δ ⊢ g`. -/
  | wf (Γ Δ : SEnv) (f g : SForm) :
      Provable (Γ ++ Δ) g →
      Provable (Γ ++ [f.toItem] ++ Δ) g
  /-- `(Wp)`: from `Γ ⊢ f` infer `p, Γ ⊢ f`. -/
  | wp (p : SProg) (Γ : SEnv) (f : SForm) :
      Provable Γ f →
      Provable (p.toItem :: Γ) f

/-! ### Relational soundness of $\mathsf{S}$ -/

/-- Soundness of $\mathsf{S}$ with respect to Kozen-Tiuryn binary relational models
(forward direction of Theorem 1, `thm:KT-completeness`, `main.tex:183-185`). -/
theorem soundness {Γ : SEnv} {f : SForm} (h : Provable Γ f) : Valid.{u} Γ f := by
  intro W _ M
  induction h with
  | id b =>
    intro s t hst
    simp only [evalEnv_singleton, evalItem_ofTest] at hst
    have hEq : s = t := evalTest_subset_id M b hst
    subst hEq
    rwa [evalForm_toForm]
  | i0 Γ Δ f =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem, SetRel.comp_empty,
      SetRel.empty_comp, Set.mem_empty_iff_false] at hst
  | tc Γ Δ b f _ _ ih1 ih2 =>
    intro s t hst
    rw [evalEnv_append, SetRel.mem_comp] at hst
    rcases hst with ⟨u, hsu, hut⟩
    by_cases hb : (u, u) ∈ evalTest M b
    · apply ih1 s t
      simp only [evalEnv_append, evalEnv_singleton, evalItem_ofTest, SetRel.mem_comp]
      exact ⟨u, ⟨u, hsu, hb⟩, hut⟩
    · apply ih2 s t
      simp only [evalEnv_append, evalEnv_singleton, evalItem_ofTest, SetRel.mem_comp]
      refine ⟨u, ⟨u, hsu, ?_⟩, hut⟩
      exact ⟨rfl, Or.inl hb⟩
  | cut Γ Δ g f _ _ ih1 ih2 =>
    intro s t hst
    rw [evalEnv_append, SetRel.mem_comp] at hst
    rcases hst with ⟨u, hsu, hut⟩
    have hg : (u, u) ∈ evalForm M g := ih1 s u hsu
    apply ih2 s t
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofForm, SetRel.mem_comp]
    exact ⟨u, ⟨u, hsu, hg⟩, hut⟩
  | rImp Γ p f _ ih =>
    intro s t hst
    rw [evalForm, mem_relImp]
    refine ⟨rfl, fun v htv ↦ ih s v ?_⟩
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, SetRel.mem_comp]
    exact ⟨t, hst, htv⟩
  | iImp Γ Δ p f g _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv, evalItem_ofForm, evalItem_ofProg, SetRel.comp_id,
      SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, ⟨v, hpf, hp⟩⟩, hΔ⟩
    rw [evalForm, mem_relImp] at hpf
    rcases hpf with ⟨huv, hpf'⟩
    subst huv
    have hf : (w, w) ∈ evalForm M f := hpf' w hp
    apply ih s t
    simp only [evalEnv_append, evalEnv, evalItem_ofForm, evalItem_ofProg, SetRel.comp_id,
      SetRel.mem_comp]
    exact ⟨w, ⟨u, hΓ, ⟨w, hp, hf⟩⟩, hΔ⟩
  | iSeq Γ Δ p q f _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, ⟨v, hp, hq⟩⟩, hΔ⟩
    apply ih s t
    simp only [evalEnv_append, evalEnv, evalItem_ofProg, SetRel.comp_id, SetRel.mem_comp]
    exact ⟨w, ⟨u, hΓ, ⟨v, hp, hq⟩⟩, hΔ⟩
  | eSeq Γ Δ p q f _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv, evalItem_ofProg, SetRel.comp_id, SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, ⟨v, hp, hq⟩⟩, hΔ⟩
    apply ih s t
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp]
    exact ⟨w, ⟨u, hΓ, ⟨v, hp, hq⟩⟩, hΔ⟩
  | iChoice Γ Δ p q f _ _ ih1 ih2 =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp,
      Set.mem_union] at hst
    rcases hst with ⟨w, ⟨u, hΓ, hp | hq⟩, hΔ⟩
    · apply ih1 s t
      simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, SetRel.mem_comp]
      exact ⟨w, ⟨u, hΓ, hp⟩, hΔ⟩
    · apply ih2 s t
      simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, SetRel.mem_comp]
      exact ⟨w, ⟨u, hΓ, hq⟩, hΔ⟩
  | eChoice1 Γ Δ p q f _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, hp⟩, hΔ⟩
    apply ih s t
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp,
      Set.mem_union]
    exact ⟨w, ⟨u, hΓ, Or.inl hp⟩, hΔ⟩
  | eChoice2 Γ Δ p q f _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, hq⟩, hΔ⟩
    apply ih s t
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp,
      Set.mem_union]
    exact ⟨w, ⟨u, hΓ, Or.inr hq⟩, hΔ⟩
  | iPlus g f p _ _ ihf ihg =>
    intro s t hst
    simp only [evalEnv, evalItem_ofForm, evalItem_ofProg, evalProg, SetRel.comp_id,
      SetRel.mem_comp, mem_relPlus] at hst
    rcases hst with ⟨u, hsu, hplus⟩
    have hEq : s = u := evalForm_subset_id M g hsu
    subst hEq
    induction hplus using Relation.TransGen.head_induction_on with
    | single hstep =>
      exact ihf _ _ <| by
        simp only [evalEnv, evalItem_ofForm, evalItem_ofProg, SetRel.comp_id, SetRel.mem_comp]
        exact ⟨_, hsu, hstep⟩
    | head hstep _ ih =>
      have hgnext : (_, _) ∈ evalForm M g := ihg _ _ <| by
        simp only [evalEnv, evalItem_ofForm, evalItem_ofProg, SetRel.comp_id, SetRel.mem_comp]
        exact ⟨_, hsu, hstep⟩
      exact ih hgnext
  | ePlus Γ Δ p f _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, hp⟩, hΔ⟩
    apply ih s t
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp,
      mem_relPlus]
    exact ⟨w, ⟨u, hΓ, Relation.TransGen.single hp⟩, hΔ⟩
  | ccPlus Γ Δ p f _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv, evalItem_ofProg, evalProg, SetRel.comp_id,
      SetRel.mem_comp, mem_relPlus] at hst
    rcases hst with ⟨w, ⟨u, hΓ, ⟨v, h1, h2⟩⟩, hΔ⟩
    apply ih s t
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofProg, evalProg, SetRel.mem_comp,
      mem_relPlus]
    exact ⟨w, ⟨u, hΓ, Relation.TransGen.trans h1 h2⟩, hΔ⟩
  | wf Γ Δ f g _ ih =>
    intro s t hst
    simp only [evalEnv_append, evalEnv_singleton, evalItem_ofForm, SetRel.mem_comp] at hst
    rcases hst with ⟨w, ⟨u, hΓ, hf⟩, hΔ⟩
    have hEq : u = w := evalForm_subset_id M f hf
    subst hEq
    exact ih s t (evalEnv_append M Γ Δ ▸ SetRel.mem_comp.mpr ⟨u, hΓ, hΔ⟩)
  | wp p Γ f _ ih =>
    intro s t hst
    simp only [evalEnv, evalItem_ofProg, SetRel.mem_comp] at hst
    rcases hst with ⟨u, _, hΓ⟩
    exact ih u t hΓ

/-! ### Derived proof rules in $\mathsf{S}$ -/

/-- Every `SItem` is either a program item or a formula item. -/
theorem SItem.eq_prog_or_form (x : SItem) :
    (∃ p : SProg, x = p.toItem) ∨ (∃ f : SForm, x = f.toItem) := by
  cases x with
  | progVar n => exact Or.inl ⟨.var n, rfl⟩
  | testVar n => exact Or.inr ⟨.testVar n, rfl⟩
  | zero => exact Or.inr ⟨.zero, rfl⟩
  | choice p q => exact Or.inl ⟨.choice p q, rfl⟩
  | seq p q => exact Or.inl ⟨.seq p q, rfl⟩
  | plus p => exact Or.inl ⟨.plus p, rfl⟩
  | imp p f => exact Or.inr ⟨.imp p f, rfl⟩

/-- Arbitrary left weakening: `Δ ⊢ f → Γ, Δ ⊢ f`. -/
theorem prov_weaken_left (Γ : SEnv) {Δ : SEnv} {f : SForm} (h : Provable Δ f) :
    Provable (Γ ++ Δ) f := by
  induction Γ with
  | nil => exact h
  | cons x xs ih =>
    rcases x.eq_prog_or_form with ⟨p, rfl⟩ | ⟨g, rfl⟩
    · exact Provable.wp p (xs ++ Δ) f ih
    · exact Provable.wf [] (xs ++ Δ) g f ih

/-- Reflexivity for arbitrary formulas: `f ⊢ f`. -/
theorem prov_refl (f : SForm) : Provable [f.toItem] f := by
  induction f with
  | testVar n => exact Provable.id (.var n)
  | zero => exact Provable.id .zero
  | imp p f ih =>
    apply Provable.rImp
    have h1 : Provable ([] ++ [p.toItem, f.toItem] ++ []) f :=
      Provable.wp p [f.toItem] f ih
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      Provable.iImp [] [] p f f h1

/-- Truth introduction: `Γ ⊢ 1`. -/
theorem prov_one (Γ : SEnv) : Provable Γ STest.one.toForm := by
  have h0 : Provable [SItem.zero] .zero := by
    simpa only [List.nil_append, List.append_nil] using Provable.i0 [] [] .zero
  have h1 : Provable [] STest.one.toForm :=
    Provable.rImp [] (.ofTest .zero) .zero h0
  simpa only [List.append_nil] using prov_weaken_left Γ h1

/-- Formula-to-formula cut: `Γ ⊢ g → g ⊢ f → Γ ⊢ f`. -/
theorem prov_cut_form {Γ : SEnv} {g f : SForm} (h1 : Provable Γ g) (h2 : Provable [g.toItem] f) :
    Provable Γ f := by
  have h2' : Provable (Γ ++ [g.toItem] ++ []) f := by
    simpa only [List.append_nil] using prov_weaken_left Γ h2
  simpa only [List.append_nil] using Provable.cut Γ [] g f h1 h2'

/-- Exchange of adjacent formulas: `Γ, f₂, f₁, Δ ⊢ g → Γ, f₁, f₂, Δ ⊢ g`. -/
theorem prov_exchange_form (Γ Δ : SEnv) (f₁ f₂ g : SForm)
    (h : Provable (Γ ++ [f₂.toItem, f₁.toItem] ++ Δ) g) :
    Provable (Γ ++ [f₁.toItem, f₂.toItem] ++ Δ) g := by
  have hleft : Provable (Γ ++ [f₁.toItem, f₂.toItem]) f₁ := by
    have h0 : Provable ([f₁.toItem, f₂.toItem]) f₁ := by
      simpa only [List.cons_append, List.nil_append, List.append_nil] using
        Provable.wf [f₁.toItem] [] f₂ f₁ (prov_refl f₁)
    exact prov_weaken_left Γ h0
  have hright : Provable (Γ ++ [f₁.toItem, f₂.toItem] ++ [f₁.toItem] ++ Δ) g := by
    have hw := Provable.wf Γ ([f₂.toItem, f₁.toItem] ++ Δ) f₁ g
      (by simpa only [List.append_assoc] using h)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
  exact Provable.cut (Γ ++ [f₁.toItem, f₂.toItem]) Δ f₁ g hleft hright

/-- Contraction of adjacent identical formulas: `Γ, f, f, Δ ⊢ g → Γ, f, Δ ⊢ g`. -/
theorem prov_contract_form (Γ Δ : SEnv) (f g : SForm)
    (h : Provable (Γ ++ [f.toItem, f.toItem] ++ Δ) g) :
    Provable (Γ ++ [f.toItem] ++ Δ) g := by
  have hleft : Provable (Γ ++ [f.toItem]) f := prov_weaken_left Γ (prov_refl f)
  have hright : Provable (Γ ++ [f.toItem] ++ [f.toItem] ++ Δ) g := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h
  exact Provable.cut (Γ ++ [f.toItem]) Δ f g hleft hright

/-- Replacement of a formula inside an environment using `f₁ ⊢ f₂`. -/
theorem prov_replace_form (Γ Δ : SEnv) {f₁ f₂ g : SForm}
    (hf : Provable [f₁.toItem] f₂)
    (h : Provable (Γ ++ [f₂.toItem] ++ Δ) g) :
    Provable (Γ ++ [f₁.toItem] ++ Δ) g := by
  have hleft : Provable (Γ ++ [f₁.toItem]) f₂ := prov_weaken_left Γ hf
  have hright : Provable (Γ ++ [f₁.toItem] ++ [f₂.toItem] ++ Δ) g := by
    have hw := Provable.wf Γ ([f₂.toItem] ++ Δ) f₁ g
      (by simpa only [List.append_assoc] using h)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hw
  exact Provable.cut (Γ ++ [f₁.toItem]) Δ f₂ g hleft hright

/-- Inversion of `(R⇒)` via `(cut)` and `(I⇒)`: `Γ ⊢ p ⇒ f → Γ, p ⊢ f`. -/
theorem prov_eImp {Γ : SEnv} {p : SProg} {f : SForm} (h : Provable Γ (.imp p f)) :
    Provable (Γ ++ [p.toItem]) f := by
  have hstep : Provable (Γ ++ [p.toItem, f.toItem] ++ []) f := by
    have h0 : Provable [f.toItem] f := prov_refl f
    have h1 := prov_weaken_left (Γ ++ [p.toItem]) h0
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using h1
  have himp : Provable (Γ ++ [(SForm.imp p f).toItem] ++ [p.toItem]) f := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      Provable.iImp Γ [] p f f hstep
  exact Provable.cut Γ [p.toItem] (.imp p f) f h himp

/-- Equivalent negated-program representation `q_f` of a formula `f`, such that `f ⊣⊢ q_f ⇒ 0`. -/
def SForm.toNegProg : SForm → SProg
  | .testVar n => .ofTest (.neg (.var n))
  | .zero => .ofTest .one
  | .imp p f => .seq p f.toNegProg

/-- `f ⊢ f.toNegProg ⇒ 0` in $\mathsf{S}$. -/
theorem prov_form_to_negProg (f : SForm) : Provable [f.toItem] (.imp f.toNegProg .zero) := by
  induction f with
  | testVar n =>
    apply Provable.rImp
    have h0 : Provable ([] ++ [(SProg.ofTest (.var n)).toItem, SForm.zero.toItem] ++ []) .zero := by
      simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
        Provable.i0 [(SProg.ofTest (.var n)).toItem] [] .zero
    have h1 : Provable ([] ++ [(STest.neg (.var n)).toForm.toItem, (SForm.testVar n).toItem] ++ [])
        .zero := by
      simpa only [List.nil_append, List.append_nil, STest.neg, STest.toForm_imp,
        STest.toForm_zero, SProg.toItem_ofTest, STest.toItem_var, SForm.toItem_testVar,
        SForm.toItem_imp] using Provable.iImp [] [] (.ofTest (.var n)) .zero .zero h0
    have h2 := prov_exchange_form [] [] (.testVar n) (STest.neg (.var n)).toForm .zero h1
    simpa only [List.nil_append, List.append_nil, List.cons_append, SForm.toNegProg,
      SProg.toItem_ofTest, SForm.toItem_toForm] using h2
  | zero =>
    apply Provable.rImp
    have h0 := Provable.i0 [] [(SProg.ofTest .one).toItem] .zero
    simpa only [List.nil_append, List.cons_append, SForm.toNegProg, SForm.toItem] using h0
  | imp p f ih =>
    apply Provable.rImp
    have h1 : Provable ([(SForm.imp p f).toItem] ++
        [p.toItem, f.toNegProg.toItem] ++ []) .zero := by
      have hcut : Provable ([] ++ [p.toItem, f.toItem] ++ [f.toNegProg.toItem]) .zero := by
        have hleft : Provable [p.toItem, f.toItem] (.imp f.toNegProg .zero) :=
          Provable.wp p [f.toItem] _ ih
        simpa only [List.nil_append, List.cons_append] using prov_eImp hleft
      have hi := Provable.iImp [] [f.toNegProg.toItem] p f .zero hcut
      simpa only [List.nil_append, List.cons_append, List.append_nil] using hi
    simpa only [List.append_nil, List.cons_append, SForm.toNegProg] using
      Provable.iSeq [(SForm.imp p f).toItem] [] p f.toNegProg .zero h1

/-- `f.toNegProg ⇒ 0 ⊢ f` in $\mathsf{S}$. -/
theorem prov_negProg_to_form (f : SForm) : Provable [(SForm.imp f.toNegProg .zero).toItem] f := by
  induction f with
  | testVar n =>
    have h1 : Provable ([(SForm.imp (.ofTest (.neg (.var n))) .zero).toItem] ++
        [(STest.var n).toItem] ++ []) (.testVar n) := by
      have hid : Provable [(STest.var n).toItem] (.testVar n) := Provable.id (.var n)
      simpa only [List.append_nil] using
        prov_weaken_left [(SForm.imp (.ofTest (.neg (.var n))) .zero).toItem] hid
    have h2 : Provable ([(SForm.imp (.ofTest (.neg (.var n))) .zero).toItem] ++
        [(STest.neg (.var n)).toItem] ++ []) (.testVar n) := by
      have h0 : Provable ([] ++ [(SProg.ofTest (.neg (.var n))).toItem, SForm.zero.toItem] ++ [])
          (.testVar n) := by
        simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
          Provable.i0 [(SProg.ofTest (.neg (.var n))).toItem] [] (.testVar n)
      simpa only [List.nil_append, List.append_nil, List.cons_append, SProg.toItem_ofTest] using
        Provable.iImp [] [] (.ofTest (.neg (.var n))) .zero (.testVar n) h0
    simpa only [List.append_nil, SForm.toNegProg] using
      Provable.tc [(SForm.imp (.ofTest (.neg (.var n))) .zero).toItem] []
        (.var n) (.testVar n) h1 h2
  | zero =>
    have h1 : Provable [(SForm.imp (.ofTest .one) .zero).toItem] STest.one.toForm :=
      prov_one _
    have h2 : Provable ([(SForm.imp (.ofTest .one) .zero).toItem] ++
        [STest.one.toForm.toItem] ++ []) .zero := by
      have h0 : Provable ([] ++ [(SProg.ofTest .one).toItem, SForm.zero.toItem] ++ []) .zero := by
        simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
          Provable.i0 [(SProg.ofTest .one).toItem] [] .zero
      simpa only [List.nil_append, List.append_nil, List.cons_append,
        SForm.toItem_toForm, SProg.toItem_ofTest] using
        Provable.iImp [] [] (.ofTest .one) .zero .zero h0
    simpa only [List.append_nil, SForm.toNegProg] using
      Provable.cut [(SForm.imp (.ofTest .one) .zero).toItem] [] STest.one.toForm .zero h1 h2
  | imp p f ih =>
    apply Provable.rImp
    apply prov_cut_form (g := .imp f.toNegProg .zero) _ ih
    apply Provable.rImp
    have hseq : Provable ([(SForm.imp (.seq p f.toNegProg) .zero).toItem] ++
        [(SProg.seq p f.toNegProg).toItem] ++ []) .zero := by
      have h0 : Provable ([] ++ [(SProg.seq p f.toNegProg).toItem, SForm.zero.toItem] ++ [])
          .zero := by
        simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
          Provable.i0 [(SProg.seq p f.toNegProg).toItem] [] .zero
      simpa only [List.nil_append, List.append_nil, List.cons_append] using
        Provable.iImp [] [] (.seq p f.toNegProg) .zero .zero h0
    have he := Provable.eSeq [(SForm.imp (.seq p f.toNegProg) .zero).toItem] []
      p f.toNegProg .zero hseq
    simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toNegProg] using he

/-- Semantic equivalence of `f` and `f.toNegProg ⇒ 0` in every model `M`. -/
theorem evalForm_negProg {W : Type u} (M : KozenTiurynModel W) (f : SForm) :
    evalForm M (.imp f.toNegProg .zero) = evalForm M f := by
  ext ⟨s, t⟩
  constructor
  · intro h
    have hEq : s = t := evalForm_subset_id M _ h
    subst hEq
    have : Nonempty W := ⟨s⟩
    have hval := soundness.{u} (prov_negProg_to_form f) W M s s
    exact hval (by simpa only [evalEnv_singleton, evalItem_ofForm] using h)
  · intro h
    have hEq : s = t := evalForm_subset_id M f h
    subst hEq
    have : Nonempty W := ⟨s⟩
    have hval := soundness.{u} (prov_form_to_negProg f) W M s s
    exact hval (by simpa only [evalEnv_singleton, evalItem_ofForm] using h)

/-- Merging two negated-program formulas via choice:
`(r₁ ⇒ 0), (r₂ ⇒ 0) ⊢ (r₁ ⊕ r₂) ⇒ 0`. -/
theorem prov_merge_negProg (r₁ r₂ : SProg) :
    Provable [(SForm.imp r₁ .zero).toItem, (SForm.imp r₂ .zero).toItem]
      (.imp (.choice r₁ r₂) .zero) := by
  apply Provable.rImp
  have h1 : Provable ([(SForm.imp r₁ .zero).toItem, (SForm.imp r₂ .zero).toItem] ++
      [r₁.toItem] ++ []) .zero := by
    have ha : Provable [(SForm.imp r₁ .zero).toItem, r₁.toItem] .zero := by
      have h0 : Provable ([] ++ [r₁.toItem, SForm.zero.toItem] ++ []) .zero := by
        simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
          Provable.i0 [r₁.toItem] [] .zero
      simpa only [List.nil_append, List.append_nil] using
        Provable.iImp [] [] r₁ .zero .zero h0
    have hb : Provable ([] ++ [(SForm.imp r₂ .zero).toItem, (SForm.imp r₁ .zero).toItem] ++
        [r₁.toItem]) .zero := by
      simpa only [List.nil_append, List.cons_append] using
        Provable.wf [] [(SForm.imp r₁ .zero).toItem, r₁.toItem] (.imp r₂ .zero) .zero ha
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      prov_exchange_form [] [r₁.toItem] (.imp r₁ .zero) (.imp r₂ .zero) .zero hb
  have h2 : Provable ([(SForm.imp r₁ .zero).toItem, (SForm.imp r₂ .zero).toItem] ++
      [r₂.toItem] ++ []) .zero := by
    have ha : Provable [(SForm.imp r₂ .zero).toItem, r₂.toItem] .zero := by
      have h0 : Provable ([] ++ [r₂.toItem, SForm.zero.toItem] ++ []) .zero := by
        simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
          Provable.i0 [r₂.toItem] [] .zero
      simpa only [List.nil_append, List.append_nil] using
        Provable.iImp [] [] r₂ .zero .zero h0
    simpa only [List.cons_append, List.nil_append, List.append_nil] using
      Provable.wf [] [(SForm.imp r₂ .zero).toItem, r₂.toItem] (.imp r₁ .zero) .zero ha
  simpa only [List.append_nil, List.cons_append] using
    Provable.iChoice [(SForm.imp r₁ .zero).toItem, (SForm.imp r₂ .zero).toItem] []
      r₁ r₂ .zero h1 h2

/-- Left projection of `(r₁ ⊕ r₂) ⇒ 0`: `(r₁ ⊕ r₂) ⇒ 0 ⊢ r₁ ⇒ 0`. -/
theorem prov_unmerge_negProg_left (r₁ r₂ : SProg) :
    Provable [(SForm.imp (.choice r₁ r₂) .zero).toItem] (.imp r₁ .zero) := by
  apply Provable.rImp
  have h0 : Provable ([(SForm.imp (.choice r₁ r₂) .zero).toItem] ++
      [(SProg.choice r₁ r₂).toItem] ++ []) .zero := by
    have hi0 : Provable ([] ++ [(SProg.choice r₁ r₂).toItem, SForm.zero.toItem] ++ []) .zero := by
      simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
        Provable.i0 [(SProg.choice r₁ r₂).toItem] [] .zero
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      Provable.iImp [] [] (.choice r₁ r₂) .zero .zero hi0
  simpa only [List.append_nil, List.cons_append] using
    Provable.eChoice1 [(SForm.imp (.choice r₁ r₂) .zero).toItem] [] r₁ r₂ .zero h0

/-- Right projection of `(r₁ ⊕ r₂) ⇒ 0`: `(r₁ ⊕ r₂) ⇒ 0 ⊢ r₂ ⇒ 0`. -/
theorem prov_unmerge_negProg_right (r₁ r₂ : SProg) :
    Provable [(SForm.imp (.choice r₁ r₂) .zero).toItem] (.imp r₂ .zero) := by
  apply Provable.rImp
  have h0 : Provable ([(SForm.imp (.choice r₁ r₂) .zero).toItem] ++
      [(SProg.choice r₁ r₂).toItem] ++ []) .zero := by
    have hi0 : Provable ([] ++ [(SProg.choice r₁ r₂).toItem, SForm.zero.toItem] ++ []) .zero := by
      simpa only [List.cons_append, List.nil_append, List.append_nil, SForm.toItem] using
        Provable.i0 [(SProg.choice r₁ r₂).toItem] [] .zero
    simpa only [List.nil_append, List.append_nil, List.cons_append] using
      Provable.iImp [] [] (.choice r₁ r₂) .zero .zero hi0
  simpa only [List.append_nil, List.cons_append] using
    Provable.eChoice2 [(SForm.imp (.choice r₁ r₂) .zero).toItem] [] r₁ r₂ .zero h0

/-! ### Induced Left-Handed KAT on programs (`SProgQuot`) -/

/-- The right-context program preorder induced by $\mathsf{S}$:
`p ⊑ q` iff for all `Γ` and `f`, `Γ, q ⊢ f` implies `Γ, p ⊢ f`. -/
@[expose] def ProgLe (p q : SProg) : Prop :=
  ∀ (Γ : SEnv) (f : SForm), Provable (Γ ++ [q.toItem]) f → Provable (Γ ++ [p.toItem]) f

/-- Program equivalence `p ≈ q` in $\mathsf{S}$. -/
def ProgEquiv (p q : SProg) : Prop :=
  ProgLe p q ∧ ProgLe q p

/-- Reflexivity of `ProgLe`. -/
theorem progLe_refl (p : SProg) : ProgLe p p := fun _ _ h ↦ h

/-- Transitivity of `ProgLe`. -/
theorem progLe_trans {p q r : SProg} (h1 : ProgLe p q) (h2 : ProgLe q r) : ProgLe p r :=
  fun Γ f h ↦ h1 Γ f (h2 Γ f h)

/-- Bottom law `0 ⊑ p`. -/
theorem progLe_zero (p : SProg) : ProgLe (.ofTest .zero) p := fun Γ f _ ↦ by
  simpa only [List.append_nil, SProg.toItem_ofTest, STest.toItem_zero] using Provable.i0 Γ [] f

/-- Left injection `p ⊑ p ⊕ q`. -/
theorem progLe_choice_left (p q : SProg) : ProgLe p (.choice p q) := fun Γ f h ↦ by
  simpa only [List.append_nil] using
    Provable.eChoice1 Γ [] p q f (by simpa only [List.append_nil] using h)

/-- Right injection `q ⊑ p ⊕ q`. -/
theorem progLe_choice_right (p q : SProg) : ProgLe q (.choice p q) := fun Γ f h ↦ by
  simpa only [List.append_nil] using
    Provable.eChoice2 Γ [] p q f (by simpa only [List.append_nil] using h)

/-- Least upper bound rule `p ⊑ r ∧ q ⊑ r → p ⊕ q ⊑ r`. -/
theorem progLe_choice {p q r : SProg} (hp : ProgLe p r) (hq : ProgLe q r) :
    ProgLe (.choice p q) r := fun Γ f h ↦ by
  simpa only [List.append_nil] using
    Provable.iChoice Γ [] p q f
      (by simpa only [List.append_nil] using hp Γ f h)
      (by simpa only [List.append_nil] using hq Γ f h)

/-- Monotonicity of sequential composition in `ProgLe`. -/
theorem progLe_seq_mono {p₁ p₂ q₁ q₂ : SProg} (hp : ProgLe p₁ p₂) (hq : ProgLe q₁ q₂) :
    ProgLe (.seq p₁ q₁) (.seq p₂ q₂) := fun Γ f h ↦ by
  have h1 : Provable (Γ ++ [p₂.toItem, q₂.toItem]) f := by
    simpa only [List.append_nil] using
      Provable.eSeq Γ [] p₂ q₂ f (by simpa only [List.append_nil] using h)
  have h2 : Provable (Γ ++ [p₂.toItem] ++ [q₁.toItem]) f :=
    hq (Γ ++ [p₂.toItem]) f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1)
  have h3 : Provable (Γ ++ [p₂.toItem]) (.imp q₁ f) := Provable.rImp _ q₁ f h2
  have h4 : Provable (Γ ++ [p₁.toItem]) (.imp q₁ f) := hp Γ (.imp q₁ f) h3
  have h5 : Provable (Γ ++ [p₁.toItem, q₁.toItem] ++ []) f := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      prov_eImp h4
  simpa only [List.append_nil] using Provable.iSeq Γ [] p₁ q₁ f h5

/-- Left-to-right associativity of sequential composition. -/
theorem progLe_seq_assoc_left (p q r : SProg) :
    ProgLe (.seq (.seq p q) r) (.seq p (.seq q r)) := fun Γ f h ↦ by
  have h1 : Provable (Γ ++ [p.toItem, (SProg.seq q r).toItem]) f := by
    simpa only [List.append_nil] using
      Provable.eSeq Γ [] p (.seq q r) f (by simpa only [List.append_nil] using h)
  have h2 : Provable ((Γ ++ [p.toItem]) ++ [q.toItem, r.toItem] ++ []) f :=
    Provable.eSeq (Γ ++ [p.toItem]) [] q r f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] using h1)
  have h3 : Provable (Γ ++ [(SProg.seq p q).toItem] ++ [r.toItem]) f :=
    Provable.iSeq Γ [r.toItem] p q f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] using h2)
  simpa only [List.append_nil] using
    Provable.iSeq Γ [] (.seq p q) r f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] using h3)

/-- Right-to-left associativity of sequential composition. -/
theorem progLe_seq_assoc_right (p q r : SProg) :
    ProgLe (.seq p (.seq q r)) (.seq (.seq p q) r) := fun Γ f h ↦ by
  have h1 : Provable (Γ ++ [(SProg.seq p q).toItem, r.toItem]) f := by
    simpa only [List.append_nil] using
      Provable.eSeq Γ [] (.seq p q) r f (by simpa only [List.append_nil] using h)
  have h2 : Provable (Γ ++ [p.toItem, q.toItem] ++ [r.toItem]) f :=
    Provable.eSeq Γ [r.toItem] p q f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h1)
  have h3 : Provable ((Γ ++ [p.toItem]) ++ [(SProg.seq q r).toItem] ++ []) f :=
    Provable.iSeq (Γ ++ [p.toItem]) [] q r f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] using h2)
  simpa only [List.append_nil] using
    Provable.iSeq Γ [] p (.seq q r) f
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] using h3)

/-- Every test is below `1`. -/
theorem progLe_test_le_one (b : STest) : ProgLe (.ofTest b) (.ofTest .one) := fun Γ f h ↦ by
  have h0 : Provable (Γ ++ []) f :=
    Provable.cut Γ [] STest.one.toForm f (prov_one Γ)
      (by simpa only [List.append_nil, SForm.toItem_toForm, SProg.toItem_ofTest] using h)
  have h1 := Provable.wf Γ [] b.toForm f h0
  simpa only [List.append_nil, SForm.toItem_toForm, SProg.toItem_ofTest] using h1

/-- Left identity `1 ⊗ p ≈ p`. -/
theorem progLe_one_seq (p : SProg) : ProgEquiv (.seq (.ofTest .one) p) p := by
  constructor
  · intro Γ f h
    have h1 := Provable.wf Γ [p.toItem] STest.one.toForm f h
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] (.ofTest .one) p f
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SForm.toItem_toForm, SProg.toItem_ofTest] using h1)
  · intro Γ f h
    have h1 : Provable (Γ ++ [STest.one.toForm.toItem] ++ [p.toItem]) f := by
      have he := Provable.eSeq Γ [] (.ofTest .one) p f (by simpa only [List.append_nil] using h)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        SForm.toItem_toForm, SProg.toItem_ofTest] using he
    exact Provable.cut Γ [p.toItem] STest.one.toForm f (prov_one Γ) h1

/-- Right identity `p ⊗ 1 ≈ p`. -/
theorem progLe_seq_one (p : SProg) : ProgEquiv (.seq p (.ofTest .one)) p := by
  constructor
  · intro Γ f h
    have h1 := Provable.wf (Γ ++ [p.toItem]) [] STest.one.toForm f
      (by simpa only [List.append_nil] using h)
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] p (.ofTest .one) f
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SForm.toItem_toForm, SProg.toItem_ofTest] using h1)
  · intro Γ f h
    have h1 : Provable ((Γ ++ [p.toItem]) ++ [STest.one.toForm.toItem] ++ []) f := by
      have he := Provable.eSeq Γ [] p (.ofTest .one) f (by simpa only [List.append_nil] using h)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        SForm.toItem_toForm, SProg.toItem_ofTest] using he
    simpa only [List.append_nil] using
      Provable.cut (Γ ++ [p.toItem]) [] STest.one.toForm f (prov_one _) h1

/-- Left annihilation `0 ⊗ p ≈ 0`. -/
theorem progLe_zero_seq (p : SProg) : ProgEquiv (.seq (.ofTest .zero) p) (.ofTest .zero) := by
  constructor
  · intro Γ f _
    have h0 : Provable (Γ ++ [SItem.zero] ++ [p.toItem]) f := Provable.i0 Γ [p.toItem] f
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] (.ofTest .zero) p f
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SProg.toItem_ofTest, STest.toItem_zero] using h0)
  · exact progLe_zero _

/-- Right annihilation `p ⊗ 0 ≈ 0`. -/
theorem progLe_seq_zero (p : SProg) : ProgEquiv (.seq p (.ofTest .zero)) (.ofTest .zero) := by
  constructor
  · intro Γ f _
    have h0 : Provable ((Γ ++ [p.toItem]) ++ [SItem.zero] ++ []) f :=
      Provable.i0 (Γ ++ [p.toItem]) [] f
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] p (.ofTest .zero) f
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SProg.toItem_ofTest, STest.toItem_zero] using h0)
  · exact progLe_zero _

/-- Left distributivity `p ⊗ (q ⊕ r) ≈ (p ⊗ q) ⊕ (p ⊗ r)`. -/
theorem progLe_left_distrib (p q r : SProg) :
    ProgEquiv (.seq p (.choice q r)) (.choice (.seq p q) (.seq p r)) := by
  constructor
  · intro Γ f h
    have hq : Provable (Γ ++ [p.toItem] ++ [q.toItem] ++ []) f := by
      have h1 := Provable.eChoice1 Γ [] (.seq p q) (.seq p r) f
        (by simpa only [List.append_nil] using h)
      have h2 := Provable.eSeq Γ [] p q f h1
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using h2
    have hr : Provable (Γ ++ [p.toItem] ++ [r.toItem] ++ []) f := by
      have h1 := Provable.eChoice2 Γ [] (.seq p q) (.seq p r) f
        (by simpa only [List.append_nil] using h)
      have h2 := Provable.eSeq Γ [] p r f h1
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using h2
    have hqr := Provable.iChoice (Γ ++ [p.toItem]) [] q r f hq hr
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] p (.choice q r) f
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
          List.append_nil] using hqr)
  · exact progLe_choice (progLe_seq_mono (progLe_refl p) (progLe_choice_left q r))
      (progLe_seq_mono (progLe_refl p) (progLe_choice_right q r))

/-- Right distributivity `(p ⊕ q) ⊗ r ≈ (p ⊗ r) ⊕ (q ⊗ r)`. -/
theorem progLe_right_distrib (p q r : SProg) :
    ProgEquiv (.seq (.choice p q) r) (.choice (.seq p r) (.seq q r)) := by
  constructor
  · intro Γ f h
    have hp : Provable (Γ ++ [p.toItem] ++ [r.toItem]) f := by
      have h1 := Provable.eChoice1 Γ [] (.seq p r) (.seq q r) f
        (by simpa only [List.append_nil] using h)
      have h2 := Provable.eSeq Γ [] p r f h1
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using h2
    have hq : Provable (Γ ++ [q.toItem] ++ [r.toItem]) f := by
      have h1 := Provable.eChoice2 Γ [] (.seq p r) (.seq q r) f
        (by simpa only [List.append_nil] using h)
      have h2 := Provable.eSeq Γ [] q r f h1
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using h2
    have hpq := Provable.iChoice Γ [r.toItem] p q f hp hq
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] (.choice p q) r f
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
          List.append_nil] using hpq)
  · exact progLe_choice (progLe_seq_mono (progLe_choice_left p q) (progLe_refl r))
      (progLe_seq_mono (progLe_choice_right p q) (progLe_refl r))

/-- Embedding `p ⊑ p⁺`. -/
theorem progLe_le_plus (p : SProg) : ProgLe p (.plus p) := fun Γ f h ↦ by
  simpa only [List.append_nil] using
    Provable.ePlus Γ [] p f (by simpa only [List.append_nil] using h)

/-- Transitivity `p⁺ ⊗ p⁺ ⊑ p⁺`. -/
theorem progLe_plus_seq_plus (p : SProg) : ProgLe (.seq (.plus p) (.plus p)) (.plus p) :=
  fun Γ f h ↦ by
  have h1 := Provable.ccPlus Γ [] p f (by simpa only [List.append_nil] using h)
  simpa only [List.append_nil] using Provable.iSeq Γ [] (.plus p) (.plus p) f h1

/-- Star reflexivity `1 ⊑ p∗`. -/
theorem progLe_one_le_star (p : SProg) : ProgLe (.ofTest .one) p.star :=
  progLe_choice_left (.ofTest .one) (.plus p)

/-- Star unfolding `p ⊗ p∗ ⊑ p∗`. -/
theorem progLe_seq_star_le_star (p : SProg) : ProgLe (.seq p p.star) p.star := by
  refine progLe_trans (progLe_left_distrib p (.ofTest .one) (.plus p)).1 ?_
  apply progLe_choice
  · exact progLe_trans (progLe_seq_one p).1
      (progLe_trans (progLe_le_plus p) (progLe_choice_right (.ofTest .one) (.plus p)))
  · exact progLe_trans (progLe_seq_mono (progLe_le_plus p) (progLe_refl (.plus p)))
      (progLe_trans (progLe_plus_seq_plus p) (progLe_choice_right (.ofTest .one) (.plus p)))

/-- Left star induction `p ⊗ q ⊑ q → p∗ ⊗ q ⊑ q`. -/
theorem progLe_star_seq_le_self {p q : SProg} (h : ProgLe (.seq p q) q) :
    ProgLe (.seq p.star q) q := by
  refine progLe_trans (progLe_right_distrib (.ofTest .one) (.plus p) q).1 ?_
  apply progLe_choice
  · exact (progLe_one_seq q).1
  · intro Γ f hΓqf
    have hΓ : Provable Γ (.imp q f) := Provable.rImp Γ q f hΓqf
    let g : SForm := .imp q f
    have hgp : Provable [g.toItem, p.toItem] g := by
      apply Provable.rImp
      have h1 : Provable ([g.toItem] ++ [q.toItem]) f := by
        simpa only [List.nil_append] using prov_eImp (prov_refl g)
      have h2 : Provable ([g.toItem] ++ [(SProg.seq p q).toItem]) f := h [g.toItem] f h1
      have h3 := Provable.eSeq [g.toItem] [] p q f (by simpa only [List.append_nil] using h2)
      simpa only [List.cons_append, List.nil_append, List.append_nil] using h3
    have hgplus : Provable [g.toItem, (SProg.plus p).toItem] g :=
      Provable.iPlus g g p hgp hgp
    have hΓgplus : Provable (Γ ++ [g.toItem] ++ [(SProg.plus p).toItem]) g := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        prov_weaken_left Γ hgplus
    have hΓplus : Provable (Γ ++ [(SProg.plus p).toItem]) g :=
      Provable.cut Γ [(SProg.plus p).toItem] g g hΓ hΓgplus
    have hΓplusq : Provable (Γ ++ [(SProg.plus p).toItem, q.toItem] ++ []) f := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
        prov_eImp hΓplus
    simpa only [List.append_nil] using Provable.iSeq Γ [] (.plus p) q f hΓplusq

/-- Monotonicity of Kleene star in `ProgLe`. -/
theorem progLe_star_mono {p q : SProg} (h : ProgLe p q) : ProgLe p.star q.star := by
  have hstep : ProgLe (.seq p q.star) q.star :=
    progLe_trans (progLe_seq_mono h (progLe_refl q.star)) (progLe_seq_star_le_star q)
  have h1 : ProgLe (.seq p.star (.ofTest .one)) (.seq p.star q.star) :=
    progLe_seq_mono (progLe_refl p.star) (progLe_one_le_star q)
  exact progLe_trans (progLe_seq_one p.star).2
    (progLe_trans h1 (progLe_star_seq_le_self hstep))

/-- Equivalence `p⁺ ≈ p ⊗ p∗`. -/
theorem progEquiv_plus_eq_seq_star (p : SProg) : ProgEquiv (.plus p) (.seq p p.star) := by
  constructor
  · intro Γ f h
    have hΓ : Provable Γ (.imp (.seq p p.star) f) := Provable.rImp Γ _ f h
    let g' : SForm := .imp (.seq p p.star) f
    have h_p_le : ProgLe p (.seq p p.star) :=
      progLe_trans (progLe_seq_one p).2
        (progLe_seq_mono (progLe_refl p) (progLe_one_le_star p))
    have h_pp_le : ProgLe (.seq p (.seq p p.star)) (.seq p p.star) :=
      progLe_seq_mono (progLe_refl p) (progLe_seq_star_le_star p)
    have hg'p_f : Provable [g'.toItem, p.toItem] f :=
      h_p_le [g'.toItem] f (prov_eImp (prov_refl g'))
    have hg'p_g' : Provable [g'.toItem, p.toItem] g' := by
      apply Provable.rImp
      have h1' := h_pp_le [g'.toItem] f (prov_eImp (prov_refl g'))
      have h2' := Provable.eSeq [g'.toItem] [] p (.seq p p.star) f
        (by simpa only [List.append_nil] using h1')
      simpa only [List.cons_append, List.nil_append, List.append_nil] using h2'
    have hg'plus : Provable [g'.toItem, (SProg.plus p).toItem] f :=
      Provable.iPlus g' f p hg'p_f hg'p_g'
    exact Provable.cut Γ [(SProg.plus p).toItem] g' f hΓ
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        prov_weaken_left Γ hg'plus)
  · refine progLe_trans (progLe_left_distrib p (.ofTest .one) (.plus p)).1 ?_
    apply progLe_choice
    · exact progLe_trans (progLe_seq_one p).1 (progLe_le_plus p)
    · exact progLe_trans (progLe_seq_mono (progLe_le_plus p) (progLe_refl (.plus p)))
        (progLe_plus_seq_plus p)

/-! ### Boolean test laws in `ProgLe` -/

/-- Idempotence of tests under sequential composition: `b ⊗ b ≈ b`. -/
theorem progLe_test_mul_idem (b : STest) :
    ProgEquiv (.seq (.ofTest b) (.ofTest b)) (.ofTest b) := by
  constructor
  · exact progLe_trans (progLe_seq_mono (progLe_refl (.ofTest b)) (progLe_test_le_one b))
      (progLe_seq_one (.ofTest b)).1
  · intro Γ f h
    have h1 := Provable.eSeq Γ [] (.ofTest b) (.ofTest b) f
      (by simpa only [List.append_nil] using h)
    have h2 : Provable (Γ ++ [b.toForm.toItem, b.toForm.toItem] ++ []) f := by
      simpa only [SForm.toItem_toForm, SProg.toItem_ofTest] using h1
    have h3 := prov_contract_form Γ [] b.toForm f h2
    simpa only [List.append_nil, SForm.toItem_toForm, SProg.toItem_ofTest] using h3

/-- Commutativity of tests under sequential composition: `b ⊗ c ⊑ c ⊗ b`. -/
theorem progLe_test_mul_comm (b c : STest) :
    ProgLe (.seq (.ofTest b) (.ofTest c)) (.seq (.ofTest c) (.ofTest b)) := fun Γ f h ↦ by
  have h1 := Provable.eSeq Γ [] (.ofTest c) (.ofTest b) f
    (by simpa only [List.append_nil] using h)
  have h2 : Provable (Γ ++ [c.toForm.toItem, b.toForm.toItem] ++ []) f := by
    simpa only [SForm.toItem_toForm, SProg.toItem_ofTest] using h1
  have h3 := prov_exchange_form Γ [] b.toForm c.toForm f h2
  have h4 : Provable (Γ ++ [(SProg.ofTest b).toItem, (SProg.ofTest c).toItem] ++ []) f := by
    simpa only [SForm.toItem_toForm, SProg.toItem_ofTest] using h3
  simpa only [List.append_nil] using Provable.iSeq Γ [] (.ofTest b) (.ofTest c) f h4

/-- Law of excluded middle for tests: `b ⊕ b̄ ≈ 1`. -/
theorem progLe_test_add_neg (b : STest) :
    ProgEquiv (.choice (.ofTest b) (.ofTest b.neg)) (.ofTest .one) := by
  constructor
  · exact progLe_choice (progLe_test_le_one b) (progLe_test_le_one b.neg)
  · intro Γ f h
    have hb : Provable (Γ ++ [b.toItem] ++ []) f :=
      Provable.eChoice1 Γ [] (.ofTest b) (.ofTest b.neg) f
        (by simpa only [List.append_nil] using h)
    have hnb : Provable (Γ ++ [b.neg.toItem] ++ []) f :=
      Provable.eChoice2 Γ [] (.ofTest b) (.ofTest b.neg) f
        (by simpa only [List.append_nil] using h)
    have hΓ : Provable (Γ ++ []) f := Provable.tc Γ [] b f hb hnb
    have hw := Provable.wf Γ [] STest.one.toForm f hΓ
    simpa only [List.append_nil, SForm.toItem_toForm, SProg.toItem_ofTest] using hw

/-- Contradiction law for tests: `b ⊗ b̄ ≈ 0`. -/
theorem progLe_test_mul_neg (b : STest) :
    ProgEquiv (.seq (.ofTest b) (.ofTest b.neg)) (.ofTest .zero) := by
  constructor
  · intro Γ f _
    have h0 : Provable (Γ ++ [(SProg.ofTest b).toItem, SForm.zero.toItem] ++ []) f := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        SForm.toItem] using Provable.i0 (Γ ++ [(SProg.ofTest b).toItem]) [] f
    have h1 : Provable (Γ ++ [b.neg.toForm.toItem, b.toForm.toItem] ++ []) f := by
      simpa only [SForm.toItem_toForm, STest.neg, STest.toItem_imp, STest.toForm_zero,
        SProg.toItem_ofTest, SForm.toItem_imp] using Provable.iImp Γ [] (.ofTest b) .zero f h0
    have h2 := prov_exchange_form Γ [] b.toForm b.neg.toForm f h1
    simpa only [List.append_nil] using
      Provable.iSeq Γ [] (.ofTest b) (.ofTest b.neg) f
        (by simpa only [SForm.toItem_toForm, SProg.toItem_ofTest] using h2)
  · exact progLe_zero _

/-- Classical implication expansion for tests: `(b ⇒ c) ≈ b̄ ⊕ c`. -/
theorem progLe_test_imp (b c : STest) :
    ProgEquiv (.ofTest (.imp b c)) (.choice (.ofTest b.neg) (.ofTest c)) := by
  constructor
  · intro Γ f h
    have hnb : Provable (Γ ++ [(SProg.ofTest (.imp b c)).toItem] ++ [b.neg.toItem] ++ []) f := by
      have h1 : Provable (Γ ++ [b.neg.toItem] ++ []) f :=
        Provable.eChoice1 Γ [] (.ofTest b.neg) (.ofTest c) f
          (by simpa only [List.append_nil] using h)
      have h2 := Provable.wf Γ [b.neg.toItem] (STest.imp b c).toForm f
        (by simpa only [List.append_nil] using h1)
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        SForm.toItem_toForm, SProg.toItem_ofTest] using h2
    have hb : Provable (Γ ++ [(SProg.ofTest (.imp b c)).toItem] ++ [b.toItem] ++ []) f := by
      have hc : Provable (Γ ++ [c.toItem] ++ []) f :=
        Provable.eChoice2 Γ [] (.ofTest b.neg) (.ofTest c) f
          (by simpa only [List.append_nil] using h)
      have hbc : Provable (Γ ++ [(SProg.ofTest b).toItem, c.toForm.toItem] ++ []) f := by
        have hw := Provable.wf Γ [c.toItem] b.toForm f (by simpa only [List.append_nil] using hc)
        simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SForm.toItem_toForm, SProg.toItem_ofTest] using hw
      have hi := Provable.iImp Γ [] (.ofTest b) c.toForm f hbc
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
        SForm.toItem_toForm, SProg.toItem_ofTest, STest.toItem_imp, SForm.toItem_imp] using hi
    simpa only [List.append_nil] using
      Provable.tc (Γ ++ [(SProg.ofTest (.imp b c)).toItem]) [] b f hb hnb
  · apply progLe_choice
    · intro Γ f h
      have h1 : Provable (Γ ++ [b.neg.toItem]) (.imp (.ofTest b) c.toForm) := by
        apply Provable.rImp
        have hbn : Provable (Γ ++ [(SProg.seq (.ofTest b.neg) (.ofTest b)).toItem]) .zero :=
          (progLe_test_mul_comm b.neg b) Γ .zero <|
            (progLe_test_mul_neg b).1 Γ .zero (by
              simpa only [List.append_nil, SProg.toItem_ofTest, STest.toItem_zero] using
                Provable.i0 Γ [] .zero)
        have h0 : Provable (Γ ++ [b.neg.toItem, b.toItem]) .zero := by
          simpa only [List.append_nil, SProg.toItem_ofTest] using
            Provable.eSeq Γ [] (.ofTest b.neg) (.ofTest b) .zero
              (by simpa only [List.append_nil] using hbn)
        have hz : Provable [SItem.zero] c.toForm := by
          simpa only [List.nil_append, List.append_nil] using Provable.i0 [] [] c.toForm
        have h0' : Provable (Γ ++ [b.neg.toItem, b.toItem]) c.toForm := prov_cut_form h0 hz
        simpa only [List.append_assoc, List.cons_append, List.nil_append,
          SProg.toItem_ofTest] using h0'
      have h2 : Provable (Γ ++ [b.neg.toItem] ++
          [(SForm.imp (.ofTest b) c.toForm).toItem] ++ []) f := by
        have hw := Provable.wf Γ [(STest.imp b c).toItem] b.neg.toForm f h
        simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SForm.toItem_toForm, SProg.toItem_ofTest, STest.toItem_imp, SForm.toItem_imp] using hw
      simpa only [List.append_nil, SProg.toItem_ofTest] using
        Provable.cut (Γ ++ [b.neg.toItem]) [] (.imp (.ofTest b) c.toForm) f h1 h2
    · intro Γ f h
      have h1 : Provable (Γ ++ [c.toItem]) (.imp (.ofTest b) c.toForm) := by
        apply Provable.rImp
        have hc : Provable [c.toItem] c.toForm := Provable.id c
        have hcw := Provable.wf [c.toItem] [] b.toForm c.toForm
          (by simpa only [List.append_nil] using hc)
        simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SForm.toItem_toForm, SProg.toItem_ofTest] using prov_weaken_left Γ hcw
      have h2 : Provable (Γ ++ [c.toItem] ++
          [(SForm.imp (.ofTest b) c.toForm).toItem] ++ []) f := by
        have hw := Provable.wf Γ [(STest.imp b c).toItem] c.toForm f h
        simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
          SForm.toItem_toForm, SProg.toItem_ofTest, STest.toItem_imp, SForm.toItem_imp] using hw
      simpa only [List.append_nil, SProg.toItem_ofTest] using
        Provable.cut (Γ ++ [c.toItem]) [] (.imp (.ofTest b) c.toForm) f h1 h2

/-! ### Quotient `SProgQuot` as a `LeftHandedKA` -/

/-- Setoid on `SProg` induced by `ProgEquiv`. -/
@[instance_reducible]
def progSetoid : Setoid SProg where
  r := ProgEquiv
  iseqv :=
    { refl := fun p ↦ ⟨progLe_refl p, progLe_refl p⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h1 h2 ↦ ⟨progLe_trans h1.1 h2.1, progLe_trans h2.2 h1.2⟩ }

/-- Programs modulo `ProgEquiv`: the left-handed KAT induced by $\mathsf{S}$ (`main.tex:90`). -/
def SProgQuot : Type := Quotient progSetoid

namespace SProgQuot

/-- Quotient projection `SProg → SProgQuot`. -/
def mk (p : SProg) : SProgQuot := Quotient.mk progSetoid p

/-- Quotient soundness for `SProgQuot`. -/
theorem sound {p q : SProg} (h : ProgEquiv p q) : mk p = mk q := by exact Quotient.sound h

/-- Quotient exactness for `SProgQuot`. -/
theorem exact {p q : SProg} (h : mk p = mk q) : ProgEquiv p q := by exact Quotient.exact h

/-- Addition (choice) on `SProgQuot`. -/
def add (a b : SProgQuot) : SProgQuot :=
  Quotient.liftOn₂ a b (fun p q ↦ mk (.choice p q)) fun _ _ _ _ h1 h2 ↦
    sound ⟨progLe_choice (progLe_trans h1.1 (progLe_choice_left _ _))
            (progLe_trans h2.1 (progLe_choice_right _ _)),
           progLe_choice (progLe_trans h1.2 (progLe_choice_left _ _))
            (progLe_trans h2.2 (progLe_choice_right _ _))⟩

/-- Multiplication (sequential composition) on `SProgQuot`. -/
def mul (a b : SProgQuot) : SProgQuot :=
  Quotient.liftOn₂ a b (fun p q ↦ mk (.seq p q)) fun _ _ _ _ h1 h2 ↦
    sound ⟨progLe_seq_mono h1.1 h2.1, progLe_seq_mono h1.2 h2.2⟩

/-- Kleene star on `SProgQuot`. -/
def kstar (a : SProgQuot) : SProgQuot :=
  Quotient.liftOn a (fun p ↦ mk p.star) fun _ _ h ↦
    sound ⟨progLe_star_mono h.1, progLe_star_mono h.2⟩

instance : Zero SProgQuot := ⟨mk (.ofTest .zero)⟩
instance : One SProgQuot := ⟨mk (.ofTest .one)⟩
instance : Add SProgQuot := ⟨add⟩
instance : Mul SProgQuot := ⟨mul⟩
instance : KStar SProgQuot := ⟨kstar⟩

/-- Projection sends falsum to `0`. -/
@[simp] theorem mk_zero : mk (.ofTest .zero) = 0 := by rfl

/-- Projection sends truth to `1`. -/
@[simp] theorem mk_one : mk (.ofTest .one) = 1 := by rfl

/-- Projection sends choice to addition. -/
@[simp] theorem mk_choice (p q : SProg) : mk (.choice p q) = mk p + mk q := by rfl

/-- Projection sends sequential composition to multiplication. -/
@[simp] theorem mk_seq (p q : SProg) : mk (.seq p q) = mk p * mk q := by rfl

/-- Projection sends Kleene star to `∗`. -/
@[simp] theorem mk_star (p : SProg) : mk p.star = (mk p)∗ := by rfl

/-- `mk p⁺ = mk p * (mk p)∗`. -/
theorem mk_plus (p : SProg) : mk (.plus p) = mk p * (mk p)∗ := by
  rw [← mk_star, ← mk_seq]
  exact sound (progEquiv_plus_eq_seq_star p)

instance : Semiring SProgQuot where
  add_assoc a b c := by
    refine Quotient.inductionOn₃ a b c fun p q r ↦ ?_
    change mk ((p.choice q).choice r) = mk (p.choice (q.choice r))
    exact sound ⟨progLe_choice (progLe_choice (progLe_choice_left _ _)
            (progLe_trans (progLe_choice_left _ _) (progLe_choice_right _ _)))
            (progLe_trans (progLe_choice_right _ _) (progLe_choice_right _ _)),
           progLe_choice (progLe_trans (progLe_choice_left _ _) (progLe_choice_left _ _))
            (progLe_choice (progLe_trans (progLe_choice_right _ _) (progLe_choice_left _ _))
            (progLe_choice_right _ _))⟩
  zero_add a := by
    exact Quotient.inductionOn a fun p ↦
      sound ⟨progLe_choice (progLe_zero p) (progLe_refl p), progLe_choice_right _ p⟩
  add_zero a := by
    exact Quotient.inductionOn a fun p ↦
      sound ⟨progLe_choice (progLe_refl p) (progLe_zero p), progLe_choice_left p _⟩
  add_comm a b := by
    exact Quotient.inductionOn₂ a b fun p q ↦
      sound ⟨progLe_choice (progLe_choice_right q p) (progLe_choice_left q p),
             progLe_choice (progLe_choice_right p q) (progLe_choice_left p q)⟩
  nsmul := nsmulRec
  left_distrib a b c := by
    exact Quotient.inductionOn₃ a b c fun p q r ↦ sound (progLe_left_distrib p q r)
  right_distrib a b c := by
    exact Quotient.inductionOn₃ a b c fun p q r ↦ sound (progLe_right_distrib p q r)
  zero_mul a := by exact Quotient.inductionOn a fun p ↦ sound (progLe_zero_seq p)
  mul_zero a := by exact Quotient.inductionOn a fun p ↦ sound (progLe_seq_zero p)
  mul_assoc a b c := by
    exact Quotient.inductionOn₃ a b c fun p q r ↦
      sound ⟨progLe_seq_assoc_left p q r, progLe_seq_assoc_right p q r⟩
  one_mul a := by exact Quotient.inductionOn a fun p ↦ sound (progLe_one_seq p)
  mul_one a := by exact Quotient.inductionOn a fun p ↦ sound (progLe_seq_one p)

/-- Order relation on `SProgQuot`: `mk p ≤ mk q ↔ ProgLe p q`. -/
def leRel : SProgQuot → SProgQuot → Prop :=
  Quotient.lift₂ ProgLe fun _ _ _ _ h1 h2 ↦
    propext ⟨fun h ↦ progLe_trans h1.2 (progLe_trans h h2.1),
             fun h ↦ progLe_trans h1.1 (progLe_trans h h2.2)⟩

noncomputable instance : IdemSemiring SProgQuot where
  le := leRel
  lt a b := leRel a b ∧ ¬ leRel b a
  le_refl a := by exact Quotient.inductionOn a progLe_refl
  le_trans a b c := by exact Quotient.inductionOn₃ a b c fun _ _ _ ↦ progLe_trans
  lt_iff_le_not_ge _ _ := by rfl
  le_antisymm a b := by exact Quotient.inductionOn₂ a b fun _ _ h1 h2 ↦ sound ⟨h1, h2⟩
  sup a b := a + b
  le_sup_left a b := by exact Quotient.inductionOn₂ a b progLe_choice_left
  le_sup_right a b := by exact Quotient.inductionOn₂ a b progLe_choice_right
  sup_le a b c := by exact Quotient.inductionOn₃ a b c fun _ _ _ ↦ progLe_choice
  bot := 0
  bot_le a := by exact Quotient.inductionOn a progLe_zero
  add_eq_sup _ _ := by rfl

/-- Characterization of order on quotient representatives. -/
theorem mk_le_mk_iff {p q : SProg} : mk p ≤ mk q ↔ ProgLe p q := by rfl

noncomputable instance : LeftHandedKA SProgQuot where
  lh_one_le_kstar a := by exact Quotient.inductionOn a progLe_one_le_star
  lh_mul_kstar_le_kstar a := by exact Quotient.inductionOn a progLe_seq_star_le_star
  lh_kstar_mul_le_self a b := by exact Quotient.inductionOn₂ a b fun _ _ ↦ progLe_star_seq_le_self

/-- Every test is bounded above by `1` in `SProgQuot`. -/
theorem test_le_one (b : STest) : mk (.ofTest b) ≤ 1 := by exact progLe_test_le_one b

/-- Tests are idempotent under multiplication in `SProgQuot`. -/
theorem test_mul_idem (b : STest) : mk (.ofTest b) * mk (.ofTest b) = mk (.ofTest b) := by
  rw [← mk_seq]
  exact sound (progLe_test_mul_idem b)

/-- Tests commute under multiplication in `SProgQuot`. -/
theorem test_mul_comm (b c : STest) :
    mk (.ofTest b) * mk (.ofTest c) = mk (.ofTest c) * mk (.ofTest b) := by
  rw [← mk_seq, ← mk_seq]
  exact sound ⟨progLe_test_mul_comm b c, progLe_test_mul_comm c b⟩

/-- Test complement sum law `b + b̄ = 1` in `SProgQuot`. -/
theorem test_add_neg (b : STest) : mk (.ofTest b) + mk (.ofTest b.neg) = 1 := by
  rw [← mk_choice, ← mk_one]
  exact sound (progLe_test_add_neg b)

/-- Test complement product law `b * b̄ = 0` in `SProgQuot`. -/
theorem test_mul_neg (b : STest) : mk (.ofTest b) * mk (.ofTest b.neg) = 0 := by
  rw [← mk_seq, ← mk_zero]
  exact sound (progLe_test_mul_neg b)

/-- Test implication law `(b ⇒ c) = b̄ + c` in `SProgQuot`. -/
theorem test_imp_eq (b c : STest) :
    mk (.ofTest (.imp b c)) = mk (.ofTest b.neg) + mk (.ofTest c) := by
  rw [← mk_choice]
  exact sound (progLe_test_imp b c)

end SProgQuot

end Papers.arxiv_2209_10610
