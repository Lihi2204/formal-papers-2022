module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Hitarth, M. Praveen, "WEX: Formal
   Specifications for Windows in Stream Processing", arXiv:2209.04244,
   https://arxiv.org/abs/2209.04244. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04244.SMSOEquiv
public import Papers.arxiv_2209_04244.MemoryBound
public import Mathlib.Computability.Primrec.List

import Mathlib.Tactic.FinCases

/-!
# Computable Encodings for `k`-SLAs, Window Systems, and S-MSO Formulas

This module provides the concrete decidable arithmetic alphabet theory `arithTheory` on
`ℕ × ℕ × ℕ` together with `Primcodable` representations of finite `k`-SLAs (`FinKSLA`),
finite window-processing systems (`FinWindowSystem`), and arbitrary S-MSO formulas
(`SMSOFormula Ψ m n` via reverse-Polish serialization), used by
`Papers.arxiv_2209_04244.Undecidability` to prove Theorem 1 (`main.tex:515-532`) and
bounded-memory undecidability (`main.tex:1117`).

## Main definitions

* `Papers.arxiv_2209_04244.ArithAtom`, `Papers.arxiv_2209_04244.ArithGuard`,
  `Papers.arxiv_2209_04244.arithTheory`: Concrete decidable arithmetic alphabet theory on
  `ℕ × ℕ × ℕ` with `Primcodable` DNF guards relating `x_{-1}` and `x_0`.
* `Papers.arxiv_2209_04244.FinKSLA`, `Papers.arxiv_2209_04244.FinWindowSystem`:
  `Primcodable` representations of finite-state `k`-SLAs and `(S, PA, WA)` systems.
* `Papers.arxiv_2209_04244.smsoEquivRPN`, `Papers.arxiv_2209_04244.instPrimcodableSMSOFormula`:
  Bijective reverse-Polish encoding and canonical `Primcodable` instance on `SMSOFormula Ψ m n`.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### Decidable Arithmetic Alphabet Theory on `ℕ × ℕ × ℕ` -/

section ArithTheory

/-- Atomic lookback constraints over `ℕ × ℕ × ℕ` relating `x_{-1}` and `x_0`. -/
inductive ArithAtom where
  /-- Asserts `x_{-1}.1 = 0 ∧ x_{-1}.2.1 = 0`. -/
  | prevZero : ArithAtom
  /-- Asserts `x_0.1 = x_0.2.1`. -/
  | curEq : ArithAtom
  /-- Asserts `x_0.2.2 = idx ∧ x_0.1 = a₁ * x_{-1}.1 + b₁ ∧ x_0.2.1 = a₂ * x_{-1}.2.1 + b₂`. -/
  | stepAff (idx a₁ b₁ a₂ b₂ : ℕ) : ArithAtom
  deriving DecidableEq

/-- Equivalence encoding `ArithAtom` into sums and products of `ℕ`. -/
def arithAtomEquiv : ArithAtom ≃ Unit ⊕ Unit ⊕ (ℕ × ℕ × ℕ × ℕ × ℕ) where
  toFun
    | .prevZero => Sum.inl ()
    | .curEq => Sum.inr (Sum.inl ())
    | .stepAff idx a₁ b₁ a₂ b₂ => Sum.inr (Sum.inr (idx, a₁, b₁, a₂, b₂))
  invFun
    | Sum.inl () => .prevZero
    | Sum.inr (Sum.inl ()) => .curEq
    | Sum.inr (Sum.inr (idx, a₁, b₁, a₂, b₂)) => .stepAff idx a₁ b₁ a₂ b₂
  left_inv a := by cases a <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | ⟨⟩ | ⟨idx, a₁, b₁, a₂, b₂⟩ <;> rfl

instance : Primcodable ArithAtom :=
  Primcodable.ofEquiv _ arithAtomEquiv

/-- Value of `arithAtomEquiv` on `ArithAtom.stepAff`. -/
theorem arithAtomEquiv_stepAff (idx a₁ b₁ a₂ b₂ : ℕ) :
    arithAtomEquiv (ArithAtom.stepAff idx a₁ b₁ a₂ b₂) =
      Sum.inr (Sum.inr (idx, a₁, b₁, a₂, b₂)) := by
  rfl

/-- DNF guard formulas over `ArithAtom`: a disjunction (outer list) of conjunctions (inner list)
of signed atomic predicates `(sign, atom)`. -/
abbrev ArithGuard := List (List (Bool × ArithAtom))

/-- Evaluation of an `ArithAtom` on a `(k + 1)`-lookback valuation (`k ≥ 1`). -/
def ArithAtom.eval {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ) : ArithAtom → Bool
  | .prevZero =>
    let prev := b ⟨k - 1, by omega⟩
    decide (prev.1 = 0 ∧ prev.2.1 = 0)
  | .curEq =>
    let cur := b (Fin.last k)
    decide (cur.1 = cur.2.1)
  | .stepAff idx a₁ b₁ a₂ b₂ =>
    let prev := b ⟨k - 1, by omega⟩
    let cur := b (Fin.last k)
    decide (cur.2.2 = idx ∧ cur.1 = a₁ * prev.1 + b₁ ∧ cur.2.1 = a₂ * prev.2.1 + b₂)

/-- Evaluation of a DNF `ArithGuard` on a `(k + 1)`-lookback valuation. -/
def ArithGuard.eval {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ) (g : ArithGuard) : Bool :=
  g.any fun clause ↦ clause.all fun lit ↦ lit.1 == lit.2.eval hk b

/-- Conjunction of two DNF `ArithGuard` formulas by distribution. -/
def ArithGuard.and (f g : ArithGuard) : ArithGuard :=
  f.flatMap fun c₁ ↦ g.map fun c₂ ↦ c₁ ++ c₂

/-- Negation of a DNF `ArithGuard` formula via De Morgan's laws and distribution. -/
def ArithGuard.not (f : ArithGuard) : ArithGuard :=
  f.foldr (fun c acc ↦ ArithGuard.and (c.map fun lit ↦ [(!lit.1, lit.2)]) acc) [[]]

private lemma arithGuard_eval_iff {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ)
    (g : ArithGuard) :
    ArithGuard.eval hk b g = true ↔
      ∃ c ∈ g, ∀ lit ∈ c, (lit.2.eval hk b = true ↔ lit.1 = true) := by
  simp only [ArithGuard.eval, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨c, hc, hall⟩
    exact ⟨c, hc, fun lit hlit ↦ by rw [← hall lit hlit]⟩
  · rintro ⟨c, hc, hall⟩
    refine ⟨c, hc, fun lit hlit ↦ ?_⟩
    cases h1 : lit.1 <;> cases h2 : lit.2.eval hk b
    · rfl
    · exact absurd ((hall lit hlit).mp h2) (by simp [h1])
    · exact absurd ((hall lit hlit).mpr h1) (by simp [h2])
    · rfl

private lemma arithGuard_eval_and {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ)
    (f g : ArithGuard) :
    ArithGuard.eval hk b (ArithGuard.and f g) = true ↔
      ArithGuard.eval hk b f = true ∧ ArithGuard.eval hk b g = true := by
  simp only [arithGuard_eval_iff, ArithGuard.and, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hall⟩
    exact ⟨⟨c₁, hc₁, fun l hl ↦ hall l (List.mem_append_left _ hl)⟩,
      ⟨c₂, hc₂, fun l hl ↦ hall l (List.mem_append_right _ hl)⟩⟩
  · rintro ⟨⟨c₁, hc₁, h1⟩, ⟨c₂, hc₂, h2⟩⟩
    refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun l hl ↦ ?_⟩
    rcases List.mem_append.mp hl with h | h
    · exact h1 l h
    · exact h2 l h

private lemma arithGuard_eval_not {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ)
    (f : ArithGuard) :
    ArithGuard.eval hk b (ArithGuard.not f) = true ↔ ¬ (ArithGuard.eval hk b f = true) := by
  induction f with
  | nil => simp [ArithGuard.not, arithGuard_eval_iff]
  | cons c f ih =>
    change ArithGuard.eval hk b
      (ArithGuard.and (c.map fun lit ↦ [(!lit.1, lit.2)]) (ArithGuard.not f)) = true ↔
        ¬ (ArithGuard.eval hk b (c :: f) = true)
    rw [arithGuard_eval_and, ih]
    have hc : ArithGuard.eval hk b (c.map fun lit ↦ [(!lit.1, lit.2)]) = true ↔
        ¬ (∀ lit ∈ c, lit.2.eval hk b = true ↔ lit.1 = true) := by
      simp only [arithGuard_eval_iff, List.mem_map]
      constructor
      · rintro ⟨_, ⟨lit, hlit, rfl⟩, h⟩ hall
        have h1 := h (!lit.1, lit.2) List.mem_cons_self
        have h2 := hall lit hlit
        cases hb : lit.1 <;> cases he : lit.2.eval hk b <;> simp_all
      · intro hnot
        push Not at hnot
        rcases hnot with ⟨lit, hlit, hne⟩
        refine ⟨[(!lit.1, lit.2)], ⟨lit, hlit, rfl⟩, fun l hl ↦ ?_⟩
        rw [List.mem_singleton] at hl
        subst hl
        cases hb : lit.1 <;> cases he : lit.2.eval hk b <;> simp_all
    rw [hc]
    simp only [arithGuard_eval_iff, List.mem_cons, exists_eq_or_imp, not_or]

/-- Concrete decidable arithmetic alphabet theory on `ℕ × ℕ × ℕ` with `k ≥ 1` lookback. -/
def arithTheory {k : ℕ} (hk : 1 ≤ k) :
    AlphabetTheory (ℕ × ℕ × ℕ) (Fin (k + 1)) ArithGuard where
  models b g := ArithGuard.eval hk b g = true
  decModels b g := inferInstanceAs (Decidable (ArithGuard.eval hk b g = true))
  bot := []
  top := [[]]
  not := ArithGuard.not
  and := ArithGuard.and
  or f g := f ++ g
  models_bot _ := by simp [arithGuard_eval_iff]
  models_top _ := by simp [arithGuard_eval_iff]
  models_not b f := arithGuard_eval_not hk b f
  models_and b f g := arithGuard_eval_and hk b f g
  models_or b f g := by
    simp only [arithGuard_eval_iff, List.mem_append]
    constructor
    · rintro ⟨c, h | h, hall⟩
      · exact Or.inl ⟨c, h, hall⟩
      · exact Or.inr ⟨c, h, hall⟩
    · rintro (⟨c, h, hall⟩ | ⟨c, h, hall⟩)
      · exact ⟨c, Or.inl h, hall⟩
      · exact ⟨c, Or.inr h, hall⟩

/-- Unfolding characterization of satisfaction in `arithTheory`. -/
theorem models_arithTheory_iff {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ)
    (g : ArithGuard) :
    (arithTheory hk).models b g ↔
      ∃ c ∈ g, ∀ lit ∈ c, (lit.2.eval hk b = true ↔ lit.1 = true) :=
  arithGuard_eval_iff hk b g

/-- The `top` guard of `arithTheory` is `[[]]`. -/
theorem arithTheory_top {k : ℕ} (hk : 1 ≤ k) : (arithTheory hk).top = [[]] := by
  rfl

/-- The `bot` guard of `arithTheory` is `[]`. -/
theorem arithTheory_bot {k : ℕ} (hk : 1 ≤ k) : (arithTheory hk).bot = [] := by
  rfl

/-- Unfolding characterization of `ArithAtom.eval` for `.prevZero`. -/
theorem eval_prevZero_iff {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ) :
    ArithAtom.prevZero.eval hk b = true ↔
      (b ⟨k - 1, by omega⟩).1 = 0 ∧ (b ⟨k - 1, by omega⟩).2.1 = 0 := by
  simp [ArithAtom.eval]

/-- Unfolding characterization of `ArithAtom.eval` for `.curEq`. -/
theorem eval_curEq_iff {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ) :
    ArithAtom.curEq.eval hk b = true ↔ (b (Fin.last k)).1 = (b (Fin.last k)).2.1 := by
  simp [ArithAtom.eval]

/-- Unfolding characterization of `ArithAtom.eval` for `.stepAff`. -/
theorem eval_stepAff_iff {k : ℕ} (hk : 1 ≤ k) (b : Fin (k + 1) → ℕ × ℕ × ℕ)
    (idx a₁ b₁ a₂ b₂ : ℕ) :
    (ArithAtom.stepAff idx a₁ b₁ a₂ b₂).eval hk b = true ↔
      (b (Fin.last k)).2.2 = idx ∧
      (b (Fin.last k)).1 = a₁ * (b ⟨k - 1, by omega⟩).1 + b₁ ∧
      (b (Fin.last k)).2.1 = a₂ * (b ⟨k - 1, by omega⟩).2.1 + b₂ := by
  simp [ArithAtom.eval]

end ArithTheory

/-! ### `Primcodable` Finite `k`-SLAs, Window Systems, and S-MSO Formulas -/

section Encodings

/-- Explicit finite-state `k`-SLA description over `Fin (numStates + 1)` with guard type `Ψ`. -/
structure FinKSLA (Ψ : Type*) where
  /-- One less than the number of states (`Q = Fin (numStates + 1)`). -/
  numStates : ℕ
  /-- Initial state index (taken modulo `numStates + 1`). -/
  init : ℕ
  /-- List of accepting state indices. -/
  final : List ℕ
  /-- Transition guard matrix `delta[q₁][q₂]` (defaulting to `𝒜.bot` out of range). -/
  delta : List (List Ψ)

/-- Equivalence encoding `FinKSLA Ψ` into nested products and lists. -/
def finKSLAEquiv (Ψ : Type*) : FinKSLA Ψ ≃ ℕ × ℕ × List ℕ × List (List Ψ) where
  toFun M := (M.numStates, M.init, M.final, M.delta)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv M := by cases M; rfl
  right_inv _ := rfl

instance {Ψ : Type*} [Primcodable Ψ] : Primcodable (FinKSLA Ψ) :=
  Primcodable.ofEquiv _ (finKSLAEquiv Ψ)

/-- Unfolding of `finKSLAEquiv`. -/
theorem finKSLAEquiv_apply {Ψ : Type*} (M : FinKSLA Ψ) :
    finKSLAEquiv Ψ M = (M.numStates, M.init, M.final, M.delta) := by
  rfl

/-- Realize a `FinKSLA Ψ` as a `KSLA k 𝒜 (Fin (M.numStates + 1))`. -/
@[expose] def FinKSLA.toKSLA {α Ψ : Type*} {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (M : FinKSLA Ψ) : KSLA k 𝒜 (Fin (M.numStates + 1)) where
  init := ⟨M.init % (M.numStates + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  final := { q | q.val ∈ M.final }
  delta q₁ q₂ := ((M.delta[q₁.val]?).getD []).getD q₂.val 𝒜.bot

/-- Language non-emptiness predicate on finite `k`-SLAs (`main.tex:515-518`). -/
def FinKSLA.LangNonempty {α Ψ : Type*} {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (M : FinKSLA Ψ) : Prop :=
  (M.toKSLA 𝒜).LangNonempty

/-- Unfolding characterization of `FinKSLA.LangNonempty`. -/
theorem FinKSLA.langNonempty_iff {α Ψ : Type*} {k : ℕ} (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (M : FinKSLA Ψ) :
    M.LangNonempty 𝒜 ↔ (M.toKSLA 𝒜).LangNonempty :=
  Iff.rfl

/-- Explicit finite-state triple `(S, PA, WA)` for the bounded-memory decision problem. -/
structure FinWindowSystem (Ψ : Type*) where
  /-- Input specifier `S`. -/
  spec : FinKSLA Ψ
  /-- Prefix automaton `PA`. -/
  pref : FinKSLA Ψ
  /-- Window automaton `WA`. -/
  win : FinKSLA Ψ

/-- Equivalence encoding `FinWindowSystem Ψ` into a triple of `FinKSLA Ψ`. -/
def finWindowSystemEquiv (Ψ : Type*) :
    FinWindowSystem Ψ ≃ FinKSLA Ψ × FinKSLA Ψ × FinKSLA Ψ where
  toFun s := (s.spec, s.pref, s.win)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv s := by cases s; rfl
  right_inv _ := rfl

instance {Ψ : Type*} [Primcodable Ψ] : Primcodable (FinWindowSystem Ψ) :=
  Primcodable.ofEquiv _ (finWindowSystemEquiv Ψ)

/-- Unfolding of `finWindowSystemEquiv`. -/
theorem finWindowSystemEquiv_apply {Ψ : Type*} (s : FinWindowSystem Ψ) :
    finWindowSystemEquiv Ψ s = (s.spec, s.pref, s.win) := by
  rfl

/-- Bounded-memory decision predicate on finite `(S, PA, WA)` systems (`main.tex:1106-1117`):
`S` is an input specifier, `PA` and `WA` are deterministic and total, and `(PA, WA)` processes
every stream conforming to `S` within bounded memory. -/
def FinWindowSystem.HasBoundedMemory {α Ψ : Type*} {k : ℕ}
    (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (sys : FinWindowSystem Ψ) : Prop :=
  (sys.spec.toKSLA 𝒜).IsInputSpecifier ∧
  ∃ (hPA_tot : (sys.pref.toKSLA 𝒜).IsTotal) (hWA_tot : (sys.win.toKSLA 𝒜).IsTotal),
    (sys.pref.toKSLA 𝒜).IsDeterministic ∧
    (sys.win.toKSLA 𝒜).IsDeterministic ∧
    BoundedMemory (sys.spec.toKSLA 𝒜) (sys.pref.toKSLA 𝒜) hPA_tot (sys.win.toKSLA 𝒜) hWA_tot

/-- Unfolding characterization of `FinWindowSystem.HasBoundedMemory`. -/
theorem FinWindowSystem.hasBoundedMemory_iff {α Ψ : Type*} {k : ℕ}
    (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (sys : FinWindowSystem Ψ) :
    sys.HasBoundedMemory 𝒜 ↔
      (sys.spec.toKSLA 𝒜).IsInputSpecifier ∧
      ∃ (hPA_tot : (sys.pref.toKSLA 𝒜).IsTotal) (hWA_tot : (sys.win.toKSLA 𝒜).IsTotal),
        (sys.pref.toKSLA 𝒜).IsDeterministic ∧
        (sys.win.toKSLA 𝒜).IsDeterministic ∧
        BoundedMemory (sys.spec.toKSLA 𝒜) (sys.pref.toKSLA 𝒜) hPA_tot (sys.win.toKSLA 𝒜) hWA_tot :=
  Iff.rfl

/-! #### `Primcodable` Instance on `SMSOFormula Ψ m n` via Reverse-Polish Serialization -/

/-- Reverse-Polish (postfix) token alphabet for `SMSOFormula Ψ m n`. -/
inductive SMSOToken (Ψ : Type*) where
  /-- Leaf token `[φ](x)` at arity `(m, n)`. -/
  | guard (m n : ℕ) (φ : Ψ) (x : ℕ) : SMSOToken Ψ
  /-- Leaf token `x < y` at arity `(m, n)`. -/
  | lt (m n x y : ℕ) : SMSOToken Ψ
  /-- Leaf token `X(x)` at arity `(m, n)`. -/
  | mem (m n x X : ℕ) : SMSOToken Ψ
  /-- Unary operator `¬`. -/
  | not : SMSOToken Ψ
  /-- Binary operator `∧`. -/
  | and : SMSOToken Ψ
  /-- First-order quantifier `∃ x`. -/
  | ex : SMSOToken Ψ
  /-- Second-order quantifier `∃ X`. -/
  | exSet : SMSOToken Ψ

/-- Equivalence encoding `SMSOToken Ψ` into standard `Primcodable` sums and products. -/
def smsoTokenEquiv (Ψ : Type*) :
    SMSOToken Ψ ≃
      ((ℕ × ℕ) × Ψ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4 where
  toFun
    | .guard m n φ x => Sum.inl ((m, n), φ, x)
    | .lt m n x y => Sum.inr (Sum.inl ((m, n), x, y))
    | .mem m n x X => Sum.inr (Sum.inr (Sum.inl ((m, n), x, X)))
    | .not => Sum.inr (Sum.inr (Sum.inr 0))
    | .and => Sum.inr (Sum.inr (Sum.inr 1))
    | .ex => Sum.inr (Sum.inr (Sum.inr 2))
    | .exSet => Sum.inr (Sum.inr (Sum.inr 3))
  invFun
    | Sum.inl ((m, n), φ, x) => .guard m n φ x
    | Sum.inr (Sum.inl ((m, n), x, y)) => .lt m n x y
    | Sum.inr (Sum.inr (Sum.inl ((m, n), x, X))) => .mem m n x X
    | Sum.inr (Sum.inr (Sum.inr ⟨0, _⟩)) => .not
    | Sum.inr (Sum.inr (Sum.inr ⟨1, _⟩)) => .and
    | Sum.inr (Sum.inr (Sum.inr ⟨2, _⟩)) => .ex
    | Sum.inr (Sum.inr (Sum.inr ⟨_, _⟩)) => .exSet
  left_inv t := by cases t <;> rfl
  right_inv s := by
    rcases s with ⟨⟨m, n⟩, φ, x⟩ | ⟨⟨m, n⟩, x, y⟩ | ⟨⟨m, n⟩, x, X⟩ | i
    · rfl
    · rfl
    · rfl
    · fin_cases i <;> rfl

instance {Ψ : Type*} [Primcodable Ψ] : Primcodable (SMSOToken Ψ) :=
  Primcodable.ofEquiv _ (smsoTokenEquiv Ψ)

/-- Postfix (reverse-Polish) serialization of `SMSOFormula Ψ m n`. -/
def smsoToRPN {Ψ : Type*} : {m n : ℕ} → SMSOFormula Ψ m n → List (SMSOToken Ψ)
  | m, n, .guard φ x => [.guard m n φ x.val]
  | m, n, .lt x y => [.lt m n x.val y.val]
  | m, n, .mem x X => [.mem m n x.val X.val]
  | _, _, .not φ => smsoToRPN φ ++ [.not]
  | _, _, .and φ ψ => smsoToRPN φ ++ smsoToRPN ψ ++ [.and]
  | _, _, .ex φ => smsoToRPN φ ++ [.ex]
  | _, _, .exSet φ => smsoToRPN φ ++ [.exSet]

/-- Functorial action on `SMSOToken` guards. -/
def SMSOToken.mapGuard {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) : SMSOToken Ψ₁ → SMSOToken Ψ₂
  | .guard m n φ x => .guard m n (f φ) x
  | .lt m n x y => .lt m n x y
  | .mem m n x X => .mem m n x X
  | .not => .not
  | .and => .and
  | .ex => .ex
  | .exSet => .exSet

/-- `smsoToRPN` commutes with uniform guard substitution. -/
theorem smsoToRPN_mapGuard {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) {m n : ℕ}
    (φ : SMSOFormula Ψ₁ m n) :
    smsoToRPN (SMSOFormula.mapGuard f φ) = (smsoToRPN φ).map (SMSOToken.mapGuard f) := by
  induction φ with
  | guard _ _ => rfl
  | lt _ _ => rfl
  | mem _ _ => rfl
  | not φ ih => simp [SMSOFormula.mapGuard_not, smsoToRPN, SMSOToken.mapGuard, ih]
  | and φ ψ ih1 ih2 => simp [SMSOFormula.mapGuard_and, smsoToRPN, SMSOToken.mapGuard, ih1, ih2]
  | ex φ ih => simp [SMSOFormula.mapGuard_ex, smsoToRPN, SMSOToken.mapGuard, ih]
  | exSet φ ih => simp [SMSOFormula.mapGuard_exSet, smsoToRPN, SMSOToken.mapGuard, ih]

/-- Arity-stack step function validating a single postfix token. -/
private def stepValidRPN {Ψ : Type*} :
    Option (List (ℕ × ℕ)) → SMSOToken Ψ → Option (List (ℕ × ℕ))
  | none, _ => none
  | some st, .guard m n _ x => if x < m then some ((m, n) :: st) else none
  | some st, .lt m n x y => if x < m ∧ y < m then some ((m, n) :: st) else none
  | some st, .mem m n x X => if x < m ∧ X < n then some ((m, n) :: st) else none
  | some st, .not => match st with | [] => none | hd :: tl => some (hd :: tl)
  | some st, .and => match st with
      | hd₂ :: hd₁ :: tl => if hd₁ = hd₂ then some (hd₁ :: tl) else none
      | _ => none
  | some st, .ex => match st with
      | (m + 1, n) :: tl => some ((m, n) :: tl)
      | _ => none
  | some st, .exSet => match st with
      | (m, n + 1) :: tl => some ((m, n) :: tl)
      | _ => none

/-- Primitive-recursive validator recognizing valid postfix encodings of `SMSOFormula Ψ m n`. -/
def validRPN {Ψ : Type*} (m n : ℕ) (ts : List (SMSOToken Ψ)) : Bool :=
  ts.foldl stepValidRPN (some []) == some [(m, n)]

private lemma primrec₂_stepValidRPN {Ψ : Type*} [Primcodable Ψ] :
    Primrec₂ (stepValidRPN (Ψ := Ψ)) := by
  have hnot : Primrec (fun st : List (ℕ × ℕ) ↦
      match st with | [] => (none : Option (List (ℕ × ℕ))) | hd :: tl => some (hd :: tl)) := by
    have hc : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × List (ℕ × ℕ)) ↦
        some (p.1 :: p.2)) :=
      Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.snd))
    have h := Primrec.list_casesOn (α := List (ℕ × ℕ)) (β := ℕ × ℕ) (σ := Option (List (ℕ × ℕ)))
      Primrec.id (Primrec.const none) hc
    exact h.of_eq fun st ↦ by cases st <;> rfl
  have hand : Primrec (fun st : List (ℕ × ℕ) ↦
      match st with
      | hd₂ :: hd₁ :: tl => if hd₁ = hd₂ then some (hd₁ :: tl) else none
      | _ => none) := by
    have hinner : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × List (ℕ × ℕ)) ↦
        match p.2 with
        | [] => (none : Option (List (ℕ × ℕ)))
        | hd₁ :: tl => if hd₁ = p.1 then some (hd₁ :: tl) else none) := by
      have hhd2 : Primrec (fun x : (List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) ×
          (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.1.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
      have hhd1 : Primrec (fun x : (List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) ×
          (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.1) :=
        Primrec.fst.comp Primrec.snd
      have htl : Primrec (fun x : (List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ)) ×
          (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.2) :=
        Primrec.snd.comp Primrec.snd
      have hstep : Primrec₂ (fun (a : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ))
          (q : (ℕ × ℕ) × List (ℕ × ℕ)) ↦
          if q.1 = a.2.1 then some (q.1 :: q.2) else none) :=
        Primrec.ite (Primrec.eq.comp hhd1 hhd2)
          (Primrec.option_some.comp (Primrec.list_cons.comp hhd1 htl)) (Primrec.const none)
      have h := Primrec.list_casesOn (Primrec.snd.comp Primrec.snd) (Primrec.const none) hstep
      exact h.of_eq fun ⟨_, _, rest⟩ ↦ by cases rest <;> rfl
    have h := Primrec.list_casesOn (α := List (ℕ × ℕ)) Primrec.id (Primrec.const none) hinner
    exact h.of_eq fun st ↦ by
      cases st with
      | nil => rfl
      | cons hd₂ rest => cases rest <;> rfl
  have hex : Primrec (fun st : List (ℕ × ℕ) ↦
      match st with | (m + 1, n) :: tl => some ((m, n) :: tl) | _ => none) := by
    have hm : Primrec (fun x : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hn : Primrec (fun x : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have htl : Primrec (fun x : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hc : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × List (ℕ × ℕ)) ↦
        if 0 < p.1.1 then some ((p.1.1.pred, p.1.2) :: p.2) else none) :=
      Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hm)
        (Primrec.option_some.comp (Primrec.list_cons.comp
          (Primrec.pair (Primrec.pred.comp hm) hn) htl))
        (Primrec.const none)
    have h := Primrec.list_casesOn (α := List (ℕ × ℕ)) Primrec.id (Primrec.const none) hc
    exact h.of_eq fun st ↦ by
      cases st with
      | nil => rfl
      | cons p tl => rcases p with ⟨m, n⟩; cases m <;> simp
  have hexSet : Primrec (fun st : List (ℕ × ℕ) ↦
      match st with | (m, n + 1) :: tl => some ((m, n) :: tl) | _ => none) := by
    have hm : Primrec (fun x : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hn : Primrec (fun x : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have htl : Primrec (fun x : List (ℕ × ℕ) × (ℕ × ℕ) × List (ℕ × ℕ) ↦ x.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hc : Primrec₂ (fun (_ : List (ℕ × ℕ)) (p : (ℕ × ℕ) × List (ℕ × ℕ)) ↦
        if 0 < p.1.2 then some ((p.1.1, p.1.2.pred) :: p.2) else none) :=
      Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) hn)
        (Primrec.option_some.comp (Primrec.list_cons.comp
          (Primrec.pair hm (Primrec.pred.comp hn)) htl))
        (Primrec.const none)
    have h := Primrec.list_casesOn (α := List (ℕ × ℕ)) Primrec.id (Primrec.const none) hc
    exact h.of_eq fun st ↦ by
      cases st with
      | nil => rfl
      | cons p tl => rcases p with ⟨m, n⟩; cases n <;> simp
  have hfin4 : Primrec₂ (fun (i : Fin 4) (st : List (ℕ × ℕ)) ↦
      match i with
      | ⟨0, _⟩ => match st with | [] => none | hd :: tl => some (hd :: tl)
      | ⟨1, _⟩ => match st with
          | hd₂ :: hd₁ :: tl => if hd₁ = hd₂ then some (hd₁ :: tl) else none | _ => none
      | ⟨2, _⟩ => match st with | (m + 1, n) :: tl => some ((m, n) :: tl) | _ => none
      | ⟨_, _⟩ => match st with | (m, n + 1) :: tl => some ((m, n) :: tl) | _ => none) := by
    rw [Primrec.fin_curry₁]
    intro i
    fin_cases i
    · exact hnot
    · exact hand
    · exact hex
    · exact hexSet
  have hsome : Primrec₂ (fun (st : List (ℕ × ℕ)) (tok : SMSOToken Ψ) ↦
      stepValidRPN (some st) tok) := by
    have hcode : Primrec (fun p : List (ℕ × ℕ) × SMSOToken Ψ ↦ smsoTokenEquiv Ψ p.2) :=
      (Primrec.of_equiv (e := smsoTokenEquiv Ψ)).comp Primrec.snd
    have h1 : Primrec₂ (fun (p : List (ℕ × ℕ) × SMSOToken Ψ) (v : (ℕ × ℕ) × Ψ × ℕ) ↦
        if v.2.2 < v.1.1 then some (v.1 :: p.1) else none) := by
      let T1 := (List (ℕ × ℕ) × SMSOToken Ψ) × ((ℕ × ℕ) × Ψ × ℕ)
      have hst : Primrec (fun x : T1 ↦ x.1.1) := Primrec.fst.comp Primrec.fst
      have hmn : Primrec (fun x : T1 ↦ x.2.1) := Primrec.fst.comp Primrec.snd
      have hm : Primrec (fun x : T1 ↦ x.2.1.1) := Primrec.fst.comp hmn
      have hx : Primrec (fun x : T1 ↦ x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      exact Primrec.ite (Primrec.nat_lt.comp hx hm)
        (Primrec.option_some.comp (Primrec.list_cons.comp hmn hst)) (Primrec.const none)
    have h2 : Primrec₂ (fun (p : List (ℕ × ℕ) × SMSOToken Ψ)
        (s : ((ℕ × ℕ) × ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4) ↦
        match s with
        | Sum.inl v => if v.2.1 < v.1.1 ∧ v.2.2 < v.1.1 then some (v.1 :: p.1) else none
        | Sum.inr s' => match s' with
          | Sum.inl v => if v.2.1 < v.1.1 ∧ v.2.2 < v.1.2 then some (v.1 :: p.1) else none
          | Sum.inr i => match i with
            | ⟨0, _⟩ => match p.1 with | [] => none | hd :: tl => some (hd :: tl)
            | ⟨1, _⟩ => match p.1 with
                | hd₂ :: hd₁ :: tl => if hd₁ = hd₂ then some (hd₁ :: tl) else none
                | _ => none
            | ⟨2, _⟩ => match p.1 with | (m + 1, n) :: tl => some ((m, n) :: tl) | _ => none
            | ⟨_, _⟩ => match p.1 with | (m, n + 1) :: tl => some ((m, n) :: tl) | _ => none) := by
      let S2 := ((ℕ × ℕ) × ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4
      let S3 := ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4
      let A2 := (List (ℕ × ℕ) × SMSOToken Ψ) × S2
      have hlt : Primrec₂ (fun (x : A2) (v : (ℕ × ℕ) × ℕ × ℕ) ↦
          if v.2.1 < v.1.1 ∧ v.2.2 < v.1.1 then some (v.1 :: x.1.1) else none) := by
        have hst : Primrec (fun y : A2 × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
        have hmn : Primrec (fun y : A2 × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.1) :=
          Primrec.fst.comp Primrec.snd
        have hm : Primrec (fun y : A2 × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.1.1) := Primrec.fst.comp hmn
        have hx : Primrec (fun y : A2 × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.2.1) :=
          Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
        have hy : Primrec (fun y : A2 × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.2.2) :=
          Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
        exact Primrec.ite ((Primrec.nat_lt.comp hx hm).and (Primrec.nat_lt.comp hy hm))
          (Primrec.option_some.comp (Primrec.list_cons.comp hmn hst)) (Primrec.const none)
      have hmem : Primrec₂ (fun (x : A2 × S3) (v : (ℕ × ℕ) × ℕ × ℕ) ↦
          if v.2.1 < v.1.1 ∧ v.2.2 < v.1.2 then some (v.1 :: x.1.1.1) else none) := by
        have hst : Primrec (fun y : (A2 × S3) × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.1.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        have hmn : Primrec (fun y : (A2 × S3) × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.1) :=
          Primrec.fst.comp Primrec.snd
        have hm : Primrec (fun y : (A2 × S3) × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.1.1) := Primrec.fst.comp hmn
        have hn : Primrec (fun y : (A2 × S3) × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.1.2) := Primrec.snd.comp hmn
        have hx : Primrec (fun y : (A2 × S3) × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.2.1) :=
          Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
        have hX : Primrec (fun y : (A2 × S3) × ((ℕ × ℕ) × ℕ × ℕ) ↦ y.2.2.2) :=
          Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
        exact Primrec.ite ((Primrec.nat_lt.comp hx hm).and (Primrec.nat_lt.comp hX hn))
          (Primrec.option_some.comp (Primrec.list_cons.comp hmn hst)) (Primrec.const none)
      have hfin_br : Primrec₂ (fun (x : A2 × S3) (i : Fin 4) ↦
          match i with
          | ⟨0, _⟩ => match x.1.1.1 with | [] => none | hd :: tl => some (hd :: tl)
          | ⟨1, _⟩ => match x.1.1.1 with
              | hd₂ :: hd₁ :: tl => if hd₁ = hd₂ then some (hd₁ :: tl) else none
              | _ => none
          | ⟨2, _⟩ => match x.1.1.1 with | (m + 1, n) :: tl => some ((m, n) :: tl) | _ => none
          | ⟨_, _⟩ => match x.1.1.1 with
              | (m, n + 1) :: tl => some ((m, n) :: tl) | _ => none) := by
        have hst : Primrec (fun y : (A2 × S3) × Fin 4 ↦ y.1.1.1.1) :=
          Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        exact hfin4.comp Primrec.snd hst
      have h2r : Primrec₂ (fun (x : A2) (s' : S3) ↦
          match s' with
          | Sum.inl v => if v.2.1 < v.1.1 ∧ v.2.2 < v.1.2 then some (v.1 :: x.1.1) else none
          | Sum.inr i => match i with
            | ⟨0, _⟩ => match x.1.1 with | [] => none | hd :: tl => some (hd :: tl)
            | ⟨1, _⟩ => match x.1.1 with
                | hd₂ :: hd₁ :: tl => if hd₁ = hd₂ then some (hd₁ :: tl) else none
                | _ => none
            | ⟨2, _⟩ => match x.1.1 with | (m + 1, n) :: tl => some ((m, n) :: tl) | _ => none
            | ⟨_, _⟩ => match x.1.1 with
                | (m, n + 1) :: tl => some ((m, n) :: tl) | _ => none) := by
        have h := Primrec.sumCasesOn (α := A2 × S3) Primrec.snd hmem hfin_br
        exact h.of_eq fun ⟨x, s'⟩ ↦ by cases s' <;> rfl
      have h2all := Primrec.sumCasesOn (α := A2) Primrec.snd hlt h2r
      exact h2all.of_eq fun ⟨p, s⟩ ↦ by cases s with | inl _ => rfl | inr s' => cases s' <;> rfl
    have hall := Primrec.sumCasesOn hcode h1 h2
    exact hall.of_eq fun ⟨st, tok⟩ ↦ by cases tok <;> rfl
  have hstepOpt : Primrec₂ (fun (p : Option (List (ℕ × ℕ)) × SMSOToken Ψ) (st : List (ℕ × ℕ)) ↦
      stepValidRPN (some st) p.2) :=
    hsome.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have hfinal := Primrec.option_casesOn
    (α := Option (List (ℕ × ℕ)) × SMSOToken Ψ) (β := List (ℕ × ℕ)) (σ := Option (List (ℕ × ℕ)))
    Primrec.fst (Primrec.const none) hstepOpt
  exact hfinal.of_eq fun ⟨ost, tok⟩ ↦ by cases ost <;> rfl

/-- Validation of reverse-Polish `SMSOFormula` token lists is primitive recursive. -/
theorem primrecPred_validRPN {Ψ : Type*} [Primcodable Ψ] (m n : ℕ) :
    PrimrecPred (fun ts : List (SMSOToken Ψ) ↦ validRPN m n ts = true) := by
  have hstep : Primrec₂ (fun (_ : List (SMSOToken Ψ))
      (p : Option (List (ℕ × ℕ)) × SMSOToken Ψ) ↦ stepValidRPN p.1 p.2) :=
    primrec₂_stepValidRPN.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec (fun ts : List (SMSOToken Ψ) ↦ ts.foldl stepValidRPN (some [])) :=
    Primrec.list_foldl Primrec.id (Primrec.const (some [])) hstep
  exact (Primrec.eq.comp hfold (Primrec.const (some [(m, n)]))).of_eq fun ts ↦ by
    simp [validRPN]

/-- Formula-stack evaluator corresponding 1:1 with `stepValidRPN`. -/
private def stepEvalRPN {Ψ : Type*} :
    Option (List (Σ m n, SMSOFormula Ψ m n)) → SMSOToken Ψ →
      Option (List (Σ m n, SMSOFormula Ψ m n))
  | none, _ => none
  | some st, .guard m n φ x =>
    if hx : x < m then some (⟨m, n, .guard φ ⟨x, hx⟩⟩ :: st) else none
  | some st, .lt m n x y =>
    if hxy : x < m ∧ y < m then some (⟨m, n, .lt ⟨x, hxy.1⟩ ⟨y, hxy.2⟩⟩ :: st) else none
  | some st, .mem m n x X =>
    if hxX : x < m ∧ X < n then some (⟨m, n, .mem ⟨x, hxX.1⟩ ⟨X, hxX.2⟩⟩ :: st) else none
  | some st, .not => match st with
      | [] => none
      | ⟨m, n, φ⟩ :: tl => some (⟨m, n, .not φ⟩ :: tl)
  | some st, .and => match st with
      | ⟨m₂, n₂, ψ⟩ :: ⟨m₁, n₁, φ⟩ :: tl =>
        if h : m₁ = m₂ ∧ n₁ = n₂ then
          some (⟨m₁, n₁, .and φ (h.1.symm ▸ h.2.symm ▸ ψ)⟩ :: tl)
        else none
      | _ => none
  | some st, .ex => match st with
      | ⟨m + 1, n, φ⟩ :: tl => some (⟨m, n, .ex φ⟩ :: tl)
      | _ => none
  | some st, .exSet => match st with
      | ⟨m, n + 1, φ⟩ :: tl => some (⟨m, n, .exSet φ⟩ :: tl)
      | _ => none

private def stackArities {Ψ : Type*} (st : List (Σ m n, SMSOFormula Ψ m n)) : List (ℕ × ℕ) :=
  st.map fun x ↦ (x.1, x.2.1)

private def stackRPN {Ψ : Type*} (st : List (Σ m n, SMSOFormula Ψ m n)) : List (SMSOToken Ψ) :=
  (st.reverse.map fun x ↦ smsoToRPN x.2.2).flatten

private lemma foldl_stepEvalRPN_arities {Ψ : Type*} (ts : List (SMSOToken Ψ))
    (ost : Option (List (Σ m n, SMSOFormula Ψ m n))) :
    (ts.foldl stepEvalRPN ost).map stackArities =
      ts.foldl stepValidRPN (ost.map stackArities) := by
  induction ts generalizing ost with
  | nil => rfl
  | cons tok ts ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    cases ost with
    | none => rfl
    | some st =>
      cases tok with
      | guard m n φ x =>
        simp only [stepEvalRPN, stepValidRPN, Option.map_some]
        split_ifs <;> rfl
      | lt m n x y =>
        simp only [stepEvalRPN, stepValidRPN, Option.map_some]
        split_ifs <;> rfl
      | mem m n x X =>
        simp only [stepEvalRPN, stepValidRPN, Option.map_some]
        split_ifs <;> rfl
      | not =>
        cases st with
        | nil => rfl
        | cons x tl => rcases x with ⟨m, n, φ⟩; rfl
      | and =>
        cases st with
        | nil => rfl
        | cons x₂ rest =>
          cases rest with
          | nil => rfl
          | cons x₁ tl =>
            rcases x₂ with ⟨m₂, n₂, ψ⟩
            rcases x₁ with ⟨m₁, n₁, φ⟩
            simp only [stepEvalRPN, stepValidRPN, stackArities, List.map_cons, Option.map_some,
              Prod.mk.injEq]
            split_ifs <;> rfl
      | ex =>
        cases st with
        | nil => rfl
        | cons x tl =>
          rcases x with ⟨m, n, φ⟩
          cases m <;> rfl
      | exSet =>
        cases st with
        | nil => rfl
        | cons x tl =>
          rcases x with ⟨m, n, φ⟩
          cases n <;> rfl

private lemma foldl_stepEvalRPN_smsoToRPN {Ψ : Type*} {m n : ℕ} (φ : SMSOFormula Ψ m n)
    (st : List (Σ m n, SMSOFormula Ψ m n)) :
    (smsoToRPN φ).foldl stepEvalRPN (some st) = some (⟨m, n, φ⟩ :: st) := by
  induction φ generalizing st with
  | guard φ x => simp [smsoToRPN, stepEvalRPN, x.isLt]
  | lt x y => simp [smsoToRPN, stepEvalRPN, x.isLt, y.isLt]
  | mem x X => simp [smsoToRPN, stepEvalRPN, x.isLt, X.isLt]
  | not φ ih => simp [smsoToRPN, List.foldl_append, ih, stepEvalRPN]
  | and φ ψ ih1 ih2 => simp [smsoToRPN, List.foldl_append, ih1, ih2, stepEvalRPN]
  | ex φ ih => simp [smsoToRPN, List.foldl_append, ih, stepEvalRPN]
  | exSet φ ih => simp [smsoToRPN, List.foldl_append, ih, stepEvalRPN]

private lemma stackRPN_cons {Ψ : Type*} (x : Σ m n, SMSOFormula Ψ m n)
    (st : List (Σ m n, SMSOFormula Ψ m n)) :
    stackRPN (x :: st) = stackRPN st ++ smsoToRPN x.2.2 := by
  simp [stackRPN]

private lemma foldl_stepEvalRPN_stackRPN {Ψ : Type*} (ts : List (SMSOToken Ψ))
    (st st' : List (Σ m n, SMSOFormula Ψ m n))
    (h : ts.foldl stepEvalRPN (some st) = some st') :
    stackRPN st ++ ts = stackRPN st' := by
  induction ts generalizing st with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h; simp
  | cons tok ts ih =>
    simp only [List.foldl_cons] at h
    cases h1 : stepEvalRPN (some st) tok with
    | none =>
      rw [h1] at h
      have hnone : ∀ l : List (SMSOToken Ψ), l.foldl stepEvalRPN none = none := by
        intro l; induction l with | nil => rfl | cons _ _ ih' => exact ih'
      rw [hnone] at h
      cases h
    | some st₁ =>
      rw [h1] at h
      have hrec := ih st₁ h
      have hstep : stackRPN st ++ [tok] = stackRPN st₁ := by
        cases tok with
        | guard m n φ x =>
          simp only [stepEvalRPN] at h1
          split_ifs at h1 with hx
          · cases h1; simp [stackRPN_cons, smsoToRPN]
        | lt m n x y =>
          simp only [stepEvalRPN] at h1
          split_ifs at h1 with hxy
          · cases h1; simp [stackRPN_cons, smsoToRPN]
        | mem m n x X =>
          simp only [stepEvalRPN] at h1
          split_ifs at h1 with hxX
          · cases h1; simp [stackRPN_cons, smsoToRPN]
        | not =>
          cases st with
          | nil => simp [stepEvalRPN] at h1
          | cons a tl =>
            rcases a with ⟨m, n, φ⟩
            simp only [stepEvalRPN, Option.some.injEq] at h1
            subst h1
            simp [stackRPN_cons, smsoToRPN, List.append_assoc]
        | and =>
          cases st with
          | nil => simp [stepEvalRPN] at h1
          | cons a₂ rest =>
            cases rest with
            | nil => simp [stepEvalRPN] at h1
            | cons a₁ tl =>
              rcases a₂ with ⟨m₂, n₂, ψ⟩
              rcases a₁ with ⟨m₁, n₁, φ⟩
              simp only [stepEvalRPN] at h1
              split_ifs at h1 with heq
              · rcases heq with ⟨rfl, rfl⟩
                cases h1
                simp [stackRPN_cons, smsoToRPN, List.append_assoc]
        | ex =>
          cases st with
          | nil => simp [stepEvalRPN] at h1
          | cons a tl =>
            rcases a with ⟨m, n, φ⟩
            cases m with
            | zero => simp [stepEvalRPN] at h1
            | succ m =>
              simp only [stepEvalRPN, Option.some.injEq] at h1
              subst h1
              simp [stackRPN_cons, smsoToRPN, List.append_assoc]
        | exSet =>
          cases st with
          | nil => simp [stepEvalRPN] at h1
          | cons a tl =>
            rcases a with ⟨m, n, φ⟩
            cases n with
            | zero => simp [stepEvalRPN] at h1
            | succ n =>
              simp only [stepEvalRPN, Option.some.injEq] at h1
              subst h1
              simp [stackRPN_cons, smsoToRPN, List.append_assoc]
      calc stackRPN st ++ tok :: ts = (stackRPN st ++ [tok]) ++ ts := by simp
        _ = stackRPN st₁ ++ ts := by rw [hstep]
        _ = stackRPN st' := hrec

private lemma foldl_stepEvalRPN_of_validRPN {Ψ : Type*} {m n : ℕ}
    (ts : List (SMSOToken Ψ)) (hval : validRPN m n ts = true) :
    (ts.foldl stepEvalRPN (some [])).map stackArities = some [(m, n)] := by
  have h1 := foldl_stepEvalRPN_arities ts (some [])
  simp only [Option.map_some, stackArities, List.map_nil] at h1
  have h2 : ts.foldl stepValidRPN (some []) = some [(m, n)] := by
    simpa [validRPN] using hval
  exact h1.trans h2

/-- Decode a validated postfix token list back to an `SMSOFormula Ψ m n`. -/
private def decodeValidRPN {Ψ : Type*} {m n : ℕ}
    (ts : { l : List (SMSOToken Ψ) // validRPN m n l = true }) : SMSOFormula Ψ m n :=
  match h : ts.1.foldl stepEvalRPN (some []) with
  | some [⟨m', n', φ⟩] =>
    have har : m' = m ∧ n' = n := by
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [h] at h1
      simpa [stackArities] using h1
    har.1 ▸ har.2 ▸ φ
  | some [] =>
    False.elim (by
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [h] at h1
      simp [stackArities] at h1)
  | some (_ :: _ :: _) =>
    False.elim (by
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [h] at h1
      simp [stackArities] at h1)
  | none =>
    False.elim (by
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [h] at h1
      simp at h1)

/-- Bijection between `SMSOFormula Ψ m n` and valid reverse-Polish token lists. -/
def smsoEquivRPN (Ψ : Type*) (m n : ℕ) :
    SMSOFormula Ψ m n ≃ { ts : List (SMSOToken Ψ) // validRPN m n ts = true } where
  toFun φ := ⟨smsoToRPN φ, by
    have h1 := foldl_stepEvalRPN_arities (smsoToRPN φ) (some [])
    rw [foldl_stepEvalRPN_smsoToRPN φ []] at h1
    simp only [validRPN, beq_iff_eq]
    simpa [stackArities] using h1.symm⟩
  invFun := decodeValidRPN
  left_inv φ := by
    simp only [decodeValidRPN]
    have hev := foldl_stepEvalRPN_smsoToRPN φ []
    split
    · rename_i m' n' ψ heq
      rw [hev, Option.some.injEq, List.cons.injEq] at heq
      rcases heq with ⟨h1, _⟩
      cases h1
      rfl
    · rename_i heq; rw [hev] at heq; exact absurd heq (by simp)
    · rename_i heq; rw [hev] at heq; exact absurd heq (by simp)
    · rename_i heq; rw [hev] at heq; exact absurd heq (by simp)
  right_inv ts := by
    apply Subtype.ext
    simp only [decodeValidRPN]
    split
    · rename_i m' n' φ heq
      have hst := foldl_stepEvalRPN_stackRPN ts.1 [] [⟨m', n', φ⟩] heq
      have har : m' = m ∧ n' = n := by
        have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
        rw [heq] at h1
        simpa [stackArities] using h1
      rcases har with ⟨rfl, rfl⟩
      simpa [stackRPN] using hst.symm
    · rename_i heq
      exfalso
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [heq] at h1
      simp [stackArities] at h1
    · rename_i heq
      exfalso
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [heq] at h1
      simp [stackArities] at h1
    · rename_i heq
      exfalso
      have h1 := foldl_stepEvalRPN_of_validRPN ts.1 ts.2
      rw [heq] at h1
      simp at h1

/-- Canonical `Primcodable` instance on `SMSOFormula Ψ m n` via reverse-Polish encoding. -/
instance instPrimcodableSMSOFormula {Ψ : Type*} [Primcodable Ψ] {m n : ℕ} :
    Primcodable (SMSOFormula Ψ m n) :=
  @Primcodable.ofEquiv _ (SMSOFormula Ψ m n)
    (Primcodable.subtype (primrecPred_validRPN m n)) (smsoEquivRPN Ψ m n)

/-- Guard substitution on `SMSOToken` preserves primitive recursiveness. -/
theorem primrec₂_smsoToken_mapGuard {α Ψ₁ Ψ₂ : Type*}
    [Primcodable α] [Primcodable Ψ₁] [Primcodable Ψ₂]
    {g : α → Ψ₁ → Ψ₂} (hg : Primrec₂ g) :
    Primrec₂ (fun a (tok : SMSOToken Ψ₁) ↦ tok.mapGuard (g a)) := by
  change Primrec (fun x : α × SMSOToken Ψ₁ ↦ x.2.mapGuard (g x.1))
  rw [← Primrec.of_equiv_iff (e := smsoTokenEquiv Ψ₂)]
  have hcode : Primrec (fun x : α × SMSOToken Ψ₁ ↦ smsoTokenEquiv Ψ₁ x.2) :=
    (Primrec.of_equiv (e := smsoTokenEquiv Ψ₁)).comp Primrec.snd
  have h1 : Primrec₂ (fun (x : α × SMSOToken Ψ₁) (v : (ℕ × ℕ) × Ψ₁ × ℕ) ↦
      (Sum.inl (v.1, g x.1 v.2.1, v.2.2) :
        ((ℕ × ℕ) × Ψ₂ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4)) := by
    have ha : Primrec (fun y : (α × SMSOToken Ψ₁) × ((ℕ × ℕ) × Ψ₁ × ℕ) ↦ y.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hmn : Primrec (fun y : (α × SMSOToken Ψ₁) × ((ℕ × ℕ) × Ψ₁ × ℕ) ↦ y.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hφ : Primrec (fun y : (α × SMSOToken Ψ₁) × ((ℕ × ℕ) × Ψ₁ × ℕ) ↦ y.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hx : Primrec (fun y : (α × SMSOToken Ψ₁) × ((ℕ × ℕ) × Ψ₁ × ℕ) ↦ y.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.sumInl.comp (Primrec.pair hmn (Primrec.pair (hg.comp ha hφ) hx))
  have h2 : Primrec₂ (fun (_ : α × SMSOToken Ψ₁)
      (s : ((ℕ × ℕ) × ℕ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4) ↦
      (Sum.inr s : ((ℕ × ℕ) × Ψ₂ × ℕ) ⊕ ((ℕ × ℕ) × ℕ × ℕ) ⊕
        ((ℕ × ℕ) × ℕ × ℕ) ⊕ Fin 4)) :=
    Primrec.sumInr.comp Primrec.snd
  exact (Primrec.sumCasesOn hcode h1 h2).of_eq fun ⟨_, tok⟩ ↦ by cases tok <;> rfl

/-- A function into `SMSOFormula Ψ m n` is primitive recursive if its reverse-Polish
serialization is primitive recursive. -/
theorem primrec_to_smsoFormula_of_rpn {α Ψ : Type*} [Primcodable α] [Primcodable Ψ]
    {m n : ℕ} {f : α → SMSOFormula Ψ m n} (hf : Primrec (fun a ↦ smsoToRPN (f a))) :
    Primrec f := by
  have h : Primrec (fun a ↦ Encodable.encode (smsoToRPN (f a))) := Primrec.encode_iff.mpr hf
  exact Primrec.encode_iff.mp h

end Encodings

end Papers.arxiv_2209_04244
