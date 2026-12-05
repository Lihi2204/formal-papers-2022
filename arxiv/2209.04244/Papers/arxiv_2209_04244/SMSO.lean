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

public import Papers.arxiv_2209_04244.KSLAClosure

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# Symbolic Monadic Second-Order Logic (`S-MSO`)

This module formalizes Definition 4 (S-MSO syntax and `k`-lookback semantics,
`main.tex:438-470, 1449-1466`), derived logical connectives and position predicates, and the
word-valuation encoding `w_θ` (`main.tex:486-491`) from arXiv:2209.04244.

## Main definitions

* `Papers.arxiv_2209_04244.SMSOFormula`: De Bruijn indexed S-MSO formulas
  `SMSOFormula Ψ m n` with `m` first-order and `n` second-order free variables.
* `Papers.arxiv_2209_04244.SMSOFormula.Realize`: `k`-lookback semantics over valid
  positions `Fin (w.length - k)` (corresponding 1:1 to `[k, |w| - 1]`).
* `Papers.arxiv_2209_04244.SMSOSentence`, `Papers.arxiv_2209_04244.SMSOSentence.language`,
  `Papers.arxiv_2209_04244.SMSOSentence.Satisfiable`: Closed S-MSO sentences and their
  accepted languages over words of length `≥ k + 1`.
* `Papers.arxiv_2209_04244.encodeWord`: Extended word `w_θ ∈ (α × (Fin m → Bool) ×
  (Fin n → Bool))*` encoding a word `w` and valuation `(v, V)`.
-/

public section

namespace Papers.arxiv_2209_04244

/-- Syntax of Symbolic Monadic Second-Order (S-MSO) logic over formula type `Ψ`, indexed by
the numbers `m` of first-order and `n` of second-order free variables (Definition 4,
`main.tex:438-453`). -/
inductive SMSOFormula (Ψ : Type*) : ℕ → ℕ → Type _ where
  /-- Atomic guard predicate `[φ](x)` evaluated on the `(k + 1)`-lookback block ending at `x`. -/
  | guard {m n : ℕ} : Ψ → Fin m → SMSOFormula Ψ m n
  /-- Strict linear order `x < y`. -/
  | lt {m n : ℕ} : Fin m → Fin m → SMSOFormula Ψ m n
  /-- Monadic second-order membership `X(x)`. -/
  | mem {m n : ℕ} : Fin m → Fin n → SMSOFormula Ψ m n
  /-- Negation `¬φ`. -/
  | not {m n : ℕ} : SMSOFormula Ψ m n → SMSOFormula Ψ m n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {m n : ℕ} : SMSOFormula Ψ m n → SMSOFormula Ψ m n → SMSOFormula Ψ m n
  /-- First-order existential quantification `∃ x, φ`. -/
  | ex {m n : ℕ} : SMSOFormula Ψ (m + 1) n → SMSOFormula Ψ m n
  /-- Second-order existential quantification `∃ X, φ`. -/
  | exSet {m n : ℕ} : SMSOFormula Ψ m (n + 1) → SMSOFormula Ψ m n

/-- An S-MSO sentence has no free first-order or second-order variables. -/
abbrev SMSOSentence (Ψ : Type*) := SMSOFormula Ψ 0 0

namespace SMSOFormula

variable {α Ψ : Type*} {k m n : ℕ}

/-- `k`-lookback semantics of S-MSO formulas over a list of `(k + 1)`-lookback blocks `bs`
(Appendix A, `main.tex:1449-1466`). Position `t : Fin bs.length` corresponds to stream index
`k + t.val ∈ [k, |w| - 1]`. -/
def RealizeBlocks (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) :
    {m n : ℕ} → SMSOFormula Ψ m n → (Fin m → Fin bs.length) →
      (Fin n → Set (Fin bs.length)) → Prop
  | _, _, .guard φ x, v, _ => 𝒜.models (bs[(v x).val]'(v x).isLt) φ
  | _, _, .lt x y, v, _ => v x < v y
  | _, _, .mem x X, v, V => v x ∈ V X
  | _, _, .not φ, v, V => ¬ RealizeBlocks 𝒜 bs φ v V
  | _, _, .and φ ψ, v, V => RealizeBlocks 𝒜 bs φ v V ∧ RealizeBlocks 𝒜 bs ψ v V
  | _, _, .ex φ, v, V => ∃ i : Fin bs.length, RealizeBlocks 𝒜 bs φ (Fin.snoc v i) V
  | _, _, .exSet φ, v, V => ∃ S : Set (Fin bs.length), RealizeBlocks 𝒜 bs φ v (Fin.snoc V S)

/-- `k`-lookback semantics of S-MSO on a finite word `w : List α` (`main.tex:460-470,
1449-1466`). -/
def Realize (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (w : List α)
    (φ : SMSOFormula Ψ m n) (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length)) : Prop :=
  φ.RealizeBlocks 𝒜 (blockList k w) v V

/-- Characterization of `Realize` in terms of `RealizeBlocks`. -/
theorem realize_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (w : List α)
    (φ : SMSOFormula Ψ m n) (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length)) :
    φ.Realize 𝒜 w v V ↔ φ.RealizeBlocks 𝒜 (blockList k w) v V :=
  Iff.rfl

/-- Congruence of `RealizeBlocks` across equal block lists and index-equal valuations,
avoiding `Fin.cast` rewrites. -/
theorem realizeBlocks_congr (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (φ : SMSOFormula Ψ m n)
    {bs₁ bs₂ : List (Fin (k + 1) → α)} (hbs : bs₁ = bs₂)
    {v₁ : Fin m → Fin bs₁.length} {v₂ : Fin m → Fin bs₂.length}
    (hv : ∀ x, (v₁ x).val = (v₂ x).val)
    {V₁ : Fin n → Set (Fin bs₁.length)} {V₂ : Fin n → Set (Fin bs₂.length)}
    (hV : ∀ X (t₁ : Fin bs₁.length) (t₂ : Fin bs₂.length),
      t₁.val = t₂.val → (t₁ ∈ V₁ X ↔ t₂ ∈ V₂ X)) :
    φ.RealizeBlocks 𝒜 bs₁ v₁ V₁ ↔ φ.RealizeBlocks 𝒜 bs₂ v₂ V₂ := by
  subst hbs
  have hvEq : v₁ = v₂ := funext fun x ↦ Fin.ext (hv x)
  have hVEq : V₁ = V₂ := funext fun X ↦ Set.ext fun t ↦ hV X t t rfl
  rw [hvEq, hVEq]

/-- Semantics of `.guard`. -/
@[simp]
theorem realizeBlocks_guard (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : Ψ) (x : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (guard φ x : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔
      𝒜.models (bs[(v x).val]'(v x).isLt) φ :=
  Iff.rfl

/-- Semantics of `.lt`. -/
@[simp]
theorem realizeBlocks_lt (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (lt x y : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ v x < v y :=
  Iff.rfl

/-- Semantics of `.mem`. -/
@[simp]
theorem realizeBlocks_mem (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x : Fin m) (X : Fin n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (mem x X : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ v x ∈ V X :=
  Iff.rfl

/-- Semantics of `.not`. -/
@[simp]
theorem realizeBlocks_not (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : SMSOFormula Ψ m n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (not φ).RealizeBlocks 𝒜 bs v V ↔ ¬ φ.RealizeBlocks 𝒜 bs v V :=
  Iff.rfl

/-- Semantics of `.and`. -/
@[simp]
theorem realizeBlocks_and (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ ψ : SMSOFormula Ψ m n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (and φ ψ).RealizeBlocks 𝒜 bs v V ↔
      φ.RealizeBlocks 𝒜 bs v V ∧ ψ.RealizeBlocks 𝒜 bs v V :=
  Iff.rfl

/-- Semantics of `.ex`. -/
@[simp]
theorem realizeBlocks_ex (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : SMSOFormula Ψ (m + 1) n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (ex φ).RealizeBlocks 𝒜 bs v V ↔
      ∃ i : Fin bs.length, φ.RealizeBlocks 𝒜 bs (Fin.snoc v i) V :=
  Iff.rfl

/-- Semantics of `.exSet`. -/
@[simp]
theorem realizeBlocks_exSet (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : SMSOFormula Ψ m (n + 1))
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (exSet φ).RealizeBlocks 𝒜 bs v V ↔
      ∃ S : Set (Fin bs.length), φ.RealizeBlocks 𝒜 bs v (Fin.snoc V S) :=
  Iff.rfl

/-! ### Derived Connectives and Position Predicates -/

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : SMSOFormula Ψ m n) : SMSOFormula Ψ m n :=
  .not (.and (.not φ) (.not ψ))

/-- Implication `φ → ψ`. -/
def imp (φ ψ : SMSOFormula Ψ m n) : SMSOFormula Ψ m n :=
  .not (.and φ (.not ψ))

/-- Universal first-order quantifier `∀ x, φ`. -/
def all (φ : SMSOFormula Ψ (m + 1) n) : SMSOFormula Ψ m n :=
  .not (.ex (.not φ))

/-- Universal second-order quantifier `∀ X, φ`. -/
def allSet (φ : SMSOFormula Ψ m (n + 1)) : SMSOFormula Ψ m n :=
  .not (.exSet (.not φ))

/-- Equality `x = y` derived from `<`. -/
def eq (x y : Fin m) : SMSOFormula Ψ m n :=
  .and (.not (.lt x y)) (.not (.lt y x))

/-- Ordering `x ≤ y` derived from `<`. -/
def le (x y : Fin m) : SMSOFormula Ψ m n :=
  .not (.lt y x)

/-- Formula `⊥` valid on no valuation (`∃ x, x < x` is always false). -/
def bot : SMSOFormula Ψ m n :=
  .ex (.lt (Fin.last m) (Fin.last m))

/-- Formula `⊤` valid on every valuation. -/
def top : SMSOFormula Ψ m n :=
  .not bot

/-- `first x`: `x` is the first valid lookback position (`0 : Fin bs.length`). -/
def first (x : Fin m) : SMSOFormula Ψ m n :=
  .not (.ex (.lt (Fin.last m) x.castSucc))

/-- `last x`: `x` is the last valid lookback position (`bs.length - 1`). -/
def last (x : Fin m) : SMSOFormula Ψ m n :=
  .not (.ex (.lt x.castSucc (Fin.last m)))

/-- `succ x y`: `y` is the immediate successor of `x` (`y = x + 1`). -/
def succ (x y : Fin m) : SMSOFormula Ψ m n :=
  .and (.lt x y) (.not (.ex (.and (.lt x.castSucc (Fin.last m)) (.lt (Fin.last m) y.castSucc))))

/-- Finite conjunction over a list of formulas. -/
def bigAnd : List (SMSOFormula Ψ m n) → SMSOFormula Ψ m n
  | [] => top
  | φ :: l => .and φ (bigAnd l)

/-- Finite disjunction over a list of formulas. -/
def bigOr : List (SMSOFormula Ψ m n) → SMSOFormula Ψ m n
  | [] => bot
  | φ :: l => or φ (bigOr l)

/-- Existentially quantify `r` second-order variables. -/
def exSets : {r : ℕ} → SMSOFormula Ψ m r → SMSOFormula Ψ m 0
  | 0, φ => φ
  | _ + 1, φ => exSets (.exSet φ)

/-- Uniform substitution of atomic guards in an S-MSO formula. -/
@[expose] def mapGuard {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) :
    {m n : ℕ} → SMSOFormula Ψ₁ m n → SMSOFormula Ψ₂ m n
  | _, _, .guard φ x => .guard (f φ) x
  | _, _, .lt x y => .lt x y
  | _, _, .mem x X => .mem x X
  | _, _, .not φ => .not (mapGuard f φ)
  | _, _, .and φ ψ => .and (mapGuard f φ) (mapGuard f ψ)
  | _, _, .ex φ => .ex (mapGuard f φ)
  | _, _, .exSet φ => .exSet (mapGuard f φ)

/-- `mapGuard` on `.guard`. -/
theorem mapGuard_guard {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ : Ψ₁) (x : Fin m) :
    mapGuard f (.guard φ x : SMSOFormula Ψ₁ m n) = .guard (f φ) x :=
  rfl

/-- `mapGuard` on `.lt`. -/
theorem mapGuard_lt {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (x y : Fin m) :
    mapGuard f (.lt x y : SMSOFormula Ψ₁ m n) = .lt x y :=
  rfl

/-- `mapGuard` on `.mem`. -/
theorem mapGuard_mem {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (x : Fin m) (X : Fin n) :
    mapGuard f (.mem x X : SMSOFormula Ψ₁ m n) = .mem x X :=
  rfl

/-- `mapGuard` on `.not`. -/
theorem mapGuard_not {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ : SMSOFormula Ψ₁ m n) :
    mapGuard f (.not φ) = .not (mapGuard f φ) :=
  rfl

/-- `mapGuard` on `.and`. -/
theorem mapGuard_and {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ ψ : SMSOFormula Ψ₁ m n) :
    mapGuard f (.and φ ψ) = .and (mapGuard f φ) (mapGuard f ψ) :=
  rfl

/-- `mapGuard` on `.ex`. -/
theorem mapGuard_ex {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ : SMSOFormula Ψ₁ (m + 1) n) :
    mapGuard f (.ex φ) = .ex (mapGuard f φ) :=
  rfl

/-- `mapGuard` on `.exSet`. -/
theorem mapGuard_exSet {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ : SMSOFormula Ψ₁ m (n + 1)) :
    mapGuard f (.exSet φ) = .exSet (mapGuard f φ) :=
  rfl

/-- `mapGuard` preserves `or`. -/
theorem mapGuard_or {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ ψ : SMSOFormula Ψ₁ m n) :
    mapGuard f (or φ ψ) = or (mapGuard f φ) (mapGuard f ψ) := by
  rfl

/-- `mapGuard` preserves `imp`. -/
theorem mapGuard_imp {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ ψ : SMSOFormula Ψ₁ m n) :
    mapGuard f (imp φ ψ) = imp (mapGuard f φ) (mapGuard f ψ) := by
  rfl

/-- `mapGuard` preserves `all`. -/
theorem mapGuard_all {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (φ : SMSOFormula Ψ₁ (m + 1) n) :
    mapGuard f (all φ) = all (mapGuard f φ) := by
  rfl

/-- `mapGuard` preserves `first`. -/
theorem mapGuard_first {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (x : Fin m) :
    mapGuard f (first (Ψ := Ψ₁) (n := n) x) = first x := by
  rfl

/-- `mapGuard` preserves `last`. -/
theorem mapGuard_last {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (x : Fin m) :
    mapGuard f (last (Ψ := Ψ₁) (n := n) x) = last x := by
  rfl

/-- `mapGuard` preserves `succ`. -/
theorem mapGuard_succ {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (x y : Fin m) :
    mapGuard f (succ (Ψ := Ψ₁) (n := n) x y) = succ x y := by
  rfl

/-- `mapGuard` distributes over `bigAnd`. -/
theorem mapGuard_bigAnd {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (l : List (SMSOFormula Ψ₁ m n)) :
    mapGuard f (bigAnd l) = bigAnd (l.map (mapGuard f)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [bigAnd, mapGuard, ih]

/-- `mapGuard` distributes over `bigOr`. -/
theorem mapGuard_bigOr {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) (l : List (SMSOFormula Ψ₁ m n)) :
    mapGuard f (bigOr l) = bigOr (l.map (mapGuard f)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [bigOr, mapGuard_or, ih]

/-- `mapGuard` commutes with `exSets`. -/
theorem mapGuard_exSets {Ψ₁ Ψ₂ : Type*} (f : Ψ₁ → Ψ₂) {r : ℕ} (φ : SMSOFormula Ψ₁ m r) :
    mapGuard f (exSets φ) = exSets (mapGuard f φ) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih (.exSet φ)

/-- Semantics of `or`. -/
theorem realizeBlocks_or (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ ψ : SMSOFormula Ψ m n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (or φ ψ).RealizeBlocks 𝒜 bs v V ↔
      φ.RealizeBlocks 𝒜 bs v V ∨ ψ.RealizeBlocks 𝒜 bs v V := by
  simp only [or, realizeBlocks_not, realizeBlocks_and]
  tauto

/-- Semantics of `imp`. -/
theorem realizeBlocks_imp (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ ψ : SMSOFormula Ψ m n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (imp φ ψ).RealizeBlocks 𝒜 bs v V ↔
      (φ.RealizeBlocks 𝒜 bs v V → ψ.RealizeBlocks 𝒜 bs v V) := by
  simp only [imp, realizeBlocks_not, realizeBlocks_and]
  tauto

/-- Semantics of `all`. -/
theorem realizeBlocks_all (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : SMSOFormula Ψ (m + 1) n)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (all φ).RealizeBlocks 𝒜 bs v V ↔
      ∀ i : Fin bs.length, φ.RealizeBlocks 𝒜 bs (Fin.snoc v i) V := by
  simp [all]

/-- Semantics of `allSet`. -/
theorem realizeBlocks_allSet (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (φ : SMSOFormula Ψ m (n + 1))
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (allSet φ).RealizeBlocks 𝒜 bs v V ↔
      ∀ S : Set (Fin bs.length), φ.RealizeBlocks 𝒜 bs v (Fin.snoc V S) := by
  simp [allSet]

/-- Semantics of `eq`. -/
theorem realizeBlocks_eq (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (eq x y : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ v x = v y := by
  simp only [eq, realizeBlocks_and, realizeBlocks_not, realizeBlocks_lt, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨le_of_eq h.symm, le_of_eq h⟩⟩

/-- Semantics of `le`. -/
theorem realizeBlocks_le (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (le x y : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ v x ≤ v y := by
  simp [le]

/-- Semantics of `bot`. -/
theorem realizeBlocks_bot (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α))
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    ¬ (bot : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V := by
  simp [bot]

/-- Semantics of `top`. -/
theorem realizeBlocks_top (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α))
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (top : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V := by
  simpa [top] using realizeBlocks_bot 𝒜 bs v V

/-- Semantics of `first`. -/
theorem realizeBlocks_first (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (first x : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ (v x).val = 0 := by
  simp only [first, realizeBlocks_not, realizeBlocks_ex, realizeBlocks_lt, Fin.snoc_last,
    Fin.snoc_castSucc, not_exists, not_lt]
  constructor
  · intro h
    have h0 := h ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (v x).isLt⟩
    exact Nat.le_zero.mp h0
  · intro h i
    change (v x).val ≤ i.val
    omega

/-- Semantics of `last`. -/
theorem realizeBlocks_last (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (last x : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ (v x).val + 1 = bs.length := by
  simp only [last, realizeBlocks_not, realizeBlocks_ex, realizeBlocks_lt, Fin.snoc_last,
    Fin.snoc_castSucc, not_exists, not_lt]
  constructor
  · intro h
    have hpos : 0 < bs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (v x).isLt
    have hmax := h ⟨bs.length - 1, by omega⟩
    change bs.length - 1 ≤ (v x).val at hmax
    have hlt := (v x).isLt
    omega
  · intro h i
    change i.val ≤ (v x).val
    have hlt := i.isLt
    omega

/-- Semantics of `succ`. -/
theorem realizeBlocks_succ (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (x y : Fin m)
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (succ x y : SMSOFormula Ψ m n).RealizeBlocks 𝒜 bs v V ↔ (v y).val = (v x).val + 1 := by
  simp only [succ, realizeBlocks_and, realizeBlocks_lt, realizeBlocks_not, realizeBlocks_ex,
    Fin.snoc_castSucc, Fin.snoc_last, not_exists]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt' : (v x).val < (v y).val := hlt
    have hmid : (v x).val + 1 < (v y).val := by omega
    have hlt_len : (v x).val + 1 < bs.length := lt_trans hmid (v y).isLt
    exact hno ⟨(v x).val + 1, hlt_len⟩ ⟨by change (v x).val < (v x).val + 1; omega, hmid⟩
  · intro h
    refine ⟨by change (v x).val < (v y).val; omega, ?_⟩
    rintro z ⟨h1, h2⟩
    have h1' : (v x).val < z.val := h1
    have h2' : z.val < (v y).val := h2
    omega

/-- Semantics of `bigAnd`. -/
theorem realizeBlocks_bigAnd (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (l : List (SMSOFormula Ψ m n))
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (bigAnd l).RealizeBlocks 𝒜 bs v V ↔ ∀ φ ∈ l, φ.RealizeBlocks 𝒜 bs v V := by
  induction l with
  | nil => simp [bigAnd, realizeBlocks_top]
  | cons φ l ih => simp [bigAnd, ih]

/-- Semantics of `bigOr`. -/
theorem realizeBlocks_bigOr (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) (l : List (SMSOFormula Ψ m n))
    (v : Fin m → Fin bs.length) (V : Fin n → Set (Fin bs.length)) :
    (bigOr l).RealizeBlocks 𝒜 bs v V ↔ ∃ φ ∈ l, φ.RealizeBlocks 𝒜 bs v V := by
  induction l with
  | nil => simp [bigOr, realizeBlocks_bot]
  | cons φ l ih => simp [bigOr, realizeBlocks_or, ih]

/-- Semantics of `exSets`. -/
theorem realizeBlocks_exSets (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ)
    (bs : List (Fin (k + 1) → α)) {r : ℕ} (φ : SMSOFormula Ψ m r)
    (v : Fin m → Fin bs.length) (V : Fin 0 → Set (Fin bs.length)) :
    (exSets φ).RealizeBlocks 𝒜 bs v V ↔
      ∃ W : Fin r → Set (Fin bs.length), φ.RealizeBlocks 𝒜 bs v W := by
  induction r with
  | zero =>
    constructor
    · intro h
      exact ⟨V, h⟩
    · rintro ⟨W, hW⟩
      have hEq : W = V := funext fun i ↦ Fin.elim0 i
      exact hEq ▸ hW
  | succ r ih =>
    rw [exSets, ih]
    constructor
    · rintro ⟨W, S, h⟩
      exact ⟨Fin.snoc W S, h⟩
    · rintro ⟨W, h⟩
      refine ⟨Fin.init W, W (Fin.last r), ?_⟩
      simpa [Fin.snoc_init_self] using h

end SMSOFormula

/-! ### S-MSO Sentence Languages and Satisfiability -/

namespace SMSOSentence

variable {α Ψ : Type*} {k : ℕ}

/-- Language defined by an S-MSO sentence `φ`: words of length `≥ k + 1` satisfying `φ`
(`main.tex:502-508`). -/
def language (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : SMSOSentence Ψ) : Set (List α) :=
  { w : List α | k + 1 ≤ w.length ∧ φ.Realize 𝒜 w Fin.elim0 Fin.elim0 }

/-- Characterization of `SMSOSentence.language`. -/
theorem mem_language_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : SMSOSentence Ψ)
    (w : List α) :
    w ∈ language 𝒜 φ ↔ k + 1 ≤ w.length ∧ φ.Realize 𝒜 w Fin.elim0 Fin.elim0 :=
  Iff.rfl

/-- Satisfiability of an S-MSO sentence over words of length `≥ k + 1` (`main.tex:515-518`). -/
def Satisfiable (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : SMSOSentence Ψ) : Prop :=
  (language 𝒜 φ).Nonempty

/-- Unfolding characterization of `SMSOSentence.Satisfiable`. -/
theorem satisfiable_iff (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) (φ : SMSOSentence Ψ) :
    Satisfiable 𝒜 φ ↔ (language 𝒜 φ).Nonempty :=
  Iff.rfl

end SMSOSentence

/-! ### Word-Valuation Encoding `w_θ` (Definition 5, `main.tex:486-491`) -/

section Encoding

variable {α : Type*}

/-- Encoded word `w_θ ∈ (α × (Fin m → Bool) × (Fin n → Bool))*` corresponding to `w` and
valuation `(v, V)` on the valid lookback positions `[k, |w| - 1]` (`main.tex:486-491`). -/
noncomputable def encodeWord (k : ℕ) {m n : ℕ} (w : List α)
    (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length)) :
    List (α × (Fin m → Bool) × (Fin n → Bool)) := by
  classical
  exact List.ofFn (fun i : Fin w.length ↦
    (w[i],
      fun x ↦ if _h : k ≤ i.val then decide ((v x).val = i.val - k) else false,
      fun X ↦ if h : k ≤ i.val then
        decide ((⟨i.val - k, by rw [length_blockList]; omega⟩ : Fin (blockList k w).length) ∈ V X)
      else false))

/-- Length of `encodeWord`. -/
theorem length_encodeWord (k : ℕ) {m n : ℕ} (w : List α)
    (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length)) :
    (encodeWord k w v V).length = w.length := by
  classical
  simp [encodeWord]

/-- First projection of `encodeWord` recovers `w`. -/
theorem map_fst_encodeWord (k : ℕ) {m n : ℕ} (w : List α)
    (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length)) :
    (encodeWord k w v V).map Prod.fst = w := by
  classical
  apply List.ext_getElem
  · simp [encodeWord]
  · intro i h₁ h₂
    simp [encodeWord]

/-- Lookback block `t` of `encodeWord k w v V` has base block `(blockList k w)[t]` and
current-position tags encoding `v x = t` and `t ∈ V X`. -/
theorem blockList_encodeWord_tag (k : ℕ) {m n : ℕ} (w : List α)
    (v : Fin m → Fin (blockList k w).length)
    (V : Fin n → Set (Fin (blockList k w).length))
    (t : Fin (blockList k w).length) :
    let ht : t.val < (blockList k (encodeWord k w v V)).length := by
      have hlen : (blockList k (encodeWord k w v V)).length = (blockList k w).length := by
        simp only [length_blockList, length_encodeWord]
      have hlt := t.isLt
      omega
    let b := (blockList k (encodeWord k w v V))[t.val]'ht
    (fun j ↦ (b j).1) = (blockList k w)[t.val]'t.isLt ∧
      (∀ x : Fin m, (b (Fin.last k)).2.1 x = true ↔ v x = t) ∧
      (∀ X : Fin n, (b (Fin.last k)).2.2 X = true ↔ t ∈ V X) := by
  classical
  intro ht b
  refine ⟨?_, ?_, ?_⟩
  · funext j
    simp only [b]
    rw [getElem_blockList, getElem_blockList]
    simp [encodeWord]
  · intro x
    simp only [b]
    rw [getElem_blockList]
    have hge : k ≤ t.val + k := Nat.le_add_left k t.val
    have hsub : t.val + k - k = t.val := Nat.add_sub_cancel t.val k
    simp only [encodeWord, List.getElem_ofFn, Fin.val_last, hge, ↓reduceDIte, hsub,
      decide_eq_true_eq]
    exact Fin.ext_iff.symm
  · intro X
    simp only [b]
    rw [getElem_blockList]
    have hge : k ≤ t.val + k := Nat.le_add_left k t.val
    have hsub : t.val + k - k = t.val := Nat.add_sub_cancel t.val k
    simp only [encodeWord, List.getElem_ofFn, Fin.val_last, hge, ↓reduceDIte,
      decide_eq_true_eq]
    have hfin : (⟨t.val + k - k, by simp [hsub]⟩ :
        Fin (blockList k w).length) = t := Fin.ext hsub
    rw [hfin]

end Encoding

end Papers.arxiv_2209_04244
