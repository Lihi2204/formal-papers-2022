module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentina N. Aleeva, Rifkhat Zh. Aleev,
   "Parallelism Resource of Numerical Algorithms. Version 1", arXiv:2207.11915 (v1),
   https://arxiv.org/abs/2207.11915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Expressions, Nesting Levels, Chains, Doubling Scheme, and Partial Evaluation

This module formalizes Subsection 2.1 of Valentina N. Aleeva and Rifkhat Zh. Aleev,
*"Parallelism Resource of Numerical Algorithms. Version 1"* (`arXiv:2207.11915v1`), under standard
Lean axioms: syntactic expressions over a variable set $B$ and operations $Q$, nesting levels
$T^w$, proper subexpressions, operation counts $O_r^w$ and operation subexpressions at nesting
level $r$, sequential and balanced doubling-scheme chains, real variable interpretations, and
partial real and boolean expression evaluation.

## Main declarations

* `Papers.«arxiv-2207.11915».UnaryOp`, `Papers.«arxiv-2207.11915».BinaryOp`,
  `Papers.«arxiv-2207.11915».QExpr`, `Papers.«arxiv-2207.11915».nestingLevel`,
  `Papers.«arxiv-2207.11915».subexprs`, `Papers.«arxiv-2207.11915».opsAtLevel`,
  `Papers.«arxiv-2207.11915».opSubexprsAtLevel`, `Papers.«arxiv-2207.11915».opsAbove`:
  expression syntax, nesting level $T^w$, subexpressions, and level-$r$ operation counts/nodes.
* `Papers.«arxiv-2207.11915».seqChain`, `Papers.«arxiv-2207.11915».doublingStep`,
  `Papers.«arxiv-2207.11915».doublingChain`, `Papers.«arxiv-2207.11915».doublingChainNestingLevel`,
  `Papers.«arxiv-2207.11915».seqChainNestingLevel`,
  `Papers.«arxiv-2207.11915».nestingLevel_doublingChain_of_uniform`,
  `Papers.«arxiv-2207.11915».nestingLevel_doublingChain_le`,
  `Papers.«arxiv-2207.11915».opsAtLevel_doublingChain_of_le_nestingLevel`,
  `Papers.«arxiv-2207.11915».opsAtLevel_doublingChain_le_sub_one`,
  `Papers.«arxiv-2207.11915».nestingLevel_seqChain_of_uniform`:
  sequential and doubling-scheme chains and their exact nesting-level and operation-count laws.
* `Papers.«arxiv-2207.11915».Interp`, `Papers.«arxiv-2207.11915».evalReal`,
  `Papers.«arxiv-2207.11915».evalBool`, `Papers.«arxiv-2207.11915».evalVal`,
  `Papers.«arxiv-2207.11915».evalReal_doublingChain_add`,
  `Papers.«arxiv-2207.11915».evalBool_doublingChain_and`:
  interpretations into $\mathbb{R}$, partial evaluation, and semantic evaluation of chains.

## Source correspondence

* Section 2, Subsection 2.1 (`\label{s:Qdet}`, `\label{ex:exp}`, `\label{ex:valexp}`,
  lines 121–224 of `AleevaAleevV1.tex`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11915

/-! ### Subsection 2.1: Operations, Expressions, Nesting Levels, and Operation Counts -/

/-- Unary operations in $Q$: arithmetic negation, absolute value, logical negation, and
square root. -/
inductive UnaryOp : Type | neg | abs | not | sqrt deriving DecidableEq, Repr

/-- Binary operations in $Q$: arithmetic, logical, and comparison operations. -/
inductive BinaryOp : Type
  | add | sub | mul | div | or | and | eq | lt | le | gt | ge | ne
  deriving DecidableEq, Repr

/-- Associative binary operations in $Q$ ($+, \cdot, \vee, \wedge$) that can form chains. -/
def BinaryOp.isAssociative : BinaryOp → Bool
  | .add | .mul | .or | .and => true | _ => false

@[simp] theorem BinaryOp.isAssociative_add : BinaryOp.add.isAssociative = true := rfl
@[simp] theorem BinaryOp.isAssociative_mul : BinaryOp.mul.isAssociative = true := rfl
@[simp] theorem BinaryOp.isAssociative_or : BinaryOp.or.isAssociative = true := rfl
@[simp] theorem BinaryOp.isAssociative_and : BinaryOp.and.isAssociative = true := rfl

/-- Syntactic expressions over a variable set $B$ and $0$-ary, unary, and binary operations $Q$. -/
inductive QExpr (B : Type*) : Type _
  | const (c : ℝ) | boolConst (b : Bool) | var (b : B)
  | paren (w : QExpr B) | unary (f : UnaryOp) (w : QExpr B)
  | binary (g : BinaryOp) (w v : QExpr B)

/-- Nesting level $T^w$ of an expression $w$. -/
def nestingLevel {B : Type*} : QExpr B → ℕ
  | .const _ | .boolConst _ | .var _ => 0
  | .paren w => nestingLevel w
  | .unary _ w => nestingLevel w + 1
  | .binary _ w v => max (nestingLevel w) (nestingLevel v) + 1

/-- Dot-notation alias for `nestingLevel` in the `QExpr` namespace. -/
abbrev QExpr.nestingLevel {B : Type*} : QExpr B → ℕ := Papers.arxiv_2207_11915.nestingLevel

@[simp] theorem nestingLevel_const {B : Type*} (c : ℝ) :
    nestingLevel (.const c : QExpr B) = 0 := rfl
@[simp] theorem nestingLevel_boolConst {B : Type*} (b : Bool) :
    nestingLevel (.boolConst b : QExpr B) = 0 := rfl
@[simp] theorem nestingLevel_var {B : Type*} (b : B) :
    nestingLevel (.var b : QExpr B) = 0 := rfl
@[simp] theorem nestingLevel_paren {B : Type*} (w : QExpr B) :
    nestingLevel (.paren w) = nestingLevel w := rfl
@[simp] theorem nestingLevel_unary {B : Type*} (f : UnaryOp) (w : QExpr B) :
    nestingLevel (.unary f w) = nestingLevel w + 1 := rfl
@[simp] theorem nestingLevel_binary {B : Type*} (g : BinaryOp) (w v : QExpr B) :
    nestingLevel (.binary g w v) = max (nestingLevel w) (nestingLevel v) + 1 := rfl

/-- Proper subexpressions of an expression $w$ in preorder traversal. -/
def subexprs {B : Type*} : QExpr B → List (QExpr B)
  | .const _ | .boolConst _ | .var _ => []
  | .paren w | .unary _ w => w :: subexprs w
  | .binary _ w v => w :: v :: (subexprs w ++ subexprs v)

/-- Dot-notation alias for `subexprs` in the `QExpr` namespace. -/
abbrev QExpr.subexprs {B : Type*} : QExpr B → List (QExpr B) := Papers.arxiv_2207_11915.subexprs

@[simp] theorem subexprs_const {B : Type*} (c : ℝ) : subexprs (.const c : QExpr B) = [] := rfl
@[simp] theorem subexprs_boolConst {B : Type*} (b : Bool) :
    subexprs (.boolConst b : QExpr B) = [] := rfl
@[simp] theorem subexprs_var {B : Type*} (b : B) : subexprs (.var b : QExpr B) = [] := rfl
@[simp] theorem subexprs_paren {B : Type*} (w : QExpr B) :
    subexprs (.paren w) = w :: subexprs w := rfl
@[simp] theorem subexprs_unary {B : Type*} (f : UnaryOp) (w : QExpr B) :
    subexprs (.unary f w) = w :: subexprs w := rfl
@[simp] theorem subexprs_binary {B : Type*} (g : BinaryOp) (w v : QExpr B) :
    subexprs (.binary g w v) = w :: v :: (subexprs w ++ subexprs v) := rfl

/-- Number of operations $O_r^w$ of nesting level $r$ in an expression $w$. -/
def opsAtLevel {B : Type*} (r : ℕ) : QExpr B → ℕ
  | .const _ | .boolConst _ | .var _ => 0
  | .paren w => opsAtLevel r w
  | .unary _ w => opsAtLevel r w + (if r = nestingLevel w + 1 then 1 else 0)
  | .binary _ w v =>
      opsAtLevel r w + opsAtLevel r v +
        (if r = max (nestingLevel w) (nestingLevel v) + 1 then 1 else 0)

/-- Dot-notation alias for `opsAtLevel` in the `QExpr` namespace. -/
abbrev QExpr.opsAtLevel {B : Type*} (r : ℕ) : QExpr B → ℕ := Papers.arxiv_2207_11915.opsAtLevel r

@[simp] theorem opsAtLevel_const {B : Type*} (r : ℕ) (c : ℝ) :
    opsAtLevel r (.const c : QExpr B) = 0 := rfl
@[simp] theorem opsAtLevel_boolConst {B : Type*} (r : ℕ) (b : Bool) :
    opsAtLevel r (.boolConst b : QExpr B) = 0 := rfl
@[simp] theorem opsAtLevel_var {B : Type*} (r : ℕ) (b : B) :
    opsAtLevel r (.var b : QExpr B) = 0 := rfl
@[simp] theorem opsAtLevel_paren {B : Type*} (r : ℕ) (w : QExpr B) :
    opsAtLevel r (.paren w) = opsAtLevel r w := rfl
@[simp] theorem opsAtLevel_unary {B : Type*} (r : ℕ) (f : UnaryOp) (w : QExpr B) :
    opsAtLevel r (.unary f w) =
      opsAtLevel r w + (if r = nestingLevel w + 1 then 1 else 0) := rfl
@[simp] theorem opsAtLevel_binary {B : Type*} (r : ℕ) (g : BinaryOp) (w v : QExpr B) :
    opsAtLevel r (.binary g w v) =
      opsAtLevel r w + opsAtLevel r v +
        (if r = max (nestingLevel w) (nestingLevel v) + 1 then 1 else 0) := rfl

/-- No unary or binary operation has nesting level $0$, so $O_0^w = 0$ for every expression $w$. -/
@[simp] theorem opsAtLevel_zero {B : Type*} (w : QExpr B) : opsAtLevel 0 w = 0 := by
  induction w with
  | const _ | boolConst _ | var _ => rfl
  | paren w ih => exact ih
  | unary f w ih => simp [ih]
  | binary g w v ihw ihv => simp [ihw, ihv]

/-- Every operation in $w$ occurs at a nesting level at most $T^w$, so $O_r^w = 0$ if $T^w < r$. -/
theorem opsAtLevel_eq_zero_of_gt {B : Type*} {r : ℕ} {w : QExpr B}
    (h : nestingLevel w < r) : opsAtLevel r w = 0 := by
  induction w with
  | const _ | boolConst _ | var _ => rfl
  | paren w ih => exact ih h
  | unary f w ih =>
      simp only [nestingLevel_unary] at h
      have hw : nestingLevel w < r := by omega
      have hne : r ≠ nestingLevel w + 1 := by omega
      simp [ih hw, hne]
  | binary g w v ihw ihv =>
      simp only [nestingLevel_binary] at h
      have hmax : max (nestingLevel w) (nestingLevel v) < r := by omega
      have hne : r ≠ max (nestingLevel w) (nestingLevel v) + 1 := by omega
      simp [ihw (lt_of_le_of_lt (le_max_left _ _) hmax),
        ihv (lt_of_le_of_lt (le_max_right _ _) hmax), hne]

/-- Every expression $w$ of positive nesting level $T^w > 0$ has $O_{T^w}^w > 0$. -/
theorem opsAtLevel_nestingLevel_pos {B : Type*} {w : QExpr B}
    (h : 0 < nestingLevel w) : 0 < opsAtLevel (nestingLevel w) w := by
  induction w with
  | const _ | boolConst _ | var _ => simp at h
  | paren w ih => exact ih h
  | unary f w _ => simp only [nestingLevel_unary, opsAtLevel_unary, ↓reduceIte]; omega
  | binary g w v _ _ => simp only [nestingLevel_binary, opsAtLevel_binary, ↓reduceIte]; omega

/-- List of unary and binary operation subexpressions of `w` occurring at nesting level `r`. -/
def opSubexprsAtLevel {B : Type*} (r : ℕ) : QExpr B → List (QExpr B)
  | .const _ | .boolConst _ | .var _ => []
  | .paren w => opSubexprsAtLevel r w
  | .unary f w =>
      opSubexprsAtLevel r w ++ (if r = nestingLevel w + 1 then [.unary f w] else [])
  | .binary g w v =>
      opSubexprsAtLevel r w ++ opSubexprsAtLevel r v ++
        (if r = max (nestingLevel w) (nestingLevel v) + 1 then [.binary g w v] else [])

@[simp] theorem opSubexprsAtLevel_const {B : Type*} (r : ℕ) (c : ℝ) :
    opSubexprsAtLevel r (.const c : QExpr B) = [] := rfl
@[simp] theorem opSubexprsAtLevel_boolConst {B : Type*} (r : ℕ) (b : Bool) :
    opSubexprsAtLevel r (.boolConst b : QExpr B) = [] := rfl
@[simp] theorem opSubexprsAtLevel_var {B : Type*} (r : ℕ) (b : B) :
    opSubexprsAtLevel r (.var b : QExpr B) = [] := rfl
@[simp] theorem opSubexprsAtLevel_paren {B : Type*} (r : ℕ) (w : QExpr B) :
    opSubexprsAtLevel r (.paren w) = opSubexprsAtLevel r w := rfl
@[simp] theorem opSubexprsAtLevel_unary {B : Type*} (r : ℕ) (f : UnaryOp) (w : QExpr B) :
    opSubexprsAtLevel r (.unary f w) =
      opSubexprsAtLevel r w ++ (if r = nestingLevel w + 1 then [.unary f w] else []) := rfl
@[simp] theorem opSubexprsAtLevel_binary {B : Type*} (r : ℕ) (g : BinaryOp) (w v : QExpr B) :
    opSubexprsAtLevel r (.binary g w v) =
      opSubexprsAtLevel r w ++ opSubexprsAtLevel r v ++
        (if r = max (nestingLevel w) (nestingLevel v) + 1 then [.binary g w v] else []) := rfl

@[simp] theorem length_opSubexprsAtLevel {B : Type*} (r : ℕ) (w : QExpr B) :
    (opSubexprsAtLevel r w).length = opsAtLevel r w := by
  induction w with
  | const _ | boolConst _ | var _ => rfl
  | paren w ih => exact ih
  | unary f w ih => simp only [opSubexprsAtLevel_unary, opsAtLevel_unary]; split_ifs <;> simp [ih]
  | binary g w v ihw ihv =>
      simp only [opSubexprsAtLevel_binary, opsAtLevel_binary]
      split_ifs <;> simp [ihw, ihv, add_assoc]

theorem opSubexprsAtLevel_eq_nil_of_gt {B : Type*} {r : ℕ} {w : QExpr B}
    (h : nestingLevel w < r) : opSubexprsAtLevel r w = [] := by
  rw [← List.length_eq_zero_iff, length_opSubexprsAtLevel]
  exact opsAtLevel_eq_zero_of_gt h

/-- Total number of operations in `w` occurring strictly above nesting level `b`. -/
def opsAbove {B : Type*} (b : ℕ) : QExpr B → ℕ
  | .const _ | .boolConst _ | .var _ => 0
  | .paren w => opsAbove b w
  | .unary _ w => opsAbove b w + (if b < nestingLevel w + 1 then 1 else 0)
  | .binary _ w v =>
      opsAbove b w + opsAbove b v +
        (if b < max (nestingLevel w) (nestingLevel v) + 1 then 1 else 0)

theorem opsAbove_eq_zero_of_le {B : Type*} {b : ℕ} {w : QExpr B}
    (h : nestingLevel w ≤ b) : opsAbove b w = 0 := by
  induction w with
  | const _ | boolConst _ | var _ => rfl
  | paren w ih => exact ih h
  | unary f w ih =>
      simp only [nestingLevel_unary] at h
      have hw : nestingLevel w ≤ b := by omega
      have hnl : ¬ b < nestingLevel w + 1 := by omega
      simp [opsAbove, ih hw, hnl]
  | binary g w v ihw ihv =>
      simp only [nestingLevel_binary] at h
      have hw : nestingLevel w ≤ b := by omega
      have hv : nestingLevel v ≤ b := by omega
      have hnl : ¬ b < max (nestingLevel w) (nestingLevel v) + 1 := by omega
      simp [opsAbove, ihw hw, ihv hv, hnl]

theorem opsAtLevel_le_opsAbove {B : Type*} {b r : ℕ} (hbr : b < r) (w : QExpr B) :
    opsAtLevel r w ≤ opsAbove b w := by
  induction w with
  | const _ | boolConst _ | var _ => exact le_rfl
  | paren w ih => exact ih
  | unary f w ih => simp only [opsAtLevel_unary, opsAbove]; split_ifs with h1 h2 <;> omega
  | binary g w v ihw ihv => simp only [opsAtLevel_binary, opsAbove]; split_ifs with h1 h2 <;> omega

/-! ### Example 1: Expressions and their Nesting Levels -/

/-- First expression $w_1 = (b_1 \cdot (b_2 + b_3)) / b_4$ over $b_1, \dots, b_6$. -/
def example1W1 : QExpr (Fin 6) :=
  .binary .div (.binary .mul (.var 0) (.paren (.binary .add (.var 1) (.var 2)))) (.var 3)

/-- Second expression $w_2 = ((b_1 + b_2) \le (b_3 \cdot b_4)) \vee \neg(b_5 \le b_6)$. -/
def example1W2 : QExpr (Fin 6) :=
  .binary .or
    (.paren (.binary .le (.paren (.binary .add (.var 0) (.var 1)))
      (.paren (.binary .mul (.var 2) (.var 3)))))
    (.unary .not (.paren (.binary .le (.var 4) (.var 5))))

/-- Third expression $w_3 = ((b_1 \ge b_3) \wedge ((b_2 - b_4) \ne 0)) \wedge (b_5 = 0)$. -/
def example1W3 : QExpr (Fin 6) :=
  .binary .and
    (.paren (.binary .and (.paren (.binary .ge (.var 0) (.var 2)))
      (.paren (.binary .ne (.paren (.binary .sub (.var 1) (.var 3))) (.const 0)))))
    (.paren (.binary .eq (.var 4) (.const 0)))

@[simp] theorem nestingLevel_example1W1 : nestingLevel example1W1 = 3 := by decide
@[simp] theorem nestingLevel_example1W2 : nestingLevel example1W2 = 3 := by decide
@[simp] theorem nestingLevel_example1W3 : nestingLevel example1W3 = 4 := by decide

/-! ### Chains of Length $n$ and the Doubling Scheme -/

/-- Left-associated sequential chain of length $n$ for a binary operation $g$. -/
def seqChain {B : Type*} (g : BinaryOp) (default : QExpr B) : List (QExpr B) → QExpr B
  | [] => default
  | x :: xs => xs.foldl (fun acc y ↦ .binary g acc y) x

@[simp] theorem seqChain_nil {B : Type*} (g : BinaryOp) (default : QExpr B) :
    seqChain g default [] = default := rfl
@[simp] theorem seqChain_singleton {B : Type*} (g : BinaryOp) (default x : QExpr B) :
    seqChain g default [x] = x := rfl
theorem seqChain_cons {B : Type*} (g : BinaryOp) (default x : QExpr B) (xs : List (QExpr B)) :
    seqChain g default (x :: xs) = xs.foldl (fun acc y ↦ .binary g acc y) x := rfl

/-- Single parallel reduction round of the doubling scheme for a binary operation $g$. -/
def doublingStep {B : Type*} (g : BinaryOp) : List (QExpr B) → List (QExpr B)
  | [] => []
  | [x] => [x]
  | x :: y :: rest => .binary g x y :: doublingStep g rest

@[simp] theorem doublingStep_nil {B : Type*} (g : BinaryOp) :
    doublingStep g ([] : List (QExpr B)) = [] := rfl
@[simp] theorem doublingStep_singleton {B : Type*} (g : BinaryOp) (x : QExpr B) :
    doublingStep g [x] = [x] := rfl
@[simp] theorem doublingStep_pair_cons {B : Type*} (g : BinaryOp) (x y : QExpr B)
    (rest : List (QExpr B)) :
    doublingStep g (x :: y :: rest) = .binary g x y :: doublingStep g rest := rfl

/-- Each doubling round never increases the number of expressions. -/
theorem doublingStep_length_le {B : Type*} (g : BinaryOp) :
    ∀ xs : List (QExpr B), (doublingStep g xs).length ≤ xs.length
  | [] => le_refl 0
  | [_] => le_refl 1
  | _ :: _ :: rest => by
      have ih := doublingStep_length_le g rest
      simp only [doublingStep_pair_cons, List.length_cons]; omega

/-- Each doubling round strictly decreases the number of expressions when at least two remain. -/
theorem doublingStep_length_lt {B : Type*} (g : BinaryOp) :
    ∀ xs : List (QExpr B), 1 < xs.length → (doublingStep g xs).length < xs.length
  | [], h | [_], h => by simp at h
  | _ :: _ :: rest, _ => by
      have ih := doublingStep_length_le g rest
      simp only [doublingStep_pair_cons, List.length_cons]; omega

/-- Fuel-bounded helper for `doublingChain` by structural recursion on `fuel`. -/
def doublingChainAux {B : Type*} (g : BinaryOp) (default : QExpr B) :
    ℕ → List (QExpr B) → QExpr B
  | _, [] => default
  | _, [x] | 0, x :: _ => x
  | fuel + 1, x :: y :: rest =>
      doublingChainAux g default fuel (doublingStep g (x :: y :: rest))

theorem doublingChainAux_singleton {B : Type*} (g : BinaryOp) (default : QExpr B)
    (fuel : ℕ) (x : QExpr B) : doublingChainAux g default fuel [x] = x := by
  cases fuel <;> rfl

/-- Balanced doubling-scheme chain of length $n$ for an associative binary operation $g$. -/
def doublingChain {B : Type*} (g : BinaryOp) (default : QExpr B) (xs : List (QExpr B)) : QExpr B :=
  doublingChainAux g default xs.length xs

@[simp] theorem doublingChain_nil {B : Type*} (g : BinaryOp) (default : QExpr B) :
    doublingChain g default [] = default := rfl
@[simp] theorem doublingChain_singleton {B : Type*} (g : BinaryOp) (default x : QExpr B) :
    doublingChain g default [x] = x := rfl

/-- Nesting level `baseLevel + ⌈log₂ n⌉` of a balanced doubling-scheme chain of $n$ operands. -/
def doublingChainNestingLevel (baseLevel n : ℕ) : ℕ :=
  if n = 0 then 0 else baseLevel + Nat.clog 2 n

/-- Nesting level `baseLevel + (n - 1)` of a sequential chain of $n$ operands. -/
def seqChainNestingLevel (baseLevel n : ℕ) : ℕ :=
  if n = 0 then 0 else baseLevel + (n - 1)

@[simp] theorem doublingChainNestingLevel_zero (baseLevel : ℕ) :
    doublingChainNestingLevel baseLevel 0 = 0 := rfl
@[simp] theorem doublingChainNestingLevel_of_pos (baseLevel : ℕ) {n : ℕ} (hn : 0 < n) :
    doublingChainNestingLevel baseLevel n = baseLevel + Nat.clog 2 n := by
  simp [doublingChainNestingLevel, Nat.ne_of_gt hn]
@[simp] theorem seqChainNestingLevel_zero (baseLevel : ℕ) :
    seqChainNestingLevel baseLevel 0 = 0 := rfl
@[simp] theorem seqChainNestingLevel_of_pos (baseLevel : ℕ) {n : ℕ} (hn : 0 < n) :
    seqChainNestingLevel baseLevel n = baseLevel + (n - 1) := by
  simp [seqChainNestingLevel, Nat.ne_of_gt hn]

/-- Eight variable operands $a_1, \dots, a_8$ for the doubling scheme chain $a_1 + \dots + a_8$. -/
def remark2Operands : List (QExpr (Fin 8)) := List.ofFn (fun i : Fin 8 ↦ QExpr.var i)

/-- Expression for $a_1 + \dots + a_8$ parenthesized via the 3-round doubling scheme. -/
def remark2DoublingExpr : QExpr (Fin 8) := doublingChain .add (.const 0) remark2Operands

/-- Under the doubling scheme, $a_1 + \dots + a_8$ has nesting level $3 = \lceil \log_2 8 \rceil$,
with $4, 2, 1$ addition operations at nesting levels $1, 2, 3$ respectively. -/
theorem remark2DoublingExpr_stats :
    nestingLevel remark2DoublingExpr = 3 ∧
      nestingLevel remark2DoublingExpr = doublingChainNestingLevel 0 8 ∧
      opsAtLevel 1 remark2DoublingExpr = 4 ∧ opsAtLevel 2 remark2DoublingExpr = 2 ∧
      opsAtLevel 3 remark2DoublingExpr = 1 ∧ seqChainNestingLevel 0 8 = 7 := by decide

/-! ### Example 2: Chains of Length 4 and 3 -/

/-- Operands $[b_1, b_2, b_3, b_4]$ of the length-4 additive chain $b_1 + b_2 + b_3 + b_4$. -/
def example2Chain1Operands : List (QExpr (Fin 7)) := [.var 0, .var 1, .var 2, .var 3]

/-- First chain $b_1 + b_2 + b_3 + b_4$ of length 4. -/
def example2Chain1 : QExpr (Fin 7) := doublingChain .add (.const 0) example2Chain1Operands

/-- Operands $[(b_1 + b_2), (b_4 - b_7), (b_2 + b_4)]$ of the length-3 multiplicative chain. -/
def example2Chain2Operands : List (QExpr (Fin 7)) :=
  [.paren (.binary .add (.var 0) (.var 1)), .paren (.binary .sub (.var 3) (.var 6)),
   .paren (.binary .add (.var 1) (.var 3))]

/-- Second chain $(b_1 + b_2) \cdot (b_4 - b_7) \cdot (b_2 + b_4)$ of length 3. -/
def example2Chain2 : QExpr (Fin 7) := doublingChain .mul (.const 1) example2Chain2Operands

/-- Operands $[(b_1 \le b_2), (b_3 \ge b_5), \neg(b_2 \le b_4)]$ of the disjunctive chain. -/
def example2Chain3Operands : List (QExpr (Fin 7)) :=
  [.paren (.binary .le (.var 0) (.var 1)), .paren (.binary .ge (.var 2) (.var 4)),
   .unary .not (.paren (.binary .le (.var 1) (.var 3)))]

/-- Third chain $(b_1 \le b_2) \vee (b_3 \ge b_5) \vee \neg(b_2 \le b_4)$ of length 3. -/
def example2Chain3 : QExpr (Fin 7) := doublingChain .or (.boolConst false) example2Chain3Operands

theorem example2_chain_lengths_and_levels :
    example2Chain1Operands.length = 4 ∧ example2Chain2Operands.length = 3 ∧
      example2Chain3Operands.length = 3 ∧ nestingLevel example2Chain1 = 2 ∧
      nestingLevel example2Chain2 = 3 ∧ nestingLevel example2Chain3 = 3 := by decide

/-! ### Variable Interpretations and Expression Evaluation -/

/-- An interpretation of the variable set $B$ into the real number field $\mathbb{R}$. -/
abbrev Interp (B : Type*) := B → ℝ

/-- List of all variables from $B$ occurring in an expression $w$. -/
def varsOf {B : Type*} : QExpr B → List B
  | .const _ | .boolConst _ => []
  | .var b => [b]
  | .paren w | .unary _ w => varsOf w
  | .binary _ w v => varsOf w ++ varsOf v

/-- Dot-notation alias for `varsOf` in the `QExpr` namespace. -/
abbrev QExpr.varsOf {B : Type*} : QExpr B → List B := Papers.arxiv_2207_11915.varsOf

@[simp] theorem varsOf_const {B : Type*} (c : ℝ) : varsOf (.const c : QExpr B) = [] := rfl
@[simp] theorem varsOf_boolConst {B : Type*} (b : Bool) :
    varsOf (.boolConst b : QExpr B) = [] := rfl
@[simp] theorem varsOf_var {B : Type*} (b : B) : varsOf (.var b : QExpr B) = [b] := rfl
@[simp] theorem varsOf_paren {B : Type*} (w : QExpr B) : varsOf (.paren w) = varsOf w := rfl
@[simp] theorem varsOf_unary {B : Type*} (f : UnaryOp) (w : QExpr B) :
    varsOf (.unary f w) = varsOf w := rfl
@[simp] theorem varsOf_binary {B : Type*} (g : BinaryOp) (w v : QExpr B) :
    varsOf (.binary g w v) = varsOf w ++ varsOf v := rfl

/-- The interpretation of an expression $w$ under a partial assignment
$\sigma : B \to \mathrm{Option}\;\mathbb{R}$ is specified if all variables in $w$ are assigned. -/
def IsSpecifiedInterp {B : Type*} (σ : B → Option ℝ) (w : QExpr B) : Prop :=
  ∀ b ∈ varsOf w, (σ b).isSome

/-- Every total interpretation $\sigma : B \to \mathbb{R}$ specifies all variables in $w$. -/
theorem isSpecifiedInterp_of_total {B : Type*} (σ : Interp B) (w : QExpr B) :
    IsSpecifiedInterp (fun b ↦ some (σ b)) w := fun _ _ ↦ rfl

/-- Partial real evaluation of an expression $w$ under $\sigma : B \to \mathbb{R}$,
returning `none` on division by zero, negative square root, or logical/comparison ops. -/
noncomputable def evalReal {B : Type*} (σ : Interp B) : QExpr B → Option ℝ
  | .const c => some c
  | .boolConst _ | .unary .not _ => none
  | .var b => some (σ b)
  | .paren w => evalReal σ w
  | .unary .neg w => (evalReal σ w).map (fun x ↦ -x)
  | .unary .abs w => (evalReal σ w).map (fun x ↦ |x|)
  | .unary .sqrt w =>
      match evalReal σ w with
      | some x => @ite _ (0 ≤ x) (Classical.propDecidable _) (some (Real.sqrt x)) none
      | none => none
  | .binary .add w v =>
      match evalReal σ w, evalReal σ v with | some x, some y => some (x + y) | _, _ => none
  | .binary .sub w v =>
      match evalReal σ w, evalReal σ v with | some x, some y => some (x - y) | _, _ => none
  | .binary .mul w v =>
      match evalReal σ w, evalReal σ v with | some x, some y => some (x * y) | _, _ => none
  | .binary .div w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => @ite _ (y = 0) (Classical.propDecidable _) none (some (x / y))
      | _, _ => none
  | .binary _ _ _ => none

/-- Dot-notation alias for `evalReal` in the `QExpr` namespace. -/
noncomputable abbrev QExpr.evalReal {B : Type*} (σ : Interp B) : QExpr B → Option ℝ :=
  Papers.arxiv_2207_11915.evalReal σ

@[simp] theorem evalReal_const {B : Type*} (σ : Interp B) (c : ℝ) :
    evalReal σ (.const c) = some c := rfl
@[simp] theorem evalReal_boolConst {B : Type*} (σ : Interp B) (b : Bool) :
    evalReal σ (.boolConst b) = none := rfl
@[simp] theorem evalReal_var {B : Type*} (σ : Interp B) (b : B) :
    evalReal σ (.var b) = some (σ b) := rfl
@[simp] theorem evalReal_paren {B : Type*} (σ : Interp B) (w : QExpr B) :
    evalReal σ (.paren w) = evalReal σ w := rfl
@[simp] theorem evalReal_unary_neg {B : Type*} (σ : Interp B) (w : QExpr B) :
    evalReal σ (.unary .neg w) = (evalReal σ w).map (fun x ↦ -x) := rfl
@[simp] theorem evalReal_unary_abs {B : Type*} (σ : Interp B) (w : QExpr B) :
    evalReal σ (.unary .abs w) = (evalReal σ w).map (fun x ↦ |x|) := rfl
theorem evalReal_unary_sqrt_of_nonneg {B : Type*} {σ : Interp B} {w : QExpr B} {x : ℝ}
    (hw : evalReal σ w = some x) (hx : 0 ≤ x) :
    evalReal σ (.unary .sqrt w) = some (Real.sqrt x) := by
  simp [evalReal, hw, hx]
theorem evalReal_unary_sqrt_of_neg {B : Type*} {σ : Interp B} {w : QExpr B} {x : ℝ}
    (hw : evalReal σ w = some x) (hx : x < 0) :
    evalReal σ (.unary .sqrt w) = none := by
  simp [evalReal, hw, not_le.mpr hx]
theorem evalReal_binary_add {B : Type*} (σ : Interp B) (w v : QExpr B) :
    evalReal σ (.binary .add w v) =
      match evalReal σ w, evalReal σ v with | some x, some y => some (x + y) | _, _ => none :=
  rfl

/-- Division by a zero divisor expression always yields `none` (undefined value). -/
@[simp] theorem evalReal_div_zero {B : Type*} (σ : Interp B) (w : QExpr B) :
    evalReal σ (.binary .div w (.const 0)) = none := by
  simp only [evalReal]; cases evalReal σ w <;> simp

/-- Partial logical (`Bool`) evaluation of an expression $w$ under $\sigma : B \to \mathbb{R}$. -/
noncomputable def evalBool {B : Type*} (σ : Interp B) : QExpr B → Option Bool
  | .const _ | .var _ => none
  | .boolConst b => some b
  | .paren w => evalBool σ w
  | .unary .not w => (evalBool σ w).map Bool.not
  | .unary _ _ => none
  | .binary .or w v =>
      match evalBool σ w, evalBool σ v with | some a, some b => some (a || b) | _, _ => none
  | .binary .and w v =>
      match evalBool σ w, evalBool σ v with | some a, some b => some (a && b) | _, _ => none
  | .binary .eq w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x = y) (Classical.propDecidable _)) | _, _ => none
  | .binary .lt w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x < y) (Classical.propDecidable _)) | _, _ => none
  | .binary .le w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x ≤ y) (Classical.propDecidable _)) | _, _ => none
  | .binary .gt w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x > y) (Classical.propDecidable _)) | _, _ => none
  | .binary .ge w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x ≥ y) (Classical.propDecidable _)) | _, _ => none
  | .binary .ne w v =>
      match evalReal σ w, evalReal σ v with
      | some x, some y => some (@decide (x ≠ y) (Classical.propDecidable _)) | _, _ => none
  | .binary _ _ _ => none

/-- Dot-notation alias for `evalBool` in the `QExpr` namespace. -/
noncomputable abbrev QExpr.evalBool {B : Type*} (σ : Interp B) : QExpr B → Option Bool :=
  Papers.arxiv_2207_11915.evalBool σ

@[simp] theorem evalBool_boolConst {B : Type*} (σ : Interp B) (b : Bool) :
    evalBool σ (.boolConst b) = some b := rfl
@[simp] theorem evalBool_const {B : Type*} (σ : Interp B) (c : ℝ) :
    evalBool σ (.const c) = none := rfl
@[simp] theorem evalBool_var {B : Type*} (σ : Interp B) (b : B) :
    evalBool σ (.var b) = none := rfl
@[simp] theorem evalBool_paren {B : Type*} (σ : Interp B) (w : QExpr B) :
    evalBool σ (.paren w) = evalBool σ w := rfl

/-- Combined real-or-boolean evaluation of an expression $w$ under an interpretation $\sigma$. -/
noncomputable def evalVal {B : Type*} (σ : Interp B) (w : QExpr B) : Option (ℝ ⊕ Bool) :=
  match evalReal σ w with | some x => some (.inl x) | none => (evalBool σ w).map .inr

/-- Dot-notation alias for `evalVal` in the `QExpr` namespace. -/
noncomputable abbrev QExpr.evalVal {B : Type*} (σ : Interp B) (w : QExpr B) : Option (ℝ ⊕ Bool) :=
  Papers.arxiv_2207_11915.evalVal σ w

/-- Syntactic real-valued expression typing judgment over `QExpr B`. -/
inductive QExpr.IsRealExpr {B : Type*} : QExpr B → Prop
  | const (c : ℝ) : IsRealExpr (.const c)
  | var (b : B) : IsRealExpr (.var b)
  | paren {w : QExpr B} : IsRealExpr w → IsRealExpr (.paren w)
  | neg {w : QExpr B} : IsRealExpr w → IsRealExpr (.unary .neg w)
  | abs {w : QExpr B} : IsRealExpr w → IsRealExpr (.unary .abs w)
  | sqrt {w : QExpr B} : IsRealExpr w → IsRealExpr (.unary .sqrt w)
  | add {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsRealExpr (.binary .add w v)
  | sub {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsRealExpr (.binary .sub w v)
  | mul {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsRealExpr (.binary .mul w v)
  | div {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsRealExpr (.binary .div w v)

/-- Syntactic boolean-valued (logical) expression typing judgment over `QExpr B`. -/
inductive QExpr.IsBoolExpr {B : Type*} : QExpr B → Prop
  | boolConst (b : Bool) : IsBoolExpr (.boolConst b)
  | paren {w : QExpr B} : IsBoolExpr w → IsBoolExpr (.paren w)
  | not {w : QExpr B} : IsBoolExpr w → IsBoolExpr (.unary .not w)
  | or {w v : QExpr B} : IsBoolExpr w → IsBoolExpr v → IsBoolExpr (.binary .or w v)
  | and {w v : QExpr B} : IsBoolExpr w → IsBoolExpr v → IsBoolExpr (.binary .and w v)
  | eq {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsBoolExpr (.binary .eq w v)
  | lt {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsBoolExpr (.binary .lt w v)
  | le {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsBoolExpr (.binary .le w v)
  | gt {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsBoolExpr (.binary .gt w v)
  | ge {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsBoolExpr (.binary .ge w v)
  | ne {w v : QExpr B} : IsRealExpr w → IsRealExpr v → IsBoolExpr (.binary .ne w v)

/-- Real and boolean syntactic types of expressions are disjoint. -/
theorem QExpr.IsRealExpr.not_isBoolExpr {B : Type*} {w : QExpr B}
    (hr : w.IsRealExpr) (hb : w.IsBoolExpr) : False := by
  induction hr with
  | paren _ ih => cases hb with | paren hw => exact ih hw
  | _ => cases hb

/-- Every syntactic boolean expression returns `none` under real evaluation `evalReal`. -/
theorem QExpr.IsBoolExpr.evalReal_eq_none {B : Type*} {w : QExpr B}
    (hw : w.IsBoolExpr) (σ : Interp B) : evalReal σ w = none := by
  induction hw with
  | paren _ ih => exact ih
  | _ => rfl

/-- Every syntactic real expression returns `none` under boolean evaluation `evalBool`. -/
theorem QExpr.IsRealExpr.evalBool_eq_none {B : Type*} {w : QExpr B}
    (hw : w.IsRealExpr) (σ : Interp B) : evalBool σ w = none := by
  induction hw with
  | paren _ ih => exact ih
  | _ => rfl

/-! ### General Nesting-Level, Operation-Count, and Evaluation Theorems for Chains -/

@[simp] theorem doublingStep_length {B : Type*} (g : BinaryOp) :
    ∀ xs : List (QExpr B), (doublingStep g xs).length = (xs.length + 1) / 2
  | [] => by simp
  | [_] => by simp
  | _ :: _ :: rest => by
      have ih := doublingStep_length g rest
      simp only [doublingStep_pair_cons, List.length_cons, ih]; omega

theorem doublingStep_ne_nil {B : Type*} (g : BinaryOp) {xs : List (QExpr B)}
    (hne : xs ≠ []) : doublingStep g xs ≠ [] := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest => cases rest <;> simp

private theorem doublingStep_pair_length_le {B : Type*} (g : BinaryOp) (x y : QExpr B)
    (rest : List (QExpr B)) {fuel : ℕ} (hfuel : (x :: y :: rest).length ≤ fuel + 1) :
    (doublingStep g (x :: y :: rest)).length ≤ fuel := by
  have hlen := doublingStep_length g (x :: y :: rest)
  simp only [List.length_cons] at hfuel hlen; omega

theorem nestingLevel_mem_doublingStep_le {B : Type*} (g : BinaryOp) {b : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, nestingLevel z ≤ b) →
      ∀ w ∈ doublingStep g xs, nestingLevel w ≤ b + 1
  | [], _, _, hw => by simp at hw
  | [_], hle, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      rcases hw with rfl; exact le_trans (hle w List.mem_cons_self) (Nat.le_succ b)
  | x :: y :: rest, hle, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hx := hle x List.mem_cons_self
        have hy := hle y (List.mem_cons_of_mem x List.mem_cons_self)
        simp only [nestingLevel_binary]; omega
      · exact nestingLevel_mem_doublingStep_le g
          (fun z hz ↦ hle z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) w hw'

private theorem doublingStep_clog_eq {B : Type*} (g : BinaryOp) (x y : QExpr B)
    (rest : List (QExpr B)) :
    Nat.clog 2 (x :: y :: rest).length =
      Nat.clog 2 (doublingStep g (x :: y :: rest)).length + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by simp)]
  have hlen := doublingStep_length g (x :: y :: rest)
  have hdiv : ((x :: y :: rest).length + 2 - 1) / 2 =
      (doublingStep g (x :: y :: rest)).length := by rw [hlen]; omega
  rw [hdiv]

private theorem doublingChainAux_nestingLevel {B : Type*} (g : BinaryOp) (default : QExpr B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)} (hne : xs ≠ []) {b : ℕ},
      xs.length ≤ fuel → nestingLevel (xs.head hne) = b →
      (∀ z ∈ xs, nestingLevel z ≤ b) →
      nestingLevel (doublingChainAux g default fuel xs) = b + Nat.clog 2 xs.length
  | 0, xs, hne, _, hfuel, _, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [_], _, _, _, hhead, _ => by
      simp only [List.head_cons] at hhead; simp [doublingChainAux, hhead]
  | fuel + 1, x :: y :: rest, _, b, hfuel, hhead, hle => by
      simp only [List.head_cons] at hhead
      have hy_le : nestingLevel y ≤ b := hle y (List.mem_cons_of_mem x List.mem_cons_self)
      have hys_head : nestingLevel ((doublingStep g (x :: y :: rest)).head (by simp)) = b + 1 := by
        simp only [doublingStep_pair_cons, List.head_cons, nestingLevel_binary, hhead]; omega
      have ih := doublingChainAux_nestingLevel g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel) hys_head
        (nestingLevel_mem_doublingStep_le g hle)
      change nestingLevel (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [ih, doublingStep_clog_eq g x y rest]; omega

private theorem doublingChainAux_nestingLevel_le {B : Type*} (g : BinaryOp) (default : QExpr B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
      ∀ {b : ℕ}, (∀ z ∈ xs, nestingLevel z ≤ b) →
      nestingLevel (doublingChainAux g default fuel xs) ≤ b + Nat.clog 2 xs.length
  | 0, xs, hne, hfuel, _, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [x], _, _, _, hle => by simp [doublingChainAux, hle x List.mem_cons_self]
  | fuel + 1, x :: y :: rest, _, hfuel, b, hle => by
      have ih := doublingChainAux_nestingLevel_le g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel)
        (nestingLevel_mem_doublingStep_le g hle)
      change nestingLevel (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) ≤ _
      rw [doublingStep_clog_eq g x y rest]; omega

/-- Upper bound `b + ⌈log₂ |xs|⌉` on `nestingLevel (doublingChain g default xs)` when all operands
in a nonempty list `xs` have nesting level at most `b`. -/
theorem nestingLevel_doublingChain_le {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b : ℕ} (hle : ∀ z ∈ xs, nestingLevel z ≤ b) :
    nestingLevel (doublingChain g default xs) ≤ b + Nat.clog 2 xs.length :=
  doublingChainAux_nestingLevel_le g default xs.length hne le_rfl hle

/-- Exact nesting level of `doublingChain` when the head operand achieves the maximum operand
nesting level `b`. -/
theorem nestingLevel_doublingChain_of_head_eq {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b : ℕ}
    (hhead : nestingLevel (xs.head hne) = b) (hle : ∀ z ∈ xs, nestingLevel z ≤ b) :
    nestingLevel (doublingChain g default xs) = b + Nat.clog 2 xs.length :=
  doublingChainAux_nestingLevel g default xs.length hne le_rfl hhead hle

/-- Exact nesting level `b + ⌈log₂ |xs|⌉` of `doublingChain` when all operands in a nonempty list
`xs` have uniform nesting level `b`. -/
theorem nestingLevel_doublingChain_of_uniform {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b : ℕ} (hb : ∀ z ∈ xs, nestingLevel z = b) :
    nestingLevel (doublingChain g default xs) = b + Nat.clog 2 xs.length :=
  nestingLevel_doublingChain_of_head_eq g default hne (hb _ (List.head_mem hne))
    (fun z hz ↦ le_of_eq (hb z hz))

private theorem doublingStep_mem_nestingLevel_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      ∀ w ∈ doublingStep g xs, r ≤ nestingLevel w
  | [], _, _, hw => by simp at hw
  | [_], hge, w, hw => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      rcases hw with rfl; exact hge w List.mem_cons_self
  | x :: y :: rest, hge, w, hw => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hx := hge x List.mem_cons_self; simp only [nestingLevel_binary]; omega
      · exact doublingStep_mem_nestingLevel_ge g
          (fun z hz ↦ hge z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) w hw'

private theorem doublingStep_opsAtLevel_sum_of_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      ((doublingStep g xs).map (opsAtLevel r)).sum = (xs.map (opsAtLevel r)).sum
  | [], _ | [_], _ => rfl
  | x :: y :: rest, hge => by
      have hx : r ≤ nestingLevel x := hge x List.mem_cons_self
      have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
      have ih := doublingStep_opsAtLevel_sum_of_ge g
        (fun z hz ↦ hge z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
      simp only [doublingStep_pair_cons, List.map_cons, List.sum_cons, opsAtLevel_binary, hne,
        ↓reduceIte, add_zero, ih, add_assoc]

private theorem doublingChainAux_opsAtLevel_of_ge {B : Type*} (g : BinaryOp) (default : QExpr B)
    {r : ℕ} :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
      (∀ z ∈ xs, r ≤ nestingLevel z) →
      opsAtLevel r (doublingChainAux g default fuel xs) = (xs.map (opsAtLevel r)).sum
  | 0, xs, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [_], _, _, _ => by simp [doublingChainAux]
  | fuel + 1, x :: y :: rest, _, hfuel, hge => by
      have ih := doublingChainAux_opsAtLevel_of_ge g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel) (doublingStep_mem_nestingLevel_ge g hge)
      change opsAtLevel r (doublingChainAux g default fuel (doublingStep g (x :: y :: rest))) = _
      rw [ih]; exact doublingStep_opsAtLevel_sum_of_ge g hge

/-- When every operand in a nonempty list `xs` has nesting level at least `r`, `doublingChain`
introduces no new operations at level `r`, so `opsAtLevel r` sums over `xs`. -/
theorem opsAtLevel_doublingChain_of_le_nestingLevel {B : Type*} (g : BinaryOp)
    (default : QExpr B) {xs : List (QExpr B)} (hne : xs ≠ []) {r : ℕ}
    (hge : ∀ z ∈ xs, r ≤ nestingLevel z) :
    opsAtLevel r (doublingChain g default xs) = (xs.map (opsAtLevel r)).sum :=
  doublingChainAux_opsAtLevel_of_ge g default xs.length hne le_rfl hge

private theorem doublingStep_mem_opSubexprs_of_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, r ≤ nestingLevel z) →
      ∀ {w : QExpr B}, w ∈ doublingStep g xs →
      ∀ {e : QExpr B}, e ∈ opSubexprsAtLevel r w → ∃ z ∈ xs, e ∈ opSubexprsAtLevel r z
  | [], _, _, hw, _, _ => by simp at hw
  | [_], _, w, hw, e, he => by
      simp only [doublingStep_singleton, List.mem_singleton] at hw
      rcases hw with rfl; exact ⟨w, List.mem_cons_self, he⟩
  | x :: y :: rest, hge, w, hw, e, he => by
      simp only [doublingStep_pair_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · have hx : r ≤ nestingLevel x := hge x List.mem_cons_self
        have hne : r ≠ max (nestingLevel x) (nestingLevel y) + 1 := by omega
        simp only [opSubexprsAtLevel_binary, hne, ↓reduceIte, List.append_nil,
          List.mem_append] at he
        rcases he with hex | hey
        · exact ⟨x, List.mem_cons_self, hex⟩
        · exact ⟨y, List.mem_cons_of_mem x List.mem_cons_self, hey⟩
      · obtain ⟨z, hz, hez⟩ := doublingStep_mem_opSubexprs_of_ge g
          (fun z hz ↦ hge z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz))) hw' he
        exact ⟨z, List.mem_cons_of_mem x (List.mem_cons_of_mem y hz), hez⟩

private theorem doublingChainAux_mem_opSubexprs_of_ge {B : Type*} (g : BinaryOp)
    (default : QExpr B) {r : ℕ} :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
      (∀ z ∈ xs, r ≤ nestingLevel z) →
      ∀ {e : QExpr B}, e ∈ opSubexprsAtLevel r (doublingChainAux g default fuel xs) →
      ∃ z ∈ xs, e ∈ opSubexprsAtLevel r z
  | 0, xs, hne, hfuel, _, _, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [x], _, _, _, _, he => ⟨x, List.mem_cons_self, he⟩
  | fuel + 1, x :: y :: rest, _, hfuel, hge, _, he => by
      obtain ⟨w, hw, hew⟩ := doublingChainAux_mem_opSubexprs_of_ge g default fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel) (doublingStep_mem_nestingLevel_ge g hge) he
      exact doublingStep_mem_opSubexprs_of_ge g hge hw hew

/-- When every operand in `xs` has nesting level at least `r`, every level-`r` operation
subexpression of `doublingChain g default xs` comes from one of the operands in `xs`. -/
theorem mem_opSubexprsAtLevel_doublingChain_of_le {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {r : ℕ} (hge : ∀ z ∈ xs, r ≤ nestingLevel z)
    {e : QExpr B} (he : e ∈ opSubexprsAtLevel r (doublingChain g default xs)) :
    ∃ z ∈ xs, e ∈ opSubexprsAtLevel r z :=
  doublingChainAux_mem_opSubexprs_of_ge g default xs.length hne le_rfl hge he

private theorem doublingStep_length_add_opsAbove_le {B : Type*} (g : BinaryOp) (b : ℕ) :
    ∀ xs : List (QExpr B),
      (doublingStep g xs).length + ((doublingStep g xs).map (opsAbove b)).sum ≤
        xs.length + (xs.map (opsAbove b)).sum
  | [] | [_] => le_rfl
  | x :: y :: rest => by
      have ih := doublingStep_length_add_opsAbove_le g b rest
      simp only [doublingStep_pair_cons, List.length_cons, List.map_cons, List.sum_cons, opsAbove]
      split_ifs <;> omega

private theorem doublingChainAux_opsAbove_bound {B : Type*} (g : BinaryOp) (default : QExpr B)
    (b : ℕ) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)}, xs ≠ [] → xs.length ≤ fuel →
      1 + opsAbove b (doublingChainAux g default fuel xs) ≤
        xs.length + (xs.map (opsAbove b)).sum
  | 0, xs, hne, hfuel => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [_], _, _ => by simp [doublingChainAux]
  | fuel + 1, x :: y :: rest, _, hfuel =>
      le_trans (doublingChainAux_opsAbove_bound g default b fuel (by simp)
        (doublingStep_pair_length_le g x y rest hfuel))
        (doublingStep_length_add_opsAbove_le g b (x :: y :: rest))

private theorem list_map_sum_eq_zero {α : Type*} (f : α → ℕ) :
    ∀ {xs : List α}, (∀ z ∈ xs, f z = 0) → (xs.map f).sum = 0
  | [], _ => rfl
  | x :: xs, h => by
      simp [h x List.mem_cons_self,
        list_map_sum_eq_zero f (fun z hz ↦ h z (List.mem_cons_of_mem x hz))]

/-- When every operand in `xs` has nesting level at most `b`, `doublingChain` creates at most
`xs.length - 1` operations above level `b`. -/
theorem opsAbove_doublingChain_le {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b : ℕ} (hle : ∀ z ∈ xs, nestingLevel z ≤ b) :
    opsAbove b (doublingChain g default xs) ≤ xs.length - 1 := by
  have hbound := doublingChainAux_opsAbove_bound g default b xs.length hne le_rfl
  rw [list_map_sum_eq_zero (opsAbove b) (fun z hz ↦ opsAbove_eq_zero_of_le (hle z hz)),
    add_zero] at hbound
  change opsAbove b (doublingChainAux g default xs.length xs) ≤ xs.length - 1
  omega

/-- When every operand in `xs` has nesting level at most `b`, at every level `r > b` the number of
operations in `doublingChain g default xs` is at most `xs.length - 1`. -/
theorem opsAtLevel_doublingChain_le_sub_one {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b r : ℕ} (hbr : b < r)
    (hle : ∀ z ∈ xs, nestingLevel z ≤ b) :
    opsAtLevel r (doublingChain g default xs) ≤ xs.length - 1 :=
  le_trans (opsAtLevel_le_opsAbove hbr _) (opsAbove_doublingChain_le g default hne hle)

private theorem seqChain_foldl_nestingLevel {B : Type*} (g : BinaryOp) {b : ℕ} :
    ∀ (ys : List (QExpr B)) (acc : QExpr B) (cur : ℕ),
      b ≤ cur → nestingLevel acc = cur → (∀ z ∈ ys, nestingLevel z ≤ b) →
      nestingLevel (ys.foldl (fun a y ↦ .binary g a y) acc) = cur + ys.length
  | [], acc, cur, _, hacc, _ => by simp [hacc]
  | y :: ys, acc, cur, hbcur, hacc, hle => by
      have hy : nestingLevel y ≤ b := hle y List.mem_cons_self
      have hnext : nestingLevel (.binary g acc y) = cur + 1 := by
        simp only [nestingLevel_binary, hacc]; omega
      have ih := seqChain_foldl_nestingLevel g ys (.binary g acc y) (cur + 1)
        (by omega) hnext (fun z hz ↦ hle z (List.mem_cons_of_mem y hz))
      simp only [List.foldl_cons, List.length_cons, ih]; omega

/-- Exact nesting level `b + (|xs| - 1)` of `seqChain` on a nonempty list of operands of uniform
nesting level `b`. -/
theorem nestingLevel_seqChain_of_uniform {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b : ℕ} (hb : ∀ z ∈ xs, nestingLevel z = b) :
    nestingLevel (seqChain g default xs) = b + (xs.length - 1) := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest =>
      simp only [seqChain, List.length_cons, Nat.add_sub_cancel]
      exact seqChain_foldl_nestingLevel g rest x b le_rfl (hb x List.mem_cons_self)
        (fun z hz ↦ le_of_eq (hb z (List.mem_cons_of_mem x hz)))

private theorem seqChain_foldl_opsAtLevel_of_ge {B : Type*} (g : BinaryOp) {r : ℕ} :
    ∀ (ys : List (QExpr B)) (acc : QExpr B),
      r ≤ nestingLevel acc → (∀ z ∈ ys, r ≤ nestingLevel z) →
      opsAtLevel r (ys.foldl (fun a y ↦ .binary g a y) acc) =
        opsAtLevel r acc + (ys.map (opsAtLevel r)).sum
  | [], acc, _, _ => by simp
  | y :: ys, acc, hacc, hge => by
      have hnext : r ≤ nestingLevel (.binary g acc y) := by simp only [nestingLevel_binary]; omega
      have hne : r ≠ max (nestingLevel acc) (nestingLevel y) + 1 := by omega
      have ih := seqChain_foldl_opsAtLevel_of_ge g ys (.binary g acc y) hnext
        (fun z hz ↦ hge z (List.mem_cons_of_mem y hz))
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, opsAtLevel_binary, hne,
        ↓reduceIte, add_zero, add_assoc]

/-- When every operand in a nonempty list `xs` has nesting level at least `r`, `seqChain` adds no
new level-`r` operations. -/
theorem opsAtLevel_seqChain_of_le_nestingLevel {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {r : ℕ} (hge : ∀ z ∈ xs, r ≤ nestingLevel z) :
    opsAtLevel r (seqChain g default xs) = (xs.map (opsAtLevel r)).sum := by
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest =>
      simp only [seqChain, List.map_cons, List.sum_cons]
      exact seqChain_foldl_opsAtLevel_of_ge g rest x (hge x List.mem_cons_self)
        (fun z hz ↦ hge z (List.mem_cons_of_mem x hz))

private theorem seqChain_foldl_opsAbove_le {B : Type*} (g : BinaryOp) (b : ℕ) :
    ∀ (ys : List (QExpr B)) (acc : QExpr B),
      (∀ z ∈ ys, nestingLevel z ≤ b) →
      opsAbove b (ys.foldl (fun a y ↦ .binary g a y) acc) ≤ opsAbove b acc + ys.length
  | [], acc, _ => by simp
  | y :: ys, acc, hle => by
      have hy : opsAbove b y = 0 := opsAbove_eq_zero_of_le (hle y List.mem_cons_self)
      have ih := seqChain_foldl_opsAbove_le g b ys (.binary g acc y)
        (fun z hz ↦ hle z (List.mem_cons_of_mem y hz))
      simp only [List.foldl_cons, List.length_cons] at ih ⊢
      have hbin : opsAbove b (.binary g acc y) ≤ opsAbove b acc + 1 := by
        simp only [opsAbove, hy, add_zero]; split_ifs <;> omega
      omega

/-- When every operand in `xs` has nesting level at most `b`, at every level `r > b` the number of
operations in `seqChain g default xs` is at most `xs.length - 1`. -/
theorem opsAtLevel_seqChain_le_sub_one {B : Type*} (g : BinaryOp) (default : QExpr B)
    {xs : List (QExpr B)} (hne : xs ≠ []) {b r : ℕ} (hbr : b < r)
    (hle : ∀ z ∈ xs, nestingLevel z ≤ b) :
    opsAtLevel r (seqChain g default xs) ≤ xs.length - 1 := by
  refine le_trans (opsAtLevel_le_opsAbove hbr _) ?_
  cases xs with
  | nil => exact (hne rfl).elim
  | cons x rest =>
      have hx : opsAbove b x = 0 := opsAbove_eq_zero_of_le (hle x List.mem_cons_self)
      have hfold := seqChain_foldl_opsAbove_le g b rest x
        (fun z hz ↦ hle z (List.mem_cons_of_mem x hz))
      simp only [seqChain, List.length_cons, Nat.add_sub_cancel]; omega

private def pairSumReal : List ℝ → List ℝ
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x + y) :: pairSumReal rest

private theorem pairSumReal_sum : ∀ vs : List ℝ, (pairSumReal vs).sum = vs.sum
  | [] | [_] => rfl
  | x :: y :: rest => by
      simp only [pairSumReal, List.sum_cons, pairSumReal_sum rest, add_assoc]

private theorem doublingStep_evalReal_forall₂ {B : Type*} (σ : Interp B) :
    ∀ {xs : List (QExpr B)} {vs : List ℝ},
      List.Forall₂ (fun e v ↦ evalReal σ e = some v) xs vs →
      List.Forall₂ (fun e v ↦ evalReal σ e = some v) (doublingStep .add xs) (pairSumReal vs)
  | [], [], _ => .nil
  | [_], [_], h => h
  | x :: y :: rest, vx :: vy :: vrest, .cons hx (.cons hy hrest) =>
      .cons (by simp [evalReal, hx, hy]) (doublingStep_evalReal_forall₂ σ hrest)

private theorem doublingChainAux_evalReal_add {B : Type*} (σ : Interp B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)} {vs : List ℝ},
      xs ≠ [] → xs.length ≤ fuel →
      List.Forall₂ (fun e v ↦ evalReal σ e = some v) xs vs →
      evalReal σ (doublingChainAux .add (.const 0) fuel xs) = some vs.sum
  | 0, xs, _, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [x], [vx], _, _, .cons hx .nil => by simp [doublingChainAux, hx]
  | fuel + 1, x :: y :: rest, vx :: vy :: vrest, _, hfuel, hrel => by
      have ih := doublingChainAux_evalReal_add σ fuel (by simp)
        (doublingStep_pair_length_le .add x y rest hfuel)
        (doublingStep_evalReal_forall₂ σ hrel)
      change evalReal σ (doublingChainAux .add (.const 0) fuel
        (doublingStep .add (x :: y :: rest))) = _
      rw [ih, pairSumReal_sum]

/-- Semantic evaluation of `doublingChain .add (.const 0)` on a mapped list of real-valued
expressions equals `some` of the sum of their values. -/
theorem evalReal_doublingChain_add {α B : Type*} (σ : Interp B) (as : List α)
    (f : α → QExpr B) (v : α → ℝ) (h : ∀ a ∈ as, evalReal σ (f a) = some (v a)) :
    evalReal σ (doublingChain .add (.const 0) (as.map f)) = some ((as.map v).sum) := by
  cases as with
  | nil => simp
  | cons a rest =>
      have hrel : List.Forall₂ (fun e val ↦ evalReal σ e = some val)
          ((a :: rest).map f) ((a :: rest).map v) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr (fun x hx ↦ h x hx)
      exact doublingChainAux_evalReal_add σ ((a :: rest).map f).length (by simp) le_rfl hrel

private def pairAndBool : List Bool → List Bool
  | [] => []
  | [b] => [b]
  | b₁ :: b₂ :: rest => (b₁ && b₂) :: pairAndBool rest

private theorem pairAndBool_all :
    ∀ bs : List Bool, (pairAndBool bs).foldr Bool.and true = bs.foldr Bool.and true
  | [] | [_] => rfl
  | b₁ :: b₂ :: rest => by
      simp only [pairAndBool, List.foldr_cons, pairAndBool_all rest, Bool.and_assoc]

private theorem doublingStep_evalBool_forall₂ {B : Type*} (σ : Interp B) :
    ∀ {xs : List (QExpr B)} {bs : List Bool},
      List.Forall₂ (fun e b ↦ evalBool σ e = some b) xs bs →
      List.Forall₂ (fun e b ↦ evalBool σ e = some b) (doublingStep .and xs) (pairAndBool bs)
  | [], [], _ => .nil
  | [_], [_], h => h
  | x :: y :: rest, b₁ :: b₂ :: brest, .cons hx (.cons hy hrest) =>
      .cons (by simp [evalBool, hx, hy]) (doublingStep_evalBool_forall₂ σ hrest)

private theorem doublingChainAux_evalBool_and {B : Type*} (σ : Interp B) :
    ∀ (fuel : ℕ) {xs : List (QExpr B)} {bs : List Bool},
      xs ≠ [] → xs.length ≤ fuel →
      List.Forall₂ (fun e b ↦ evalBool σ e = some b) xs bs →
      evalBool σ (doublingChainAux .and (.boolConst true) fuel xs) =
        some (bs.foldr Bool.and true)
  | 0, xs, _, hne, hfuel, _ => by
      cases xs with | nil => exact (hne rfl).elim | cons _ _ => simp at hfuel
  | _ + 1, [x], [b], _, _, .cons hx .nil => by simp [doublingChainAux, hx]
  | fuel + 1, x :: y :: rest, b₁ :: b₂ :: brest, _, hfuel, hrel => by
      have ih := doublingChainAux_evalBool_and σ fuel (by simp)
        (doublingStep_pair_length_le .and x y rest hfuel)
        (doublingStep_evalBool_forall₂ σ hrel)
      change evalBool σ (doublingChainAux .and (.boolConst true) fuel
        (doublingStep .and (x :: y :: rest))) = _
      rw [ih, pairAndBool_all]

/-- Semantic evaluation of `doublingChain .and (.boolConst true)` on a mapped list of boolean
expressions equals `some` of `as.all p`. -/
theorem evalBool_doublingChain_and {α B : Type*} (σ : Interp B) (as : List α)
    (f : α → QExpr B) (p : α → Bool) (h : ∀ a ∈ as, evalBool σ (f a) = some (p a)) :
    evalBool σ (doublingChain .and (.boolConst true) (as.map f)) = some (as.all p) := by
  have hall : ∀ xs : List α, (xs.map p).foldr Bool.and true = xs.all p := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.all_cons, ih]
  cases as with
  | nil => simp
  | cons a rest =>
      have hrel : List.Forall₂ (fun e b ↦ evalBool σ e = some b)
          ((a :: rest).map f) ((a :: rest).map p) := by
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr (fun x hx ↦ h x hx)
      rw [← hall (a :: rest)]
      exact doublingChainAux_evalBool_and σ ((a :: rest).map f).length (by simp) le_rfl hrel

/-- One parallel conjunctive doubling round preserves defined boolean evaluation and conjunction
truth across all elements. -/
theorem evalBool_doublingStep_and_all {B : Type*} (σ : Interp B) :
    ∀ {xs : List (QExpr B)}, (∀ z ∈ xs, (evalBool σ z).isSome) →
      (∀ w ∈ doublingStep .and xs, (evalBool σ w).isSome) ∧
        ((∀ w ∈ doublingStep .and xs, evalBool σ w = some true) ↔
          (∀ z ∈ xs, evalBool σ z = some true))
  | [], _ => by simp
  | [_], h => ⟨h, Iff.rfl⟩
  | x :: y :: rest, h => by
      obtain ⟨bx, hbx⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
      obtain ⟨by_, hby⟩ := Option.isSome_iff_exists.mp
        (h y (List.mem_cons_of_mem x List.mem_cons_self))
      obtain ⟨ihSome, ihTrue⟩ := evalBool_doublingStep_and_all σ
        (fun z hz ↦ h z (List.mem_cons_of_mem x (List.mem_cons_of_mem y hz)))
      refine ⟨fun w hw ↦ ?_, ?_⟩
      · simp only [doublingStep_pair_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · simp [evalBool, hbx, hby]
        · exact ihSome w hw'
      · simp only [doublingStep_pair_cons, List.mem_cons, forall_eq_or_imp, evalBool, hbx, hby,
          Option.some.injEq, Bool.and_eq_true, ihTrue]
        exact ⟨fun ⟨⟨hx, hy⟩, hr⟩ ↦ ⟨hx, hy, hr⟩, fun ⟨hx, hy, hr⟩ ↦ ⟨⟨hx, hy⟩, hr⟩⟩

/-- Conjunctive `doublingChain` over boolean-defined expressions evaluates to `some` and equals
`some true` iff every operand evaluates to `some true`. -/
theorem evalBool_doublingChain_and_of_isSome {B : Type*} (σ : Interp B)
    {xs : List (QExpr B)} (h : ∀ z ∈ xs, (evalBool σ z).isSome) :
    (evalBool σ (doublingChain .and (.boolConst true) xs)).isSome ∧
      (evalBool σ (doublingChain .and (.boolConst true) xs) = some true ↔
        ∀ z ∈ xs, evalBool σ z = some true) := by
  have hId : xs = xs.map id := (List.map_id xs).symm
  let p : QExpr B → Bool := fun z ↦ (evalBool σ z).getD false
  have hp : ∀ z ∈ xs, evalBool σ (id z) = some (p z) := by
    intro z hz
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h z hz)
    simp [p, hb]
  have heval : evalBool σ (doublingChain .and (.boolConst true) xs) = some (xs.all p) := by
    conv_lhs => rw [hId]
    exact evalBool_doublingChain_and σ xs id p hp
  rw [heval]
  refine ⟨rfl, ?_⟩
  simp only [Option.some.injEq, List.all_eq_true]
  refine forall₂_congr fun z hz ↦ ?_
  have hzEq := hp z hz
  simp only [id_eq] at hzEq
  rw [hzEq, Option.some.injEq]

/-! ### Example 3: Values of Expressions under a Variable Interpretation -/

/-- Variable interpretation $b_i = i$ for $i \in \{1, \dots, 6\}$ (indexed by `Fin 6`). -/
def example3Interp : Interp (Fin 6) := fun i ↦ (i.val + 1 : ℝ)

/-- Under $b_i = i$ ($i = 1, \dots, 6$), $w_1 = b_1 \cdot (b_2 + b_3) / b_4$ equals $5 / 4$. -/
theorem evalReal_example1W1 : evalReal example3Interp example1W1 = some (5 / 4) := by
  simp only [example1W1, evalReal, example3Interp, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if ((3 : ℕ) + 1 : ℝ) = 0 then none
    else some (((0 : ℕ) + 1 : ℝ) * (((1 : ℕ) + 1 : ℝ) + ((2 : ℕ) + 1 : ℝ)) /
      ((3 : ℕ) + 1 : ℝ))) = some (5 / 4)
  norm_num

/-- Under $b_i = i$ ($i = 1, \dots, 6$), $w_2$ evaluates to `true`. -/
theorem evalBool_example1W2 : evalBool example3Interp example1W2 = some true := by
  simp only [example1W2, evalBool, evalReal, example3Interp]; norm_num

/-- Under $b_i = i$ ($i = 1, \dots, 6$), $w_3$ evaluates to `false`. -/
theorem evalBool_example1W3 : evalBool example3Interp example1W3 = some false := by
  simp only [example1W3, evalBool, evalReal, example3Interp]; norm_num

theorem evalVal_example1W1 : evalVal example3Interp example1W1 = some (.inl (5 / 4)) := by
  simp [evalVal, evalReal_example1W1]

end Papers.arxiv_2207_11915

end
