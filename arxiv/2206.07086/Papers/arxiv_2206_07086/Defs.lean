module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Briggs, Pavel Panchekha, "Synthesizing
   Mathematical Identities with E-Graphs", arXiv:2206.07086, https://arxiv.org/abs/2206.07086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Grammar, Partial Real Semantics, Range Reduction, and Rewrite Rules

Formalizes the foundational objects of Ian Briggs and Pavel Panchekha,
*Synthesizing Mathematical Identities with E-Graphs* (`arXiv:2206.07086`,
`main.tex`, §§2–4):

- **Range reduction and reconstruction identities** (`§2`, `main.tex:347-378`): pairs `(s, t)`
  witnessing `f x = s (f (t x))` on a domain `D`, together with identity and composition
  `s₁(s₂(f(t₂(t₁(x)))))` (`main.tex:256`).
- **Expression grammar and strict partial real semantics** (`§3.1`, Table 2
  `tbl:invalidDomains`, `main.tex:409-497`): real-valued arithmetic, trigonometric, inverse
  trigonometric, hyperbolic, exponential, logarithmic, and `thefunc` expressions evaluated into
  `Option ℝ` so invalid domains (`b = 0` for division, `x < 0` for `sqrt`, `x ≤ 0` for `log`,
  `x ≤ -1` for `log1p`, `x < -1 ∨ 1 < x` for `asin`/`acos`, `x < 1` for `acosh`, `x = 0` for
  `atan2`, and `cos x = 0` for `tan`) evaluate strictly to `none`.
- **Patterns and domain-preserving sound rewrite rules** (`§3.1`, `main.tex:462-480`): rules
  `lhs ⇝ rhs` whose right-hand side is defined and equal to the left-hand side at every point
  where the left-hand side is defined.
- **Syntactic `thefunc`-composition** (`§4`, `main.tex:624-626`): substituting one candidate
  identity into every occurrence of `thefunc` in another.
-/

public section

namespace Papers.arxiv_2206_07086

/-! ### Range Reduction and Reconstruction Identities (§2) -/

/-- A unary range-reduction and reconstruction identity `(s, t)` representing the functional
equation `f x = s (f (t x))`, where `t` reduces the input domain and `s` reconstructs the
output value (`main.tex:350-358`). -/
@[ext]
structure RangeReduction where
  /-- Reconstruction map applied to `f (t x)`. -/
  s : ℝ → ℝ
  /-- Range-reduction map applied to the argument `x`. -/
  t : ℝ → ℝ

namespace RangeReduction

/-- The trivial identity `(y ↦ y, x ↦ x)` corresponding to `f x = f x` (`main.tex:737`). -/
def id : RangeReduction where
  s := fun y ↦ y
  t := fun x ↦ x

@[simp]
theorem id_s (y : ℝ) : id.s y = y := by
  rw [id]

@[simp]
theorem id_t (x : ℝ) : id.t x = x := by
  rw [id]

/-- Composition of two range-reduction identities (`main.tex:256`, `main.tex:623-626`):
composing `r₁ = (s₁, t₁)` with `r₂ = (s₂, t₂)` yields `(s₁ ∘ s₂, t₂ ∘ t₁)`, corresponding to
`f x = s₁ (s₂ (f (t₂ (t₁ x))))`. -/
def comp (r₁ r₂ : RangeReduction) : RangeReduction where
  s := fun y ↦ r₁.s (r₂.s y)
  t := fun x ↦ r₂.t (r₁.t x)

@[simp]
theorem comp_s (r₁ r₂ : RangeReduction) (y : ℝ) : (r₁.comp r₂).s y = r₁.s (r₂.s y) := by
  rw [comp]

@[simp]
theorem comp_t (r₁ r₂ : RangeReduction) (x : ℝ) : (r₁.comp r₂).t x = r₂.t (r₁.t x) := by
  rw [comp]

/-- `r.SatisfiesOn f D` asserts that `f x = r.s (f (r.t x))` for all `x ∈ D`. -/
def SatisfiesOn (r : RangeReduction) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, f x = r.s (f (r.t x))

/-- `r.ReducesDomain D D'` asserts that the range-reduction map `r.t` sends every `x ∈ D`
into the target domain `D'`. -/
def ReducesDomain (r : RangeReduction) (D D' : Set ℝ) : Prop :=
  ∀ x ∈ D, r.t x ∈ D'

/-- Characterization of `SatisfiesOn`. -/
theorem satisfiesOn_iff (r : RangeReduction) (f : ℝ → ℝ) (D : Set ℝ) :
    r.SatisfiesOn f D ↔ ∀ x ∈ D, f x = r.s (f (r.t x)) :=
  Iff.rfl

/-- Characterization of `ReducesDomain`. -/
theorem reducesDomain_iff (r : RangeReduction) (D D' : Set ℝ) :
    r.ReducesDomain D D' ↔ ∀ x ∈ D, r.t x ∈ D' :=
  Iff.rfl

/-- Apply a satisfied range-reduction identity at a point `x ∈ D`. -/
theorem SatisfiesOn.apply {r : RangeReduction} {f : ℝ → ℝ} {D : Set ℝ}
    (h : r.SatisfiesOn f D) {x : ℝ} (hx : x ∈ D) : f x = r.s (f (r.t x)) :=
  h x hx

/-- Apply a domain-reduction witness at a point `x ∈ D`. -/
theorem ReducesDomain.apply {r : RangeReduction} {D D' : Set ℝ}
    (h : r.ReducesDomain D D') {x : ℝ} (hx : x ∈ D) : r.t x ∈ D' :=
  h x hx

@[simp]
theorem comp_id (r : RangeReduction) : r.comp id = r := by
  ext <;> rfl

@[simp]
theorem id_comp (r : RangeReduction) : id.comp r = r := by
  ext <;> rfl

theorem comp_assoc (r₁ r₂ r₃ : RangeReduction) :
    (r₁.comp r₂).comp r₃ = r₁.comp (r₂.comp r₃) := by
  ext <;> rfl

theorem satisfiesOn_id (f : ℝ → ℝ) (D : Set ℝ) : id.SatisfiesOn f D :=
  fun _ _ ↦ rfl

/-- If `f` satisfies `r₁` on `D₁`, `r₁` maps `D₁` into `D₂`, and `f` satisfies `r₂` on `D₂`,
then `f` satisfies the composed identity `r₁.comp r₂` on `D₁` (`main.tex:256`). -/
theorem SatisfiesOn.comp {r₁ r₂ : RangeReduction} {f : ℝ → ℝ} {D₁ D₂ : Set ℝ}
    (h₁ : r₁.SatisfiesOn f D₁) (hdom : r₁.ReducesDomain D₁ D₂)
    (h₂ : r₂.SatisfiesOn f D₂) :
    (r₁.comp r₂).SatisfiesOn f D₁ := by
  intro x hx
  rw [h₁ x hx, h₂ (r₁.t x) (hdom x hx)]
  rfl

/-- Domain reduction composes transitively. -/
theorem ReducesDomain.comp {r₁ r₂ : RangeReduction} {D₁ D₂ D₃ : Set ℝ}
    (h₁ : r₁.ReducesDomain D₁ D₂) (h₂ : r₂.ReducesDomain D₂ D₃) :
    (r₁.comp r₂).ReducesDomain D₁ D₃ :=
  fun x hx ↦ h₂ (r₁.t x) (h₁ x hx)

end RangeReduction

/-! ### Expression Grammar and Partial Real Semantics (§3.1, Table 2) -/

/-- Unary mathematical operators in the expression grammar (`main.tex:414-420`, Table 2
`tbl:invalidDomains`, `main.tex:486-496`, and `fabs` at `main.tex:576`). -/
inductive UnaryOp where
  | neg
  | abs
  | sqrt
  | sin
  | cos
  | tan
  | asin
  | acos
  | acosh
  | exp
  | log
  | log1p
  deriving DecidableEq, Repr

/-- Binary mathematical operators in the expression grammar (`main.tex:414-417`, Table 2
`tbl:invalidDomains`, `main.tex:486-496`). -/
inductive BinaryOp where
  | add
  | sub
  | mul
  | div
  | atan2
  deriving DecidableEq, Repr

/-- Valid real domain predicate for each unary operator, matching Table 2 (`tbl:invalidDomains`,
`main.tex:486-496`) and guarding `tan` away from `cos x = 0`. -/
def UnaryOp.inDomain : UnaryOp → ℝ → Prop
  | .neg, _ => True
  | .abs, _ => True
  | .sqrt, x => 0 ≤ x
  | .sin, _ => True
  | .cos, _ => True
  | .tan, x => Real.cos x ≠ 0
  | .asin, x => -1 ≤ x ∧ x ≤ 1
  | .acos, x => -1 ≤ x ∧ x ≤ 1
  | .acosh, x => 1 ≤ x
  | .exp, _ => True
  | .log, x => 0 < x
  | .log1p, x => -1 < x

/-- Valid real domain predicate for each binary operator, matching Table 2 (`tbl:invalidDomains`,
`main.tex:488,495`): `div a b` requires `b ≠ 0` and `atan2 y x` requires `x ≠ 0`. -/
def BinaryOp.inDomain : BinaryOp → ℝ → ℝ → Prop
  | .add, _, _ => True
  | .sub, _, _ => True
  | .mul, _, _ => True
  | .div, _, b => b ≠ 0
  | .atan2, _, x => x ≠ 0

/-- Underlying real value of each unary operator on its valid domain. -/
noncomputable def UnaryOp.evalRaw : UnaryOp → ℝ → ℝ
  | .neg, x => -x
  | .abs, x => |x|
  | .sqrt, x => Real.sqrt x
  | .sin, x => Real.sin x
  | .cos, x => Real.cos x
  | .tan, x => Real.tan x
  | .asin, x => Real.arcsin x
  | .acos, x => Real.arccos x
  | .acosh, x => Real.arcosh x
  | .exp, x => Real.exp x
  | .log, x => Real.log x
  | .log1p, x => Real.log (1 + x)

/-- Underlying real value of each binary operator on its valid domain. For `atan2 y x` with
`x ≠ 0`, returns the standard two-argument arctangent in `(-π, π]`. -/
noncomputable def BinaryOp.evalRaw : BinaryOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .atan2, y, x => by
      classical
      exact if 0 < x then Real.arctan (y / x)
        else if 0 ≤ y then Real.arctan (y / x) + Real.pi
        else Real.arctan (y / x) - Real.pi

/-- Strict partial real evaluation of a unary operator: returns `some (op.evalRaw x)` when
`op.inDomain x` holds and `none` outside the valid domain (`tbl:invalidDomains`). -/
noncomputable def UnaryOp.evalPartial (op : UnaryOp) (x : ℝ) : Option ℝ := by
  classical
  exact if op.inDomain x then some (op.evalRaw x) else none

/-- Strict partial real evaluation of a binary operator: returns `some (op.evalRaw a b)` when
`op.inDomain a b` holds and `none` outside the valid domain (`tbl:invalidDomains`). -/
noncomputable def BinaryOp.evalPartial (op : BinaryOp) (a b : ℝ) : Option ℝ := by
  classical
  exact if op.inDomain a b then some (op.evalRaw a b) else none

theorem UnaryOp.evalPartial_eq_some_iff {op : UnaryOp} {x v : ℝ} :
    op.evalPartial x = some v ↔ op.inDomain x ∧ op.evalRaw x = v := by
  classical
  simp only [UnaryOp.evalPartial]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem UnaryOp.evalPartial_eq_none_iff {op : UnaryOp} {x : ℝ} :
    op.evalPartial x = none ↔ ¬ op.inDomain x := by
  classical
  simp only [UnaryOp.evalPartial]
  split_ifs with h <;> simp [h]

theorem BinaryOp.evalPartial_eq_some_iff {op : BinaryOp} {a b v : ℝ} :
    op.evalPartial a b = some v ↔ op.inDomain a b ∧ op.evalRaw a b = v := by
  classical
  simp only [BinaryOp.evalPartial]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem BinaryOp.evalPartial_eq_none_iff {op : BinaryOp} {a b : ℝ} :
    op.evalPartial a b = none ↔ ¬ op.inDomain a b := by
  classical
  simp only [BinaryOp.evalPartial]
  split_ifs with h <;> simp [h]

@[simp]
theorem UnaryOp.evalPartial_neg (x : ℝ) : UnaryOp.neg.evalPartial x = some (-x) := by
  rw [UnaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem UnaryOp.evalPartial_abs (x : ℝ) : UnaryOp.abs.evalPartial x = some |x| := by
  rw [UnaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem UnaryOp.evalPartial_sin (x : ℝ) : UnaryOp.sin.evalPartial x = some (Real.sin x) := by
  rw [UnaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem UnaryOp.evalPartial_cos (x : ℝ) : UnaryOp.cos.evalPartial x = some (Real.cos x) := by
  rw [UnaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem UnaryOp.evalPartial_exp (x : ℝ) : UnaryOp.exp.evalPartial x = some (Real.exp x) := by
  rw [UnaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem BinaryOp.evalPartial_add (a b : ℝ) : BinaryOp.add.evalPartial a b = some (a + b) := by
  rw [BinaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem BinaryOp.evalPartial_sub (a b : ℝ) : BinaryOp.sub.evalPartial a b = some (a - b) := by
  rw [BinaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

@[simp]
theorem BinaryOp.evalPartial_mul (a b : ℝ) : BinaryOp.mul.evalPartial a b = some (a * b) := by
  rw [BinaryOp.evalPartial_eq_some_iff]; exact ⟨trivial, rfl⟩

theorem BinaryOp.evalPartial_div_of_ne_zero {a b : ℝ} (hb : b ≠ 0) :
    BinaryOp.div.evalPartial a b = some (a / b) := by
  rw [BinaryOp.evalPartial_eq_some_iff]; exact ⟨hb, rfl⟩

@[simp]
theorem BinaryOp.evalPartial_div_zero (a : ℝ) : BinaryOp.div.evalPartial a 0 = none := by
  rw [BinaryOp.evalPartial_eq_none_iff]; exact not_not.mpr rfl

/-- Characterization of defined division in partial evaluation. -/
theorem BinaryOp.evalPartial_div_eq_some_iff {a b v : ℝ} :
    BinaryOp.div.evalPartial a b = some v ↔ b ≠ 0 ∧ a / b = v := by
  rw [BinaryOp.evalPartial_eq_some_iff]; rfl

/-- Characterization of defined tangent in partial evaluation. -/
theorem UnaryOp.evalPartial_tan_eq_some_iff {x v : ℝ} :
    UnaryOp.tan.evalPartial x = some v ↔ Real.cos x ≠ 0 ∧ Real.tan x = v := by
  rw [UnaryOp.evalPartial_eq_some_iff]; rfl

/-- Exact Table 2 (`tbl:invalidDomains`, `main.tex:486-496`) invalid-domain equivalences for
partial evaluation. -/
theorem table2_invalid_domains (a b x y : ℝ) :
    (BinaryOp.div.evalPartial a b = none ↔ b = 0) ∧
    (UnaryOp.acos.evalPartial x = none ↔ x < -1 ∨ 1 < x) ∧
    (UnaryOp.acosh.evalPartial x = none ↔ x < 1) ∧
    (UnaryOp.asin.evalPartial x = none ↔ x < -1 ∨ 1 < x) ∧
    (UnaryOp.log.evalPartial x = none ↔ x ≤ 0) ∧
    (UnaryOp.log1p.evalPartial x = none ↔ x ≤ -1) ∧
    (UnaryOp.sqrt.evalPartial x = none ↔ x < 0) ∧
    (BinaryOp.atan2.evalPartial y x = none ↔ x = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [BinaryOp.evalPartial_eq_none_iff]; exact not_not
  · rw [UnaryOp.evalPartial_eq_none_iff]
    change ¬(-1 ≤ x ∧ x ≤ 1) ↔ x < -1 ∨ 1 < x
    constructor <;> intro h
    · by_contra h'
      push Not at h'
      exact h h'
    · rintro ⟨h1, h2⟩
      rcases h with hlt | hgt <;> linarith
  · rw [UnaryOp.evalPartial_eq_none_iff]
    change ¬(1 ≤ x) ↔ x < 1
    exact not_le
  · rw [UnaryOp.evalPartial_eq_none_iff]
    change ¬(-1 ≤ x ∧ x ≤ 1) ↔ x < -1 ∨ 1 < x
    constructor <;> intro h
    · by_contra h'
      push Not at h'
      exact h h'
    · rintro ⟨h1, h2⟩
      rcases h with hlt | hgt <;> linarith
  · rw [UnaryOp.evalPartial_eq_none_iff]
    change ¬(0 < x) ↔ x ≤ 0
    exact not_lt
  · rw [UnaryOp.evalPartial_eq_none_iff]
    change ¬(-1 < x) ↔ x ≤ -1
    exact not_lt
  · rw [UnaryOp.evalPartial_eq_none_iff]
    change ¬(0 ≤ x) ↔ x < 0
    exact not_le
  · rw [BinaryOp.evalPartial_eq_none_iff]; exact not_not

/-- Single-variable mathematical expressions over `ℝ` with an uninterpreted function symbol
`thefunc` (`main.tex:414-421, 516-521`). -/
inductive Expr where
  /-- Real constant. -/
  | const (r : ℝ)
  /-- The single real input variable `x`. -/
  | var
  /-- Call to the target function symbol `thefunc(arg)`. -/
  | thefunc (arg : Expr)
  /-- Application of a unary mathematical operator. -/
  | unary (op : UnaryOp) (arg : Expr)
  /-- Application of a binary mathematical operator. -/
  | binary (op : BinaryOp) (lhs rhs : Expr)

namespace Expr

/-- Strict partial real evaluation of an expression `e` at input `x` with interpretation `f`
for `thefunc` (`main.tex:420-421, 462-468`). -/
noncomputable def evalPartial (f : ℝ → Option ℝ) (x : ℝ) : Expr → Option ℝ
  | .const r => some r
  | .var => some x
  | .thefunc arg => (arg.evalPartial f x).bind f
  | .unary op arg => (arg.evalPartial f x).bind op.evalPartial
  | .binary op lhs rhs =>
      (lhs.evalPartial f x).bind fun a ↦
        (rhs.evalPartial f x).bind fun b ↦
          op.evalPartial a b

@[simp]
theorem evalPartial_const (f : ℝ → Option ℝ) (x r : ℝ) :
    (const r).evalPartial f x = some r := by
  rw [evalPartial]

@[simp]
theorem evalPartial_var (f : ℝ → Option ℝ) (x : ℝ) :
    var.evalPartial f x = some x := by
  rw [evalPartial]

@[simp]
theorem evalPartial_thefunc (f : ℝ → Option ℝ) (x : ℝ) (arg : Expr) :
    (thefunc arg).evalPartial f x = (arg.evalPartial f x).bind f := by
  rw [evalPartial]

@[simp]
theorem evalPartial_unary (f : ℝ → Option ℝ) (x : ℝ) (op : UnaryOp) (arg : Expr) :
    (unary op arg).evalPartial f x = (arg.evalPartial f x).bind op.evalPartial := by
  rw [evalPartial]

@[simp]
theorem evalPartial_binary (f : ℝ → Option ℝ) (x : ℝ) (op : BinaryOp) (lhs rhs : Expr) :
    (binary op lhs rhs).evalPartial f x =
      (lhs.evalPartial f x).bind fun a ↦ (rhs.evalPartial f x).bind fun b ↦ op.evalPartial a b :=
  by rw [evalPartial]

/-- Domain of definition of an expression `e` under interpretation `f`: the set of real points
`x` where `e.evalPartial f x` is defined (`isSome`). -/
def dom (f : ℝ → Option ℝ) (e : Expr) : Set ℝ :=
  {x : ℝ | (e.evalPartial f x).isSome}

theorem mem_dom_iff {f : ℝ → Option ℝ} {e : Expr} {x : ℝ} :
    x ∈ e.dom f ↔ ∃ v : ℝ, e.evalPartial f x = some v := by
  simp only [dom, Set.mem_ofPred_eq, Option.isSome_iff_exists]

/-- Whether an expression contains any occurrence of `thefunc` (`main.tex:725, 768-775`). -/
def hasThefunc : Expr → Bool
  | .const _ => false
  | .var => false
  | .thefunc _ => true
  | .unary _ arg => arg.hasThefunc
  | .binary _ l r => l.hasThefunc || r.hasThefunc

@[simp]
theorem hasThefunc_const (r : ℝ) : (const r).hasThefunc = false := by
  rw [hasThefunc]

@[simp]
theorem hasThefunc_var : var.hasThefunc = false := by
  rw [hasThefunc]

@[simp]
theorem hasThefunc_thefunc (arg : Expr) : (thefunc arg).hasThefunc = true := by
  rw [hasThefunc]

@[simp]
theorem hasThefunc_unary (op : UnaryOp) (arg : Expr) :
    (unary op arg).hasThefunc = arg.hasThefunc := by
  rw [hasThefunc]

@[simp]
theorem hasThefunc_binary (op : BinaryOp) (l r : Expr) :
    (binary op l r).hasThefunc = (l.hasThefunc || r.hasThefunc) := by
  rw [hasThefunc]

/-- Whether an expression mentions the input variable `x`. -/
def hasVar : Expr → Bool
  | .const _ => false
  | .var => true
  | .thefunc arg => arg.hasVar
  | .unary _ arg => arg.hasVar
  | .binary _ l r => l.hasVar || r.hasVar

@[simp]
theorem hasVar_const (r : ℝ) : (const r).hasVar = false := by
  rw [hasVar]

@[simp]
theorem hasVar_var : var.hasVar = true := by
  rw [hasVar]

@[simp]
theorem hasVar_thefunc (arg : Expr) : (thefunc arg).hasVar = arg.hasVar := by
  rw [hasVar]

@[simp]
theorem hasVar_unary (op : UnaryOp) (arg : Expr) :
    (unary op arg).hasVar = arg.hasVar := by
  rw [hasVar]

@[simp]
theorem hasVar_binary (op : BinaryOp) (l r : Expr) :
    (binary op l r).hasVar = (l.hasVar || r.hasVar) := by
  rw [hasVar]

/-- An expression containing no calls to `thefunc` evaluates identically under every
interpretation `f` (`main.tex:768-775`). -/
theorem evalPartial_eq_of_hasThefunc_eq_false {e : Expr} (h : e.hasThefunc = false)
    (f g : ℝ → Option ℝ) (x : ℝ) :
    e.evalPartial f x = e.evalPartial g x := by
  induction e with
  | const r => rfl
  | var => rfl
  | thefunc arg => simp at h
  | unary op arg ih =>
      simp only [hasThefunc_unary] at h
      simp only [evalPartial_unary, ih h]
  | binary op l r ihl ihr =>
      simp only [hasThefunc_binary, Bool.or_eq_false_iff] at h
      simp only [evalPartial_binary, ihl h.1, ihr h.2]

/-- Substitute an expression `u` for every occurrence of `var` in `e`. -/
def substVar (e u : Expr) : Expr :=
  match e with
  | .const r => .const r
  | .var => u
  | .thefunc arg => .thefunc (arg.substVar u)
  | .unary op arg => .unary op (arg.substVar u)
  | .binary op l r => .binary op (l.substVar u) (r.substVar u)

@[simp]
theorem substVar_const (r : ℝ) (u : Expr) : (const r).substVar u = const r := by
  rw [substVar]

@[simp]
theorem substVar_var (u : Expr) : var.substVar u = u := by
  rw [substVar]

@[simp]
theorem substVar_thefunc (arg u : Expr) :
    (thefunc arg).substVar u = thefunc (arg.substVar u) := by
  rw [substVar]

@[simp]
theorem substVar_unary (op : UnaryOp) (arg u : Expr) :
    (unary op arg).substVar u = unary op (arg.substVar u) := by
  rw [substVar]

@[simp]
theorem substVar_binary (op : BinaryOp) (l r u : Expr) :
    (binary op l r).substVar u = binary op (l.substVar u) (r.substVar u) := by
  rw [substVar]

/-- Substituting a defined argument `u` (with `u.evalPartial f x = some v`) into `e`
evaluates `e` at `v`. -/
theorem evalPartial_substVar {e u : Expr} {f : ℝ → Option ℝ} {x v : ℝ}
    (hu : u.evalPartial f x = some v) :
    (e.substVar u).evalPartial f x = e.evalPartial f v := by
  induction e with
  | const r => rfl
  | var => exact hu
  | thefunc arg ih => simp only [substVar_thefunc, evalPartial_thefunc, ih]
  | unary op arg ih => simp only [substVar_unary, evalPartial_unary, ih]
  | binary op l r ihl ihr => simp only [substVar_binary, evalPartial_binary, ihl, ihr]

/-- Compose two candidate identity right-hand sides `e₁` and `e₂` by substituting `e₂` into
every occurrence of `thefunc` in `e₁` (`main.tex:623-626`): each call `thefunc(arg)` becomes
`e₂[x := arg.composeThefunc e₂]`. -/
def composeThefunc (e₁ e₂ : Expr) : Expr :=
  match e₁ with
  | .const r => .const r
  | .var => .var
  | .thefunc arg => e₂.substVar (arg.composeThefunc e₂)
  | .unary op arg => .unary op (arg.composeThefunc e₂)
  | .binary op l r => .binary op (l.composeThefunc e₂) (r.composeThefunc e₂)

@[simp]
theorem composeThefunc_const (r : ℝ) (e₂ : Expr) : (const r).composeThefunc e₂ = const r := by
  rw [composeThefunc]

@[simp]
theorem composeThefunc_var (e₂ : Expr) : var.composeThefunc e₂ = var := by
  rw [composeThefunc]

@[simp]
theorem composeThefunc_thefunc (arg e₂ : Expr) :
    (thefunc arg).composeThefunc e₂ = e₂.substVar (arg.composeThefunc e₂) := by
  rw [composeThefunc]

@[simp]
theorem composeThefunc_unary (op : UnaryOp) (arg e₂ : Expr) :
    (unary op arg).composeThefunc e₂ = unary op (arg.composeThefunc e₂) := by
  rw [composeThefunc]

@[simp]
theorem composeThefunc_binary (op : BinaryOp) (l r e₂ : Expr) :
    (binary op l r).composeThefunc e₂ = binary op (l.composeThefunc e₂) (r.composeThefunc e₂) :=
  by rw [composeThefunc]

/-- Composing a `thefunc`-free expression with anything leaves it unchanged. -/
theorem composeThefunc_of_hasThefunc_eq_false {e₁ : Expr} (h : e₁.hasThefunc = false)
    (e₂ : Expr) :
    e₁.composeThefunc e₂ = e₁ := by
  induction e₁ with
  | const r => rfl
  | var => rfl
  | thefunc _ => simp at h
  | unary op arg ih =>
      simp only [hasThefunc_unary] at h
      simp only [composeThefunc_unary, ih h]
  | binary op l r ihl ihr =>
      simp only [hasThefunc_binary, Bool.or_eq_false_iff] at h
      simp only [composeThefunc_binary, ihl h.1, ihr h.2]

/-- Composing two range-reduction expressions `s₁[thefunc(t₁(x))]` and `s₂[thefunc(t₂(x))]`
produces `s₁[s₂[thefunc(t₂[t₁(x)])]]` (`main.tex:256`). -/
theorem composeThefunc_range_form {s₁ t₁ s₂ t₂ : Expr}
    (hs₁ : s₁.hasThefunc = false) (ht₁ : t₁.hasThefunc = false) :
    (s₁.substVar (.thefunc t₁)).composeThefunc (s₂.substVar (.thefunc t₂)) =
      s₁.substVar (s₂.substVar (.thefunc (t₂.substVar t₁))) := by
  induction s₁ with
  | const r => rfl
  | var =>
      simp only [substVar_var, composeThefunc_thefunc,
        composeThefunc_of_hasThefunc_eq_false ht₁]
      clear hs₁ ht₁
      induction s₂ with
      | const r => rfl
      | var => rfl
      | thefunc arg ih => simp only [substVar_thefunc, ih]
      | unary op arg ih => simp only [substVar_unary, ih]
      | binary op l r ihl ihr => simp only [substVar_binary, ihl, ihr]
  | thefunc _ => simp at hs₁
  | unary op arg ih =>
      simp only [hasThefunc_unary] at hs₁
      simp only [substVar_unary, composeThefunc_unary, ih hs₁]
  | binary op l r ihl ihr =>
      simp only [hasThefunc_binary, Bool.or_eq_false_iff] at hs₁
      simp only [substVar_binary, composeThefunc_binary, ihl hs₁.1, ihr hs₁.2]

/-- Semantic soundness of `composeThefunc` on defined inputs (`main.tex:623-635`): if `f`
satisfies the identity `e₂` everywhere (i.e. `e₂.evalPartial f y = f y` for all `y`), then
whenever `e₁` evaluates to `some w` at `x`, `e₁.composeThefunc e₂` also evaluates to `some w`. -/
theorem evalPartial_composeThefunc_of_some {e₁ e₂ : Expr} {f : ℝ → Option ℝ} {x w : ℝ}
    (h₂ : ∀ y : ℝ, e₂.evalPartial f y = f y) (h₁ : e₁.evalPartial f x = some w) :
    (e₁.composeThefunc e₂).evalPartial f x = some w := by
  induction e₁ generalizing w with
  | const r => exact h₁
  | var => exact h₁
  | thefunc arg ih =>
      simp only [evalPartial_thefunc, Option.bind_eq_some_iff] at h₁
      rcases h₁ with ⟨v, harg, hfv⟩
      have harg' := ih harg
      rw [composeThefunc_thefunc, evalPartial_substVar harg', h₂ v, hfv]
  | unary op arg ih =>
      simp only [evalPartial_unary, Option.bind_eq_some_iff] at h₁
      rcases h₁ with ⟨v, harg, hop⟩
      rw [composeThefunc_unary, evalPartial_unary, ih harg, Option.bind_some, hop]
  | binary op l r ihl ihr =>
      simp only [evalPartial_binary, Option.bind_eq_some_iff] at h₁
      rcases h₁ with ⟨a, hl, b, hr, hop⟩
      rw [composeThefunc_binary, evalPartial_binary, ihl hl, Option.bind_some,
        ihr hr, Option.bind_some, hop]

/-- If `f` satisfies both `e₁` and `e₂` at every real input, then `f` satisfies their
composition `e₁.composeThefunc e₂` at every point in the domain of `f` (`main.tex:612-635`). -/
theorem satisfies_composeThefunc {e₁ e₂ : Expr} {f : ℝ → Option ℝ}
    (h₁ : ∀ y : ℝ, e₁.evalPartial f y = f y) (h₂ : ∀ y : ℝ, e₂.evalPartial f y = f y)
    {x v : ℝ} (hfx : f x = some v) :
    (e₁.composeThefunc e₂).evalPartial f x = some v :=
  evalPartial_composeThefunc_of_some h₂ (by rw [h₁ x, hfx])

end Expr

/-! ### Patterns and Domain-Preserving Rewrite Rules (§3.1) -/

/-- Pattern expressions with pattern variables `pvar n` used to specify rewrite rules in the
e-graph (`main.tex:422-480`). -/
inductive Pat where
  /-- Pattern variable indexed by `ℕ`. -/
  | pvar (n : ℕ)
  /-- Real constant literal. -/
  | const (r : ℝ)
  /-- The expression variable `x`. -/
  | var
  /-- Call to `thefunc`. -/
  | thefunc (arg : Pat)
  /-- Unary mathematical operator. -/
  | unary (op : UnaryOp) (arg : Pat)
  /-- Binary mathematical operator. -/
  | binary (op : BinaryOp) (lhs rhs : Pat)

namespace Pat

/-- Instantiate pattern variables in `p` by ground expressions `σ`. -/
def subst (σ : ℕ → Expr) : Pat → Expr
  | .pvar n => σ n
  | .const r => .const r
  | .var => .var
  | .thefunc arg => .thefunc (arg.subst σ)
  | .unary op arg => .unary op (arg.subst σ)
  | .binary op l r => .binary op (l.subst σ) (r.subst σ)

@[simp]
theorem subst_pvar (σ : ℕ → Expr) (n : ℕ) : (pvar n).subst σ = σ n := by
  rw [subst]

@[simp]
theorem subst_const (σ : ℕ → Expr) (r : ℝ) : (const r).subst σ = .const r := by
  rw [subst]

@[simp]
theorem subst_var (σ : ℕ → Expr) : var.subst σ = .var := by
  rw [subst]

@[simp]
theorem subst_thefunc (σ : ℕ → Expr) (arg : Pat) :
    (thefunc arg).subst σ = .thefunc (arg.subst σ) := by
  rw [subst]

@[simp]
theorem subst_unary (σ : ℕ → Expr) (op : UnaryOp) (arg : Pat) :
    (unary op arg).subst σ = .unary op (arg.subst σ) := by
  rw [subst]

@[simp]
theorem subst_binary (σ : ℕ → Expr) (op : BinaryOp) (l r : Pat) :
    (binary op l r).subst σ = .binary op (l.subst σ) (r.subst σ) := by
  rw [subst]

/-- Strict partial real evaluation of a pattern under interpretation `f`, input `x`, and
pattern-variable valuation `ρ : ℕ → Option ℝ`. -/
noncomputable def evalPartial (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ) : Pat → Option ℝ
  | .pvar n => ρ n
  | .const r => some r
  | .var => some x
  | .thefunc arg => (arg.evalPartial f x ρ).bind f
  | .unary op arg => (arg.evalPartial f x ρ).bind op.evalPartial
  | .binary op l r =>
      (l.evalPartial f x ρ).bind fun a ↦
        (r.evalPartial f x ρ).bind fun b ↦
          op.evalPartial a b

@[simp]
theorem evalPartial_pvar (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ) (n : ℕ) :
    (pvar n).evalPartial f x ρ = ρ n := by
  rw [evalPartial]

@[simp]
theorem evalPartial_const (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ) (r : ℝ) :
    (const r).evalPartial f x ρ = some r := by
  rw [evalPartial]

@[simp]
theorem evalPartial_var (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ) :
    var.evalPartial f x ρ = some x := by
  rw [evalPartial]

@[simp]
theorem evalPartial_thefunc (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ) (arg : Pat) :
    (thefunc arg).evalPartial f x ρ = (arg.evalPartial f x ρ).bind f := by
  rw [evalPartial]

@[simp]
theorem evalPartial_unary (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ)
    (op : UnaryOp) (arg : Pat) :
    (unary op arg).evalPartial f x ρ = (arg.evalPartial f x ρ).bind op.evalPartial := by
  rw [evalPartial]

@[simp]
theorem evalPartial_binary (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ)
    (op : BinaryOp) (l r : Pat) :
    (binary op l r).evalPartial f x ρ =
      (l.evalPartial f x ρ).bind fun a ↦
        (r.evalPartial f x ρ).bind fun b ↦
          op.evalPartial a b := by
  rw [evalPartial]

/-- Evaluating an instantiated pattern `p.subst σ` agrees with evaluating `p` under the
induced valuation `n ↦ (σ n).evalPartial f x`. -/
theorem evalPartial_subst (p : Pat) (σ : ℕ → Expr) (f : ℝ → Option ℝ) (x : ℝ) :
    (p.subst σ).evalPartial f x = p.evalPartial f x (fun n ↦ (σ n).evalPartial f x) := by
  induction p with
  | pvar n => rfl
  | const r => rfl
  | var => rfl
  | thefunc arg ih => simp only [subst_thefunc, Expr.evalPartial_thefunc, evalPartial_thefunc, ih]
  | unary op arg ih => simp only [subst_unary, Expr.evalPartial_unary, evalPartial_unary, ih]
  | binary op l r ihl ihr =>
      simp only [subst_binary, Expr.evalPartial_binary, evalPartial_binary, ihl, ihr]

/-- Embed an expression as a ground pattern (preserving `var` as `Pat.var`). -/
def ofExpr : Expr → Pat
  | .const r => .const r
  | .var => .var
  | .thefunc arg => .thefunc (ofExpr arg)
  | .unary op arg => .unary op (ofExpr arg)
  | .binary op l r => .binary op (ofExpr l) (ofExpr r)

/-- Embed an expression as a pattern by replacing `Expr.var` with pattern variable `pvar v`. -/
def ofExprWithVar (v : ℕ) : Expr → Pat
  | .const r => .const r
  | .var => .pvar v
  | .thefunc arg => .thefunc (ofExprWithVar v arg)
  | .unary op arg => .unary op (ofExprWithVar v arg)
  | .binary op l r => .binary op (ofExprWithVar v l) (ofExprWithVar v r)

@[simp]
theorem ofExprWithVar_const (v : ℕ) (r : ℝ) : ofExprWithVar v (.const r) = .const r := by
  rw [ofExprWithVar]

@[simp]
theorem ofExprWithVar_var (v : ℕ) : ofExprWithVar v .var = .pvar v := by
  rw [ofExprWithVar]

@[simp]
theorem ofExprWithVar_thefunc (v : ℕ) (arg : Expr) :
    ofExprWithVar v (.thefunc arg) = .thefunc (ofExprWithVar v arg) := by
  rw [ofExprWithVar]

@[simp]
theorem ofExprWithVar_unary (v : ℕ) (op : UnaryOp) (arg : Expr) :
    ofExprWithVar v (.unary op arg) = .unary op (ofExprWithVar v arg) := by
  rw [ofExprWithVar]

@[simp]
theorem ofExprWithVar_binary (v : ℕ) (op : BinaryOp) (l r : Expr) :
    ofExprWithVar v (.binary op l r) = .binary op (ofExprWithVar v l) (ofExprWithVar v r) := by
  rw [ofExprWithVar]

theorem evalPartial_ofExpr (e : Expr) (f : ℝ → Option ℝ) (x : ℝ) (ρ : ℕ → Option ℝ) :
    (ofExpr e).evalPartial f x ρ = e.evalPartial f x := by
  induction e with
  | const r => rfl
  | var => rfl
  | thefunc arg ih => simp only [ofExpr, evalPartial_thefunc, Expr.evalPartial_thefunc, ih]
  | unary op arg ih => simp only [ofExpr, evalPartial_unary, Expr.evalPartial_unary, ih]
  | binary op l r ihl ihr =>
      simp only [ofExpr, evalPartial_binary, Expr.evalPartial_binary, ihl, ihr]

theorem evalPartial_ofExprWithVar {e : Expr} {v : ℕ} {f : ℝ → Option ℝ} {x y : ℝ}
    {ρ : ℕ → Option ℝ} (hρ : ρ v = some y) :
    (ofExprWithVar v e).evalPartial f x ρ = e.evalPartial f y := by
  induction e with
  | const r => rfl
  | var => exact hρ
  | thefunc arg ih => simp only [ofExprWithVar, evalPartial_thefunc, Expr.evalPartial_thefunc, ih]
  | unary op arg ih => simp only [ofExprWithVar, evalPartial_unary, Expr.evalPartial_unary, ih]
  | binary op l r ihl ihr =>
      simp only [ofExprWithVar, evalPartial_binary, Expr.evalPartial_binary, ihl, ihr]

/-- If `e` mentions `var` and `ofExprWithVar v e` evaluates to `some w`, then `ρ v` must be
defined. -/
theorem exists_val_of_evalPartial_ofExprWithVar {e : Expr} (hvar : e.hasVar = true)
    {v : ℕ} {f : ℝ → Option ℝ} {x w : ℝ} {ρ : ℕ → Option ℝ}
    (heval : (ofExprWithVar v e).evalPartial f x ρ = some w) :
    ∃ y : ℝ, ρ v = some y := by
  induction e generalizing w with
  | const _ => simp at hvar
  | var => exact ⟨w, heval⟩
  | thefunc arg ih =>
      simp only [ofExprWithVar, evalPartial_thefunc, Option.bind_eq_some_iff] at heval
      rcases heval with ⟨a, ha, _⟩
      exact ih hvar ha
  | unary op arg ih =>
      simp only [ofExprWithVar, evalPartial_unary, Option.bind_eq_some_iff] at heval
      rcases heval with ⟨a, ha, _⟩
      exact ih hvar ha
  | binary op l r ihl ihr =>
      simp only [ofExprWithVar, evalPartial_binary, Option.bind_eq_some_iff] at heval
      rcases heval with ⟨a, ha, b, hb, _⟩
      simp only [Expr.hasVar_binary, Bool.or_eq_true] at hvar
      rcases hvar with hl | hr
      · exact ihl hl ha
      · exact ihr hr hb

end Pat

/-- A directed rewrite rule `lhs ⇝ rhs` over patterns (`main.tex:422-480`). -/
@[ext]
structure RewriteRule where
  /-- Left-hand side pattern matched in the e-graph. -/
  lhs : Pat
  /-- Right-hand side pattern inserted and merged with the matched e-class. -/
  rhs : Pat

namespace RewriteRule

/-- A rewrite rule is domain-preserving and sound for a specific interpretation `f` of
`thefunc` if at every point `(x, ρ)` where `lhs` is defined with value `v`, `rhs` is also
defined with the exact same value `v` (`main.tex:462-468`). -/
def IsDomainPreservingFor (r : RewriteRule) (f : ℝ → Option ℝ) : Prop :=
  ∀ (x : ℝ) (ρ : ℕ → Option ℝ) (v : ℝ),
    r.lhs.evalPartial f x ρ = some v → r.rhs.evalPartial f x ρ = some v

/-- A rewrite rule is universally domain-preserving and sound (suitable for abstract-`thefunc`
deduplication, `main.tex:591-598`) if it is domain-preserving and sound for every
interpretation `f : ℝ → Option ℝ`. -/
def IsDomainPreserving (r : RewriteRule) : Prop :=
  ∀ f : ℝ → Option ℝ, r.IsDomainPreservingFor f

theorem isDomainPreservingFor_iff (r : RewriteRule) (f : ℝ → Option ℝ) :
    r.IsDomainPreservingFor f ↔
      ∀ (x : ℝ) (ρ : ℕ → Option ℝ) (v : ℝ),
        r.lhs.evalPartial f x ρ = some v → r.rhs.evalPartial f x ρ = some v :=
  Iff.rfl

theorem isDomainPreserving_iff (r : RewriteRule) :
    r.IsDomainPreserving ↔ ∀ f : ℝ → Option ℝ, r.IsDomainPreservingFor f :=
  Iff.rfl

/-- Apply a domain-preserving rule at a specific interpretation `f`, input `x`, and
pattern valuation `ρ`. -/
theorem IsDomainPreservingFor.apply {r : RewriteRule} {f : ℝ → Option ℝ}
    (h : r.IsDomainPreservingFor f) {x v : ℝ} {ρ : ℕ → Option ℝ}
    (hlhs : r.lhs.evalPartial f x ρ = some v) :
    r.rhs.evalPartial f x ρ = some v :=
  h x ρ v hlhs

/-- Apply a universally domain-preserving rule at any interpretation `f`. -/
theorem IsDomainPreserving.for_interp {r : RewriteRule} (h : r.IsDomainPreserving)
    (f : ℝ → Option ℝ) : r.IsDomainPreservingFor f :=
  h f

/-- Domain-preservation is preserved under ground instantiation: whenever `(r.lhs.subst σ)` is
defined with value `v`, `(r.rhs.subst σ)` is also defined with value `v`. -/
theorem IsDomainPreservingFor.evalPartial_subst {r : RewriteRule} {f : ℝ → Option ℝ}
    (hr : r.IsDomainPreservingFor f) (σ : ℕ → Expr) {x v : ℝ}
    (hlhs : (r.lhs.subst σ).evalPartial f x = some v) :
    (r.rhs.subst σ).evalPartial f x = some v := by
  rw [Pat.evalPartial_subst] at hlhs ⊢
  exact hr x (fun n ↦ (σ n).evalPartial f x) v hlhs

/-- The forward defining rule `thefunc(a) ⇝ body[x := a]` (`main.tex:518`). -/
def thefuncDefForward (body : Expr) : RewriteRule where
  lhs := .thefunc (.pvar 0)
  rhs := Pat.ofExprWithVar 0 body

@[simp]
theorem thefuncDefForward_lhs (body : Expr) :
    (thefuncDefForward body).lhs = .thefunc (.pvar 0) := by
  rw [thefuncDefForward]

@[simp]
theorem thefuncDefForward_rhs (body : Expr) :
    (thefuncDefForward body).rhs = Pat.ofExprWithVar 0 body := by
  rw [thefuncDefForward]

/-- The backward defining rule `body[x := a] ⇝ thefunc(a)` (`main.tex:518`). -/
def thefuncDefBackward (body : Expr) : RewriteRule where
  lhs := Pat.ofExprWithVar 0 body
  rhs := .thefunc (.pvar 0)

/-- The forward defining rule `thefunc(a) ⇝ body[x := a]` is domain-preserving and sound under
the interpretation `f_body(y) = body.evalPartial (fun _ ↦ none) y` whenever `body` does not
contain `thefunc` (`main.tex:518-521`). -/
theorem thefuncDefForward_isDomainPreservingFor {body : Expr} (hfree : body.hasThefunc = false) :
    (thefuncDefForward body).IsDomainPreservingFor
      (fun y ↦ body.evalPartial (fun _ ↦ none) y) := by
  intro x ρ v hlhs
  simp only [thefuncDefForward, Pat.evalPartial_thefunc, Pat.evalPartial_pvar,
    Option.bind_eq_some_iff] at hlhs ⊢
  rcases hlhs with ⟨y, hρ0, hbody⟩
  rw [Pat.evalPartial_ofExprWithVar hρ0,
    Expr.evalPartial_eq_of_hasThefunc_eq_false hfree _ (fun _ ↦ none) y, hbody]

/-- The backward defining rule `body[x := a] ⇝ thefunc(a)` is domain-preserving and sound under
`f_body` whenever `body` is `thefunc`-free and mentions `x` (`main.tex:518-521`). -/
theorem thefuncDefBackward_isDomainPreservingFor {body : Expr}
    (hfree : body.hasThefunc = false) (hvar : body.hasVar = true) :
    (thefuncDefBackward body).IsDomainPreservingFor
      (fun y ↦ body.evalPartial (fun _ ↦ none) y) := by
  intro x ρ v hlhs
  rcases Pat.exists_val_of_evalPartial_ofExprWithVar hvar hlhs with ⟨y, hρ0⟩
  simp only [thefuncDefBackward] at hlhs ⊢
  rw [Pat.evalPartial_ofExprWithVar hρ0,
    Expr.evalPartial_eq_of_hasThefunc_eq_false hfree _ (fun _ ↦ none) y] at hlhs
  simp only [Pat.evalPartial_thefunc, Pat.evalPartial_pvar, hρ0, Option.bind_some, hlhs]

end RewriteRule

end Papers.arxiv_2206_07086
