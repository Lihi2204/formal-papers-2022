module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Young, "Modeling Asymptotic
   Complexity Using ACL2", arXiv:2205.11700, https://arxiv.org/abs/2205.11700, DOI:
   https://doi.org/10.4204/EPTCS.359.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor

/-!
# Simple Imperative Programming Language and Clocked Operational Semantics

This module formalizes the simple imperative language and step-counting ACL2-style operational
semantics of William D. Young, *Modeling Asymptotic Complexity Using ACL2* (`arXiv:2205.11700`),
Sections 3.1 and 3.2.

## Main definitions

- **Runtime values and environments**: `Papers.arxiv_2205_11700.Value`,
  `Papers.arxiv_2205_11700.Env`, `Papers.arxiv_2205_11700.lookupEnv`,
  `Papers.arxiv_2205_11700.definedEnv`, `Papers.arxiv_2205_11700.storeEnv`.
- **Expression sublanguage**:
  `Papers.arxiv_2205_11700.Expr`, `Papers.arxiv_2205_11700.ExprResult`,
  `Papers.arxiv_2205_11700.exevalError`, `Papers.arxiv_2205_11700.exeval`.
- **Statement sublanguage**:
  `Papers.arxiv_2205_11700.Status`, `Papers.arxiv_2205_11700.Stmt`,
  `Papers.arxiv_2205_11700.Stmt.assignVar`, `Papers.arxiv_2205_11700.Stmt.seqn`,
  `Papers.arxiv_2205_11700.RunResult`, `Papers.arxiv_2205_11700.runError`,
  `Papers.arxiv_2205_11700.runSkip`, `Papers.arxiv_2205_11700.runAssignment`,
  `Papers.arxiv_2205_11700.runReturn`, `Papers.arxiv_2205_11700.run`.

## Main results

- `Papers.arxiv_2205_11700.exeval_arith_example`: concrete expression evaluation example
  from Section 3.1 (`(+ x (* y 10))` evaluates to `57` in `5` steps).
- `Papers.arxiv_2205_11700.run_steps_add`, `Papers.arxiv_2205_11700.run_seq_ok`,
  `Papers.arxiv_2205_11700.run_seq_of_ne_ok`: step-shift linearity and sequential composition
  laws for the clocked interpreter.

## Source correspondence

- `modeling-asymptotic-complexity-in-acl2.tex`,
  Section 3.1: `Expr`, `exeval`, and
  `exeval_arith_example` (lines 354–357).
- Section 3.2: `Status`, `Stmt`, `runSkip`, `runAssignment`, `runReturn`,
  and `run`.
-/

public section

namespace Papers.arxiv_2205_11700

/-- Runtime values in the imperative language: rational numbers (embedding integers), booleans,
symbols (strings), and lists of values. -/
inductive Value where
  | num : ℚ → Value
  | bool : Bool → Value
  | sym : String → Value
  | list : List Value → Value

instance : Inhabited Value := ⟨.bool false⟩

namespace Value

mutual
  /-- Structural decidable equality procedure for `Value`. -/
  def decEqAux : (a b : Value) → Decidable (a = b)
    | .num q₁, .num q₂ =>
      if h : q₁ = q₂ then isTrue (by subst h; rfl)
      else isFalse (fun h' ↦ h (Value.num.inj h'))
    | .bool b₁, .bool b₂ =>
      if h : b₁ = b₂ then isTrue (by subst h; rfl)
      else isFalse (fun h' ↦ h (Value.bool.inj h'))
    | .sym s₁, .sym s₂ =>
      if h : s₁ = s₂ then isTrue (by subst h; rfl)
      else isFalse (fun h' ↦ h (Value.sym.inj h'))
    | .list xs, .list ys =>
      match decEqList xs ys with
      | isTrue h => isTrue (by subst h; rfl)
      | isFalse h => isFalse (fun h' ↦ h (Value.list.inj h'))
    | .num _, .bool _ | .num _, .sym _ | .num _, .list _
    | .bool _, .num _ | .bool _, .sym _ | .bool _, .list _
    | .sym _, .num _ | .sym _, .bool _ | .sym _, .list _
    | .list _, .num _ | .list _, .bool _ | .list _, .sym _ => isFalse (by intro h; cases h)

  /-- Decidable equality on lists of `Value`. -/
  def decEqList : (xs ys : List Value) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match decEqAux x y, decEqList xs ys with
      | isTrue hx, isTrue hxs => isTrue (by subst hx; subst hxs; rfl)
      | isFalse hx, _ => isFalse (fun h ↦ hx (List.cons.inj h).1)
      | _, isFalse hxs => isFalse (fun h ↦ hxs (List.cons.inj h).2)
end

instance : DecidableEq Value := decEqAux

/-- Truthiness predicate matching ACL2 conditional tests (`nil` / `.bool false` is false). -/
def isTruthy : Value → Bool
  | .bool false => false
  | _ => true

/-- Extracts a rational number if the value is a number. -/
def asNum? : Value → Option ℚ
  | .num q => some q
  | _ => none

/-- Extracts an integer if the value is an integral number (`q.den = 1`). -/
def asInt? : Value → Option ℤ
  | .num q => if q.den = 1 then some q.num else none
  | _ => none

/-- Extracts a natural number if the value is a non-negative integer (`q.den = 1 ∧ 0 ≤ q.num`). -/
def asNat? : Value → Option ℕ
  | .num q => if q.den = 1 ∧ 0 ≤ q.num then some q.num.toNat else none
  | _ => none

/-- Extracts the underlying list if the value is a list literal. -/
def asList? : Value → Option (List Value)
  | .list xs => some xs
  | _ => none

/-- Length of a value (`xs.length` on lists, `0` otherwise), matching ACL2 `len`. -/
def len : Value → ℕ
  | .list xs => xs.length
  | _ => 0

@[simp]
theorem isTruthy_bool (b : Bool) : (Value.bool b).isTruthy = b := by
  cases b <;> rfl

@[simp]
theorem isTruthy_num (q : ℚ) : (Value.num q).isTruthy = true := by rfl

@[simp]
theorem isTruthy_sym (s : String) : (Value.sym s).isTruthy = true := by rfl

@[simp]
theorem isTruthy_list (xs : List Value) : (Value.list xs).isTruthy = true := by rfl

@[simp]
theorem asNum?_num (q : ℚ) : (Value.num q).asNum? = some q := by rfl

@[simp]
theorem asInt?_num_intCast (k : ℤ) : (Value.num (k : ℚ)).asInt? = some k := by
  simp [asInt?]

@[simp]
theorem asNat?_num_natCast (n : ℕ) : (Value.num (n : ℚ)).asNat? = some n := by
  simp [asNat?]

@[simp]
theorem asNat?_num_intCast (k : ℤ) :
    (Value.num (k : ℚ)).asNat? = if 0 ≤ k then some k.toNat else none := by
  simp [asNat?]

@[simp]
theorem asList?_list (xs : List Value) : (Value.list xs).asList? = some xs := by rfl

@[simp]
theorem len_list (xs : List Value) : (Value.list xs).len = xs.length := by rfl

end Value

/-- Variable association list (`alist`) mapping variable names to `Value`s. -/
abbrev Env := List (String × Value)

/-- Looks up the first binding for `name` in an association list `vars`. -/
def lookupEnv (name : String) : Env → Option Value
  | [] => none
  | (k, v) :: rest => if name == k then some v else lookupEnv name rest

/-- Returns `true` iff `name` is bound in `vars` (`definedp`). -/
def definedEnv (name : String) (vars : Env) : Bool :=
  (lookupEnv name vars).isSome

/-- Updates the first binding of `name` in `vars` to `v`, or appends `(name, v)` at the end
if `name` is absent, matching ACL2 `store` / `put-assoc-equal`. -/
def storeEnv (name : String) (v : Value) : Env → Env
  | [] => [(name, v)]
  | (k, val) :: rest =>
    if name == k then (k, v) :: rest else (k, val) :: storeEnv name v rest

@[simp]
theorem lookupEnv_nil (name : String) : lookupEnv name [] = none := by rfl

@[simp]
theorem lookupEnv_cons (name k : String) (v : Value) (rest : Env) :
    lookupEnv name ((k, v) :: rest) = if name == k then some v else lookupEnv name rest := by rfl

/-- `definedEnv name vars = true` iff `name` is bound to some value in `vars`. -/
theorem definedEnv_iff (name : String) (vars : Env) :
    definedEnv name vars = true ↔ ∃ v, lookupEnv name vars = some v := by
  simp [definedEnv, Option.isSome_iff_exists]

@[simp]
theorem storeEnv_nil (name : String) (v : Value) :
    storeEnv name v [] = [(name, v)] := by rfl

@[simp]
theorem storeEnv_cons (name k : String) (v val : Value) (rest : Env) :
    storeEnv name v ((k, val) :: rest) =
      if name == k then (k, v) :: rest else (k, val) :: storeEnv name v rest := by rfl

@[simp]
theorem lookupEnv_storeEnv_self (name : String) (v : Value) (vars : Env) :
    lookupEnv name (storeEnv name v vars) = some v := by
  induction vars with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    by_cases h : name = k
    · subst h; simp
    · simp [h, ih]

@[simp]
theorem lookupEnv_storeEnv_of_ne {k₁ k₂ : String} (h : k₁ ≠ k₂) (v : Value) (vars : Env) :
    lookupEnv k₁ (storeEnv k₂ v vars) = lookupEnv k₁ vars := by
  induction vars with
  | nil => simp [h]
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    by_cases h₂ : k₂ = k
    · subst h₂; simp [h]
    · by_cases h₁ : k₁ = k
      · subst h₁; simp [h₂]
      · simp [h₁, h₂, ih]

theorem lookupEnv_storeEnv (k₁ k₂ : String) (v : Value) (vars : Env) :
    lookupEnv k₁ (storeEnv k₂ v vars) = if k₁ = k₂ then some v else lookupEnv k₁ vars := by
  by_cases h : k₁ = k₂
  · subst h; simp
  · simp [h]

@[simp]
theorem storeEnv_storeEnv_self (name : String) (v₁ v₂ : Value) (vars : Env) :
    storeEnv name v₂ (storeEnv name v₁ vars) = storeEnv name v₂ vars := by
  induction vars with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    by_cases h : name = k
    · subst h; simp
    · simp [h, ih]

theorem storeEnv_comm_of_isSome_left {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    {vars : Env} (hk₁ : (lookupEnv k₁ vars).isSome) (v₁ v₂ : Value) :
    storeEnv k₂ v₂ (storeEnv k₁ v₁ vars) = storeEnv k₁ v₁ (storeEnv k₂ v₂ vars) := by
  induction vars with
  | nil => simp at hk₁
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    by_cases h₁ : k₁ = k
    · subst h₁
      have h₂ : k₂ ≠ k₁ := Ne.symm hne
      simp [h₂]
    · by_cases h₂ : k₂ = k
      · subst h₂
        simp [h₁]
      · have hk₁' : (lookupEnv k₁ tl).isSome := by simpa [h₁] using hk₁
        simp [h₁, h₂, ih hk₁']

theorem storeEnv_comm_of_isSome_right {k₁ k₂ : String} (hne : k₁ ≠ k₂)
    {vars : Env} (hk₂ : (lookupEnv k₂ vars).isSome) (v₁ v₂ : Value) :
    storeEnv k₂ v₂ (storeEnv k₁ v₁ vars) = storeEnv k₁ v₁ (storeEnv k₂ v₂ vars) :=
  (storeEnv_comm_of_isSome_left (Ne.symm hne) hk₂ v₂ v₁).symm

theorem storeEnv_id_of_lookup {k : String} {v : Value} {vars : Env}
    (hk : lookupEnv k vars = some v) : storeEnv k v vars = vars := by
  induction vars with
  | nil => simp at hk
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    by_cases hkk : k = k'
    · subst hkk
      have hv : v' = v := Option.some.inj (by simpa using hk)
      subst hv
      simp
    · have hk' : lookupEnv k tl = some v := by
        simpa [lookupEnv_cons, beq_iff_eq, hkk] using hk
      simp [hkk, ih hk']

/-- Expressions in the simple imperative language. -/
inductive Expr where
  | var : String → Expr
  | lit : Value → Expr
  | eq : Expr → Expr → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | idiv : Expr → Expr → Expr
  | lt : Expr → Expr → Expr
  | le : Expr → Expr → Expr
  | gt : Expr → Expr → Expr
  | ge : Expr → Expr → Expr
  | len : Expr → Expr
  | ind : Expr → Expr → Expr
  deriving DecidableEq

/-- Triple `(ok, val, steps)` returned by expression evaluation `exeval`. -/
@[ext]
structure ExprResult where
  /-- `true` if evaluation succeeded without type, lookup, or bounds errors. -/
  ok : Bool
  /-- Evaluated value when `ok = true`. -/
  val : Value
  /-- Step count assessed for the expression evaluation. -/
  steps : ℕ
  deriving DecidableEq

/-- Error result `(false, nil, 0)` returned by `exeval` on failure (`exeval-error`). -/
def exevalError : ExprResult :=
  { ok := false, val := .bool false, steps := 0 }

private def evalNumArith (op : ℚ → ℚ → ℚ) (r₁ r₂ : ExprResult) : ExprResult :=
  match r₁.ok, r₂.ok, r₁.val, r₂.val with
  | true, true, .num q₁, .num q₂ =>
    { ok := true, val := .num (op q₁ q₂), steps := 1 + r₁.steps + r₂.steps }
  | _, _, _, _ => exevalError

private def evalNumRel (op : ℚ → ℚ → Bool) (r₁ r₂ : ExprResult) : ExprResult :=
  match r₁.ok, r₂.ok, r₁.val, r₂.val with
  | true, true, .num q₁, .num q₂ =>
    { ok := true, val := .bool (op q₁ q₂), steps := 1 + r₁.steps + r₂.steps }
  | _, _, _, _ => exevalError

/-- Expression evaluator `(exeval x status vars)`, returning `(ok, val, steps)`
with strict error checking on types, defined variables, nonzero divisors, and list bounds. -/
def exeval (x : Expr) (status : Bool) (vars : Env) : ExprResult :=
  if !status then
    exevalError
  else
    match x with
    | .var s =>
      match lookupEnv s vars with
      | some v => { ok := true, val := v, steps := 1 }
      | none => exevalError
    | .lit v => { ok := true, val := v, steps := 1 }
    | .eq e₁ e₂ => evalNumRel (fun a b ↦ decide (a = b)) (exeval e₁ true vars) (exeval e₂ true vars)
    | .add e₁ e₂ => evalNumArith (· + ·) (exeval e₁ true vars) (exeval e₂ true vars)
    | .sub e₁ e₂ => evalNumArith (· - ·) (exeval e₁ true vars) (exeval e₂ true vars)
    | .mul e₁ e₂ => evalNumArith (· * ·) (exeval e₁ true vars) (exeval e₂ true vars)
    | .idiv e₁ e₂ =>
      let r₁ := exeval e₁ true vars
      let r₂ := exeval e₂ true vars
      match r₁.ok, r₂.ok, r₁.val, r₂.val with
      | true, true, .num q₁, .num q₂ =>
        if q₂ = 0 then exevalError
        else { ok := true, val := .num (Rat.floor (q₁ / q₂)), steps := 1 + r₁.steps + r₂.steps }
      | _, _, _, _ => exevalError
    | .lt e₁ e₂ => evalNumRel (fun a b ↦ decide (a < b)) (exeval e₁ true vars) (exeval e₂ true vars)
    | .le e₁ e₂ => evalNumRel (fun a b ↦ decide (a ≤ b)) (exeval e₁ true vars) (exeval e₂ true vars)
    | .gt e₁ e₂ => evalNumRel (fun a b ↦ decide (a > b)) (exeval e₁ true vars) (exeval e₂ true vars)
    | .ge e₁ e₂ => evalNumRel (fun a b ↦ decide (a ≥ b)) (exeval e₁ true vars) (exeval e₂ true vars)
    | .len e =>
      let r := exeval e true vars
      match r.ok, r.val with
      | true, .list xs => { ok := true, val := .num xs.length, steps := 1 + r.steps }
      | _, _ => exevalError
    | .ind e₁ e₂ =>
      let r₁ := exeval e₁ true vars
      let r₂ := exeval e₂ true vars
      if r₁.ok && r₂.ok then
        match r₁.val.asNat?, r₂.val.asList? with
        | some i, some xs =>
          if hi : i < xs.length then
            { ok := true, val := xs[i]'hi, steps := 1 + r₁.steps + r₂.steps }
          else
            exevalError
        | _, _ => exevalError
      else
        exevalError

@[simp]
theorem exevalError_ok : exevalError.ok = false := by rfl

@[simp]
theorem exevalError_steps : exevalError.steps = 0 := by rfl

@[simp]
theorem exeval_false (x : Expr) (vars : Env) :
    exeval x false vars = exevalError := by
  rw [exeval.eq_def]; simp

theorem exeval_var_of_some {s : String} {vars : Env} {v : Value}
    (h : lookupEnv s vars = some v) :
    exeval (.var s) true vars = { ok := true, val := v, steps := 1 } := by
  simp [exeval, h]

theorem exeval_var_of_none {s : String} {vars : Env} (h : lookupEnv s vars = none) :
    exeval (.var s) true vars = exevalError := by
  simp [exeval, h]

@[simp]
theorem exeval_lit (v : Value) (vars : Env) :
    exeval (.lit v) true vars = { ok := true, val := v, steps := 1 } := by rfl

theorem exeval_eq_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.eq e₁ e₂) true vars =
      { ok := true, val := .bool (decide (q₁ = q₂)), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumRel, h₁, h₂]

theorem exeval_add_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.add e₁ e₂) true vars =
      { ok := true, val := .num (q₁ + q₂), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumArith, h₁, h₂]

theorem exeval_sub_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.sub e₁ e₂) true vars =
      { ok := true, val := .num (q₁ - q₂), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumArith, h₁, h₂]

theorem exeval_mul_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.mul e₁ e₂) true vars =
      { ok := true, val := .num (q₁ * q₂), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumArith, h₁, h₂]

theorem exeval_idiv_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (hq₂ : q₂ ≠ 0)
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.idiv e₁ e₂) true vars =
      { ok := true, val := .num (Rat.floor (q₁ / q₂)), steps := 1 + k₁ + k₂ } := by
  simp [exeval, h₁, h₂, hq₂]

theorem exeval_lt_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.lt e₁ e₂) true vars =
      { ok := true, val := .bool (decide (q₁ < q₂)), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumRel, h₁, h₂]

theorem exeval_le_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.le e₁ e₂) true vars =
      { ok := true, val := .bool (decide (q₁ ≤ q₂)), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumRel, h₁, h₂]

theorem exeval_gt_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.gt e₁ e₂) true vars =
      { ok := true, val := .bool (decide (q₁ > q₂)), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumRel, h₁, h₂]

theorem exeval_ge_of_num {e₁ e₂ : Expr} {vars : Env} {q₁ q₂ : ℚ} {k₁ k₂ : ℕ}
    (h₁ : exeval e₁ true vars = { ok := true, val := .num q₁, steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .num q₂, steps := k₂ }) :
    exeval (.ge e₁ e₂) true vars =
      { ok := true, val := .bool (decide (q₂ ≤ q₁)), steps := 1 + k₁ + k₂ } := by
  simp [exeval, evalNumRel, h₁, h₂]

theorem exeval_len_of_list {e : Expr} {vars : Env} {xs : List Value} {k : ℕ}
    (h : exeval e true vars = { ok := true, val := .list xs, steps := k }) :
    exeval (.len e) true vars = { ok := true, val := .num xs.length, steps := 1 + k } := by
  simp [exeval, h]

theorem exeval_ind_of_nat_list {e₁ e₂ : Expr} {vars : Env} {i : ℕ} {xs : List Value}
    {k₁ k₂ : ℕ} (hi : i < xs.length)
    (h₁ : exeval e₁ true vars = { ok := true, val := .num (i : ℚ), steps := k₁ })
    (h₂ : exeval e₂ true vars = { ok := true, val := .list xs, steps := k₂ }) :
    exeval (.ind e₁ e₂) true vars =
      { ok := true, val := xs[i]'hi, steps := 1 + k₁ + k₂ } := by
  simp [exeval, h₁, h₂, hi]

private theorem evalNumRel_ok_eq_false (op : ℚ → ℚ → Bool) {e₁ e₂ : Expr} {vars : Env}
    (h : ¬ ∃ q₁ q₂ : ℚ,
      (exeval e₁ true vars).ok = true ∧ (exeval e₁ true vars).val = .num q₁ ∧
      (exeval e₂ true vars).ok = true ∧ (exeval e₂ true vars).val = .num q₂) :
    (evalNumRel op (exeval e₁ true vars) (exeval e₂ true vars)).ok = false := by
  simp only [evalNumRel]
  cases hok₁ : (exeval e₁ true vars).ok
  · simp
  · cases hok₂ : (exeval e₂ true vars).ok
    · simp
    · cases hv₁ : (exeval e₁ true vars).val
      · cases hv₂ : (exeval e₂ true vars).val
        · next q₁ q₂ => exact False.elim (h ⟨q₁, q₂, hok₁, hv₁, hok₂, hv₂⟩)
        all_goals simp
      all_goals simp

theorem exeval_eq_of_not_ok {e₁ e₂ : Expr} {vars : Env}
    (h : ¬ ∃ q₁ q₂ : ℚ,
      (exeval e₁ true vars).ok = true ∧ (exeval e₁ true vars).val = .num q₁ ∧
      (exeval e₂ true vars).ok = true ∧ (exeval e₂ true vars).val = .num q₂) :
    (exeval (.eq e₁ e₂) true vars).ok = false := by
  rw [exeval.eq_def]
  exact evalNumRel_ok_eq_false _ h

theorem exeval_lt_of_not_ok {e₁ e₂ : Expr} {vars : Env}
    (h : ¬ ∃ q₁ q₂ : ℚ,
      (exeval e₁ true vars).ok = true ∧ (exeval e₁ true vars).val = .num q₁ ∧
      (exeval e₂ true vars).ok = true ∧ (exeval e₂ true vars).val = .num q₂) :
    (exeval (.lt e₁ e₂) true vars).ok = false := by
  rw [exeval.eq_def]
  exact evalNumRel_ok_eq_false _ h

/-- If `e` does not evaluate cleanly to a list, then `(.len e)` fails with `ok = false`. -/
theorem exeval_len_of_not_list {e : Expr} {vars : Env}
    (h : ¬ ∃ xs : List Value,
      (exeval e true vars).ok = true ∧ (exeval e true vars).val = .list xs) :
    (exeval (.len e) true vars).ok = false := by
  rw [exeval.eq_def]
  dsimp only
  cases hok : (exeval e true vars).ok
  · simp
  · cases hv : (exeval e true vars).val
    · simp
    · simp
    · simp
    · next xs => exact False.elim (h ⟨xs, hok, hv⟩)

/-- If the left operand of `(.sub e₁ e₂)` fails, then subtraction fails with `ok = false`. -/
theorem exeval_sub_of_not_ok_left {e₁ e₂ : Expr} {vars : Env}
    (h : (exeval e₁ true vars).ok = false) :
    (exeval (.sub e₁ e₂) true vars).ok = false := by
  rw [exeval.eq_def]
  simp [evalNumArith, h]

/-- Concrete expression evaluation example from Section 3.1 (lines 354–357):
`(+ (var x) (* (var y) (lit . 10)))` on `[(x . 7), (y . 5)]` yields `(T 57 5)`. -/
theorem exeval_arith_example :
    exeval (.add (.var "x") (.mul (.var "y") (.lit (.num 10)))) true
      [("x", .num 7), ("y", .num 5)] =
      { ok := true, val := .num 57, steps := 5 } := by
  rw [exeval_add_of_num (q₁ := 7) (q₂ := 50) (k₁ := 1) (k₂ := 3)]
  · norm_num
  · rfl
  · rw [exeval_mul_of_num (q₁ := 5) (q₂ := 10) (k₁ := 1) (k₂ := 1) rfl rfl]
    norm_num

/-- Execution status for statement evaluation. -/
inductive Status where
  | ok
  | returned
  | error
  | timedOut
  deriving DecidableEq, Repr

/-- Statements in the simple imperative language. -/
inductive Stmt where
  | skip : Stmt
  | assign : Expr → Expr → Stmt
  | ret : Expr → Stmt
  | ifElse : Expr → Stmt → Stmt → Stmt
  | while : Expr → Stmt → Stmt
  | seq : Stmt → Stmt → Stmt
  deriving DecidableEq

namespace Stmt

/-- Convenience constructor `(assign (var name) e)`. -/
abbrev assignVar (name : String) (e : Expr) : Stmt :=
  .assign (.var name) e

/-- Sequential composition of a list of statements (`seqn`), matching footnote 3. -/
def seqn : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: rest => .seq s (seqn rest)

@[simp]
theorem seqn_nil : seqn [] = .skip := by rfl

@[simp]
theorem seqn_singleton (s : Stmt) : seqn [s] = s := by rfl

@[simp]
theorem seqn_cons_cons (s₁ s₂ : Stmt) (rest : List Stmt) :
    seqn (s₁ :: s₂ :: rest) = .seq s₁ (seqn (s₂ :: rest)) := by rfl

end Stmt

/-- Triple `(status, vars, steps)` returned by statement execution `run`. -/
@[ext]
structure RunResult where
  /-- Final execution status. -/
  status : Status
  /-- Final variable association list. -/
  vars : Env
  /-- Total execution steps recorded. -/
  steps : ℕ
  deriving DecidableEq

/-- Error result `(.error, vars, 0)` returned on runtime failure (`run-error`). -/
def runError (vars : Env) : RunResult :=
  { status := .error, vars := vars, steps := 0 }

@[simp]
theorem runError_status (vars : Env) : (runError vars).status = .error := by rfl

@[simp]
theorem runError_vars (vars : Env) : (runError vars).vars = vars := by rfl

@[simp]
theorem runError_steps (vars : Env) : (runError vars).steps = 0 := by rfl

/-- Execution of `(skip)` (`run-skip`, ). -/
def runSkip (vars : Env) (steps : ℕ) : RunResult :=
  { status := .ok, vars := vars, steps := steps }

/-- Execution of `(assign lhs rhs)` (`run-assignment`, ). -/
def runAssignment (lhs rhs : Expr) (vars : Env) (steps : ℕ) : RunResult :=
  let evalRes := exeval rhs true vars
  match lhs, evalRes.ok with
  | .var name, true =>
    { status := .ok, vars := storeEnv name evalRes.val vars, steps := 1 + evalRes.steps + steps }
  | _, _ => runError vars

/-- Execution of `(return e)` (`run-return`, ), storing the
evaluated result in variable `"result"` and setting status to `.returned`. -/
def runReturn (e : Expr) (vars : Env) (steps : ℕ) : RunResult :=
  let evalRes := exeval e true vars
  if evalRes.ok then
    { status := .returned, vars := storeEnv "result" evalRes.val vars,
      steps := 1 + evalRes.steps + steps }
  else
    runError vars

/-- Clocked operational interpreter `(run stmt status vars steps count)`. -/
def run (stmt : Stmt) (status : Status) (vars : Env) (steps count : ℕ) : RunResult :=
  if status != .ok then
    { status := status, vars := vars, steps := steps }
  else
    match count with
    | 0 => { status := .timedOut, vars := vars, steps := steps }
    | count' + 1 =>
      match stmt with
      | .skip => runSkip vars steps
      | .assign lhs rhs => runAssignment lhs rhs vars steps
      | .ret e => runReturn e vars steps
      | .seq s₁ s₂ =>
        let r₁ := run s₁ status vars steps (count' + 1)
        run s₂ r₁.status r₁.vars r₁.steps (count' + 1)
      | .ifElse cond s₁ s₂ =>
        let evalRes := exeval cond true vars
        if !evalRes.ok then
          runError vars
        else if evalRes.val.isTruthy then
          run s₁ status vars (1 + steps + evalRes.steps) (count' + 1)
        else
          run s₂ status vars (1 + steps + evalRes.steps) (count' + 1)
      | .while cond body =>
        let testRes := exeval cond true vars
        if !testRes.ok then
          runError vars
        else if testRes.val.isTruthy then
          let bodyRes := run body status vars (1 + steps + testRes.steps) (count' + 1)
          run (.while cond body) bodyRes.status bodyRes.vars bodyRes.steps count'
        else
          { status := .ok, vars := vars, steps := 1 + testRes.steps + steps }
termination_by (count, sizeOf stmt)

@[simp]
theorem run_of_ne_ok (stmt : Stmt) {status : Status} (h : status ≠ .ok)
    (vars : Env) (steps count : ℕ) :
    run stmt status vars steps count = { status := status, vars := vars, steps := steps } := by
  rw [run.eq_def]
  have hne : (status != .ok) = true := bne_iff_ne.mpr h
  simp [hne]

@[simp]
theorem run_zero (stmt : Stmt) (vars : Env) (steps : ℕ) :
    run stmt .ok vars steps 0 = { status := .timedOut, vars := vars, steps := steps } := by
  rw [run.eq_def]; simp

theorem run_skip_succ (vars : Env) (steps count : ℕ) :
    run .skip .ok vars steps (count + 1) = { status := .ok, vars := vars, steps := steps } := by
  rw [run.eq_def]; simp [runSkip]

theorem run_assign_succ (lhs rhs : Expr) (vars : Env) (steps count : ℕ) :
    run (.assign lhs rhs) .ok vars steps (count + 1) = runAssignment lhs rhs vars steps := by
  rw [run.eq_def]; simp

theorem run_assignVar_of_ok {name : String} {rhs : Expr} {vars : Env} {v : Value} {k : ℕ}
    (h : exeval rhs true vars = { ok := true, val := v, steps := k }) (steps count : ℕ) :
    run (Stmt.assignVar name rhs) .ok vars steps (count + 1) =
      { status := .ok, vars := storeEnv name v vars, steps := 1 + k + steps } := by
  rw [run.eq_def]; simp [runAssignment, h]

theorem run_ret_succ (e : Expr) (vars : Env) (steps count : ℕ) :
    run (.ret e) .ok vars steps (count + 1) = runReturn e vars steps := by
  rw [run.eq_def]; simp

theorem run_ret_of_ok {e : Expr} {vars : Env} {v : Value} {k : ℕ}
    (h : exeval e true vars = { ok := true, val := v, steps := k }) (steps count : ℕ) :
    run (.ret e) .ok vars steps (count + 1) =
      { status := .returned, vars := storeEnv "result" v vars, steps := 1 + k + steps } := by
  rw [run.eq_def]; simp [runReturn, h]

theorem run_seq_succ (s₁ s₂ : Stmt) (vars : Env) (steps count : ℕ) :
    run (.seq s₁ s₂) .ok vars steps (count + 1) =
      let r₁ := run s₁ .ok vars steps (count + 1)
      run s₂ r₁.status r₁.vars r₁.steps (count + 1) := by
  rw [run.eq_def]; simp

theorem run_seq_of_ne_ok {s₁ s₂ : Stmt} {vars : Env} {steps count : ℕ}
    (h : (run s₁ .ok vars steps (count + 1)).status ≠ .ok) :
    run (.seq s₁ s₂) .ok vars steps (count + 1) = run s₁ .ok vars steps (count + 1) := by
  rw [run_seq_succ]
  simp [h]

theorem run_seq_of_ok {s₁ s₂ : Stmt} {vars : Env} {steps count : ℕ} {vars₁ : Env} {steps₁ : ℕ}
    (h : run s₁ .ok vars steps (count + 1) = { status := .ok, vars := vars₁, steps := steps₁ }) :
    run (.seq s₁ s₂) .ok vars steps (count + 1) = run s₂ .ok vars₁ steps₁ (count + 1) := by
  rw [run_seq_succ, h]

theorem run_ifElse_succ (cond : Expr) (s₁ s₂ : Stmt) (vars : Env) (steps count : ℕ) :
    run (.ifElse cond s₁ s₂) .ok vars steps (count + 1) =
      let evalRes := exeval cond true vars
      if !evalRes.ok then
        runError vars
      else if evalRes.val.isTruthy then
        run s₁ .ok vars (1 + steps + evalRes.steps) (count + 1)
      else
        run s₂ .ok vars (1 + steps + evalRes.steps) (count + 1) := by
  rw [run.eq_def]; simp

theorem run_ifElse_of_true {cond : Expr} {s₁ s₂ : Stmt} {vars : Env} {v : Value} {k : ℕ}
    (h : exeval cond true vars = { ok := true, val := v, steps := k })
    (hv : v.isTruthy = true) (steps count : ℕ) :
    run (.ifElse cond s₁ s₂) .ok vars steps (count + 1) =
      run s₁ .ok vars (1 + steps + k) (count + 1) := by
  rw [run_ifElse_succ]
  simp [h, hv]

theorem run_ifElse_of_false {cond : Expr} {s₁ s₂ : Stmt} {vars : Env} {v : Value} {k : ℕ}
    (h : exeval cond true vars = { ok := true, val := v, steps := k })
    (hv : v.isTruthy = false) (steps count : ℕ) :
    run (.ifElse cond s₁ s₂) .ok vars steps (count + 1) =
      run s₂ .ok vars (1 + steps + k) (count + 1) := by
  rw [run_ifElse_succ]
  simp [h, hv]

theorem run_while_succ (cond : Expr) (body : Stmt) (vars : Env) (steps count : ℕ) :
    run (.while cond body) .ok vars steps (count + 1) =
      let testRes := exeval cond true vars
      if !testRes.ok then
        runError vars
      else if testRes.val.isTruthy then
        let bodyRes := run body .ok vars (1 + steps + testRes.steps) (count + 1)
        run (.while cond body) bodyRes.status bodyRes.vars bodyRes.steps count
      else
        { status := .ok, vars := vars, steps := 1 + testRes.steps + steps } := by
  rw [run.eq_def]; simp

theorem run_while_of_true {cond : Expr} {body : Stmt} {vars : Env} {v : Value} {k : ℕ}
    (h : exeval cond true vars = { ok := true, val := v, steps := k })
    (hv : v.isTruthy = true) (steps count : ℕ) :
    run (.while cond body) .ok vars steps (count + 1) =
      let bodyRes := run body .ok vars (1 + steps + k) (count + 1)
      run (.while cond body) bodyRes.status bodyRes.vars bodyRes.steps count := by
  rw [run_while_succ]
  simp [h, hv]

theorem run_while_of_false {cond : Expr} {body : Stmt} {vars : Env} {v : Value} {k : ℕ}
    (h : exeval cond true vars = { ok := true, val := v, steps := k })
    (hv : v.isTruthy = false) (steps count : ℕ) :
    run (.while cond body) .ok vars steps (count + 1) =
      { status := .ok, vars := vars, steps := 1 + k + steps } := by
  rw [run_while_succ]
  simp [h, hv]

theorem run_assignVar_of_not_ok {name : String} {rhs : Expr} {vars : Env}
    (h : (exeval rhs true vars).ok = false) (steps count : ℕ) :
    run (Stmt.assignVar name rhs) .ok vars steps (count + 1) = runError vars := by
  rw [run_assign_succ]; simp [runAssignment, h]

theorem run_ret_of_not_ok {e : Expr} {vars : Env}
    (h : (exeval e true vars).ok = false) (steps count : ℕ) :
    run (.ret e) .ok vars steps (count + 1) = runError vars := by
  rw [run_ret_succ]; simp [runReturn, h]

theorem run_ifElse_of_not_ok {cond : Expr} {s₁ s₂ : Stmt} {vars : Env}
    (h : (exeval cond true vars).ok = false) (steps count : ℕ) :
    run (.ifElse cond s₁ s₂) .ok vars steps (count + 1) = runError vars := by
  rw [run_ifElse_succ]; simp [h]

theorem run_while_of_not_ok {cond : Expr} {body : Stmt} {vars : Env}
    (h : (exeval cond true vars).ok = false) (steps count : ℕ) :
    run (.while cond body) .ok vars steps (count + 1) = runError vars := by
  rw [run_while_succ]; simp [h]

private theorem run_steps_add_aux (count : ℕ) (stmt : Stmt) (status : Status) (vars : Env)
    (s₁ s₂ : ℕ) (hne : (run stmt status vars s₁ count).status ≠ .error) :
    run stmt status vars (s₂ + s₁) count =
      { status := (run stmt status vars s₁ count).status,
        vars := (run stmt status vars s₁ count).vars,
        steps := s₂ + (run stmt status vars s₁ count).steps } := by
  induction count generalizing stmt status vars s₁ s₂ with
  | zero =>
    by_cases hstat : status = .ok
    · subst hstat; simp
    · simp [hstat]
  | succ count' ihCount =>
    by_cases hstat : status = .ok
    · subst hstat
      induction stmt generalizing vars s₁ s₂ with
      | skip => simp [run_skip_succ]
      | assign lhs rhs =>
        have hL := run_assign_succ lhs rhs vars (s₂ + s₁) count'
        have hR := run_assign_succ lhs rhs vars s₁ count'
        rw [hR] at hne
        rw [hL, hR]
        cases lhs with
        | var name =>
          simp only [runAssignment] at hne ⊢
          split
          · simp; omega
          · simp [runError] at hne
        | _ => simp [runAssignment, runError] at hne
      | ret e =>
        have hL := run_ret_succ e vars (s₂ + s₁) count'
        have hR := run_ret_succ e vars s₁ count'
        rw [hR] at hne
        rw [hL, hR]
        simp only [runReturn] at hne ⊢
        split
        · simp; omega
        · next hf => simp [hf, runError] at hne
      | seq st₁ st₂ ih₁ ih₂ =>
        have hL := run_seq_succ st₁ st₂ vars (s₂ + s₁) count'
        have hR := run_seq_succ st₁ st₂ vars s₁ count'
        rw [hR] at hne
        rw [hL, hR]
        dsimp only at hne ⊢
        by_cases hst₁ : (run st₁ .ok vars s₁ (count' + 1)).status = .error
        · rw [run_of_ne_ok st₂ (by simp [hst₁])] at hne
          exact False.elim (hne hst₁)
        · have h₁' := ih₁ vars s₁ s₂ hst₁
          rw [h₁']
          dsimp only
          by_cases hok₁ : (run st₁ .ok vars s₁ (count' + 1)).status = .ok
          · simp only [hok₁] at hne ⊢
            exact ih₂ (run st₁ .ok vars s₁ (count' + 1)).vars
              (run st₁ .ok vars s₁ (count' + 1)).steps s₂ hne
          · rw [run_of_ne_ok st₂ hok₁, run_of_ne_ok st₂ hok₁]
      | ifElse cond st₁ st₂ ih₁ ih₂ =>
        have hL := run_ifElse_succ cond st₁ st₂ vars (s₂ + s₁) count'
        have hR := run_ifElse_succ cond st₁ st₂ vars s₁ count'
        rw [hR] at hne
        rw [hL, hR]
        dsimp only at hne ⊢
        by_cases hok : (exeval cond true vars).ok
        · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases htr : (exeval cond true vars).val.isTruthy
          · simp only [htr, ↓reduceIte] at hne ⊢
            rw [show 1 + (s₂ + s₁) + (exeval cond true vars).steps =
                s₂ + (1 + s₁ + (exeval cond true vars).steps) by omega]
            exact ih₁ vars (1 + s₁ + (exeval cond true vars).steps) s₂ hne
          · simp only [htr, Bool.false_eq_true, ↓reduceIte] at hne ⊢
            rw [show 1 + (s₂ + s₁) + (exeval cond true vars).steps =
                s₂ + (1 + s₁ + (exeval cond true vars).steps) by omega]
            exact ih₂ vars (1 + s₁ + (exeval cond true vars).steps) s₂ hne
        · simp [hok, runError] at hne
      | «while» cond body ihBody =>
        have hL := run_while_succ cond body vars (s₂ + s₁) count'
        have hR := run_while_succ cond body vars s₁ count'
        rw [hR] at hne
        rw [hL, hR]
        dsimp only at hne ⊢
        by_cases hok : (exeval cond true vars).ok
        · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          by_cases htr : (exeval cond true vars).val.isTruthy
          · simp only [htr, ↓reduceIte] at hne ⊢
            by_cases hbody : (run body .ok vars (1 + s₁ + (exeval cond true vars).steps)
                (count' + 1)).status = .error
            · rw [run_of_ne_ok (.while cond body) (by simp [hbody])] at hne
              exact False.elim (hne hbody)
            · have hbody' := ihBody vars (1 + s₁ + (exeval cond true vars).steps) s₂ hbody
              rw [show 1 + (s₂ + s₁) + (exeval cond true vars).steps =
                  s₂ + (1 + s₁ + (exeval cond true vars).steps) by omega, hbody']
              exact ihCount (.while cond body)
                (run body .ok vars (1 + s₁ + (exeval cond true vars).steps) (count' + 1)).status
                (run body .ok vars (1 + s₁ + (exeval cond true vars).steps) (count' + 1)).vars
                (run body .ok vars (1 + s₁ + (exeval cond true vars).steps) (count' + 1)).steps
                s₂ hne
          · simp only [htr, Bool.false_eq_true, ↓reduceIte]
            congr 1
            omega
        · simp [hok, runError] at hne
    · simp [hstat]

/-- Step-shift linearity for `run`: starting from `steps` instead of `0` shifts the final step
count by `steps`, provided no runtime error occurs. -/
theorem run_steps_add (stmt : Stmt) (vars : Env) (steps count : ℕ)
    (hne : (run stmt .ok vars 0 count).status ≠ .error) :
    run stmt .ok vars steps count =
      { status := (run stmt .ok vars 0 count).status,
        vars := (run stmt .ok vars 0 count).vars,
        steps := steps + (run stmt .ok vars 0 count).steps } :=
  run_steps_add_aux count stmt .ok vars 0 steps hne

/-- Sequential composition of `run` when the first statement terminates with `.ok` and the second
statement produces no runtime error. -/
theorem run_seq_ok {s₁ s₂ : Stmt} {vars : Env} {steps count : ℕ}
    (h₁ : (run s₁ .ok vars 0 (count + 1)).status = .ok)
    (h₂ : (run s₂ .ok (run s₁ .ok vars 0 (count + 1)).vars 0 (count + 1)).status ≠ .error) :
    run (.seq s₁ s₂) .ok vars steps (count + 1) =
      { status := (run s₂ .ok (run s₁ .ok vars 0 (count + 1)).vars 0 (count + 1)).status,
        vars := (run s₂ .ok (run s₁ .ok vars 0 (count + 1)).vars 0 (count + 1)).vars,
        steps := steps + (run s₁ .ok vars 0 (count + 1)).steps +
          (run s₂ .ok (run s₁ .ok vars 0 (count + 1)).vars 0 (count + 1)).steps } := by
  have hs₁ := run_steps_add s₁ vars steps (count + 1) (by simp [h₁])
  rw [run_seq_succ, hs₁]
  simp only [h₁]
  rw [run_steps_add s₂ (run s₁ .ok vars 0 (count + 1)).vars
    (steps + (run s₁ .ok vars 0 (count + 1)).steps) (count + 1) h₂]

end Papers.arxiv_2205_11700
