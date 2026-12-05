module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Kiselyov, Jeremy Yallop, "let (rec)
   insertion without Effects, Lights or Magic", arXiv:2201.00495,
   https://arxiv.org/abs/2201.00495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.HasAlphaEquiv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Notation

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic

/-!
# Syntax, Types, α-Equivalence, and Examples for `Base` and `Codec`

Formalizes the syntax, types, typing rules, pretty-printing (`S` format), α-equivalence,
and sample programs of the `Base` and `Codec` calculi from Kiselyov & Yallop,
*let (rec) insertion without Effects, Lights or Magic* (`arXiv:2201.00495`), §§1–3 and Figs. 1–2.

## Main definitions

* `Loc`, `Name`: Böhm-tree locations `ℒ` and names `𝒩` with `ℒ ⊂ 𝒩` disjoint from source names.
* `BaseTy`, `CodecTy`: types of `Base` and its two-level code-generation extension `Codec`.
* `BaseExpr`, `BaseTyping`, `TypedBase`: untyped and Church-style typed `Base` terms, free
  variables `BaseExpr.fv`, Fig. 3(d) pretty-printer `BaseExpr.pretty`, and computable
  α-equivalence `BaseExpr.AlphaEquiv` (instantiating `Cslib.HasAlphaEquiv`).
* `CodecExpr`, `TypedCodec`: untyped and Church-style typed `Codec` terms including
  `let locus`, `genlet`, `let rec locus`, and `genletrec`.
* Sample programs from the paper: `baseT1`, `baseSq`, `baseGib5`, `baseAck2`, `codecCt1`,
  `codecCsq`, `codecCgib5`, `codecIntroClet`, `codecIntroGlet`, `codecClgib5`,
  `codecClgib5Extruded`, `codecDupNoGenlet`, `codecDupWithGenlet`, `codecCack2`, and
  `codecNestedCapture`.

## Main results

* `loc_branch_disjoint`, `loc_strict_ext_ne`: prefix-free Böhm-tree freshness lemmas.
* `BaseExpr.alphaEquiv_equivalence`: `BaseExpr.AlphaEquiv` is an equivalence relation.
* `TypedBase.typing_of_wellScoped`: well-scoped Church-style `TypedBase` terms erase to
  well-typed `BaseExpr` derivations.
-/

public section

namespace Papers.arxiv_2201_00495

/-! ### Locations, Names, and Memo Keys (§2.1, L445–450) -/

/-- Böhm-tree locations `ℒ`: finite sequences of natural-number branch tags (OCaml list style,
where child branch `b` of location `ℓ` is `b :: ℓ`). -/
public abbrev Loc : Type := List ℕ

/-- Memoization keys `𝒦` for `genlet` / `genletrec` (§3, L666, L788). -/
public abbrev MemoKey : Type := ℤ

/-- Variable names `𝒩` with `ℒ ⊂ 𝒩` disjoint from source variable names (§2.1, L446–450). -/
inductive Name : Type where
  /-- A variable name occurring in source `Base` or `Codec` terms. -/
  | src (s : String)
  /-- A fresh generated variable name identified with a Böhm-tree location `ℓ ∈ ℒ`. -/
  | loc (ℓ : Loc)
  deriving DecidableEq, Repr

/-- Exposed decimal digit formatter (`0`–`9`) for kernel-reducible `S` pretty-printing. -/
@[expose] public def showDigit : ℕ → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"

/-- Fuel-bounded exposed decimal formatter for natural numbers. -/
@[expose] public def showNatAux : ℕ → ℕ → String
  | 0, _ => ""
  | fuel + 1, n =>
    if n < 10 then showDigit n
    else showNatAux fuel (n / 10) ++ showDigit (n % 10)

/-- Exposed decimal formatter for natural numbers (kernel-reducible in `module` mode). -/
@[expose] public def showNat (n : ℕ) : String :=
  showNatAux (n + 1) n

/-- Exposed decimal formatter for integers (kernel-reducible in `module` mode). -/
@[expose] public def showInt : ℤ → String
  | Int.ofNat n => showNat n
  | Int.negSucc n => "-" ++ showNat (n + 1)

/-- Render a Böhm-tree location as a readable identifier suffix. -/
@[expose] public def Loc.showLoc : Loc → String
  | [] => "r"
  | b :: rest => showNat b ++ "_" ++ Loc.showLoc rest

/-- Render a `Name` for the intensional `S` string semantics (Fig. 3(d)). -/
@[expose] public def Name.showName : Name → String
  | .src s => s
  | .loc ℓ => "x_" ++ Loc.showLoc ℓ

/-- Distinct branch tags `b₁ ≠ b₂` at a common ancestor location `ℓ` generate disjoint subtrees
of Böhm-tree addresses. -/
theorem loc_branch_disjoint {b₁ b₂ : ℕ} {p₁ p₂ ℓ : Loc} (hb : b₁ ≠ b₂) :
    p₁ ++ (b₁ :: ℓ) ≠ p₂ ++ (b₂ :: ℓ) := by
  intro h
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc,
    List.append_cancel_left_eq] at hrev
  have hhead : b₁ = b₂ := by
    have := congrArg List.head? hrev
    simpa using this
  exact hb hhead

/-- Any nonempty extension of a location `ℓ` is strictly distinct from `ℓ`. -/
theorem loc_strict_ext_ne (b : ℕ) (p ℓ : Loc) : p ++ (b :: ℓ) ≠ ℓ := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- Source names and location-generated names are always disjoint. -/
@[simp]
theorem name_src_ne_loc (s : String) (ℓ : Loc) : Name.src s ≠ Name.loc ℓ := by
  intro h; cases h

/-- Location injection into `Name` is injective. -/
theorem name_loc_inj {ℓ₁ ℓ₂ : Loc} : Name.loc ℓ₁ = Name.loc ℓ₂ ↔ ℓ₁ = ℓ₂ :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ rfl⟩

/-! ### Types and Constants (Figs. 1–2, L318–377, L400) -/

/-- Types of the `Base` calculus: `t ::= int | bool | t -> t` (Fig. 1, L319). -/
inductive BaseTy : Type where
  /-- Integer base type `int`. -/
  | int
  /-- Boolean base type `bool`. -/
  | bool
  /-- Function type `t₁ -> t₂`. -/
  | arrow (t₁ t₂ : BaseTy)
  deriving DecidableEq, Repr

/-- Types of the two-level `Codec` calculus: `Base` types extended with `t code`
(§2, L400; §3, L667). -/
inductive CodecTy : Type where
  /-- Integer type `int`. -/
  | int
  /-- Boolean type `bool`. -/
  | bool
  /-- Function type `t₁ -> t₂`. -/
  | arrow (t₁ t₂ : CodecTy)
  /-- Generated `Base` code of type `t`: `t code`. -/
  | code (t : BaseTy)
  deriving DecidableEq, Repr

/-- Embed every `Base` type into `CodecTy`. -/
@[reducible, expose] public def BaseTy.toCodecTy : BaseTy → CodecTy
  | .int => .int
  | .bool => .bool
  | .arrow t₁ t₂ => .arrow t₁.toCodecTy t₂.toCodecTy

/-- `BaseTy.toCodecTy` is injective. -/
theorem BaseTy.toCodecTy_injective : Function.Injective BaseTy.toCodecTy := by
  intro t₁ t₂ h
  induction t₁ generalizing t₂ with
  | int => cases t₂ <;> simp_all [BaseTy.toCodecTy]
  | bool => cases t₂ <;> simp_all [BaseTy.toCodecTy]
  | arrow a₁ b₁ iha ihb =>
    cases t₂ with
    | arrow a₂ b₂ =>
      simp only [BaseTy.toCodecTy, CodecTy.arrow.injEq] at h
      exact congrArg₂ BaseTy.arrow (iha h.1) (ihb h.2)
    | _ => simp [BaseTy.toCodecTy] at h

/-- Arity-1 constants of `Base` (Fig. 2, L348). -/
inductive BaseUnOp : Type where
  /-- Integer successor `succ : int -> int`. -/
  | succ
  deriving DecidableEq, Repr

/-- Arity-2 constants of `Base` (Fig. 2, L349–350, L374–375). -/
inductive BaseBinOp : Type where
  /-- Integer addition `+`. -/
  | add
  /-- Integer subtraction `-`. -/
  | sub
  /-- Integer multiplication `*`. -/
  | mul
  /-- Integer division `/`. -/
  | div
  /-- Integer equality `=`. -/
  | eq
  deriving DecidableEq, Repr

/-- Return type of an arity-2 `Base` constant. -/
@[reducible, expose] public def BaseBinOp.retTy : BaseBinOp → BaseTy
  | .eq => .bool
  | _ => .int

/-- Pretty-print symbol for an arity-2 `Base` constant (Fig. 3(d)). -/
@[expose] public def BaseBinOp.symbol : BaseBinOp → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .eq => "="

/-! ### Untyped `Base` Syntax, Free Variables, Pretty-Printing, and α-Equivalence -/

/-- Expressions of the `Base` calculus (Fig. 1, L324–329). -/
inductive BaseExpr : Type where
  /-- Variable reference `x`. -/
  | var (x : Name)
  /-- Integer literal `c0 : int`. -/
  | intLit (n : ℤ)
  /-- Boolean literal `c0 : bool`. -/
  | boolLit (b : Bool)
  /-- Saturated unary constant application `c1 e`. -/
  | unOp (op : BaseUnOp) (e : BaseExpr)
  /-- Saturated binary constant application `c2 e₁ e₂`. -/
  | binOp (op : BaseBinOp) (e₁ e₂ : BaseExpr)
  /-- Lambda abstraction `λx. e`. -/
  | lam (x : Name) (body : BaseExpr)
  /-- Application `e₁ e₂`. -/
  | app (e₁ e₂ : BaseExpr)
  /-- Conditional `if c then t else e`. -/
  | ite (c t e : BaseExpr)
  /-- Ordinary let-expression `let x = e₁ in e₂`. -/
  | letIn (x : Name) (e₁ e₂ : BaseExpr)
  /-- Mutually recursive binding `let rec x₁ = e₁ and ... in e`. -/
  | letRec (binds : List (Name × BaseExpr)) (body : BaseExpr)
  deriving Repr

/-- Value predicate for `Base` expressions: `v ::= c0 | λx. e` (Fig. 1, L333). -/
@[expose] public def BaseExpr.IsValue : BaseExpr → Prop
  | .intLit _ => True
  | .boolLit _ => True
  | .lam _ _ => True
  | _ => False

mutual
/-- Free variables of a `BaseExpr`, respecting binding scopes of `lam`, `letIn`, and `letRec`. -/
@[expose] public def BaseExpr.fv : BaseExpr → Finset Name
  | .var x => {x}
  | .intLit _ => ∅
  | .boolLit _ => ∅
  | .unOp _ e => e.fv
  | .binOp _ e₁ e₂ => e₁.fv ∪ e₂.fv
  | .lam x body => body.fv.erase x
  | .app e₁ e₂ => e₁.fv ∪ e₂.fv
  | .ite c t e => c.fv ∪ t.fv ∪ e.fv
  | .letIn x e₁ e₂ => e₁.fv ∪ e₂.fv.erase x
  | .letRec binds body =>
      let bound : Finset Name := (binds.map Prod.fst).toFinset
      (BaseExpr.fvBinds binds ∪ body.fv) \ bound

/-- Union of free variables across right-hand sides of a `letRec` binding list. -/
@[expose] public def BaseExpr.fvBinds : List (Name × BaseExpr) → Finset Name
  | [] => ∅
  | (_, e) :: rest => e.fv ∪ BaseExpr.fvBinds rest
end

mutual
/-- Pretty-printer for `BaseExpr` producing the exact Fig. 3(d) `S`-semantics strings. -/
@[expose] public def BaseExpr.pretty : BaseExpr → String
  | .var x => x.showName
  | .intLit n => showInt n
  | .boolLit b => if b then "true" else "false"
  | .unOp .succ e => "(succ " ++ e.pretty ++ ")"
  | .binOp op e₁ e₂ => "(" ++ e₁.pretty ++ op.symbol ++ e₂.pretty ++ ")"
  | .lam x body => "(λ" ++ x.showName ++ ". " ++ body.pretty ++ ")"
  | .app e₁ e₂ => "(" ++ e₁.pretty ++ " " ++ e₂.pretty ++ ")"
  | .ite c t e => "(if " ++ c.pretty ++ " then " ++ t.pretty ++ " else " ++ e.pretty ++ ")"
  | .letIn x e₁ e₂ => "(let " ++ x.showName ++ "=" ++ e₁.pretty ++ " in " ++ e₂.pretty ++ ")"
  | .letRec binds body =>
      "(let rec " ++ String.intercalate " and " (BaseExpr.prettyBinds binds) ++
        " in " ++ body.pretty ++ ")"

/-- Pretty-print each `x = e` clause in a `letRec` binding list. -/
@[expose] public def BaseExpr.prettyBinds : List (Name × BaseExpr) → List String
  | [] => []
  | (x, e) :: rest => (x.showName ++ "=" ++ e.pretty) :: BaseExpr.prettyBinds rest
end

/-! #### Computable Structural α-Equivalence (`Cslib.HasAlphaEquiv`) -/

/-- Left-to-right lookup in a binder-correspondence environment. -/
@[expose] public def alphaLookupL : List (Name × Name) → Name → Option Name
  | [], _ => none
  | (a, b) :: rest, x => if x = a then some b else alphaLookupL rest x

/-- Right-to-left lookup in a binder-correspondence environment. -/
@[expose] public def alphaLookupR : List (Name × Name) → Name → Option Name
  | [], _ => none
  | (a, b) :: rest, y => if y = b then some a else alphaLookupR rest y

/-- Variable correspondence under a binder stack `env`: either bound at matching top-most
positions or both free and equal. -/
@[expose] public def alphaVarRel (env : List (Name × Name)) (x y : Name) : Bool :=
  match alphaLookupL env x, alphaLookupR env y with
  | some y', some x' => decide (y = y' ∧ x = x')
  | none, none => decide (x = y)
  | _, _ => false

mutual
/-- Computable structural α-equivalence checker under binder-correspondence list `env`. -/
@[expose] public def BaseExpr.alphaEquivBool (env : List (Name × Name)) :
    BaseExpr → BaseExpr → Bool
  | .var x, .var y => alphaVarRel env x y
  | .intLit n₁, .intLit n₂ => decide (n₁ = n₂)
  | .boolLit b₁, .boolLit b₂ => decide (b₁ = b₂)
  | .unOp op₁ e₁, .unOp op₂ e₂ => decide (op₁ = op₂) && e₁.alphaEquivBool env e₂
  | .binOp op₁ a₁ b₁, .binOp op₂ a₂ b₂ =>
      decide (op₁ = op₂) && a₁.alphaEquivBool env a₂ && b₁.alphaEquivBool env b₂
  | .lam x b₁, .lam y b₂ => b₁.alphaEquivBool ((x, y) :: env) b₂
  | .app f₁ a₁, .app f₂ a₂ => f₁.alphaEquivBool env f₂ && a₁.alphaEquivBool env a₂
  | .ite c₁ t₁ e₁, .ite c₂ t₂ e₂ =>
      c₁.alphaEquivBool env c₂ && t₁.alphaEquivBool env t₂ && e₁.alphaEquivBool env e₂
  | .letIn x a₁ b₁, .letIn y a₂ b₂ =>
      a₁.alphaEquivBool env a₂ && b₁.alphaEquivBool ((x, y) :: env) b₂
  | .letRec bs₁ e₁, .letRec bs₂ e₂ =>
      let env' := (bs₁.map Prod.fst).zip (bs₂.map Prod.fst) ++ env
      BaseExpr.alphaEquivBinds env' bs₁ bs₂ && e₁.alphaEquivBool env' e₂
  | _, _ => false

/-- Check structural α-equivalence of two `letRec` binding lists under `env`. -/
@[expose] public def BaseExpr.alphaEquivBinds (env : List (Name × Name)) :
    List (Name × BaseExpr) → List (Name × BaseExpr) → Bool
  | [], [] => true
  | (_, e₁) :: r₁, (_, e₂) :: r₂ =>
      e₁.alphaEquivBool env e₂ && BaseExpr.alphaEquivBinds env r₁ r₂
  | _, _ => false
end

/-- Propositional α-equivalence of `BaseExpr` terms. -/
@[expose] public def BaseExpr.AlphaEquiv (e₁ e₂ : BaseExpr) : Prop :=
  e₁.alphaEquivBool [] e₂ = true

instance instDecidableAlphaEquiv (e₁ e₂ : BaseExpr) : Decidable (BaseExpr.AlphaEquiv e₁ e₂) :=
  inferInstanceAs (Decidable (e₁.alphaEquivBool [] e₂ = true))

/-- Instantiate `Cslib.HasAlphaEquiv` for `BaseExpr` so `=α` notation is available. -/
instance instHasAlphaEquivBaseExpr : Cslib.HasAlphaEquiv BaseExpr where
  AlphaEquiv := BaseExpr.AlphaEquiv

private def diagEnv (xs : List Name) : List (Name × Name) :=
  xs.map fun x => (x, x)

private theorem alphaLookupL_diag (xs : List Name) (x : Name) :
    alphaLookupL (diagEnv xs) x = if x ∈ xs then some x else none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change alphaLookupL ((a, a) :: diagEnv rest) x = _
    simp only [alphaLookupL, List.mem_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, false_or]
      exact ih

private theorem alphaLookupR_diag (xs : List Name) (x : Name) :
    alphaLookupR (diagEnv xs) x = if x ∈ xs then some x else none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change alphaLookupR ((a, a) :: diagEnv rest) x = _
    simp only [alphaLookupR, List.mem_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [hxa, ↓reduceIte, false_or]
      exact ih

private theorem alphaVarRel_diag (xs : List Name) (x : Name) :
    alphaVarRel (diagEnv xs) x x = true := by
  simp only [alphaVarRel, alphaLookupL_diag, alphaLookupR_diag]
  split_ifs <;> simp

private theorem zip_self_eq_diag (xs : List Name) : xs.zip xs = diagEnv xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (a, a) :: rest.zip rest = (a, a) :: diagEnv rest
    rw [ih]

private theorem diagEnv_append (xs ys : List Name) :
    diagEnv (xs ++ ys) = diagEnv xs ++ diagEnv ys := by
  simp [diagEnv]

mutual
private theorem alphaEquivBool_refl_diag :
    (e : BaseExpr) → (xs : List Name) → e.alphaEquivBool (diagEnv xs) e = true
  | .var x, xs => by
    change alphaVarRel (diagEnv xs) x x = true
    exact alphaVarRel_diag xs x
  | .intLit _, _ => by simp [BaseExpr.alphaEquivBool]
  | .boolLit _, _ => by simp [BaseExpr.alphaEquivBool]
  | .unOp op e, xs => by
    simp [BaseExpr.alphaEquivBool, alphaEquivBool_refl_diag e xs]
  | .binOp op e₁ e₂, xs => by
    simp [BaseExpr.alphaEquivBool, alphaEquivBool_refl_diag e₁ xs, alphaEquivBool_refl_diag e₂ xs]
  | .lam x b, xs => by
    simpa [BaseExpr.alphaEquivBool, diagEnv] using alphaEquivBool_refl_diag b (x :: xs)
  | .app e₁ e₂, xs => by
    simp [BaseExpr.alphaEquivBool, alphaEquivBool_refl_diag e₁ xs, alphaEquivBool_refl_diag e₂ xs]
  | .ite c t e, xs => by
    simp [BaseExpr.alphaEquivBool, alphaEquivBool_refl_diag c xs,
      alphaEquivBool_refl_diag t xs, alphaEquivBool_refl_diag e xs]
  | .letIn x e₁ e₂, xs => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true]
    exact ⟨alphaEquivBool_refl_diag e₁ xs, by
      simpa [diagEnv] using alphaEquivBool_refl_diag e₂ (x :: xs)⟩
  | .letRec bs body, xs => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true]
    have hzip : (bs.map Prod.fst).zip (bs.map Prod.fst) ++ diagEnv xs =
        diagEnv (bs.map Prod.fst ++ xs) := by
      rw [zip_self_eq_diag, diagEnv_append]
    rw [hzip]
    exact ⟨alphaEquivBinds_refl_diag bs (bs.map Prod.fst ++ xs),
      alphaEquivBool_refl_diag body (bs.map Prod.fst ++ xs)⟩

private theorem alphaEquivBinds_refl_diag :
    (bs : List (Name × BaseExpr)) → (xs : List Name) →
      BaseExpr.alphaEquivBinds (diagEnv xs) bs bs = true
  | [], _ => rfl
  | (_, e) :: rest, xs => by
    simp [BaseExpr.alphaEquivBinds, alphaEquivBool_refl_diag e xs,
      alphaEquivBinds_refl_diag rest xs]
end

private def swapEnv (env : List (Name × Name)) : List (Name × Name) :=
  env.map Prod.swap

private theorem alphaLookupL_swap (env : List (Name × Name)) (y : Name) :
    alphaLookupL (swapEnv env) y = alphaLookupR env y := by
  induction env with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    change alphaLookupL ((b, a) :: swapEnv rest) y = _
    simp only [alphaLookupL, alphaLookupR]
    rw [ih]

private theorem alphaLookupR_swap (env : List (Name × Name)) (x : Name) :
    alphaLookupR (swapEnv env) x = alphaLookupL env x := by
  induction env with
  | nil => rfl
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    change alphaLookupR ((b, a) :: swapEnv rest) x = _
    simp only [alphaLookupL, alphaLookupR]
    rw [ih]

private theorem alphaVarRel_swap (env : List (Name × Name)) (x y : Name) :
    alphaVarRel (swapEnv env) y x = alphaVarRel env x y := by
  simp only [alphaVarRel, alphaLookupL_swap, alphaLookupR_swap]
  cases alphaLookupL env x <;> cases alphaLookupR env y <;> simp [and_comm, eq_comm]

private theorem swapEnv_zip (xs ys : List Name) :
    swapEnv (xs.zip ys) = ys.zip xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a ta ih =>
    cases ys with
    | nil => rfl
    | cons b tb =>
      change (b, a) :: swapEnv (ta.zip tb) = (b, a) :: tb.zip ta
      rw [ih tb]

private theorem swapEnv_append (e₁ e₂ : List (Name × Name)) :
    swapEnv (e₁ ++ e₂) = swapEnv e₁ ++ swapEnv e₂ :=
  List.map_append

mutual
private theorem alphaEquivBool_symm_aux :
    (e₁ e₂ : BaseExpr) → (env : List (Name × Name)) →
      e₁.alphaEquivBool env e₂ = true → e₂.alphaEquivBool (swapEnv env) e₁ = true
  | .var x, .var y, env, h => by
    change alphaVarRel (swapEnv env) y x = true
    rw [alphaVarRel_swap]
    exact h
  | .intLit n₁, .intLit n₂, _, h => by
    simp_all [BaseExpr.alphaEquivBool, eq_comm]
  | .boolLit b₁, .boolLit b₂, _, h => by
    simp_all [BaseExpr.alphaEquivBool, eq_comm]
  | .unOp op₁ a₁, .unOp op₂ a₂, env, h => by
    cases op₁; cases op₂
    simp only [BaseExpr.alphaEquivBool, decide_true, Bool.true_and] at h ⊢
    exact alphaEquivBool_symm_aux a₁ a₂ env h
  | .binOp op₁ a₁ b₁, .binOp op₂ a₂ b₂, env, h => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, alphaEquivBool_symm_aux a₁ a₂ env h.1.2⟩,
      alphaEquivBool_symm_aux b₁ b₂ env h.2⟩
  | .lam x b₁, .lam y b₂, env, h => by
    simp only [BaseExpr.alphaEquivBool] at h ⊢
    simpa [swapEnv] using alphaEquivBool_symm_aux b₁ b₂ ((x, y) :: env) h
  | .app f₁ a₁, .app f₂ a₂, env, h => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h ⊢
    exact ⟨alphaEquivBool_symm_aux f₁ f₂ env h.1, alphaEquivBool_symm_aux a₁ a₂ env h.2⟩
  | .ite c₁ t₁ f₁, .ite c₂ t₂ f₂, env, h => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h ⊢
    exact ⟨⟨alphaEquivBool_symm_aux c₁ c₂ env h.1.1, alphaEquivBool_symm_aux t₁ t₂ env h.1.2⟩,
      alphaEquivBool_symm_aux f₁ f₂ env h.2⟩
  | .letIn x a₁ b₁, .letIn y a₂ b₂, env, h => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h ⊢
    exact ⟨alphaEquivBool_symm_aux a₁ a₂ env h.1, by
      simpa [swapEnv] using alphaEquivBool_symm_aux b₁ b₂ ((x, y) :: env) h.2⟩
  | .letRec bs₁ b₁, .letRec bs₂ b₂, env, h => by
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h ⊢
    have hsw : swapEnv ((bs₁.map Prod.fst).zip (bs₂.map Prod.fst) ++ env) =
        (bs₂.map Prod.fst).zip (bs₁.map Prod.fst) ++ swapEnv env := by
      rw [swapEnv_append, swapEnv_zip]
    refine ⟨?_, ?_⟩
    · simpa [hsw] using alphaEquivBinds_symm_aux bs₁ bs₂
        ((bs₁.map Prod.fst).zip (bs₂.map Prod.fst) ++ env) h.1
    · simpa [hsw] using alphaEquivBool_symm_aux b₁ b₂
        ((bs₁.map Prod.fst).zip (bs₂.map Prod.fst) ++ env) h.2
  | .var _, .intLit _, _, h | .var _, .boolLit _, _, h | .var _, .unOp _ _, _, h
  | .var _, .binOp _ _ _, _, h | .var _, .lam _ _, _, h | .var _, .app _ _, _, h
  | .var _, .ite _ _ _, _, h | .var _, .letIn _ _ _, _, h | .var _, .letRec _ _, _, h
  | .intLit _, .var _, _, h | .intLit _, .boolLit _, _, h | .intLit _, .unOp _ _, _, h
  | .intLit _, .binOp _ _ _, _, h | .intLit _, .lam _ _, _, h | .intLit _, .app _ _, _, h
  | .intLit _, .ite _ _ _, _, h | .intLit _, .letIn _ _ _, _, h | .intLit _, .letRec _ _, _, h
  | .boolLit _, .var _, _, h | .boolLit _, .intLit _, _, h | .boolLit _, .unOp _ _, _, h
  | .boolLit _, .binOp _ _ _, _, h | .boolLit _, .lam _ _, _, h | .boolLit _, .app _ _, _, h
  | .boolLit _, .ite _ _ _, _, h | .boolLit _, .letIn _ _ _, _, h | .boolLit _, .letRec _ _, _, h
  | .unOp _ _, .var _, _, h | .unOp _ _, .intLit _, _, h | .unOp _ _, .boolLit _, _, h
  | .unOp _ _, .binOp _ _ _, _, h | .unOp _ _, .lam _ _, _, h | .unOp _ _, .app _ _, _, h
  | .unOp _ _, .ite _ _ _, _, h | .unOp _ _, .letIn _ _ _, _, h | .unOp _ _, .letRec _ _, _, h
  | .binOp _ _ _, .var _, _, h | .binOp _ _ _, .intLit _, _, h | .binOp _ _ _, .boolLit _, _, h
  | .binOp _ _ _, .unOp _ _, _, h | .binOp _ _ _, .lam _ _, _, h | .binOp _ _ _, .app _ _, _, h
  | .binOp _ _ _, .ite _ _ _, _, h | .binOp _ _ _, .letIn _ _ _, _, h
  | .binOp _ _ _, .letRec _ _, _, h
  | .lam _ _, .var _, _, h | .lam _ _, .intLit _, _, h | .lam _ _, .boolLit _, _, h
  | .lam _ _, .unOp _ _, _, h | .lam _ _, .binOp _ _ _, _, h | .lam _ _, .app _ _, _, h
  | .lam _ _, .ite _ _ _, _, h | .lam _ _, .letIn _ _ _, _, h | .lam _ _, .letRec _ _, _, h
  | .app _ _, .var _, _, h | .app _ _, .intLit _, _, h | .app _ _, .boolLit _, _, h
  | .app _ _, .unOp _ _, _, h | .app _ _, .binOp _ _ _, _, h | .app _ _, .lam _ _, _, h
  | .app _ _, .ite _ _ _, _, h | .app _ _, .letIn _ _ _, _, h | .app _ _, .letRec _ _, _, h
  | .ite _ _ _, .var _, _, h | .ite _ _ _, .intLit _, _, h | .ite _ _ _, .boolLit _, _, h
  | .ite _ _ _, .unOp _ _, _, h | .ite _ _ _, .binOp _ _ _, _, h | .ite _ _ _, .lam _ _, _, h
  | .ite _ _ _, .app _ _, _, h | .ite _ _ _, .letIn _ _ _, _, h | .ite _ _ _, .letRec _ _, _, h
  | .letIn _ _ _, .var _, _, h | .letIn _ _ _, .intLit _, _, h | .letIn _ _ _, .boolLit _, _, h
  | .letIn _ _ _, .unOp _ _, _, h | .letIn _ _ _, .binOp _ _ _, _, h
  | .letIn _ _ _, .lam _ _, _, h | .letIn _ _ _, .app _ _, _, h
  | .letIn _ _ _, .ite _ _ _, _, h | .letIn _ _ _, .letRec _ _, _, h
  | .letRec _ _, .var _, _, h | .letRec _ _, .intLit _, _, h | .letRec _ _, .boolLit _, _, h
  | .letRec _ _, .unOp _ _, _, h | .letRec _ _, .binOp _ _ _, _, h
  | .letRec _ _, .lam _ _, _, h | .letRec _ _, .app _ _, _, h
  | .letRec _ _, .ite _ _ _, _, h | .letRec _ _, .letIn _ _ _, _, h => by
    simp [BaseExpr.alphaEquivBool] at h

private theorem alphaEquivBinds_symm_aux :
    (bs₁ bs₂ : List (Name × BaseExpr)) → (env : List (Name × Name)) →
      BaseExpr.alphaEquivBinds env bs₁ bs₂ = true →
      BaseExpr.alphaEquivBinds (swapEnv env) bs₂ bs₁ = true
  | [], [], _, _ => rfl
  | (_, e₁) :: r₁, (_, e₂) :: r₂, env, h => by
    simp only [BaseExpr.alphaEquivBinds, Bool.and_eq_true] at h ⊢
    exact ⟨alphaEquivBool_symm_aux e₁ e₂ env h.1, alphaEquivBinds_symm_aux r₁ r₂ env h.2⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    simp [BaseExpr.alphaEquivBinds] at h
end

private theorem alphaEquivBinds_length :
    (bs₁ bs₂ : List (Name × BaseExpr)) → (env : List (Name × Name)) →
      BaseExpr.alphaEquivBinds env bs₁ bs₂ = true → bs₁.length = bs₂.length
  | [], [], _, _ => rfl
  | _ :: r₁, _ :: r₂, env, h => by
    simp only [BaseExpr.alphaEquivBinds, Bool.and_eq_true] at h
    exact congrArg Nat.succ (alphaEquivBinds_length r₁ r₂ env h.2)
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    simp [BaseExpr.alphaEquivBinds] at h

private theorem alphaVarRel_trans_aux (xs ys zs : List Name) (hxy : xs.length = ys.length)
    (hyz : ys.length = zs.length) (x y z : Name)
    (h1 : alphaVarRel (xs.zip ys) x y = true) (h2 : alphaVarRel (ys.zip zs) y z = true) :
    alphaVarRel (xs.zip zs) x z = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp_all [alphaVarRel, alphaLookupL, alphaLookupR]
  | cons a ta ih =>
    cases ys with
    | nil => simp at hxy
    | cons b tb =>
      cases zs with
      | nil => simp at hyz
      | cons c tc =>
        simp only [List.length_cons, Nat.succ.injEq] at hxy hyz
        simp only [List.zip_cons_cons, alphaVarRel, alphaLookupL, alphaLookupR] at h1 h2 ⊢
        by_cases hxa : x = a
        · subst hxa
          simp only [↓reduceIte] at h1 ⊢
          by_cases hyb : y = b
          · subst hyb
            simp only [↓reduceIte] at h2
            by_cases hzc : z = c
            · subst hzc; simp
            · simp only [hzc, ↓reduceIte] at h2
              cases hR : alphaLookupR (tb.zip tc) z <;> simp_all
          · simp only [hyb, ↓reduceIte] at h1
            cases hR : alphaLookupR (ta.zip tb) y <;> simp_all
        · simp only [hxa, ↓reduceIte] at h1 ⊢
          by_cases hyb : y = b
          · subst hyb
            simp only [↓reduceIte] at h1
            cases hL : alphaLookupL (ta.zip tb) x <;> simp_all
          · simp only [hyb, ↓reduceIte] at h1 h2
            by_cases hzc : z = c
            · subst hzc
              simp only [↓reduceIte] at h2
              cases hL : alphaLookupL (tb.zip tc) y <;> simp_all
            · simp only [hzc, ↓reduceIte] at h2 ⊢
              exact ih tb tc hxy hyz h1 h2

mutual
private theorem alphaEquivBool_trans_aux :
    (e₁ e₂ e₃ : BaseExpr) → (xs ys zs : List Name) →
      xs.length = ys.length → ys.length = zs.length →
      e₁.alphaEquivBool (xs.zip ys) e₂ = true →
      e₂.alphaEquivBool (ys.zip zs) e₃ = true →
      e₁.alphaEquivBool (xs.zip zs) e₃ = true
  | .var x, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ <;> try cases h1
    cases e₃ <;> try cases h2
    exact alphaVarRel_trans_aux xs ys zs hxy hyz x _ _ h1 h2
  | .intLit n₁, e₂, e₃, _, _, _, _, _, h1, h2 => by
    cases e₂ <;> try cases h1
    cases e₃ <;> try cases h2
    simp only [BaseExpr.alphaEquivBool, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
  | .boolLit b₁, e₂, e₃, _, _, _, _, _, h1, h2 => by
    cases e₂ <;> try cases h1
    cases e₃ <;> try cases h2
    simp only [BaseExpr.alphaEquivBool, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
  | .unOp op₁ a₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases op₁
    cases e₂ with
    | unOp op₂ a₂ =>
      cases op₂
      cases e₃ with
      | unOp op₃ a₃ =>
        cases op₃
        simp only [BaseExpr.alphaEquivBool, decide_true, Bool.true_and] at h1 h2 ⊢
        exact alphaEquivBool_trans_aux a₁ a₂ a₃ xs ys zs hxy hyz h1 h2
      | _ => simp [BaseExpr.alphaEquivBool] at h2
    | _ => simp [BaseExpr.alphaEquivBool] at h1
  | .binOp op₁ a₁ b₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ with
    | binOp op₂ a₂ b₂ =>
      cases e₃ with
      | binOp op₃ a₃ b₃ =>
        simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
        exact ⟨⟨h1.1.1.trans h2.1.1,
          alphaEquivBool_trans_aux a₁ a₂ a₃ xs ys zs hxy hyz h1.1.2 h2.1.2⟩,
          alphaEquivBool_trans_aux b₁ b₂ b₃ xs ys zs hxy hyz h1.2 h2.2⟩
      | _ => simp [BaseExpr.alphaEquivBool] at h2
    | _ => simp [BaseExpr.alphaEquivBool] at h1
  | .lam x b₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ with
    | lam y b₂ =>
      cases e₃ with
      | lam z b₃ =>
        simp only [BaseExpr.alphaEquivBool] at h1 h2 ⊢
        exact alphaEquivBool_trans_aux b₁ b₂ b₃ (x :: xs) (y :: ys) (z :: zs)
          (by simp [hxy]) (by simp [hyz]) h1 h2
      | _ => simp [BaseExpr.alphaEquivBool] at h2
    | _ => simp [BaseExpr.alphaEquivBool] at h1
  | .app f₁ a₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ <;> try cases h1
    cases e₃ <;> try cases h2
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨alphaEquivBool_trans_aux f₁ _ _ xs ys zs hxy hyz h1.1 h2.1,
      alphaEquivBool_trans_aux a₁ _ _ xs ys zs hxy hyz h1.2 h2.2⟩
  | .ite c₁ t₁ f₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ <;> try cases h1
    cases e₃ <;> try cases h2
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨alphaEquivBool_trans_aux c₁ _ _ xs ys zs hxy hyz h1.1.1 h2.1.1,
      alphaEquivBool_trans_aux t₁ _ _ xs ys zs hxy hyz h1.1.2 h2.1.2⟩,
      alphaEquivBool_trans_aux f₁ _ _ xs ys zs hxy hyz h1.2 h2.2⟩
  | .letIn x a₁ b₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ <;> try cases h1
    cases e₃ <;> try cases h2
    simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨alphaEquivBool_trans_aux a₁ _ _ xs ys zs hxy hyz h1.1 h2.1,
      alphaEquivBool_trans_aux b₁ _ _ (x :: xs) (_ :: ys) (_ :: zs)
        (by simp [hxy]) (by simp [hyz]) h1.2 h2.2⟩
  | .letRec bs₁ b₁, e₂, e₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases e₂ with
    | letRec bs₂ b₂ =>
      cases e₃ with
      | letRec bs₃ b₃ =>
        simp only [BaseExpr.alphaEquivBool, Bool.and_eq_true] at h1 h2 ⊢
        have hlen12 := alphaEquivBinds_length bs₁ bs₂ _ h1.1
        have hlen23 := alphaEquivBinds_length bs₂ bs₃ _ h2.1
        have hzip12 : (bs₁.map Prod.fst).zip (bs₂.map Prod.fst) ++ xs.zip ys =
            (bs₁.map Prod.fst ++ xs).zip (bs₂.map Prod.fst ++ ys) := by
          rw [List.zip_append (by simp [hlen12])]
        have hzip23 : (bs₂.map Prod.fst).zip (bs₃.map Prod.fst) ++ ys.zip zs =
            (bs₂.map Prod.fst ++ ys).zip (bs₃.map Prod.fst ++ zs) := by
          rw [List.zip_append (by simp [hlen23])]
        have hzip13 : (bs₁.map Prod.fst).zip (bs₃.map Prod.fst) ++ xs.zip zs =
            (bs₁.map Prod.fst ++ xs).zip (bs₃.map Prod.fst ++ zs) := by
          rw [List.zip_append (by simp [hlen12.trans hlen23])]
        rw [hzip12] at h1
        rw [hzip23] at h2
        rw [hzip13]
        have hlenA : (bs₁.map Prod.fst ++ xs).length = (bs₂.map Prod.fst ++ ys).length := by
          simp [hlen12, hxy]
        have hlenB : (bs₂.map Prod.fst ++ ys).length = (bs₃.map Prod.fst ++ zs).length := by
          simp [hlen23, hyz]
        exact ⟨alphaEquivBinds_trans_aux bs₁ bs₂ bs₃ _ _ _ hlenA hlenB h1.1 h2.1,
          alphaEquivBool_trans_aux b₁ b₂ b₃ _ _ _ hlenA hlenB h1.2 h2.2⟩
      | _ => simp [BaseExpr.alphaEquivBool] at h2
    | _ => simp [BaseExpr.alphaEquivBool] at h1

private theorem alphaEquivBinds_trans_aux :
    (bs₁ bs₂ bs₃ : List (Name × BaseExpr)) → (xs ys zs : List Name) →
      xs.length = ys.length → ys.length = zs.length →
      BaseExpr.alphaEquivBinds (xs.zip ys) bs₁ bs₂ = true →
      BaseExpr.alphaEquivBinds (ys.zip zs) bs₂ bs₃ = true →
      BaseExpr.alphaEquivBinds (xs.zip zs) bs₁ bs₃ = true
  | [], bs₂, bs₃, _, _, _, _, _, h1, h2 => by
    cases bs₂ with
    | nil =>
      cases bs₃ with
      | nil => rfl
      | cons _ _ => simp [BaseExpr.alphaEquivBinds] at h2
    | cons _ _ => simp [BaseExpr.alphaEquivBinds] at h1
  | (_, e₁) :: r₁, bs₂, bs₃, xs, ys, zs, hxy, hyz, h1, h2 => by
    cases bs₂ with
    | cons p₂ r₂ =>
      cases bs₃ with
      | cons p₃ r₃ =>
        simp only [BaseExpr.alphaEquivBinds, Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨alphaEquivBool_trans_aux e₁ p₂.2 p₃.2 xs ys zs hxy hyz h1.1 h2.1,
          alphaEquivBinds_trans_aux r₁ r₂ r₃ xs ys zs hxy hyz h1.2 h2.2⟩
      | nil => simp [BaseExpr.alphaEquivBinds] at h2
    | nil => simp [BaseExpr.alphaEquivBinds] at h1
end

/-- `BaseExpr.AlphaEquiv` is reflexive. -/
theorem BaseExpr.alphaEquiv_refl (e : BaseExpr) : e.AlphaEquiv e :=
  alphaEquivBool_refl_diag e []

/-- `BaseExpr.AlphaEquiv` is symmetric. -/
theorem BaseExpr.alphaEquiv_symm {e₁ e₂ : BaseExpr} (h : e₁.AlphaEquiv e₂) :
    e₂.AlphaEquiv e₁ :=
  alphaEquivBool_symm_aux e₁ e₂ [] h

/-- `BaseExpr.AlphaEquiv` is transitive. -/
theorem BaseExpr.alphaEquiv_trans {e₁ e₂ e₃ : BaseExpr}
    (h1 : e₁.AlphaEquiv e₂) (h2 : e₂.AlphaEquiv e₃) : e₁.AlphaEquiv e₃ :=
  alphaEquivBool_trans_aux e₁ e₂ e₃ [] [] [] rfl rfl h1 h2

/-- `BaseExpr.AlphaEquiv` is an equivalence relation on `BaseExpr`. -/
theorem BaseExpr.alphaEquiv_equivalence : Equivalence BaseExpr.AlphaEquiv :=
  ⟨BaseExpr.alphaEquiv_refl, fun h => BaseExpr.alphaEquiv_symm h,
    fun h1 h2 => BaseExpr.alphaEquiv_trans h1 h2⟩

/-! ### Typing Rules and Church-Style Typed `Base` Syntax (§2, L297–298, L433) -/

/-- Update a typing context `Γ` with a binding `x : t`. -/
@[expose] public def extendCtx {α : Type*} (Γ : Name → Option α) (x : Name) (t : α) :
    Name → Option α :=
  fun y => if y = x then some t else Γ y

/-- Update a typing context `Γ` with a list of mutually recursive bindings. -/
@[expose] public def extendCtxList {α : Type*} (Γ : Name → Option α) :
    List (Name × α) → Name → Option α
  | [] => Γ
  | (x, t) :: rest => extendCtx (extendCtxList Γ rest) x t

/-- Standard simply-typed type system `Γ ⊢ e : t` for `Base` (§2, L297–298). -/
inductive BaseTyping : (Name → Option BaseTy) → BaseExpr → BaseTy → Prop where
  /-- Variable rule `Γ(x) = t ⟹ Γ ⊢ x : t`. -/
  | var {Γ x t} (hx : Γ x = some t) : BaseTyping Γ (.var x) t
  /-- Integer literal `Γ ⊢ n : int`. -/
  | intLit {Γ n} : BaseTyping Γ (.intLit n) .int
  /-- Boolean literal `Γ ⊢ b : bool`. -/
  | boolLit {Γ b} : BaseTyping Γ (.boolLit b) .bool
  /-- Unary constant `succ : int -> int`. -/
  | unOp {Γ op e} (he : BaseTyping Γ e .int) : BaseTyping Γ (.unOp op e) .int
  /-- Binary constant `op : int -> int -> retTy op`. -/
  | binOp {Γ op e₁ e₂} (h₁ : BaseTyping Γ e₁ .int) (h₂ : BaseTyping Γ e₂ .int) :
      BaseTyping Γ (.binOp op e₁ e₂) op.retTy
  /-- Lambda abstraction. -/
  | lam {Γ x t₁ t₂ body} (hb : BaseTyping (extendCtx Γ x t₁) body t₂) :
      BaseTyping Γ (.lam x body) (.arrow t₁ t₂)
  /-- Application. -/
  | app {Γ t₁ t₂ e₁ e₂} (h₁ : BaseTyping Γ e₁ (.arrow t₁ t₂)) (h₂ : BaseTyping Γ e₂ t₁) :
      BaseTyping Γ (.app e₁ e₂) t₂
  /-- Conditional. -/
  | ite {Γ t c e₁ e₂} (hc : BaseTyping Γ c .bool) (h₁ : BaseTyping Γ e₁ t)
      (h₂ : BaseTyping Γ e₂ t) : BaseTyping Γ (.ite c e₁ e₂) t
  /-- Ordinary `let x = e₁ in e₂`. -/
  | letIn {Γ x t₁ t₂ e₁ e₂} (h₁ : BaseTyping Γ e₁ t₁)
      (h₂ : BaseTyping (extendCtx Γ x t₁) e₂ t₂) : BaseTyping Γ (.letIn x e₁ e₂) t₂
  /-- Mutually recursive `let rec x₁ = e₁ and ... in body`. -/
  | letRec {Γ t} {binds : List (Name × BaseTy × BaseExpr)} {body : BaseExpr}
      (hrhs : ∀ p ∈ binds,
        BaseTyping (extendCtxList Γ (binds.map fun q => (q.1, q.2.1))) p.2.2 p.2.1)
      (hbody : BaseTyping (extendCtxList Γ (binds.map fun q => (q.1, q.2.1))) body t) :
      BaseTyping Γ (.letRec (binds.map fun q => (q.1, q.2.2)) body) t

mutual
/-- Church-style type-annotated `Base` terms (§2.1, L433, L452–455). -/
inductive TypedBase : BaseTy → Type where
  /-- Typed variable reference `(x : t)`. -/
  | var (x : Name) (t : BaseTy) : TypedBase t
  /-- Integer literal. -/
  | intLit (n : ℤ) : TypedBase .int
  /-- Boolean literal. -/
  | boolLit (b : Bool) : TypedBase .bool
  /-- Unary operator `succ`. -/
  | unOp (op : BaseUnOp) (e : TypedBase .int) : TypedBase .int
  /-- Binary operator `+`, `-`, `*`, `/`, `=`. -/
  | binOp (op : BaseBinOp) (e₁ e₂ : TypedBase .int) : TypedBase op.retTy
  /-- Lambda abstraction `λ (x : t₁). body`. -/
  | lam (x : Name) (t₁ : BaseTy) {t₂ : BaseTy} (body : TypedBase t₂) :
      TypedBase (.arrow t₁ t₂)
  /-- Application `e₁ e₂`. -/
  | app {t₁ t₂ : BaseTy} (e₁ : TypedBase (.arrow t₁ t₂)) (e₂ : TypedBase t₁) : TypedBase t₂
  /-- Conditional `if c then e₁ else e₂`. -/
  | ite {t : BaseTy} (c : TypedBase .bool) (e₁ e₂ : TypedBase t) : TypedBase t
  /-- Ordinary let binding `let x = e₁ in e₂`. -/
  | letIn (x : Name) {t₁ t₂ : BaseTy} (e₁ : TypedBase t₁) (e₂ : TypedBase t₂) : TypedBase t₂
  /-- Mutually recursive `let rec binds in body`. -/
  | letRec {t : BaseTy} (binds : TypedBaseBinds) (body : TypedBase t) : TypedBase t

/-- List of typed mutually recursive bindings for `TypedBase.letRec`. -/
inductive TypedBaseBinds : Type where
  /-- Empty binding list. -/
  | nil : TypedBaseBinds
  /-- Cons a typed binding `(x : ty) = rhs`. -/
  | cons (x : Name) {ty : BaseTy} (rhs : TypedBase ty) (rest : TypedBaseBinds) : TypedBaseBinds
end

mutual
/-- Erase type annotations from a Church-style `TypedBase` term to obtain its `BaseExpr`. -/
@[expose] public def TypedBase.erase : {t : BaseTy} → TypedBase t → BaseExpr
  | _, .var x _ => .var x
  | _, .intLit n => .intLit n
  | _, .boolLit b => .boolLit b
  | _, .unOp op e => .unOp op e.erase
  | _, .binOp op e₁ e₂ => .binOp op e₁.erase e₂.erase
  | _, .lam x _ body => .lam x body.erase
  | _, .app e₁ e₂ => .app e₁.erase e₂.erase
  | _, .ite c e₁ e₂ => .ite c.erase e₁.erase e₂.erase
  | _, .letIn x e₁ e₂ => .letIn x e₁.erase e₂.erase
  | _, .letRec binds body => .letRec binds.erase body.erase

/-- Erase type annotations from a `TypedBaseBinds` list. -/
@[expose] public def TypedBaseBinds.erase : TypedBaseBinds → List (Name × BaseExpr)
  | .nil => []
  | .cons x rhs rest => (x, rhs.erase) :: rest.erase
end

/-- Extract name-type pairs from a `TypedBaseBinds` list. -/
@[expose] public def TypedBaseBinds.types : TypedBaseBinds → List (Name × BaseTy)
  | .nil => []
  | .cons x (ty := ty) _ rest => (x, ty) :: rest.types

/-- Extract name-type-erased triples from a `TypedBaseBinds` list. -/
@[expose] public def TypedBaseBinds.triples : TypedBaseBinds → List (Name × BaseTy × BaseExpr)
  | .nil => []
  | .cons x (ty := ty) rhs rest => (x, ty, rhs.erase) :: rest.triples

private theorem TypedBaseBinds.triples_map_types :
    (bs : TypedBaseBinds) → bs.triples.map (fun q => (q.1, q.2.1)) = bs.types
  | .nil => rfl
  | .cons _ _ rest => by
    simp [TypedBaseBinds.triples, TypedBaseBinds.types, triples_map_types rest]

private theorem TypedBaseBinds.triples_map_erase :
    (bs : TypedBaseBinds) → bs.triples.map (fun q => (q.1, q.2.2)) = bs.erase
  | .nil => rfl
  | .cons _ _ rest => by
    simp [TypedBaseBinds.triples, TypedBaseBinds.erase, triples_map_erase rest]

mutual
/-- Context well-scopedness of a Church-style `TypedBase` term. -/
@[expose] public def TypedBase.WellScoped (Γ : Name → Option BaseTy) :
    {t : BaseTy} → TypedBase t → Prop
  | t, .var x _ => Γ x = some t
  | _, .intLit _ => True
  | _, .boolLit _ => True
  | _, .unOp _ e => e.WellScoped Γ
  | _, .binOp _ e₁ e₂ => e₁.WellScoped Γ ∧ e₂.WellScoped Γ
  | _, .lam x t₁ body => body.WellScoped (extendCtx Γ x t₁)
  | _, .app e₁ e₂ => e₁.WellScoped Γ ∧ e₂.WellScoped Γ
  | _, .ite c e₁ e₂ => c.WellScoped Γ ∧ e₁.WellScoped Γ ∧ e₂.WellScoped Γ
  | _, .letIn x (t₁ := t₁) e₁ e₂ => e₁.WellScoped Γ ∧ e₂.WellScoped (extendCtx Γ x t₁)
  | _, .letRec binds body =>
      let Γ' := extendCtxList Γ binds.types
      binds.WellScoped Γ' ∧ body.WellScoped Γ'

/-- Context well-scopedness of all right-hand sides in a `TypedBaseBinds` list. -/
@[expose] public def TypedBaseBinds.WellScoped (Γ : Name → Option BaseTy) :
    TypedBaseBinds → Prop
  | .nil => True
  | .cons _ rhs rest => rhs.WellScoped Γ ∧ rest.WellScoped Γ
end

mutual
/-- Every well-scoped Church-style `TypedBase` term erases to a well-typed `BaseExpr`. -/
theorem TypedBase.typing_of_wellScoped :
    {t : BaseTy} → (e : TypedBase t) → {Γ : Name → Option BaseTy} →
      e.WellScoped Γ → BaseTyping Γ e.erase t
  | _, .var _ _, _, h => BaseTyping.var h
  | _, .intLit _, _, _ => BaseTyping.intLit
  | _, .boolLit _, _, _ => BaseTyping.boolLit
  | _, .unOp _ e, _, h => BaseTyping.unOp (TypedBase.typing_of_wellScoped e h)
  | _, .binOp _ e₁ e₂, _, h =>
    BaseTyping.binOp (TypedBase.typing_of_wellScoped e₁ h.1)
      (TypedBase.typing_of_wellScoped e₂ h.2)
  | _, .lam _ _ body, _, h => BaseTyping.lam (TypedBase.typing_of_wellScoped body h)
  | _, .app e₁ e₂, _, h =>
    BaseTyping.app (TypedBase.typing_of_wellScoped e₁ h.1) (TypedBase.typing_of_wellScoped e₂ h.2)
  | _, .ite c e₁ e₂, _, h =>
    BaseTyping.ite (TypedBase.typing_of_wellScoped c h.1)
      (TypedBase.typing_of_wellScoped e₁ h.2.1) (TypedBase.typing_of_wellScoped e₂ h.2.2)
  | _, .letIn _ e₁ e₂, _, h =>
    BaseTyping.letIn (TypedBase.typing_of_wellScoped e₁ h.1)
      (TypedBase.typing_of_wellScoped e₂ h.2)
  | _, .letRec binds body, _, h => by
    rw [TypedBase.erase, ← TypedBaseBinds.triples_map_erase binds]
    apply BaseTyping.letRec
    · rw [TypedBaseBinds.triples_map_types]
      exact TypedBaseBinds.typing_of_wellScoped binds h.1
    · rw [TypedBaseBinds.triples_map_types]
      exact TypedBase.typing_of_wellScoped body h.2

private theorem TypedBaseBinds.typing_of_wellScoped :
    (bs : TypedBaseBinds) → {Γ : Name → Option BaseTy} → bs.WellScoped Γ →
      ∀ p ∈ bs.triples, BaseTyping Γ p.2.2 p.2.1
  | .nil, _, _, p, hp => by simp [TypedBaseBinds.triples] at hp
  | .cons _ rhs rest, _, h, p, hp => by
    simp only [TypedBaseBinds.triples, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact TypedBase.typing_of_wellScoped rhs h.1
    · exact TypedBaseBinds.typing_of_wellScoped rest h.2 p hmem
end

/-! ### `Codec` Syntax with `genlet` and `genletrec` (Fig. 2, §§2.2, 3.1, 3.2) -/

/-- Untyped `Codec` expressions extending `Base` with code combinators, `let locus`/`genlet`,
and `let rec locus`/`genletrec`. -/
inductive CodecExpr : Type where
  /-- Variable reference `x`. -/
  | var (x : Name)
  /-- Integer literal. -/
  | intLit (n : ℤ)
  /-- Boolean literal. -/
  | boolLit (b : Bool)
  /-- Unary `Base` operation. -/
  | unOp (op : BaseUnOp) (e : CodecExpr)
  /-- Binary `Base` operation. -/
  | binOp (op : BaseBinOp) (e₁ e₂ : CodecExpr)
  /-- Meta-level lambda abstraction `λx. e`. -/
  | lam (x : Name) (body : CodecExpr)
  /-- Meta-level application `e₁ e₂`. -/
  | app (e₁ e₂ : CodecExpr)
  /-- Meta-level conditional. -/
  | ite (c t e : CodecExpr)
  /-- Meta-level let binding. -/
  | letIn (x : Name) (e₁ e₂ : CodecExpr)
  /-- Meta-level mutually recursive binding. -/
  | letRec (binds : List (Name × CodecExpr)) (body : CodecExpr)
  /-- Code integer combinator `cint : int -> int code`. -/
  | cint (e : CodecExpr)
  /-- Code boolean combinator `cbool : bool -> bool code`. -/
  | cbool (e : CodecExpr)
  /-- Code unary combinator `csucc : int code -> int code`. -/
  | cUnOp (op : BaseUnOp) (e : CodecExpr)
  /-- Code binary combinators `+%`, `-%`, `*%`, `/%`, `=%`. -/
  | cBinOp (op : BaseBinOp) (e₁ e₂ : CodecExpr)
  /-- Code lambda combinator `fnC x. e` (`\underline{\lambda} x. e`). -/
  | clam (x : Name) (body : CodecExpr)
  /-- Code application combinator `e₁ @ e₂`. -/
  | capp (e₁ e₂ : CodecExpr)
  /-- Code conditional combinator `cif c t e`. -/
  | cif (c t e : CodecExpr)
  /-- Local code let combinator `clet e₁ e₂`. -/
  | clet (e₁ e₂ : CodecExpr)
  /-- Non-recursive let-insertion locus `let locus l in e` (§3.1). -/
  | letLocus (l : Name) (body : CodecExpr)
  /-- Non-recursive let-insertion `genlet l e_m e` (§3.1). -/
  | genlet (l : Name) (keyExpr rhs : CodecExpr)
  /-- Recursive let-insertion locus `let rec locus l in e` (§3.2). -/
  | letRecLocus (l : Name) (body : CodecExpr)
  /-- Recursive let-insertion `genletrec l e_m e` (§3.2). -/
  | genletrec (l : Name) (keyExpr rhs : CodecExpr)
  deriving Repr

mutual
/-- Church-style typed `Codec` terms (§§2.2, 3.1, 3.2). -/
inductive TypedCodec : CodecTy → Type where
  /-- Typed variable reference. -/
  | var (x : Name) (t : CodecTy) : TypedCodec t
  /-- Integer literal. -/
  | intLit (n : ℤ) : TypedCodec .int
  /-- Boolean literal. -/
  | boolLit (b : Bool) : TypedCodec .bool
  /-- Unary integer operation. -/
  | unOp (op : BaseUnOp) (e : TypedCodec .int) : TypedCodec .int
  /-- Binary integer operation. -/
  | binOp (op : BaseBinOp) (e₁ e₂ : TypedCodec .int) : TypedCodec op.retTy.toCodecTy
  /-- Meta-level lambda abstraction. -/
  | lam (x : Name) (t₁ : CodecTy) {t₂ : CodecTy} (body : TypedCodec t₂) :
      TypedCodec (.arrow t₁ t₂)
  /-- Meta-level application. -/
  | app {t₁ t₂ : CodecTy} (e₁ : TypedCodec (.arrow t₁ t₂)) (e₂ : TypedCodec t₁) : TypedCodec t₂
  /-- Meta-level conditional. -/
  | ite {t : CodecTy} (c : TypedCodec .bool) (e₁ e₂ : TypedCodec t) : TypedCodec t
  /-- Meta-level ordinary let. -/
  | letIn (x : Name) {t₁ t₂ : CodecTy} (e₁ : TypedCodec t₁) (e₂ : TypedCodec t₂) : TypedCodec t₂
  /-- Meta-level mutually recursive letrec. -/
  | letRec {t : CodecTy} (binds : TypedCodecBinds) (body : TypedCodec t) : TypedCodec t
  /-- Integer code combinator `cint`. -/
  | cint (e : TypedCodec .int) : TypedCodec (.code .int)
  /-- Boolean code combinator `cbool`. -/
  | cbool (e : TypedCodec .bool) : TypedCodec (.code .bool)
  /-- Unary code combinator `csucc`. -/
  | cUnOp (op : BaseUnOp) (e : TypedCodec (.code .int)) : TypedCodec (.code .int)
  /-- Binary code combinators `+%`, `-%`, `*%`, `/%`, `=%`. -/
  | cBinOp (op : BaseBinOp) (e₁ e₂ : TypedCodec (.code .int)) : TypedCodec (.code op.retTy)
  /-- Code lambda combinator `fnC (x : t₁ code). body`. -/
  | clam (x : Name) (t₁ : BaseTy) {t₂ : BaseTy} (body : TypedCodec (.code t₂)) :
      TypedCodec (.code (.arrow t₁ t₂))
  /-- Code application combinator `e₁ @ e₂`. -/
  | capp {t₁ t₂ : BaseTy} (e₁ : TypedCodec (.code (.arrow t₁ t₂)))
      (e₂ : TypedCodec (.code t₁)) : TypedCodec (.code t₂)
  /-- Code conditional combinator `cif`. -/
  | cif {t : BaseTy} (c : TypedCodec (.code .bool))
      (e₁ e₂ : TypedCodec (.code t)) : TypedCodec (.code t)
  /-- Local code let combinator `clet e₁ e₂`. -/
  | clet {t₁ t₂ : BaseTy} (e₁ : TypedCodec (.code t₁))
      (e₂ : TypedCodec (.arrow (.code t₁) (.code t₂))) : TypedCodec (.code t₂)
  /-- Non-recursive let-insertion locus `let locus l in body`. -/
  | letLocus {t : BaseTy} (l : Name) (body : TypedCodec (.code t)) : TypedCodec (.code t)
  /-- Non-recursive let-insertion `genlet l e_m e`. -/
  | genlet {t : BaseTy} (l : Name) (keyExpr : TypedCodec .int)
      (rhs : TypedCodec (.code t)) : TypedCodec (.code t)
  /-- Recursive let-insertion locus `let rec locus l in body`. -/
  | letRecLocus {t : BaseTy} (l : Name) (body : TypedCodec (.code t)) : TypedCodec (.code t)
  /-- Recursive let-insertion `genletrec l e_m e`. -/
  | genletrec {t : BaseTy} (l : Name) (keyExpr : TypedCodec .int)
      (rhs : TypedCodec (.code t)) : TypedCodec (.code t)

/-- List of typed mutually recursive bindings for `TypedCodec.letRec`. -/
inductive TypedCodecBinds : Type where
  /-- Empty binding list. -/
  | nil : TypedCodecBinds
  /-- Cons a typed binding `(x : ty) = rhs`. -/
  | cons (x : Name) {ty : CodecTy} (rhs : TypedCodec ty) (rest : TypedCodecBinds) :
      TypedCodecBinds
end

mutual
/-- Erase type annotations from `TypedCodec` to obtain its `CodecExpr`. -/
@[expose] public def TypedCodec.erase : {t : CodecTy} → TypedCodec t → CodecExpr
  | _, .var x _ => .var x
  | _, .intLit n => .intLit n
  | _, .boolLit b => .boolLit b
  | _, .unOp op e => .unOp op e.erase
  | _, .binOp op e₁ e₂ => .binOp op e₁.erase e₂.erase
  | _, .lam x _ body => .lam x body.erase
  | _, .app e₁ e₂ => .app e₁.erase e₂.erase
  | _, .ite c e₁ e₂ => .ite c.erase e₁.erase e₂.erase
  | _, .letIn x e₁ e₂ => .letIn x e₁.erase e₂.erase
  | _, .letRec binds body => .letRec binds.erase body.erase
  | _, .cint e => .cint e.erase
  | _, .cbool e => .cbool e.erase
  | _, .cUnOp op e => .cUnOp op e.erase
  | _, .cBinOp op e₁ e₂ => .cBinOp op e₁.erase e₂.erase
  | _, .clam x _ body => .clam x body.erase
  | _, .capp e₁ e₂ => .capp e₁.erase e₂.erase
  | _, .cif c e₁ e₂ => .cif c.erase e₁.erase e₂.erase
  | _, .clet e₁ e₂ => .clet e₁.erase e₂.erase
  | _, .letLocus l body => .letLocus l body.erase
  | _, .genlet l k rhs => .genlet l k.erase rhs.erase
  | _, .letRecLocus l body => .letRecLocus l body.erase
  | _, .genletrec l k rhs => .genletrec l k.erase rhs.erase

/-- Erase type annotations from `TypedCodecBinds`. -/
@[expose] public def TypedCodecBinds.erase : TypedCodecBinds → List (Name × CodecExpr)
  | .nil => []
  | .cons x rhs rest => (x, rhs.erase) :: rest.erase
end

/-- Extract name-type pairs from a `TypedCodecBinds` list. -/
@[expose] public def TypedCodecBinds.types : TypedCodecBinds → List (Name × CodecTy)
  | .nil => []
  | .cons x (ty := ty) _ rest => (x, ty) :: rest.types

mutual
/-- Context and locus well-scopedness of a `TypedCodec` term. -/
@[expose] public def TypedCodec.WellScoped (Γ : Name → Option CodecTy) (L : Finset Name) :
    {t : CodecTy} → TypedCodec t → Prop
  | t, .var x _ => Γ x = some t
  | _, .intLit _ => True
  | _, .boolLit _ => True
  | _, .unOp _ e => e.WellScoped Γ L
  | _, .binOp _ e₁ e₂ => e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .lam x t₁ body => body.WellScoped (extendCtx Γ x t₁) L
  | _, .app e₁ e₂ => e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .ite c e₁ e₂ => c.WellScoped Γ L ∧ e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .letIn x (t₁ := t₁) e₁ e₂ => e₁.WellScoped Γ L ∧ e₂.WellScoped (extendCtx Γ x t₁) L
  | _, .letRec binds body =>
      let Γ' := extendCtxList Γ binds.types
      binds.WellScoped Γ' L ∧ body.WellScoped Γ' L
  | _, .cint e => e.WellScoped Γ L
  | _, .cbool e => e.WellScoped Γ L
  | _, .cUnOp _ e => e.WellScoped Γ L
  | _, .cBinOp _ e₁ e₂ => e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .clam x t₁ body => body.WellScoped (extendCtx Γ x (.code t₁)) L
  | _, .capp e₁ e₂ => e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .cif c e₁ e₂ => c.WellScoped Γ L ∧ e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .clet e₁ e₂ => e₁.WellScoped Γ L ∧ e₂.WellScoped Γ L
  | _, .letLocus l body => body.WellScoped Γ (insert l L)
  | _, .genlet l k rhs => l ∈ L ∧ k.WellScoped Γ L ∧ rhs.WellScoped Γ L
  | _, .letRecLocus l body => body.WellScoped Γ (insert l L)
  | _, .genletrec l k rhs => l ∈ L ∧ k.WellScoped Γ L ∧ rhs.WellScoped Γ L

/-- Context and locus well-scopedness of `TypedCodecBinds`. -/
@[expose] public def TypedCodecBinds.WellScoped (Γ : Name → Option CodecTy) (L : Finset Name) :
    TypedCodecBinds → Prop
  | .nil => True
  | .cons _ rhs rest => rhs.WellScoped Γ L ∧ rest.WellScoped Γ L
end

mutual
/-- Embed any `TypedBase` term into `TypedCodec` (since `Codec` extends `Base`). -/
@[expose] public def TypedBase.toCodec : {t : BaseTy} → TypedBase t → TypedCodec t.toCodecTy
  | t, .var x _ => .var x t.toCodecTy
  | _, .intLit n => .intLit n
  | _, .boolLit b => .boolLit b
  | _, .unOp op e => .unOp op e.toCodec
  | _, .binOp op e₁ e₂ => .binOp op e₁.toCodec e₂.toCodec
  | _, .lam x t₁ body => .lam x t₁.toCodecTy body.toCodec
  | _, .app e₁ e₂ => .app e₁.toCodec e₂.toCodec
  | _, .ite c e₁ e₂ => .ite c.toCodec e₁.toCodec e₂.toCodec
  | _, .letIn x e₁ e₂ => .letIn x e₁.toCodec e₂.toCodec
  | _, .letRec binds body => .letRec binds.toCodec body.toCodec

/-- Embed `TypedBaseBinds` into `TypedCodecBinds`. -/
@[expose] public def TypedBaseBinds.toCodec : TypedBaseBinds → TypedCodecBinds
  | .nil => .nil
  | .cons x rhs rest => .cons x rhs.toCodec rest.toCodec
end

/-! ### Paper Sample Expressions (L176–200, L384–415, L673–677, L887–906, L1000–1037) -/

/-- Source variable name helper. -/
public abbrev srcVar (s : String) : Name := Name.src s

/-- `t1 := 1 + 2` (§2, L385). -/
@[expose] public def baseT1 : TypedBase .int :=
  .binOp .add (.intLit 1) (.intLit 2)

/-- `sq := λx. x * x` (§2, L386). -/
@[expose] public def baseSq : TypedBase (.arrow .int .int) :=
  .lam (srcVar "x") .int (.binOp .mul (.var (srcVar "x") .int) (.var (srcVar "x") .int))

/-- `gib5 := λx. λy. let rec loop n = if n=0 then x else if n=1 then y else loop (n-1) + loop (n-2)
in loop 5` (§2, L387–391). -/
@[expose] public def baseGib5 : TypedBase (.arrow .int (.arrow .int .int)) :=
  let vx : TypedBase .int := .var (srcVar "x") .int
  let vy : TypedBase .int := .var (srcVar "y") .int
  let vn : TypedBase .int := .var (srcVar "n") .int
  let vloop : TypedBase (.arrow .int .int) := .var (srcVar "loop") (.arrow .int .int)
  let loopBody : TypedBase (.arrow .int .int) :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.binOp .add
            (.app vloop (.binOp .sub vn (.intLit 1)))
            (.app vloop (.binOp .sub vn (.intLit 2))))))
  .lam (srcVar "x") .int
    (.lam (srcVar "y") .int
      (.letRec (.cons (srcVar "loop") loopBody .nil) (.app vloop (.intLit 5))))

/-- `ack2 := let rec ack = λm. λn. if m=0 then n+1 else if n=0 then ack (m-1) 1 else
ack (m-1) (ack m (n-1)) in ack 2` (§3.2, L1020–1025). -/
@[expose] public def baseAck2 : TypedBase (.arrow .int .int) :=
  let vm : TypedBase .int := .var (srcVar "m") .int
  let vn : TypedBase .int := .var (srcVar "n") .int
  let ackTy : BaseTy := .arrow .int (.arrow .int .int)
  let vack : TypedBase ackTy := .var (srcVar "ack") ackTy
  let ackBody : TypedBase ackTy :=
    .lam (srcVar "m") .int
      (.lam (srcVar "n") .int
        (.ite (.binOp .eq vm (.intLit 0)) (.binOp .add vn (.intLit 1))
          (.ite (.binOp .eq vn (.intLit 0))
            (.app (.app vack (.binOp .sub vm (.intLit 1))) (.intLit 1))
            (.app (.app vack (.binOp .sub vm (.intLit 1)))
              (.app (.app vack vm) (.binOp .sub vn (.intLit 1)))))))
  .letRec (.cons (srcVar "ack") ackBody .nil) (.app vack (.intLit 2))

/-- `ct1 := cint 1 +% cint 2` (§2, L408). -/
@[expose] public def codecCt1 : TypedCodec (.code .int) :=
  .cBinOp .add (.cint (.intLit 1)) (.cint (.intLit 2))

/-- `csq := fnC x. x *% x` (§2, L409). -/
@[expose] public def codecCsq : TypedCodec (.code (.arrow .int .int)) :=
  .clam (srcVar "x") .int
    (.cBinOp .mul (.var (srcVar "x") (.code .int)) (.var (srcVar "x") (.code .int)))

/-- `cgib5 := fnC x. fnC y. let rec loop n = ... in loop 5` (§2, L410–414). -/
@[expose] public def codecCgib5 : TypedCodec (.code (.arrow .int (.arrow .int .int))) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  let vy : TypedCodec (.code .int) := .var (srcVar "y") (.code .int)
  let vn : TypedCodec .int := .var (srcVar "n") .int
  let loopTy : CodecTy := .arrow .int (.code .int)
  let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
  let loopBody : TypedCodec loopTy :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.cBinOp .add
            (.app vloop (.binOp .sub vn (.intLit 1)))
            (.app vloop (.binOp .sub vn (.intLit 2))))))
  .clam (srcVar "x") .int
    (.clam (srcVar "y") .int
      (.letRec (.cons (srcVar "loop") loopBody .nil) (.app vloop (.intLit 5))))

/-- Introduction `clet` example: `fnC x. clet (cint 1 +% cint 2) (fun y -> x +% y)` (§1, L181). -/
@[expose] public def codecIntroClet : TypedCodec (.code (.arrow .int .int)) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  let vy : TypedCodec (.code .int) := .var (srcVar "y") (.code .int)
  .clam (srcVar "x") .int
    (.clet codecCt1 (.lam (srcVar "y") (.code .int) (.cBinOp .add vx vy)))

/-- Introduction `glet` (let-insertion) example: `let locus l in fnC x. x +% genlet l 1 ct1`
(§1, L195–199, hoisting the let-binding outside `fnC x`). -/
@[expose] public def codecIntroGlet : TypedCodec (.code (.arrow .int .int)) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  .letLocus (srcVar "l")
    (.clam (srcVar "x") .int
      (.cBinOp .add vx (.genlet (srcVar "l") (.intLit 1) codecCt1)))

/-- `clgib5 := fnC x. fnC y. let locus l in let rec loop n = ... in loop 5` (§3, L673–677). -/
@[expose] public def codecClgib5 : TypedCodec (.code (.arrow .int (.arrow .int .int))) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  let vy : TypedCodec (.code .int) := .var (srcVar "y") (.code .int)
  let vn : TypedCodec .int := .var (srcVar "n") .int
  let loopTy : CodecTy := .arrow .int (.code .int)
  let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
  let loopBody : TypedCodec loopTy :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.cBinOp .add
            (.genlet (srcVar "l") (.binOp .sub vn (.intLit 1))
              (.app vloop (.binOp .sub vn (.intLit 1))))
            (.genlet (srcVar "l") (.binOp .sub vn (.intLit 2))
              (.app vloop (.binOp .sub vn (.intLit 2)))))))
  .clam (srcVar "x") .int
    (.clam (srcVar "y") .int
      (.letLocus (srcVar "l")
        (.letRec (.cons (srcVar "loop") loopBody .nil) (.app vloop (.intLit 5)))))

/-- Scope-extrusion variant of `clgib5` where `let locus l` is placed above `fnC y`
(§3.1, L1000–1002). -/
@[expose] public def codecClgib5Extruded : TypedCodec (.code (.arrow .int (.arrow .int .int))) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  let vy : TypedCodec (.code .int) := .var (srcVar "y") (.code .int)
  let vn : TypedCodec .int := .var (srcVar "n") .int
  let loopTy : CodecTy := .arrow .int (.code .int)
  let vloop : TypedCodec loopTy := .var (srcVar "loop") loopTy
  let loopBody : TypedCodec loopTy :=
    .lam (srcVar "n") .int
      (.ite (.binOp .eq vn (.intLit 0)) vx
        (.ite (.binOp .eq vn (.intLit 1)) vy
          (.cBinOp .add
            (.genlet (srcVar "l") (.binOp .sub vn (.intLit 1))
              (.app vloop (.binOp .sub vn (.intLit 1))))
            (.genlet (srcVar "l") (.binOp .sub vn (.intLit 2))
              (.app vloop (.binOp .sub vn (.intLit 2)))))))
  .clam (srcVar "x") .int
    (.letLocus (srcVar "l")
      (.clam (srcVar "y") .int
        (.letRec (.cons (srcVar "loop") loopBody .nil) (.app vloop (.intLit 5)))))

/-- Duplication warm-up example without `genlet` (§3.1, L888–890). -/
@[expose] public def codecDupNoGenlet : TypedCodec (.code .int) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  .letLocus (srcVar "l")
    (.letIn (srcVar "x") (.cBinOp .add (.cint (.intLit 6)) (.cint (.intLit 7)))
      (.cBinOp .div
        (.cBinOp .mul
          (.cBinOp .add vx (.cint (.intLit 20)))
          (.cBinOp .add vx (.cint (.intLit 30))))
        (.cint (.intLit 100))))

/-- Duplication worked example with three `genlet` calls (§3.1, L899–905). -/
@[expose] public def codecDupWithGenlet : TypedCodec (.code .int) :=
  let vx : TypedCodec (.code .int) := .var (srcVar "x") (.code .int)
  .letLocus (srcVar "l")
    (.letIn (srcVar "x")
      (.genlet (srcVar "l") (.intLit 1) (.cBinOp .add (.cint (.intLit 6)) (.cint (.intLit 7))))
      (.cBinOp .div
        (.cBinOp .mul
          (.genlet (srcVar "l") (.intLit 2) (.cBinOp .add vx (.cint (.intLit 20))))
          (.genlet (srcVar "l") (.intLit 3) (.cBinOp .add vx (.cint (.intLit 30)))))
        (.cint (.intLit 100))))

/-- `cack2`: Ackermann specialization generator using `let rec locus` and `genletrec`
(§3.2, L1029–1036). -/
@[expose] public def codecCack2 : TypedCodec (.code (.arrow .int .int)) :=
  let vm : TypedCodec .int := .var (srcVar "m") .int
  let vn : TypedCodec (.code .int) := .var (srcVar "n") (.code .int)
  let ackTy : CodecTy := .arrow .int (.code (.arrow .int .int))
  let vack : TypedCodec ackTy := .var (srcVar "ack") ackTy
  let ackBody : TypedCodec ackTy :=
    .lam (srcVar "m") .int
      (.clam (srcVar "n") .int
        (.ite (.binOp .eq vm (.intLit 0))
          (.cBinOp .add vn (.cint (.intLit 1)))
          (.cif (.cBinOp .eq vn (.cint (.intLit 0)))
            (.capp
              (.genletrec (srcVar "l") (.binOp .sub vm (.intLit 1))
                (.app vack (.binOp .sub vm (.intLit 1))))
              (.cint (.intLit 1)))
            (.capp
              (.genletrec (srcVar "l") (.binOp .sub vm (.intLit 1))
                (.app vack (.binOp .sub vm (.intLit 1))))
              (.capp
                (.genletrec (srcVar "l") vm (.app vack vm))
                (.cBinOp .sub vn (.cint (.intLit 1))))))))
  .letRecLocus (srcVar "l")
    (.letRec (.cons (srcVar "ack") ackBody .nil)
      (.genletrec (srcVar "l") (.intLit 2) (.app vack (.intLit 2))))

/-- Pure-`Codec` variable-capture test of type `(int -> int) code`:
`let f = λg. fnC a. g a in f (λx. (f (λy. x +% y)) @ cint 2)`.
Expected meaning: `λx. (λy. x + y) 2 = λx. x + 2`, so at `x = 1` it yields `3`.
Under Fig. 3(c) definition-site `ℓ`, both `f` calls bind the same variable `a`, producing
`λa. (λa. a + a) 2`, which at `x = 1` yields `4 ≠ 3`. -/
@[expose] public def codecNestedCapture : TypedCodec (.code (.arrow .int .int)) :=
  let codeInt : CodecTy := .code .int
  let gTy : CodecTy := .arrow codeInt codeInt
  let fTy : CodecTy := .arrow gTy (.code (.arrow .int .int))
  let vg : TypedCodec gTy := .var (srcVar "g") gTy
  let va : TypedCodec codeInt := .var (srcVar "a") codeInt
  let vf : TypedCodec fTy := .var (srcVar "f") fTy
  let vx : TypedCodec codeInt := .var (srcVar "x") codeInt
  let vy : TypedCodec codeInt := .var (srcVar "y") codeInt
  .letIn (srcVar "f")
    (.lam (srcVar "g") gTy (.clam (srcVar "a") .int (.app vg va)))
    (.app vf (.lam (srcVar "x") codeInt
      (.capp (.app vf (.lam (srcVar "y") codeInt (.cBinOp .add vx vy))) (.cint (.intLit 2)))))

/-- All four `Base` paper examples are closed and well-scoped. -/
theorem base_examples_wellScoped :
    baseT1.WellScoped (fun _ => none) ∧
    baseSq.WellScoped (fun _ => none) ∧
    baseGib5.WellScoped (fun _ => none) ∧
    baseAck2.WellScoped (fun _ => none) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [baseT1, baseSq, baseGib5, baseAck2, TypedBase.WellScoped, TypedBaseBinds.WellScoped,
      TypedBaseBinds.types, extendCtxList, extendCtx, srcVar]

/-- All `Codec` paper examples are closed and well-scoped (with empty term and locus contexts). -/
theorem codec_examples_wellScoped :
    codecCt1.WellScoped (fun _ => none) ∅ ∧
    codecCsq.WellScoped (fun _ => none) ∅ ∧
    codecCgib5.WellScoped (fun _ => none) ∅ ∧
    codecIntroClet.WellScoped (fun _ => none) ∅ ∧
    codecIntroGlet.WellScoped (fun _ => none) ∅ ∧
    codecClgib5.WellScoped (fun _ => none) ∅ ∧
    codecClgib5Extruded.WellScoped (fun _ => none) ∅ ∧
    codecDupNoGenlet.WellScoped (fun _ => none) ∅ ∧
    codecDupWithGenlet.WellScoped (fun _ => none) ∅ ∧
    codecCack2.WellScoped (fun _ => none) ∅ ∧
    codecNestedCapture.WellScoped (fun _ => none) ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [codecCt1, codecCsq, codecCgib5, codecIntroClet, codecIntroGlet,
      codecClgib5, codecClgib5Extruded, codecDupNoGenlet, codecDupWithGenlet,
      codecCack2, codecNestedCapture, TypedCodec.WellScoped, TypedCodecBinds.WellScoped,
      TypedCodecBinds.types, extendCtxList, extendCtx, srcVar, BaseBinOp.retTy]

/-- Structural API equations for `BaseExpr.fv` and `BaseExpr.fvBinds`. -/
@[simp] theorem BaseExpr.fv_var (x : Name) : (BaseExpr.var x).fv = {x} := rfl
@[simp] theorem BaseExpr.fv_intLit (n : ℤ) : (BaseExpr.intLit n).fv = ∅ := rfl
@[simp] theorem BaseExpr.fv_boolLit (b : Bool) : (BaseExpr.boolLit b).fv = ∅ := rfl
@[simp] theorem BaseExpr.fv_unOp (op : BaseUnOp) (e : BaseExpr) :
    (BaseExpr.unOp op e).fv = e.fv := rfl
@[simp] theorem BaseExpr.fv_binOp (op : BaseBinOp) (e₁ e₂ : BaseExpr) :
    (BaseExpr.binOp op e₁ e₂).fv = e₁.fv ∪ e₂.fv := rfl
@[simp] theorem BaseExpr.fv_lam (x : Name) (b : BaseExpr) :
    (BaseExpr.lam x b).fv = b.fv.erase x := rfl
@[simp] theorem BaseExpr.fv_app (f a : BaseExpr) : (BaseExpr.app f a).fv = f.fv ∪ a.fv := rfl
@[simp] theorem BaseExpr.fv_ite (c t e : BaseExpr) :
    (BaseExpr.ite c t e).fv = c.fv ∪ t.fv ∪ e.fv := rfl
@[simp] theorem BaseExpr.fv_letIn (x : Name) (a b : BaseExpr) :
    (BaseExpr.letIn x a b).fv = a.fv ∪ b.fv.erase x := rfl
@[simp] theorem BaseExpr.fv_letRec (bs : List (Name × BaseExpr)) (b : BaseExpr) :
    (BaseExpr.letRec bs b).fv = (BaseExpr.fvBinds bs ∪ b.fv) \ (bs.map Prod.fst).toFinset := rfl
@[simp] theorem BaseExpr.fvBinds_nil : BaseExpr.fvBinds [] = ∅ := rfl
@[simp] theorem BaseExpr.fvBinds_cons (x : Name) (e : BaseExpr) (rest : List (Name × BaseExpr)) :
    BaseExpr.fvBinds ((x, e) :: rest) = e.fv ∪ BaseExpr.fvBinds rest := rfl

/-- Structural API equations for `TypedBase.erase` and `TypedBase.toCodec`. -/
@[simp] theorem TypedBase.erase_var (x : Name) (t : BaseTy) :
    (TypedBase.var x t).erase = .var x := rfl
@[simp] theorem TypedBase.erase_intLit (n : ℤ) : (TypedBase.intLit n).erase = .intLit n := rfl
@[simp] theorem TypedBase.erase_binOp (op : BaseBinOp) (e₁ e₂ : TypedBase .int) :
    (TypedBase.binOp op e₁ e₂).erase = .binOp op e₁.erase e₂.erase := rfl
@[simp] theorem TypedBase.erase_lam (x : Name) (t₁ : BaseTy) {t₂ : BaseTy} (b : TypedBase t₂) :
    (TypedBase.lam x t₁ b).erase = .lam x b.erase := rfl
@[simp] theorem TypedBase.toCodec_var (x : Name) (t : BaseTy) :
    (TypedBase.var x t).toCodec = .var x t.toCodecTy := rfl
@[simp] theorem TypedBase.toCodec_intLit (n : ℤ) : (TypedBase.intLit n).toCodec = .intLit n := rfl
@[simp] theorem TypedBase.toCodec_boolLit (b : Bool) :
    (TypedBase.boolLit b).toCodec = .boolLit b := rfl
@[simp] theorem TypedBase.toCodec_unOp (op : BaseUnOp) (e : TypedBase .int) :
    (TypedBase.unOp op e).toCodec = .unOp op e.toCodec := rfl
@[simp] theorem TypedBase.toCodec_binOp (op : BaseBinOp) (e₁ e₂ : TypedBase .int) :
    (TypedBase.binOp op e₁ e₂).toCodec = .binOp op e₁.toCodec e₂.toCodec := rfl
@[simp] theorem TypedBase.toCodec_lam (x : Name) (t₁ : BaseTy) {t₂ : BaseTy} (b : TypedBase t₂) :
    (TypedBase.lam x t₁ b).toCodec = .lam x t₁.toCodecTy b.toCodec := rfl
@[simp] theorem TypedBase.toCodec_app {t₁ t₂ : BaseTy} (f : TypedBase (.arrow t₁ t₂))
    (a : TypedBase t₁) : (TypedBase.app f a).toCodec = .app f.toCodec a.toCodec := rfl
@[simp] theorem TypedBase.toCodec_ite {t : BaseTy} (c : TypedBase .bool) (e₁ e₂ : TypedBase t) :
    (TypedBase.ite c e₁ e₂).toCodec = .ite c.toCodec e₁.toCodec e₂.toCodec := rfl
@[simp] theorem TypedBase.toCodec_letIn (x : Name) {t₁ t₂ : BaseTy} (a : TypedBase t₁)
    (b : TypedBase t₂) : (TypedBase.letIn x a b).toCodec = .letIn x a.toCodec b.toCodec := rfl
@[simp] theorem TypedBase.toCodec_letRec {t : BaseTy} (bs : TypedBaseBinds) (b : TypedBase t) :
    (TypedBase.letRec bs b).toCodec = .letRec bs.toCodec b.toCodec := rfl
@[simp] theorem TypedBaseBinds.toCodec_nil : TypedBaseBinds.nil.toCodec = .nil := rfl
@[simp] theorem TypedBaseBinds.toCodec_cons (x : Name) {ty : BaseTy} (rhs : TypedBase ty)
    (rest : TypedBaseBinds) :
    (TypedBaseBinds.cons x rhs rest).toCodec = .cons x rhs.toCodec rest.toCodec := rfl

/-- Characterization of `BaseExpr.AlphaEquiv` via its computable boolean checker. -/
theorem BaseExpr.alphaEquiv_iff_bool (e₁ e₂ : BaseExpr) :
    e₁.AlphaEquiv e₂ ↔ e₁.alphaEquivBool [] e₂ = true := Iff.rfl

@[simp] theorem alphaLookupL_nil (x : Name) : alphaLookupL [] x = none := rfl
@[simp] theorem alphaLookupL_cons (a b x : Name) (rest : List (Name × Name)) :
    alphaLookupL ((a, b) :: rest) x = if x = a then some b else alphaLookupL rest x := rfl
@[simp] theorem alphaLookupR_nil (y : Name) : alphaLookupR [] y = none := rfl
@[simp] theorem alphaLookupR_cons (a b y : Name) (rest : List (Name × Name)) :
    alphaLookupR ((a, b) :: rest) y = if y = b then some a else alphaLookupR rest y := rfl
/-- Evaluation equation for `alphaVarRel`. -/
theorem alphaVarRel_eq (env : List (Name × Name)) (x y : Name) :
    alphaVarRel env x y =
      match alphaLookupL env x, alphaLookupR env y with
      | some y', some x' => decide (y = y' ∧ x = x')
      | none, none => decide (x = y)
      | _, _ => false := rfl
@[simp] theorem BaseExpr.alphaEquivBool_var (env : List (Name × Name)) (x y : Name) :
    (BaseExpr.var x).alphaEquivBool env (.var y) = alphaVarRel env x y := rfl
@[simp] theorem BaseExpr.alphaEquivBool_intLit (env : List (Name × Name)) (n₁ n₂ : ℤ) :
    (BaseExpr.intLit n₁).alphaEquivBool env (.intLit n₂) = decide (n₁ = n₂) := rfl
@[simp] theorem BaseExpr.alphaEquivBool_binOp (env : List (Name × Name)) (op₁ op₂ : BaseBinOp)
    (a₁ b₁ a₂ b₂ : BaseExpr) : (BaseExpr.binOp op₁ a₁ b₁).alphaEquivBool env (.binOp op₂ a₂ b₂) =
      (decide (op₁ = op₂) && a₁.alphaEquivBool env a₂ && b₁.alphaEquivBool env b₂) := rfl
@[simp] theorem BaseExpr.alphaEquivBool_lam (env : List (Name × Name)) (x y : Name)
    (b₁ b₂ : BaseExpr) : (BaseExpr.lam x b₁).alphaEquivBool env (.lam y b₂) =
      b₁.alphaEquivBool ((x, y) :: env) b₂ := rfl
@[simp] theorem BaseExpr.alphaEquivBool_app (env : List (Name × Name)) (f₁ a₁ f₂ a₂ : BaseExpr) :
    (BaseExpr.app f₁ a₁).alphaEquivBool env (.app f₂ a₂) =
      (f₁.alphaEquivBool env f₂ && a₁.alphaEquivBool env a₂) := rfl
@[simp] theorem BaseExpr.alphaEquivBool_ite (env : List (Name × Name))
    (c₁ t₁ e₁ c₂ t₂ e₂ : BaseExpr) : (BaseExpr.ite c₁ t₁ e₁).alphaEquivBool env (.ite c₂ t₂ e₂) =
      (c₁.alphaEquivBool env c₂ && t₁.alphaEquivBool env t₂ && e₁.alphaEquivBool env e₂) := rfl
@[simp] theorem BaseExpr.alphaEquivBool_letIn (env : List (Name × Name)) (x y : Name)
    (a₁ b₁ a₂ b₂ : BaseExpr) : (BaseExpr.letIn x a₁ b₁).alphaEquivBool env (.letIn y a₂ b₂) =
      (a₁.alphaEquivBool env a₂ && b₁.alphaEquivBool ((x, y) :: env) b₂) := rfl
@[simp] theorem BaseExpr.alphaEquivBool_letRec (env : List (Name × Name))
    (bs₁ bs₂ : List (Name × BaseExpr)) (e₁ e₂ : BaseExpr) :
    (BaseExpr.letRec bs₁ e₁).alphaEquivBool env (.letRec bs₂ e₂) =
      let env' := (bs₁.map Prod.fst).zip (bs₂.map Prod.fst) ++ env
      BaseExpr.alphaEquivBinds env' bs₁ bs₂ && e₁.alphaEquivBool env' e₂ := rfl
@[simp] theorem BaseExpr.alphaEquivBinds_nil (env : List (Name × Name)) :
    BaseExpr.alphaEquivBinds env [] [] = true := rfl
@[simp] theorem BaseExpr.alphaEquivBinds_cons (env : List (Name × Name)) (x₁ x₂ : Name)
    (e₁ e₂ : BaseExpr) (r₁ r₂ : List (Name × BaseExpr)) :
    BaseExpr.alphaEquivBinds env ((x₁, e₁) :: r₁) ((x₂, e₂) :: r₂) =
      (e₁.alphaEquivBool env e₂ && BaseExpr.alphaEquivBinds env r₁ r₂) := rfl

end Papers.arxiv_2201_00495
