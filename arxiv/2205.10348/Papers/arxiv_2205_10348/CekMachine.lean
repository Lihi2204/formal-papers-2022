module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10348.TreeSize

/-!
# The `S₁⁻`-CEK Abstract Machine and Finite Static Closures

This module formalizes the `S₁⁻`-CEK abstract machine (Figure `f:cek:s1-`, `ms.tex:1927-2111`)
operating over `ValTree` values, proves its exact simulation of top-down `EvalTD` derivations in
at most `3 · cost_TD` steps, and constructs the finite static closures of reachable expressions,
variable identifiers, and ground types required to compile the CEK transition function into `RS₁⁻`
in `CekSim.lean`.

## Main definitions

- `CekCtrl`, `CekFrame`, `CekState`, `cekStep`, `cekStepTotal`, `cekRun`: the `S₁⁻`-CEK abstract
  machine (rules R1–R10 of Figure `f:cek:s1-`).
- `expandFold`, `exprClosure`, `exprVars`, `varClosure`: finite static expression and variable
  tables closed under every CEK transition R1–R10.
- `HasTypeS1In`: `S₁⁻` typing derivations whose ground types all lie in a finite inhabited type
  universe `U : Finset NormTy`.
- `CekState.InTable`: invariant that every expression, variable, and value occurring in a CEK state
  belongs to the static tables `(exprs, vars, U)`.

## Main results

- `exprClosure_closed`: `exprClosure e` is closed under all CEK subexpressions and `fold` R10
  expansions.
- `HasTypeS1.exists_type_universe`: every `S₁⁻` derivation has a finite inhabited ground-type
  universe `U` supporting `HasTypeS1In U`.
- `evalTD_to_cekRun`: every `EvalTD` derivation of a well-typed `S₁⁻` expression is simulated by
  `cekRun` in `n ≤ 3 · c` steps, staying inside `CekState.InTable` with environment stack depth
  bounded by `ρ.length + t` at every step `t ≤ n`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Helper Lemma on `ValTree` -/

/-- `ValTree.tyOf` recovers the ground type from `ValTree.HasType`. -/
theorem ValTree.hasType_tyOf {v : ValTree} {γ : NormTy} (h : v.HasType γ) :
    v.HasType v.tyOf := by
  rw [ValTree.tyOf_eq_of_hasType h]; exact h

/-! ### The `S₁⁻`-CEK Machine (Figure `f:cek:s1-`, Rules R1–R10) -/

/-- One-step R10 expansion of `fold_{μP, γ} (λ z. body) e` using `liftPTyped`. -/
@[expose] def expandFold (P : PolyF) (γ : NormTy) (z : ℕ) (body e : Expr) : Expr :=
  .app (.lam z body)
    (.app (liftPTyped P P γ (.lam z body) (Expr.lam z body).varBound) (.destr P e))

/-- Control component of an `S₁⁻`-CEK state: either an expression or a ground value. -/
inductive CekCtrl : Type
  | expr (e : Expr)
  | val (v : ValTree)
  deriving DecidableEq, Repr

/-- Continuation stack frame of the `S₁⁻`-CEK machine (Figure `f:cek:s1-`).
`exprFrame e` records the parent compound expression (`app`/`pair`/`proj`/`inj`/`case`/
`constr`/`destr`), `pair₂ v₁` stores the evaluated left component of a pair, and `popEnv` pops the
top environment binding on return from `app` (R2c) or `case` (R7c). -/
inductive CekFrame : Type
  | exprFrame (e : Expr)
  | pair₂ (v₁ : ValTree)
  | popEnv
  deriving DecidableEq, Repr

/-- Machine state `(c, ρ, k)` of the `S₁⁻`-CEK machine. -/
@[ext]
structure CekState : Type where
  /-- Current control (expression or value). -/
  ctrl : CekCtrl
  /-- Stack-like value environment `ρ`. -/
  env : ValEnv
  /-- Continuation stack `k`. -/
  kont : List CekFrame
  deriving DecidableEq, Repr

/-- Single deterministic transition of the `S₁⁻`-CEK machine (Rules R1–R10, Figure `f:cek:s1-`).
Returns `none` on final states `(val v, ρ, [])` and stuck states. -/
@[expose] def cekStep : CekState → Option CekState
  | ⟨.expr (.var x), ρ, k⟩ =>
    (ρ.lookup x).map fun v ↦ ⟨.val v, ρ, k⟩
  | ⟨.expr (.app (.lam z body) e₁), ρ, k⟩ =>
    some ⟨.expr e₁, ρ, .exprFrame (.app (.lam z body) e₁) :: k⟩
  | ⟨.expr .unit, ρ, k⟩ =>
    some ⟨.val .unit, ρ, k⟩
  | ⟨.expr (.pair e₁ e₂), ρ, k⟩ =>
    some ⟨.expr e₁, ρ, .exprFrame (.pair e₁ e₂) :: k⟩
  | ⟨.expr (.proj b e), ρ, k⟩ =>
    some ⟨.expr e, ρ, .exprFrame (.proj b e) :: k⟩
  | ⟨.expr (.inj b t₁ t₂ e), ρ, k⟩ =>
    some ⟨.expr e, ρ, .exprFrame (.inj b t₁ t₂ e) :: k⟩
  | ⟨.expr (.case e₀ x₁ e₁ x₂ e₂), ρ, k⟩ =>
    some ⟨.expr e₀, ρ, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k⟩
  | ⟨.expr (.constr P e), ρ, k⟩ =>
    some ⟨.expr e, ρ, .exprFrame (.constr P e) :: k⟩
  | ⟨.expr (.destr P e), ρ, k⟩ =>
    some ⟨.expr e, ρ, .exprFrame (.destr P e) :: k⟩
  | ⟨.expr (.fold P γ (.lam z body) e), ρ, k⟩ =>
    some ⟨.expr (expandFold P γ z body e), ρ, k⟩
  | ⟨.val v₁, ρ, .exprFrame (.app (.lam z body) _) :: k⟩ =>
    some ⟨.expr body, ρ.extend z v₁, .popEnv :: k⟩
  | ⟨.val v, _ :: ρ, .popEnv :: k⟩ =>
    some ⟨.val v, ρ, k⟩
  | ⟨.val v₁, ρ, .exprFrame (.pair _ e₂) :: k⟩ =>
    some ⟨.expr e₂, ρ, .pair₂ v₁ :: k⟩
  | ⟨.val v₂, ρ, .pair₂ v₁ :: k⟩ =>
    some ⟨.val (.pair v₁.tyOf v₂.tyOf v₁ v₂), ρ, k⟩
  | ⟨.val (.pair _ _ v₁ v₂), ρ, .exprFrame (.proj b _) :: k⟩ =>
    some ⟨.val (if b then v₁ else v₂), ρ, k⟩
  | ⟨.val v, ρ, .exprFrame (.inj b t₁ t₂ _) :: k⟩ =>
    some ⟨.val (.inj b t₁ t₂ v), ρ, k⟩
  | ⟨.val (.inj b _ _ v), ρ, .exprFrame (.case _ x₁ e₁ x₂ e₂) :: k⟩ =>
    some ⟨.expr (if b then e₁ else e₂), ρ.extend (if b then x₁ else x₂) v, .popEnv :: k⟩
  | ⟨.val v, ρ, .exprFrame (.constr P _) :: k⟩ =>
    some ⟨.val (.constr P v), ρ, k⟩
  | ⟨.val (.constr _ v), ρ, .exprFrame (.destr _ _) :: k⟩ =>
    some ⟨.val v, ρ, k⟩
  | _ => none

/-- Totalized single CEK step, acting as the identity on final states (`ms.tex:2122-2126`). -/
@[expose] def cekStepTotal (s : CekState) : CekState :=
  (cekStep s).getD s

/-- Iterate `cekStepTotal` `n` times from state `s`. -/
@[expose] def cekRun : ℕ → CekState → CekState
  | 0, s => s
  | n + 1, s => cekRun n (cekStepTotal s)

/-- Zero steps of `cekRun` leave the state unchanged. -/
@[simp] theorem cekRun_zero (s : CekState) : cekRun 0 s = s := rfl

/-- Unfolding one step of `cekRun`. -/
@[simp] theorem cekRun_succ (n : ℕ) (s : CekState) :
    cekRun (n + 1) s = cekRun n (cekStepTotal s) := rfl

/-- Composition of CEK runs. -/
theorem cekRun_add (m n : ℕ) (s : CekState) :
    cekRun (m + n) s = cekRun n (cekRun m s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, cekRun_succ, cekRun_succ, ih]

/-- Final value states `(val v, ρ, [])` are fixed points of `cekStepTotal` and `cekRun`. -/
@[simp] theorem cekStepTotal_final (v : ValTree) (ρ : ValEnv) :
    cekStepTotal ⟨.val v, ρ, []⟩ = ⟨.val v, ρ, []⟩ := rfl

/-- Final states are fixed points of `cekRun`. -/
@[simp] theorem cekRun_final (n : ℕ) (v : ValTree) (ρ : ValEnv) :
    cekRun n ⟨.val v, ρ, []⟩ = ⟨.val v, ρ, []⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cekRun_succ, ih]

/-- A single CEK step increases the environment stack length by at most 1. -/
theorem cekStepTotal_env_length_le (s : CekState) :
    (cekStepTotal s).env.length ≤ s.env.length + 1 := by
  rcases s with ⟨ctrl, ρ, k⟩
  cases ctrl with
  | expr e =>
    cases e with
    | var x =>
      cases hlu : ρ.lookup x <;> simp [cekStepTotal, cekStep, hlu]
    | app f e₁ =>
      cases f <;> simp [cekStepTotal, cekStep]
    | fold P γ f e₁ =>
      cases f <;> simp [cekStepTotal, cekStep]
    | _ => simp [cekStepTotal, cekStep]
  | val v =>
    cases k with
    | nil => simp [cekStepTotal, cekStep]
    | cons fr rest =>
      cases fr with
      | popEnv =>
        cases ρ with
        | nil => simp [cekStepTotal, cekStep]
        | cons _ _ => simp [cekStepTotal, cekStep]; omega
      | pair₂ v₁ => simp [cekStepTotal, cekStep]
      | exprFrame e =>
        cases e with
        | app f e₁ => cases f <;> simp [cekStepTotal, cekStep, ValEnv.extend_eq_cons]
        | pair _ _ => simp [cekStepTotal, cekStep]
        | proj _ _ => cases v <;> simp [cekStepTotal, cekStep]
        | inj _ _ _ _ => simp [cekStepTotal, cekStep]
        | case _ _ _ _ _ => cases v <;> simp [cekStepTotal, cekStep, ValEnv.extend_eq_cons]
        | constr _ _ => simp [cekStepTotal, cekStep]
        | destr _ _ => cases v <;> simp [cekStepTotal, cekStep]
        | _ => simp [cekStepTotal, cekStep]

/-- Environment stack depth after `t` CEK steps is at most `s.env.length + t`. -/
theorem cekRun_env_length_le (t : ℕ) (s : CekState) :
    (cekRun t s).env.length ≤ s.env.length + t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [cekRun_succ]
    have h1 := cekStepTotal_env_length_le s
    have h2 := ih (cekStepTotal s)
    omega

/-! ### Finite Static Closures: Expressions, Variables, and Ground Types -/

/-- All immediate and nested subexpressions of `e` (without expanding `fold`s). -/
@[expose] def exprSub : Expr → List Expr
  | .var x => [.var x]
  | .lam z b => .lam z b :: exprSub b
  | .app e₀ e₁ => .app e₀ e₁ :: (exprSub e₀ ++ exprSub e₁)
  | .unit => [.unit]
  | .pair e₁ e₂ => .pair e₁ e₂ :: (exprSub e₁ ++ exprSub e₂)
  | .proj b e => .proj b e :: exprSub e
  | .inj b t₁ t₂ e => .inj b t₁ t₂ e :: exprSub e
  | .case e₀ x₁ e₁ x₂ e₂ =>
    .case e₀ x₁ e₁ x₂ e₂ :: (exprSub e₀ ++ exprSub e₁ ++ exprSub e₂)
  | .constr P e => .constr P e :: exprSub e
  | .destr P e => .destr P e :: exprSub e
  | .constrS P e => .constrS P e :: exprSub e
  | .destrS P e => .destrS P e :: exprSub e
  | .toSafe e => .toSafe e :: exprSub e
  | .toNorm e => .toNorm e :: exprSub e
  | .prim op e => .prim op e :: exprSub e
  | .fold P γ e₀ e₁ => .fold P γ e₀ e₁ :: (exprSub e₀ ++ exprSub e₁)

/-- Every expression belongs to its own `exprSub`. -/
theorem mem_exprSub_self (e : Expr) : e ∈ exprSub e := by
  cases e <;> simp [exprSub]

/-- Transitivity of `exprSub`. -/
theorem exprSub_subset_of_mem {e₁ e₂ : Expr} (h : e₁ ∈ exprSub e₂) :
    ∀ x ∈ exprSub e₁, x ∈ exprSub e₂ := by
  induction e₂ with
  | var _ | unit =>
    simp only [exprSub, List.mem_singleton] at h; subst h; exact fun _ hx ↦ hx
  | lam _ b ih | proj _ b ih | inj _ _ _ b ih | constr _ b ih | destr _ b ih
  | constrS _ b ih | destrS _ b ih | toSafe b ih | toNorm b ih | prim _ b ih =>
    simp only [exprSub, List.mem_cons] at h
    rcases h with rfl | hb
    · exact fun _ hx ↦ hx
    · exact fun x hx ↦ List.mem_cons_of_mem _ (ih hb x hx)
  | app a b iha ihb | pair a b iha ihb | fold _ _ a b iha ihb =>
    simp only [exprSub, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ha | hb
    · exact fun _ hx ↦ hx
    · exact fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (iha ha x hx))
    · exact fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hb x hx))
  | case a _ b _ c iha ihb ihc =>
    simp only [exprSub, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (ha | hb) | hc
    · exact fun _ hx ↦ hx
    · exact fun x hx ↦ List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ (iha ha x hx)))
    · exact fun x hx ↦ List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_right _ (ihb hb x hx)))
    · exact fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (ihc hc x hx))

/-- The list of binder variables generated at `.id` leaves by `liftPTyped F Q γ step base`. -/
@[expose] def liftIdVars : PolyF → ℕ → List ℕ
  | .id, base => [base]
  | .const _, _ => []
  | .prod P₁ P₂, base => liftIdVars P₁ (base + 1) ++ liftIdVars P₂ (base + 1 + P₁.binderSpan)
  | .sum P₁ P₂, base => liftIdVars P₁ (base + 3) ++ liftIdVars P₂ (base + 3 + P₁.binderSpan)

/-- Every `fold` subexpression inside `liftPTyped F Q γ (.lam z body) base` either lies inside
`body` or is `.fold Q γ (.lam z body) (.var x)` for some `x ∈ liftIdVars F base`. -/
theorem fold_mem_exprSub_liftPTyped :
    ∀ (F : PolyF) {Q : PolyF} {γ : NormTy} {z : ℕ} {body : Expr} {base : ℕ}
      {P' : PolyF} {γ' : NormTy} {f' e' : Expr},
      Expr.fold P' γ' f' e' ∈ exprSub (liftPTyped F Q γ (.lam z body) base) →
      Expr.fold P' γ' f' e' ∈ exprSub body ∨
      (P' = Q ∧ γ' = γ ∧ f' = .lam z body ∧ ∃ x ∈ liftIdVars F base, e' = .var x)
  | .id, Q, γ, z, body, base, P', γ', f', e', h => by
    simp only [liftPTyped, exprSub, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2 | (h3 | h4) | h5
    · cases h1
    · injection h2 with hP hγ hf he
      exact Or.inr ⟨hP, hγ, hf, base, by simp [liftIdVars], he⟩
    · cases h3
    · exact Or.inl h4
    · cases h5
  | .const _, _, _, _, _, _, _, _, _, _, h => by
    simp [liftPTyped, exprSub] at h
  | .prod P₁ P₂, Q, γ, z, body, base, P', γ', f', e', h => by
    simp only [liftPTyped, exprSub, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2 | (h3 | h4 | h5 | h6) | (h7 | h8 | h9 | h10)
    · cases h1
    · cases h2
    · cases h3
    · rcases fold_mem_exprSub_liftPTyped P₁ h4 with hb | ⟨rfl, rfl, rfl, x, hx, rfl⟩
      · exact Or.inl hb
      · exact Or.inr ⟨rfl, rfl, rfl, x, List.mem_append_left _ hx, rfl⟩
    · cases h5
    · cases h6
    · cases h7
    · rcases fold_mem_exprSub_liftPTyped P₂ h8 with hb | ⟨rfl, rfl, rfl, x, hx, rfl⟩
      · exact Or.inl hb
      · exact Or.inr ⟨rfl, rfl, rfl, x, List.mem_append_right _ hx, rfl⟩
    · cases h9
    · cases h10
  | .sum P₁ P₂, Q, γ, z, body, base, P', γ', f', e', h => by
    simp only [liftPTyped, exprSub, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h1 | h2 | (h3 | h4 | h5 | h6 | h7) | (h8 | h9 | h10 | h11)
    · cases h1
    · cases h2
    · cases h3
    · cases h4
    · cases h5
    · rcases fold_mem_exprSub_liftPTyped P₁ h6 with hb | ⟨rfl, rfl, rfl, x, hx, rfl⟩
      · exact Or.inl hb
      · exact Or.inr ⟨rfl, rfl, rfl, x, List.mem_append_left _ hx, rfl⟩
    · cases h7
    · cases h8
    · cases h9
    · rcases fold_mem_exprSub_liftPTyped P₂ h10 with hb | ⟨rfl, rfl, rfl, x, hx, rfl⟩
      · exact Or.inl hb
      · exact Or.inr ⟨rfl, rfl, rfl, x, List.mem_append_right _ hx, rfl⟩
    · cases h11

/-- Finite static closure of an `S₁⁻` expression under all CEK subexpressions and R10 `fold`
expansions. -/
@[expose] def exprClosure : Expr → List Expr
  | .var x => [.var x]
  | .lam z b => .lam z b :: exprClosure b
  | .app e₀ e₁ => .app e₀ e₁ :: (exprClosure e₀ ++ exprClosure e₁)
  | .unit => [.unit]
  | .pair e₁ e₂ => .pair e₁ e₂ :: (exprClosure e₁ ++ exprClosure e₂)
  | .proj b e => .proj b e :: exprClosure e
  | .inj b t₁ t₂ e => .inj b t₁ t₂ e :: exprClosure e
  | .case e₀ x₁ e₁ x₂ e₂ =>
    .case e₀ x₁ e₁ x₂ e₂ :: (exprClosure e₀ ++ exprClosure e₁ ++ exprClosure e₂)
  | .constr P e => .constr P e :: exprClosure e
  | .destr P e => .destr P e :: exprClosure e
  | .fold P γ (.lam z body) e₁ =>
    let base := (Expr.lam z body).varBound
    .fold P γ (.lam z body) e₁ ::
      (exprClosure body ++ exprClosure e₁ ++
        exprSub (expandFold P γ z body e₁) ++
        (liftIdVars P base).flatMap fun x ↦ exprSub (expandFold P γ z body (.var x)))
  | e => [e]

/-- Every expression belongs to its own `exprClosure`. -/
theorem mem_exprClosure_self (e : Expr) : e ∈ exprClosure e := by
  cases e with
  | fold P γ f e₁ => cases f <;> simp [exprClosure]
  | _ => simp [exprClosure]

/-- Predicate that a finite list `L : List Expr` is closed under all CEK subexpression steps and
R10 `fold` expansions. -/
@[expose] def ExprTableClosed (L : List Expr) : Prop :=
  (∀ z b e₁, Expr.app (.lam z b) e₁ ∈ L → b ∈ L ∧ e₁ ∈ L) ∧
  (∀ e₁ e₂, Expr.pair e₁ e₂ ∈ L → e₁ ∈ L ∧ e₂ ∈ L) ∧
  (∀ b e, Expr.proj b e ∈ L → e ∈ L) ∧
  (∀ b t₁ t₂ e, Expr.inj b t₁ t₂ e ∈ L → e ∈ L) ∧
  (∀ e₀ x₁ e₁ x₂ e₂, Expr.case e₀ x₁ e₁ x₂ e₂ ∈ L → e₀ ∈ L ∧ e₁ ∈ L ∧ e₂ ∈ L) ∧
  (∀ P e, Expr.constr P e ∈ L → e ∈ L) ∧
  (∀ P e, Expr.destr P e ∈ L → e ∈ L) ∧
  (∀ P γ z b e₁, Expr.fold P γ (.lam z b) e₁ ∈ L → expandFold P γ z b e₁ ∈ L)

/-- Every `exprSub e` is closed under immediate subexpressions. -/
private theorem exprSub_sub_closed (e : Expr) :
    (∀ z b e₁, Expr.app (.lam z b) e₁ ∈ exprSub e → b ∈ exprSub e ∧ e₁ ∈ exprSub e) ∧
    (∀ e₁ e₂, Expr.pair e₁ e₂ ∈ exprSub e → e₁ ∈ exprSub e ∧ e₂ ∈ exprSub e) ∧
    (∀ b e', Expr.proj b e' ∈ exprSub e → e' ∈ exprSub e) ∧
    (∀ b t₁ t₂ e', Expr.inj b t₁ t₂ e' ∈ exprSub e → e' ∈ exprSub e) ∧
    (∀ e₀ x₁ e₁ x₂ e₂, Expr.case e₀ x₁ e₁ x₂ e₂ ∈ exprSub e →
      e₀ ∈ exprSub e ∧ e₁ ∈ exprSub e ∧ e₂ ∈ exprSub e) ∧
    (∀ P e', Expr.constr P e' ∈ exprSub e → e' ∈ exprSub e) ∧
    (∀ P e', Expr.destr P e' ∈ exprSub e → e' ∈ exprSub e) :=
  ⟨fun z b e₁ h ↦ ⟨exprSub_subset_of_mem h b (by simp [exprSub, mem_exprSub_self]),
      exprSub_subset_of_mem h e₁ (by simp [exprSub, mem_exprSub_self])⟩,
   fun e₁ e₂ h ↦ ⟨exprSub_subset_of_mem h e₁ (by simp [exprSub, mem_exprSub_self]),
      exprSub_subset_of_mem h e₂ (by simp [exprSub, mem_exprSub_self])⟩,
   fun b e' h ↦ exprSub_subset_of_mem h e' (by simp [exprSub, mem_exprSub_self]),
   fun b t₁ t₂ e' h ↦ exprSub_subset_of_mem h e' (by simp [exprSub, mem_exprSub_self]),
   fun e₀ x₁ e₁ x₂ e₂ h ↦
      ⟨exprSub_subset_of_mem h e₀ (by simp [exprSub, mem_exprSub_self]),
       exprSub_subset_of_mem h e₁ (by simp [exprSub, mem_exprSub_self]),
       exprSub_subset_of_mem h e₂ (by simp [exprSub, mem_exprSub_self])⟩,
   fun P e' h ↦ exprSub_subset_of_mem h e' (by simp [exprSub, mem_exprSub_self]),
   fun P e' h ↦ exprSub_subset_of_mem h e' (by simp [exprSub, mem_exprSub_self])⟩

/-- Helper: `L₁ ++ L₂` is `ExprTableClosed` when both `L₁` and `L₂` are. -/
private theorem exprTableClosed_append {L₁ L₂ : List Expr}
    (h₁ : ExprTableClosed L₁) (h₂ : ExprTableClosed L₂) :
    ExprTableClosed (L₁ ++ L₂) := by
  refine ⟨fun z b e₁ h ↦ ?_, fun e₁ e₂ h ↦ ?_, fun b e h ↦ ?_, fun b t₁ t₂ e h ↦ ?_,
    fun e₀ x₁ e₁ x₂ e₂ h ↦ ?_, fun P e h ↦ ?_, fun P e h ↦ ?_, fun P γ z b e₁ h ↦ ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact ⟨List.mem_append_left _ (h₁.1 _ _ _ h).1, List.mem_append_left _ (h₁.1 _ _ _ h).2⟩
    · exact ⟨List.mem_append_right _ (h₂.1 _ _ _ h).1, List.mem_append_right _ (h₂.1 _ _ _ h).2⟩
  · rcases List.mem_append.mp h with h | h
    · exact ⟨List.mem_append_left _ (h₁.2.1 _ _ h).1, List.mem_append_left _ (h₁.2.1 _ _ h).2⟩
    · exact ⟨List.mem_append_right _ (h₂.2.1 _ _ h).1, List.mem_append_right _ (h₂.2.1 _ _ h).2⟩
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (h₁.2.2.1 _ _ h)
    · exact List.mem_append_right _ (h₂.2.2.1 _ _ h)
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (h₁.2.2.2.1 _ _ _ _ h)
    · exact List.mem_append_right _ (h₂.2.2.2.1 _ _ _ _ h)
  · rcases List.mem_append.mp h with h | h
    · exact ⟨List.mem_append_left _ (h₁.2.2.2.2.1 _ _ _ _ _ h).1,
        List.mem_append_left _ (h₁.2.2.2.2.1 _ _ _ _ _ h).2.1,
        List.mem_append_left _ (h₁.2.2.2.2.1 _ _ _ _ _ h).2.2⟩
    · exact ⟨List.mem_append_right _ (h₂.2.2.2.2.1 _ _ _ _ _ h).1,
        List.mem_append_right _ (h₂.2.2.2.2.1 _ _ _ _ _ h).2.1,
        List.mem_append_right _ (h₂.2.2.2.2.1 _ _ _ _ _ h).2.2⟩
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (h₁.2.2.2.2.2.1 _ _ h)
    · exact List.mem_append_right _ (h₂.2.2.2.2.2.1 _ _ h)
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (h₁.2.2.2.2.2.2.1 _ _ h)
    · exact List.mem_append_right _ (h₂.2.2.2.2.2.2.1 _ _ h)
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (h₁.2.2.2.2.2.2.2 _ _ _ _ _ h)
    · exact List.mem_append_right _ (h₂.2.2.2.2.2.2.2 _ _ _ _ _ h)

/-- Helper: every `S₁⁻`-well-typed expression uses only `S₁⁻` syntactic constructs (so `exprClosure`
reaches every subexpression). -/
@[expose] def Expr.isS1 : Expr → Bool
  | .var _ | .unit => true
  | .lam _ b | .proj _ b | .inj _ _ _ b | .constr _ b | .destr _ b => b.isS1
  | .app e₀ e₁ | .pair e₀ e₁ => e₀.isS1 && e₁.isS1
  | .case e₀ _ e₁ _ e₂ => e₀.isS1 && e₁.isS1 && e₂.isS1
  | .fold _ _ (.lam _ b) e₁ => b.isS1 && e₁.isS1
  | _ => false

/-- Every `S₁⁻`-well-typed expression satisfies `e.isS1 = true`. -/
theorem HasTypeS1.isS1 {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}
    (ht : HasTypeS1 Γ e τ) : e.isS1 = true := by
  induction ht with
  | var _ _ | unit => rfl
  | lam _ _ ih | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih => exact ih
  | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ => simp [Expr.isS1, ih₀, ih₁]
  | case _ _ _ ih₀ ih₁ ih₂ => simp [Expr.isS1, ih₀, ih₁, ih₂]
  | fold _ _ _ ih₀ ih₁ => simpa [Expr.isS1] using ⟨ih₀, ih₁⟩

/-- `exprSub e` is a subset of `exprClosure e` for every `S₁⁻` expression `e`. -/
theorem exprSub_subset_exprClosure_of_isS1 : ∀ {e : Expr},
    e.isS1 = true → ∀ x ∈ exprSub e, x ∈ exprClosure e
  | .var _, _, x, hx => hx
  | .unit, _, x, hx => hx
  | .lam _ b, h, x, hx => by
    have hb' : b.isS1 = true := h
    simp only [exprSub, List.mem_cons] at hx
    rcases hx with rfl | hb
    · exact mem_exprClosure_self _
    · exact List.mem_cons_of_mem _ (exprSub_subset_exprClosure_of_isS1 hb' x hb)
  | .app _ _, h, x, hx => by
    simp only [Expr.isS1, Bool.and_eq_true] at h
    simp only [exprSub, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h0 | h1
    · exact mem_exprClosure_self _
    · exact List.mem_cons_of_mem _ (List.mem_append_left _
        (exprSub_subset_exprClosure_of_isS1 h.1 x h0))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _
        (exprSub_subset_exprClosure_of_isS1 h.2 x h1))
  | .pair _ _, h, x, hx => by
    simp only [Expr.isS1, Bool.and_eq_true] at h
    simp only [exprSub, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | h0 | h1
    · exact mem_exprClosure_self _
    · exact List.mem_cons_of_mem _ (List.mem_append_left _
        (exprSub_subset_exprClosure_of_isS1 h.1 x h0))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _
        (exprSub_subset_exprClosure_of_isS1 h.2 x h1))
  | .proj _ b, h, x, hx | .inj _ _ _ b, h, x, hx | .constr _ b, h, x, hx
  | .destr _ b, h, x, hx => by
    have hb' : b.isS1 = true := h
    simp only [exprSub, List.mem_cons] at hx
    rcases hx with rfl | hb
    · exact mem_exprClosure_self _
    · exact List.mem_cons_of_mem _ (exprSub_subset_exprClosure_of_isS1 hb' x hb)
  | .case _ _ _ _ _, h, x, hx => by
    simp only [Expr.isS1, Bool.and_eq_true] at h
    simp only [exprSub, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | (h0 | h1) | h2
    · exact mem_exprClosure_self _
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (exprSub_subset_exprClosure_of_isS1 h.1.1 x h0)))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (exprSub_subset_exprClosure_of_isS1 h.1.2 x h1)))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _
        (exprSub_subset_exprClosure_of_isS1 h.2 x h2))
  | .fold P γ f e₁, h, x, hx => by
    cases f with
    | lam z body =>
      simp only [Expr.isS1, Bool.and_eq_true] at h
      simp only [exprSub, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | (rfl | hb) | h1
      · exact mem_exprClosure_self _
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (by simp [expandFold, exprSub])))
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (exprSub_subset_exprClosure_of_isS1 h.1 x hb))))
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (exprSub_subset_exprClosure_of_isS1 h.2 x h1))))
    | _ => simp [Expr.isS1] at h
  | .constrS _ _, h, _, _ | .destrS _ _, h, _, _ | .toSafe _, h, _, _ | .toNorm _, h, _, _
  | .prim _ _, h, _, _ => by simp [Expr.isS1] at h

/-- `exprClosure e` is statically closed under every CEK rule R1–R10 whenever `e.isS1 = true`. -/
theorem exprClosure_closed : ∀ {e : Expr}, e.isS1 = true → ExprTableClosed (exprClosure e)
  | .var _, _ => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [exprClosure]
  | .unit, _ => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [exprClosure]
  | .lam z b, h => by
    have ih := exprClosure_closed (e := b) h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z' b' e₁ hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro e₁ e₂ hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b' e' hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b' t₁ t₂ e' hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro e₀ x₁ e₁ x₂ e₂ hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P e' hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P e' hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P γ z' b' e₁ hm
      rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .app e₀ e₁, h => by
    simp only [Expr.isS1, Bool.and_eq_true] at h
    have ih := exprTableClosed_append (exprClosure_closed h.1) (exprClosure_closed h.2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b e' hm
      rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with hlam he'
        subst hlam; subst he'
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _
            (by simp [exprClosure, mem_exprClosure_self])),
          List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exprClosure_self _))⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b t₁ t₂ e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁ b x₂ c hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P γ z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .pair e₁ e₂, h => by
    simp only [Expr.isS1, Bool.and_eq_true] at h
    have ih := exprTableClosed_append (exprClosure_closed h.1) (exprClosure_closed h.2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b hm; rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with ha hb; subst ha; subst hb
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (mem_exprClosure_self _)),
          List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exprClosure_self _))⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b t₁ t₂ e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁ b x₂ c hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P γ z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .proj b e, h => by
    have ih := exprClosure_closed (e := e) h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with _ he'; subst he'
        exact List.mem_cons_of_mem _ (mem_exprClosure_self _)
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b' t₁ t₂ e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁ b' x₂ c hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P γ z b' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .inj b t₁ t₂ e, h => by
    have ih := exprClosure_closed (e := e) h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b' t₁' t₂' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with _ _ _ he'; subst he'
        exact List.mem_cons_of_mem _ (mem_exprClosure_self _)
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁ b' x₂ c hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P γ z b' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .case e₀ x₁ e₁ x₂ e₂, h => by
    simp only [Expr.isS1, Bool.and_eq_true] at h
    have ih := exprTableClosed_append
      (exprTableClosed_append (exprClosure_closed h.1.1) (exprClosure_closed h.1.2))
      (exprClosure_closed h.2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b t₁ t₂ e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁' b x₂' c hm; rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with ha _ hb _ hc; subst ha; subst hb; subst hc
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_left _ (mem_exprClosure_self _))),
          List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_append_right _ (mem_exprClosure_self _))),
          List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exprClosure_self _))⟩
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P γ z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .constr P e, h => by
    have ih := exprClosure_closed (e := e) h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b t₁ t₂ e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁ b x₂ c hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with _ he'; subst he'
        exact List.mem_cons_of_mem _ (mem_exprClosure_self _)
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P' γ z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .destr P e, h => by
    have ih := exprClosure_closed (e := e) h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.1 _ _ _ h0).1, List.mem_cons_of_mem _ (ih.1 _ _ _ h0).2⟩
    · intro a b hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.1 _ _ h0).1, List.mem_cons_of_mem _ (ih.2.1 _ _ h0).2⟩
    · intro b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.1 _ _ h0)
    · intro b t₁ t₂ e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.1 _ _ _ _ h0)
    · intro a x₁ b x₂ c hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact ⟨List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.1,
          List.mem_cons_of_mem _ (ih.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
    · intro P' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.1 _ _ h0)
    · intro P' e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · injection h0 with _ he'; subst he'
        exact List.mem_cons_of_mem _ (mem_exprClosure_self _)
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.1 _ _ h0)
    · intro P' γ z b e' hm; rcases List.mem_cons.mp hm with h0 | h0
      · cases h0
      · exact List.mem_cons_of_mem _ (ih.2.2.2.2.2.2.2 _ _ _ _ _ h0)
  | .fold P γ f e₁, h => by
    cases f with
    | lam z body =>
      simp only [Expr.isS1, Bool.and_eq_true] at h
      have ihb := exprClosure_closed h.1
      have ihe₁ := exprClosure_closed h.2
      have hmain := exprSub_sub_closed (expandFold P γ z body e₁)
      have hvar_sub : ∀ x ∈ liftIdVars P (Expr.lam z body).varBound,
          ∀ u ∈ exprSub (expandFold P γ z body (.var x)),
            u ∈ exprClosure (.fold P γ (.lam z body) e₁) := by
        intro x hx u hu
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨x, hx, hu⟩))
      have hfold_exp : ∀ {P' γ' z' b' a'},
          Expr.fold P' γ' (.lam z' b') a' ∈ exprSub (expandFold P γ z body e₁) →
          expandFold P' γ' z' b' a' ∈ exprClosure (.fold P γ (.lam z body) e₁) := by
        intro P' γ' z' b' a' hm
        simp only [expandFold, exprSub, List.mem_cons, List.mem_append] at hm
        rcases hm with h0 | (h1 | hb) | (h2 | hl | h3 | he1)
        · cases h0
        · cases h1
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _
              (ihb.2.2.2.2.2.2.2 _ _ _ _ _ (exprSub_subset_exprClosure_of_isS1 h.1 _ hb)))))
        · cases h2
        · rcases fold_mem_exprSub_liftPTyped P hl with hb | ⟨rfl, rfl, hlam, x, hx, rfl⟩
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _
                (ihb.2.2.2.2.2.2.2 _ _ _ _ _ (exprSub_subset_exprClosure_of_isS1 h.1 _ hb)))))
          · injection hlam with hz hb; subst hz; subst hb
            exact hvar_sub x hx _ (mem_exprSub_self _)
        · cases h3
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _
              (ihe₁.2.2.2.2.2.2.2 _ _ _ _ _ (exprSub_subset_exprClosure_of_isS1 h.2 _ he1)))))
      have hfold_var : ∀ {x} (_ : x ∈ liftIdVars P (Expr.lam z body).varBound)
          {P' γ' z' b' a'},
          Expr.fold P' γ' (.lam z' b') a' ∈ exprSub (expandFold P γ z body (.var x)) →
          expandFold P' γ' z' b' a' ∈ exprClosure (.fold P γ (.lam z body) e₁) := by
        intro x _ P' γ' z' b' a' hm
        simp only [expandFold, exprSub, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hm
        rcases hm with h0 | (h1 | hb) | (h2 | hl | h3 | h4)
        · cases h0
        · cases h1
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _
              (ihb.2.2.2.2.2.2.2 _ _ _ _ _ (exprSub_subset_exprClosure_of_isS1 h.1 _ hb)))))
        · cases h2
        · rcases fold_mem_exprSub_liftPTyped P hl with hb | ⟨rfl, rfl, hlam, y, hy, rfl⟩
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _
                (ihb.2.2.2.2.2.2.2 _ _ _ _ _ (exprSub_subset_exprClosure_of_isS1 h.1 _ hb)))))
          · injection hlam with hz hb; subst hz; subst hb
            exact hvar_sub y hy _ (mem_exprSub_self _)
        · cases h3
        · cases h4
      have hsub_all : ∀ u ∈ exprClosure (.fold P γ (.lam z body) e₁),
          u = .fold P γ (.lam z body) e₁ ∨
          u ∈ exprClosure body ∨ u ∈ exprClosure e₁ ∨
          u ∈ exprSub (expandFold P γ z body e₁) ∨
          ∃ x ∈ liftIdVars P (Expr.lam z body).varBound,
            u ∈ exprSub (expandFold P γ z body (.var x)) := by
        intro u hu
        simp only [exprClosure, List.mem_cons, List.mem_append, List.mem_flatMap] at hu
        rcases hu with rfl | ((hb | he1) | hexp) | hflat
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (Or.inl he1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hexp)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hflat)))
      have lift_b : ∀ u ∈ exprClosure body, u ∈ exprClosure (.fold P γ (.lam z body) e₁) :=
        fun _ h' ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ h')))
      have lift_e1 : ∀ u ∈ exprClosure e₁, u ∈ exprClosure (.fold P γ (.lam z body) e₁) :=
        fun _ h' ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ h')))
      have lift_exp : ∀ u ∈ exprSub (expandFold P γ z body e₁),
          u ∈ exprClosure (.fold P γ (.lam z body) e₁) :=
        fun _ h' ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ h'))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z' b' a' hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact ⟨lift_b _ (ihb.1 _ _ _ h0).1, lift_b _ (ihb.1 _ _ _ h0).2⟩
        · exact ⟨lift_e1 _ (ihe₁.1 _ _ _ h0).1, lift_e1 _ (ihe₁.1 _ _ _ h0).2⟩
        · exact ⟨lift_exp _ (hmain.1 _ _ _ h0).1, lift_exp _ (hmain.1 _ _ _ h0).2⟩
        · have hv := exprSub_sub_closed (expandFold P γ z body (.var x))
          exact ⟨hvar_sub x hx _ (hv.1 _ _ _ h0).1, hvar_sub x hx _ (hv.1 _ _ _ h0).2⟩
      · intro a b hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact ⟨lift_b _ (ihb.2.1 _ _ h0).1, lift_b _ (ihb.2.1 _ _ h0).2⟩
        · exact ⟨lift_e1 _ (ihe₁.2.1 _ _ h0).1, lift_e1 _ (ihe₁.2.1 _ _ h0).2⟩
        · exact ⟨lift_exp _ (hmain.2.1 _ _ h0).1, lift_exp _ (hmain.2.1 _ _ h0).2⟩
        · have hv := exprSub_sub_closed (expandFold P γ z body (.var x))
          exact ⟨hvar_sub x hx _ (hv.2.1 _ _ h0).1, hvar_sub x hx _ (hv.2.1 _ _ h0).2⟩
      · intro b' a hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact lift_b _ (ihb.2.2.1 _ _ h0)
        · exact lift_e1 _ (ihe₁.2.2.1 _ _ h0)
        · exact lift_exp _ (hmain.2.2.1 _ _ h0)
        · exact hvar_sub x hx _ ((exprSub_sub_closed _).2.2.1 _ _ h0)
      · intro b' t₁ t₂ a hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact lift_b _ (ihb.2.2.2.1 _ _ _ _ h0)
        · exact lift_e1 _ (ihe₁.2.2.2.1 _ _ _ _ h0)
        · exact lift_exp _ (hmain.2.2.2.1 _ _ _ _ h0)
        · exact hvar_sub x hx _ ((exprSub_sub_closed _).2.2.2.1 _ _ _ _ h0)
      · intro a x₁ b x₂ c hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact ⟨lift_b _ (ihb.2.2.2.2.1 _ _ _ _ _ h0).1,
            lift_b _ (ihb.2.2.2.2.1 _ _ _ _ _ h0).2.1, lift_b _ (ihb.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
        · exact ⟨lift_e1 _ (ihe₁.2.2.2.2.1 _ _ _ _ _ h0).1,
            lift_e1 _ (ihe₁.2.2.2.2.1 _ _ _ _ _ h0).2.1,
            lift_e1 _ (ihe₁.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
        · exact ⟨lift_exp _ (hmain.2.2.2.2.1 _ _ _ _ _ h0).1,
            lift_exp _ (hmain.2.2.2.2.1 _ _ _ _ _ h0).2.1,
            lift_exp _ (hmain.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
        · have hv := exprSub_sub_closed (expandFold P γ z body (.var x))
          exact ⟨hvar_sub x hx _ (hv.2.2.2.2.1 _ _ _ _ _ h0).1,
            hvar_sub x hx _ (hv.2.2.2.2.1 _ _ _ _ _ h0).2.1,
            hvar_sub x hx _ (hv.2.2.2.2.1 _ _ _ _ _ h0).2.2⟩
      · intro P' a hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact lift_b _ (ihb.2.2.2.2.2.1 _ _ h0)
        · exact lift_e1 _ (ihe₁.2.2.2.2.2.1 _ _ h0)
        · exact lift_exp _ (hmain.2.2.2.2.2.1 _ _ h0)
        · exact hvar_sub x hx _ ((exprSub_sub_closed _).2.2.2.2.2.1 _ _ h0)
      · intro P' a hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · cases h0
        · exact lift_b _ (ihb.2.2.2.2.2.2.1 _ _ h0)
        · exact lift_e1 _ (ihe₁.2.2.2.2.2.2.1 _ _ h0)
        · exact lift_exp _ (hmain.2.2.2.2.2.2 _ _ h0)
        · exact hvar_sub x hx _ ((exprSub_sub_closed _).2.2.2.2.2.2 _ _ h0)
      · intro P' γ' z' b' a' hm
        rcases hsub_all _ hm with h0 | h0 | h0 | h0 | ⟨x, hx, h0⟩
        · injection h0 with hP hγ hlam ha
          injection hlam with hz hb
          subst hP; subst hγ; subst hz; subst hb; subst ha
          exact lift_exp _ (mem_exprSub_self _)
        · exact lift_b _ (ihb.2.2.2.2.2.2.2 _ _ _ _ _ h0)
        · exact lift_e1 _ (ihe₁.2.2.2.2.2.2.2 _ _ _ _ _ h0)
        · exact hfold_exp h0
        · exact hfold_var hx h0
    | _ => simp [Expr.isS1] at h
  | .constrS _ _, h | .destrS _ _, h | .toSafe _, h | .toNorm _, h | .prim _ _, h => by
    simp [Expr.isS1] at h

/-- All variable identifiers appearing (free or bound) in a single expression. -/
@[expose] def exprVars : Expr → List ℕ
  | .var x => [x]
  | .lam z b => z :: exprVars b
  | .app e₀ e₁ => exprVars e₀ ++ exprVars e₁
  | .unit => []
  | .pair e₁ e₂ => exprVars e₁ ++ exprVars e₂
  | .proj _ e => exprVars e
  | .inj _ _ _ e => exprVars e
  | .case e₀ x₁ e₁ x₂ e₂ => x₁ :: x₂ :: (exprVars e₀ ++ exprVars e₁ ++ exprVars e₂)
  | .constr _ e | .destr _ e | .constrS _ e | .destrS _ e | .toSafe e | .toNorm e | .prim _ e =>
    exprVars e
  | .fold _ _ e₀ e₁ => exprVars e₀ ++ exprVars e₁

/-- Finite variable table for an expression list `L` seeded with input variable `x₁`. -/
@[expose] def varClosure (x₁ : ℕ) (L : List Expr) : List ℕ :=
  x₁ :: L.flatMap exprVars

/-! ### Constructor Equations and Semantic API -/

/-- `cekStep` on `.var`. -/
@[simp] theorem cekStep_var (x : ℕ) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr (.var x), ρ, k⟩ = (ρ.lookup x).map fun v ↦ ⟨.val v, ρ, k⟩ := rfl
/-- `cekStep` on `.app (.lam z body) e₁`. -/
@[simp] theorem cekStep_app_lam (z : ℕ) (body e₁ : Expr) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr (.app (.lam z body) e₁), ρ, k⟩ =
      some ⟨.expr e₁, ρ, .exprFrame (.app (.lam z body) e₁) :: k⟩ := rfl
/-- `cekStep` on `.unit`. -/
@[simp] theorem cekStep_unit (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr .unit, ρ, k⟩ = some ⟨.val .unit, ρ, k⟩ := rfl
/-- `cekStep` on `.pair`. -/
@[simp] theorem cekStep_pair (e₁ e₂ : Expr) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr (.pair e₁ e₂), ρ, k⟩ =
      some ⟨.expr e₁, ρ, .exprFrame (.pair e₁ e₂) :: k⟩ := rfl
/-- `cekStep` on `.proj`. -/
@[simp] theorem cekStep_proj (b : Bool) (e : Expr) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr (.proj b e), ρ, k⟩ = some ⟨.expr e, ρ, .exprFrame (.proj b e) :: k⟩ := rfl
/-- `cekStep` on `.inj`. -/
@[simp] theorem cekStep_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) (ρ : ValEnv)
    (k : List CekFrame) :
    cekStep ⟨.expr (.inj b t₁ t₂ e), ρ, k⟩ =
      some ⟨.expr e, ρ, .exprFrame (.inj b t₁ t₂ e) :: k⟩ := rfl
/-- `cekStep` on `.case`. -/
@[simp] theorem cekStep_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) (ρ : ValEnv)
    (k : List CekFrame) :
    cekStep ⟨.expr (.case e₀ x₁ e₁ x₂ e₂), ρ, k⟩ =
      some ⟨.expr e₀, ρ, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k⟩ := rfl
/-- `cekStep` on `.constr`. -/
@[simp] theorem cekStep_constr (P : PolyF) (e : Expr) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr (.constr P e), ρ, k⟩ =
      some ⟨.expr e, ρ, .exprFrame (.constr P e) :: k⟩ := rfl
/-- `cekStep` on `.destr`. -/
@[simp] theorem cekStep_destr (P : PolyF) (e : Expr) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.expr (.destr P e), ρ, k⟩ =
      some ⟨.expr e, ρ, .exprFrame (.destr P e) :: k⟩ := rfl
/-- `cekStep` on `.fold`. -/
@[simp] theorem cekStep_fold (P : PolyF) (γ : NormTy) (z : ℕ) (body e : Expr) (ρ : ValEnv)
    (k : List CekFrame) :
    cekStep ⟨.expr (.fold P γ (.lam z body) e), ρ, k⟩ =
      some ⟨.expr (expandFold P γ z body e), ρ, k⟩ := rfl
/-- `cekStep` returning a value to an `.app` frame. -/
@[simp] theorem cekStep_val_app (v₁ : ValTree) (ρ : ValEnv) (z : ℕ) (body e₁ : Expr)
    (k : List CekFrame) :
    cekStep ⟨.val v₁, ρ, .exprFrame (.app (.lam z body) e₁) :: k⟩ =
      some ⟨.expr body, ρ.extend z v₁, .popEnv :: k⟩ := rfl
/-- `cekStep` returning a value to a `.popEnv` frame. -/
@[simp] theorem cekStep_val_popEnv (v : ValTree) (p : ℕ × ValTree) (ρ : ValEnv)
    (k : List CekFrame) :
    cekStep ⟨.val v, p :: ρ, .popEnv :: k⟩ = some ⟨.val v, ρ, k⟩ := rfl
/-- `cekStep` returning a value to a `.pair` frame. -/
@[simp] theorem cekStep_val_pair (v₁ : ValTree) (ρ : ValEnv) (e₁ e₂ : Expr) (k : List CekFrame) :
    cekStep ⟨.val v₁, ρ, .exprFrame (.pair e₁ e₂) :: k⟩ =
      some ⟨.expr e₂, ρ, .pair₂ v₁ :: k⟩ := rfl
/-- `cekStep` returning a value to a `.pair₂` frame. -/
@[simp] theorem cekStep_val_pair2 (v₂ v₁ : ValTree) (ρ : ValEnv) (k : List CekFrame) :
    cekStep ⟨.val v₂, ρ, .pair₂ v₁ :: k⟩ =
      some ⟨.val (.pair v₁.tyOf v₂.tyOf v₁ v₂), ρ, k⟩ := rfl
/-- `cekStep` returning a pair value to a `.proj` frame. -/
@[simp] theorem cekStep_val_proj (t₁ t₂ : NormTy) (v₁ v₂ : ValTree) (ρ : ValEnv) (b : Bool)
    (e : Expr) (k : List CekFrame) :
    cekStep ⟨.val (.pair t₁ t₂ v₁ v₂), ρ, .exprFrame (.proj b e) :: k⟩ =
      some ⟨.val (if b then v₁ else v₂), ρ, k⟩ := rfl
/-- `cekStep` returning a value to an `.inj` frame. -/
@[simp] theorem cekStep_val_inj (v : ValTree) (ρ : ValEnv) (b : Bool) (t₁ t₂ : NormTy) (e : Expr)
    (k : List CekFrame) :
    cekStep ⟨.val v, ρ, .exprFrame (.inj b t₁ t₂ e) :: k⟩ =
      some ⟨.val (.inj b t₁ t₂ v), ρ, k⟩ := rfl
/-- `cekStep` returning an injection value to a `.case` frame. -/
@[simp] theorem cekStep_val_case (b : Bool) (t₁ t₂ : NormTy) (v : ValTree) (ρ : ValEnv)
    (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) (k : List CekFrame) :
    cekStep ⟨.val (.inj b t₁ t₂ v), ρ, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k⟩ =
      some ⟨.expr (if b then e₁ else e₂), ρ.extend (if b then x₁ else x₂) v, .popEnv :: k⟩ := rfl
/-- `cekStep` returning a value to a `.constr` frame. -/
@[simp] theorem cekStep_val_constr (v : ValTree) (ρ : ValEnv) (P : PolyF) (e : Expr)
    (k : List CekFrame) :
    cekStep ⟨.val v, ρ, .exprFrame (.constr P e) :: k⟩ =
      some ⟨.val (.constr P v), ρ, k⟩ := rfl
/-- `cekStep` returning a constructor value to a `.destr` frame. -/
@[simp] theorem cekStep_val_destr (P Q : PolyF) (v : ValTree) (ρ : ValEnv) (e : Expr)
    (k : List CekFrame) :
    cekStep ⟨.val (.constr P v), ρ, .exprFrame (.destr Q e) :: k⟩ =
      some ⟨.val v, ρ, k⟩ := rfl
/-- `cekStep` on a final state. -/
@[simp] theorem cekStep_val_nil (v : ValTree) (ρ : ValEnv) :
    cekStep ⟨.val v, ρ, []⟩ = none := rfl
/-- Semantic equation for `cekStepTotal`. -/
theorem cekStepTotal_eq_getD (s : CekState) : cekStepTotal s = (cekStep s).getD s := rfl
/-- Semantic equation for `varClosure`. -/
theorem varClosure_eq (x₁ : ℕ) (L : List Expr) : varClosure x₁ L = x₁ :: L.flatMap exprVars := rfl

/-- `exprSub` on `.var`. -/
@[simp] theorem exprSub_var (x : ℕ) : exprSub (.var x) = [.var x] := rfl
/-- `exprSub` on `.unit`. -/
@[simp] theorem exprSub_unit : exprSub .unit = [.unit] := rfl
/-- `exprSub` on `.lam`. -/
@[simp] theorem exprSub_lam (x : ℕ) (body : Expr) :
    exprSub (.lam x body) = .lam x body :: exprSub body := rfl
/-- `exprSub` on `.app`. -/
@[simp] theorem exprSub_app (e₀ e₁ : Expr) :
    exprSub (.app e₀ e₁) = .app e₀ e₁ :: (exprSub e₀ ++ exprSub e₁) := rfl
/-- `exprSub` on `.pair`. -/
@[simp] theorem exprSub_pair (e₁ e₂ : Expr) :
    exprSub (.pair e₁ e₂) = .pair e₁ e₂ :: (exprSub e₁ ++ exprSub e₂) := rfl
/-- `exprSub` on `.proj`. -/
@[simp] theorem exprSub_proj (b : Bool) (e : Expr) :
    exprSub (.proj b e) = .proj b e :: exprSub e := rfl
/-- `exprSub` on `.inj`. -/
@[simp] theorem exprSub_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) :
    exprSub (.inj b t₁ t₂ e) = .inj b t₁ t₂ e :: exprSub e := rfl
/-- `exprSub` on `.case`. -/
@[simp] theorem exprSub_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) :
    exprSub (.case e₀ x₁ e₁ x₂ e₂) =
      .case e₀ x₁ e₁ x₂ e₂ :: (exprSub e₀ ++ exprSub e₁ ++ exprSub e₂) := rfl
/-- `exprSub` on `.constr`. -/
@[simp] theorem exprSub_constr (P : PolyF) (e : Expr) :
    exprSub (.constr P e) = .constr P e :: exprSub e := rfl
/-- `exprSub` on `.destr`. -/
@[simp] theorem exprSub_destr (P : PolyF) (e : Expr) :
    exprSub (.destr P e) = .destr P e :: exprSub e := rfl
/-- `exprSub` on `.fold`. -/
@[simp] theorem exprSub_fold (P : PolyF) (γ : NormTy) (e₀ e₁ : Expr) :
    exprSub (.fold P γ e₀ e₁) = .fold P γ e₀ e₁ :: (exprSub e₀ ++ exprSub e₁) := rfl

/-- `exprVars` on `.var`. -/
@[simp] theorem exprVars_var (x : ℕ) : exprVars (.var x) = [x] := rfl
/-- `exprVars` on `.unit`. -/
@[simp] theorem exprVars_unit : exprVars .unit = [] := rfl
/-- `exprVars` on `.lam`. -/
@[simp] theorem exprVars_lam (x : ℕ) (body : Expr) : exprVars (.lam x body) = x :: exprVars body :=
  rfl
/-- `exprVars` on `.app`. -/
@[simp] theorem exprVars_app (e₀ e₁ : Expr) :
    exprVars (.app e₀ e₁) = exprVars e₀ ++ exprVars e₁ := rfl
/-- `exprVars` on `.pair`. -/
@[simp] theorem exprVars_pair (e₁ e₂ : Expr) :
    exprVars (.pair e₁ e₂) = exprVars e₁ ++ exprVars e₂ := rfl
/-- `exprVars` on `.proj`. -/
@[simp] theorem exprVars_proj (b : Bool) (e : Expr) : exprVars (.proj b e) = exprVars e := rfl
/-- `exprVars` on `.inj`. -/
@[simp] theorem exprVars_inj (b : Bool) (t₁ t₂ : NormTy) (e : Expr) :
    exprVars (.inj b t₁ t₂ e) = exprVars e := rfl
/-- `exprVars` on `.case`. -/
@[simp] theorem exprVars_case (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) :
    exprVars (.case e₀ x₁ e₁ x₂ e₂) =
      x₁ :: x₂ :: (exprVars e₀ ++ exprVars e₁ ++ exprVars e₂) := rfl
/-- `exprVars` on `.constr`. -/
@[simp] theorem exprVars_constr (P : PolyF) (e : Expr) : exprVars (.constr P e) = exprVars e := rfl
/-- `exprVars` on `.destr`. -/
@[simp] theorem exprVars_destr (P : PolyF) (e : Expr) : exprVars (.destr P e) = exprVars e := rfl
/-- `exprVars` on `.fold`. -/
@[simp] theorem exprVars_fold (P : PolyF) (γ : NormTy) (e₀ e₁ : Expr) :
    exprVars (.fold P γ e₀ e₁) = exprVars e₀ ++ exprVars e₁ := rfl

end Papers.arxiv_2205_10348
