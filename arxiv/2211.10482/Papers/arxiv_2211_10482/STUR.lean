module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ghorbani, Mathieu Huot, Shideh
   Hashemian, Amir Shaikhha, "Compiling Structured Tensor Algebra", arXiv:2211.10482,
   https://arxiv.org/abs/2211.10482. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10482.SoundnessGeneral

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 4, Section 5.2 & Section 6.2: STUR Language & Substitution Lemma (`arXiv:2211.10482`)

This module formalizes the Structured Tensor Unified Representation (STUR) language of
*Compiling Structured Tensor Algebra* (`arXiv:2211.10482`):

- Section 4.1 (`fig:grammar`, `main.tex:396-426`): syntax of STUR programs, rules, sum-of-product
  bodies, factor products, comparison/access expressions, arithmetic index terms, and the four
  collection kinds (`tensor`, `compressed`, `unique`, `redundancy`).
- Section 4.1 (`fig:freevars`, `main.tex:462-487`): free variable rules `FV` and rule
  well-formedness `FV(head) ⊆ FV(body)`.
- Section 4.1 (`main.tex:447-449`): unified sum-of-product denotational semantics parameterized
  over any commutative semiring `S`, instantiated both to `ℝ` (for tensors and compressed tensors)
  and to `BoolSemiring` (for unique sets and redundancy maps, where `+ = ∨`, `* = ∧`).
- Section 5.2 (`main.tex:838-847`): logical simplification laws (`∅ + e = e`, `∅ * e = ∅`,
  contradictory comparison elimination `(a ≤ b) * (a > b) = ∅`, Boolean idempotence `e * e = e`).
- Section 6.2 Proposition [Substitution Lemma] (`main.tex:1149-1151`): soundness of rule inlining
  over any commutative semiring under the sharp variable-freshness hypothesis
  `Disjoint (G.fv \ R₁.head.fv) (headVars ∪ (F_pre ++ F_post).fv)`, together with a concrete
  counterexample (`substitution_lemma_head_capture_counterexample`) showing why the literal
  condition `x' ∩ y' = x ∩ y' = ∅` must also forbid capture by the head variables `y`
  (`x' ∩ y = ∅`).
- Non-degenerate joint-hypothesis non-vacuity witnesses across the main formalization results.
-/

public section

namespace Papers.arxiv_2211_10482

section BoolSemiring

/-- Boolean commutative semiring `({false, true}, ∨, ∧, false, true)` used for the set-union /
set-intersection semantics of STUR unique sets and redundancy maps (`main.tex:448`). -/
@[ext]
public structure BoolSemiring where
  /-- Underlying Boolean value. -/
  val : Bool
  deriving DecidableEq

public instance instCommSemiringBoolSemiring : CommSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  nsmul n a := ⟨decide (n ≠ 0) && a.val⟩
  npow n a := ⟨decide (n = 0) || a.val⟩
  natCast n := ⟨decide (n ≠ 0)⟩
  natCast_zero := rfl
  natCast_succ n := by cases n <;> rfl
  nsmul_zero a := by cases a; rfl
  nsmul_succ n a := by cases n <;> rcases a with ⟨_ | _⟩ <;> rfl
  npow_zero a := by cases a; rfl
  npow_succ n a := by cases n <;> rcases a with ⟨_ | _⟩ <;> rfl
  add_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_add a := by rcases a with ⟨_ | _⟩ <;> rfl
  add_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  add_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  left_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  right_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  one_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

/-- Idempotence of multiplication in `BoolSemiring` (`main.tex:845`). -/
public theorem boolSemiring_mul_self (a : BoolSemiring) : a * a = a := by
  rcases a with ⟨_ | _⟩ <;> rfl

/-- Idempotence of addition in `BoolSemiring`. -/
public theorem boolSemiring_add_self (a : BoolSemiring) : a + a = a := by
  rcases a with ⟨_ | _⟩ <;> rfl

end BoolSemiring

section STURSyntax

/-- Index variable identifier in STUR (`fig:grammar`, `main.tex:424`). -/
public abbrev Var : Type := ℕ

/-- Collection kind of a STUR access (`fig:grammar`, `main.tex:414-420`): tensor `T`, compressed
tensor `T_C`, unique set `T_U`, or redundancy map `T_R`. -/
public inductive TensorKind : Type
  | tensor
  | compressed
  | unique
  | redundancy
  deriving DecidableEq

/-- Arithmetic operators over index expressions (`fig:grammar`, `main.tex:412`). -/
public inductive ArithOp : Type
  | add
  | sub
  | mul
  | div
  | mod
  deriving DecidableEq

/-- Comparison operators in STUR expressions (`fig:grammar`, `main.tex:408`). -/
public inductive CmpOp : Type
  | eq
  | ne
  | lt
  | le
  | gt
  | ge
  deriving DecidableEq

/-- STUR index terms `I ::= x | c | I ⋄ I` (`fig:grammar`, `main.tex:412`). -/
public inductive IdxTerm : Type
  | var (x : Var)
  | const (c : ℤ)
  | binOp (op : ArithOp) (lhs rhs : IdxTerm)
  deriving DecidableEq

/-- STUR collection access `T(x₁, ..., xₖ)` / `T_C(...)` / `T_U(...)` / `T_R(...)`
(`fig:grammar`, `main.tex:414-420`). -/
@[ext]
public structure Access : Type where
  /-- Tensor identifier name. -/
  name : String
  /-- Collection kind (`T`, `T_C`, `T_U`, or `T_R`). -/
  kind : TensorKind
  /-- Argument index variables. -/
  args : List Var
  deriving DecidableEq

/-- STUR atomic expressions `E ::= x θ I | I θ x | A` (`fig:grammar`, `main.tex:408`). -/
public inductive Expr : Type
  | cmpVarLeft (x : Var) (op : CmpOp) (t : IdxTerm)
  | cmpVarRight (t : IdxTerm) (op : CmpOp) (x : Var)
  | access (a : Access)
  deriving DecidableEq

/-- STUR factor `F ::= E | E * F` represented as a list of expressions (`fig:grammar`,
`main.tex:405`). -/
public abbrev Factor : Type := List Expr

/-- STUR rule body `B ::= F | F + B` represented as a list of factors (`fig:grammar`,
`main.tex:402`), where `[]` denotes the empty set `∅` (`0`). -/
public abbrev Body : Type := List Factor

/-- STUR rule `A := B` (`fig:grammar`, `main.tex:401`). -/
@[ext]
public structure Rule : Type where
  /-- Rule head collection access `A`. -/
  head : Access
  /-- Rule body sum-of-products `B`. -/
  body : Body
  deriving DecidableEq

/-- STUR program `P ::= R | R; P` (`fig:grammar`, `main.tex:400`). -/
public abbrev Program : Type := List Rule

end STURSyntax

section FreeVariables

/-- Free variables of an index term (`fig:freevars`, `main.tex:476, 480-481`). -/
@[expose] public def IdxTerm.fv : IdxTerm → Finset Var
  | .var x => {x}
  | .const _ => ∅
  | .binOp _ l r => l.fv ∪ r.fv

/-- Free variables of a collection access (`fig:freevars`, `main.tex:471`). -/
@[expose] public def Access.fv (a : Access) : Finset Var :=
  a.args.toFinset

/-- Free variables of an atomic expression (`fig:freevars`, `main.tex:479`). -/
@[expose] public def Expr.fv : Expr → Finset Var
  | .cmpVarLeft x _ t => insert x t.fv
  | .cmpVarRight t _ x => insert x t.fv
  | .access a => a.fv

/-- Free variables of a factor product (`fig:freevars`, `main.tex:475`): union of expression
free variables. -/
@[expose] public def Factor.fv (F : Factor) : Finset Var :=
  F.foldr (fun e s ↦ e.fv ∪ s) ∅

/-- Free variables of a rule body (`fig:freevars`, `main.tex:474`): intersection of summand
free variables (`FV(e₁ + e₂) = FV(e₁) ∩ FV(e₂)`). -/
@[expose] public def Body.fv : Body → Finset Var
  | [] => ∅
  | [F] => Factor.fv F
  | F :: G :: rest => Factor.fv F ∩ Body.fv (G :: rest)

/-- Well-formedness of a STUR rule (`fig:freevars`, `main.tex:467-469`):
every summand `G ∈ R.body` contains all head variables `FV(head) ⊆ FV(G)`. On non-empty
core-grammar bodies (`R.body ≠ []`) this coincides with `FV(head) ⊆ Body.fv R.body`, while also
admitting empty-body rules `A := ∅` (such as `T_R(x, x') := ∅` in Figure 9 Rules 7–8). -/
@[expose] public def Rule.WellFormed (R : Rule) : Prop :=
  ∀ G ∈ R.body, R.head.fv ⊆ Factor.fv G

@[simp]
public theorem factor_fv_nil : Factor.fv [] = ∅ := by
  rfl

@[simp]
public theorem factor_fv_cons (e : Expr) (F : Factor) :
    Factor.fv (e :: F) = e.fv ∪ Factor.fv F := by
  rfl

public theorem factor_fv_append (F₁ F₂ : Factor) :
    Factor.fv (F₁ ++ F₂) = Factor.fv F₁ ∪ Factor.fv F₂ := by
  induction F₁ with
  | nil => simp
  | cons e t ih =>
    simp only [List.cons_append, factor_fv_cons, ih, Finset.union_assoc]

public theorem body_fv_subset_mem {B : Body} {F : Factor} (hF : F ∈ B) :
    Body.fv B ⊆ Factor.fv F := by
  induction B with
  | nil => cases hF
  | cons G rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hF
      subst hF
      exact Finset.Subset.rfl
    | cons H tail =>
      simp only [Body.fv]
      rcases List.mem_cons.mp hF with rfl | hmem
      · exact Finset.inter_subset_left
      · exact Finset.inter_subset_right.trans (ih hmem)

private theorem subset_body_fv_of_forall_mem {B : Body} (hne : B ≠ []) {S : Finset Var}
    (h : ∀ F ∈ B, S ⊆ Factor.fv F) : S ⊆ Body.fv B := by
  induction B with
  | nil => contradiction
  | cons G rest ih =>
    cases rest with
    | nil => exact h G (by simp)
    | cons H tail =>
      simp only [Body.fv]
      refine Finset.subset_inter (h G (by simp)) (ih (by simp) fun F hF ↦ h F (by simp [hF]))

/-- On any non-empty rule body `R.body ≠ []` (the STUR core grammar `B ::= F | F + B`),
`Rule.WellFormed` is equivalent to `FV(head) ⊆ FV(body)`. -/
public theorem Rule.wellFormed_iff_of_ne_nil {R : Rule} (hne : R.body ≠ []) :
    R.WellFormed ↔ R.head.fv ⊆ Body.fv R.body :=
  ⟨fun hwf ↦ subset_body_fv_of_forall_mem hne hwf,
   fun hsub _ hF ↦ hsub.trans (body_fv_subset_mem hF)⟩

/-- General characterization of `Rule.WellFormed`: either the body is empty (`∅`) or
`FV(head) ⊆ Body.fv R.body`. -/
public theorem Rule.wellFormed_iff {R : Rule} :
    R.WellFormed ↔ R.body = [] ∨ R.head.fv ⊆ Body.fv R.body := by
  cases hB : R.body with
  | nil => simp [Rule.WellFormed, hB]
  | cons G rest =>
    have hne : R.body ≠ [] := by simp [hB]
    simpa [hB] using Rule.wellFormed_iff_of_ne_nil (R := R) hne

/-- Any empty-body rule `A := ∅` (such as `T_R(x, x') := ∅` in Figure 9 Rules 7–8) is
well-formed regardless of `FV(A)`. -/
public theorem Rule.wellFormed_nil (A : Access) :
    ({ head := A, body := [] } : Rule).WellFormed := by
  intro G hG
  cases hG

/-- In any well-formed rule `R`, every summand `F ∈ R.body` contains all head variables. -/
public theorem Rule.head_fv_subset_factor_fv {R : Rule} (hwf : R.WellFormed)
    {F : Factor} (hF : F ∈ R.body) :
    R.head.fv ⊆ Factor.fv F :=
  hwf F hF

end FreeVariables

section Semantics

/-- Assignment of integer values to STUR index variables. -/
public abbrev Valuation : Type := Var → ℤ

/-- Environment interpreting STUR tensor/structure collections in a commutative semiring `S`. -/
public abbrev TensorEnv (S : Type*) : Type _ := String → TensorKind → List ℤ → S

/-- Evaluation of STUR arithmetic operators over `ℤ`. -/
@[expose] public def evalArith : ArithOp → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b

/-- Evaluation of STUR comparison operators over `ℤ`. -/
@[expose] public def evalCmp : CmpOp → ℤ → ℤ → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- Evaluation of an index term under a variable valuation `σ`. -/
@[expose] public def evalIdx (σ : Valuation) : IdxTerm → ℤ
  | .var x => σ x
  | .const c => c
  | .binOp op l r => evalArith op (evalIdx σ l) (evalIdx σ r)

/-- Evaluation of an atomic STUR expression in any semiring `S`. -/
@[expose] public def evalExpr {S : Type*} [Semiring S] (env : TensorEnv S) (σ : Valuation) :
    Expr → S
  | .cmpVarLeft x op t => if evalCmp op (σ x) (evalIdx σ t) then 1 else 0
  | .cmpVarRight t op x => if evalCmp op (evalIdx σ t) (σ x) then 1 else 0
  | .access a => env a.name a.kind (a.args.map σ)

/-- Evaluation of a STUR factor product under a valuation `σ` in any commutative semiring `S`. -/
@[expose] public def evalFactor {S : Type*} [CommSemiring S] (env : TensorEnv S) (σ : Valuation)
    (F : Factor) : S :=
  (F.map (evalExpr env σ)).prod

@[simp]
public theorem evalFactor_nil {S : Type*} [CommSemiring S] (env : TensorEnv S) (σ : Valuation) :
    evalFactor env σ [] = 1 := by
  rfl

@[simp]
public theorem evalFactor_cons {S : Type*} [CommSemiring S] (env : TensorEnv S) (σ : Valuation)
    (e : Expr) (F : Factor) :
    evalFactor env σ (e :: F) = evalExpr env σ e * evalFactor env σ F := by
  rfl

public theorem evalFactor_append {S : Type*} [CommSemiring S] (env : TensorEnv S) (σ : Valuation)
    (F₁ F₂ : Factor) :
    evalFactor env σ (F₁ ++ F₂) = evalFactor env σ F₁ * evalFactor env σ F₂ := by
  simp [evalFactor, List.map_append, List.prod_append]

/-- Override valuation `σ` on a finite variable set `V` using `τ : V → D`. -/
@[expose] public def override (σ : Valuation) {V : Finset Var} {D : Finset ℤ}
    (τ : V → D) : Valuation :=
  fun x ↦ if hx : x ∈ V then (τ ⟨x, hx⟩).val else σ x

/-- Marginalized semantics of a single STUR factor `F` with respect to head variables `headVars`
over a finite index domain `D : Finset ℤ`: sums over all assignments to `FV(F) \ headVars`
(`main.tex:448, 980`). -/
@[expose] public def evalFactorMarg {S : Type*} [CommSemiring S] (D : Finset ℤ)
    (env : TensorEnv S) (headVars : Finset Var) (F : Factor) (σ : Valuation) : S :=
  ∑ τ : ↥(Factor.fv F \ headVars) → D, evalFactor env (override σ τ) F

/-- Marginalized semantics of a STUR body `B` (`sum` of marginalized factor products,
`main.tex:447-449, 980`). -/
@[expose] public def evalBodyMarg {S : Type*} [CommSemiring S] (D : Finset ℤ)
    (env : TensorEnv S) (headVars : Finset Var) (B : Body) (σ : Valuation) : S :=
  (B.map (evalFactorMarg D env headVars · σ)).sum

@[simp]
public theorem evalBodyMarg_nil {S : Type*} [CommSemiring S] (D : Finset ℤ) (env : TensorEnv S)
    (headVars : Finset Var) (σ : Valuation) :
    evalBodyMarg D env headVars [] σ = 0 := by
  rfl

@[simp]
public theorem evalBodyMarg_cons {S : Type*} [CommSemiring S] (D : Finset ℤ) (env : TensorEnv S)
    (headVars : Finset Var) (F : Factor) (B : Body) (σ : Valuation) :
    evalBodyMarg D env headVars (F :: B) σ =
      evalFactorMarg D env headVars F σ + evalBodyMarg D env headVars B σ := by
  rfl

public theorem evalBodyMarg_append {S : Type*} [CommSemiring S] (D : Finset ℤ) (env : TensorEnv S)
    (headVars : Finset Var) (B₁ B₂ : Body) (σ : Valuation) :
    evalBodyMarg D env headVars (B₁ ++ B₂) σ =
      evalBodyMarg D env headVars B₁ σ + evalBodyMarg D env headVars B₂ σ := by
  simp [evalBodyMarg, List.map_append, List.sum_append]

private theorem evalIdx_congr {σ₁ σ₂ : Valuation} {t : IdxTerm}
    (h : ∀ x ∈ t.fv, σ₁ x = σ₂ x) :
    evalIdx σ₁ t = evalIdx σ₂ t := by
  induction t with
  | var x => exact h x (Finset.mem_singleton_self x)
  | const _ => rfl
  | binOp op l r ihl ihr =>
    simp only [evalIdx]
    rw [ihl (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ihr (fun x hx ↦ h x (Finset.mem_union_right _ hx))]

private theorem evalExpr_congr {S : Type*} [Semiring S] (env : TensorEnv S)
    {σ₁ σ₂ : Valuation} {e : Expr} (h : ∀ x ∈ e.fv, σ₁ x = σ₂ x) :
    evalExpr env σ₁ e = evalExpr env σ₂ e := by
  cases e with
  | cmpVarLeft x op t =>
    simp only [evalExpr]
    rw [h x (Finset.mem_insert_self x t.fv),
      evalIdx_congr (fun y hy ↦ h y (Finset.mem_insert_of_mem hy))]
  | cmpVarRight t op x =>
    simp only [evalExpr]
    rw [h x (Finset.mem_insert_self x t.fv),
      evalIdx_congr (fun y hy ↦ h y (Finset.mem_insert_of_mem hy))]
  | access a =>
    simp only [evalExpr]
    congr 1
    refine List.map_congr_left fun x hx ↦ h x (List.mem_toFinset.mpr hx)

/-- Coincidence lemma: `evalFactor` depends only on the free variables of `F`. -/
public theorem evalFactor_congr {S : Type*} [CommSemiring S] (env : TensorEnv S)
    {σ₁ σ₂ : Valuation} {F : Factor} (h : ∀ x ∈ Factor.fv F, σ₁ x = σ₂ x) :
    evalFactor env σ₁ F = evalFactor env σ₂ F := by
  induction F with
  | nil => rfl
  | cons e t ih =>
    simp only [evalFactor_cons]
    rw [evalExpr_congr env (fun x hx ↦ h x (Finset.mem_union_left _ hx)),
      ih (fun x hx ↦ h x (Finset.mem_union_right _ hx))]

/-- Head-variable coincidence: `evalFactorMarg` depends only on `σ` on `headVars`. -/
public theorem evalFactorMarg_congr_head {S : Type*} [CommSemiring S] (D : Finset ℤ)
    (env : TensorEnv S) (headVars : Finset Var) (F : Factor) {σ₁ σ₂ : Valuation}
    (h : ∀ x ∈ headVars, σ₁ x = σ₂ x) :
    evalFactorMarg D env headVars F σ₁ = evalFactorMarg D env headVars F σ₂ := by
  simp only [evalFactorMarg]
  refine Finset.sum_congr rfl fun τ _ ↦ evalFactor_congr env fun x hx ↦ ?_
  simp only [override]
  by_cases hmem : x ∈ Factor.fv F \ headVars
  · simp [hmem]
  · simp only [hmem, ↓reduceDIte]
    have hxhead : x ∈ headVars := by
      by_contra hnot
      exact hmem (Finset.mem_sdiff.mpr ⟨hx, hnot⟩)
    exact h x hxhead

/-- Section 5.2 Logical Simplification (`main.tex:845-846`): empty body `[]` (`∅`) is the
additive identity (`∅ + B = B` and `B + ∅ = B`). -/
public theorem evalBodyMarg_empty_add {S : Type*} [CommSemiring S] (D : Finset ℤ)
    (env : TensorEnv S) (headVars : Finset Var) (B : Body) (σ : Valuation) :
    evalBodyMarg D env headVars ([] ++ B) σ = evalBodyMarg D env headVars B σ := by
  rw [evalBodyMarg_append, evalBodyMarg_nil, zero_add]

/-- Section 5.2 Logical Simplification (`main.tex:845`): contradictory comparisons
`(x ≤ t) * (x > t)` evaluate to `0` (`∅`) inside any factor product. -/
public theorem evalFactor_contradiction_le_gt {S : Type*} [CommSemiring S] (env : TensorEnv S)
    (σ : Valuation) (x : Var) (t : IdxTerm) (F : Factor) :
    evalFactor env σ (Expr.cmpVarLeft x .le t :: Expr.cmpVarLeft x .gt t :: F) = 0 := by
  simp only [evalFactor_cons, evalExpr, evalCmp]
  by_cases hle : σ x ≤ evalIdx σ t
  · have hngt : ¬ σ x > evalIdx σ t := not_lt.mpr hle
    simp [hle, hngt]
  · simp [hle]

/-- Section 5.2 Logical Simplification (`main.tex:845`): in `BoolSemiring`, duplicating a
condition `e` in a factor is a no-op (`e * e = e`). -/
public theorem evalFactor_bool_dedup (env : TensorEnv BoolSemiring) (σ : Valuation)
    (e : Expr) (F : Factor) :
    evalFactor env σ (e :: e :: F) = evalFactor env σ (e :: F) := by
  simp only [evalFactor_cons, ← mul_assoc, boolSemiring_mul_self]

end Semantics

section SubstitutionLemma

private def unionFunEquiv {A B : Finset Var} {D : Finset ℤ} (hdisj : Disjoint A B) :
    (↥(A ∪ B) → D) ≃ (A → D) × (B → D) where
  toFun τ :=
    (fun a ↦ τ ⟨a.val, Finset.mem_union_left B a.property⟩,
     fun b ↦ τ ⟨b.val, Finset.mem_union_right A b.property⟩)
  invFun p := fun x ↦
    if hxA : x.val ∈ A then p.1 ⟨x.val, hxA⟩
    else p.2 ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hxA⟩
  left_inv τ := by
    funext ⟨x, hx⟩
    by_cases hxA : x ∈ A
    · simp [hxA]
    · simp [hxA]
  right_inv := fun ⟨τ₁, τ₂⟩ ↦ by
    apply Prod.ext
    · funext ⟨x, hxA⟩
      simp [hxA]
    · funext ⟨x, hxB⟩
      have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
      simp [hxA]

private theorem sum_override_union_disjoint {S : Type*} [CommSemiring S]
    {A B : Finset Var} {D : Finset ℤ} (hdisj : Disjoint A B)
    (σ : Valuation) (f : Valuation → S) :
    ∑ τ : ↥(A ∪ B) → D, f (override σ τ) =
      ∑ τ₁ : A → D, ∑ τ₂ : B → D, f (override (override σ τ₁) τ₂) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (unionFunEquiv hdisj) _ _ fun τ ↦ ?_
  congr 1
  funext x
  simp only [override, unionFunEquiv, Equiv.coe_fn_mk]
  by_cases hxB : x ∈ B
  · have hxU : x ∈ A ∪ B := Finset.mem_union_right A hxB
    simp [hxB, hxU]
  · by_cases hxA : x ∈ A
    · have hxU : x ∈ A ∪ B := Finset.mem_union_left B hxA
      simp [hxB, hxA, hxU]
    · have hxU : x ∉ A ∪ B := by simp [hxA, hxB]
      simp [hxB, hxA, hxU]

/-- Factor-level inlining of rule body `B₁` at an access position `F_pre ++ [access] ++ F_post`. -/
@[expose] public def inlineFactorAt (F_pre F_post : Factor) (B₁ : Body) : Body :=
  B₁.map fun G ↦ F_pre ++ G ++ F_post

public theorem inlineFactorAt_def (F_pre F_post : Factor) (B₁ : Body) :
    inlineFactorAt F_pre F_post B₁ = B₁.map fun G ↦ F_pre ++ G ++ F_post := by
  rfl

/-- Section 6.2 Proposition [Substitution Lemma] (`main.tex:1149-1151`): over ANY commutative
semiring `S` (both `ℝ` for tensors and `BoolSemiring` for unique sets / redundancy maps),
inlining a well-formed rule `R₁ : T₁(x) := B₁` into a factor `F_pre ++ [T₁(x)] ++ F_post` of
rule `T₂(y) := ...` is semantically exact whenever each summand `G ∈ B₁` has bound variables
`FV(G) \ FV(R₁.head)` disjoint from `headVars ∪ FV(F_pre ++ F_post)` (i.e. `x' ∩ y = ∅` and
`x' ∩ y' = ∅`). -/
public theorem substitution_lemma_factor_sound {S : Type*} [CommSemiring S]
    (D : Finset ℤ) (env : TensorEnv S) (R₁ : Rule) (headVars : Finset Var)
    (F_pre F_post : Factor)
    (hwf₁ : R₁.WellFormed)
    (hdef : ∀ σ : Valuation,
      evalExpr env σ (Expr.access R₁.head) = evalBodyMarg D env R₁.head.fv R₁.body σ)
    (hfresh : ∀ G ∈ R₁.body,
      Disjoint (Factor.fv G \ R₁.head.fv) (headVars ∪ Factor.fv (F_pre ++ F_post)))
    (σ : Valuation) :
    evalBodyMarg D env headVars (inlineFactorAt F_pre F_post R₁.body) σ =
      evalFactorMarg D env headVars (F_pre ++ Expr.access R₁.head :: F_post) σ := by
  let F := F_pre ++ Expr.access R₁.head :: F_post
  let A := Factor.fv F \ headVars
  have hF_fv : Factor.fv F = Factor.fv (F_pre ++ F_post) ∪ R₁.head.fv := by
    simp only [F, factor_fv_append, factor_fv_cons, Expr.fv]
    ext v
    simp only [Finset.mem_union]
    tauto
  -- Step 1: evaluate the RHS by expanding `evalExpr env _ (Expr.access R₁.head) = evalBodyMarg ...`
  have hrhs :
      evalFactorMarg D env headVars F σ =
        (R₁.body.map fun G ↦
          ∑ τ₁ : A → D, ∑ τ₂ : ↥(Factor.fv G \ R₁.head.fv) → D,
            evalFactor env (override σ τ₁) F_pre *
              evalFactor env (override (override σ τ₁) τ₂) G *
              evalFactor env (override σ τ₁) F_post).sum := by
    have hsplit : ∀ τ₁ : A → D,
        evalFactor env (override σ τ₁) F =
          (R₁.body.map fun G ↦
            ∑ τ₂ : ↥(Factor.fv G \ R₁.head.fv) → D,
              evalFactor env (override σ τ₁) F_pre *
                evalFactor env (override (override σ τ₁) τ₂) G *
                evalFactor env (override σ τ₁) F_post).sum := by
      intro τ₁
      simp only [F, evalFactor_append, evalFactor_cons, hdef, evalBodyMarg, evalFactorMarg]
      have hdist : ∀ (a b : S) (L : List S), a * (L.sum * b) = (L.map (fun x ↦ a * x * b)).sum := by
        intro a b L
        induction L with
        | nil => simp
        | cons x t ih => simp only [List.sum_cons, List.map_cons, add_mul, mul_add, mul_assoc, ih]
      rw [hdist, List.map_map]
      congr 1
      refine List.map_congr_left fun G _ ↦ ?_
      simp only [Function.comp_apply, Finset.mul_sum, Finset.sum_mul]
    change ∑ τ₁ : A → D, evalFactor env (override σ τ₁) F = _
    simp_rw [hsplit]
    have hswap : ∀ (L : List Factor) (f : Factor → (A → D) → S),
        (∑ τ₁ : A → D, (L.map (fun G ↦ f G τ₁)).sum) =
          (L.map (fun G ↦ ∑ τ₁ : A → D, f G τ₁)).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons G t ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    exact hswap R₁.body _
  -- Step 2: show each summand `G ∈ R₁.body` on the LHS matches the corresponding double sum
  rw [hrhs, inlineFactorAt, evalBodyMarg, List.map_map]
  congr 1
  refine List.map_congr_left fun G hG ↦ ?_
  simp only [Function.comp_apply, evalFactorMarg]
  have hsubG : R₁.head.fv ⊆ Factor.fv G := Rule.head_fv_subset_factor_fv hwf₁ hG
  have hfreshG := hfresh G hG
  have hdisjHead : Disjoint (Factor.fv G \ R₁.head.fv) headVars :=
    hfreshG.mono_right Finset.subset_union_left
  have hdisjRest : Disjoint (Factor.fv G \ R₁.head.fv) (Factor.fv (F_pre ++ F_post)) :=
    hfreshG.mono_right Finset.subset_union_right
  have hdisjAB : Disjoint A (Factor.fv G \ R₁.head.fv) := by
    rw [Finset.disjoint_left]
    intro x hxA hxG
    have hxF : x ∈ Factor.fv F := (Finset.mem_sdiff.mp hxA).1
    rw [hF_fv, Finset.mem_union] at hxF
    rcases hxF with hxRest | hxHead
    · exact Finset.disjoint_left.mp hdisjRest hxG hxRest
    · exact (Finset.mem_sdiff.mp hxG).2 hxHead
  have hsetEq : Factor.fv (F_pre ++ G ++ F_post) \ headVars = A ∪ (Factor.fv G \ R₁.head.fv) := by
    ext x
    simp only [A, hF_fv, factor_fv_append, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(hxPre | hxG) | hxPost, hxNotHead⟩
      · exact Or.inl ⟨Or.inl (Or.inl hxPre), hxNotHead⟩
      · by_cases hxH : x ∈ R₁.head.fv
        · exact Or.inl ⟨Or.inr hxH, hxNotHead⟩
        · exact Or.inr ⟨hxG, hxH⟩
      · exact Or.inl ⟨Or.inl (Or.inr hxPost), hxNotHead⟩
    · rintro (⟨(hxPre | hxPost) | hxH, hxNotHead⟩ | ⟨hxG, hxNotH⟩)
      · exact ⟨Or.inl (Or.inl hxPre), hxNotHead⟩
      · exact ⟨Or.inr hxPost, hxNotHead⟩
      · exact ⟨Or.inl (Or.inr (hsubG hxH)), hxNotHead⟩
      · exact ⟨Or.inl (Or.inr hxG),
          Finset.disjoint_left.mp hdisjHead (Finset.mem_sdiff.mpr ⟨hxG, hxNotH⟩)⟩
  have hcongr :
      ∑ τ : ↥(Factor.fv (F_pre ++ G ++ F_post) \ headVars) → D,
          evalFactor env (override σ τ) (F_pre ++ G ++ F_post) =
        ∑ τ : ↥(A ∪ (Factor.fv G \ R₁.head.fv)) → D,
          evalFactor env (override σ τ) (F_pre ++ G ++ F_post) := by
    refine Fintype.sum_equiv
      (Equiv.arrowCongr (Equiv.subtypeEquivRight fun x ↦ by rw [hsetEq]) (Equiv.refl D)) _ _
      fun τ ↦ ?_
    congr 1
    funext x
    simp only [override]
    by_cases hx : x ∈ Factor.fv (F_pre ++ G ++ F_post) \ headVars
    · have hx' : x ∈ A ∪ (Factor.fv G \ R₁.head.fv) := hsetEq ▸ hx
      simp only [hx, hx', ↓reduceDIte]
      rfl
    · have hx' : x ∉ A ∪ (Factor.fv G \ R₁.head.fv) := fun h ↦ hx (hsetEq.symm ▸ h)
      simp only [hx, hx', ↓reduceDIte]
  rw [hcongr,
    sum_override_union_disjoint hdisjAB σ (fun σ' ↦ evalFactor env σ' (F_pre ++ G ++ F_post))]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  rw [evalFactor_append, evalFactor_append]
  have hPre : evalFactor env (override (override σ τ₁) τ₂) F_pre =
      evalFactor env (override σ τ₁) F_pre := by
    refine evalFactor_congr env fun x hx ↦ ?_
    have hxNot : x ∉ Factor.fv G \ R₁.head.fv := by
      apply Finset.disjoint_right.mp hdisjRest
      rw [factor_fv_append]
      exact Finset.mem_union_left _ hx
    simp [override, hxNot]
  have hPost : evalFactor env (override (override σ τ₁) τ₂) F_post =
      evalFactor env (override σ τ₁) F_post := by
    refine evalFactor_congr env fun x hx ↦ ?_
    have hxNot : x ∉ Factor.fv G \ R₁.head.fv := by
      apply Finset.disjoint_right.mp hdisjRest
      rw [factor_fv_append]
      exact Finset.mem_union_right _ hx
    simp [override, hxNot]
  rw [hPre, hPost]

/-- Body-level Substitution Lemma (`main.tex:1149-1151`): inlining `R₁` into a summand of a
multi-factor body `B_pre ++ [F_pre ++ [T₁(x)] ++ F_post] ++ B_post` preserves semantics in any
commutative semiring `S` (both `ℝ` and `BoolSemiring`). -/
public theorem substitution_lemma_body_sound {S : Type*} [CommSemiring S]
    (D : Finset ℤ) (env : TensorEnv S) (R₁ : Rule) (headVars : Finset Var)
    (B_pre B_post : Body) (F_pre F_post : Factor)
    (hwf₁ : R₁.WellFormed)
    (hdef : ∀ σ : Valuation,
      evalExpr env σ (Expr.access R₁.head) = evalBodyMarg D env R₁.head.fv R₁.body σ)
    (hfresh : ∀ G ∈ R₁.body,
      Disjoint (Factor.fv G \ R₁.head.fv) (headVars ∪ Factor.fv (F_pre ++ F_post)))
    (σ : Valuation) :
    evalBodyMarg D env headVars (B_pre ++ inlineFactorAt F_pre F_post R₁.body ++ B_post) σ =
      evalBodyMarg D env headVars
        (B_pre ++ [F_pre ++ Expr.access R₁.head :: F_post] ++ B_post) σ := by
  simp only [evalBodyMarg_append, evalBodyMarg_cons, evalBodyMarg_nil, add_zero]
  rw [substitution_lemma_factor_sound D env R₁ headVars F_pre F_post hwf₁ hdef hfresh σ]

/-- Counterexample showing why the literal Substitution Lemma (`main.tex:1151`) requires
`x' ∩ y = ∅` in addition to `x' ∩ y' = x ∩ y' = ∅`: for `T₁(0) := M(0, 1)` (`x = {0}`, `x' = {1}`)
and `T₂(0, 1) := T₁(0) * V(1)` (`y = {0, 1}`, `y' = ∅`), both `x' ∩ y' = ∅` and `x ∩ y' = ∅` hold,
yet naive unrenamed inlining `T₂(0, 1) := M(0, 1) * V(1)` captures variable `1` and changes the
semantics (`1 ≠ 2`) over `D = {0, 1}` with `M = 1, V = 1`. -/
public theorem substitution_lemma_head_capture_counterexample :
    ∃ (D : Finset ℤ) (env : TensorEnv ℝ) (R₁ R₂ : Rule)
      (F₁ F_pre F_post : Factor) (σ : Valuation),
      R₁.WellFormed ∧ R₂.WellFormed ∧
      R₁.body = [F₁] ∧
      R₂.body = [F_pre ++ Expr.access R₁.head :: F_post] ∧
      (∀ σ', evalExpr env σ' (Expr.access R₁.head) = evalBodyMarg D env R₁.head.fv R₁.body σ') ∧
      Disjoint (Factor.fv F₁ \ R₁.head.fv)
        (Factor.fv (F_pre ++ Expr.access R₁.head :: F_post) \ R₂.head.fv) ∧
      Disjoint R₁.head.fv
        (Factor.fv (F_pre ++ Expr.access R₁.head :: F_post) \ R₂.head.fv) ∧
      evalBodyMarg D env R₂.head.fv (inlineFactorAt F_pre F_post R₁.body) σ ≠
        evalBodyMarg D env R₂.head.fv R₂.body σ := by
  let D : Finset ℤ := {0, 1}
  let head₁ : Access := ⟨"T1", .tensor, [0]⟩
  let accM : Access := ⟨"M", .tensor, [0, 1]⟩
  let accV : Access := ⟨"V", .tensor, [1]⟩
  let F₁ : Factor := [Expr.access accM]
  let F_pre : Factor := []
  let F_post : Factor := [Expr.access accV]
  let R₁ : Rule := ⟨head₁, [F₁]⟩
  let R₂ : Rule := ⟨⟨"T2", .tensor, [0, 1]⟩, [F_pre ++ Expr.access head₁ :: F_post]⟩
  let env : TensorEnv ℝ := fun name _ _ ↦ if name = "T1" then 2 else 1
  let σ : Valuation := fun _ ↦ 0
  refine ⟨D, env, R₁, R₂, F₁, F_pre, F_post, σ, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Rule.WellFormed, R₁, F₁, head₁, accM, Access.fv, Factor.fv, Expr.fv]
    decide
  · simp only [Rule.WellFormed, R₂, F_pre, F_post, head₁, accV, Access.fv, Factor.fv, Expr.fv]
    decide
  · intro σ'
    simp only [evalExpr, evalBodyMarg_cons, evalBodyMarg_nil, add_zero, evalFactorMarg,
      evalFactor_cons, evalFactor_nil, mul_one, env, R₁, F₁, head₁, accM]
    have hset : Factor.fv [Expr.access accM] \ head₁.fv = {1} := by
      simp only [Factor.fv, Expr.fv, Access.fv, accM, head₁]
      decide
    have hcard : Fintype.card (↥(Factor.fv [Expr.access accM] \ head₁.fv) → D) = 2 := by
      rw [hset, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_singleton,
        pow_one]
      rfl
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  · simp [R₁, R₂, F₁, F_pre, F_post, head₁, accM, accV, Access.fv, Factor.fv, Expr.fv]
  · simp [R₁, R₂, F_pre, F_post, head₁, accV, Access.fv, Factor.fv, Expr.fv]
  · intro heq
    have hlhs : evalBodyMarg D env R₂.head.fv
        (inlineFactorAt F_pre F_post R₁.body) σ = 1 := by
      simp only [inlineFactorAt, R₁, F₁, F_pre, F_post, List.map_cons, List.map_nil,
        List.nil_append, List.singleton_append, evalBodyMarg_cons, evalBodyMarg_nil, add_zero,
        evalFactorMarg, evalFactor_cons, evalFactor_nil, mul_one, evalExpr, env, accM, accV]
      have hempty : Factor.fv [Expr.access accM, Expr.access accV] \ R₂.head.fv = ∅ := by
        simp [Factor.fv, Expr.fv, Access.fv, accM, accV, R₂]
      have hcard : Fintype.card
          (↥(Factor.fv [Expr.access accM, Expr.access accV] \ R₂.head.fv) → D) = 1 := by
        rw [hempty, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_empty,
          pow_zero]
      rw [Finset.sum_const, Finset.card_univ, hcard]
      norm_num
    have hrhs : evalBodyMarg D env R₂.head.fv R₂.body σ = 2 := by
      simp only [R₂, F_pre, F_post, List.nil_append, evalBodyMarg_cons, evalBodyMarg_nil, add_zero,
        evalFactorMarg, evalFactor_cons, evalFactor_nil, mul_one, evalExpr, env, head₁, accV]
      have hempty : Factor.fv [Expr.access head₁, Expr.access accV] \ R₂.head.fv = ∅ := by
        simp [Factor.fv, Expr.fv, Access.fv, head₁, accV, R₂]
      have hcard : Fintype.card
          (↥(Factor.fv [Expr.access head₁, Expr.access accV] \ R₂.head.fv) → D) = 1 := by
        rw [hempty, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_empty,
          pow_zero]
      rw [Finset.sum_const, Finset.card_univ, hcard]
      norm_num
    rw [hlhs, hrhs] at heq
    norm_num at heq

end SubstitutionLemma

section JointNonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `ReductionSolution`, `projImpl`,
`HasReductionProps`, and `ValidTensorStructure`: a nontrivial symmetric `2 × 2` matrix
`[[1, 2], [2, 3]]` with non-empty redundancy map (`T_R((1, 0), (0, 1)) = 1`). -/
public theorem nonvacuity_reduction_solution_symmetric :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (sol : ReductionSolution (matrixToTensor A)),
      sol.IsTight ∧ ValidTensorStructure (matrixToTensor A) (projImpl sol) ∧
      (projImpl sol).U (0, 1) = 1 ∧ (projImpl sol).R (1, 0) (0, 1) = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ (i.val : ℝ) + (j.val : ℝ) + 1
  have hsymm : A.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    ring
  let sol := symmetricMatrixSolution hsymm
  refine ⟨A, sol, ?_, projImpl_validTensorStructure sol, ?_, ?_⟩
  · rw [ReductionSolution.isTight_iff]
    ext ⟨i, j⟩
    have hdiag : sol.P.diag (i, j) = if i ≤ j then 1 else 0 := by
      simpa [projImpl_U] using (symmetricMatrixSolution_projImpl hsymm i j 0 0).1
    have hPA : Matrix.mulVec sol.P (matrixToTensor A) (i, j) =
        (if i ≤ j then 1 else 0) * A i j := by
      rw [sol.isCoordProj_P.eq_diagonal_diag, Matrix.mulVec_diagonal, hdiag, matrixToTensor_apply]
    rw [hdiag]
    fin_cases i <;> fin_cases j
    · rw [forget_apply_of_ne_zero (by rw [hPA]; simp [A])]; simp
    · rw [forget_apply_of_ne_zero (by rw [hPA]; simp [A])]; simp
    · rw [forget_apply_of_eq_zero (by rw [hPA]; simp)]; simp
    · rw [forget_apply_of_ne_zero (by rw [hPA]; simp [A]; norm_num)]; simp
  · simpa using (symmetricMatrixSolution_projImpl hsymm 0 1 0 0).1
  · simpa using (symmetricMatrixSolution_projImpl hsymm 1 0 0 1).2

/-- Unconditional non-degenerate joint-hypothesis witness for `substitution_lemma_body_sound`
over both `ℝ` and `BoolSemiring`: inlining `T₁(0) := M(0, 2)` into `T₂(0, 1) := T₁(0) * V(1)`
with fresh bound variable `2 ∉ {0, 1}`. -/
public theorem nonvacuity_substitution_lemma_real_and_bool :
    ∃ (D : Finset ℤ) (envR : TensorEnv ℝ) (envB : TensorEnv BoolSemiring)
      (R₁ : Rule) (headVars : Finset Var) (F_pre F_post : Factor) (σ : Valuation),
      R₁.WellFormed ∧
      (∀ σ', evalExpr envR σ' (Expr.access R₁.head) = evalBodyMarg D envR R₁.head.fv R₁.body σ') ∧
      (∀ σ', evalExpr envB σ' (Expr.access R₁.head) = evalBodyMarg D envB R₁.head.fv R₁.body σ') ∧
      (∀ G ∈ R₁.body,
        Disjoint (Factor.fv G \ R₁.head.fv) (headVars ∪ Factor.fv (F_pre ++ F_post))) ∧
      evalBodyMarg D envR headVars (inlineFactorAt F_pre F_post R₁.body) σ = 2 ∧
      evalBodyMarg D envB headVars (inlineFactorAt F_pre F_post R₁.body) σ = ⟨true⟩ := by
  let D : Finset ℤ := {0, 1}
  let head₁ : Access := ⟨"T1", .tensor, [0]⟩
  let accM : Access := ⟨"M", .tensor, [0, 2]⟩
  let accV : Access := ⟨"V", .tensor, [1]⟩
  let R₁ : Rule := ⟨head₁, [[Expr.access accM]]⟩
  let envR : TensorEnv ℝ := fun name _ _ ↦ if name = "T1" then 2 else 1
  let envB : TensorEnv BoolSemiring := fun _ _ _ ↦ ⟨true⟩
  let headVars : Finset Var := {0, 1}
  let σ : Valuation := fun _ ↦ 0
  have hwf : R₁.WellFormed := by
    simp only [Rule.WellFormed, R₁, head₁, accM, Access.fv, Factor.fv, Expr.fv]
    decide
  have hdefR : ∀ σ', evalExpr envR σ' (Expr.access R₁.head) =
      evalBodyMarg D envR R₁.head.fv R₁.body σ' := fun σ' ↦ by
    simp only [evalExpr, evalBodyMarg_cons, evalBodyMarg_nil, add_zero, evalFactorMarg,
      evalFactor_cons, evalFactor_nil, mul_one, envR, R₁, head₁, accM]
    have hset : Factor.fv [Expr.access accM] \ head₁.fv = {2} := by
      simp only [Factor.fv, Expr.fv, Access.fv, accM, head₁]
      decide
    have hcard : Fintype.card (↥(Factor.fv [Expr.access accM] \ head₁.fv) → D) = 2 := by
      rw [hset, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_singleton,
        pow_one]
      rfl
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  have hdefB : ∀ σ', evalExpr envB σ' (Expr.access R₁.head) =
      evalBodyMarg D envB R₁.head.fv R₁.body σ' := fun σ' ↦ by
    simp only [evalExpr, evalBodyMarg_cons, evalBodyMarg_nil, add_zero, evalFactorMarg,
      evalFactor_cons, evalFactor_nil, mul_one, envB, R₁, head₁, accM]
    have hset : Factor.fv [Expr.access accM] \ head₁.fv = {2} := by
      simp only [Factor.fv, Expr.fv, Access.fv, accM, head₁]
      decide
    have hcard : Fintype.card (↥(Factor.fv [Expr.access accM] \ head₁.fv) → D) = 2 := by
      rw [hset, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_singleton,
        pow_one]
      rfl
    rw [Finset.sum_const, Finset.card_univ, hcard]
    rfl
  have hfresh : ∀ G ∈ R₁.body,
      Disjoint (Factor.fv G \ R₁.head.fv) (headVars ∪ Factor.fv ([] ++ [Expr.access accV])) := by
    intro G hG
    simp only [R₁, List.mem_singleton] at hG
    subst hG
    simp [R₁, Factor.fv, Expr.fv, Access.fv, accM, accV, head₁, headVars]
  refine ⟨D, envR, envB, R₁, headVars, [], [Expr.access accV], σ,
    hwf, hdefR, hdefB, hfresh, ?_, ?_⟩
  · rw [substitution_lemma_factor_sound D envR R₁ headVars [] [Expr.access accV] hwf hdefR hfresh]
    simp only [List.nil_append, evalFactorMarg, evalFactor_cons, evalFactor_nil, mul_one,
      evalExpr, envR, R₁, head₁, accV]
    have hempty : Factor.fv [Expr.access head₁, Expr.access accV] \ headVars = ∅ := by
      simp [Factor.fv, Expr.fv, Access.fv, head₁, accV, headVars]
    have hcard : Fintype.card (↥(Factor.fv [Expr.access head₁, Expr.access accV] \ headVars) → D) =
        1 := by
      rw [hempty, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_empty, pow_zero]
    rw [Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  · rw [substitution_lemma_factor_sound D envB R₁ headVars [] [Expr.access accV] hwf hdefB hfresh]
    simp only [List.nil_append, evalFactorMarg, evalFactor_cons, evalFactor_nil, mul_one,
      evalExpr, envB, R₁, head₁, accV]
    have hempty : Factor.fv [Expr.access head₁, Expr.access accV] \ headVars = ∅ := by
      simp [Factor.fv, Expr.fv, Access.fv, head₁, accV, headVars]
    have hcard : Fintype.card (↥(Factor.fv [Expr.access head₁, Expr.access accV] \ headVars) → D) =
        1 := by
      rw [hempty, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, Finset.card_empty, pow_zero]
    rw [Finset.sum_const, Finset.card_univ, hcard]
    rfl

end JointNonVacuityWitnesses

end Papers.arxiv_2211_10482
