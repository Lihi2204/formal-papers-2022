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

public import Papers.arxiv_2205_10348.Serialization
import Mathlib.Tactic.Linarith

/-!
# Memoized Top-Down DP-CEK Abstract Machine over VTG Heaps

This module defines a deterministic memoized top-down dynamic-programming CEK abstract machine
(`DpCekState`, `dpCekStep`, `dpCekRun`) operating directly over acyclic VTG heaps (`List VNode`)
and integer heap addresses, together with finite static tables (`DpTables`), injective heap
embeddings (`HeapEmbed`), node-type containment (`EvalDP.all_node_ty_mem_U`), and disjoint fold
interval decomposition (`EvalDPFold.decomp_intervals`). `DpCekSim.lean` proves its linear-overhead
simulation of `EvalDP`, and `Factorization.lean` compiles it into sequential `RS₁⁻` to establish
Theorem `t:dp:byhand` (`ms.tex:2596-2637`).

## Main definitions

- `FoldDesc`, `DpCekCtrl`, `DpCekFrame`, `DpCekState`, `dpLookup`, `dpCekStep`, `dpCekStepTotal`,
  `dpCekRun`: memoized top-down DP-CEK machine over `List VNode` heaps.
- `polySub`, `DpTables`, `DpCekState.InTable`: finite static closures of expressions, variables,
  folds, and polynomial sub-functors.
- `HeapEmbed`: injective labeled DAG embeddings between acyclic heaps.

## Main results

- `dpCekRun_bounds_le`: linear growth bounds on heap length, environment depth, and memo sizes.
- `EvalDPFold.decomp_intervals`: decomposition of `EvalDPFold` into pairwise-disjoint heap
  allocation intervals.
- `EvalDP.all_node_ty_mem_U`: all heap vertices allocated during a `HasTypeS1In U` derivation
  have ground types in `U.biUnion tyFinset`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### Memoized Top-Down DP-CEK Machine -/

/-- Static descriptor of a `fold_{μP, γ} (λ z. body)` expression. -/
@[ext]
structure FoldDesc : Type where
  /-- Inductive functor `P` of the folded datatype `μP`. -/
  P : PolyF
  /-- Result ground type `γ` of the fold. -/
  γ : NormTy
  /-- Binder variable `z` of the step function `λ z. body`. -/
  z : ℕ
  /-- Body expression of the step function. -/
  body : Expr
  deriving DecidableEq, Repr

/-- Control component of a DP-CEK state over heap addresses. -/
inductive DpCekCtrl : Type
  | expr (e : Expr)
  | val (a : ℕ)
  | foldCall (fd : FoldDesc) (w : ℕ)
  | applyP (fd : FoldDesc) (F : PolyF) (u : ℕ)
  deriving DecidableEq, Repr

/-- Continuation stack frame of the DP-CEK machine. -/
inductive DpCekFrame : Type
  | exprFrame (e : Expr)
  | pair₂ (a₁ : ℕ)
  | popEnv
  | apInj (b : Bool) (F₁ F₂ : PolyF) (γ : NormTy)
  | apPair1 (fd : FoldDesc) (F₁ F₂ : PolyF) (c₂ : ℕ)
  | apPair2 (F₁ F₂ : PolyF) (γ : NormTy) (r₁ : ℕ)
  | foldFinish (fd : FoldDesc) (w : ℕ)
  | foldStore (w : ℕ)
  | foldExit
  deriving DecidableEq, Repr

/-- Full state of the memoized top-down DP-CEK machine. -/
@[ext]
structure DpCekState : Type where
  /-- Growing acyclic VTG heap nodes `[u₀, ..., u_{m-1}]`. -/
  heap : List VNode
  /-- Current control component. -/
  ctrl : DpCekCtrl
  /-- Stack-like variable environment mapping variable IDs to heap addresses. -/
  env : List (ℕ × ℕ)
  /-- Continuation frame stack. -/
  kont : List DpCekFrame
  /-- Stack of active `fold` memoization tables (`wAddr ↦ resAddr`). -/
  memos : List (List (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Association-list lookup matching `eLookupNatS` (`List.find?`). -/
@[expose] def dpLookup (m : List (ℕ × ℕ)) (k : ℕ) : Option ℕ :=
  (m.find? (fun p ↦ p.1 == k)).map Prod.snd

/-- `dpLookup` agrees identically with `Env.lookup`. -/
theorem dpLookup_eq_env_lookup (ρ : Env) (x : ℕ) : dpLookup ρ x = ρ.lookup x := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, r⟩
    simp only [dpLookup, List.find?_cons, Env.lookup_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
      simp only [hne, hxy, ↓reduceIte]
      exact ih

/-- Single deterministic transition of the memoized top-down DP-CEK machine. -/
@[expose] def dpCekStep : DpCekState → Option DpCekState
  | ⟨H, .expr (.var x), ρ, k, ms⟩ =>
    (dpLookup ρ x).map fun a ↦ ⟨H, .val a, ρ, k, ms⟩
  | ⟨H, .expr (.app (.lam z b) e₁), ρ, k, ms⟩ =>
    some ⟨H, .expr e₁, ρ, .exprFrame (.app (.lam z b) e₁) :: k, ms⟩
  | ⟨H, .expr .unit, ρ, k, ms⟩ =>
    some ⟨H ++ [.unit], .val H.length, ρ, k, ms⟩
  | ⟨H, .expr (.pair e₁ e₂), ρ, k, ms⟩ =>
    some ⟨H, .expr e₁, ρ, .exprFrame (.pair e₁ e₂) :: k, ms⟩
  | ⟨H, .expr (.proj b e), ρ, k, ms⟩ =>
    some ⟨H, .expr e, ρ, .exprFrame (.proj b e) :: k, ms⟩
  | ⟨H, .expr (.inj b t₁ t₂ e), ρ, k, ms⟩ =>
    some ⟨H, .expr e, ρ, .exprFrame (.inj b t₁ t₂ e) :: k, ms⟩
  | ⟨H, .expr (.case e₀ x₁ e₁ x₂ e₂), ρ, k, ms⟩ =>
    some ⟨H, .expr e₀, ρ, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k, ms⟩
  | ⟨H, .expr (.constr P e), ρ, k, ms⟩ =>
    some ⟨H, .expr e, ρ, .exprFrame (.constr P e) :: k, ms⟩
  | ⟨H, .expr (.destr P e), ρ, k, ms⟩ =>
    some ⟨H, .expr e, ρ, .exprFrame (.destr P e) :: k, ms⟩
  | ⟨H, .expr (.fold P γ (.lam z b) e₁), ρ, k, ms⟩ =>
    some ⟨H, .expr e₁, ρ, .exprFrame (.fold P γ (.lam z b) e₁) :: k, ms⟩
  | ⟨H, .foldCall fd w, ρ, k, m :: ms'⟩ =>
    match dpLookup m w with
    | some res => some ⟨H, .val res, ρ, k, m :: ms'⟩
    | none =>
      match H[w]? with
      | some (.constr _ c_w) =>
        some ⟨H, .applyP fd fd.P c_w, ρ, .foldFinish fd w :: k, m :: ms'⟩
      | _ => none
  | ⟨H, .applyP fd .id u, ρ, k, ms⟩ =>
    some ⟨H, .foldCall fd u, ρ, k, ms⟩
  | ⟨H, .applyP _ (.const _) u, ρ, k, ms⟩ =>
    some ⟨H, .val u, ρ, k, ms⟩
  | ⟨H, .applyP fd (.sum F₁ F₂) u, ρ, k, ms⟩ =>
    match H[u]? with
    | some (.inj b _ _ c) =>
      some ⟨H, .applyP fd (if b then F₁ else F₂) c, ρ, .apInj b F₁ F₂ fd.γ :: k, ms⟩
    | _ => none
  | ⟨H, .applyP fd (.prod F₁ F₂) u, ρ, k, ms⟩ =>
    match H[u]? with
    | some (.pair _ _ c₁ c₂) =>
      some ⟨H, .applyP fd F₁ c₁, ρ, .apPair1 fd F₁ F₂ c₂ :: k, ms⟩
    | _ => none
  | ⟨H, .val a, ρ, .exprFrame (.app (.lam z b) _) :: k', ms⟩ =>
    some ⟨H, .expr b, (z, a) :: ρ, .popEnv :: k', ms⟩
  | ⟨H, .val a, _ :: ρ', .popEnv :: k', ms⟩ =>
    some ⟨H, .val a, ρ', k', ms⟩
  | ⟨H, .val a, ρ, .exprFrame (.pair _ e₂) :: k', ms⟩ =>
    some ⟨H, .expr e₂, ρ, .pair₂ a :: k', ms⟩
  | ⟨H, .val a, ρ, .pair₂ a₁ :: k', ms⟩ =>
    match H[a₁]?, H[a]? with
    | some nd₁, some nd₂ =>
      some ⟨H ++ [.pair nd₁.ty nd₂.ty a₁ a], .val H.length, ρ, k', ms⟩
    | _, _ => none
  | ⟨H, .val a, ρ, .exprFrame (.proj b _) :: k', ms⟩ =>
    match H[a]? with
    | some (.pair _ _ c₁ c₂) => some ⟨H, .val (if b then c₁ else c₂), ρ, k', ms⟩
    | _ => none
  | ⟨H, .val a, ρ, .exprFrame (.inj b t₁ t₂ _) :: k', ms⟩ =>
    some ⟨H ++ [.inj b t₁ t₂ a], .val H.length, ρ, k', ms⟩
  | ⟨H, .val a, ρ, .exprFrame (.case _ x₁ e₁ x₂ e₂) :: k', ms⟩ =>
    match H[a]? with
    | some (.inj b _ _ c) =>
      some ⟨H, .expr (if b then e₁ else e₂), (if b then x₁ else x₂, c) :: ρ, .popEnv :: k', ms⟩
    | _ => none
  | ⟨H, .val a, ρ, .exprFrame (.constr P _) :: k', ms⟩ =>
    some ⟨H ++ [.constr P a], .val H.length, ρ, k', ms⟩
  | ⟨H, .val a, ρ, .exprFrame (.destr _ _) :: k', ms⟩ =>
    match H[a]? with
    | some (.constr _ c) => some ⟨H, .val c, ρ, k', ms⟩
    | _ => none
  | ⟨H, .val a, ρ, .exprFrame (.fold P γ (.lam z b) _) :: k', ms⟩ =>
    some ⟨H, .foldCall ⟨P, γ, z, b⟩ a, ρ, .foldExit :: k', [] :: ms⟩
  | ⟨H, .val a, ρ, .apInj b F₁ F₂ γ :: k', ms⟩ =>
    some ⟨H ++ [.inj b (F₁.applyNorm γ) (F₂.applyNorm γ) a], .val H.length, ρ, k', ms⟩
  | ⟨H, .val a, ρ, .apPair1 fd F₁ F₂ c₂ :: k', ms⟩ =>
    some ⟨H, .applyP fd F₂ c₂, ρ, .apPair2 F₁ F₂ fd.γ a :: k', ms⟩
  | ⟨H, .val a, ρ, .apPair2 F₁ F₂ γ r₁ :: k', ms⟩ =>
    some ⟨H ++ [.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ a], .val H.length, ρ, k', ms⟩
  | ⟨H, .val a, ρ, .foldFinish fd w :: k', ms⟩ =>
    some ⟨H, .expr fd.body, (fd.z, a) :: ρ, .foldStore w :: k', ms⟩
  | ⟨H, .val a, _ :: ρ', .foldStore w :: k', m :: ms'⟩ =>
    some ⟨H, .val a, ρ', k', ((w, a) :: m) :: ms'⟩
  | ⟨H, .val a, ρ, .foldExit :: k', _ :: ms'⟩ =>
    some ⟨H, .val a, ρ, k', ms'⟩
  | _ => none

/-- Totalized single DP-CEK step (identity on final and stuck states). -/
@[expose] def dpCekStepTotal (s : DpCekState) : DpCekState :=
  (dpCekStep s).getD s

/-- Iterate `dpCekStepTotal` `n` times from `s`. -/
@[expose] def dpCekRun : ℕ → DpCekState → DpCekState
  | 0, s => s
  | n + 1, s => dpCekRun n (dpCekStepTotal s)

/-- Zero steps of `dpCekRun` leave the state unchanged. -/
@[simp] theorem dpCekRun_zero (s : DpCekState) : dpCekRun 0 s = s := rfl

/-- Unfolding one step of `dpCekRun`. -/
@[simp] theorem dpCekRun_succ (n : ℕ) (s : DpCekState) :
    dpCekRun (n + 1) s = dpCekRun n (dpCekStepTotal s) := rfl

/-- Composition of DP-CEK runs. -/
theorem dpCekRun_add (m n : ℕ) (s : DpCekState) :
    dpCekRun (m + n) s = dpCekRun n (dpCekRun m s) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, dpCekRun_succ, dpCekRun_succ, ih]

/-- Final value states `(H, .val a, ρ, [], ms)` are fixed points of `dpCekStepTotal`. -/
@[simp] theorem dpCekStepTotal_final (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ))
    (ms : List (List (ℕ × ℕ))) :
    dpCekStepTotal ⟨H, .val a, ρ, [], ms⟩ = ⟨H, .val a, ρ, [], ms⟩ := rfl

/-- Final states are fixed points of `dpCekRun`. -/
@[simp] theorem dpCekRun_final (n : ℕ) (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ))
    (ms : List (List (ℕ × ℕ))) :
    dpCekRun n ⟨H, .val a, ρ, [], ms⟩ = ⟨H, .val a, ρ, [], ms⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dpCekRun_succ, ih]

private theorem dpCekRun_of_step_eq_self {s : DpCekState} (h : dpCekStepTotal s = s) :
    ∀ d : ℕ, dpCekRun d s = s
  | 0 => rfl
  | d + 1 => by rw [dpCekRun_succ, h]; exact dpCekRun_of_step_eq_self h d

/-- Along any terminating DP-CEK run reaching a final state, every step `t` is either active
(`t < n` and `dpCekStep (dpCekRun t s₀) = some (dpCekRun (t + 1) s₀)`) or already final. -/
theorem dpCekRun_step_or_final {s₀ : DpCekState} {n : ℕ} {H_f : List VNode} {a_f : ℕ}
    {ρ_f : List (ℕ × ℕ)} {ms_f : List (List (ℕ × ℕ))}
    (hrun : dpCekRun n s₀ = ⟨H_f, .val a_f, ρ_f, [], ms_f⟩) (t : ℕ) :
    (t < n ∧ dpCekStep (dpCekRun t s₀) = some (dpCekRun (t + 1) s₀)) ∨
    dpCekRun t s₀ = ⟨H_f, .val a_f, ρ_f, [], ms_f⟩ := by
  by_cases htn : t < n
  · cases hs : dpCekStep (dpCekRun t s₀) with
    | some s' =>
      left; refine ⟨htn, ?_⟩
      have hsucc : dpCekRun (t + 1) s₀ = dpCekStepTotal (dpCekRun t s₀) := by
        rw [dpCekRun_add]; rfl
      rw [hsucc, dpCekStepTotal, hs]; rfl
    | none =>
      right
      have hfix : dpCekStepTotal (dpCekRun t s₀) = dpCekRun t s₀ := by simp [dpCekStepTotal, hs]
      have hreach := dpCekRun_of_step_eq_self hfix (n - t)
      rw [← dpCekRun_add, show t + (n - t) = n by omega, hrun] at hreach
      exact hreach.symm
  · right
    have hsplit : t = n + (t - n) := by omega
    rw [hsplit, dpCekRun_add, hrun, dpCekRun_final]

/-! ### Linear Growth Bounds of `dpCekRun` -/

/-- Maximum length of any memo list on the memo stack. -/
@[expose] def maxMemoLen : List (List (ℕ × ℕ)) → ℕ
  | [] => 0
  | m :: ms => max m.length (maxMemoLen ms)

/-- Every single DP-CEK step increases heap length, env length, and `maxMemoLen` by at most `1`. -/
theorem dpCekStepTotal_growth_le (s : DpCekState) :
    (dpCekStepTotal s).heap.length ≤ s.heap.length + 1 ∧
    (dpCekStepTotal s).env.length ≤ s.env.length + 1 ∧
    maxMemoLen (dpCekStepTotal s).memos ≤ maxMemoLen s.memos + 1 := by
  rcases s with ⟨H, ctrl, ρ, k, ms⟩
  cases ctrl with
  | expr e =>
    cases e with
    | var x =>
      cases hlu : dpLookup ρ x <;> simp [dpCekStepTotal, dpCekStep, hlu]
    | app f e₁ => cases f <;> simp [dpCekStepTotal, dpCekStep]
    | fold P γ f e₁ => cases f <;> simp [dpCekStepTotal, dpCekStep]
    | _ => simp [dpCekStepTotal, dpCekStep]
  | foldCall fd w =>
    cases ms with
    | nil => simp [dpCekStepTotal, dpCekStep]
    | cons m ms' =>
      cases hlu : dpLookup m w with
      | some res => simp [dpCekStepTotal, dpCekStep, hlu]
      | none =>
        cases hnd : H[w]? with
        | none => simp [dpCekStepTotal, dpCekStep, hlu, hnd]
        | some nd => cases nd <;> simp [dpCekStepTotal, dpCekStep, hlu, hnd]
  | applyP fd F u =>
    cases F with
    | id => simp [dpCekStepTotal, dpCekStep]
    | const _ => simp [dpCekStepTotal, dpCekStep]
    | sum F₁ F₂ =>
      cases hnd : H[u]? with
      | none => simp [dpCekStepTotal, dpCekStep, hnd]
      | some nd => cases nd <;> simp [dpCekStepTotal, dpCekStep, hnd]
    | prod F₁ F₂ =>
      cases hnd : H[u]? with
      | none => simp [dpCekStepTotal, dpCekStep, hnd]
      | some nd => cases nd <;> simp [dpCekStepTotal, dpCekStep, hnd]
  | val a =>
    cases k with
    | nil => simp [dpCekStepTotal, dpCekStep]
    | cons fr rest =>
      cases fr with
      | exprFrame e =>
        cases e with
        | app f e₁ => cases f <;> simp [dpCekStepTotal, dpCekStep]
        | pair _ _ => simp [dpCekStepTotal, dpCekStep]
        | proj b _ =>
          cases hnd : H[a]? with
          | none => simp [dpCekStepTotal, dpCekStep, hnd]
          | some nd => cases nd <;> simp [dpCekStepTotal, dpCekStep, hnd]
        | inj _ _ _ _ => simp [dpCekStepTotal, dpCekStep]
        | case _ _ _ _ _ =>
          cases hnd : H[a]? with
          | none => simp [dpCekStepTotal, dpCekStep, hnd]
          | some nd => cases nd <;> simp [dpCekStepTotal, dpCekStep, hnd]
        | constr _ _ => simp [dpCekStepTotal, dpCekStep]
        | destr _ _ =>
          cases hnd : H[a]? with
          | none => simp [dpCekStepTotal, dpCekStep, hnd]
          | some nd => cases nd <;> simp [dpCekStepTotal, dpCekStep, hnd]
        | fold P γ f e₁ =>
          cases f <;> simp [dpCekStepTotal, dpCekStep, maxMemoLen]
        | _ => simp [dpCekStepTotal, dpCekStep]
      | pair₂ a₁ =>
        cases h1 : H[a₁]? <;> cases h2 : H[a]? <;> simp [dpCekStepTotal, dpCekStep, h1, h2]
      | popEnv =>
        cases ρ with
        | nil => simp [dpCekStepTotal, dpCekStep]
        | cons _ _ => simp [dpCekStepTotal, dpCekStep]; omega
      | apInj _ _ _ _ => simp [dpCekStepTotal, dpCekStep]
      | apPair1 _ _ _ _ => simp [dpCekStepTotal, dpCekStep]
      | apPair2 _ _ _ _ => simp [dpCekStepTotal, dpCekStep]
      | foldFinish _ _ => simp [dpCekStepTotal, dpCekStep]
      | foldStore w =>
        cases ρ with
        | nil => simp [dpCekStepTotal, dpCekStep]
        | cons _ _ =>
          cases ms with
          | nil => simp [dpCekStepTotal, dpCekStep]
          | cons m ms' => simp [dpCekStepTotal, dpCekStep, maxMemoLen]; omega
      | foldExit =>
        cases ms with
        | nil => simp [dpCekStepTotal, dpCekStep]
        | cons m ms' => simp [dpCekStepTotal, dpCekStep, maxMemoLen]; omega

/-- After `t` DP-CEK steps, heap length, env length, and `maxMemoLen` each grow by at most `t`. -/
theorem dpCekRun_bounds_le (t : ℕ) (s : DpCekState) :
    (dpCekRun t s).heap.length ≤ s.heap.length + t ∧
    (dpCekRun t s).env.length ≤ s.env.length + t ∧
    maxMemoLen (dpCekRun t s).memos ≤ maxMemoLen s.memos + t := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [dpCekRun_succ]
    obtain ⟨h1, h2, h3⟩ := dpCekStepTotal_growth_le s
    obtain ⟨i1, i2, i3⟩ := ih (dpCekStepTotal s)
    omega

/-! ### Static Closures (`DpTables`) and State Invariant (`InTable`) -/

/-- All sub-functors of a polynomial functor `P`. -/
@[expose] def polySub : PolyF → List PolyF
  | .id => [.id]
  | .const c => [.const c]
  | .sum F₁ F₂ => .sum F₁ F₂ :: (polySub F₁ ++ polySub F₂)
  | .prod F₁ F₂ => .prod F₁ F₂ :: (polySub F₁ ++ polySub F₂)

/-- Every `PolyF` belongs to its own `polySub`. -/
theorem mem_polySub_self (F : PolyF) : F ∈ polySub F := by
  cases F <;> simp [polySub]

/-- Transitivity of `polySub`. -/
theorem polySub_subset_of_mem {F₁ F₂ : PolyF} (h : F₁ ∈ polySub F₂) :
    ∀ G ∈ polySub F₁, G ∈ polySub F₂ := by
  induction F₂ using PolyF.recOn' with
  | id | const _ =>
    simp only [polySub, List.mem_singleton] at h; subst h; exact fun _ hg ↦ hg
  | sum A B iha ihb | prod A B iha ihb =>
    simp only [polySub, List.mem_cons, List.mem_append] at h
    rcases h with rfl | ha | hb
    · exact fun _ hg ↦ hg
    · exact fun G hG ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (iha ha G hG))
    · exact fun G hG ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (ihb hb G hG))

/-- Extract all `FoldDesc`s appearing in a list of expressions. -/
@[expose] def foldsOfExprs : List Expr → List FoldDesc
  | [] => []
  | .fold P γ (.lam z b) _ :: rest => ⟨P, γ, z, b⟩ :: foldsOfExprs rest
  | _ :: rest => foldsOfExprs rest

/-- Every `.fold P γ (.lam z b) e₁ ∈ es` yields `⟨P, γ, z, b⟩ ∈ foldsOfExprs es`. -/
theorem mem_foldsOfExprs {es : List Expr} {P : PolyF} {γ : NormTy} {z : ℕ} {b e₁ : Expr}
    (h : Expr.fold P γ (.lam z b) e₁ ∈ es) : ⟨P, γ, z, b⟩ ∈ foldsOfExprs es := by
  induction es with
  | nil => cases h
  | cons e rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · simp [foldsOfExprs]
    · cases e with
      | fold P' γ' f' _ =>
        cases f' with
        | lam _ _ => exact List.mem_cons_of_mem _ (ih hrest)
        | _ => exact ih hrest
      | _ => exact ih hrest

/-- Every `fd ∈ foldsOfExprs es` arises from some `.fold fd.P fd.γ (.lam fd.z fd.body) e₁ ∈ es`. -/
theorem foldsOfExprs_mem {es : List Expr} {fd : FoldDesc} (h : fd ∈ foldsOfExprs es) :
    ∃ e₁, Expr.fold fd.P fd.γ (.lam fd.z fd.body) e₁ ∈ es := by
  induction es with
  | nil => simp [foldsOfExprs] at h
  | cons e rest ih =>
    cases e with
    | fold P' γ' f' e₁' =>
      cases f' with
      | lam z' b' =>
        simp only [foldsOfExprs, List.mem_cons] at h
        rcases h with rfl | hrest
        · exact ⟨e₁', List.mem_cons_self⟩
        · obtain ⟨e₁, hm⟩ := ih hrest; exact ⟨e₁, List.mem_cons_of_mem _ hm⟩
      | _ =>
        obtain ⟨e₁, hm⟩ := ih h; exact ⟨e₁, List.mem_cons_of_mem _ hm⟩
    | _ =>
      obtain ⟨e₁, hm⟩ := ih h; exact ⟨e₁, List.mem_cons_of_mem _ hm⟩

/-- Static finite tables built from a closed `S₁⁻` function `λ x₁. body`. -/
@[ext]
structure DpTables : Type where
  /-- All subexpressions of `body` (head is `body`). -/
  exprs : List Expr
  /-- All variable identifiers (`x₁` at head). -/
  vars : List ℕ
  /-- All fold descriptors appearing in `exprs`. -/
  folds : List FoldDesc
  /-- All `(F, γ)` pairs for `fd ∈ folds` and `F ∈ polySub fd.P`. -/
  polys : List (PolyF × NormTy)
  deriving DecidableEq, Repr

/-- Build canonical non-empty `DpTables` from a top-level `λ x₁. body`. -/
@[expose] def mkDpTables (x₁ : ℕ) (body : Expr) : DpTables :=
  let exprs := exprSub body
  let vars := varClosure x₁ exprs
  let folds := foldsOfExprs exprs
  let polys := folds.flatMap fun fd ↦ (polySub fd.P).map fun F ↦ (F, fd.γ)
  ⟨exprs, vars, folds, polys⟩

/-- Membership invariant for a single `DpCekFrame` relative to `tbl` and heap length `n`. -/
@[expose] def DpCekFrame.InTable (tbl : DpTables) (n : ℕ) : DpCekFrame → Prop
  | .exprFrame e => e ∈ tbl.exprs
  | .pair₂ a₁ => a₁ < n
  | .popEnv => True
  | .apInj _ F₁ F₂ γ => (PolyF.sum F₁ F₂, γ) ∈ tbl.polys
  | .apPair1 fd F₁ F₂ c₂ => fd ∈ tbl.folds ∧ (PolyF.prod F₁ F₂, fd.γ) ∈ tbl.polys ∧ c₂ < n
  | .apPair2 F₁ F₂ γ r₁ => (PolyF.prod F₁ F₂, γ) ∈ tbl.polys ∧ r₁ < n
  | .foldFinish fd w => fd ∈ tbl.folds ∧ w < n
  | .foldStore w => w < n
  | .foldExit => True

/-- `DpCekFrame.InTable` is monotone in heap length `n`. -/
theorem DpCekFrame.InTable.mono {tbl : DpTables} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {fr : DpCekFrame}
    (h : fr.InTable tbl n₁) : fr.InTable tbl n₂ := by
  cases fr with
  | exprFrame _ | popEnv | apInj _ _ _ _ | foldExit => exact h
  | pair₂ _ | foldStore _ => exact Nat.lt_of_lt_of_le h hle
  | apPair1 _ _ _ _ => exact ⟨h.1, h.2.1, Nat.lt_of_lt_of_le h.2.2 hle⟩
  | apPair2 _ _ _ _ | foldFinish _ _ => exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hle⟩

/-- Membership and heap-acyclicity invariant for a `DpCekState`. -/
@[expose] def DpCekState.InTable (tbl : DpTables) (U_all : Finset NormTy) (s : DpCekState) : Prop :=
  (∃ H : Heap, s.heap = H.nodes ∧ ∀ nd ∈ s.heap, nd.ty ∈ U_all) ∧
  (match s.ctrl with
    | .expr e => e ∈ tbl.exprs
    | .val a => a < s.heap.length
    | .foldCall fd w => fd ∈ tbl.folds ∧ w < s.heap.length
    | .applyP fd F u => fd ∈ tbl.folds ∧ (F, fd.γ) ∈ tbl.polys ∧ u < s.heap.length) ∧
  (∀ p ∈ s.env, p.1 ∈ tbl.vars ∧ p.2 < s.heap.length) ∧
  (∀ fr ∈ s.kont, fr.InTable tbl s.heap.length) ∧
  (∀ m ∈ s.memos, ∀ p ∈ m, p.1 < s.heap.length ∧ p.2 < s.heap.length)

/-! ### `EvalDP` Node-Type Containment and `EvalDPFold` Disjoint Intervals -/

/-- Every vertex allocated by `applyPHeap` has type in `U_all` when `polyFinset F γ ⊆ U`. -/
theorem Heap.applyPHeap_all_node_ty_mem_U {U U_all : Finset NormTy}
    (hU : ∀ t ∈ U, tyFinset t ⊆ U_all)
    {H_src H H' : Heap} {F : PolyF} {γ : NormTy} {memo : ℕ → ℕ} {u r : ℕ}
    (hF : polyFinset F γ ⊆ U)
    (hH : ∀ nd ∈ H.nodes, nd.ty ∈ U_all)
    (happ : H_src.applyPHeap F γ memo u H = some (H', r)) :
    ∀ nd ∈ H'.nodes, nd.ty ∈ U_all := by
  induction F using PolyF.recOn' generalizing u H H' r with
  | id =>
    rw [Heap.applyPHeap_id] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hHeq _; subst hHeq; exact hH
  | const _ =>
    rw [Heap.applyPHeap_const] at happ
    split_ifs at happ with hlt
    injection happ with heq; injection heq with hHeq _; subst hHeq; exact hH
  | prod F₁ F₂ ih₁ ih₂ =>
    rw [Heap.applyPHeap_prod] at happ
    cases hnd : H_src.nodes[u]? with
    | none => rw [hnd] at happ; simp at happ
    | some nd =>
      rw [hnd] at happ
      cases nd with
      | pair t₁ t₂ c₁ c₂ =>
        dsimp only at happ
        cases ha₁ : H_src.applyPHeap F₁ γ memo c₁ H with
        | none => rw [ha₁] at happ; simp at happ
        | some p₁ =>
          rcases p₁ with ⟨H₁, r₁⟩; rw [ha₁] at happ; dsimp only at happ
          cases ha₂ : H_src.applyPHeap F₂ γ memo c₂ H₁ with
          | none => rw [ha₂] at happ; simp at happ
          | some p₂ =>
            rcases p₂ with ⟨H₂, r₂⟩; rw [ha₂] at happ; dsimp only at happ
            split_ifs at happ with h1 h2
            injection happ with heq; injection heq with hHeq _; subst hHeq
            have hF₁ : polyFinset F₁ γ ⊆ U := fun t ht ↦ hF (by simp [polyFinset, ht])
            have hF₂ : polyFinset F₂ γ ⊆ U := fun t ht ↦ hF (by simp [polyFinset, ht])
            have hH₂ := ih₂ hF₂ (ih₁ hF₁ hH ha₁) ha₂
            intro nd' hnd'
            simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd'
            rcases hnd' with hm | rfl
            · exact hH₂ nd' hm
            · exact hU _ (hF (by simp [polyFinset])) (mem_tyFinset_self _)
      | _ => simp at happ
  | sum F₁ F₂ ih₁ ih₂ =>
    rw [Heap.applyPHeap_sum] at happ
    cases hnd : H_src.nodes[u]? with
    | none => rw [hnd] at happ; simp at happ
    | some nd =>
      rw [hnd] at happ
      cases nd with
      | inj b t₁ t₂ c =>
        have hF₁ : polyFinset F₁ γ ⊆ U := fun t ht ↦ hF (by simp [polyFinset, ht])
        have hF₂ : polyFinset F₂ γ ⊆ U := fun t ht ↦ hF (by simp [polyFinset, ht])
        cases b with
        | true =>
          dsimp only at happ
          cases ha : H_src.applyPHeap F₁ γ memo c H with
          | none => rw [ha] at happ; simp at happ
          | some p =>
            rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
            split_ifs at happ with h1
            injection happ with heq; injection heq with hHeq _; subst hHeq
            have hH₁ := ih₁ hF₁ hH ha
            intro nd' hnd'
            simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd'
            rcases hnd' with hm | rfl
            · exact hH₁ nd' hm
            · exact hU _ (hF (by simp [polyFinset])) (mem_tyFinset_self _)
        | false =>
          dsimp only at happ
          cases ha : H_src.applyPHeap F₂ γ memo c H with
          | none => rw [ha] at happ; simp at happ
          | some p =>
            rcases p with ⟨H₁, r₁⟩; rw [ha] at happ; dsimp only at happ
            split_ifs at happ with h1
            injection happ with heq; injection heq with hHeq _; subst hHeq
            have hH₁ := ih₂ hF₂ hH ha
            intro nd' hnd'
            simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd'
            rcases hnd' with hm | rfl
            · exact hH₁ nd' hm
            · exact hU _ (hF (by simp [polyFinset])) (mem_tyFinset_self _)
      | _ => simp at happ

/-- Every vertex allocated during a `HasTypeS1In U` `EvalDP` derivation has ground type in
`U_all = U.biUnion tyFinset`. -/
theorem EvalDP.all_node_ty_mem_U {U U_all : Finset NormTy}
    (hU : ∀ t ∈ U, tyFinset t ⊆ U_all)
    {Γ : Ctx NormTy} {e : Expr} {γ : NormTy} (ht : HasTypeS1In U Γ e (.ground γ))
    {H H' : Heap} {θ : Env} {r c : ℕ}
    (hwt : Env.WellTyped H Γ θ) (hH : ∀ nd ∈ H.nodes, nd.ty ∈ U_all)
    (he : EvalDP e θ H r H' c) :
    ∀ nd ∈ H'.nodes, nd.ty ∈ U_all := by
  suffices hgen : ∀ {Γ : Ctx NormTy} {e : Expr} {τ : S1Ty}, HasTypeS1In U Γ e τ →
      match τ with
      | .ground γ =>
        ∀ {H H' : Heap} {θ : Env} {r c : ℕ},
          Env.WellTyped H Γ θ → (∀ nd ∈ H.nodes, nd.ty ∈ U_all) →
          EvalDP e θ H r H' c → ∀ nd ∈ H'.nodes, nd.ty ∈ U_all
      | .arrow γ₁ γ₀ =>
        ∃ x body, e = .lam x body ∧
          ∀ {H H' : Heap} {θ : Env} {r₁ r c : ℕ},
            Env.WellTyped H Γ θ → H.HasType r₁ γ₁ → (∀ nd ∈ H.nodes, nd.ty ∈ U_all) →
            EvalDP body (θ.extend x r₁) H r H' c → ∀ nd ∈ H'.nodes, nd.ty ∈ U_all by
    exact hgen ht hwt hH he
  intro Γ e τ hder
  induction hder with
  | var _ _ _ =>
    intro H H' θ r c _ hH he; cases he; exact hH
  | @lam _ x γ₁ _ body _ _ _ ih =>
    exact ⟨x, body, rfl, fun hwt hr₁ hH he ↦ ih (hwt.extend x hr₁) hH he⟩
  | @app _ _ _ _ _ _ ha ihf iha =>
    obtain ⟨x, body, rfl, hfn⟩ := ihf
    intro H H' θ r c hwt hH he
    cases he with
    | app h₁ h₂ =>
      exact hfn (hwt.mono h₁.prefix_le) (EvalDP.hasType_S1 ha.toS1 hwt h₁) (iha hwt hH h₁) h₂
  | unit hm =>
    intro H H' θ r c _ hH he
    cases he with
    | unit =>
      intro nd hnd
      simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with h1 | rfl
      · exact hH nd h1
      · exact hU _ hm (mem_tyFinset_self _)
  | pair hm he₁ he₂ ih₁ ih₂ =>
    intro H H' θ r c hwt hH he
    cases he with
    | @pair _ _ _ _ r₁ H₁ _ r₂ H₂ _ h₁ h₂ hr₁ hr₂ =>
      have ht₁ := (EvalDP.hasType_S1 he₁.toS1 hwt h₁).mono h₂.prefix_le
      have ht₂ := EvalDP.hasType_S1 he₂.toS1 (hwt.mono h₁.prefix_le) h₂
      have hH₂ := ih₂ (hwt.mono h₁.prefix_le) (ih₁ hwt hH h₁) h₂
      intro nd hnd
      simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with h1 | rfl
      · exact hH₂ nd h1
      · simp only [VNode.ty_pair,
          H₂.nodeTy_eq_of_hasType ht₁, H₂.nodeTy_eq_of_hasType ht₂]
        exact hU _ hm (mem_tyFinset_self _)
  | proj _ _ _ ih =>
    intro H H' θ r c hwt hH he; cases he with | proj h₁ _ => exact ih hwt hH h₁
  | inj _ _ hm _ ih =>
    intro H H' θ r c hwt hH he
    cases he with
    | inj h₁ _ =>
      have hH₁ := ih hwt hH h₁
      intro nd hnd
      simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with h1 | rfl
      · exact hH₁ nd h1
      · exact hU _ hm (mem_tyFinset_self _)
  | @case _ _ x₁ _ x₂ _ γ₁ γ₂ _ _ _ h₀ _ _ ih₀ ih₁ ih₂ =>
    intro H H' θ r c hwt hH he
    cases he with
    | @case _ _ _ _ _ _ _ r₀ H₀ _ b t₁ t₂ a _ _ _ he₀ hnd he_b =>
      have hH₀ := ih₀ hwt hH he₀
      have ht₀ := EvalDP.hasType_S1 h₀.toS1 hwt he₀
      have hr₀ := ht₀.lt_len
      rw [H₀.hasType_eq hr₀] at ht₀
      rw [List.getElem?_eq_getElem hr₀] at hnd
      injection hnd with hnd'; rw [hnd'] at ht₀
      cases b with
      | true =>
        simp only [↓reduceIte, NormTy.sum.injEq] at ht₀ he_b
        exact ih₁ ((hwt.mono he₀.prefix_le).extend x₁ (ht₀.1.1 ▸ ht₀.2)) hH₀ he_b
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, NormTy.sum.injEq] at ht₀ he_b
        exact ih₂ ((hwt.mono he₀.prefix_le).extend x₂ (ht₀.1.2 ▸ ht₀.2)) hH₀ he_b
  | constr _ hm _ ih =>
    intro H H' θ r c hwt hH he
    cases he with
    | constr h₁ _ =>
      have hH₁ := ih hwt hH h₁
      intro nd hnd
      simp only [Heap.nodes_push, List.mem_append, List.mem_singleton] at hnd
      rcases hnd with h1 | rfl
      · exact hH₁ nd h1
      · exact hU _ hm (mem_tyFinset_self _)
  | destr _ _ ih =>
    intro H H' θ r c hwt hH he; cases he with | destr h₁ _ => exact ih hwt hH h₁
  | @fold Γ₀ P z e₀ e₁ γ _ _ hpoly hstep he₁ ih₀ ih₁ =>
    obtain ⟨z', e₀', heq, hfn⟩ := ih₀
    injection heq with hz he₀'; subst hz; subst he₀'
    intro H H' θ r c hwt hH he
    cases he with
    | @fold _ _ _ _ _ _ _ r₁ H₁ _ memo H₂ _ h₁ hfold _ =>
      have ht₁ := EvalDP.hasType_S1 he₁.toS1 hwt h₁
      have hH₁ := ih₁ hwt hH h₁
      have hstep_b : HasTypeS1 (Γ₀.extend z (P.applyNorm γ)) e₀ (.ground γ) := by
        cases hstep.toS1 with | lam _ hb => exact hb
      have hloop : ∀ (ws : List ℕ) (Hc H_fin : Heap) (memo_i memo_f : ℕ → ℕ) (cf : ℕ),
          H₁.Prefix Hc → ws.Pairwise (· < ·) →
          (∀ w ∈ ws, w ∈ H₁.recNodes P r₁) →
          (∀ u ∈ H₁.recNodes P r₁, u ∉ ws → Hc.HasType (memo_i u) γ) →
          (∀ nd ∈ Hc.nodes, nd.ty ∈ U_all) →
          EvalDPFold H₁ P γ z e₀ θ ws Hc memo_i memo_f H_fin cf →
          ∀ nd ∈ H_fin.nodes, nd.ty ∈ U_all := by
        intro ws
        induction ws with
        | nil =>
          intro Hc H_fin _ _ _ _ _ _ _ hHc hf; cases hf; exact hHc
        | cons w rest ihws =>
          intro Hc H_fin memo_i memo_f cf hsrc hpw hsub hinv hHc hf
          rw [List.pairwise_cons] at hpw
          cases hf with
          | @cons _ _ _ _ _ _ _ _ _ _ H_arg r_arg H_next r_w _ _ _ _ c_w
              hnd happ hst hrest =>
            obtain ⟨hw_ty, c_w', hnd', hch_spec⟩ := H₁.recNodes_spec ht₁ w (hsub w (by simp))
            rw [hnd] at hnd'; injection hnd' with h1'; injection h1' with _ h1'; subst h1'
            have hw_lt := hw_ty.lt_len
            have hcw_ty : H₁.HasType c_w (P.applyNorm (.mu P)) := by
              have h := hw_ty; rw [H₁.hasType_eq hw_lt] at h
              rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
              rw [hnd] at h; exact h.2
            have hch_ty : ∀ q ∈ H₁.polyIdChildren P c_w, Hc.HasType (memo_i q) γ := fun q hq ↦ by
              obtain ⟨hqw, hqmem⟩ := hch_spec q hq
              exact hinv q hqmem (by
                simp only [List.mem_cons, not_or]
                exact ⟨Nat.ne_of_lt hqw, fun hm ↦ by have := hpw.1 q hm; omega⟩)
            obtain ⟨H_arg', r_arg', happ', hp_arg, ht_arg, _, _⟩ :=
              H₁.applyPHeap_spec hsrc hcw_ty hch_ty
            rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
            subst hHa; subst hra
            have hH_arg := Heap.applyPHeap_all_node_ty_mem_U hU hpoly hHc happ
            have hp_H_arg := Heap.prefix_trans h₁.prefix_le (Heap.prefix_trans hsrc hp_arg)
            have hH_next := hfn (hwt.mono hp_H_arg) ht_arg hH_arg hst
            have ht_w := EvalDP.hasType_S1 hstep_b ((hwt.mono hp_H_arg).extend z ht_arg) hst
            have hp_step := Heap.prefix_trans hp_arg hst.prefix_le
            exact ihws H_next H_fin (Function.update memo_i w r_w) memo_f _
              (Heap.prefix_trans hsrc hp_step) hpw.2 (fun u hu ↦ hsub u (by simp [hu]))
              (fun u humem hunot ↦ by
                by_cases huw : u = w
                · subst huw; rw [Function.update_self]; exact ht_w
                · rw [Function.update_of_ne huw]
                  exact (hinv u humem (by simp [huw, hunot])).mono hp_step)
              hH_next hrest
      exact hloop ((H₁.recNodes P r₁).sort (· ≤ ·)) H₁ H' (fun _ ↦ 0) memo _
        (Heap.prefix_refl _) (sort_pairwise_lt _) (fun w hw ↦ (Finset.mem_sort _).mp hw)
        (fun u hu hnot ↦ absurd ((Finset.mem_sort _).mpr hu) hnot) hH₁ hfold

/-- Decomposition of `EvalDPFold` into per-vertex `EvalDP` steps with pairwise-disjoint heap
allocation intervals `[(H_bef w).len, (H_next w).len)`. -/
theorem EvalDPFold.decomp_intervals
    {H_src : Heap} {P : PolyF} {γ : NormTy} {z : ℕ} {e₀ : Expr} {θ : Env}
    {r₁ : ℕ} {ws : List ℕ} {H_cur H_fin : Heap} {memo_i memo_f : ℕ → ℕ} {c : ℕ}
    (hf : EvalDPFold H_src P γ z e₀ θ ws H_cur memo_i memo_f H_fin c)
    (hpw : ws.Pairwise (· < ·))
    (hr₁ : H_src.HasType r₁ (.mu P))
    (hsrc : H_src.Prefix H_cur)
    (hsub : ∀ w ∈ ws, w ∈ H_src.recNodes P r₁)
    (hinv : ∀ u ∈ H_src.recNodes P r₁, u ∉ ws → H_cur.HasType (memo_i u) γ)
    (hty_step : ∀ {H_a H_n : Heap} {r_a r_w c_s : ℕ},
      H_src.Prefix H_a → H_a.HasType r_a (P.applyNorm γ) →
      EvalDP e₀ (θ.extend z r_a) H_a r_w H_n c_s → H_n.HasType r_w γ) :
    ∃ (stepCost : ℕ → ℕ) (H_bef H_arg H_next : ℕ → Heap) (r_arg r_w : ℕ → ℕ)
      (memo_bef : ℕ → ℕ → ℕ),
      c = (ws.map fun w ↦ 1 + stepCost w).sum ∧
      (∀ w ∈ ws,
        H_cur.Prefix (H_bef w) ∧ (H_bef w).Prefix (H_arg w) ∧
        (H_arg w).Prefix (H_next w) ∧ (H_next w).Prefix H_fin ∧
        (∃ c_w, H_src.nodes[w]? = some (.constr P c_w) ∧
          H_src.HasType c_w (P.applyNorm (.mu P)) ∧
          (∀ q ∈ H_src.polyIdChildren P c_w,
            memo_bef w q = memo_f q ∧ (H_bef w).HasType (memo_bef w q) γ) ∧
          H_src.applyPHeap P γ (memo_bef w) c_w (H_bef w) = some (H_arg w, r_arg w)) ∧
        (H_arg w).HasType (r_arg w) (P.applyNorm γ) ∧
        EvalDP e₀ (θ.extend z (r_arg w)) (H_arg w) (r_w w) (H_next w) (stepCost w) ∧
        memo_f w = r_w w) ∧
      (∀ w₁ ∈ ws, ∀ w₂ ∈ ws, w₁ < w₂ → (H_next w₁).len ≤ (H_bef w₂).len) := by
  induction ws generalizing H_cur memo_i c with
  | nil =>
    cases hf with
    | nil =>
      exact ⟨fun _ ↦ 0, fun _ ↦ H_fin, fun _ ↦ H_fin, fun _ ↦ H_fin, fun _ ↦ 0, fun _ ↦ 0,
        fun _ _ ↦ 0, rfl, fun _ h ↦ False.elim (List.not_mem_nil h),
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons w rest ih =>
    rw [List.pairwise_cons] at hpw
    cases hf with
    | @cons _ _ _ _ _ _ _ _ _ _ H_arg_w r_arg_w H_next_w r_w_w c_step _ _ c_rest c_w
        hnd happ hst hrest =>
      have hw_mem : w ∈ H_src.recNodes P r₁ := hsub w (by simp)
      obtain ⟨hw_ty, c_w', hnd', hch_spec⟩ := H_src.recNodes_spec hr₁ w hw_mem
      rw [hnd] at hnd'; injection hnd' with h1'; injection h1' with _ h1'; subst h1'
      have hw_lt := hw_ty.lt_len
      have hcw_ty : H_src.HasType c_w (P.applyNorm (.mu P)) := by
        have h := hw_ty; rw [H_src.hasType_eq hw_lt] at h
        rw [List.getElem?_eq_getElem hw_lt, Option.some.injEq] at hnd
        rw [hnd] at h; exact h.2
      have hch_ty : ∀ q ∈ H_src.polyIdChildren P c_w, H_cur.HasType (memo_i q) γ := fun q hq ↦ by
        obtain ⟨hqw, hqmem⟩ := hch_spec q hq
        exact hinv q hqmem (by
          simp only [List.mem_cons, not_or]
          exact ⟨Nat.ne_of_lt hqw, fun hm ↦ by have := hpw.1 q hm; omega⟩)
      obtain ⟨H_arg', r_arg', happ', hp_arg, ht_arg, _, _⟩ :=
        H_src.applyPHeap_spec hsrc hcw_ty hch_ty
      rw [happ] at happ'; injection happ' with heq2; injection heq2 with hHa hra
      subst hHa; subst hra
      have ht_w : H_next_w.HasType r_w_w γ :=
        hty_step (Heap.prefix_trans hsrc hp_arg) ht_arg hst
      have hp_step := Heap.prefix_trans hp_arg hst.prefix_le
      obtain ⟨hp_rest, _, hmemo_out⟩ := EvalDP.prefix_and_root_mutual.2 hrest
      obtain ⟨sc_r, Hb_r, Ha_r, Hn_r, ra_r, rw_r, mb_r, hsum_r, hall_r, hdisj_r⟩ :=
        ih hrest hpw.2 (Heap.prefix_trans hsrc hp_step) (fun u hu ↦ hsub u (by simp [hu]))
          (fun u humem hunot ↦ by
            by_cases huw : u = w
            · subst huw; rw [Function.update_self]; exact ht_w
            · rw [Function.update_of_ne huw]
              exact (hinv u humem (by simp [huw, hunot])).mono hp_step)
      have hw_not_rest : w ∉ rest := fun hm ↦ by have := hpw.1 w hm; omega
      have hmf_w : memo_f w = r_w_w := by
        rw [hmemo_out w hw_not_rest, Function.update_self]
      refine ⟨Function.update sc_r w c_step,
        Function.update Hb_r w H_cur,
        Function.update Ha_r w H_arg_w,
        Function.update Hn_r w H_next_w,
        Function.update ra_r w r_arg_w,
        Function.update rw_r w r_w_w,
        Function.update mb_r w memo_i, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, Function.update_self]
        have hmap : rest.map (fun u ↦ 1 + Function.update sc_r w c_step u) =
            rest.map (fun u ↦ 1 + sc_r u) :=
          List.map_congr_left fun u hu ↦ by
            have huw : u ≠ w := by have := hpw.1 u hu; omega
            simp [huw]
        rw [hmap, ← hsum_r]
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hurest
        · simp only [Function.update_self]
          refine ⟨Heap.prefix_refl _, hp_arg, hst.prefix_le, hp_rest,
            ⟨c_w, hnd, hcw_ty, fun q hq ↦ ?_, happ⟩, ht_arg, hst, hmf_w⟩
          obtain ⟨hqw, _⟩ := hch_spec q hq
          have hq_not_rest : q ∉ rest := fun hm ↦ by have := hpw.1 q hm; omega
          have hq_ne : q ≠ u := Nat.ne_of_lt hqw
          rw [hmemo_out q hq_not_rest, Function.update_of_ne hq_ne]
          exact ⟨rfl, hch_ty q hq⟩
        · have huw : u ≠ w := by have := hpw.1 u hurest; omega
          simp only [Function.update_of_ne huw]
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hall_r u hurest
          exact ⟨Heap.prefix_trans hp_step h1, h2, h3, h4, h5, h6, h7, h8⟩
      · intro w₁ hw₁ w₂ hw₂ hlt
        rcases List.mem_cons.mp hw₁ with rfl | h1r <;> rcases List.mem_cons.mp hw₂ with rfl | h2r
        · omega
        · have hne2 : w₂ ≠ w₁ := Nat.ne_of_gt hlt
          simp only [Function.update_self, Function.update_of_ne hne2]
          exact (hall_r w₂ h2r).1.len_le
        · have := hpw.1 w₁ h1r; omega
        · have hne1 : w₁ ≠ w := by have := hpw.1 w₁ h1r; omega
          have hne2 : w₂ ≠ w := by have := hpw.1 w₂ h2r; omega
          simp only [Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact hdisj_r w₁ h1r w₂ h2r hlt

/-! ### Injective Heap Embeddings (`HeapEmbed`) -/

/-- `φ : ℕ → ℕ` is an injective labeled-DAG embedding from acyclic heap `H₁` into `H₂`. -/
@[expose] def HeapEmbed (H₁ H₂ : Heap) (φ : ℕ → ℕ) : Prop :=
  (∀ (v : ℕ) (hv : v < H₁.len), ∃ hφ : φ v < H₂.len,
    (H₁.nodes[v]'hv).mapChildren φ = H₂.nodes[φ v]'hφ) ∧
  (∀ u < H₁.len, ∀ v < H₁.len, φ u = φ v → u = v)

/-- Identity embedding `HeapEmbed H H id`. -/
theorem HeapEmbed.id (H : Heap) : HeapEmbed H H _root_.id := by
  refine ⟨fun v hv ↦ ⟨hv, ?_⟩, fun _ _ _ _ h ↦ h⟩
  cases hnd : H.nodes[v]'hv <;> simp [hnd]

/-- Under `HeapEmbed H₁ H₂ φ`, every `v < H₁.len` maps to `φ v < H₂.len`. -/
theorem HeapEmbed.lt_len {H₁ H₂ : Heap} {φ : ℕ → ℕ} (h : HeapEmbed H₁ H₂ φ)
    {v : ℕ} (hv : v < H₁.len) : φ v < H₂.len :=
  (h.1 v hv).1

/-- Node preservation under `HeapEmbed`. -/
theorem HeapEmbed.node_eq {H₁ H₂ : Heap} {φ : ℕ → ℕ} (h : HeapEmbed H₁ H₂ φ)
    {v : ℕ} (hv : v < H₁.len) :
    (H₁.nodes[v]'hv).mapChildren φ = H₂.nodes[φ v]'(h.lt_len hv) :=
  (h.1 v hv).2

/-- `HeapEmbed` implies `IsHomAt` at every vertex `v < H₁.len`. -/
theorem HeapEmbed.isHomAt {H₁ H₂ : Heap} {φ : ℕ → ℕ} (h : HeapEmbed H₁ H₂ φ)
    {u : ℕ} (hu : u < H₁.len) : IsHomAt H₁ H₂ φ u :=
  ⟨hu, fun _ hv ↦
    let hv1 := H₁.reach_lt_len hu hv
    ⟨hv1, h.lt_len hv1, h.node_eq hv1⟩⟩

/-- `HeapEmbed` preserves tree unfolding identically at every vertex. -/
theorem HeapEmbed.unfold_eq {H₁ H₂ : Heap} {φ : ℕ → ℕ} (h : HeapEmbed H₁ H₂ φ)
    {u : ℕ} (hu : u < H₁.len) : H₁.unfold u = H₂.unfold (φ u) :=
  (h.isHomAt hu).unfold_eq

/-- `HeapEmbed` preserves node ground types at every vertex. -/
theorem HeapEmbed.ty_eq {H₁ H₂ : Heap} {φ : ℕ → ℕ} (h : HeapEmbed H₁ H₂ φ)
    {v : ℕ} (hv : v < H₁.len) : (H₁.nodes[v]'hv).ty = (H₂.nodes[φ v]'(h.lt_len hv)).ty := by
  rw [← h.node_eq hv, VNode.ty_mapChildren]

/-- Every node in `H₁` has type in `U_all` whenever `HeapEmbed H₁ H₂ φ` and `H₂` does. -/
theorem HeapEmbed.all_ty_mem {H₁ H₂ : Heap} {φ : ℕ → ℕ} {U_all : Finset NormTy}
    (h : HeapEmbed H₁ H₂ φ) (h₂ : ∀ nd ∈ H₂.nodes, nd.ty ∈ U_all) :
    ∀ nd ∈ H₁.nodes, nd.ty ∈ U_all := by
  intro nd hnd
  obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hnd
  rw [h.ty_eq hv]
  exact h₂ _ (List.getElem_mem (h.lt_len hv))

/-- Pushing a node `nd₁` onto `H₁` preserves `HeapEmbed` into `H_amb` whenever `idx < H_amb.len`
is fresh (not in the image of `H₁`) and matches `nd₁.mapChildren φ`. -/
theorem HeapEmbed.push {H₁ H_amb : Heap} {φ : ℕ → ℕ} (h : HeapEmbed H₁ H_amb φ)
    (nd₁ : VNode) (hch₁ : ∀ c ∈ nd₁.children, c < H₁.len)
    {idx : ℕ} (hidx : idx < H_amb.len)
    (hfresh : ∀ v < H₁.len, φ v ≠ idx)
    (hnd_eq : nd₁.mapChildren φ = H_amb.nodes[idx]'hidx) :
    HeapEmbed (H₁.push nd₁ hch₁) H_amb (Function.update φ H₁.len idx) := by
  set φ' := Function.update φ H₁.len idx
  have hagree : ∀ v < H₁.len, φ' v = φ v := fun v hv ↦ Function.update_of_ne (Nat.ne_of_lt hv) _ _
  have hmc_eq : nd₁.mapChildren φ' = nd₁.mapChildren φ := by
    cases nd₁ with
    | unit => rfl
    | inj b t₁ t₂ c =>
      simp [hagree c (hch₁ c (by simp))]
    | pair t₁ t₂ c₁ c₂ =>
      simp [hagree c₁ (hch₁ c₁ (by simp)),
        hagree c₂ (hch₁ c₂ (by simp))]
    | constr P c =>
      simp [hagree c (hch₁ c (by simp))]
  refine ⟨fun v hv ↦ ?_, fun u hu v hv heq ↦ ?_⟩
  · rw [Heap.len_push] at hv
    by_cases hv1 : v < H₁.len
    · have hp := H₁.prefix_push nd₁ hch₁
      refine ⟨by rw [hagree v hv1]; exact h.lt_len hv1, ?_⟩
      rw [hp.getElem_eq hv1]
      have hmc_v : (H₁.nodes[v]'hv1).mapChildren φ' = (H₁.nodes[v]'hv1).mapChildren φ := by
        cases hnd : H₁.nodes[v]'hv1 with
        | unit => rfl
        | inj b t₁ t₂ c =>
          have hc : c < H₁.len :=
            Nat.lt_trans (H₁.acyclic v hv1 c (by simp [hnd])) hv1
          simp [hagree c hc]
        | pair t₁ t₂ c₁ c₂ =>
          have hc₁ : c₁ < H₁.len :=
            Nat.lt_trans (H₁.acyclic v hv1 c₁ (by simp [hnd])) hv1
          have hc₂ : c₂ < H₁.len :=
            Nat.lt_trans (H₁.acyclic v hv1 c₂ (by simp [hnd])) hv1
          simp [hagree c₁ hc₁, hagree c₂ hc₂]
        | constr P c =>
          have hc : c < H₁.len :=
            Nat.lt_trans (H₁.acyclic v hv1 c (by simp [hnd])) hv1
          simp [hagree c hc]
      rw [hmc_v]; simpa [hagree v hv1] using h.node_eq hv1
    · have hveq : v = H₁.len := by omega
      subst hveq
      refine ⟨by simp [φ', hidx], ?_⟩
      simpa [φ', Heap.getElem_push_self, hmc_eq] using hnd_eq
  · rw [Heap.len_push] at hu hv
    by_cases hu1 : u < H₁.len <;> by_cases hv1 : v < H₁.len
    · rw [hagree u hu1, hagree v hv1] at heq; exact h.2 u hu1 v hv1 heq
    · have hveq : v = H₁.len := by omega
      subst hveq; rw [hagree u hu1] at heq; simp only [φ', Function.update_self] at heq
      exact absurd heq (hfresh u hu1)
    · have hueq : u = H₁.len := by omega
      subst hueq; rw [hagree v hv1] at heq; simp only [φ', Function.update_self] at heq
      exact absurd heq.symm (hfresh v hv1)
    · omega

/-! ### Step-Composition Helpers & Overhead Constant -/

/-- Constant step overhead of `applyP` for a polynomial functor `F`. -/
@[expose] def polyStepOverhead : PolyF → ℕ
  | .id => 2
  | .const _ => 1
  | .sum F₁ F₂ => 2 + max (polyStepOverhead F₁) (polyStepOverhead F₂)
  | .prod F₁ F₂ => 3 + polyStepOverhead F₁ + polyStepOverhead F₂

/-- Single active step unfolds `dpCekRun 1`. -/
theorem dpCekRun_one_step {s₀ s₁ : DpCekState} (h : dpCekStep s₀ = some s₁) :
    dpCekRun 1 s₀ = s₁ := by
  simp [dpCekRun, dpCekStepTotal, h]

/-- Transitivity of `dpCekRun` preserving `InTable` at every intermediate step. -/
theorem dpCekRun_trans_inTable {tbl : DpTables} {U_all : Finset NormTy}
    {s₀ s₁ s₂ : DpCekState} {n₁ n₂ : ℕ}
    (hrun₁ : dpCekRun n₁ s₀ = s₁) (hinv₁ : ∀ t ≤ n₁, (dpCekRun t s₀).InTable tbl U_all)
    (hrun₂ : dpCekRun n₂ s₁ = s₂) (hinv₂ : ∀ t ≤ n₂, (dpCekRun t s₁).InTable tbl U_all) :
    dpCekRun (n₁ + n₂) s₀ = s₂ ∧ ∀ t ≤ n₁ + n₂, (dpCekRun t s₀).InTable tbl U_all := by
  refine ⟨by rw [dpCekRun_add, hrun₁, hrun₂], fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ n₁
  · exact hinv₁ t ht1
  · have hsplit : t = n₁ + (t - n₁) := by omega
    rw [hsplit, dpCekRun_add, hrun₁]
    exact hinv₂ (t - n₁) (by omega)

/-- Prepending a single active DP-CEK step preserves `InTable`. -/
theorem dpCekRun_step_cons {tbl : DpTables} {U_all : Finset NormTy}
    {s₀ s₁ s₂ : DpCekState} {n : ℕ}
    (h0 : s₀.InTable tbl U_all)
    (hstep : dpCekStep s₀ = some s₁)
    (hrun : dpCekRun n s₁ = s₂) (hinv : ∀ t ≤ n, (dpCekRun t s₁).InTable tbl U_all) :
    dpCekRun (1 + n) s₀ = s₂ ∧ ∀ t ≤ 1 + n, (dpCekRun t s₀).InTable tbl U_all := by
  refine dpCekRun_trans_inTable (dpCekRun_one_step hstep) (fun t ht ↦ ?_) hrun hinv
  cases t with
  | zero => exact h0
  | succ t' =>
    have ht0 : t' = 0 := by omega
    subst ht0
    rw [dpCekRun_one_step hstep]
    exact hinv 0 (Nat.zero_le _)

/-- Appending a single active DP-CEK step preserves `InTable`. -/
theorem dpCekRun_step_snoc {tbl : DpTables} {U_all : Finset NormTy}
    {s₀ s₁ s₂ : DpCekState} {n : ℕ}
    (hrun : dpCekRun n s₀ = s₁) (hinv : ∀ t ≤ n, (dpCekRun t s₀).InTable tbl U_all)
    (hstep : dpCekStep s₁ = some s₂) (h2 : s₂.InTable tbl U_all) :
    dpCekRun (n + 1) s₀ = s₂ ∧ ∀ t ≤ n + 1, (dpCekRun t s₀).InTable tbl U_all := by
  refine dpCekRun_trans_inTable hrun hinv (dpCekRun_one_step hstep) (fun t ht ↦ ?_)
  cases t with
  | zero => rw [dpCekRun_zero, ← hrun]; exact hinv n (le_refl _)
  | succ t' =>
    have ht0 : t' = 0 := by omega
    subst ht0
    rw [dpCekRun_one_step hstep]
    exact h2

/-- Constructor for `DpCekState.InTable` when `heap = H.nodes` and `HeapEmbed H H_amb φ`. -/
theorem mk_dpInTable {tbl : DpTables} {U_all : Finset NormTy}
    {H H_amb : Heap} {φ : ℕ → ℕ}
    (hemb : HeapEmbed H H_amb φ) (hamb_U : ∀ nd ∈ H_amb.nodes, nd.ty ∈ U_all)
    {ctrl : DpCekCtrl} {ρ : List (ℕ × ℕ)} {k : List DpCekFrame} {ms : List (List (ℕ × ℕ))}
    (hctrl : match ctrl with
      | .expr e => e ∈ tbl.exprs
      | .val a => a < H.len
      | .foldCall fd w => fd ∈ tbl.folds ∧ w < H.len
      | .applyP fd F u => fd ∈ tbl.folds ∧ (F, fd.γ) ∈ tbl.polys ∧ u < H.len)
    (hρ : ∀ p ∈ ρ, p.1 ∈ tbl.vars ∧ p.2 < H.len)
    (hk : ∀ fr ∈ k, fr.InTable tbl H.len)
    (hms : ∀ m ∈ ms, ∀ p ∈ m, p.1 < H.len ∧ p.2 < H.len) :
    (⟨H.nodes, ctrl, ρ, k, ms⟩ : DpCekState).InTable tbl U_all :=
  ⟨⟨H, rfl, hemb.all_ty_mem hamb_U⟩, hctrl, hρ, hk, hms⟩

/-! ### Constructor Equations and Semantic API -/

/-- `dpLookup` on empty list. -/
@[simp] theorem dpLookup_nil (k : ℕ) : dpLookup [] k = none := rfl
/-- `dpLookup` characterized via `List.find?`. -/
theorem dpLookup_eq_find? (m : List (ℕ × ℕ)) (k : ℕ) :
    dpLookup m k = (m.find? (fun p ↦ p.1 == k)).map Prod.snd := rfl
/-- `dpLookup` on cons list. -/
@[simp] theorem dpLookup_cons (a b : ℕ) (rest : List (ℕ × ℕ)) (k : ℕ) :
    dpLookup ((a, b) :: rest) k = if a == k then some b else dpLookup rest k := by
  simp only [dpLookup, List.find?_cons]
  cases h : (a == k) <;> simp

/-- `polySub` on `.id`. -/
@[simp] theorem polySub_id : polySub .id = [.id] := rfl
/-- `polySub` on `.const A`. -/
@[simp] theorem polySub_const (A : NormTy) : polySub (.const A) = [.const A] := rfl
/-- `polySub` on `.sum F₁ F₂`. -/
@[simp] theorem polySub_sum (F₁ F₂ : PolyF) :
    polySub (.sum F₁ F₂) = .sum F₁ F₂ :: (polySub F₁ ++ polySub F₂) := rfl
/-- `polySub` on `.prod F₁ F₂`. -/
@[simp] theorem polySub_prod (F₁ F₂ : PolyF) :
    polySub (.prod F₁ F₂) = .prod F₁ F₂ :: (polySub F₁ ++ polySub F₂) := rfl

/-- `polyStepOverhead` on `.id`. -/
@[simp] theorem polyStepOverhead_id : polyStepOverhead .id = 2 := rfl
/-- `polyStepOverhead` on `.const A`. -/
@[simp] theorem polyStepOverhead_const (A : NormTy) : polyStepOverhead (.const A) = 1 := rfl
/-- `polyStepOverhead` on `.sum F₁ F₂`. -/
@[simp] theorem polyStepOverhead_sum (F₁ F₂ : PolyF) :
    polyStepOverhead (.sum F₁ F₂) = 2 + max (polyStepOverhead F₁) (polyStepOverhead F₂) := rfl
/-- `polyStepOverhead` on `.prod F₁ F₂`. -/
@[simp] theorem polyStepOverhead_prod (F₁ F₂ : PolyF) :
    polyStepOverhead (.prod F₁ F₂) = 3 + polyStepOverhead F₁ + polyStepOverhead F₂ := rfl

/-- `dpCekStep` on `.expr (.var x)`. -/
@[simp] theorem dpCekStep_var (H : List VNode) (x : ℕ) (ρ : List (ℕ × ℕ)) (k : List DpCekFrame)
    (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.var x), ρ, k, ms⟩ = (dpLookup ρ x).map fun a ↦ ⟨H, .val a, ρ, k, ms⟩ :=
  rfl
/-- `dpCekStep` on `.expr (.app (.lam z b) e₁)`. -/
@[simp] theorem dpCekStep_app (H : List VNode) (z : ℕ) (b e₁ : Expr) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.app (.lam z b) e₁), ρ, k, ms⟩ =
      some ⟨H, .expr e₁, ρ, .exprFrame (.app (.lam z b) e₁) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr .unit`. -/
@[simp] theorem dpCekStep_unit (H : List VNode) (ρ : List (ℕ × ℕ)) (k : List DpCekFrame)
    (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr .unit, ρ, k, ms⟩ = some ⟨H ++ [.unit], .val H.length, ρ, k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.pair e₁ e₂)`. -/
@[simp] theorem dpCekStep_pair (H : List VNode) (e₁ e₂ : Expr) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.pair e₁ e₂), ρ, k, ms⟩ =
      some ⟨H, .expr e₁, ρ, .exprFrame (.pair e₁ e₂) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.proj b e)`. -/
@[simp] theorem dpCekStep_proj (H : List VNode) (b : Bool) (e : Expr) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.proj b e), ρ, k, ms⟩ =
      some ⟨H, .expr e, ρ, .exprFrame (.proj b e) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.inj b t₁ t₂ e)`. -/
@[simp] theorem dpCekStep_inj (H : List VNode) (b : Bool) (t₁ t₂ : NormTy) (e : Expr)
    (ρ : List (ℕ × ℕ)) (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.inj b t₁ t₂ e), ρ, k, ms⟩ =
      some ⟨H, .expr e, ρ, .exprFrame (.inj b t₁ t₂ e) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.case e₀ x₁ e₁ x₂ e₂)`. -/
@[simp] theorem dpCekStep_case (H : List VNode) (e₀ : Expr) (x₁ : ℕ) (e₁ : Expr) (x₂ : ℕ)
    (e₂ : Expr) (ρ : List (ℕ × ℕ)) (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.case e₀ x₁ e₁ x₂ e₂), ρ, k, ms⟩ =
      some ⟨H, .expr e₀, ρ, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.constr P e)`. -/
@[simp] theorem dpCekStep_constr (H : List VNode) (P : PolyF) (e : Expr) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.constr P e), ρ, k, ms⟩ =
      some ⟨H, .expr e, ρ, .exprFrame (.constr P e) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.destr P e)`. -/
@[simp] theorem dpCekStep_destr (H : List VNode) (P : PolyF) (e : Expr) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.destr P e), ρ, k, ms⟩ =
      some ⟨H, .expr e, ρ, .exprFrame (.destr P e) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.expr (.fold P γ (.lam z b) e₁)`. -/
@[simp] theorem dpCekStep_fold (H : List VNode) (P : PolyF) (γ : NormTy) (z : ℕ) (b e₁ : Expr)
    (ρ : List (ℕ × ℕ)) (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .expr (.fold P γ (.lam z b) e₁), ρ, k, ms⟩ =
      some ⟨H, .expr e₁, ρ, .exprFrame (.fold P γ (.lam z b) e₁) :: k, ms⟩ := rfl
/-- `dpCekStep` on `.foldCall`. -/
@[simp] theorem dpCekStep_foldCall (H : List VNode) (fd : FoldDesc) (w : ℕ) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (m : List (ℕ × ℕ)) (ms' : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .foldCall fd w, ρ, k, m :: ms'⟩ =
      match dpLookup m w with
      | some res => some ⟨H, .val res, ρ, k, m :: ms'⟩
      | none =>
        match H[w]? with
        | some (.constr _ c_w) =>
          some ⟨H, .applyP fd fd.P c_w, ρ, .foldFinish fd w :: k, m :: ms'⟩
        | _ => none := rfl
/-- `dpCekStep` on `.applyP fd .id u`. -/
@[simp] theorem dpCekStep_applyP_id (H : List VNode) (fd : FoldDesc) (u : ℕ) (ρ : List (ℕ × ℕ))
    (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .applyP fd .id u, ρ, k, ms⟩ = some ⟨H, .foldCall fd u, ρ, k, ms⟩ := rfl
/-- `dpCekStep` on `.applyP fd (.const A) u`. -/
@[simp] theorem dpCekStep_applyP_const (H : List VNode) (fd : FoldDesc) (A : NormTy) (u : ℕ)
    (ρ : List (ℕ × ℕ)) (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .applyP fd (.const A) u, ρ, k, ms⟩ = some ⟨H, .val u, ρ, k, ms⟩ := rfl
/-- `dpCekStep` on `.applyP fd (.sum F₁ F₂) u`. -/
@[simp] theorem dpCekStep_applyP_sum (H : List VNode) (fd : FoldDesc) (F₁ F₂ : PolyF) (u : ℕ)
    (ρ : List (ℕ × ℕ)) (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .applyP fd (.sum F₁ F₂) u, ρ, k, ms⟩ =
      match H[u]? with
      | some (.inj b _ _ c) =>
        some ⟨H, .applyP fd (if b then F₁ else F₂) c, ρ, .apInj b F₁ F₂ fd.γ :: k, ms⟩
      | _ => none := rfl
/-- `dpCekStep` on `.applyP fd (.prod F₁ F₂) u`. -/
@[simp] theorem dpCekStep_applyP_prod (H : List VNode) (fd : FoldDesc) (F₁ F₂ : PolyF) (u : ℕ)
    (ρ : List (ℕ × ℕ)) (k : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .applyP fd (.prod F₁ F₂) u, ρ, k, ms⟩ =
      match H[u]? with
      | some (.pair _ _ c₁ c₂) =>
        some ⟨H, .applyP fd F₁ c₁, ρ, .apPair1 fd F₁ F₂ c₂ :: k, ms⟩
      | _ => none := rfl
/-- `dpCekStep` returning a value to an `.app` frame. -/
@[simp] theorem dpCekStep_val_app (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (z : ℕ) (b e₁ : Expr)
    (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.app (.lam z b) e₁) :: k', ms⟩ =
      some ⟨H, .expr b, (z, a) :: ρ, .popEnv :: k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.popEnv` frame. -/
@[simp] theorem dpCekStep_val_popEnv (H : List VNode) (a : ℕ) (p : ℕ × ℕ) (ρ' : List (ℕ × ℕ))
    (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, p :: ρ', .popEnv :: k', ms⟩ = some ⟨H, .val a, ρ', k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.pair` frame. -/
@[simp] theorem dpCekStep_val_pair (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (e₁ e₂ : Expr)
    (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.pair e₁ e₂) :: k', ms⟩ =
      some ⟨H, .expr e₂, ρ, .pair₂ a :: k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.pair₂` frame. -/
@[simp] theorem dpCekStep_val_pair2 (H : List VNode) (a a₁ : ℕ) (ρ : List (ℕ × ℕ))
    (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .pair₂ a₁ :: k', ms⟩ =
      match H[a₁]?, H[a]? with
      | some nd₁, some nd₂ => some ⟨H ++ [.pair nd₁.ty nd₂.ty a₁ a], .val H.length, ρ, k', ms⟩
      | _, _ => none := rfl
/-- `dpCekStep` returning a value to a `.proj` frame. -/
@[simp] theorem dpCekStep_val_proj (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (b : Bool) (e : Expr)
    (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.proj b e) :: k', ms⟩ =
      match H[a]? with
      | some (.pair _ _ c₁ c₂) => some ⟨H, .val (if b then c₁ else c₂), ρ, k', ms⟩
      | _ => none := rfl
/-- `dpCekStep` returning a value to an `.inj` frame. -/
@[simp] theorem dpCekStep_val_inj (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (b : Bool)
    (t₁ t₂ : NormTy) (e : Expr) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.inj b t₁ t₂ e) :: k', ms⟩ =
      some ⟨H ++ [.inj b t₁ t₂ a], .val H.length, ρ, k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.case` frame. -/
@[simp] theorem dpCekStep_val_case (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (e₀ : Expr) (x₁ : ℕ)
    (e₁ : Expr) (x₂ : ℕ) (e₂ : Expr) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.case e₀ x₁ e₁ x₂ e₂) :: k', ms⟩ =
      match H[a]? with
      | some (.inj b _ _ c) =>
        some ⟨H, .expr (if b then e₁ else e₂), (if b then x₁ else x₂, c) :: ρ, .popEnv :: k', ms⟩
      | _ => none := rfl
/-- `dpCekStep` returning a value to a `.constr` frame. -/
@[simp] theorem dpCekStep_val_constr (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (P : PolyF)
    (e : Expr) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.constr P e) :: k', ms⟩ =
      some ⟨H ++ [.constr P a], .val H.length, ρ, k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.destr` frame. -/
@[simp] theorem dpCekStep_val_destr (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (P : PolyF)
    (e : Expr) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.destr P e) :: k', ms⟩ =
      match H[a]? with
      | some (.constr _ c) => some ⟨H, .val c, ρ, k', ms⟩
      | _ => none := rfl
/-- `dpCekStep` returning a value to a `.fold` frame. -/
@[simp] theorem dpCekStep_val_fold (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (P : PolyF)
    (γ : NormTy) (z : ℕ) (b e₁ : Expr) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .exprFrame (.fold P γ (.lam z b) e₁) :: k', ms⟩ =
      some ⟨H, .foldCall ⟨P, γ, z, b⟩ a, ρ, .foldExit :: k', [] :: ms⟩ := rfl
/-- `dpCekStep` returning a value to an `.apInj` frame. -/
@[simp] theorem dpCekStep_val_apInj (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (b : Bool)
    (F₁ F₂ : PolyF) (γ : NormTy) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .apInj b F₁ F₂ γ :: k', ms⟩ =
      some ⟨H ++ [.inj b (F₁.applyNorm γ) (F₂.applyNorm γ) a], .val H.length, ρ, k', ms⟩ := rfl
/-- `dpCekStep` returning a value to an `.apPair1` frame. -/
@[simp] theorem dpCekStep_val_apPair1 (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (fd : FoldDesc)
    (F₁ F₂ : PolyF) (c₂ : ℕ) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .apPair1 fd F₁ F₂ c₂ :: k', ms⟩ =
      some ⟨H, .applyP fd F₂ c₂, ρ, .apPair2 F₁ F₂ fd.γ a :: k', ms⟩ := rfl
/-- `dpCekStep` returning a value to an `.apPair2` frame. -/
@[simp] theorem dpCekStep_val_apPair2 (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ)) (F₁ F₂ : PolyF)
    (γ : NormTy) (r₁ : ℕ) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .apPair2 F₁ F₂ γ r₁ :: k', ms⟩ =
      some ⟨H ++ [.pair (F₁.applyNorm γ) (F₂.applyNorm γ) r₁ a], .val H.length, ρ, k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.foldFinish` frame. -/
@[simp] theorem dpCekStep_val_foldFinish (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ))
    (fd : FoldDesc) (w : ℕ) (k' : List DpCekFrame) (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .foldFinish fd w :: k', ms⟩ =
      some ⟨H, .expr fd.body, (fd.z, a) :: ρ, .foldStore w :: k', ms⟩ := rfl
/-- `dpCekStep` returning a value to a `.foldStore` frame. -/
@[simp] theorem dpCekStep_val_foldStore (H : List VNode) (a : ℕ) (p : ℕ × ℕ) (ρ' : List (ℕ × ℕ))
    (w : ℕ) (k' : List DpCekFrame) (m : List (ℕ × ℕ)) (ms' : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, p :: ρ', .foldStore w :: k', m :: ms'⟩ =
      some ⟨H, .val a, ρ', k', ((w, a) :: m) :: ms'⟩ := rfl
/-- `dpCekStep` returning a value to a `.foldExit` frame. -/
@[simp] theorem dpCekStep_val_foldExit (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ))
    (k' : List DpCekFrame) (m : List (ℕ × ℕ)) (ms' : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, .foldExit :: k', m :: ms'⟩ = some ⟨H, .val a, ρ, k', ms'⟩ := rfl
/-- `dpCekStep` on a final value state. -/
@[simp] theorem dpCekStep_val_nil (H : List VNode) (a : ℕ) (ρ : List (ℕ × ℕ))
    (ms : List (List (ℕ × ℕ))) :
    dpCekStep ⟨H, .val a, ρ, [], ms⟩ = none := rfl
/-- Semantic equation for `(mkDpTables x₁ body).exprs`. -/
theorem mkDpTables_exprs (x₁ : ℕ) (body : Expr) :
    (mkDpTables x₁ body).exprs = exprSub body := rfl

end Papers.arxiv_2205_10348
