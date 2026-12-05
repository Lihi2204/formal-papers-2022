module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaked R. J. Sayedoff, Ofer Strichman,
   "Regression verification of unbalanced recursive functions with multiple calls (long
   version)", arXiv:2207.14364, https://arxiv.org/abs/2207.14364. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Control.Monad.Free
public import Cslib.Foundations.Control.Monad.Free.Fold
public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Core Semantics, Unrolling, and Synchronization Definitions

This module defines the semantic model of single-parameter deterministic recursive functions with
multiple recursive call sites, following Sections 1–3 of Chaked R. J. Sayedoff and Ofer Strichman,
*Regression verification of unbalanced recursive functions with multiple calls (long version)*
(`arXiv:2207.14364`).

A loop-free recursive function body over input type `α` and output type `β` is represented as a
computation tree `Cslib.FreeM (CallF α β) β` over the self-call effect `CallF α β`. Its partial
input-output semantics `sem f : α → Part β` is constructed as the Kleene least fixed point of the
ω-Scott continuous one-step functional `stepFun f` in Mathlib's `OmegaCompletePartialOrder` on
`α → Part β`.

## Main definitions

- `CallF`, `Body`, `call`, `RecFun`: loop-free recursive function bodies via `Cslib.FreeM`.
- `evalFlat`: flat evaluation replacing every recursive call with an uninterpreted function.
- `evalBodyPart`, `stepFun`, `stepHom`, `evalApprox`, `sem`: bounded-depth approximations and
  Kleene least fixed point denotational semantics (`α → Part β`).
- `PartialEquivOn`, `PartialEquiv`: partial equivalence on a domain and globally.
- `callList`, `callSet`, `isBaseInput`, `baseInputs`: top-frame call collection and base inputs.
- `IsRelatedCall`: Definition 1 (`def:relatedcalls`) — related recursive calls.
- `InSync`: Definition 2 (`def:sync`) — synchronized recursive functions.
- `ChildPlan`, `UnrollPlan`, `UnrollPair`, `unrollBody`, `RecFun.unroll`: finite pruned
  call-tree unrollings.
- `reachesBase`, `baseCaseDomain`, `stepCaseDomain`: base-case and step-case domain split.
- `IsSyncUnrollingOn`, `IsSyncUnrolling`: Definition 3 (`def:Sync-Unrolling`) — sync-unrolling.

## Main results

- `stepFun_ωScottContinuous`: the one-step functional of any `RecFun` is ω-Scott continuous.
- `sem_eq_stepFun`, `sem_le_of_prefixedPoint`, `mem_sem_iff_exists_evalApprox`: least fixed point
  and finite-depth characterization of `sem`.
- `evalFlat_eq_of_evalBodyPart`: any total uninterpreted function extending a partial oracle
  reproduces the partial evaluation result.
- `evalApprox_succ_le_evalBodyPart_unroll`: every finite unrolling embeds `(k + 1)`-depth semantics
  into `k`-depth leaf semantics.
- `sem_unroll`: arbitrary finite unrolling preserves the full denotational semantics `sem`.
-/

public section

namespace Papers.arxiv_2207_14364

universe u v

/-- Effect signature for a recursive self-call taking an argument of type `α` and returning `β`. -/
inductive CallF (α : Type u) (β : Type v) : Type v → Type (max u v) where
  /-- Invoke the recursive function with argument `arg`. -/
  | call (arg : α) : CallF α β β

/-- A loop-free recursive function body, represented as a free monad computation tree over
self-calls `CallF α β` using `Cslib.FreeM`. -/
abbrev Body (α : Type u) (β : Type v) :=
  Cslib.FreeM (CallF α β) β

/-- Emit a single recursive self-call with argument `arg` inside a function body. -/
abbrev call {α : Type u} {β : Type v} (arg : α) : Cslib.FreeM (CallF α β) β :=
  Cslib.FreeM.lift (CallF.call arg)

/-- A deterministic recursive function with loop-free top-frame body taking input `α` and
producing output `β`. -/
@[ext]
structure RecFun (α : Type u) (β : Type v) where
  /-- The top-frame computation tree for a given input. -/
  body : α → Cslib.FreeM (CallF α β) β

section Semantics

variable {α : Type u} {β : Type v}

/-- Evaluate a flat body by replacing every recursive call with the total uninterpreted function
`uf : α → β`. -/
@[expose]
def evalFlat (t : Cslib.FreeM (CallF α β) β) (uf : α → β) : β :=
  Cslib.FreeM.foldFreeM id (fun | .call arg, k => k (uf arg)) t

@[simp]
theorem evalFlat_pure (a : β) (uf : α → β) :
    evalFlat (pure a : Cslib.FreeM (CallF α β) β) uf = a :=
  Cslib.FreeM.foldFreeM_pure ..

theorem evalFlat_liftBind (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    evalFlat ((Cslib.FreeM.lift (CallF.call arg)).bind cont) uf = evalFlat (cont (uf arg)) uf :=
  Cslib.FreeM.foldFreeM_lift_bind ..

@[simp]
theorem evalFlat_bind_lift (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    evalFlat (Cslib.FreeM.lift (CallF.call arg) >>= cont) uf = evalFlat (cont (uf arg)) uf :=
  Cslib.FreeM.foldFreeM_lift_bind ..

@[simp]
theorem evalFlat_call (arg : α) (uf : α → β) :
    evalFlat (Cslib.FreeM.lift (CallF.call arg)) uf = uf arg :=
  Cslib.FreeM.foldFreeM_lift ..

theorem evalFlat_bind (t : Cslib.FreeM (CallF α β) β)
    (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    evalFlat (t.bind cont) uf = evalFlat (cont (evalFlat t uf)) uf := by
  induction t using Cslib.FreeM.induction with
  | pure a =>
    rw [Cslib.FreeM.pure_bind, evalFlat_pure]
  | lift_bind op k ih =>
    cases op with
    | call arg =>
      rw [Cslib.FreeM.bind_assoc, evalFlat_liftBind, evalFlat_liftBind]
      exact ih (uf arg)

@[simp]
theorem evalFlat_map (f : β → β) (t : Cslib.FreeM (CallF α β) β) (uf : α → β) :
    evalFlat (f <$> t) uf = f (evalFlat t uf) := by
  rw [← Cslib.FreeM.map_eq_map, ← Cslib.FreeM.bind_pure_comp, evalFlat_bind]
  exact evalFlat_pure (f (evalFlat t uf)) uf

/-- Interpret a function body against a partial function oracle `g : α → Part β` under strict
call-by-value semantics (`Part.bind`). -/
@[expose]
def evalBodyPart (t : Cslib.FreeM (CallF α β) β) (g : α → Part β) : Part β :=
  Cslib.FreeM.foldFreeM Part.some (fun | .call arg, k => (g arg).bind k) t

@[simp]
theorem evalBodyPart_pure (a : β) (g : α → Part β) :
    evalBodyPart (pure a : Cslib.FreeM (CallF α β) β) g = Part.some a :=
  Cslib.FreeM.foldFreeM_pure ..

theorem evalBodyPart_liftBind (arg : α) (cont : β → Cslib.FreeM (CallF α β) β)
    (g : α → Part β) :
    evalBodyPart ((Cslib.FreeM.lift (CallF.call arg)).bind cont) g =
      (g arg).bind (fun v ↦ evalBodyPart (cont v) g) :=
  Cslib.FreeM.foldFreeM_lift_bind ..

@[simp]
theorem evalBodyPart_bind_lift (arg : α) (cont : β → Cslib.FreeM (CallF α β) β)
    (g : α → Part β) :
    evalBodyPart (Cslib.FreeM.lift (CallF.call arg) >>= cont) g =
      (g arg).bind (fun v ↦ evalBodyPart (cont v) g) :=
  Cslib.FreeM.foldFreeM_lift_bind ..

@[simp]
theorem evalBodyPart_call (arg : α) (g : α → Part β) :
    evalBodyPart (Cslib.FreeM.lift (CallF.call arg)) g = g arg := by
  rw [evalBodyPart, Cslib.FreeM.foldFreeM_lift]
  ext y
  simp

theorem evalBodyPart_bind (t : Cslib.FreeM (CallF α β) β)
    (cont : β → Cslib.FreeM (CallF α β) β) (g : α → Part β) :
    evalBodyPart (t.bind cont) g =
      (evalBodyPart t g).bind (fun v ↦ evalBodyPart (cont v) g) := by
  induction t using Cslib.FreeM.induction with
  | pure a =>
    rw [Cslib.FreeM.pure_bind, evalBodyPart_pure, Part.bind_some]
  | lift_bind op k ih =>
    cases op with
    | call arg =>
      rw [Cslib.FreeM.bind_assoc, evalBodyPart_liftBind, evalBodyPart_liftBind, Part.bind_assoc]
      congr 1
      funext v
      exact ih v

@[simp]
theorem evalBodyPart_map (f : β → β) (t : Cslib.FreeM (CallF α β) β) (g : α → Part β) :
    evalBodyPart (f <$> t) g = Part.map f (evalBodyPart t g) := by
  rw [← Cslib.FreeM.map_eq_map, ← Cslib.FreeM.bind_pure_comp, evalBodyPart_bind]
  rw [← Part.bind_some_eq_map]
  rfl

/-- `evalBodyPart t` is ω-Scott continuous as a map from `(α → Part β)` to `Part β`. -/
theorem evalBodyPart_ωScottContinuous (t : Cslib.FreeM (CallF α β) β) :
    OmegaCompletePartialOrder.ωScottContinuous (fun g : α → Part β ↦ evalBodyPart t g) := by
  induction t using Cslib.FreeM.induction with
  | pure a =>
    have hfun : (fun g : α → Part β ↦ evalBodyPart (pure a : Cslib.FreeM (CallF α β) β) g) =
        fun _ ↦ Part.some a := by
      funext g
      exact evalBodyPart_pure a g
    rw [hfun]
    exact OmegaCompletePartialOrder.ωScottContinuous.const
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      have harg : OmegaCompletePartialOrder.ωScottContinuous (fun g : α → Part β ↦ g arg) :=
        OmegaCompletePartialOrder.ωScottContinuous.apply arg
      have hcont : OmegaCompletePartialOrder.ωScottContinuous
          (fun g : α → Part β ↦ fun v ↦ evalBodyPart (cont v) g) :=
        OmegaCompletePartialOrder.ωScottContinuous.of_apply₂ ih
      have hbind : OmegaCompletePartialOrder.ωScottContinuous
          (fun g : α → Part β ↦ g arg >>= fun v ↦ evalBodyPart (cont v) g) :=
        OmegaCompletePartialOrder.ContinuousHom.ωScottContinuous.bind harg hcont
      have hfun : (fun g : α → Part β ↦
          evalBodyPart ((Cslib.FreeM.lift (CallF.call arg)).bind cont) g) =
          (fun g : α → Part β ↦ g arg >>= fun v ↦ evalBodyPart (cont v) g) := by
        funext g
        exact evalBodyPart_liftBind arg cont g
      rw [hfun]
      exact hbind

/-- Monotonicity of `evalBodyPart t` in the partial oracle `g`. -/
theorem evalBodyPart_mono (t : Cslib.FreeM (CallF α β) β) :
    Monotone (fun g : α → Part β ↦ evalBodyPart t g) :=
  (evalBodyPart_ωScottContinuous t).monotone

/-- One-step semantic functional `Φ_f : (α → Part β) → (α → Part β)` of a recursive function `f`. -/
@[expose]
def stepFun (f : RecFun α β) (g : α → Part β) : α → Part β :=
  fun x ↦ evalBodyPart (f.body x) g

theorem stepFun_apply (f : RecFun α β) (g : α → Part β) (x : α) :
    stepFun f g x = evalBodyPart (f.body x) g :=
  rfl

/-- The one-step functional `stepFun f` is ω-Scott continuous on `α → Part β`. -/
theorem stepFun_ωScottContinuous (f : RecFun α β) :
    OmegaCompletePartialOrder.ωScottContinuous (stepFun f) :=
  OmegaCompletePartialOrder.ωScottContinuous.of_apply₂
    (fun x ↦ evalBodyPart_ωScottContinuous (f.body x))

/-- The one-step functional `stepFun f` is monotone on `α → Part β`. -/
theorem stepFun_monotone (f : RecFun α β) : Monotone (stepFun f) :=
  (stepFun_ωScottContinuous f).monotone

/-- The ω-Scott continuous endomorphism `(α → Part β) →𝒄 (α → Part β)` associated with `f`. -/
noncomputable def stepHom (f : RecFun α β) : (α → Part β) →𝒄 (α → Part β) :=
  ⟨⟨stepFun f, stepFun_monotone f⟩, (stepFun_ωScottContinuous f).map_ωSup⟩

@[simp]
theorem stepHom_apply (f : RecFun α β) (g : α → Part β) :
    stepHom f g = stepFun f g := by
  unfold stepHom
  rfl

/-- The bottom partial function (divergent everywhere). -/
@[expose]
def botPFun : α → Part β :=
  fun _ ↦ Part.none

theorem botPFun_le (g : α → Part β) : botPFun ≤ g := by
  intro x y hy
  exact False.elim (Part.notMem_none y hy)

/-- The `k`-th Kleene approximation to `f`: terminates on inputs whose recursion depth is `< k`. -/
@[expose]
def evalApprox (f : RecFun α β) (k : ℕ) : α → Part β :=
  (stepFun f)^[k] botPFun

@[simp]
theorem evalApprox_zero (f : RecFun α β) (x : α) :
    evalApprox f 0 x = Part.none :=
  rfl

theorem evalApprox_succ (f : RecFun α β) (k : ℕ) (x : α) :
    evalApprox f (k + 1) x = evalBodyPart (f.body x) (evalApprox f k) := by
  simp [evalApprox, Function.iterate_succ_apply', stepFun]

/-- The Kleene approximation chain of `f` starting from `botPFun`. -/
noncomputable def approxChain (f : RecFun α β) : OmegaCompletePartialOrder.Chain (α → Part β) :=
  OmegaCompletePartialOrder.fixedPoints.iterateChain
    (stepHom f).toOrderHom botPFun (botPFun_le _)

@[simp]
theorem approxChain_apply (f : RecFun α β) (k : ℕ) :
    approxChain f k = evalApprox f k := by
  unfold approxChain
  rfl

/-- Bounded-depth approximations are monotone in the depth bound `k`. -/
theorem evalApprox_mono (f : RecFun α β) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    evalApprox f k₁ ≤ evalApprox f k₂ :=
  (approxChain f).monotone h

/-- Denotational semantics of `f` as the Kleene least fixed point of `stepFun f` in `α → Part β`. -/
noncomputable def sem (f : RecFun α β) : α → Part β :=
  OmegaCompletePartialOrder.ωSup (approxChain f)

/-- Fixed-point equation: `sem f` is a fixed point of `stepFun f`. -/
theorem sem_eq_stepFun (f : RecFun α β) :
    stepFun f (sem f) = sem f := by
  have h := OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint
    (stepHom f) botPFun (botPFun_le _)
  exact h

/-- Pointwise fixed-point equation for `sem f`. -/
theorem sem_apply_eq (f : RecFun α β) (x : α) :
    sem f x = evalBodyPart (f.body x) (sem f) :=
  (congrFun (sem_eq_stepFun f) x).symm

/-- Least prefixed-point property of `sem f`. -/
theorem sem_le_of_prefixedPoint (f : RecFun α β) {g : α → Part β} (hg : stepFun f g ≤ g) :
    sem f ≤ g :=
  OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_le_prefixedPoint
    (stepHom f) botPFun (botPFun_le _) hg (botPFun_le g)

/-- Every finite Kleene approximation is below the full semantics `sem f`. -/
theorem evalApprox_le_sem (f : RecFun α β) (k : ℕ) :
    evalApprox f k ≤ sem f :=
  OmegaCompletePartialOrder.le_ωSup (approxChain f) k

/-- An input-output pair belongs to `sem f` iff it is realized at some finite call depth `k`. -/
theorem mem_sem_iff_exists_evalApprox (f : RecFun α β) (x : α) (y : β) :
    y ∈ sem f x ↔ ∃ k : ℕ, y ∈ evalApprox f k x := by
  rw [sem, Pi.ωSup_apply, Part.mem_ωSup]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hkeq : evalApprox f k x = Part.some y := hk.symm
    rw [hkeq]
    exact Part.mem_some y
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    exact (Part.eq_some_iff.mpr hk).symm

/-- If a total uninterpreted function `uf` agrees with a partial oracle `g` on all defined inputs,
then `evalFlat t uf` equals any result produced by `evalBodyPart t g`. -/
theorem evalFlat_eq_of_evalBodyPart {t : Cslib.FreeM (CallF α β) β} {g : α → Part β}
    {uf : α → β} {y : β}
    (hmem : y ∈ evalBodyPart t g)
    (hext : ∀ a v, v ∈ g a → uf a = v) :
    evalFlat t uf = y := by
  induction t using Cslib.FreeM.induction with
  | pure a =>
    rw [evalBodyPart_pure, Part.mem_some_iff] at hmem
    rw [evalFlat_pure, hmem]
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [evalBodyPart_liftBind, Part.mem_bind_iff] at hmem
      rcases hmem with ⟨v, hv, hy⟩
      rw [evalFlat_liftBind, hext arg v hv]
      exact ih v hy

/-- Partial equivalence of `f₁` and `f₂` restricted to a subset `D : Set α` of inputs:
whenever `x ∈ D` and both functions terminate on `x`, they return the same output. -/
def PartialEquivOn (f₁ f₂ : RecFun α β) (D : Set α) : Prop :=
  ∀ x ∈ D, ∀ y₁ y₂, y₁ ∈ sem f₁ x → y₂ ∈ sem f₂ x → y₁ = y₂

/-- Global partial equivalence of two recursive functions (Section 1): given the same input,
if both terminate they return the same output. -/
def PartialEquiv (f₁ f₂ : RecFun α β) : Prop :=
  PartialEquivOn f₁ f₂ Set.univ

theorem partialEquivOn_iff (f₁ f₂ : RecFun α β) (D : Set α) :
    PartialEquivOn f₁ f₂ D ↔ ∀ x ∈ D, ∀ y₁ y₂, y₁ ∈ sem f₁ x → y₂ ∈ sem f₂ x → y₁ = y₂ :=
  Iff.rfl

theorem partialEquiv_iff (f₁ f₂ : RecFun α β) :
    PartialEquiv f₁ f₂ ↔ ∀ x y₁ y₂, y₁ ∈ sem f₁ x → y₂ ∈ sem f₂ x → y₁ = y₂ := by
  simp [PartialEquiv, PartialEquivOn]

theorem partialEquiv_refl (f : RecFun α β) : PartialEquiv f f := by
  intro x _ y₁ y₂ h₁ h₂
  exact Part.mem_unique h₁ h₂

theorem partialEquiv_symm {f₁ f₂ : RecFun α β} (h : PartialEquiv f₁ f₂) :
    PartialEquiv f₂ f₁ := by
  intro x hx y₂ y₁ h₂ h₁
  exact (h x hx y₁ y₂ h₁ h₂).symm

/-- Partial equivalence together with everywhere termination yields total semantic equality. -/
theorem sem_eq_of_partialEquiv_of_dom {f₁ f₂ : RecFun α β}
    (hpe : PartialEquiv f₁ f₂)
    (hdom₁ : ∀ x, (sem f₁ x).Dom)
    (hdom₂ : ∀ x, (sem f₂ x).Dom) :
    sem f₁ = sem f₂ := by
  funext x
  have h₁ : (sem f₁ x).get (hdom₁ x) ∈ sem f₁ x := Part.get_mem (hdom₁ x)
  have h₂ : (sem f₂ x).get (hdom₂ x) ∈ sem f₂ x := Part.get_mem (hdom₂ x)
  have heq : (sem f₁ x).get (hdom₁ x) = (sem f₂ x).get (hdom₂ x) :=
    hpe x trivial _ _ h₁ h₂
  rw [Part.eq_some_iff.mpr h₁, Part.eq_some_iff.mpr h₂, heq]

/-- Ordered list of recursive call arguments executed by body `t` under oracle `uf`. -/
@[expose]
def callList (t : Cslib.FreeM (CallF α β) β) (uf : α → β) : List α :=
  Cslib.FreeM.foldFreeM (fun _ ↦ []) (fun | .call arg, k => arg :: k (uf arg)) t

@[simp]
theorem callList_pure (a : β) (uf : α → β) :
    callList (pure a : Cslib.FreeM (CallF α β) β) uf = [] :=
  Cslib.FreeM.foldFreeM_pure ..

theorem callList_liftBind (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    callList ((Cslib.FreeM.lift (CallF.call arg)).bind cont) uf =
      arg :: callList (cont (uf arg)) uf :=
  Cslib.FreeM.foldFreeM_lift_bind ..

@[simp]
theorem callList_bind_lift (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    callList (Cslib.FreeM.lift (CallF.call arg) >>= cont) uf =
      arg :: callList (cont (uf arg)) uf :=
  Cslib.FreeM.foldFreeM_lift_bind ..

@[simp]
theorem callList_call (arg : α) (uf : α → β) :
    callList (Cslib.FreeM.lift (CallF.call arg)) uf = [arg] :=
  Cslib.FreeM.foldFreeM_lift ..

theorem callList_bind (t : Cslib.FreeM (CallF α β) β)
    (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    callList (t.bind cont) uf = callList t uf ++ callList (cont (evalFlat t uf)) uf := by
  induction t using Cslib.FreeM.induction with
  | pure a =>
    rw [Cslib.FreeM.pure_bind, callList_pure, evalFlat_pure, List.nil_append]
  | lift_bind op k ih =>
    cases op with
    | call arg =>
      rw [Cslib.FreeM.bind_assoc, callList_liftBind, callList_liftBind, evalFlat_liftBind,
        List.cons_append]
      congr 1
      exact ih (uf arg)

@[simp]
theorem callList_map (f : β → β) (t : Cslib.FreeM (CallF α β) β) (uf : α → β) :
    callList (f <$> t) uf = callList t uf := by
  rw [← Cslib.FreeM.map_eq_map, ← Cslib.FreeM.bind_pure_comp, callList_bind]
  simp only [Function.comp_apply, callList_pure, List.append_nil]

/-- Set of recursive call parameters invoked by body `t` under oracle `uf`. -/
@[expose]
def callSet (t : Cslib.FreeM (CallF α β) β) (uf : α → β) : Set α :=
  { a | a ∈ callList t uf }

@[simp]
theorem mem_callSet_iff (t : Cslib.FreeM (CallF α β) β) (uf : α → β) (a : α) :
    a ∈ callSet t uf ↔ a ∈ callList t uf :=
  Iff.rfl

theorem callSet_eq_iff (t₁ t₂ : Cslib.FreeM (CallF α β) β) (uf₁ uf₂ : α → β) :
    callSet t₁ uf₁ = callSet t₂ uf₂ ↔ ∀ a, a ∈ callList t₁ uf₁ ↔ a ∈ callList t₂ uf₂ := by
  constructor
  · intro h a
    rw [← mem_callSet_iff, ← mem_callSet_iff, h]
  · intro h
    ext a
    exact h a

theorem callSet_bind (t : Cslib.FreeM (CallF α β) β)
    (cont : β → Cslib.FreeM (CallF α β) β) (uf : α → β) :
    callSet (t.bind cont) uf = callSet t uf ∪ callSet (cont (evalFlat t uf)) uf := by
  ext a
  simp only [mem_callSet_iff, Set.mem_union, callList_bind, List.mem_append]

/-- Predicate holding when input `x` drives `f` immediately to a base case in its top frame
(making zero recursive calls). -/
@[expose]
def isBaseInput (f : RecFun α β) (x : α) : Prop :=
  ∃ v : β, f.body x = (pure v : Cslib.FreeM (CallF α β) β)

theorem isBaseInput_iff (f : RecFun α β) (x : α) :
    isBaseInput f x ↔ ∃ v : β, f.body x = (pure v : Cslib.FreeM (CallF α β) β) :=
  Iff.rfl

/-- The set `in_B(f)` of top-frame base-case inputs of `f` (Section 5). -/
@[expose]
def baseInputs (f : RecFun α β) : Set α :=
  { x | isBaseInput f x }

theorem mem_baseInputs_iff (f : RecFun α β) (x : α) :
    x ∈ baseInputs f ↔ isBaseInput f x :=
  Iff.rfl

theorem callList_eq_nil_of_isBaseInput {f : RecFun α β} {x : α}
    (h : isBaseInput f x) (uf : α → β) :
    callList (f.body x) uf = [] := by
  rcases h with ⟨v, hv⟩
  rw [hv, callList_pure]

theorem callSet_eq_empty_of_isBaseInput {f : RecFun α β} {x : α}
    (h : isBaseInput f x) (uf : α → β) :
    callSet (f.body x) uf = ∅ := by
  ext a
  simp [callSet, callList_eq_nil_of_isBaseInput h uf]

/-- **Definition 1 (`def:relatedcalls`, Related Calls)**: recursive calls made by `f₁` (with
parameter `a₁`) and `f₂` (with parameter `a₂`) at input `x` under oracle `uf` are *related*
when both calls are made and their parameters are equal. -/
def IsRelatedCall (f₁ f₂ : RecFun α β) (uf : α → β) (x a₁ a₂ : α) : Prop :=
  a₁ ∈ callSet (f₁.body x) uf ∧ a₂ ∈ callSet (f₂.body x) uf ∧ a₁ = a₂

theorem isRelatedCall_iff (f₁ f₂ : RecFun α β) (uf : α → β) (x a₁ a₂ : α) :
    IsRelatedCall f₁ f₂ uf x a₁ a₂ ↔
      a₁ ∈ callSet (f₁.body x) uf ∧ a₂ ∈ callSet (f₂.body x) uf ∧ a₁ = a₂ :=
  Iff.rfl

/-- **Definition 2 (`def:sync`, Sync)**: two recursive functions `f₁` and `f₂` are in *sync*
if for every input they are called recursively at the top frame with the same sets of parameters,
or neither makes a recursive call (both parameter sets are empty). -/
def InSync (f₁ f₂ : RecFun α β) : Prop :=
  ∀ (x : α) (uf : α → β), callSet (f₁.body x) uf = callSet (f₂.body x) uf

theorem inSync_iff (f₁ f₂ : RecFun α β) :
    InSync f₁ f₂ ↔ ∀ (x : α) (uf : α → β), callSet (f₁.body x) uf = callSet (f₂.body x) uf :=
  Iff.rfl

/-- In synchronized functions, every top-frame recursive call on either side has a related call
on the other side. -/
theorem exists_relatedCall_of_inSync {f₁ f₂ : RecFun α β} (hsync : InSync f₁ f₂)
    (x : α) (uf : α → β) {a : α} (ha : a ∈ callSet (f₁.body x) uf) :
    ∃ a₂, IsRelatedCall f₁ f₂ uf x a a₂ :=
  ⟨a, ha, hsync x uf ▸ ha, rfl⟩

end Semantics

section Unrolling

/-- Instruction at a recursive call site inside an unrolled frame: either `stop` (leave as a
leaf recursive call) or `expand child` (inline the callee body and dispatch its sites via
`child`). -/
inductive ChildPlan : Type where
  /-- Leave the recursive call unexpanded as a leaf. -/
  | stop : ChildPlan
  /-- Inline the recursive call and apply `child i` to its `i`-th call site. -/
  | expand (child : ℕ → ChildPlan) : ChildPlan

namespace ChildPlan

/-- Inline a call once and leave all of its own recursive calls as leaves. -/
@[expose]
def once : ChildPlan :=
  .expand (fun _ ↦ .stop)

theorem once_eq_expand : once = .expand (fun _ ↦ .stop) :=
  rfl

/-- Build a child expansion from a finite list of per-site instructions. -/
@[expose]
def ofList (xs : List ChildPlan) : ChildPlan :=
  .expand (fun i ↦ xs.getD i .stop)

/-- Uniformly unroll every call site up to depth `d` (`0` = `stop`). -/
@[expose]
def uniform : ℕ → ChildPlan
  | 0 => .stop
  | d + 1 => .expand (fun _ ↦ uniform d)

/-- Predicate asserting that a `ChildPlan` has expansion depth at most `d`. -/
def HasDepthLe : ℕ → ChildPlan → Prop
  | _, .stop => True
  | 0, .expand _ => False
  | d + 1, .expand child => ∀ i, HasDepthLe d (child i)

theorem hasDepthLe_stop (d : ℕ) : HasDepthLe d .stop := by
  cases d <;> trivial

theorem hasDepthLe_expand_succ_iff (d : ℕ) (child : ℕ → ChildPlan) :
    HasDepthLe (d + 1) (.expand child) ↔ ∀ i, HasDepthLe d (child i) :=
  Iff.rfl

theorem hasDepthLe_uniform (d : ℕ) : HasDepthLe d (uniform d) := by
  induction d with
  | zero => exact hasDepthLe_stop 0
  | succ d ih =>
    intro _
    exact ih

theorem hasDepthLe_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {c : ChildPlan}
    (hc : HasDepthLe d₁ c) : HasDepthLe d₂ c := by
  induction c generalizing d₁ d₂ with
  | stop => exact hasDepthLe_stop d₂
  | expand child ih =>
    cases d₁ with
    | zero => exact False.elim hc
    | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ =>
        intro i
        exact ih i (Nat.le_of_succ_le_succ hle) (hc i)

end ChildPlan

/-- A finite pruned call-graph unrolling plan for a recursive function (Section 3).
The root frame is always expanded once, and `child site` gives the `ChildPlan` for the
`site`-th recursive call in the root frame. -/
@[ext]
structure UnrollPlan : Type where
  /-- Per-site unrolling instruction for recursive calls in the root frame. -/
  child : ℕ → ChildPlan

namespace UnrollPlan

/-- Expand only the root frame (zero extra unrollings). -/
@[expose]
def rootOnly : UnrollPlan :=
  ⟨fun _ ↦ .stop⟩

@[simp]
theorem rootOnly_child (i : ℕ) : rootOnly.child i = .stop :=
  rfl

/-- Build a root unrolling plan from a finite list of per-site `ChildPlan` instructions
(sites beyond the list default to `ChildPlan.stop`). -/
@[expose]
def ofList (xs : List ChildPlan) : UnrollPlan :=
  ⟨fun i ↦ xs.getD i .stop⟩

@[simp]
theorem ofList_child (xs : List ChildPlan) (i : ℕ) :
    (ofList xs).child i = xs.getD i .stop :=
  rfl

/-- Uniformly unroll every recursive call site up to extra depth `d`. -/
@[expose]
def uniform (d : ℕ) : UnrollPlan :=
  ⟨fun _ ↦ ChildPlan.uniform d⟩

/-- Predicate asserting that an unrolling plan has extra unrolling depth at most `d`. -/
def HasDepthLe (d : ℕ) (u : UnrollPlan) : Prop :=
  ∀ i, ChildPlan.HasDepthLe d (u.child i)

theorem hasDepthLe_iff (d : ℕ) (u : UnrollPlan) :
    HasDepthLe d u ↔ ∀ i, ChildPlan.HasDepthLe d (u.child i) :=
  Iff.rfl

theorem hasDepthLe_rootOnly (d : ℕ) : HasDepthLe d rootOnly :=
  fun _ ↦ ChildPlan.hasDepthLe_stop d

theorem hasDepthLe_uniform (d : ℕ) : HasDepthLe d (uniform d) :=
  fun _ ↦ ChildPlan.hasDepthLe_uniform d

theorem hasDepthLe_mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {u : UnrollPlan}
    (hu : HasDepthLe d₁ u) : HasDepthLe d₂ u :=
  fun i ↦ ChildPlan.hasDepthLe_mono hle (hu i)

end UnrollPlan

/-- A pair of finite unrolling plans `su = (su.left, su.right)` for two recursive functions
`f₁` and `f₂`. -/
@[ext]
structure UnrollPair where
  /-- Unrolling plan for `f₁`. -/
  left : UnrollPlan
  /-- Unrolling plan for `f₂`. -/
  right : UnrollPlan

variable {α : Type u} {β : Type v}

/-- Auxiliary traversal applying per-site expansion function `expand` to a single frame body `t`. -/
@[expose]
def unrollBodyAux (expand : ℕ → α → Cslib.FreeM (CallF α β) β) (site : ℕ) :
    Cslib.FreeM (CallF α β) β → Cslib.FreeM (CallF α β) β
  | .pure a => .pure a
  | .liftBind (.call arg) cont =>
      (expand site arg).bind (fun v ↦ unrollBodyAux expand (site + 1) (cont v))

@[simp]
theorem unrollBodyAux_pure (expand : ℕ → α → Cslib.FreeM (CallF α β) β) (site : ℕ) (a : β) :
    unrollBodyAux expand site (pure a : Cslib.FreeM (CallF α β) β) = pure a :=
  rfl

@[simp]
theorem unrollBodyAux_liftBind (expand : ℕ → α → Cslib.FreeM (CallF α β) β) (site : ℕ)
    (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) :
    unrollBodyAux expand site ((Cslib.FreeM.lift (CallF.call arg)).bind cont) =
      (expand site arg).bind (fun v ↦ unrollBodyAux expand (site + 1) (cont v)) :=
  rfl

@[simp]
theorem unrollBodyAux_bind_lift (expand : ℕ → α → Cslib.FreeM (CallF α β) β) (site : ℕ)
    (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) :
    unrollBodyAux expand site (Cslib.FreeM.lift (CallF.call arg) >>= cont) =
      expand site arg >>= fun v ↦ unrollBodyAux expand (site + 1) (cont v) :=
  rfl

@[simp]
theorem unrollBodyAux_call (expand : ℕ → α → Cslib.FreeM (CallF α β) β) (site : ℕ) (arg : α) :
    unrollBodyAux expand site (Cslib.FreeM.lift (CallF.call arg)) = expand site arg := by
  change (expand site arg).bind pure = expand site arg
  exact Cslib.FreeM.bind_pure _

@[simp]
theorem unrollBodyAux_map (expand : ℕ → α → Cslib.FreeM (CallF α β) β) (site : ℕ)
    (f : β → β) (t : Cslib.FreeM (CallF α β) β) :
    unrollBodyAux expand site (f <$> t) = f <$> unrollBodyAux expand site t := by
  induction t generalizing site with
  | pure a =>
    rw [← Cslib.FreeM.map_eq_map, Cslib.FreeM.map_pure, unrollBodyAux_pure, unrollBodyAux_pure,
      Cslib.FreeM.map_pure]
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [← Cslib.FreeM.map_eq_map, Cslib.FreeM.map_bind, unrollBodyAux_liftBind,
        unrollBodyAux_liftBind, Cslib.FreeM.map_bind]
      congr 1
      funext v
      simpa only [Cslib.FreeM.map_eq_map] using ih v (site + 1)

/-- Unroll a recursive call `f(x)` according to a `ChildPlan`. -/
@[expose]
def unrollChild (f : RecFun α β) : ChildPlan → α → Cslib.FreeM (CallF α β) β
  | .stop, x => call x
  | .expand child, x => unrollBodyAux (fun i a ↦ unrollChild f (child i) a) 0 (f.body x)

@[simp]
theorem unrollChild_stop (f : RecFun α β) (x : α) :
    unrollChild f .stop x = Cslib.FreeM.lift (CallF.call x) :=
  rfl

@[simp]
theorem unrollChild_expand (f : RecFun α β) (child : ℕ → ChildPlan) (x : α) :
    unrollChild f (.expand child) x =
      unrollBodyAux (fun i a ↦ unrollChild f (child i) a) 0 (f.body x) :=
  rfl

/-- Apply a finite unrolling plan `u` to a recursive function `f` at input `x`, yielding the
unrolled top-frame body `f^{su}(x)`. -/
@[expose]
def unrollBody (u : UnrollPlan) (f : RecFun α β) (x : α) : Cslib.FreeM (CallF α β) β :=
  unrollBodyAux (fun i a ↦ unrollChild f (u.child i) a) 0 (f.body x)

theorem unrollBody_apply (u : UnrollPlan) (f : RecFun α β) (x : α) :
    unrollBody u f x = unrollBodyAux (fun i a ↦ unrollChild f (u.child i) a) 0 (f.body x) :=
  rfl

/-- The recursive function `f^{u}` obtained by applying unrolling plan `u` to `f`. -/
@[expose]
def RecFun.unroll (f : RecFun α β) (u : UnrollPlan) : RecFun α β :=
  ⟨fun x ↦ unrollBody u f x⟩

private theorem unrollBodyAux_id (site : ℕ) (t : Cslib.FreeM (CallF α β) β) :
    unrollBodyAux (fun _ a ↦ call a) site t = t := by
  induction t generalizing site with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [← Cslib.FreeM.liftBind_eq]
      change (call arg).bind (fun v ↦ unrollBodyAux (fun _ a ↦ call a) (site + 1) (cont v)) =
        Cslib.FreeM.liftBind (.call arg) cont
      rw [Cslib.FreeM.liftBind_eq]
      congr 1
      funext v
      exact ih v (site + 1)

@[simp]
theorem unrollBody_rootOnly (f : RecFun α β) (x : α) :
    unrollBody UnrollPlan.rootOnly f x = f.body x :=
  unrollBodyAux_id 0 (f.body x)

@[simp]
theorem unrollChild_once (f : RecFun α β) (x : α) :
    unrollChild f ChildPlan.once x = f.body x :=
  unrollBodyAux_id 0 (f.body x)

@[simp]
theorem RecFun.unroll_rootOnly (f : RecFun α β) :
    f.unroll UnrollPlan.rootOnly = f := by
  ext x
  exact unrollBody_rootOnly f x

private theorem evalBodyPart_unrollBodyAux_le
    {expand : ℕ → α → Cslib.FreeM (CallF α β) β} {g₁ g₂ : α → Part β}
    (hexp : ∀ i a, g₁ a ≤ evalBodyPart (expand i a) g₂)
    (site : ℕ) (t : Cslib.FreeM (CallF α β) β) :
    evalBodyPart t g₁ ≤ evalBodyPart (unrollBodyAux expand site t) g₂ := by
  induction t generalizing site with
  | pure a =>
    exact le_rfl
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [← Cslib.FreeM.liftBind_eq]
      change evalBodyPart ((Cslib.FreeM.lift (CallF.call arg)).bind cont) g₁ ≤
        evalBodyPart ((expand site arg).bind
          (fun v ↦ unrollBodyAux expand (site + 1) (cont v))) g₂
      rw [evalBodyPart_liftBind, evalBodyPart_bind]
      intro y hy
      rw [Part.mem_bind_iff] at hy ⊢
      rcases hy with ⟨v, hv, hy⟩
      exact ⟨v, hexp site arg v hv, ih v (site + 1) y hy⟩

private theorem evalApprox_le_evalBodyPart_unrollChild (f : RecFun α β) (c : ChildPlan)
    (k : ℕ) (x : α) :
    evalApprox f k x ≤ evalBodyPart (unrollChild f c x) (evalApprox f k) := by
  induction c generalizing k x with
  | stop =>
    simp [unrollChild]
  | expand child ih =>
    cases k with
    | zero =>
      rw [evalApprox_zero]
      exact fun y hy ↦ False.elim (Part.notMem_none y hy)
    | succ j =>
      rw [evalApprox_succ, unrollChild]
      apply evalBodyPart_unrollBodyAux_le
      intro i a
      calc
        evalApprox f j a
            ≤ evalBodyPart (unrollChild f (child i) a) (evalApprox f j) := ih i j a
        _ ≤ evalBodyPart (unrollChild f (child i) a) (evalApprox f (j + 1)) :=
            evalBodyPart_mono _ (evalApprox_mono f (Nat.le_succ j))

/-- Key depth-descent inequality for finite unrollings: for any unrolling plan `u`, every
`(k + 1)`-depth evaluation of `f` is realized by evaluating the unrolled body `unrollBody u f x`
with leaf oracle `evalApprox f k`. -/
theorem evalApprox_succ_le_evalBodyPart_unroll (u : UnrollPlan) (f : RecFun α β) (k : ℕ) (x : α) :
    evalApprox f (k + 1) x ≤ evalBodyPart (unrollBody u f x) (evalApprox f k) := by
  rw [evalApprox_succ, unrollBody]
  exact evalBodyPart_unrollBodyAux_le
    (fun i a ↦ evalApprox_le_evalBodyPart_unrollChild f (u.child i) k a) 0 (f.body x)

private theorem evalBodyPart_unrollBodyAux_eq
    {expand : ℕ → α → Cslib.FreeM (CallF α β) β} {g : α → Part β}
    (hexp : ∀ i a, evalBodyPart (expand i a) g = g a)
    (site : ℕ) (t : Cslib.FreeM (CallF α β) β) :
    evalBodyPart (unrollBodyAux expand site t) g = evalBodyPart t g := by
  induction t generalizing site with
  | pure a =>
    rfl
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [← Cslib.FreeM.liftBind_eq]
      change evalBodyPart ((expand site arg).bind
          (fun v ↦ unrollBodyAux expand (site + 1) (cont v))) g =
        evalBodyPart ((Cslib.FreeM.lift (CallF.call arg)).bind cont) g
      rw [evalBodyPart_bind, evalBodyPart_liftBind, hexp site arg]
      congr 1
      funext v
      exact ih v (site + 1)

private theorem evalBodyPart_unrollChild_sem (f : RecFun α β) (c : ChildPlan) (x : α) :
    evalBodyPart (unrollChild f c x) (sem f) = sem f x := by
  induction c generalizing x with
  | stop =>
    simp [unrollChild]
  | expand child ih =>
    rw [unrollChild, evalBodyPart_unrollBodyAux_eq (fun i a ↦ ih i a), ← sem_apply_eq]

/-- Evaluating an unrolled body `unrollBody u f x` against the fixed-point semantics `sem f`
returns `sem f x`. -/
theorem evalBodyPart_unroll_sem (u : UnrollPlan) (f : RecFun α β) (x : α) :
    evalBodyPart (unrollBody u f x) (sem f) = sem f x := by
  rw [unrollBody, evalBodyPart_unrollBodyAux_eq
    (fun i a ↦ evalBodyPart_unrollChild_sem f (u.child i) a), ← sem_apply_eq]

/-- **Semantic preservation of unrolling** (used in Proposition 2, `prop:premisesound`):
applying any finite unrolling plan `u` to `f` does not change its denotational semantics. -/
theorem sem_unroll (f : RecFun α β) (u : UnrollPlan) :
    sem (f.unroll u) = sem f := by
  apply le_antisymm
  · apply sem_le_of_prefixedPoint
    intro x
    change evalBodyPart (unrollBody u f x) (sem f) ≤ sem f x
    rw [evalBodyPart_unroll_sem]
  · refine OmegaCompletePartialOrder.ωSup_le (approxChain f) (sem (f.unroll u)) ?_
    intro k
    rw [approxChain_apply]
    have hle : evalApprox f k ≤ evalApprox (f.unroll u) k := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        intro x
        calc
          evalApprox f (k + 1) x
              ≤ evalBodyPart (unrollBody u f x) (evalApprox f k) :=
                evalApprox_succ_le_evalBodyPart_unroll u f k x
          _ ≤ evalBodyPart (unrollBody u f x) (evalApprox (f.unroll u) k) :=
                evalBodyPart_mono _ ih
          _ = evalApprox (f.unroll u) (k + 1) x := (evalApprox_succ (f.unroll u) k x).symm
    exact le_trans hle (evalApprox_le_sem (f.unroll u) k)

/-- Auxiliary Boolean check tracking whether any expanded frame reached during the unrolled
execution hits a base case (`pure _`). -/
@[expose]
def reachesBaseAux (recBase : ℕ → α → Bool) (recEval : ℕ → α → β)
    (site : ℕ) : Cslib.FreeM (CallF α β) β → Bool
  | .pure _ => false
  | .liftBind (.call arg) cont =>
      recBase site arg ||
      reachesBaseAux recBase recEval (site + 1) (cont (recEval site arg))

@[simp]
theorem reachesBaseAux_pure (recBase : ℕ → α → Bool) (recEval : ℕ → α → β)
    (site : ℕ) (a : β) :
    reachesBaseAux recBase recEval site (pure a : Cslib.FreeM (CallF α β) β) = false :=
  rfl

@[simp]
theorem reachesBaseAux_liftBind (recBase : ℕ → α → Bool) (recEval : ℕ → α → β)
    (site : ℕ) (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) :
    reachesBaseAux recBase recEval site ((Cslib.FreeM.lift (CallF.call arg)).bind cont) =
      (recBase site arg ||
        reachesBaseAux recBase recEval (site + 1) (cont (recEval site arg))) :=
  rfl

@[simp]
theorem reachesBaseAux_bind_lift (recBase : ℕ → α → Bool) (recEval : ℕ → α → β)
    (site : ℕ) (arg : α) (cont : β → Cslib.FreeM (CallF α β) β) :
    reachesBaseAux recBase recEval site (Cslib.FreeM.lift (CallF.call arg) >>= cont) =
      (recBase site arg ||
        reachesBaseAux recBase recEval (site + 1) (cont (recEval site arg))) :=
  rfl

@[simp]
theorem reachesBaseAux_call (recBase : ℕ → α → Bool) (recEval : ℕ → α → β)
    (site : ℕ) (arg : α) :
    reachesBaseAux recBase recEval site (Cslib.FreeM.lift (CallF.call arg)) =
      recBase site arg := by
  change (recBase site arg || false) = recBase site arg
  exact Bool.or_false _

@[simp]
theorem reachesBaseAux_map (recBase : ℕ → α → Bool) (recEval : ℕ → α → β)
    (site : ℕ) (f : β → β) (t : Cslib.FreeM (CallF α β) β) :
    reachesBaseAux recBase recEval site (f <$> t) = reachesBaseAux recBase recEval site t := by
  induction t generalizing site with
  | pure a =>
    rw [← Cslib.FreeM.map_eq_map, Cslib.FreeM.map_pure, reachesBaseAux_pure, reachesBaseAux_pure]
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [← Cslib.FreeM.map_eq_map, Cslib.FreeM.map_bind, reachesBaseAux_liftBind,
        reachesBaseAux_liftBind]
      congr 1
      simpa only [Cslib.FreeM.map_eq_map] using ih (recEval site arg) (site + 1)

/-- Returns `true` iff unrolling `f(x)` under `ChildPlan` visits at least one expanded frame
that takes a base case (`pure _`), using leaf oracle `uf`. -/
@[expose]
def reachesBaseChild (f : RecFun α β) (uf : α → β) : ChildPlan → α → Bool
  | .stop, _ => false
  | .expand child, x =>
      match f.body x with
      | .pure _ => true
      | t =>
          reachesBaseAux
            (fun i a ↦ reachesBaseChild f uf (child i) a)
            (fun i a ↦ evalFlat (unrollChild f (child i) a) uf)
            0 t

@[simp]
theorem reachesBaseChild_stop (f : RecFun α β) (uf : α → β) (x : α) :
    reachesBaseChild f uf .stop x = false :=
  rfl

/-- Returns `true` iff evaluating `f` unrolled according to `u` on input `x` (with leaf oracle
`uf`) visits at least one expanded frame that immediately takes a base case. -/
@[expose]
def reachesBase (u : UnrollPlan) (f : RecFun α β) (uf : α → β) (x : α) : Bool :=
  match f.body x with
  | .pure _ => true
  | t =>
      reachesBaseAux
        (fun i a ↦ reachesBaseChild f uf (u.child i) a)
        (fun i a ↦ evalFlat (unrollChild f (u.child i) a) uf)
        0 t

theorem reachesBase_of_pure {u : UnrollPlan} {f : RecFun α β} {uf : α → β} {x : α} {a : β}
    (h : f.body x = pure a) : reachesBase u f uf x = true := by
  rw [← Cslib.FreeM.pure_eq_pure] at h
  rw [reachesBase, h]

theorem reachesBase_of_liftBind {u : UnrollPlan} {f : RecFun α β} {uf : α → β} {x : α}
    {arg : α} {cont : β → Cslib.FreeM (CallF α β) β}
    (h : f.body x = (Cslib.FreeM.lift (CallF.call arg)).bind cont) :
    reachesBase u f uf x =
      (reachesBaseChild f uf (u.child 0) arg ||
        reachesBaseAux
          (fun i a ↦ reachesBaseChild f uf (u.child i) a)
          (fun i a ↦ evalFlat (unrollChild f (u.child i) a) uf)
          1 (cont (evalFlat (unrollChild f (u.child 0) arg) uf))) := by
  rw [← Cslib.FreeM.liftBind_eq] at h
  rw [reachesBase, h]
  rfl

theorem reachesBaseChild_expand_of_pure {f : RecFun α β} {uf : α → β} {child : ℕ → ChildPlan}
    {x : α} {a : β} (h : f.body x = pure a) :
    reachesBaseChild f uf (.expand child) x = true := by
  rw [← Cslib.FreeM.pure_eq_pure] at h
  rw [reachesBaseChild, h]

theorem reachesBaseChild_expand_of_liftBind {f : RecFun α β} {uf : α → β} {child : ℕ → ChildPlan}
    {x : α} {arg : α} {cont : β → Cslib.FreeM (CallF α β) β}
    (h : f.body x = (Cslib.FreeM.lift (CallF.call arg)).bind cont) :
    reachesBaseChild f uf (.expand child) x =
      (reachesBaseChild f uf (child 0) arg ||
        reachesBaseAux
          (fun i a ↦ reachesBaseChild f uf (child i) a)
          (fun i a ↦ evalFlat (unrollChild f (child i) a) uf)
          1 (cont (evalFlat (unrollChild f (child 0) arg) uf))) := by
  rw [← Cslib.FreeM.liftBind_eq] at h
  rw [reachesBaseChild, h]
  rfl

private theorem reachesBaseAux_false (recEval : ℕ → α → β) (site : ℕ)
    (t : Cslib.FreeM (CallF α β) β) :
    reachesBaseAux (fun _ _ ↦ false) recEval site t = false := by
  induction t generalizing site with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op with
    | call arg =>
      rw [← Cslib.FreeM.liftBind_eq]
      simp only [reachesBaseAux, Bool.false_or]
      exact ih (recEval site arg) (site + 1)

theorem reachesBase_rootOnly_iff (f : RecFun α β) (uf : α → β) (x : α) :
    reachesBase UnrollPlan.rootOnly f uf x = true ↔ isBaseInput f x := by
  unfold reachesBase UnrollPlan.rootOnly isBaseInput
  cases h : f.body x with
  | pure v =>
    simp
  | liftBind op cont =>
    change reachesBaseAux (fun _ _ ↦ false) _ 0 (Cslib.FreeM.liftBind op cont) = true ↔ _
    rw [reachesBaseAux_false]
    constructor
    · intro hf
      cases hf
    · rintro ⟨v, hv⟩
      rw [← Cslib.FreeM.pure_eq_pure] at hv
      cases hv

/-- The **base-case domain** of `f₁, f₂` under unrolling pair `su` (Section 3): all inputs that
reach a base case in at least one of `f₁^{su}` or `f₂^{su}` (for some leaf oracle). -/
@[expose]
def baseCaseDomain (f₁ f₂ : RecFun α β) (su : UnrollPair) : Set α :=
  { x | ∃ uf : α → β,
      reachesBase su.left f₁ uf x = true ∨ reachesBase su.right f₂ uf x = true }

theorem mem_baseCaseDomain_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (x : α) :
    x ∈ baseCaseDomain f₁ f₂ su ↔
      ∃ uf : α → β, reachesBase su.left f₁ uf x = true ∨ reachesBase su.right f₂ uf x = true :=
  Iff.rfl

/-- The **step-case domain** of `f₁, f₂` under unrolling pair `su` (Section 3): the exact
complement of the base-case domain. -/
@[expose]
def stepCaseDomain (f₁ f₂ : RecFun α β) (su : UnrollPair) : Set α :=
  (baseCaseDomain f₁ f₂ su)ᶜ

theorem mem_stepCaseDomain_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (x : α) :
    x ∈ stepCaseDomain f₁ f₂ su ↔ x ∉ baseCaseDomain f₁ f₂ su :=
  Iff.rfl

theorem mem_baseCaseDomain_of_isBaseInput_left {f₁ f₂ : RecFun α β} [Nonempty β]
    (su : UnrollPair) {x : α} (hx : isBaseInput f₁ x) :
    x ∈ baseCaseDomain f₁ f₂ su := by
  rcases ‹Nonempty β› with ⟨b₀⟩
  refine ⟨fun _ ↦ b₀, Or.inl ?_⟩
  rcases hx with ⟨v, hv⟩
  rw [← Cslib.FreeM.pure_eq_pure] at hv
  rw [reachesBase, hv]

theorem mem_baseCaseDomain_of_isBaseInput_right {f₁ f₂ : RecFun α β} [Nonempty β]
    (su : UnrollPair) {x : α} (hx : isBaseInput f₂ x) :
    x ∈ baseCaseDomain f₁ f₂ su := by
  rcases ‹Nonempty β› with ⟨b₀⟩
  refine ⟨fun _ ↦ b₀, Or.inr ?_⟩
  rcases hx with ⟨v, hv⟩
  rw [← Cslib.FreeM.pure_eq_pure] at hv
  rw [reachesBase, hv]

/-- **Definition 3 (`def:Sync-Unrolling`, Sync-Unrolling on a domain `D`)**: an unrolling pair
`su` synchronizes `f₁` and `f₂` on `D` if after applying `su`, the sets of leaf recursive calls
on both sides are identical for every input `x ∈ D` and every leaf oracle `uf`. -/
def IsSyncUnrollingOn (f₁ f₂ : RecFun α β) (su : UnrollPair) (D : Set α) : Prop :=
  ∀ x ∈ D, ∀ uf : α → β,
    callSet (unrollBody su.left f₁ x) uf = callSet (unrollBody su.right f₂ x) uf

theorem isSyncUnrollingOn_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (D : Set α) :
    IsSyncUnrollingOn f₁ f₂ su D ↔
      ∀ x ∈ D, ∀ uf : α → β,
        callSet (unrollBody su.left f₁ x) uf = callSet (unrollBody su.right f₂ x) uf :=
  Iff.rfl

/-- **Definition 3 (`def:Sync-Unrolling`, Sync-Unrolling)**: `su` is a sync-unrolling of `f₁`
and `f₂` if applying `su` equalizes the sets of leaf recursive calls on both sides throughout
the step-case domain `stepCaseDomain f₁ f₂ su`. -/
def IsSyncUnrolling (f₁ f₂ : RecFun α β) (su : UnrollPair) : Prop :=
  IsSyncUnrollingOn f₁ f₂ su (stepCaseDomain f₁ f₂ su)

theorem isSyncUnrolling_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) :
    IsSyncUnrolling f₁ f₂ su ↔ IsSyncUnrollingOn f₁ f₂ su (stepCaseDomain f₁ f₂ su) :=
  Iff.rfl

theorem inSync_unroll_iff_isSyncUnrollingOn_univ (f₁ f₂ : RecFun α β) (su : UnrollPair) :
    InSync (f₁.unroll su.left) (f₂.unroll su.right) ↔
      IsSyncUnrollingOn f₁ f₂ su Set.univ := by
  simp [InSync, IsSyncUnrollingOn, RecFun.unroll]

end Unrolling

end Papers.arxiv_2207_14364
