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

public import Papers.arxiv_2207_14364.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Defs

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith

/-!
# Soundness of Proof Rules and Verification Algorithms

This module formalizes the proof rules, soundness propositions, complexity comparison, and
verification algorithms from Chaked R. J. Sayedoff and Ofer Strichman, *Regression verification of
unbalanced recursive functions with multiple calls (long version)* (`arXiv:2207.14364`).

## Main definitions

- `SatisfiesSpec`: partial-correctness Hoare specification for a partial function (Eq. (1)).
- `PartEqRelationalPremise`, `StepEquivUF`: relational and UF-abstraction premises of `(PART-EQ)`
  (Eq. (2), `eq:rvtrule`).
- `PathBaseEquiv`, `PathStepEquiv`, `PathBaseEquivOn`, `PathStepEquivOn`: base-case and
  step-case premises of `(PATH-PART-EQ)` and `(FULL-PART-EQ)`.
- `blockBody`, `getNaturalBaseCase`, `getBaseCasePrecondition`: the two-step
  `GetBaseCasePrecondition` transformation (Section 3.1, Figs. `fig:gbc-1` and `fig:f1f2bc`).
- `SameCallSkeleton`, `NonNested`: structural independence of recursive call arguments from
  earlier call return values.
- `DepthBoundedSymExec`, `SymExecPath`, `SymExecCover`: formal symbolic-execution verifiers for
  Algorithm 1 (`alg:ExtendedBaseProof`).
- `callTreeNodes`, `callTreeLeaves`: call-tree size bounds for Section 3.1.1.
- `FindSyncUnrollingWitness`, `ShiftEquivariantOn`: Algorithm 3 (`alg:Findunrolling`) counterexample
  specification and shift-equivariance lift to global sync-unrollings.
- `partDomain`, `provePartEq`: Section 5 domain partitions `part(f₁, f₂, p)` and Algorithm 4
  (`alg:provemcr`).

## Main results

- `hoare_recursion_sound`: soundness of Hoare's recursion rule (Eq. (1), `eqn:parteq`).
- `partEq_relational_sound`, `partEq_uf_implies_relational`, `partEq_sound`: soundness of RVT's
  rule `(PART-EQ)` (Eq. (2), `eq:rvtrule`).
- `pathPartEq_sound`, `pathPartEq_sound_baseCaseDomain`: **Proposition 1** (`prop:pathsound`) —
  soundness of `(PATH-PART-EQ)`.
- `getNaturalBaseCase_eq_baseInputs`, `baseCaseDomain_eq_getBaseCasePrecondition`: exactness of
  the two-step base-case precondition computation.
- `provePathBaseEquiv_sound`, `pathStepEquiv_step_sound`, `pathPremises_sound`:
  **Proposition 2** (`prop:premisesound`) and soundness of Algorithms 1 and 2.
- `callTreeNodes_ge_pow`, `callTreeNodes_mul_sub_one`, `symExec_lt_cbmc_bound`: Section 3.1.1
  complexity separation between monolithic unwinding and DFS symbolic execution.
- `findSyncUnrolling_witness_mem_stepCaseDomain`,
  `findSyncUnrolling_global_sync_of_shiftEquivariant`: Algorithm 3 soundness and global lifting.
- `fullPartEq_sound_cover`, `fullPartEq_sound`, `fullPartEq_sound_feasible`:
  **Proposition 3** (Section 5) — soundness of `(FULL-PART-EQ)`.
- `checkFeasibility_iff_disjoint`, `provePartEq_sound`: feasibility check
  (Fig. `fig:checkfeasibility`) and end-to-end soundness of Algorithm 4 (`alg:provemcr`).
-/

public section

namespace Papers.arxiv_2207_14364

universe u v

section HoareAndPartEq

variable {α : Type u} {β : Type v}

/-- Partial-correctness Hoare specification: whenever input `x` satisfies precondition `p` and
`g x` terminates with `y`, postcondition `q x y` holds. -/
def SatisfiesSpec (g : α → Part β) (p : α → Prop) (q : α → β → Prop) : Prop :=
  ∀ x, p x → ∀ y, y ∈ g x → q x y

theorem satisfiesSpec_iff (g : α → Part β) (p : α → Prop) (q : α → β → Prop) :
    SatisfiesSpec g p q ↔ ∀ x, p x → ∀ y, y ∈ g x → q x y :=
  Iff.rfl

/-- **Eq. (1) (`eqn:parteq`, Hoare 1971)**: soundness of Hoare's inference rule for a recursive
procedure. If assuming `{p} call f {q}` for recursive calls implies `{p} body f {q}`, then
`{p} call f {q}` holds for the least fixed-point semantics `sem f`. -/
theorem hoare_recursion_sound (f : RecFun α β) (p : α → Prop) (q : α → β → Prop)
    (hstep : ∀ g : α → Part β, SatisfiesSpec g p q → SatisfiesSpec (stepFun f g) p q) :
    SatisfiesSpec (sem f) p q := by
  have happrox : ∀ k : ℕ, SatisfiesSpec (evalApprox f k) p q := by
    intro k
    induction k with
    | zero =>
      intro x _ y hy
      exact False.elim (Part.notMem_none y hy)
    | succ k ih =>
      intro x hx y hy
      rw [evalApprox_succ] at hy
      exact hstep (evalApprox f k) ih x hx y hy
  intro x hx y hy
  rw [mem_sem_iff_exists_evalApprox] at hy
  rcases hy with ⟨k, hk⟩
  exact happrox k x hx y hk

/-- Relational premise of rule `(PART-EQ)` (Eq. (2), `eq:rvtrule`): assuming partial equivalence
of the recursive call oracles `g₁` and `g₂` implies partial equivalence of the bodies
`stepFun f₁ g₁` and `stepFun f₂ g₂`. -/
def PartEqRelationalPremise (f₁ f₂ : RecFun α β) : Prop :=
  ∀ g₁ g₂ : α → Part β,
    (∀ a v₁ v₂, v₁ ∈ g₁ a → v₂ ∈ g₂ a → v₁ = v₂) →
    (∀ x y₁ y₂, y₁ ∈ stepFun f₁ g₁ x → y₂ ∈ stepFun f₂ g₂ x → y₁ = y₂)

private theorem partialEquiv_of_evalApprox_pair {f₁ f₂ : RecFun α β}
    (h : ∀ k₁ k₂ x y₁ y₂, y₁ ∈ evalApprox f₁ k₁ x → y₂ ∈ evalApprox f₂ k₂ x → y₁ = y₂) :
    PartialEquiv f₁ f₂ := by
  rw [partialEquiv_iff]
  intro x y₁ y₂ h₁ h₂
  rw [mem_sem_iff_exists_evalApprox] at h₁ h₂
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  exact h k₁ k₂ x y₁ y₂ hk₁ hk₂

/-- Soundness of rule `(PART-EQ)` in its relational Hoare form (Eq. (2), `eq:rvtrule`). -/
theorem partEq_relational_sound {f₁ f₂ : RecFun α β}
    (hprem : PartEqRelationalPremise f₁ f₂) :
    PartialEquiv f₁ f₂ := by
  have happrox : ∀ k : ℕ, ∀ x y₁ y₂,
      y₁ ∈ evalApprox f₁ k x → y₂ ∈ evalApprox f₂ k x → y₁ = y₂ := by
    intro k
    induction k with
    | zero =>
      intro x y₁ _ hy₁ _
      exact False.elim (Part.notMem_none y₁ hy₁)
    | succ k ih =>
      intro x y₁ y₂ hy₁ hy₂
      rw [evalApprox_succ] at hy₁ hy₂
      exact hprem (evalApprox f₁ k) (evalApprox f₂ k) ih x y₁ y₂ hy₁ hy₂
  exact partialEquiv_of_evalApprox_pair fun k₁ k₂ x y₁ y₂ hk₁ hk₂ ↦
    happrox (max k₁ k₂) x y₁ y₂
      (evalApprox_mono f₁ (le_max_left k₁ k₂) x y₁ hk₁)
      (evalApprox_mono f₂ (le_max_right k₁ k₂) x y₂ hk₂)

/-- RVT's uninterpreted-function (UF) abstraction check for `(PART-EQ)` (Section 2, Fig. 3):
replacing recursive calls in both top frames with the same uninterpreted function `uf` yields
identical outputs for all inputs. -/
def StepEquivUF (f₁ f₂ : RecFun α β) : Prop :=
  ∀ (uf : α → β) (x : α), evalFlat (f₁.body x) uf = evalFlat (f₂.body x) uf

theorem stepEquivUF_iff (f₁ f₂ : RecFun α β) :
    StepEquivUF f₁ f₂ ↔
      ∀ (uf : α → β) (x : α), evalFlat (f₁.body x) uf = evalFlat (f₂.body x) uf :=
  Iff.rfl

/-- Build a single total uninterpreted function `uf : α → β` simultaneously extending two
mutually consistent partial functions `g₁, g₂ : α → Part β` (using a witness `d : β`). -/
private theorem exists_common_uf {g₁ g₂ : α → Part β} (d : β)
    (hcompat : ∀ a v₁ v₂, v₁ ∈ g₁ a → v₂ ∈ g₂ a → v₁ = v₂) :
    ∃ uf : α → β, (∀ a v₁, v₁ ∈ g₁ a → uf a = v₁) ∧ (∀ a v₂, v₂ ∈ g₂ a → uf a = v₂) := by
  classical
  refine ⟨fun a ↦
      if h₁ : (g₁ a).Dom then (g₁ a).get h₁
      else if h₂ : (g₂ a).Dom then (g₂ a).get h₂
      else d, ?_, ?_⟩
  · intro a v₁ hv₁
    dsimp only
    have hdom₁ : (g₁ a).Dom := Part.dom_iff_mem.mpr ⟨v₁, hv₁⟩
    rw [dite_eq_left hdom₁]
    exact Part.mem_unique (Part.get_mem hdom₁) hv₁
  · intro a v₂ hv₂
    dsimp only
    by_cases hdom₁ : (g₁ a).Dom
    · rw [dite_eq_left hdom₁]
      exact hcompat a _ v₂ (Part.get_mem hdom₁) hv₂
    · have hdom₂ : (g₂ a).Dom := Part.dom_iff_mem.mpr ⟨v₂, hv₂⟩
      rw [dite_eq_right hdom₁, dite_eq_left hdom₂]
      exact Part.mem_unique (Part.get_mem hdom₂) hv₂

/-- Replacing recursive calls with a shared uninterpreted function satisfies the relational
premise of `(PART-EQ)` (Section 2, `eq:rvtrule`). -/
theorem partEq_uf_implies_relational {f₁ f₂ : RecFun α β}
    (huf : StepEquivUF f₁ f₂) :
    PartEqRelationalPremise f₁ f₂ := by
  intro g₁ g₂ hcompat x y₁ y₂ hy₁ hy₂
  rcases exists_common_uf y₁ hcompat with ⟨uf, hext₁, hext₂⟩
  have h1 : evalFlat (f₁.body x) uf = y₁ := evalFlat_eq_of_evalBodyPart hy₁ hext₁
  have h2 : evalFlat (f₂.body x) uf = y₂ := evalFlat_eq_of_evalBodyPart hy₂ hext₂
  rw [← h1, ← h2]
  exact huf uf x

/-- **Eq. (2) (`eq:rvtrule`, Godlin & Strichman 2009)**: soundness of RVT's rule `(PART-EQ)`. -/
theorem partEq_sound {f₁ f₂ : RecFun α β} (huf : StepEquivUF f₁ f₂) :
    PartialEquiv f₁ f₂ :=
  partEq_relational_sound (partEq_uf_implies_relational huf)

end HoareAndPartEq

section PathPartEq

variable {α : Type u} {β : Type v}

/-- Base-case equivalence premise `(PATH-BASE-EQUIV)` restricted to a subdomain `D` and base-case
predicate `B`: the unrolled functions `f₁^{su}` and `f₂^{su}` are partially equivalent on
`D ∩ B`. -/
def PathBaseEquivOn (f₁ f₂ : RecFun α β) (su : UnrollPair) (D B : Set α) : Prop :=
  PartialEquivOn (f₁.unroll su.left) (f₂.unroll su.right) (D ∩ B)

/-- Step-case equivalence premise `(PATH-STEP-EQUIV)` restricted to a subdomain `D` and complement
`Bᶜ` of the base-case predicate: replacing leaf recursive calls in `f₁^{su}` and `f₂^{su}` with
the same uninterpreted function `uf` yields equal outputs on `D ∩ Bᶜ`. -/
def PathStepEquivOn (f₁ f₂ : RecFun α β) (su : UnrollPair) (D B : Set α) : Prop :=
  ∀ x ∈ D ∩ Bᶜ, ∀ uf : α → β,
    evalFlat (unrollBody su.left f₁ x) uf = evalFlat (unrollBody su.right f₂ x) uf

/-- Single-path base-case equivalence premise `(PATH-BASE-EQUIV)(f₁^{su}, f₂^{su})` on base-case
domain `B` (Section 3, Eq. `(PATH-PART-EQ)`). -/
def PathBaseEquiv (f₁ f₂ : RecFun α β) (su : UnrollPair) (B : Set α) : Prop :=
  PartialEquivOn (f₁.unroll su.left) (f₂.unroll su.right) B

/-- Single-path step-case equivalence premise `(PATH-STEP-EQUIV)(f₁^{su}, f₂^{su})` on step-case
domain `Bᶜ` (Section 3, Eq. `(PATH-PART-EQ)`). -/
def PathStepEquiv (f₁ f₂ : RecFun α β) (su : UnrollPair) (B : Set α) : Prop :=
  ∀ x ∈ Bᶜ, ∀ uf : α → β,
    evalFlat (unrollBody su.left f₁ x) uf = evalFlat (unrollBody su.right f₂ x) uf

theorem pathBaseEquivOn_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (D B : Set α) :
    PathBaseEquivOn f₁ f₂ su D B ↔
      PartialEquivOn (f₁.unroll su.left) (f₂.unroll su.right) (D ∩ B) :=
  Iff.rfl

theorem pathStepEquivOn_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (D B : Set α) :
    PathStepEquivOn f₁ f₂ su D B ↔
      ∀ x ∈ D ∩ Bᶜ, ∀ uf : α → β,
        evalFlat (unrollBody su.left f₁ x) uf = evalFlat (unrollBody su.right f₂ x) uf :=
  Iff.rfl

theorem pathBaseEquiv_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (B : Set α) :
    PathBaseEquiv f₁ f₂ su B ↔ PartialEquivOn (f₁.unroll su.left) (f₂.unroll su.right) B :=
  Iff.rfl

theorem pathStepEquiv_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (B : Set α) :
    PathStepEquiv f₁ f₂ su B ↔
      ∀ x ∈ Bᶜ, ∀ uf : α → β,
        evalFlat (unrollBody su.left f₁ x) uf = evalFlat (unrollBody su.right f₂ x) uf :=
  Iff.rfl

theorem pathBaseEquivOn_univ_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (B : Set α) :
    PathBaseEquivOn f₁ f₂ su Set.univ B ↔ PathBaseEquiv f₁ f₂ su B := by
  simp [PathBaseEquivOn, PathBaseEquiv]

theorem pathStepEquivOn_univ_iff (f₁ f₂ : RecFun α β) (su : UnrollPair) (B : Set α) :
    PathStepEquivOn f₁ f₂ su Set.univ B ↔ PathStepEquiv f₁ f₂ su B := by
  simp [PathStepEquivOn, PathStepEquiv]

/-- Core inductive step for unrolled UF-abstraction: if `evalApprox f₁ m₁` and
`evalApprox f₂ m₂` are mutually consistent everywhere, and `f₁^{su}(x)` agrees with `f₂^{su}(x)`
for every total uninterpreted function `uf`, then `evalApprox f₁ (m₁ + 1) x` and
`evalApprox f₂ (m₂ + 1) x` agree. -/
private theorem step_induction_unroll_uf {f₁ f₂ : RecFun α β} {su : UnrollPair}
    {m₁ m₂ : ℕ} {x : α} {y₁ y₂ : β}
    (hcompat : ∀ a v₁ v₂, v₁ ∈ evalApprox f₁ m₁ a → v₂ ∈ evalApprox f₂ m₂ a → v₁ = v₂)
    (huf : ∀ uf : α → β,
      evalFlat (unrollBody su.left f₁ x) uf = evalFlat (unrollBody su.right f₂ x) uf)
    (hy₁ : y₁ ∈ evalApprox f₁ (m₁ + 1) x)
    (hy₂ : y₂ ∈ evalApprox f₂ (m₂ + 1) x) :
    y₁ = y₂ := by
  rcases exists_common_uf y₁ hcompat with ⟨uf, hext₁, hext₂⟩
  have hu₁ : y₁ ∈ evalBodyPart (unrollBody su.left f₁ x) (evalApprox f₁ m₁) :=
    evalApprox_succ_le_evalBodyPart_unroll su.left f₁ m₁ x y₁ hy₁
  have hu₂ : y₂ ∈ evalBodyPart (unrollBody su.right f₂ x) (evalApprox f₂ m₂) :=
    evalApprox_succ_le_evalBodyPart_unroll su.right f₂ m₂ x y₂ hy₂
  have hf₁ : evalFlat (unrollBody su.left f₁ x) uf = y₁ :=
    evalFlat_eq_of_evalBodyPart hu₁ hext₁
  have hf₂ : evalFlat (unrollBody su.right f₂ x) uf = y₂ :=
    evalFlat_eq_of_evalBodyPart hu₂ hext₂
  rw [← hf₁, ← hf₂]
  exact huf uf

/-- **Proposition 1 (`prop:pathsound`, general domain split)**: Rule `(PATH-PART-EQ)` is sound.
For any finite unrolling pair `su` and any domain split `B : Set α`, if `(PATH-BASE-EQUIV)` holds
on `B` and `(PATH-STEP-EQUIV)` holds on `Bᶜ`, then `f₁` and `f₂` are partially equivalent. -/
theorem pathPartEq_sound {f₁ f₂ : RecFun α β} {su : UnrollPair} {B : Set α}
    (hbase : PathBaseEquiv f₁ f₂ su B)
    (hstep : PathStepEquiv f₁ f₂ su B) :
    PartialEquiv f₁ f₂ := by
  have hbase' := (partialEquivOn_iff (f₁.unroll su.left) (f₂.unroll su.right) B).mp hbase
  have hbound : ∀ n : ℕ, ∀ k₁ k₂ : ℕ, k₁ + k₂ = n →
      ∀ x y₁ y₂, y₁ ∈ evalApprox f₁ k₁ x → y₂ ∈ evalApprox f₂ k₂ x → y₁ = y₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k₁ k₂ hsum x y₁ y₂ hy₁ hy₂
      cases k₁ with
      | zero => exact False.elim (Part.notMem_none y₁ hy₁)
      | succ m₁ =>
        cases k₂ with
        | zero => exact False.elim (Part.notMem_none y₂ hy₂)
        | succ m₂ =>
          by_cases hx : x ∈ B
          · have h₁ : y₁ ∈ sem (f₁.unroll su.left) x := by
              rw [sem_unroll]
              exact evalApprox_le_sem f₁ (m₁ + 1) x y₁ hy₁
            have h₂ : y₂ ∈ sem (f₂.unroll su.right) x := by
              rw [sem_unroll]
              exact evalApprox_le_sem f₂ (m₂ + 1) x y₂ hy₂
            exact hbase' x hx y₁ y₂ h₁ h₂
          · apply step_induction_unroll_uf (su := su) _ (hstep x hx) hy₁ hy₂
            intro a v₁ v₂ hv₁ hv₂
            exact ih (m₁ + m₂) (by omega) m₁ m₂ rfl a v₁ v₂ hv₁ hv₂
  exact partialEquiv_of_evalApprox_pair fun k₁ k₂ x y₁ y₂ hk₁ hk₂ ↦
    hbound (k₁ + k₂) k₁ k₂ rfl x y₁ y₂ hk₁ hk₂

/-- **Proposition 1 (`prop:pathsound`, canonical base-case/step-case split)**: specialization of
`pathPartEq_sound` to `baseCaseDomain f₁ f₂ su` and its complement `stepCaseDomain f₁ f₂ su`. -/
theorem pathPartEq_sound_baseCaseDomain {f₁ f₂ : RecFun α β} {su : UnrollPair}
    (hbase : PathBaseEquiv f₁ f₂ su (baseCaseDomain f₁ f₂ su))
    (hstep : PathStepEquiv f₁ f₂ su (baseCaseDomain f₁ f₂ su)) :
    PartialEquiv f₁ f₂ :=
  pathPartEq_sound hbase hstep

end PathPartEq

section BaseCasePreconditionAndSymExec

variable {α : Type u} {β : Type v}

/-- Step 1 of `GetBaseCasePrecondition` (Section 3.1, Fig. `fig:gbc-1`): replace every recursive
call with `block` (`assume(false)`, returning `none`). -/
@[expose]
def blockBody (t : Cslib.FreeM (CallF α β) β) : Option β :=
  Cslib.FreeM.foldFreeM some (fun | .call _, _ => none) t

/-- The natural top-frame base-case precondition `ρ_i` computed by Step 1 of
`GetBaseCasePrecondition` (and `GetNaturalBaseCasePrecondition` in Sections 4–5). -/
@[expose]
def getNaturalBaseCase (f : RecFun α β) : Set α :=
  { x | (blockBody (f.body x)).isSome }

/-- Exactness of Step 1 of `GetBaseCasePrecondition` (Section 3.1, Fig. `fig:gbc-1`):
the feasible inputs of the `block`-instrumented program are precisely the top-frame base-case
inputs `baseInputs f`. -/
theorem getNaturalBaseCase_eq_baseInputs (f : RecFun α β) :
    getNaturalBaseCase f = baseInputs f := by
  ext x
  simp only [getNaturalBaseCase, Set.mem_ofPred_eq, mem_baseInputs_iff, isBaseInput_iff, blockBody]
  cases h : f.body x with
  | pure v =>
    rw [Cslib.FreeM.pure_eq_pure, Cslib.FreeM.foldFreeM_pure]
    simp
  | liftBind op cont =>
    cases op with
    | call arg =>
      rw [Cslib.FreeM.liftBind_eq, Cslib.FreeM.foldFreeM_lift_bind]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
      intro v hv
      rw [← Cslib.FreeM.liftBind_eq, ← Cslib.FreeM.pure_eq_pure] at hv
      cases hv

/-- Step 2 of `GetBaseCasePrecondition` (Section 3.1, Fig. `fig:f1f2bc`): compute `bcpc` by
setting `bc_flag` whenever any expanded frame reaches `ρ_i` and replacing leaf recursive calls
with `ret` returning a fixed value `retVal : β`. -/
@[expose]
def getBaseCasePrecondition (f : RecFun α β) (u : UnrollPlan) (retVal : β) : Set α :=
  { x | reachesBase u f (fun _ ↦ retVal) x = true }

theorem mem_getBaseCasePrecondition_iff (f : RecFun α β) (u : UnrollPlan) (retVal : β) (x : α) :
    x ∈ getBaseCasePrecondition f u retVal ↔ reachesBase u f (fun _ ↦ retVal) x = true :=
  Iff.rfl

/-- Two bodies have the same recursive call skeleton when they perform the exact same sequence
of recursive call arguments regardless of the return values supplied to continuations. -/
inductive SameCallSkeleton :
    Cslib.FreeM (CallF α β) β → Cslib.FreeM (CallF α β) β → Prop where
  /-- Any two base-case return leaves share the same (empty) call skeleton. -/
  | pure (a b : β) : SameCallSkeleton (.pure a) (.pure b)
  /-- Two call nodes share the same skeleton when they pass the same argument `arg` and their
  continuations share the same skeleton for all return values. -/
  | liftBind (arg : α) (k₁ k₂ : β → Cslib.FreeM (CallF α β) β)
      (hk : ∀ v₁ v₂, SameCallSkeleton (k₁ v₁) (k₂ v₂)) :
      SameCallSkeleton (.liftBind (.call arg) k₁) (.liftBind (.call arg) k₂)

/-- A recursive function is *non-nested* (call-control independent) if on every input `x`, the
sequence of recursive call arguments made by `f.body x` does not depend on the values returned by
earlier recursive calls. -/
def NonNested (f : RecFun α β) : Prop :=
  ∀ x : α, SameCallSkeleton (f.body x) (f.body x)

theorem nonNested_iff (f : RecFun α β) :
    NonNested f ↔ ∀ x : α, SameCallSkeleton (f.body x) (f.body x) :=
  Iff.rfl

theorem SameCallSkeleton.callList_eq {t₁ t₂ : Cslib.FreeM (CallF α β) β}
    (h : SameCallSkeleton t₁ t₂) (uf₁ uf₂ : α → β) :
    callList t₁ uf₁ = callList t₂ uf₂ := by
  induction h with
  | pure a b =>
    rw [Cslib.FreeM.pure_eq_pure, callList_pure, callList_pure]
  | liftBind arg k₁ k₂ _ ih =>
    rw [Cslib.FreeM.liftBind_eq, Cslib.FreeM.liftBind_eq, callList_liftBind, callList_liftBind]
    congr 1
    exact ih (uf₁ arg) (uf₂ arg)

private theorem reachesBaseAux_eq_of_sameCallSkeleton
    {recBase₁ recBase₂ : ℕ → α → Bool} {recEval₁ recEval₂ : ℕ → α → β}
    (hbase : ∀ i a, recBase₁ i a = recBase₂ i a)
    {t₁ t₂ : Cslib.FreeM (CallF α β) β} (h : SameCallSkeleton t₁ t₂) (site : ℕ) :
    reachesBaseAux recBase₁ recEval₁ site t₁ = reachesBaseAux recBase₂ recEval₂ site t₂ := by
  induction h generalizing site with
  | pure a b => rfl
  | liftBind arg k₁ k₂ _ ih =>
    rw [Cslib.FreeM.liftBind_eq, Cslib.FreeM.liftBind_eq, reachesBaseAux_liftBind,
      reachesBaseAux_liftBind, hbase site arg]
    congr 1
    exact ih (recEval₁ site arg) (recEval₂ site arg) (site + 1)

private theorem reachesBaseChild_indep_of_nonNested {f : RecFun α β} (hf : NonNested f)
    (c : ChildPlan) (uf₁ uf₂ : α → β) (x : α) :
    reachesBaseChild f uf₁ c x = reachesBaseChild f uf₂ c x := by
  induction c generalizing x with
  | stop => rfl
  | expand child ih =>
    have hsk : SameCallSkeleton (f.body x) (f.body x) := hf x
    cases hbody : f.body x with
    | pure a =>
      rw [Cslib.FreeM.pure_eq_pure] at hbody
      rw [reachesBaseChild_expand_of_pure hbody, reachesBaseChild_expand_of_pure hbody]
    | liftBind op cont =>
      cases op with
      | call arg =>
        rw [hbody] at hsk
        cases hsk with
        | liftBind _ _ _ hk =>
          rw [Cslib.FreeM.liftBind_eq] at hbody
          rw [reachesBaseChild_expand_of_liftBind hbody,
            reachesBaseChild_expand_of_liftBind hbody, ih 0 arg]
          congr 1
          exact reachesBaseAux_eq_of_sameCallSkeleton
            (fun i a ↦ ih i a) (hk _ _) 1

/-- For non-nested recursive functions, `reachesBase` is independent of the leaf oracle `uf`. -/
theorem reachesBase_indep_of_nonNested {f : RecFun α β} (hf : NonNested f)
    (u : UnrollPlan) (uf₁ uf₂ : α → β) (x : α) :
    reachesBase u f uf₁ x = reachesBase u f uf₂ x := by
  have hsk : SameCallSkeleton (f.body x) (f.body x) := hf x
  cases hbody : f.body x with
  | pure a =>
    rw [Cslib.FreeM.pure_eq_pure] at hbody
    rw [reachesBase_of_pure hbody, reachesBase_of_pure hbody]
  | liftBind op cont =>
    cases op with
    | call arg =>
      rw [hbody] at hsk
      cases hsk with
      | liftBind _ _ _ hk =>
        rw [Cslib.FreeM.liftBind_eq] at hbody
        rw [reachesBase_of_liftBind hbody, reachesBase_of_liftBind hbody,
          reachesBaseChild_indep_of_nonNested hf (u.child 0) uf₁ uf₂ arg]
        congr 1
        exact reachesBaseAux_eq_of_sameCallSkeleton
          (fun i a ↦ reachesBaseChild_indep_of_nonNested hf (u.child i) uf₁ uf₂ a)
          (hk _ _) 1

/-- Exactness of Step 2 of `GetBaseCasePrecondition` (Section 3.1, Fig. `fig:f1f2bc`):
for non-nested functions `f₁, f₂`, replacing leaf recursive calls with any constant `retVal`
computes the exact `baseCaseDomain f₁ f₂ su`. -/
theorem baseCaseDomain_eq_getBaseCasePrecondition {f₁ f₂ : RecFun α β}
    (hf₁ : NonNested f₁) (hf₂ : NonNested f₂) (su : UnrollPair) (retVal : β) :
    baseCaseDomain f₁ f₂ su =
      getBaseCasePrecondition f₁ su.left retVal ∪ getBaseCasePrecondition f₂ su.right retVal := by
  ext x
  simp only [mem_baseCaseDomain_iff, mem_getBaseCasePrecondition_iff, Set.mem_union]
  constructor
  · rintro ⟨uf, h₁ | h₂⟩
    · left
      rwa [reachesBase_indep_of_nonNested hf₁ su.left (fun _ ↦ retVal) uf x]
    · right
      rwa [reachesBase_indep_of_nonNested hf₂ su.right (fun _ ↦ retVal) uf x]
  · rintro (h₁ | h₂)
    · exact ⟨fun _ ↦ retVal, Or.inl h₁⟩
    · exact ⟨fun _ ↦ retVal, Or.inr h₂⟩

/-- Depth-bounded exhaustive symbolic execution on domain `B` with recursion-depth bound `d`:
every terminating execution of `f₁` or `f₂` on `B` completes within depth `d`, and their depth-`d`
outputs agree whenever both terminate. -/
def DepthBoundedSymExec (f₁ f₂ : RecFun α β) (B : Set α) (d : ℕ) : Prop :=
  (∀ x ∈ B, (sem f₁ x).Dom → (evalApprox f₁ d x).Dom) ∧
  (∀ x ∈ B, (sem f₂ x).Dom → (evalApprox f₂ d x).Dom) ∧
  (∀ x ∈ B, ∀ y₁ y₂, y₁ ∈ evalApprox f₁ d x → y₂ ∈ evalApprox f₂ d x → y₁ = y₂)

theorem depthBoundedSymExec_iff (f₁ f₂ : RecFun α β) (B : Set α) (d : ℕ) :
    DepthBoundedSymExec f₁ f₂ B d ↔
      (∀ x ∈ B, (sem f₁ x).Dom → (evalApprox f₁ d x).Dom) ∧
      (∀ x ∈ B, (sem f₂ x).Dom → (evalApprox f₂ d x).Dom) ∧
      (∀ x ∈ B, ∀ y₁ y₂, y₁ ∈ evalApprox f₁ d x → y₂ ∈ evalApprox f₂ d x → y₁ = y₂) :=
  Iff.rfl

/-- Soundness of depth-bounded exhaustive symbolic execution for `(PATH-BASE-EQUIV)`. -/
theorem depthBoundedSymExec_sound {f₁ f₂ : RecFun α β} {su : UnrollPair} {B : Set α} {d : ℕ}
    (hsym : DepthBoundedSymExec f₁ f₂ B d) :
    PathBaseEquiv f₁ f₂ su B := by
  rcases hsym with ⟨hdom₁, hdom₂, heq⟩
  rw [PathBaseEquiv, partialEquivOn_iff]
  intro x hx y₁ y₂ h₁ h₂
  rw [sem_unroll] at h₁ h₂
  have hd₁ : (evalApprox f₁ d x).Dom := hdom₁ x hx (Part.dom_iff_mem.mpr ⟨y₁, h₁⟩)
  have hd₂ : (evalApprox f₂ d x).Dom := hdom₂ x hx (Part.dom_iff_mem.mpr ⟨y₂, h₂⟩)
  have ha₁ : y₁ ∈ evalApprox f₁ d x := by
    have hm := Part.get_mem hd₁
    have hEq := Part.mem_unique (evalApprox_le_sem f₁ d x _ hm) h₁
    exact hEq ▸ hm
  have ha₂ : y₂ ∈ evalApprox f₂ d x := by
    have hm := Part.get_mem hd₂
    have hEq := Part.mem_unique (evalApprox_le_sem f₂ d x _ hm) h₂
    exact hEq ▸ hm
  exact heq x hx y₁ y₂ ha₁ ha₂

/-- A single symbolic execution trace `(cond, lhs, rhs)` summarizing all executions of `(f₁, f₂)`
satisfying path condition `cond` with symbolic return expressions `lhs` and `rhs`. -/
@[ext]
structure SymExecPath (α : Type u) (β : Type v) where
  /-- Path condition over inputs `α`. -/
  cond : Set α
  /-- Symbolic output expression for `f₁` along this path. -/
  lhs : α → β
  /-- Symbolic output expression for `f₂` along this path. -/
  rhs : α → β

/-- A family `paths` of symbolic execution traces soundly covers `(f₁, f₂)` on domain `B` when
every pair of terminating executions on an input `x ∈ B` is matched by some path in `paths`. -/
def SymExecCover (f₁ f₂ : RecFun α β) (B : Set α) (paths : Set (SymExecPath α β)) : Prop :=
  ∀ x ∈ B, ∀ y₁ y₂, y₁ ∈ sem f₁ x → y₂ ∈ sem f₂ x →
    ∃ p ∈ paths, x ∈ p.cond ∧ p.lhs x = y₁ ∧ p.rhs x = y₂

theorem symExecCover_iff (f₁ f₂ : RecFun α β) (B : Set α) (paths : Set (SymExecPath α β)) :
    SymExecCover f₁ f₂ B paths ↔
      ∀ x ∈ B, ∀ y₁ y₂, y₁ ∈ sem f₁ x → y₂ ∈ sem f₂ x →
        ∃ p ∈ paths, x ∈ p.cond ∧ p.lhs x = y₁ ∧ p.rhs x = y₂ :=
  Iff.rfl

/-- Soundness of path-based symbolic execution for `(PATH-BASE-EQUIV)` (Algorithm 1,
`alg:ExtendedBaseProof`, Fig. `fig:basegapvefprogram`(a)). -/
theorem symExecCover_sound {f₁ f₂ : RecFun α β} {su : UnrollPair} {B : Set α}
    {paths : Set (SymExecPath α β)}
    (hcover : SymExecCover f₁ f₂ B paths)
    (hassert : ∀ p ∈ paths, ∀ x ∈ B ∩ p.cond, p.lhs x = p.rhs x) :
    PathBaseEquiv f₁ f₂ su B := by
  rw [PathBaseEquiv, partialEquivOn_iff]
  intro x hx y₁ y₂ h₁ h₂
  rw [sem_unroll] at h₁ h₂
  rcases hcover x hx y₁ y₂ h₁ h₂ with ⟨p, hp, hxc, hl, hr⟩
  rw [← hl, ← hr]
  exact hassert p hp x ⟨hx, hxc⟩

/-- **Soundness of Algorithm 1 (`alg:ExtendedBaseProof`, `ProvePathBaseEquiv`)**:
computing `bcpc₁, bcpc₂` via `getBaseCasePrecondition` and discharging the verification program
Fig. 7(a) on `bcpc₁ ∪ bcpc₂` via sound symbolic execution establishes `PathBaseEquiv` and
partial equivalence of `f₁, f₂` on `bcpc₁ ∪ bcpc₂`. -/
theorem provePathBaseEquiv_sound {f₁ f₂ : RecFun α β} {su : UnrollPair} {retVal : β}
    {paths : Set (SymExecPath α β)}
    (hcover : SymExecCover f₁ f₂
      (getBaseCasePrecondition f₁ su.left retVal ∪ getBaseCasePrecondition f₂ su.right retVal)
      paths)
    (hassert : ∀ p ∈ paths, ∀ x ∈
      (getBaseCasePrecondition f₁ su.left retVal ∪ getBaseCasePrecondition f₂ su.right retVal) ∩
        p.cond,
      p.lhs x = p.rhs x) :
    PathBaseEquiv f₁ f₂ su
      (getBaseCasePrecondition f₁ su.left retVal ∪ getBaseCasePrecondition f₂ su.right retVal) ∧
    PartialEquivOn f₁ f₂
      (getBaseCasePrecondition f₁ su.left retVal ∪ getBaseCasePrecondition f₂ su.right retVal) := by
  have hbase : PathBaseEquiv f₁ f₂ su
      (getBaseCasePrecondition f₁ su.left retVal ∪ getBaseCasePrecondition f₂ su.right retVal) :=
    symExecCover_sound hcover hassert
  refine ⟨hbase, ?_⟩
  rw [partialEquivOn_iff]
  intro x hx y₁ y₂ h₁ h₂
  rw [← sem_unroll f₁ su.left] at h₁
  rw [← sem_unroll f₂ su.right] at h₂
  exact (partialEquivOn_iff ..).mp hbase x hx y₁ y₂ h₁ h₂

/-- **Inductive soundness of Algorithm 2 (`alg:StepCaseProof`, `ProvePathStepEquiv`)**:
the UF-abstracted step-case test (Fig. 7(b)) preserves partial equivalence from depth `k`
everywhere to depth `k + 1` on the step-case domain `Bᶜ`. -/
theorem pathStepEquiv_step_sound {f₁ f₂ : RecFun α β} {su : UnrollPair} {B : Set α}
    (hstep : PathStepEquiv f₁ f₂ su B) (k : ℕ)
    (hih : ∀ a v₁ v₂, v₁ ∈ evalApprox f₁ k a → v₂ ∈ evalApprox f₂ k a → v₁ = v₂) :
    ∀ x ∈ Bᶜ, ∀ y₁ y₂, y₁ ∈ evalApprox f₁ (k + 1) x → y₂ ∈ evalApprox f₂ (k + 1) x → y₁ = y₂ := by
  intro x hx y₁ y₂ hy₁ hy₂
  exact step_induction_unroll_uf hih (hstep x hx) hy₁ hy₂

/-- **Proposition 2 (`prop:premisesound`)**: combining the `(PATH-BASE-EQUIV)` test (Algorithm 1,
symbolic execution on `B`) and the `(PATH-STEP-EQUIV)` test (Algorithm 2, UF abstraction on `Bᶜ`)
soundly establishes `PartialEquiv f₁ f₂`. -/
theorem pathPremises_sound {f₁ f₂ : RecFun α β} {su : UnrollPair} {B : Set α}
    {paths : Set (SymExecPath α β)}
    (hcover : SymExecCover f₁ f₂ B paths)
    (hbaseAssert : ∀ p ∈ paths, ∀ x ∈ B ∩ p.cond, p.lhs x = p.rhs x)
    (hstep : PathStepEquiv f₁ f₂ su B) :
    PartialEquiv f₁ f₂ :=
  pathPartEq_sound (symExecCover_sound hcover hbaseAssert) hstep

end BaseCasePreconditionAndSymExec

section ComplexityComparison

/-- Total number of nodes in a complete `C`-ary call tree of unrolling depth `k`
(Section 3.1.1, `∑_{i=0}^{k} C^i`). -/
@[expose]
def callTreeNodes (C k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), C ^ i

/-- Number of root-to-leaf traces in a complete `C`-ary call tree of unrolling depth `k`
(Section 3.1.1, `C^k`). -/
@[expose]
def callTreeLeaves (C k : ℕ) : ℕ :=
  C ^ k

theorem callTreeNodes_ge_pow (C k : ℕ) :
    C ^ k ≤ callTreeNodes C k := by
  unfold callTreeNodes
  exact Finset.single_le_sum (f := fun i ↦ C ^ i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- Exact geometric-series identity for complete `C`-ary call-tree node count (`1 ≤ C`). -/
theorem callTreeNodes_mul_sub_one {C : ℕ} (hC : 1 ≤ C) (k : ℕ) :
    (C - 1) * callTreeNodes C k = C ^ (k + 1) - 1 := by
  induction k with
  | zero =>
    simp [callTreeNodes]
  | succ k ih =>
    unfold callTreeNodes
    rw [Finset.sum_range_succ, mul_add]
    change (C - 1) * callTreeNodes C k + (C - 1) * C ^ (k + 1) = C ^ (k + 2) - 1
    rw [ih]
    have hpow : 1 ≤ C ^ (k + 1) := Nat.one_le_pow _ _ hC
    have hmul : (C - 1) * C ^ (k + 1) = C ^ (k + 2) - C ^ (k + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [hmul]
    have hle : C ^ (k + 1) ≤ C ^ (k + 2) := Nat.pow_le_pow_right hC (Nat.le_succ _)
    omega

/-- Section 3.1.1 complexity separation: for branching factor `C ≥ 2` and depth `k ≥ 4`, the
single-exponential DFS symbolic-execution bound `C^k * 2^k` is strictly smaller than the
double-exponential monolithic CBMC bound `2^(C^k)`. -/
theorem symExec_lt_cbmc_bound {C k : ℕ} (hC : 2 ≤ C) (hk : 4 ≤ k) :
    callTreeLeaves C k * 2 ^ k < 2 ^ (callTreeLeaves C k) := by
  unfold callTreeLeaves
  have h2m : 2 ^ k ≤ C ^ k := Nat.pow_le_pow_left hC k
  have hsq_le : C ^ k * 2 ^ k ≤ C ^ k * C ^ k := Nat.mul_le_mul_left _ h2m
  have hN : 5 ≤ C ^ k := by
    calc 5 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      _ ≤ C ^ k := h2m
  have hsq_lt : ∀ N : ℕ, 5 ≤ N → N * N < 2 ^ N := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases h5 : 5 ≤ N
      · have hprev := ih h5
        rw [pow_succ]
        nlinarith
      · have hN4 : N = 4 := by omega
        subst hN4
        decide
  exact lt_of_le_of_lt hsq_le (hsq_lt (C ^ k) hN)

end ComplexityComparison

section AutomaticSynchronization

variable {α : Type u} {β : Type v}

/-- Formal specification of a counterexample `ce = (x, su)` produced by Algorithm 3
(`alg:Findunrolling`, Fig. `fig:f1f2susetup`) at unwinding bound `uw`:
1. Both unrolling plans `su.left` and `su.right` have extra depth at most `uw`.
2. Neither unrolled execution reaches an internal base case (`assume(!ρ_i)` in expanded frames).
3. No recorded leaf parameter is a base-case input (`assume(!ρ_i)` at the top of `f₁, f₂`).
4. Both sides record more than one leaf call (`assume(Size1 > 1 && Size2 > 1)`).
5. The sets of recorded leaf parameters are equal (violating `assert(Leaves1 != Leaves2)`). -/
structure FindSyncUnrollingWitness (f₁ f₂ : RecFun α β) (uw : ℕ)
    (x : α) (su : UnrollPair) (uf : α → β) : Prop where
  /-- Left unrolling plan fits within unwinding bound `uw`. -/
  depth_left : su.left.HasDepthLe uw
  /-- Right unrolling plan fits within unwinding bound `uw`. -/
  depth_right : su.right.HasDepthLe uw
  /-- Left unrolled execution does not hit an internal base case. -/
  no_base_left : reachesBase su.left f₁ uf x = false
  /-- Right unrolled execution does not hit an internal base case. -/
  no_base_right : reachesBase su.right f₂ uf x = false
  /-- No left leaf call parameter is a top-frame base case (`assume(!ρ₁)`). -/
  leaves_nonbase_left : ∀ a ∈ callSet (unrollBody su.left f₁ x) uf, ¬ isBaseInput f₁ a
  /-- No right leaf call parameter is a top-frame base case (`assume(!ρ₂)`). -/
  leaves_nonbase_right : ∀ a ∈ callSet (unrollBody su.right f₂ x) uf, ¬ isBaseInput f₂ a
  /-- Left side records more than one leaf call (`Size1 > 1`). -/
  size_left : 1 < (callList (unrollBody su.left f₁ x) uf).length
  /-- Right side records more than one leaf call (`Size2 > 1`). -/
  size_right : 1 < (callList (unrollBody su.right f₂ x) uf).length
  /-- The leaf call parameter sets are equal (`Leaves1 == Leaves2`). -/
  leaves_eq : callSet (unrollBody su.left f₁ x) uf = callSet (unrollBody su.right f₂ x) uf

/-- For non-nested functions, any input witnessing Algorithm 3 lies in the step-case domain
`stepCaseDomain f₁ f₂ su`. -/
theorem findSyncUnrolling_witness_mem_stepCaseDomain {f₁ f₂ : RecFun α β}
    (hf₁ : NonNested f₁) (hf₂ : NonNested f₂) {uw : ℕ} {x : α} {su : UnrollPair} {uf : α → β}
    (hw : FindSyncUnrollingWitness f₁ f₂ uw x su uf) :
    x ∈ stepCaseDomain f₁ f₂ su := by
  intro hmem
  rcases hmem with ⟨uf', h₁ | h₂⟩
  · rw [reachesBase_indep_of_nonNested hf₁ su.left uf' uf x, hw.no_base_left] at h₁
    cases h₁
  · rw [reachesBase_indep_of_nonNested hf₂ su.right uf' uf x, hw.no_base_right] at h₂
    cases h₂

/-- A function `f` under unrolling plan `u` is *shift-equivariant* on domain `D` with offset set
`offsets` (in an additive commutative group `α`, such as `ℤ` or `ℤ × ℤ`) if on every input
`x ∈ D`, the leaf call parameter set is the translate `(x + ·) '' offsets`. -/
def ShiftEquivariantOn [AddCommGroup α] (f : RecFun α β) (u : UnrollPlan)
    (D : Set α) (offsets : Set α) : Prop :=
  ∀ x ∈ D, ∀ uf : α → β, callSet (unrollBody u f x) uf = (fun δ ↦ x + δ) '' offsets

theorem shiftEquivariantOn_iff [AddCommGroup α] (f : RecFun α β) (u : UnrollPlan)
    (D : Set α) (offsets : Set α) :
    ShiftEquivariantOn f u D offsets ↔
      ∀ x ∈ D, ∀ uf : α → β, callSet (unrollBody u f x) uf = (fun δ ↦ x + δ) '' offsets :=
  Iff.rfl

/-- **Global synchronization lift for Algorithm 3 (Section 4, single-input sufficiency)**:
if `f₁` (under `su.left`) and `f₂` (under `su.right`) are shift-equivariant on domain `D`, then
matching leaf call sets at a single witness input `x₀ ∈ D` implies that `su` is a global
`IsSyncUnrollingOn f₁ f₂ su D` for every input in `D`. -/
theorem findSyncUnrolling_global_sync_of_shiftEquivariant [AddCommGroup α]
    {f₁ f₂ : RecFun α β} {su : UnrollPair} {D offsets₁ offsets₂ : Set α}
    (hsh₁ : ShiftEquivariantOn f₁ su.left D offsets₁)
    (hsh₂ : ShiftEquivariantOn f₂ su.right D offsets₂)
    {x₀ : α} (hx₀ : x₀ ∈ D) {uf₀ : α → β}
    (heq : callSet (unrollBody su.left f₁ x₀) uf₀ = callSet (unrollBody su.right f₂ x₀) uf₀) :
    IsSyncUnrollingOn f₁ f₂ su D := by
  have hoff : offsets₁ = offsets₂ := by
    have himg : (fun δ ↦ x₀ + δ) '' offsets₁ = (fun δ ↦ x₀ + δ) '' offsets₂ := by
      rw [← hsh₁ x₀ hx₀ uf₀, ← hsh₂ x₀ hx₀ uf₀, heq]
    ext δ
    constructor
    · intro hδ
      have hmem : x₀ + δ ∈ (fun d ↦ x₀ + d) '' offsets₂ := himg ▸ ⟨δ, hδ, rfl⟩
      rcases hmem with ⟨δ', hδ', hsum⟩
      have : δ' = δ := add_left_cancel hsum
      exact this ▸ hδ'
    · intro hδ
      have hmem : x₀ + δ ∈ (fun d ↦ x₀ + d) '' offsets₁ := himg.symm ▸ ⟨δ, hδ, rfl⟩
      rcases hmem with ⟨δ', hδ', hsum⟩
      have : δ' = δ := add_left_cancel hsum
      exact this ▸ hδ'
  rw [isSyncUnrollingOn_iff]
  intro x hx uf
  rw [hsh₁ x hx uf, hsh₂ x hx uf, hoff]

end AutomaticSynchronization

section FullPartEq

variable {α : Type u} {β : Type v}

/-- The partition domain `part(f₁, f₂, p) = in_B(f₁) ∪ in_B(f₂) ∪ p` from Section 5
(`sec:multistep`). -/
@[expose]
def partDomain (f₁ f₂ : RecFun α β) (p : Set α) : Set α :=
  baseInputs f₁ ∪ baseInputs f₂ ∪ p

theorem mem_partDomain_iff (f₁ f₂ : RecFun α β) (p : Set α) (x : α) :
    x ∈ partDomain f₁ f₂ p ↔ (x ∈ baseInputs f₁ ∨ x ∈ baseInputs f₂) ∨ x ∈ p :=
  Iff.rfl

theorem inter_subset_partDomain_inter (f₁ f₂ : RecFun α β) (p₁ p₂ : Set α) :
    p₁ ∩ p₂ ⊆ partDomain f₁ f₂ p₁ ∩ partDomain f₁ f₂ p₂ := by
  intro x hx
  exact ⟨Or.inr hx.1, Or.inr hx.2⟩

/-- General simultaneous-induction soundness theorem for `(FULL-PART-EQ)`:
for any covering family of input domains `D : ι → Set α`, if every nonempty piece `D i` admits
an unrolling pair `su i` and base-case predicate `B i` satisfying `PathBaseEquivOn` and
`PathStepEquivOn`, then `f₁` and `f₂` are globally partially equivalent. -/
theorem fullPartEq_sound_cover {ι : Sort*} {f₁ f₂ : RecFun α β}
    (D : ι → Set α) (hcover : ∀ x : α, ∃ i : ι, x ∈ D i)
    (su : ι → UnrollPair) (B : ι → Set α)
    (hbase : ∀ i, (D i).Nonempty → PathBaseEquivOn f₁ f₂ (su i) (D i) (B i))
    (hstep : ∀ i, (D i).Nonempty → PathStepEquivOn f₁ f₂ (su i) (D i) (B i)) :
    PartialEquiv f₁ f₂ := by
  have hbound : ∀ n : ℕ, ∀ k₁ k₂ : ℕ, k₁ + k₂ = n →
      ∀ x y₁ y₂, y₁ ∈ evalApprox f₁ k₁ x → y₂ ∈ evalApprox f₂ k₂ x → y₁ = y₂ := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k₁ k₂ hsum x y₁ y₂ hy₁ hy₂
      cases k₁ with
      | zero => exact False.elim (Part.notMem_none y₁ hy₁)
      | succ m₁ =>
        cases k₂ with
        | zero => exact False.elim (Part.notMem_none y₂ hy₂)
        | succ m₂ =>
          rcases hcover x with ⟨i, hxi⟩
          have hne : (D i).Nonempty := ⟨x, hxi⟩
          by_cases hxb : x ∈ B i
          · have h₁ : y₁ ∈ sem (f₁.unroll (su i).left) x := by
              rw [sem_unroll]
              exact evalApprox_le_sem f₁ (m₁ + 1) x y₁ hy₁
            have h₂ : y₂ ∈ sem (f₂.unroll (su i).right) x := by
              rw [sem_unroll]
              exact evalApprox_le_sem f₂ (m₂ + 1) x y₂ hy₂
            exact (partialEquivOn_iff ..).mp (hbase i hne) x ⟨hxi, hxb⟩ y₁ y₂ h₁ h₂
          · apply step_induction_unroll_uf (su := su i) _ (hstep i hne x ⟨hxi, hxb⟩) hy₁ hy₂
            intro a v₁ v₂ hv₁ hv₂
            exact ih (m₁ + m₂) (by omega) m₁ m₂ rfl a v₁ v₂ hv₁ hv₂
  exact partialEquiv_of_evalApprox_pair fun k₁ k₂ x y₁ y₂ hk₁ hk₂ ↦
    hbound (k₁ + k₂) k₁ k₂ rfl x y₁ y₂ hk₁ hk₂

/-- **Proposition 3 (Section 5, rule `(FULL-PART-EQ)`)**:
given covering control-flow path families `CF₁, CF₂` of `f₁, f₂`, if for every pair
`(p₁, p₂) ∈ CF₁ × CF₂` the restricted functions on `part(f₁, f₂, p₁) ∩ part(f₁, f₂, p₂)` satisfy
`(PATH-BASE-EQUIV)` and `(PATH-STEP-EQUIV)` for some unrolling `su p₁ p₂` and base-case domain
`B p₁ p₂`, then `f₁` and `f₂` are partially equivalent. -/
theorem fullPartEq_sound {f₁ f₂ : RecFun α β}
    (CF₁ CF₂ : Set (Set α))
    (hcov₁ : ∀ x : α, ∃ p₁ ∈ CF₁, x ∈ p₁)
    (hcov₂ : ∀ x : α, ∃ p₂ ∈ CF₂, x ∈ p₂)
    (su : Set α → Set α → UnrollPair)
    (B : Set α → Set α → Set α)
    (hbase : ∀ p₁ ∈ CF₁, ∀ p₂ ∈ CF₂,
      PathBaseEquivOn f₁ f₂ (su p₁ p₂)
        (partDomain f₁ f₂ p₁ ∩ partDomain f₁ f₂ p₂) (B p₁ p₂))
    (hstep : ∀ p₁ ∈ CF₁, ∀ p₂ ∈ CF₂,
      PathStepEquivOn f₁ f₂ (su p₁ p₂)
        (partDomain f₁ f₂ p₁ ∩ partDomain f₁ f₂ p₂) (B p₁ p₂)) :
    PartialEquiv f₁ f₂ := by
  let I := { q : Set α × Set α // q.1 ∈ CF₁ ∧ q.2 ∈ CF₂ }
  refine fullPartEq_sound_cover (ι := I)
    (D := fun q ↦ partDomain f₁ f₂ q.1.1 ∩ partDomain f₁ f₂ q.1.2)
    (hcover := fun x ↦ ?_)
    (su := fun q ↦ su q.1.1 q.1.2)
    (B := fun q ↦ B q.1.1 q.1.2)
    (hbase := fun q _ ↦ hbase q.1.1 q.2.1 q.1.2 q.2.2)
    (hstep := fun q _ ↦ hstep q.1.1 q.2.1 q.1.2 q.2.2)
  rcases hcov₁ x with ⟨p₁, hp₁, hx₁⟩
  rcases hcov₂ x with ⟨p₂, hp₂, hx₂⟩
  exact ⟨⟨(p₁, p₂), hp₁, hp₂⟩, inter_subset_partDomain_inter f₁ f₂ p₁ p₂ ⟨hx₁, hx₂⟩⟩

/-- **Proposition 3 with infeasible-pair pruning (Algorithm 4, Line `step:skip_unfeasible`)**:
it suffices to check `(PATH-BASE-EQUIV)` and `(PATH-STEP-EQUIV)` only on feasible path pairs
`(p₁ ∩ p₂).Nonempty` (on either `p₁ ∩ p₂` or the larger `partDomain` intersection). -/
theorem fullPartEq_sound_feasible {f₁ f₂ : RecFun α β}
    (CF₁ CF₂ : Set (Set α))
    (hcov₁ : ∀ x : α, ∃ p₁ ∈ CF₁, x ∈ p₁)
    (hcov₂ : ∀ x : α, ∃ p₂ ∈ CF₂, x ∈ p₂)
    (su : Set α → Set α → UnrollPair)
    (B : Set α → Set α → Set α)
    (hbase : ∀ p₁ ∈ CF₁, ∀ p₂ ∈ CF₂, (p₁ ∩ p₂).Nonempty →
      PathBaseEquivOn f₁ f₂ (su p₁ p₂) (p₁ ∩ p₂) (B p₁ p₂))
    (hstep : ∀ p₁ ∈ CF₁, ∀ p₂ ∈ CF₂, (p₁ ∩ p₂).Nonempty →
      PathStepEquivOn f₁ f₂ (su p₁ p₂) (p₁ ∩ p₂) (B p₁ p₂)) :
    PartialEquiv f₁ f₂ := by
  let I := { q : Set α × Set α // q.1 ∈ CF₁ ∧ q.2 ∈ CF₂ }
  refine fullPartEq_sound_cover (ι := I)
    (D := fun q ↦ q.1.1 ∩ q.1.2)
    (hcover := fun x ↦ ?_)
    (su := fun q ↦ su q.1.1 q.1.2)
    (B := fun q ↦ B q.1.1 q.1.2)
    (hbase := fun q hne ↦ hbase q.1.1 q.2.1 q.1.2 q.2.2 hne)
    (hstep := fun q hne ↦ hstep q.1.1 q.2.1 q.1.2 q.2.2 hne)
  rcases hcov₁ x with ⟨p₁, hp₁, hx₁⟩
  rcases hcov₂ x with ⟨p₂, hp₂, hx₂⟩
  exact ⟨⟨(p₁, p₂), hp₁, hp₂⟩, hx₁, hx₂⟩

/-- **Feasibility check equivalence (Fig. `fig:checkfeasibility`, Section 5)**:
the verification task `assume(pp₁(i) ∧ pp₂(i)); assert(false)` passes for all inputs `i` iff the
intersection `pp₁ ∩ pp₂` is empty. -/
theorem checkFeasibility_iff_disjoint (pp₁ pp₂ : Set α) :
    (∀ x : α, x ∈ pp₁ ∧ x ∈ pp₂ → False) ↔ pp₁ ∩ pp₂ = ∅ := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    exact h x
  · intro h x hx
    have hmem : x ∈ pp₁ ∩ pp₂ := hx
    rw [h] at hmem
    exact hmem

/-- **Algorithm 4 (`alg:provemcr`, `ProvePartEq`)**: iterates over all pairs
`(pp₁, pp₂) ∈ paths₁ × paths₂`, skips pairs deemed infeasible by `isFeasible`, chooses an unrolling
plan and base-case predicate, checks both `checkBase` and `checkStep`, and returns `true` iff
every feasible pair succeeds. -/
@[expose]
def provePartEq (paths₁ paths₂ : List (Set α))
    (isFeasible : Set α → Set α → Bool)
    (findSU : Set α → Set α → UnrollPair)
    (basePred : Set α → Set α → UnrollPair → Set α)
    (checkBase : Set α → Set α → UnrollPair → Set α → Bool)
    (checkStep : Set α → Set α → UnrollPair → Set α → Bool) : Bool :=
  paths₁.all fun pp₁ ↦
    paths₂.all fun pp₂ ↦
      if isFeasible pp₁ pp₂ then
        let su := findSU pp₁ pp₂
        let B := basePred pp₁ pp₂ su
        checkBase pp₁ pp₂ su B && checkStep pp₁ pp₂ su B
      else
        true

theorem provePartEq_eq_true_of_const (paths₁ paths₂ : List (Set α))
    (isFeasible : Set α → Set α → Bool)
    (findSU : Set α → Set α → UnrollPair)
    (basePred : Set α → Set α → UnrollPair → Set α) :
    provePartEq paths₁ paths₂ isFeasible findSU basePred
      (fun _ _ _ _ ↦ true) (fun _ _ _ _ ↦ true) = true := by
  simp [provePartEq]

/-- **End-to-end soundness of Algorithm 4 (`alg:provemcr`, `ProvePartEq`)**:
if `paths₁` and `paths₂` cover `α`, `isFeasible` does not miss any nonempty intersection, and
`checkBase`/`checkStep` are sound verifiers for `(PATH-BASE-EQUIV)` and `(PATH-STEP-EQUIV)`, then
`provePartEq ... = true` implies `PartialEquiv f₁ f₂`. -/
theorem provePartEq_sound {f₁ f₂ : RecFun α β}
    {paths₁ paths₂ : List (Set α)}
    {isFeasible : Set α → Set α → Bool}
    {findSU : Set α → Set α → UnrollPair}
    {basePred : Set α → Set α → UnrollPair → Set α}
    {checkBase : Set α → Set α → UnrollPair → Set α → Bool}
    {checkStep : Set α → Set α → UnrollPair → Set α → Bool}
    (hcov₁ : ∀ x : α, ∃ p₁ ∈ paths₁, x ∈ p₁)
    (hcov₂ : ∀ x : α, ∃ p₂ ∈ paths₂, x ∈ p₂)
    (hfeas : ∀ p₁ ∈ paths₁, ∀ p₂ ∈ paths₂, (p₁ ∩ p₂).Nonempty → isFeasible p₁ p₂ = true)
    (hbaseSound : ∀ p₁ ∈ paths₁, ∀ p₂ ∈ paths₂,
      let su := findSU p₁ p₂
      let B := basePred p₁ p₂ su
      checkBase p₁ p₂ su B = true → PathBaseEquivOn f₁ f₂ su (p₁ ∩ p₂) B)
    (hstepSound : ∀ p₁ ∈ paths₁, ∀ p₂ ∈ paths₂,
      let su := findSU p₁ p₂
      let B := basePred p₁ p₂ su
      checkStep p₁ p₂ su B = true → PathStepEquivOn f₁ f₂ su (p₁ ∩ p₂) B)
    (hrun : provePartEq paths₁ paths₂ isFeasible findSU basePred checkBase checkStep = true) :
    PartialEquiv f₁ f₂ := by
  have hpair : ∀ p₁ ∈ paths₁, ∀ p₂ ∈ paths₂, (p₁ ∩ p₂).Nonempty →
      checkBase p₁ p₂ (findSU p₁ p₂) (basePred p₁ p₂ (findSU p₁ p₂)) = true ∧
      checkStep p₁ p₂ (findSU p₁ p₂) (basePred p₁ p₂ (findSU p₁ p₂)) = true := by
    intro p₁ hp₁ p₂ hp₂ hne
    unfold provePartEq at hrun
    rw [List.all_eq_true] at hrun
    have h1 := hrun p₁ hp₁
    rw [List.all_eq_true] at h1
    have h2 := h1 p₂ hp₂
    simpa only [hfeas p₁ hp₁ p₂ hp₂ hne, ite_true, Bool.and_eq_true] using h2
  refine fullPartEq_sound_feasible
    (CF₁ := { p | p ∈ paths₁ })
    (CF₂ := { p | p ∈ paths₂ })
    (hcov₁ := hcov₁)
    (hcov₂ := hcov₂)
    (su := findSU)
    (B := fun p₁ p₂ ↦ basePred p₁ p₂ (findSU p₁ p₂))
    (hbase := fun p₁ hp₁ p₂ hp₂ hne ↦ hbaseSound p₁ hp₁ p₂ hp₂ (hpair p₁ hp₁ p₂ hp₂ hne).1)
    (hstep := fun p₁ hp₁ p₂ hp₂ hne ↦ hstepSound p₁ hp₁ p₂ hp₂ (hpair p₁ hp₁ p₂ hp₂ hne).2)

end FullPartEq

end Papers.arxiv_2207_14364
