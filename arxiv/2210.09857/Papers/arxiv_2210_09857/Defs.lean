module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aurea Bílá, Jonas Hansen, Peter Müller,
   Alexander J. Summers, "Compositional Reasoning for Side-effectful Iterators and Iterator
   Adapters", arXiv:2210.09857, https://arxiv.org/abs/2210.09857. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Cslib.Foundations.Relation.RelatesInSteps
public import Cslib.Foundations.Semantics.LTS.Basic
public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Basic

/-!
# Core Model and Specification Components for Side-Effectful Iterators

This module formalizes the mathematical iteration model, the four iterator specification components
(`produced`, `completed`, `step`, `leadsto`), the five proof obligations (`Q₁`–`Q₅`), stateful
closure contracts and call descriptions, and behavioural-subtyping refinement for type-dependent
out-of-band contracts from:

* Aurea Bílá, Jonas Hansen, Peter Müller, Alexander J. Summers,
  *Compositional Reasoning for Side-effectful Iterators and Iterator Adapters*, `arXiv:2210.09857`
  (`main.tex`, Sections 3.1–3.3, 4.1–4.3, and 6.1–6.2).

## Main definitions

* `IterImpl`: deterministic snapshot-level iterator (`next : State → State × Option Item`),
  with embeddings into `Cslib.LTS` (`toLTS`) and `Cslib.DataStructure.StateTransitionSpec`
  (`toStateTransitionSpec`), finite unrolling (`stepN`), and completion stationarity
  (`IsStationaryOnCompleted`).
* `IteratorSpec`: the four ghost specification components `produced`, `completed`, `step`, and
  `leadsto` (Sections 3.2, 4.3, 6.1).
* `ObligationQ1`–`ObligationQ5`, `ObligationQ4Prefix`, `SatisfiesObligations`, `LeadsToWellFormed`,
  and `ValidIterSpec`: the five proof obligations on `next` and well-formedness of `leadsto`
  (Sections 3.3, 4.3, 7).
* `ClosureSpec`, `CallDesc`, `IterCallDesc`: stateful closure specifications with preconditions,
  two-state postconditions, and history invariants, plus call descriptions `F ⇝ |...| {pre} {post}`
  (Sections 3.4, 4.1, 5.2–5.3).
* `MethodContract`, `MethodContract.Refines`: behavioural subtyping for out-of-band and
  type-dependent contracts (Section 6.2).
-/

public section

namespace Papers.arxiv_2210_09857

universe u v w

/-! ### Iterator Implementation Model (Section 3.1) -/

/-- Snapshot-level model of an iterator over element type `Item` with internal state `State`.
Calling `next s` updates the iterator state and yields either `some v` (the next element) or
`none` (`⊥`, signalling completion). Corresponds to `main.tex`, Section 3.1. -/
@[ext]
public structure IterImpl (State : Type u) (Item : Type v) where
  /-- Single-step iterator transition returning the updated state and optional yielded element. -/
  next : State → State × Option Item

namespace IterImpl

variable {State : Type u} {Item : Type v}

/-- The labelled transition system induced by `IterImpl.next`, with labels in `Option Item`. -/
@[expose]
public def toLTS (impl : IterImpl State Item) : Cslib.LTS State (Option Item) where
  Tr s r s' := impl.next s = (s', r)

/-- Characterisation of transitions in `impl.toLTS`. -/
@[simp]
public theorem toLTS_tr_iff (impl : IterImpl State Item) (s s' : State) (r : Option Item) :
    impl.toLTS.Tr s r s' ↔ impl.next s = (s', r) :=
  Iff.rfl

/-- `impl.toLTS` is deterministic because `next` is a function on snapshots. -/
public theorem toLTS_deterministic (impl : IterImpl State Item) : impl.toLTS.Deterministic := by
  refine ⟨fun s r s₁ s₂ h₁ h₂ => ?_⟩
  change impl.next s = (s₁, r) at h₁
  change impl.next s = (s₂, r) at h₂
  exact congrArg Prod.fst (h₁.symm.trans h₂)

/-- The canonical `Cslib.DataStructure.StateTransitionSpec` for a single-operation (`next`)
iterator with admissible state predicate `inv`. -/
@[expose]
public def toStateTransitionSpec (impl : IterImpl State Item)
    (inv : State → Prop := fun _ => True) :
    Cslib.DataStructure.StateTransitionSpec.{u, 0, v} where
  State := State
  Op := PUnit
  Result := fun _ => Option Item
  step := fun s _ s' r => impl.next s = (s', r)
  valid := fun s _ => inv s

/-- Running `impl.next` for `n` consecutive steps starting from state `s`, returning the final
state and the list of `Option Item` results in call order. -/
@[expose]
public def stepN (impl : IterImpl State Item) : ℕ → State → State × List (Option Item)
  | 0, s => (s, [])
  | n + 1, s =>
    let p := impl.next s
    let q := impl.stepN n p.1
    (q.1, p.2 :: q.2)

@[simp]
public theorem stepN_zero (impl : IterImpl State Item) (s : State) :
    impl.stepN 0 s = (s, []) := rfl

@[simp]
public theorem stepN_succ (impl : IterImpl State Item) (n : ℕ) (s : State) :
    impl.stepN (n + 1) s =
      let p := impl.next s
      let q := impl.stepN n p.1
      (q.1, p.2 :: q.2) := rfl

/-- The length of the result trace produced by `stepN n s` is `n`. -/
@[simp]
public theorem stepN_snd_length (impl : IterImpl State Item) (n : ℕ) (s : State) :
    (impl.stepN n s).2.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp [stepN_succ, ih]

/-- Splitting `stepN (m + n)` into `m` steps followed by `n` steps. -/
public theorem stepN_add (impl : IterImpl State Item) (m n : ℕ) (s : State) :
    impl.stepN (m + n) s =
      let p := impl.stepN m s
      let q := impl.stepN n p.1
      (q.1, p.2 ++ q.2) := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    simp [Nat.succ_add, stepN_succ, ih]

/-- `stepN` induces a valid multi-step transition in `impl.toLTS`. -/
public theorem stepN_mtr (impl : IterImpl State Item) (n : ℕ) (s : State) :
    impl.toLTS.MTr s (impl.stepN n s).2 (impl.stepN n s).1 := by
  induction n generalizing s with
  | zero => exact Cslib.LTS.MTr.refl
  | succ n ih =>
    rw [stepN_succ]
    exact Cslib.LTS.MTr.stepL (s2 := (impl.next s).1) (by rfl) (ih (impl.next s).1)

/-- Conversely, every multi-step transition in `impl.toLTS` agrees with `stepN rs.length s`. -/
public theorem mtr_eq_stepN (impl : IterImpl State Item) {s s' : State} {rs : List (Option Item)}
    (h : impl.toLTS.MTr s rs s') : impl.stepN rs.length s = (s', rs) := by
  induction h with
  | refl => rfl
  | @stepL s1 r s2 rs' s3 htr _ ih =>
    change impl.next s1 = (s2, r) at htr
    simp [stepN_succ, htr, ih]

/-- Characterisation of `impl.toLTS.MTr` in terms of `stepN`. -/
public theorem mtr_iff_stepN (impl : IterImpl State Item) (s s' : State)
    (rs : List (Option Item)) :
    impl.toLTS.MTr s rs s' ↔ impl.stepN rs.length s = (s', rs) := by
  constructor
  · exact impl.mtr_eq_stepN
  · intro h
    have hm := impl.stepN_mtr rs.length s
    simpa [h] using hm

/-- An iterator implementation is *stationary on completed states* with respect to `completed` if
calling `next` in a completed state leaves the state snapshot unchanged. This holds for all
standard iterators (`Counter`, `VecIntoIter`, `OptionIntoIter`, `Double`, `Map`, `Filter`, `Zip`)
and is required for the ghost trace `st` in `Map.leadsto` (Section 5.3, `main.tex:692-707`). -/
public def IsStationaryOnCompleted (impl : IterImpl State Item) (completed : State → Prop)
    (inv : State → Prop := fun _ => True) : Prop :=
  ∀ s, inv s → completed s → (impl.next s).1 = s

/-- Characterisation of `IsStationaryOnCompleted`. -/
public theorem isStationaryOnCompleted_iff (impl : IterImpl State Item) (completed : State → Prop)
    (inv : State → Prop) :
    impl.IsStationaryOnCompleted completed inv ↔
      ∀ s, inv s → completed s → (impl.next s).1 = s :=
  Iff.rfl

/-- Applying completion stationarity to an invariant completed state. -/
public theorem IsStationaryOnCompleted.next_fst {impl : IterImpl State Item}
    {completed inv : State → Prop} (h : impl.IsStationaryOnCompleted completed inv)
    {s : State} (hi : inv s) (hc : completed s) :
    (impl.next s).1 = s :=
  h s hi hc

/-- A termination measure for an iterator: a natural-number rank that strictly decreases on every
non-completed `next` call from an invariant state. -/
public structure HasTerminationMeasure (impl : IterImpl State Item) (completed : State → Prop)
    (inv : State → Prop := fun _ => True) where
  /-- Remaining steps upper bound. -/
  measure : State → ℕ
  /-- Non-completed calls strictly decrease `measure`. -/
  decreases : ∀ s, inv s → ¬ completed s → measure (impl.next s).1 < measure s

end IterImpl

/-! ### Iterator Specification Components and Proof Obligations (Sections 3.2–3.3, 4.3, 6.1) -/

/-- The four specification components of the iterator methodology (`main.tex`, Section 3.2
`\label{sec:methodology-components}`, Section 4.3 `\label{sec:iterators-specext}`, and
Section 6.1 `IteratorSpec` `\label{sec:impl-specext}`). -/
@[ext]
public structure IteratorSpec (State : Type u) (Item : Type v) where
  /-- Ghost sequence of elements returned by the iterator so far (`produced`). -/
  produced : State → List Item
  /-- Termination predicate (`completed`): holds iff the next call returns `none`. -/
  completed : State → Prop
  /-- Single-step two-state postcondition `step(i_p, i_c, r)`. -/
  step : State → State → Option Item → Prop
  /-- Inductive two-state invariant `leadsto(i_p, i_c)` relating earlier and later states. -/
  leadsto : State → State → Prop

namespace IteratorSpec

variable {State : Type u} {Item : Type v}

/-- The unlabelled single-step relation `∃ r, spec.step s s' r` whose reflexive-transitive closure
is referenced in `main.tex`, Sections 3.2 (`line 272`), 3.3 (`line 280`), and 7 (`line 812`). -/
public def stepRel (spec : IteratorSpec State Item) (s s' : State) : Prop :=
  ∃ r, spec.step s s' r

/-- Characterisation of `IteratorSpec.stepRel`. -/
public theorem stepRel_iff (spec : IteratorSpec State Item) (s s' : State) :
    spec.stepRel s s' ↔ ∃ r, spec.step s s' r :=
  Iff.rfl

/-- Valid-state invariant extracted from the reflexive diagonal `spec.leadsto s s`
(cf. `Counter::new` postcondition `#[ensures(Iterator::leadsto(&result, &result))]`,
`main.tex:456`). -/
public def Valid (spec : IteratorSpec State Item) (s : State) : Prop :=
  spec.leadsto s s

/-- Characterisation of `IteratorSpec.Valid`. -/
@[simp]
public theorem valid_iff (spec : IteratorSpec State Item) (s : State) :
    spec.Valid s ↔ spec.leadsto s s :=
  Iff.rfl

/-- Proof obligation `Q₁` (`main.tex:283, 427, 785`): `step` holds across a call to `next`. -/
public def ObligationQ1 (spec : IteratorSpec State Item) (s s' : State) (r : Option Item) : Prop :=
  spec.step s s' r

/-- Characterisation of `ObligationQ1`. -/
@[simp]
public theorem obligationQ1_iff (spec : IteratorSpec State Item) (s s' : State)
    (r : Option Item) : spec.ObligationQ1 s s' r ↔ spec.step s s' r :=
  Iff.rfl

/-- Proof obligation `Q₂` (`main.tex:286, 428, 786`): `completed(I_k) ↔ v_k = ⊥`. -/
public def ObligationQ2 (spec : IteratorSpec State Item) (s : State) (r : Option Item) : Prop :=
  spec.completed s ↔ r = none

/-- Characterisation of `ObligationQ2`. -/
public theorem obligationQ2_iff (spec : IteratorSpec State Item) (s : State) (r : Option Item) :
    spec.ObligationQ2 s r ↔ (spec.completed s ↔ r = none) :=
  Iff.rfl

/-- Proof obligation `Q₃` (`main.tex:288, 429-431, 787-789`): if completed, `produced` is
unchanged. -/
public def ObligationQ3 (spec : IteratorSpec State Item) (s s' : State) : Prop :=
  spec.completed s → spec.produced s' = spec.produced s

/-- Characterisation of `ObligationQ3`. -/
public theorem obligationQ3_iff (spec : IteratorSpec State Item) (s s' : State) :
    spec.ObligationQ3 s s' ↔ (spec.completed s → spec.produced s' = spec.produced s) :=
  Iff.rfl

/-- Proof obligation `Q₄` in Section 3.3 append form (`main.tex:290`): if not completed,
`produced(I_{k+1}) = produced(I_k) ++ [v_k]`. -/
public def ObligationQ4 (spec : IteratorSpec State Item) (s s' : State) (r : Option Item) : Prop :=
  ¬ spec.completed s → ∃ v, r = some v ∧ spec.produced s' = spec.produced s ++ [v]

/-- Characterisation of `ObligationQ4`. -/
public theorem obligationQ4_iff (spec : IteratorSpec State Item) (s s' : State)
    (r : Option Item) :
    spec.ObligationQ4 s s' r ↔
      (¬ spec.completed s → ∃ v, r = some v ∧ spec.produced s' = spec.produced s ++ [v]) :=
  Iff.rfl

/-- Proof obligation `Q₄` in Section 4.3 / 6.2 prefix-length-last form
(`main.tex:432-436, 790-794`). -/
public def ObligationQ4Prefix (spec : IteratorSpec State Item) (s s' : State)
    (r : Option Item) : Prop :=
  ¬ spec.completed s →
    ∃ hne : spec.produced s' ≠ [],
      r = some ((spec.produced s').getLast hne) ∧
      (spec.produced s').length = (spec.produced s).length + 1 ∧
      spec.produced s <+: spec.produced s'

/-- Characterisation of `ObligationQ4Prefix`. -/
public theorem obligationQ4Prefix_iff (spec : IteratorSpec State Item) (s s' : State)
    (r : Option Item) :
    spec.ObligationQ4Prefix s s' r ↔
      (¬ spec.completed s →
        ∃ hne : spec.produced s' ≠ [],
          r = some ((spec.produced s').getLast hne) ∧
          (spec.produced s').length = (spec.produced s).length + 1 ∧
          spec.produced s <+: spec.produced s') :=
  Iff.rfl

/-- Proof obligation `Q₅` (`main.tex:292, 437, 795`): completion is monotonic (fused iterator). -/
public def ObligationQ5 (spec : IteratorSpec State Item) (s s' : State) : Prop :=
  spec.completed s → spec.completed s'

/-- Characterisation of `ObligationQ5`. -/
public theorem obligationQ5_iff (spec : IteratorSpec State Item) (s s' : State) :
    spec.ObligationQ5 s s' ↔ (spec.completed s → spec.completed s') :=
  Iff.rfl

/-- Bundle of the five postconditions `Q₁`–`Q₅` for a single transition `(s, s', r)`. -/
public structure SatisfiesObligations (spec : IteratorSpec State Item)
    (s s' : State) (r : Option Item) : Prop where
  /-- `Q₁`: `step s s' r`. -/
  q1 : spec.ObligationQ1 s s' r
  /-- `Q₂`: `completed s ↔ r = none`. -/
  q2 : spec.ObligationQ2 s r
  /-- `Q₃`: `completed s → produced s' = produced s`. -/
  q3 : spec.ObligationQ3 s s'
  /-- `Q₄`: `¬ completed s → ∃ v, r = some v ∧ produced s' = produced s ++ [v]`. -/
  q4 : spec.ObligationQ4 s s' r
  /-- `Q₅`: `completed s → completed s'`. -/
  q5 : spec.ObligationQ5 s s'

/-- Global well-formedness of `leadsto` (`main.tex:280, 812`): `leadsto` includes the reflexive,
transitive closure of `step`. -/
public def LeadsToWellFormed (spec : IteratorSpec State Item) : Prop :=
  ∀ s s', Relation.ReflTransGen spec.stepRel s s' → spec.leadsto s s'

/-- Characterisation of `LeadsToWellFormed`. -/
public theorem leadsToWellFormed_iff (spec : IteratorSpec State Item) :
    spec.LeadsToWellFormed ↔
      ∀ s s', Relation.ReflTransGen spec.stepRel s s' → spec.leadsto s s' :=
  Iff.rfl

/-- Sufficient algebraic criterion for `LeadsToWellFormed`: if `leadsto` is reflexive, transitive,
and implied by `step`, then it contains `Relation.ReflTransGen spec.stepRel`. -/
public theorem leadsToWellFormed_of_refl_trans_step (spec : IteratorSpec State Item)
    (hrefl : ∀ s, spec.leadsto s s)
    (htrans : ∀ s₁ s₂ s₃, spec.leadsto s₁ s₂ → spec.leadsto s₂ s₃ → spec.leadsto s₁ s₃)
    (hstep : ∀ s s' r, spec.step s s' r → spec.leadsto s s') :
    spec.LeadsToWellFormed := by
  intro s s' hrt
  induction hrt with
  | refl => exact hrefl s
  | tail _ hxy ih =>
    rcases hxy with ⟨r, hr⟩
    exact htrans _ _ _ ih (hstep _ _ r hr)

/-- A verified iterator pairing an implementation `impl` with a specification `spec` under an
inductive valid-state predicate `spec.Valid` (`spec.leadsto s s`). Captures both global specs
(where `Valid` holds everywhere) and invariant-bearing specs such as `Counter` (`main.tex:456, 517`)
and `Map` (`main.tex:692`). -/
public structure ValidIter (impl : IterImpl State Item) (spec : IteratorSpec State Item) :
    Prop where
  /-- `leadsto` is transitive. -/
  leadsto_trans : ∀ {s₁ s₂ s₃}, spec.leadsto s₁ s₂ → spec.leadsto s₂ s₃ → spec.leadsto s₁ s₃
  /-- Reachability under `leadsto` implies the target state is valid (`leadsto s₂ s₂`). -/
  leadsto_valid_right : ∀ {s₁ s₂}, spec.leadsto s₁ s₂ → spec.Valid s₂
  /-- Every call to `next` from a valid state satisfies `Q₁`–`Q₅`. -/
  next_obligations : ∀ s, spec.Valid s →
    spec.SatisfiesObligations s (impl.next s).1 (impl.next s).2
  /-- Every call to `next` from a valid state advances along `leadsto`. -/
  next_leadsto : ∀ s, spec.Valid s → spec.leadsto s (impl.next s).1

/-- Any globally well-formed iterator specification whose `next` satisfies `Q₁`–`Q₅` everywhere
and whose `leadsto` is transitive gives a `ValidIter`. -/
public theorem validIter_of_global (impl : IterImpl State Item) (spec : IteratorSpec State Item)
    (hwf : spec.LeadsToWellFormed)
    (htrans : ∀ {s₁ s₂ s₃}, spec.leadsto s₁ s₂ → spec.leadsto s₂ s₃ → spec.leadsto s₁ s₃)
    (hnext : ∀ s, spec.SatisfiesObligations s (impl.next s).1 (impl.next s).2) :
    spec.ValidIter impl where
  leadsto_trans := htrans
  leadsto_valid_right := fun {_ s₂} _ => hwf s₂ s₂ Relation.ReflTransGen.refl
  next_obligations := fun s _ => hnext s
  next_leadsto := fun s _ =>
    hwf s (impl.next s).1 (Relation.ReflTransGen.single ⟨(impl.next s).2, (hnext s).q1⟩)

end IteratorSpec

/-! ### Stateful Closures and Call Descriptions (Sections 3.4, 4.1, 5.2–5.3) -/

/-- A stateful closure (`FnMut`) with snapshot state `F`, argument type `Arg`, and return type
`Res`, equipped with precondition `pre`, two-state postcondition `post`, and reflexive-transitive
history invariant `histInv` (`main.tex`, Sections 3.4, 4.1, 5.2–5.3; following Wolff et al.
2021). -/
public structure ClosureSpec (F : Type u) (Arg : Type v) (Res : Type w) where
  /-- Operational invocation `call_mut` returning the updated closure state and return value. -/
  call : F → Arg → F × Res
  /-- Closure precondition `#[requires(...)]`. -/
  pre : F → Arg → Prop
  /-- Two-state closure postcondition `#[ensures(...)]`. -/
  post : F → Arg → F → Res → Prop
  /-- Reflexive-transitive closure history invariant `hist_inv(F_k, F_l)`. -/
  histInv : F → F → Prop
  /-- `call` satisfies `post` whenever `pre` holds. -/
  call_sound : ∀ f a, pre f a → post f a (call f a).1 (call f a).2
  /-- `histInv` is reflexive. -/
  histInv_refl : ∀ f, histInv f f
  /-- `histInv` is transitive. -/
  histInv_trans : ∀ {f₁ f₂ f₃}, histInv f₁ f₂ → histInv f₂ f₃ → histInv f₁ f₃
  /-- Every valid call satisfies `histInv`. -/
  histInv_of_post : ∀ {f a f' r}, pre f a → post f a f' r → histInv f f'

namespace ClosureSpec

variable {F : Type u} {Arg : Type v} {Res : Type w}

/-- The operational call relation of a closure (`pre f a ∧ call f a = (f', r)`). -/
public def callRel (cl : ClosureSpec F Arg Res) (f : F) (a : Arg) (f' : F) (r : Res) : Prop :=
  cl.pre f a ∧ cl.call f a = (f', r)

/-- Characterisation of `ClosureSpec.callRel`. -/
public theorem callRel_iff (cl : ClosureSpec F Arg Res) (f : F) (a : Arg) (f' : F) (r : Res) :
    cl.callRel f a f' r ↔ cl.pre f a ∧ cl.call f a = (f', r) :=
  Iff.rfl

/-- Every operational call satisfying `pre` satisfies the closure's postcondition `post`. -/
public theorem callRel_post (cl : ClosureSpec F Arg Res) {f f' : F} {a : Arg} {r : Res}
    (h : cl.callRel f a f' r) : cl.post f a f' r := by
  rcases h with ⟨hpre, heq⟩
  have hs := cl.call_sound f a hpre
  simpa [heq] using hs

/-- Every operational call satisfying `pre` satisfies the closure's history invariant `histInv`. -/
public theorem callRel_histInv (cl : ClosureSpec F Arg Res) {f f' : F} {a : Arg} {r : Res}
    (h : cl.callRel f a f' r) : cl.histInv f f' :=
  cl.histInv_of_post h.1 (cl.callRel_post h)

/-- Helper constructor for closures whose precondition is trivial (`True`) and whose `histInv` is
built from a transition relation. -/
@[expose, simps]
public def ofTotal (call : F → Arg → F × Res)
    (post : F → Arg → F → Res → Prop)
    (histInv : F → F → Prop)
    (call_sound : ∀ f a, post f a (call f a).1 (call f a).2)
    (histInv_refl : ∀ f, histInv f f)
    (histInv_trans : ∀ {f₁ f₂ f₃}, histInv f₁ f₂ → histInv f₂ f₃ → histInv f₁ f₃)
    (histInv_of_post : ∀ {f a f' r}, post f a f' r → histInv f f') :
    ClosureSpec F Arg Res where
  call := call
  pre := fun _ _ => True
  post := post
  histInv := histInv
  call_sound := fun f a _ => call_sound f a
  histInv_refl := histInv_refl
  histInv_trans := histInv_trans
  histInv_of_post := fun _ hp => histInv_of_post hp

end ClosureSpec

/-- Call description `F ⇝ |cl_self, arg| { preDesc } { postDesc }` (`main.tex`, Section 4.1
`line 376`, Section 5.2 `lines 623-627`, Section 5.3 `lines 660-664, 702-706`).
States that a call described by relation `rel` took place with prestate/argument satisfying
`preDesc` and poststate/result satisfying `postDesc`. -/
public def CallDesc {F : Type u} {Arg : Type v} {Res : Type w}
    (rel : F → Arg → F → Res → Prop)
    (preDesc : F → Arg → Prop) (postDesc : F → Res → Prop) : Prop :=
  ∃ f_pre arg f_post res, preDesc f_pre arg ∧ rel f_pre arg f_post res ∧ postDesc f_post res

/-- Characterisation of `CallDesc`. -/
public theorem callDesc_iff {F : Type u} {Arg : Type v} {Res : Type w}
    (rel : F → Arg → F → Res → Prop)
    (preDesc : F → Arg → Prop) (postDesc : F → Res → Prop) :
    CallDesc rel preDesc postDesc ↔
      ∃ f_pre arg f_post res, preDesc f_pre arg ∧ rel f_pre arg f_post res ∧ postDesc f_post res :=
  Iff.rfl

/-- Unary call description for `Iterator::next ⇝ |it_self| { preDesc } { postDesc }`
(`main.tex`, Section 5.3 `lines 655-666, 698-706`). -/
public def IterCallDesc {State : Type u} {Item : Type v}
    (rel : State → State → Option Item → Prop)
    (preDesc : State → Prop) (postDesc : State → Option Item → Prop) : Prop :=
  ∃ s_pre s_post res, preDesc s_pre ∧ rel s_pre s_post res ∧ postDesc s_post res

/-- Characterisation of `IterCallDesc`. -/
public theorem iterCallDesc_iff {State : Type u} {Item : Type v}
    (rel : State → State → Option Item → Prop)
    (preDesc : State → Prop) (postDesc : State → Option Item → Prop) :
    IterCallDesc rel preDesc postDesc ↔
      ∃ s_pre s_post res, preDesc s_pre ∧ rel s_pre s_post res ∧ postDesc s_post res :=
  Iff.rfl

/-- Simplification of a call description whose pre-description pins both `cl_self` and `arg`. -/
public theorem callDesc_eq_iff {F : Type u} {Arg : Type v} {Res : Type w}
    (rel : F → Arg → F → Res → Prop) (f₀ : F) (a₀ : Arg) (postDesc : F → Res → Prop) :
    CallDesc rel (fun f a => f = f₀ ∧ a = a₀) postDesc ↔
      ∃ f' r, rel f₀ a₀ f' r ∧ postDesc f' r := by
  constructor
  · rintro ⟨f_pre, arg, f_post, res, ⟨rfl, rfl⟩, hrel, hpost⟩
    exact ⟨f_post, res, hrel, hpost⟩
  · rintro ⟨f', r, hrel, hpost⟩
    exact ⟨f₀, a₀, f', r, ⟨rfl, rfl⟩, hrel, hpost⟩

/-- Simplification of an iterator call description whose pre-description pins `it_self`. -/
public theorem iterCallDesc_eq_iff {State : Type u} {Item : Type v}
    (rel : State → State → Option Item → Prop) (s₀ : State)
    (postDesc : State → Option Item → Prop) :
    IterCallDesc rel (fun s => s = s₀) postDesc ↔
      ∃ s' r, rel s₀ s' r ∧ postDesc s' r := by
  constructor
  · rintro ⟨s_pre, s_post, res, rfl, hrel, hpost⟩
    exact ⟨s_post, res, hrel, hpost⟩
  · rintro ⟨s', r, hrel, hpost⟩
    exact ⟨s₀, s', r, rfl, hrel, hpost⟩

/-! ### Out-of-Band and Type-Dependent Method Contracts (Section 6.2) -/

/-- A two-state method contract `(pre, post)` for a mutating method of type `S → S × R`
(`main.tex`, Section 6.2 `\label{sec:impl-typedep}`). -/
@[ext]
public structure MethodContract (S : Type u) (R : Type v) where
  /-- Method precondition on the prestate. -/
  pre : S → Prop
  /-- Two-state postcondition relating prestate, poststate, and return value. -/
  post : S → S → R → Prop

namespace MethodContract

variable {S : Type u} {R : Type v}

/-- A method implementation `f : S → S × R` satisfies contract `c` if for every prestate meeting
`c.pre`, the poststate and return value meet `c.post`. -/
public def Satisfies (c : MethodContract S R) (f : S → S × R) : Prop :=
  ∀ s, c.pre s → c.post s (f s).1 (f s).2

/-- Characterisation of `MethodContract.Satisfies`. -/
public theorem satisfies_iff (c : MethodContract S R) (f : S → S × R) :
    c.Satisfies f ↔ ∀ s, c.pre s → c.post s (f s).1 (f s).2 :=
  Iff.rfl

/-- Behavioural subtyping refinement (`main.tex:805`): `ext` refines `base` iff `ext` weakens the
precondition (`base.pre → ext.pre`) and strengthens the postcondition
(`base.pre → ext.post → base.post`). -/
public structure Refines (base ext : MethodContract S R) : Prop where
  /-- Precondition weakening: any valid base prestate is accepted by `ext`. -/
  pre_weaken : ∀ s, base.pre s → ext.pre s
  /-- Postcondition strengthening: under `base.pre`, `ext.post` entails `base.post`. -/
  post_strengthen : ∀ s s' r, base.pre s → ext.post s s' r → base.post s s' r

/-- The trivial base contract for `Iterator::next` when no `IteratorSpec` is implemented. -/
@[expose, simps]
public def trivial : MethodContract S R where
  pre := fun _ => True
  post := fun _ _ _ => True

/-- The type-dependent contract attached to `Iterator::next` when `Self : IteratorSpec`
(`main.tex:784-796`), requiring `Q₁`–`Q₅` (and optionally `leadsto`) on valid states. -/
@[expose, simps]
public def iteratorSpecContract {Item : Type v} (spec : IteratorSpec S Item) :
    MethodContract S (Option Item) where
  pre := spec.Valid
  post := fun s s' r => spec.SatisfiesObligations s s' r ∧ spec.leadsto s s'

/-- The unrestricted type-dependent contract for globally valid `IteratorSpec` implementations
(where `pre := True`), directly refining `MethodContract.trivial`. -/
@[expose, simps]
public def globalIteratorSpecContract {Item : Type v} (spec : IteratorSpec S Item) :
    MethodContract S (Option Item) where
  pre := fun _ => True
  post := fun s s' r => spec.SatisfiesObligations s s' r ∧ spec.leadsto s s'

/-- The intentionally erroneous out-of-band contract from `main.tex:771-777`
(`#[ensures(result.is_some())]`). -/
@[expose, simps]
public def erroneousAlwaysSome {Item : Type v} : MethodContract S (Option Item) where
  pre := fun _ => True
  post := fun _ _ r => r.isSome = true

end MethodContract

end Papers.arxiv_2210_09857
