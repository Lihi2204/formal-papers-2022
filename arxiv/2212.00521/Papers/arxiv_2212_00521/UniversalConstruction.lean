module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kokorin, Alexander Fedorov, Trevor
   Brown, Vitaly Aksenov, "Unexpected Scaling in Path Copying Trees", arXiv:2212.00521,
   https://arxiv.org/abs/2212.00521. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress
public import Mathlib.Data.Finset.Basic
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Nonblocking

/-!
# Lock-Free Linearizable Universal Construction for Persistent Data Structures

Formalization of Section 2 (`\label{construction-description-section}`, `main.tex:242-311`) of
Kokorin, Fedorov, Brown, and Aksenov, *Unexpected Scaling in Path Copying Trees*
(`arXiv:2212.00521`).

Given any sequential persistent (functional) rooted data structure (`PersistentSpec`), the
universal construction maintains a shared `Read/CAS` register `rootPtr` pointing into an
append-only store of immutable versions:
* **Read-only operations** (`main.tex:266-268`) read `rootPtr` and execute sequentially on the
  obtained immutable version; since no concurrent process can modify that version, every read-only
  query linearizes at its read of `rootPtr` and completes in a constant number of steps.
* **Modifying operations** (`main.tex:270`) loop: (1) read `rootPtr`, (2) compute a new immutable
  version via the sequential persistent modification (e.g., path copying), and (3) attempt
  `CAS(&rootPtr, oldPtr, newPtr)`, linearizing on success and retrying from (1) on failure.

## Main definitions

* `Papers.arxiv_2212_00521.PersistentSpec`: sequential persistent data structure with read-only
  queries and persistent (version-creating) modifications.
* `Papers.arxiv_2212_00521.UCOp`, `Papers.arxiv_2212_00521.UCResp`,
  `Papers.arxiv_2212_00521.ucSeqSpec`: operations, responses, and sequential specification on
  `Cslib.Distributed.ConcurrentObjects.SeqSpec`.
* `Papers.arxiv_2212_00521.UCPhase`, `Papers.arxiv_2212_00521.PersistentUCState`,
  `Papers.arxiv_2212_00521.persistentUCSystem`: fine-grained operational `ProgressSystem` for the
  `Read/CAS` universal construction over immutable versions.

## Main results

* `Papers.arxiv_2212_00521.persistentUC_isLockFree`: lock-freedom over `[Finite P]`
  (`main.tex:271`), instantiated via `ProgressSystem.isLockFree_of_bounded_shared_changes`.
* `Papers.arxiv_2212_00521.persistentUC_isObstructionFree`: obstruction-freedom for arbitrary
  process types (`main.tex:271`).
* `Papers.arxiv_2212_00521.persistentUC_readOnly_completes_in_three_steps`: read-only operations
  always complete in 3 own steps regardless of concurrent modifications (`main.tex:266-268, 282`).
* `Papers.arxiv_2212_00521.persistentUC_cas_fail_witnesses_intervening_cas`: every failed `CAS`
  attempt witnesses an intervening successful modifying `CAS` by another process
  (`main.tex:270, 288-289, 307`).
* `Papers.arxiv_2212_00521.persistentUC_isLinearizable`: linearizability of all reachable
  histories with respect to `ucSeqSpec` (`main.tex:268, 271`).
* `Papers.arxiv_2212_00521.persistentUC_not_isWaitFree`: sharpness separation showing modifying
  operations are not wait-free under contention (`main.tex:288-289`).
* `Papers.arxiv_2212_00521.setContention_example_reachable`: concrete 2-process `insert(2)` vs.
  `remove(5)` contention trace on a persistent integer set (`main.tex:289`).
-/

public section

namespace Papers.arxiv_2212_00521

open Cslib Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Sequential persistent data structure specification -/

/-- A sequential persistent (functional) rooted data structure with initial immutable version
`init`, pure read-only query evaluator `evalRead`, and persistent modification `applyMod`
producing a new immutable version and response (`main.tex:225-228, 255-270`). -/
structure PersistentSpec (State ReadOp ModOp ReadResp ModResp : Type u) where
  /-- Initial version of the persistent data structure. -/
  init : State
  /-- Pure sequential evaluation of a read-only query on an immutable version. -/
  evalRead : State → ReadOp → ReadResp
  /-- Pure sequential persistent modification returning the new version and response. -/
  applyMod : State → ModOp → State × ModResp

/-- Operations exposed by the persistent universal construction: either a read-only query or a
modifying operation (`main.tex:266-270`). -/
inductive UCOp (ReadOp ModOp : Type u) where
  /-- A read-only query that does not alter the version. -/
  | read (op : ReadOp)
  /-- A modifying operation that creates a new version. -/
  | modify (op : ModOp)
  deriving @[expose] DecidableEq

/-- Responses returned by the persistent universal construction. -/
inductive UCResp (ReadResp ModResp : Type u) where
  /-- Response from a read-only query. -/
  | readResp (res : ReadResp)
  /-- Response from a modifying operation. -/
  | modResp (res : ModResp)
  deriving @[expose] DecidableEq

/-- Deterministic sequential state-machine transition for `spec`. -/
@[expose]
def ucStep {State ReadOp ModOp ReadResp ModResp : Type u}
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp)
    (st : State) : UCOp ReadOp ModOp → State × UCResp ReadResp ModResp
  | .read rop => (st, .readResp (spec.evalRead st rop))
  | .modify mop =>
    let res := spec.applyMod st mop
    (res.1, .modResp res.2)

/-- Canonical `SeqSpec` induced by `spec` on the single concurrent object `() : Unit`. -/
def ucSeqSpec {P State ReadOp ModOp ReadResp ModResp : Type u}
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    SeqSpec P (fun _ : Unit => UCOp ReadOp ModOp) (fun _ : Unit => UCResp ReadResp ModResp) () :=
  SeqSpec.ofMachine () spec.init (ucStep spec)

/-! ### Fine-grained operational semantics of the Read/CAS universal construction -/

/-- Fine-grained local control phase of a process executing the persistent universal construction
(`main.tex:266-270`). -/
inductive UCPhase (ReadOp ModOp ReadResp ModResp : Type u) where
  /-- Idle: no pending operation. -/
  | idle
  /-- Read-only query invoked: ready to read `rootPtr` (linearization point). -/
  | readFetch (rop : ReadOp)
  /-- Read-only query obtained version pointer `ptr`: ready to evaluate sequentially on the
  immutable version `versions[ptr]`. -/
  | readExec (rop : ReadOp) (ptr : ℕ)
  /-- Modifying operation invoked or retrying: step (1), ready to read `rootPtr`. -/
  | modRead (mop : ModOp)
  /-- Modifying operation read `expectedPtr`: step (2), ready to construct a fresh immutable
  version via `applyMod`. -/
  | modApply (mop : ModOp) (expectedPtr : ℕ)
  /-- Modifying operation allocated `newPtr` from `expectedPtr`: step (3), ready to execute
  `CAS(&rootPtr, expectedPtr, newPtr)`. -/
  | modCAS (mop : ModOp) (expectedPtr newPtr : ℕ) (resp : ModResp)
  /-- Operation has already linearized with `resp`; ready to emit `.resp` and return to `idle`. -/
  | returning (resp : UCResp ReadResp ModResp)
  deriving @[expose] DecidableEq

namespace UCPhase

variable {ReadOp ModOp ReadResp ModResp : Type u}

/-- Whether a phase is `.returning` (linearized and one step from completion). -/
private def IsReturning : UCPhase ReadOp ModOp ReadResp ModResp → Prop
  | .returning _ => True
  | _ => False

/-- Bounded solo-progress rank when `rootPtr` stays constant across non-completing steps. -/
private def rank (rootPtr : ℕ) : UCPhase ReadOp ModOp ReadResp ModResp → ℕ
  | .idle => 0
  | .returning _ => 0
  | .readExec _ _ => 1
  | .readFetch _ => 2
  | .modCAS _ exp _ _ => if rootPtr = exp then 1 else 4
  | .modApply _ exp => if rootPtr = exp then 2 else 5
  | .modRead _ => 3

end UCPhase

/-- Global configuration of the persistent universal construction (`main.tex:257-271`):
`versions` is the append-only store of immutable versions, `rootPtr` is the shared `Read/CAS`
register pointing to the current version, `threads` maps each process to its control phase, and
`history` records all external invocation and response events. -/
@[ext]
structure PersistentUCState (P State ReadOp ModOp ReadResp ModResp : Type u) where
  /-- Append-only store of immutable persistent versions (`versions[0] = spec.init`). -/
  versions : List State
  /-- Shared `Read/CAS` register `Root_Ptr` holding the index of the current version. -/
  rootPtr : ℕ
  /-- Per-process local control phase. -/
  threads : P → UCPhase ReadOp ModOp ReadResp ModResp
  /-- External concurrent history of invocations and responses. -/
  history : History P (fun _ : Unit => UCOp ReadOp ModOp)
    (fun _ : Unit => UCResp ReadResp ModResp)

/-- Initial global configuration with version store `[spec.init]` and `rootPtr = 0`. -/
@[expose]
def ucInit (P : Type u) {State ReadOp ModOp ReadResp ModResp : Type u}
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    PersistentUCState P State ReadOp ModOp ReadResp ModResp where
  versions := [spec.init]
  rootPtr := 0
  threads := fun _ => .idle
  history := []

/-- Relational invocation step: an idle process `p` invokes either a read-only query or a
modifying operation, appending `.inv p () op` to `s.history`. -/
@[expose]
def ucInvoke {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (s : PersistentUCState P State ReadOp ModOp ReadResp ModResp) (p : P)
    (s' : PersistentUCState P State ReadOp ModOp ReadResp ModResp) : Prop :=
  s.threads p = .idle ∧
    ((∃ rop : ReadOp,
        s' = { s with
          threads := Function.update s.threads p (.readFetch rop)
          history := s.history ++ [.inv p () (.read rop)] }) ∨
      (∃ mop : ModOp,
        s' = { s with
          threads := Function.update s.threads p (.modRead mop)
          history := s.history ++ [.inv p () (.modify mop)] }))

/-- Deterministic single implementation step of active process `p`, returning
`(nextState, completed)` (`main.tex:266-270`). -/
@[expose]
def ucExecStep {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp)
    (s : PersistentUCState P State ReadOp ModOp ReadResp ModResp) (p : P) :
    PersistentUCState P State ReadOp ModOp ReadResp ModResp × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .readFetch rop =>
    ({ s with threads := Function.update s.threads p (.readExec rop s.rootPtr) }, false)
  | .readExec rop ptr =>
    let st := (s.versions[ptr]?).getD spec.init
    let resp := spec.evalRead st rop
    ({ s with threads := Function.update s.threads p (.returning (.readResp resp)) }, false)
  | .modRead mop =>
    ({ s with threads := Function.update s.threads p (.modApply mop s.rootPtr) }, false)
  | .modApply mop exp =>
    let oldSt := (s.versions[exp]?).getD spec.init
    let res := spec.applyMod oldSt mop
    let newPtr := s.versions.length
    ({ s with
        versions := s.versions ++ [res.1]
        threads := Function.update s.threads p (.modCAS mop exp newPtr res.2) }, false)
  | .modCAS mop exp newPtr resp =>
    if s.rootPtr = exp then
      ({ s with
          rootPtr := newPtr
          threads := Function.update s.threads p (.returning (.modResp resp)) }, false)
    else
      ({ s with threads := Function.update s.threads p (.modRead mop) }, false)
  | .returning resp =>
    ({ s with
        threads := Function.update s.threads p .idle
        history := s.history ++ [.resp p () resp] }, true)

private theorem ucExecStep_threads_of_ne {P State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp)
    (s : PersistentUCState P State ReadOp ModOp ReadResp ModResp) {p q : P} (hqp : q ≠ p) :
    (ucExecStep spec s p).1.threads q = s.threads q := by
  unfold ucExecStep
  split <;> (try split) <;> simp only [Function.update_of_ne hqp]

/-- `ProgressSystem` for the lock-free persistent universal construction (`main.tex:255-271`). -/
@[expose]
def persistentUCSystem (P : Type u) {State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) : ProgressSystem P where
  State := PersistentUCState P State ReadOp ModOp ReadResp ModResp
  init := ucInit P spec
  Active s p := s.threads p ≠ .idle
  Invoke := ucInvoke
  step := ucExecStep spec
  invoke_only_idle := by
    rintro s p _ ⟨hp, _⟩ hact
    exact hact hp
  active_after_invoke := by
    rintro s p _ ⟨_, ⟨rop, rfl⟩ | ⟨mop, rfl⟩⟩ <;>
      simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  invoke_frame_active := by
    rintro s p q _ ⟨_, ⟨rop, rfl⟩ | ⟨mop, rfl⟩⟩ hqp <;>
      simp only [ne_eq, Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [ucExecStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [ucExecStep, htp]
      (try split) <;> simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp =>
      simp only [ucExecStep, htp, ne_eq, Function.update_self, not_true_eq_false,
        not_false_eq_true]
    | modCAS mop exp newPtr resp =>
      simp only [ucExecStep, htp] at htrue
      split at htrue <;> simp only [Bool.false_eq_true] at htrue
    | _ =>
      simp only [ucExecStep, htp, Bool.false_eq_true] at htrue
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, ucExecStep_threads_of_ne spec s hqp]

/-! ### Lock-freedom, obstruction-freedom, read-only wait-freedom, and contention witness -/

private theorem ucExecStep_rootPtr_ne {P State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {s : PersistentUCState P State ReadOp ModOp ReadResp ModResp} {p : P}
    (hne : (ucExecStep spec s p).1.rootPtr ≠ s.rootPtr) :
    (ucExecStep spec s p).2 = false ∧
      ∃ resp : ModResp, (ucExecStep spec s p).1.threads p = .returning (.modResp resp) := by
  cases htp : s.threads p with
  | modCAS mop exp newPtr resp =>
    by_cases hc : s.rootPtr = exp
    · simp only [ucExecStep, htp, hc, ↓reduceIte, Function.update_self]
      exact ⟨trivial, resp, rfl⟩
    · simp only [ucExecStep, htp, hc, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  | _ =>
    simp only [ucExecStep, htp, ne_eq, not_true_eq_false] at hne

/-- **Lock-freedom of the persistent universal construction** (`main.tex:271`): for any finite
process set `P` and any sequential persistent specification `spec`, `persistentUCSystem P spec` is
lock-free. -/
theorem persistentUC_isLockFree (P : Type u) {State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] [Finite P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    (persistentUCSystem P spec).IsLockFree := by
  refine ProgressSystem.isLockFree_of_bounded_shared_changes
    (sys := persistentUCSystem P spec)
    (shared := PersistentUCState.rootPtr)
    (Committed := fun s p => (s.threads p).IsReturning)
    (rank := fun s p => UCPhase.rank s.rootPtr (s.threads p))
    ?_ ?_ ?_ ?_ ?_
  · intro s p _ _ hsh_ne
    obtain ⟨_, resp, hret⟩ := ucExecStep_rootPtr_ne hsh_ne
    simp only [persistentUCSystem, hret, UCPhase.IsReturning]
  · intro s p q _ _ hqp hcomm
    dsimp only [persistentUCSystem]
    rwa [ucExecStep_threads_of_ne spec s hqp]
  · intro s p _ hcomm
    cases htp : s.threads p <;>
      simp_all [persistentUCSystem, ucExecStep, UCPhase.IsReturning]
  · intro s p hact hfalse _
    dsimp only [persistentUCSystem] at hact hfalse ⊢
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returning resp => simp only [ucExecStep, htp, Bool.true_eq_false] at hfalse
    | _ =>
      simp only [ucExecStep, htp]
      (try split) <;> simp only [Function.update_self, UCPhase.rank] <;> (try split_ifs) <;>
        omega
  · intro s p q _ _ hsh_eq hqp
    dsimp only [persistentUCSystem] at hsh_eq ⊢
    rw [hsh_eq, ucExecStep_threads_of_ne spec s hqp]

/-- **Obstruction-freedom of the persistent universal construction** (`main.tex:271`): from every
reachable configuration, any active process finishes when run solo. -/
theorem persistentUC_isObstructionFree (P : Type u) {State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    (persistentUCSystem P spec).IsObstructionFree := by
  intro s _ p hact
  change PersistentUCState P State ReadOp ModOp ReadResp ModResp at s
  dsimp only [persistentUCSystem] at hact
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | returning resp =>
    exact ⟨0, by simp only [ProgressSystem.soloIter_zero, persistentUCSystem, ucExecStep, htp]⟩
  | readExec rop ptr =>
    exact ⟨1, by
      simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
        ucExecStep, htp, Function.update_self]⟩
  | readFetch rop =>
    exact ⟨2, by
      simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
        ucExecStep, htp, Function.update_self]⟩
  | modRead mop =>
    exact ⟨3, by
      simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
        ucExecStep, htp, Function.update_self, ↓reduceIte]⟩
  | modApply mop exp =>
    by_cases hc : s.rootPtr = exp
    · exact ⟨2, by
        simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
          ucExecStep, htp, Function.update_self, hc, ↓reduceIte]⟩
    · exact ⟨5, by
        simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
          ucExecStep, htp, Function.update_self, hc, ↓reduceIte]⟩
  | modCAS mop exp newPtr resp =>
    by_cases hc : s.rootPtr = exp
    · exact ⟨1, by
        simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
          ucExecStep, htp, Function.update_self, hc, ↓reduceIte]⟩
    · exact ⟨4, by
        simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
          ucExecStep, htp, Function.update_self, hc, ↓reduceIte]⟩

/-- **Wait-free 3-step completion for read-only queries** (`main.tex:266-268, 282-284`): once
process `p` has invoked a read-only query (entering `.readFetch rop`), its next 3 steps complete
the query unconditionally, regardless of any intervening steps by other processes. -/
theorem persistentUC_readOnly_completes_in_three_steps
    {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {s : PersistentUCState P State ReadOp ModOp ReadResp ModResp} {p : P} {rop : ReadOp}
    (hp : s.threads p = .readFetch rop) :
    ((persistentUCSystem P spec).step
      ((persistentUCSystem P spec).soloIter s p 2) p).2 = true := by
  simp only [ProgressSystem.soloIter_succ, ProgressSystem.soloIter_zero, persistentUCSystem,
    ucExecStep, hp, Function.update_self]

/-- **Contention witness** (`main.tex:270, 288-289, 307`): if process `p` reads `rootPtr = expected`
at step `0`, does not itself modify `rootPtr` during `[0, k)`, and encounters `rootPtr ≠ expected`
at step `k` (causing its `CAS` to fail and retry), then some other process `q ≠ p` performed an
intervening successful modifying `CAS` at some step `j < k`. -/
theorem persistentUC_cas_fail_witnesses_intervening_cas
    {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {states : ℕ → PersistentUCState P State ReadOp ModOp ReadResp ModResp}
    {labels : ℕ → StepLabel P} {k : ℕ} {p : P} {expected : ℕ}
    (htr : ∀ i < k, (persistentUCSystem P spec).lts.Tr (states i) (labels i) (states (i + 1)))
    (hread : (states 0).rootPtr = expected)
    (hfail : (states k).rootPtr ≠ expected)
    (hp_no_mod : ∀ i < k, (labels i).proc = p → (states (i + 1)).rootPtr = (states i).rootPtr) :
    ∃ (j : ℕ) (q : P) (resp : ModResp),
      j < k ∧ q ≠ p ∧ labels j = .exec q false ∧
        (states (j + 1)).rootPtr ≠ (states j).rootPtr ∧
        (states (j + 1)).threads q = .returning (.modResp resp) := by
  obtain ⟨j, hj_lt, hj_chg⟩ : ∃ j < k, (states (j + 1)).rootPtr ≠ (states j).rootPtr := by
    by_contra! hconst
    exact hfail <| Nat.rec (motive := fun m => m ≤ k → (states m).rootPtr = expected)
      (fun _ => hread)
      (fun m ih hm => (hconst m (Nat.lt_of_succ_le hm)).trans (ih (Nat.le_of_succ_le hm)))
      k le_rfl
  have htr_j := htr j hj_lt
  cases hlbl : labels j with
  | invoke q =>
    rw [hlbl] at htr_j
    rcases htr_j.2 with ⟨rop, hst⟩ | ⟨mop, hst⟩ <;> (rw [hst] at hj_chg; exact absurd rfl hj_chg)
  | exec q done =>
    obtain ⟨_, hstep_j⟩ := hlbl ▸ htr_j
    obtain ⟨hs1, rfl⟩ := Prod.mk.inj hstep_j
    obtain ⟨hdone_f, resp, hret⟩ := ucExecStep_rootPtr_ne (hs1.symm ▸ hj_chg)
    exact ⟨j, q, resp, hj_lt,
      fun h => hj_chg (hp_no_mod j hj_lt (h ▸ congrArg StepLabel.proc hlbl)),
      hdone_f ▸ hlbl, hj_chg, hs1 ▸ hret⟩

/-! ### Forward simulation invariant and linearizability proof -/

section LinearizabilityProof

private def EvalUC {P State ReadOp ModOp ReadResp ModResp : Type u}
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    State →
      List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
        (fun _ : Unit => UCResp ReadResp ModResp)) →
      State → Prop
  | st, [], stOut => st = stOut
  | st, c :: rest, stOut =>
    c.res = (ucStep spec st c.op).2 ∧ EvalUC spec (ucStep spec st c.op).1 rest stOut

private theorem evalUC_snoc {P State ReadOp ModOp ReadResp ModResp : Type u}
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {st st₁ st₂ : State}
    {cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp))}
    (p : P) (op : UCOp ReadOp ModOp) (resp : UCResp ReadResp ModResp)
    (heval : EvalUC spec st cs st₁) (hstep : ucStep spec st₁ op = (st₂, resp)) :
    EvalUC spec st (cs ++ [⟨p, (), op, resp⟩]) st₂ := by
  induction cs generalizing st with
  | nil =>
    exact heval ▸ ⟨by rw [hstep], congrArg Prod.fst hstep⟩
  | cons c rest ih =>
    exact ⟨heval.1, ih heval.2⟩

private theorem evalUC_mem_allowed {P State ReadOp ModOp ReadResp ModResp : Type u}
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {st st₁ : State}
    {cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp))}
    (heval : EvalUC spec st cs st₁) :
    SeqSpec.evalMachine () (ucStep spec) st (cs.flatMap OpCall.toEvents) := by
  induction cs generalizing st with
  | nil => trivial
  | cons c rest ih =>
    rcases c with ⟨p, ⟨⟩, op, res⟩
    exact ⟨rfl, rfl, rfl, heval.1.symm, ih heval.2⟩

private def UCProcMatch {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp)
    (versions : List State)
    (H R : History P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp))
    (p : P) : UCPhase ReadOp ModOp ReadResp ModResp → Prop
  | .idle =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
        (fun _ : Unit => UCResp ReadResp ModResp)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents
  | .readFetch rop =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
        (fun _ : Unit => UCResp ReadResp ModResp)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () (.read rop)]
  | .readExec rop ptr =>
    ptr < versions.length ∧
      ∃ st : State, versions[ptr]? = some st ∧
        History.procSubhistory R p = [.resp p () (.readResp (spec.evalRead st rop))] ∧
        ∃ cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
          (fun _ : Unit => UCResp ReadResp ModResp)),
          History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () (.read rop)]
  | .modRead mop =>
    History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
        (fun _ : Unit => UCResp ReadResp ModResp)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () (.modify mop)]
  | .modApply mop exp =>
    exp < versions.length ∧
      History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
        (fun _ : Unit => UCResp ReadResp ModResp)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () (.modify mop)]
  | .modCAS mop exp newPtr resp =>
    exp < versions.length ∧ newPtr < versions.length ∧
      (∃ oldSt newSt : State,
        versions[exp]? = some oldSt ∧ versions[newPtr]? = some newSt ∧
        spec.applyMod oldSt mop = (newSt, resp)) ∧
      History.procSubhistory R p = [] ∧
      ∃ cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
        (fun _ : Unit => UCResp ReadResp ModResp)),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () (.modify mop)]
  | .returning resp =>
    History.procSubhistory R p = [.resp p () resp] ∧
      ∃ (cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
          (fun _ : Unit => UCResp ReadResp ModResp)))
        (op : UCOp ReadOp ModOp),
        History.procSubhistory H p = cs.flatMap OpCall.toEvents ++ [.inv p () op]

private theorem ucProcMatch_congr {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {v₁ v₂ : List State}
    {H₁ H₂ R₁ R₂ : History P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp)}
    {q : P} {ph : UCPhase ReadOp ModOp ReadResp ModResp}
    (hv_len : ∀ i, i < v₁.length → i < v₂.length)
    (hv_get : ∀ i, i < v₁.length → v₂[i]? = v₁[i]?)
    (hH : History.procSubhistory H₂ q = History.procSubhistory H₁ q)
    (hR : History.procSubhistory R₂ q = History.procSubhistory R₁ q)
    (h : UCProcMatch spec v₁ H₁ R₁ q ph) :
    UCProcMatch spec v₂ H₂ R₂ q ph := by
  cases ph with
  | idle => simpa only [UCProcMatch, hH, hR] using h
  | readFetch rop => simpa only [UCProcMatch, hH, hR] using h
  | readExec rop ptr =>
    obtain ⟨hlt, st, hget, hRp, cs, hHp⟩ := h
    exact ⟨hv_len ptr hlt, st, (hv_get ptr hlt).trans hget, hR.trans hRp, cs, hH.trans hHp⟩
  | modRead mop => simpa only [UCProcMatch, hH, hR] using h
  | modApply mop exp =>
    obtain ⟨hlt, hRp, cs, hHp⟩ := h
    exact ⟨hv_len exp hlt, hR.trans hRp, cs, hH.trans hHp⟩
  | modCAS mop exp newPtr resp =>
    obtain ⟨h1, h2, ⟨oldSt, newSt, ho, hn, happ⟩, hRp, cs, hHp⟩ := h
    exact ⟨hv_len exp h1, hv_len newPtr h2,
      ⟨oldSt, newSt, (hv_get exp h1).trans ho, (hv_get newPtr h2).trans hn, happ⟩,
      hR.trans hRp, cs, hH.trans hHp⟩
  | returning resp => simpa only [UCProcMatch, hH, hR] using h

private theorem ucProcMatch_append_version {P State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {v : List State} {st : State}
    {H R : History P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp)}
    {q : P} {ph : UCPhase ReadOp ModOp ReadResp ModResp}
    (h : UCProcMatch spec v H R q ph) :
    UCProcMatch spec (v ++ [st]) H R q ph :=
  ucProcMatch_congr
    (fun _ hi => by rw [List.length_append, List.length_singleton]; omega)
    (fun _ hi => List.getElem?_append_left hi) rfl rfl h

private theorem wellFormed_of_ucProcMatch {P State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {versions : List State}
    {H R : History P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp)}
    {threads : P → UCPhase ReadOp ModOp ReadResp ModResp}
    (hm : ∀ p, UCProcMatch spec versions H R p (threads p)) :
    History.WellFormed (H ++ R) := by
  have hseq_inv : ∀ (cs : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp))) (p : P) (op : UCOp ReadOp ModOp),
      History.IsSequential (cs.flatMap OpCall.toEvents ++ [.inv p () op]) := by
    intro cs p op
    induction cs with
    | nil => trivial
    | cons c rest ih => exact ⟨rfl, rfl, ih⟩
  intro p
  rw [History.procSubhistory_append]
  have hp := hm p
  cases hph : threads p with
  | idle =>
    obtain ⟨hR, cs, hH⟩ := hph ▸ hp
    rw [hR, List.append_nil, hH]
    exact History.isSequential_flatMap_toEvents cs
  | readFetch rop =>
    obtain ⟨hR, cs, hH⟩ := hph ▸ hp
    rw [hR, List.append_nil, hH]
    exact hseq_inv cs p (.read rop)
  | readExec rop ptr =>
    obtain ⟨_, st, _, hR, cs, hH⟩ := hph ▸ hp
    rw [hR, hH]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
        (by rw [History.length_flatMap_toEvents]; omega) p () (.read rop)
        (.readResp (spec.evalRead st rop))
  | modRead mop =>
    obtain ⟨hR, cs, hH⟩ := hph ▸ hp
    rw [hR, List.append_nil, hH]
    exact hseq_inv cs p (.modify mop)
  | modApply mop exp =>
    obtain ⟨_, hR, cs, hHp⟩ := hph ▸ hp
    rw [hR, List.append_nil, hHp]
    exact hseq_inv cs p (.modify mop)
  | modCAS mop exp newPtr resp =>
    obtain ⟨_, _, _, hR, cs, hHp⟩ := hph ▸ hp
    rw [hR, List.append_nil, hHp]
    exact hseq_inv cs p (.modify mop)
  | returning resp =>
    obtain ⟨hR, cs, op, hHp⟩ := hph ▸ hp
    rw [hR, hHp]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      History.isSequential_append_pair (History.isSequential_flatMap_toEvents cs)
        (by rw [History.length_flatMap_toEvents]; omega) p () op resp

private def UCInv {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp)
    (s : PersistentUCState P State ReadOp ModOp ReadResp ModResp) : Prop :=
  ∃ (curSt : State)
    (R : History P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp))
    (S_calls : List (OpCall P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp))),
    s.rootPtr < s.versions.length ∧
    s.versions[s.rootPtr]? = some curSt ∧
    EvalUC spec spec.init S_calls curSt ∧
    History.IsRespList R ∧
    (∀ p, UCProcMatch spec s.versions s.history R p (s.threads p)) ∧
    History.Equivalent (History.complete (s.history ++ R)) (S_calls.flatMap OpCall.toEvents) ∧
    (∀ e₀ e₁, History.IsCompletedOp (s.history ++ R) e₀ →
      History.IsCompletedOp (s.history ++ R) e₁ →
      History.prec s.history e₀ e₁ → History.prec (S_calls.flatMap OpCall.toEvents) e₀ e₁)

private theorem ucInv_init (P : Type u) {State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    UCInv spec (ucInit P spec) := by
  exact ⟨spec.init, [], [], Nat.zero_lt_one, rfl, rfl, nofun,
    fun _ => ⟨rfl, [], rfl⟩, fun _ => rfl, fun _ _ hc₀ _ _ => by
      simp [ucInit, History.isCompletedOp_iff_lt_length] at hc₀⟩

private theorem ucInv_invoke {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {s s' : PersistentUCState P State ReadOp ModOp ReadResp ModResp} {p : P}
    (hinv : UCInv spec s) (htr : ucInvoke s p s') :
    UCInv spec s' := by
  obtain ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp, hpm, heqS, hprecS⟩ := hinv
  have hwf' := wellFormed_of_ucProcMatch hpm
  obtain ⟨hp_idle, ⟨rop, rfl⟩ | ⟨mop, rfl⟩⟩ := htr
  · obtain ⟨hRp_nil, cs_p, hHp⟩ := (hp_idle ▸ hpm p :)
    obtain ⟨_, heq_new, hprec_new⟩ :=
      History.append_pending_inv_extension (Op := fun _ : Unit => UCOp ReadOp ModOp)
        (Resp := fun _ : Unit => UCResp ReadResp ModResp) (x := ()) (.read rop) hwf' heqS hprecS
        hHp hRp_nil
    refine ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp, ?_, heq_new, hprec_new⟩
    intro q
    dsimp only
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self]
      exact ⟨hRp_nil, cs_p, by simp only [History.procSubhistory_append, hHp,
        History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil]⟩
    · rw [Function.update_of_ne hqp]
      refine ucProcMatch_congr (fun _ h => h) (fun _ _ => rfl) ?_ rfl (hpm q)
      simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_inv,
        Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
  · obtain ⟨hRp_nil, cs_p, hHp⟩ := (hp_idle ▸ hpm p :)
    obtain ⟨_, heq_new, hprec_new⟩ :=
      History.append_pending_inv_extension (Op := fun _ : Unit => UCOp ReadOp ModOp)
        (Resp := fun _ : Unit => UCResp ReadResp ModResp) (x := ()) (.modify mop) hwf' heqS hprecS
        hHp hRp_nil
    refine ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp, ?_, heq_new, hprec_new⟩
    intro q
    dsimp only
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self]
      exact ⟨hRp_nil, cs_p, by simp only [History.procSubhistory_append, hHp,
        History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil]⟩
    · rw [Function.update_of_ne hqp]
      refine ucProcMatch_congr (fun _ h => h) (fun _ _ => rfl) ?_ rfl (hpm q)
      simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_inv,
        Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]

private theorem ucProcMatch_update_same {P State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {versions : List State}
    {H R : History P (fun _ : Unit => UCOp ReadOp ModOp)
      (fun _ : Unit => UCResp ReadResp ModResp)}
    {threads : P → UCPhase ReadOp ModOp ReadResp ModResp}
    {p : P} {ph : UCPhase ReadOp ModOp ReadResp ModResp}
    (hpm : ∀ q, UCProcMatch spec versions H R q (threads q))
    (hp : UCProcMatch spec versions H R p ph) :
    ∀ q, UCProcMatch spec versions H R q (Function.update threads p ph q) := by
  intro q
  by_cases hqp : q = p
  · subst hqp; rw [Function.update_self]; exact hp
  · rw [Function.update_of_ne hqp]; exact hpm q

private theorem ucInv_exec {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {s : PersistentUCState P State ReadOp ModOp ReadResp ModResp} {p : P}
    (hinv : UCInv spec s) (hact : s.threads p ≠ .idle) :
    UCInv spec (ucExecStep spec s p).1 := by
  obtain ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp, hpm, heqS, hprecS⟩ := hinv
  cases htp : s.threads p with
  | idle => exact absurd htp hact
  | readFetch rop =>
    -- LINEARIZATION POINT 1 (Read-only query): reads `s.rootPtr`, freezing immutable `curSt`.
    rw [ucExecStep, htp]
    dsimp only
    have hwf' := wellFormed_of_ucProcMatch hpm
    have hseqS := History.isSequential_flatMap_toEvents S_calls
    obtain ⟨hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
    let resp : UCResp ReadResp ModResp := .readResp (spec.evalRead curSt rop)
    obtain ⟨hR₁_resp, _, _, heqS', hprecS'⟩ :=
      History.linearize_pending_in_extension (Op := fun _ : Unit => UCOp ReadOp ModOp)
        (Resp := fun _ : Unit => UCResp ReadResp ModResp) (x := ()) resp hR_resp hwf' hseqS heqS
        hprecS hHp hRp_nil
    let S_calls' := S_calls ++ [⟨p, (), .read rop, resp⟩]
    have hS'_eq : S_calls'.flatMap OpCall.toEvents =
        S_calls.flatMap OpCall.toEvents ++ [.inv p () (.read rop), .resp p () resp] := by
      simp only [S_calls', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, OpCall.toEvents]
    rw [← hS'_eq] at heqS' hprecS'
    refine ⟨curSt, R ++ [.resp p () resp], S_calls', hroot_lt, hroot_get,
      evalUC_snoc p (.read rop) resp heval rfl, hR₁_resp, ?_, heqS', hprecS'⟩
    intro q
    dsimp only
    by_cases hqp : q = p
    · subst hqp
      rw [Function.update_self]
      refine ⟨hroot_lt, curSt, hroot_get, ?_, cs_p, hHp⟩
      simp only [History.procSubhistory_append, hRp_nil, List.nil_append,
        History.procSubhistory_cons, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil, resp]
    · rw [Function.update_of_ne hqp]
      refine ucProcMatch_congr (fun _ h => h) (fun _ _ => rfl) rfl ?_ (hpm q)
      simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
        Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
  | readExec rop ptr =>
    -- Sequential read on immutable version `s.versions[ptr]`: result matches linearized response.
    rw [ucExecStep, htp]
    dsimp only
    obtain ⟨_, st, hget, hRp, cs_p, hHp⟩ := (htp ▸ hpm p :)
    have hval : (s.versions[ptr]?).getD spec.init = st := by rw [hget]; rfl
    rw [hval]
    exact ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp,
      ucProcMatch_update_same hpm ⟨hRp, cs_p, .read rop, hHp⟩, heqS, hprecS⟩
  | modRead mop =>
    rw [ucExecStep, htp]
    dsimp only
    obtain ⟨hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
    exact ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp,
      ucProcMatch_update_same hpm ⟨hroot_lt, hRp_nil, cs_p, hHp⟩, heqS, hprecS⟩
  | modApply mop exp =>
    -- Path copying / persistent update: appends new immutable version to `s.versions`.
    rw [ucExecStep, htp]
    dsimp only
    obtain ⟨hexp_lt, hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
    have hget_exp : s.versions[exp]? = some s.versions[exp] := List.getElem?_eq_getElem hexp_lt
    have hval_exp : (s.versions[exp]?).getD spec.init = s.versions[exp] := by rw [hget_exp]; rfl
    let res := spec.applyMod s.versions[exp] mop
    have hlen' : (s.versions ++ [res.1]).length = s.versions.length + 1 :=
      List.length_append ..
    have hpm_app : ∀ q, UCProcMatch spec (s.versions ++ [res.1]) s.history R q (s.threads q) :=
      fun q => ucProcMatch_append_version (hpm q)
    rw [hval_exp]
    refine ⟨curSt, R, S_calls, hlen' ▸ Nat.lt_succ_of_lt hroot_lt,
      (List.getElem?_append_left hroot_lt).trans hroot_get, heval, hR_resp, ?_, heqS, hprecS⟩
    refine ucProcMatch_update_same hpm_app ⟨hlen' ▸ Nat.lt_succ_of_lt hexp_lt,
      hlen' ▸ Nat.lt_succ_self _, ?_, hRp_nil, cs_p, hHp⟩
    refine ⟨s.versions[exp], res.1, (List.getElem?_append_left hexp_lt).trans hget_exp, ?_, rfl⟩
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rfl
  | modCAS mop exp newPtr resp =>
    rw [ucExecStep, htp]
    by_cases hc : s.rootPtr = exp
    · -- LINEARIZATION POINT 2 (Modifying operation): `CAS(&rootPtr, exp, newPtr)` succeeds.
      simp only [hc, ↓reduceIte]
      obtain ⟨_, hnew_lt, ⟨oldSt, newSt, hold, hnew, happ⟩, hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
      have hcur_eq : oldSt = curSt := by
        have h1 : some oldSt = some curSt := hold.symm.trans (hc ▸ hroot_get)
        exact Option.some.inj h1
      subst hcur_eq
      have hwf' := wellFormed_of_ucProcMatch hpm
      have hseqS := History.isSequential_flatMap_toEvents S_calls
      obtain ⟨hR₁_resp, _, _, heqS', hprecS'⟩ :=
        History.linearize_pending_in_extension (Op := fun _ : Unit => UCOp ReadOp ModOp)
          (Resp := fun _ : Unit => UCResp ReadResp ModResp) (x := ()) (.modResp resp)
          hR_resp hwf' hseqS heqS hprecS hHp hRp_nil
      let S_calls' := S_calls ++ [⟨p, (), .modify mop, .modResp resp⟩]
      have hS'_eq : S_calls'.flatMap OpCall.toEvents =
          S_calls.flatMap OpCall.toEvents ++
            [.inv p () (.modify mop), .resp p () (.modResp resp)] := by
        simp only [S_calls', List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, OpCall.toEvents]
      rw [← hS'_eq] at heqS' hprecS'
      have huc_step : ucStep spec oldSt (.modify mop) = (newSt, .modResp resp) := by
        simp only [ucStep, happ]
      refine ⟨newSt, R ++ [.resp p () (.modResp resp)], S_calls', hnew_lt, hnew,
        evalUC_snoc p (.modify mop) (.modResp resp) heval huc_step, hR₁_resp, ?_, heqS', hprecS'⟩
      intro q
      dsimp only
      by_cases hqp : q = p
      · subst hqp
        rw [Function.update_self]
        refine ⟨?_, cs_p, .modify mop, hHp⟩
        simp only [History.procSubhistory_append, hRp_nil, List.nil_append,
          History.procSubhistory_cons, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil]
      · rw [Function.update_of_ne hqp]
        refine ucProcMatch_congr (fun _ h => h) (fun _ _ => rfl) rfl ?_ (hpm q)
        simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]
    · -- `CAS` fails (`s.rootPtr ≠ exp`): retry from `modRead mop`.
      simp only [hc, ↓reduceIte]
      obtain ⟨_, _, _, hRp_nil, cs_p, hHp⟩ := (htp ▸ hpm p :)
      exact ⟨curSt, R, S_calls, hroot_lt, hroot_get, heval, hR_resp,
        ucProcMatch_update_same hpm ⟨hRp_nil, cs_p, hHp⟩, heqS, hprecS⟩
  | returning resp =>
    -- Response emission: flush `.resp p () resp` from `R` into `s.history`.
    rw [ucExecStep, htp]
    dsimp only
    have hwf' := wellFormed_of_ucProcMatch hpm
    obtain ⟨hRp_eq, cs_p, op_p, hHp⟩ := (htp ▸ hpm p :)
    obtain ⟨hR'_resp, _, _, heq_fl, hprec_fl⟩ :=
      History.flush_resp_from_extension hR_resp hwf' heqS hprecS hRp_eq
    refine ⟨curSt, _, S_calls, hroot_lt, hroot_get, heval, hR'_resp, ?_, heq_fl, hprec_fl⟩
    intro q
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self, UCProcMatch]
      refine ⟨by simp +contextual [History.procSubhistory, List.filter_filter],
        cs_p ++ [⟨q, (), op_p, resp⟩], ?_⟩
      simp only [History.procSubhistory_append, hHp, History.procSubhistory_cons,
        Event.proc_resp, ↓reduceIte, History.procSubhistory_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, OpCall.toEvents,
        List.append_assoc, List.cons_append, List.nil_append]
    · simp only [Function.update_of_ne hqp]
      refine ucProcMatch_congr (fun _ h => h) (fun _ _ => rfl) (by
        simp only [History.procSubhistory_append, History.procSubhistory_cons, Event.proc_resp,
          Ne.symm hqp, ↓reduceIte, History.procSubhistory_nil, List.append_nil]) ?_ (hpm q)
      simp only [History.procSubhistory, List.filter_filter]
      exact List.filter_congr fun e _ => by by_cases h : e.proc = q <;> simp [h, hqp]

private theorem ucInv_of_reachable {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {s : PersistentUCState P State ReadOp ModOp ReadResp ModResp}
    (hs : (persistentUCSystem P spec).Reachable s) :
    UCInv spec s := by
  refine ProgressSystem.Reachable.induction (ucInv_init P spec) ?_ hs
  intro s₁ lbl s₂ _ htr hinv
  cases lbl with
  | invoke p => exact ucInv_invoke hinv htr
  | exec p done =>
    dsimp only [persistentUCSystem] at htr
    exact (Prod.mk.inj htr.2).1 ▸ ucInv_exec hinv htr.1

end LinearizabilityProof

/-- **Linearizability of the persistent universal construction** (`main.tex:268, 271`): for every
reachable configuration `s` of `persistentUCSystem P spec`, the concurrent history `s.history` is
linearizable with respect to `ucSeqSpec spec`. -/
theorem persistentUC_isLinearizable {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    {spec : PersistentSpec State ReadOp ModOp ReadResp ModResp}
    {s : PersistentUCState P State ReadOp ModOp ReadResp ModResp}
    (hs : (persistentUCSystem P spec).Reachable s) :
    IsLinearizable (fun _ : Unit => ucSeqSpec spec) s.history := by
  obtain ⟨curSt, R, S_calls, _, _, heval, hR_resp, hpm, heqS, hprecS⟩ :=
    ucInv_of_reachable hs
  refine ⟨s.history ++ R, ⟨R, hR_resp, rfl, wellFormed_of_ucProcMatch hpm⟩,
    S_calls.flatMap OpCall.toEvents, History.isSequential_flatMap_toEvents S_calls, ?_,
    heqS, hprecS⟩
  rintro ⟨⟩
  rw [History.objSubhistory_eq_self_of_forall_obj fun _ _ => rfl]
  simpa only [ucSeqSpec, SeqSpec.mem_ofMachine_allowed] using evalUC_mem_allowed heval

/-! ### Sharpness: not wait-free for modifying operations under contention -/

section NotWaitFree

private def starveRound {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) (p q : P) (mop : ModOp)
    (s : PersistentUCState P State ReadOp ModOp ReadResp ModResp) :
    ℕ → PersistentUCState P State ReadOp ModOp ReadResp ModResp :=
  let s1 := (ucExecStep spec s p).1
  let s2 :=
    { s1 with
      threads := Function.update s1.threads q (.modRead mop)
      history := s1.history ++ [Event.inv q () (.modify mop)] }
  let s3 := (ucExecStep spec s2 q).1
  let s4 := (ucExecStep spec s3 q).1
  let s5 := (ucExecStep spec s4 q).1
  let s6 := (ucExecStep spec s5 q).1
  let s7 := (ucExecStep spec s6 p).1
  let s8 := (ucExecStep spec s7 p).1
  fun
    | 0 => s
    | 1 => s1
    | 2 => s2
    | 3 => s3
    | 4 => s4
    | 5 => s5
    | 6 => s6
    | 7 => s7
    | _ => s8

private def starveBase {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) (p q : P) (mop : ModOp) :
    ℕ → PersistentUCState P State ReadOp ModOp ReadResp ModResp
  | 0 =>
    { ucInit P spec with
      threads := Function.update (fun _ => .idle) p (.modRead mop)
      history := [Event.inv p () (.modify mop)] }
  | m + 1 => starveRound spec p q mop (starveBase spec p q mop m) 8

private def starveCycle {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) (p q : P) (mop : ModOp)
    (k : ℕ) : PersistentUCState P State ReadOp ModOp ReadResp ModResp :=
  starveRound spec p q mop (starveBase spec p q mop (k / 8)) (k % 8)

private def starveLabel {P : Type u} (p q : P) (k : ℕ) : StepLabel P :=
  match k % 8 with
  | 0 => .exec p false
  | 1 => .invoke q
  | 2 => .exec q false
  | 3 => .exec q false
  | 4 => .exec q false
  | 5 => .exec q true
  | 6 => .exec p false
  | _ => .exec p false

private theorem starveRound_spec {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) {p q : P} (hpq : p ≠ q)
    (mop : ModOp) {s : PersistentUCState P State ReadOp ModOp ReadResp ModResp}
    (hp : s.threads p = .modRead mop) (hq : s.threads q = .idle)
    (hlt : s.rootPtr < s.versions.length) :
    let st := starveRound spec p q mop s
    (st 8).threads p = .modRead mop ∧
    (st 8).threads q = .idle ∧
    (st 8).rootPtr < (st 8).versions.length ∧
    (persistentUCSystem P spec).lts.Tr (st 0) (.exec p false) (st 1) ∧
    (persistentUCSystem P spec).lts.Tr (st 1) (.invoke q) (st 2) ∧
    (persistentUCSystem P spec).lts.Tr (st 2) (.exec q false) (st 3) ∧
    (persistentUCSystem P spec).lts.Tr (st 3) (.exec q false) (st 4) ∧
    (persistentUCSystem P spec).lts.Tr (st 4) (.exec q false) (st 5) ∧
    (persistentUCSystem P spec).lts.Tr (st 5) (.exec q true) (st 6) ∧
    (persistentUCSystem P spec).lts.Tr (st 6) (.exec p false) (st 7) ∧
    (persistentUCSystem P spec).lts.Tr (st 7) (.exec p false) (st 8) := by
  have hqp : q ≠ p := hpq.symm
  have h01 : ucExecStep spec s p =
      ({ s with threads := Function.update s.threads p (.modApply mop s.rootPtr) }, false) := by
    simp only [ucExecStep, hp]
  set s1 := (ucExecStep spec s p).1
  have hs1_eq : s1 = { s with threads := Function.update s.threads p (.modApply mop s.rootPtr) } :=
    congrArg Prod.fst h01
  have hs1_q : s1.threads q = .idle := by rw [hs1_eq]; simp only [Function.update_of_ne hqp, hq]
  set s2 : PersistentUCState P State ReadOp ModOp ReadResp ModResp :=
    { s1 with
      threads := Function.update s1.threads q (.modRead mop)
      history := s1.history ++ [Event.inv q () (.modify mop)] }
  have hs2_q : s2.threads q = .modRead mop := by simp only [s2, Function.update_self]
  have hs2_root : s2.rootPtr = s.rootPtr := by simp only [s2, hs1_eq]
  have hs2_ver : s2.versions = s.versions := by simp only [s2, hs1_eq]
  have h23 : ucExecStep spec s2 q =
      ({ s2 with threads := Function.update s2.threads q (.modApply mop s2.rootPtr) }, false) := by
    simp only [ucExecStep, hs2_q]
  set s3 := (ucExecStep spec s2 q).1
  have hs3_eq : s3 =
      { s2 with threads := Function.update s2.threads q (.modApply mop s2.rootPtr) } :=
    congrArg Prod.fst h23
  have hs3_q : s3.threads q = .modApply mop s2.rootPtr := by
    rw [hs3_eq]; simp only [Function.update_self]
  let resQ := spec.applyMod ((s3.versions[s2.rootPtr]?).getD spec.init) mop
  have h34 : ucExecStep spec s3 q =
      ({ s3 with
          versions := s3.versions ++ [resQ.1]
          threads := Function.update s3.threads q
            (.modCAS mop s2.rootPtr s3.versions.length resQ.2) },
        false) := by
    simp only [ucExecStep, hs3_q, resQ]
  set s4 := (ucExecStep spec s3 q).1
  have hs4_eq : s4 = { s3 with
      versions := s3.versions ++ [resQ.1]
      threads := Function.update s3.threads q
        (.modCAS mop s2.rootPtr s3.versions.length resQ.2) } :=
    congrArg Prod.fst h34
  have hs4_q : s4.threads q = .modCAS mop s2.rootPtr s3.versions.length resQ.2 := by
    rw [hs4_eq]; simp only [Function.update_self]
  have hs4_root : s4.rootPtr = s2.rootPtr := by rw [hs4_eq, hs3_eq]
  have h45 : ucExecStep spec s4 q =
      ({ s4 with
          rootPtr := s3.versions.length
          threads := Function.update s4.threads q (.returning (.modResp resQ.2)) }, false) := by
    simp only [ucExecStep, hs4_q, hs4_root, ↓reduceIte]
  set s5 := (ucExecStep spec s4 q).1
  have hs5_eq : s5 = { s4 with
      rootPtr := s3.versions.length
      threads := Function.update s4.threads q (.returning (.modResp resQ.2)) } :=
    congrArg Prod.fst h45
  have hs5_q : s5.threads q = .returning (.modResp resQ.2) := by
    rw [hs5_eq]; simp only [Function.update_self]
  have h56 : ucExecStep spec s5 q =
      ({ s5 with
          threads := Function.update s5.threads q .idle
          history := s5.history ++ [Event.resp q () (.modResp resQ.2)] }, true) := by
    simp only [ucExecStep, hs5_q]
  set s6 := (ucExecStep spec s5 q).1
  have hs6_eq : s6 = { s5 with
      threads := Function.update s5.threads q .idle
      history := s5.history ++ [Event.resp q () (.modResp resQ.2)] } :=
    congrArg Prod.fst h56
  have hs6_p : s6.threads p = .modApply mop s.rootPtr := by
    rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq]
    simp only [s2, hs1_eq, Function.update_of_ne hpq, Function.update_self]
  have hs6_q : s6.threads q = .idle := by rw [hs6_eq]; simp only [Function.update_self]
  have hs6_root : s6.rootPtr = s.versions.length := by rw [hs6_eq, hs5_eq, hs3_eq, hs2_ver]
  have hs6_len : s6.versions.length = s.versions.length + 1 := by
    rw [hs6_eq, hs5_eq, hs4_eq, hs3_eq, hs2_ver, List.length_append, List.length_singleton]
  let resP := spec.applyMod ((s6.versions[s.rootPtr]?).getD spec.init) mop
  have h67 : ucExecStep spec s6 p =
      ({ s6 with
          versions := s6.versions ++ [resP.1]
          threads := Function.update s6.threads p
            (.modCAS mop s.rootPtr s6.versions.length resP.2) },
        false) := by
    simp only [ucExecStep, hs6_p, resP]
  set s7 := (ucExecStep spec s6 p).1
  have hs7_eq : s7 = { s6 with
      versions := s6.versions ++ [resP.1]
      threads := Function.update s6.threads p (.modCAS mop s.rootPtr s6.versions.length resP.2) } :=
    congrArg Prod.fst h67
  have hs7_p : s7.threads p = .modCAS mop s.rootPtr s6.versions.length resP.2 := by
    rw [hs7_eq]; simp only [Function.update_self]
  have hs7_root_ne : s7.rootPtr ≠ s.rootPtr := by rw [hs7_eq, hs6_root]; omega
  have h78 : ucExecStep spec s7 p =
      ({ s7 with threads := Function.update s7.threads p (.modRead mop) }, false) := by
    simp only [ucExecStep, hs7_p, hs7_root_ne, ↓reduceIte]
  set s8 := (ucExecStep spec s7 p).1
  have hs8_eq : s8 = { s7 with threads := Function.update s7.threads p (.modRead mop) } :=
    congrArg Prod.fst h78
  have hst0 : starveRound spec p q mop s 0 = s := rfl
  have hst1 : starveRound spec p q mop s 1 = s1 := rfl
  have hst2 : starveRound spec p q mop s 2 = s2 := rfl
  have hst3 : starveRound spec p q mop s 3 = s3 := rfl
  have hst4 : starveRound spec p q mop s 4 = s4 := rfl
  have hst5 : starveRound spec p q mop s 5 = s5 := rfl
  have hst6 : starveRound spec p q mop s 6 = s6 := rfl
  have hst7 : starveRound spec p q mop s 7 = s7 := rfl
  have hst8 : starveRound spec p q mop s 8 = s8 := rfl
  dsimp only [ProgressSystem.lts, persistentUCSystem, ucInvoke]
  rw [hst0, hst1, hst2, hst3, hst4, hst5, hst6, hst7, hst8]
  refine ⟨?_, ?_, ?_,
    ⟨by rw [hp]; exact nofun, Prod.ext rfl (by rw [h01])⟩,
    ⟨hs1_q, Or.inr ⟨mop, rfl⟩⟩,
    ⟨by rw [hs2_q]; exact nofun, Prod.ext rfl (by rw [h23])⟩,
    ⟨by rw [hs3_q]; exact nofun, Prod.ext rfl (by rw [h34])⟩,
    ⟨by rw [hs4_q]; exact nofun, Prod.ext rfl (by rw [h45])⟩,
    ⟨by rw [hs5_q]; exact nofun, Prod.ext rfl (by rw [h56])⟩,
    ⟨by rw [hs6_p]; exact nofun, Prod.ext rfl (by rw [h67])⟩,
    ⟨by rw [hs7_p]; exact nofun, Prod.ext rfl (by rw [h78])⟩⟩
  · rw [hs8_eq]; simp only [Function.update_self]
  · rw [hs8_eq]; simp only [Function.update_of_ne hqp, hs7_eq, hs6_q]
  · rw [hs8_eq, hs7_eq, hs6_root, List.length_append, List.length_singleton, hs6_len]
    omega

private theorem starveBase_props {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) {p q : P} (hpq : p ≠ q)
    (mop : ModOp) (m : ℕ) :
    (starveBase spec p q mop m).threads p = .modRead mop ∧
    (starveBase spec p q mop m).threads q = .idle ∧
    (starveBase spec p q mop m).rootPtr < (starveBase spec p q mop m).versions.length := by
  induction m with
  | zero =>
    refine ⟨by simp [starveBase], by simp [starveBase, hpq.symm], Nat.zero_lt_one⟩
  | succ m ih =>
    have h := starveRound_spec spec hpq mop ih.1 ih.2.1 ih.2.2
    exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem starveCycle_valid {P State ReadOp ModOp ReadResp ModResp : Type u} [DecidableEq P]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) {p q : P} (hpq : p ≠ q)
    (mop : ModOp) (k : ℕ) :
    (persistentUCSystem P spec).lts.Tr
      (starveCycle spec p q mop k) (starveLabel p q k) (starveCycle spec p q mop (k + 1)) := by
  have hb := starveBase_props spec hpq mop (k / 8)
  have h := starveRound_spec spec hpq mop hb.1 hb.2.1 hb.2.2
  have hmod : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
      k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases hmod with hr | hr | hr | hr | hr | hr | hr | hr
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 1 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 2 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 3 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 4 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 5 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.2.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 6 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.2.2.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 := by omega
    have hmod1 : (k + 1) % 8 = 7 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1] using h.2.2.2.2.2.2.2.2.2.1
  · have hdiv : (k + 1) / 8 = k / 8 + 1 := by omega
    have hmod1 : (k + 1) % 8 = 0 := by omega
    simpa only [starveCycle, starveLabel, hr, hdiv, hmod1, starveBase, starveRound] using
      h.2.2.2.2.2.2.2.2.2.2

end NotWaitFree

/-- **Sharpness (lock-free, not wait-free)** (`main.tex:288-289`): when at least two processes
exist (`[Nontrivial P]`) and at least one modifying operation exists (`[Nonempty ModOp]`),
`persistentUCSystem P spec` is not wait-free because a modifying process can suffer unbounded
`CAS` retries while another process repeatedly succeeds. -/
theorem persistentUC_not_isWaitFree (P : Type u) {State ReadOp ModOp ReadResp ModResp : Type u}
    [DecidableEq P] [Nontrivial P] [Nonempty ModOp]
    (spec : PersistentSpec State ReadOp ModOp ReadResp ModResp) :
    ¬ (persistentUCSystem P spec).IsWaitFree := by
  intro hwf
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  obtain ⟨mop⟩ := ‹Nonempty ModOp›
  have hreach0 : (persistentUCSystem P spec).Reachable (starveCycle spec p q mop 0) :=
    (ProgressSystem.Reachable.init _).step (lbl := .invoke p) ⟨rfl, Or.inr ⟨mop, rfl⟩⟩
  let exec : (persistentUCSystem P spec).InfiniteExec :=
    { states := starveCycle spec p q mop
      labels := starveLabel p q
      reachable_zero := hreach0
      valid := starveCycle_valid spec hpq mop }
  have hact0 : (persistentUCSystem P spec).Active (exec.states 0) p := by
    simp only [exec, persistentUCSystem, starveCycle, Nat.zero_div, Nat.zero_mod, starveRound,
      starveBase, Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true]
  have hinfp : ∀ M ≥ 0, ∃ n ≥ M, (exec.labels n).isExec = true ∧ (exec.labels n).proc = p := by
    intro M _
    refine ⟨8 * M, by omega, ?_, ?_⟩
    · simp only [exec, starveLabel, Nat.mul_mod_right, StepLabel.isExec_exec]
    · simp only [exec, starveLabel, Nat.mul_mod_right, StepLabel.proc_exec]
  obtain ⟨n, -, hcomp⟩ := hwf exec p 0 hact0 hinfp
  dsimp only [exec, starveLabel] at hcomp
  split at hcomp <;>
    simp_all only [reduceCtorEq, StepLabel.exec.injEq, and_true, Bool.false_eq_true]
  exact hpq hcomp.symm

/-! ### Concrete Section 2 contention example (`main.tex:289`) -/

/-- Modifying operations on a persistent finite integer set (`main.tex:289`). -/
inductive IntSetModOp where
  /-- Insert an integer key into the set. -/
  | insert (k : ℤ)
  /-- Remove an integer key from the set. -/
  | remove (k : ℤ)
  deriving @[expose] DecidableEq

/-- Persistent finite integer set specification (`main.tex:289`). -/
@[expose]
def intSetPersistentSpec : PersistentSpec (Finset ℤ) ℤ IntSetModOp Bool Unit where
  init := {5}
  evalRead s k := decide (k ∈ s)
  applyMod s
    | .insert k => (insert k s, ())
    | .remove k => (s.erase k, ())

/-- Concrete 2-process contention witness from `main.tex:289`: process `false` (`P`) invokes
`insert(2)` and process `true` (`Q`) invokes `remove(5)`; both read root pointer `0` and construct
new versions (`{2, 5}` and `{}`), `P` succeeds in `CAS(&Root_Ptr, 0, 1)`, and `Q` fails
`CAS(&Root_Ptr, 0, 2)` and retries from `.modRead (.remove 5)`. -/
theorem setContention_example_reachable :
    ∃ s : PersistentUCState Bool (Finset ℤ) ℤ IntSetModOp Bool Unit,
      (persistentUCSystem Bool intSetPersistentSpec).Reachable s ∧
      s.rootPtr = 1 ∧
      s.versions[1]? = some ({2, 5} : Finset ℤ) ∧
      s.threads false = .returning (.modResp ()) ∧
      s.threads true = .modRead (.remove 5) := by
  let sys := persistentUCSystem Bool intSetPersistentSpec
  let s0 : PersistentUCState Bool (Finset ℤ) ℤ IntSetModOp Bool Unit :=
    ucInit Bool intSetPersistentSpec
  have h0 : sys.Reachable s0 := ProgressSystem.Reachable.init sys
  -- 1. P (`false`) invokes `insert(2)`.
  let s1 : PersistentUCState Bool (Finset ℤ) ℤ IntSetModOp Bool Unit := { s0 with
    threads := Function.update s0.threads false (.modRead (.insert 2))
    history := s0.history ++ [Event.inv false () (UCOp.modify (IntSetModOp.insert 2))] }
  have h1 : sys.Reachable s1 := h0.step (lbl := .invoke false) ⟨rfl, Or.inr ⟨.insert 2, rfl⟩⟩
  -- 2. Q (`true`) invokes `remove(5)`.
  let s2 : PersistentUCState Bool (Finset ℤ) ℤ IntSetModOp Bool Unit := { s1 with
    threads := Function.update s1.threads true (.modRead (.remove 5))
    history := s1.history ++ [Event.inv true () (UCOp.modify (IntSetModOp.remove 5))] }
  have h2 : sys.Reachable s2 :=
    h1.step (lbl := .invoke true) ⟨by simp [s1, s0, ucInit], Or.inr ⟨.remove 5, rfl⟩⟩
  -- 3. P reads `rootPtr = 0`; Q reads `rootPtr = 0`.
  let s3 := (ucExecStep intSetPersistentSpec s2 false).1
  have h3 : sys.Reachable s3 :=
    h2.step (lbl := .exec false false) ⟨by simp [sys, persistentUCSystem, s2, s1], rfl⟩
  let s4 := (ucExecStep intSetPersistentSpec s3 true).1
  have h4 : sys.Reachable s4 :=
    h3.step (lbl := .exec true false)
      ⟨by simp [sys, persistentUCSystem, s3, s2, s1, ucExecStep], rfl⟩
  -- 4. P builds version 1 (`{2, 5}`); Q builds version 2 (`{}`).
  let s5 := (ucExecStep intSetPersistentSpec s4 false).1
  have h5 : sys.Reachable s5 :=
    h4.step (lbl := .exec false false)
      ⟨by simp [sys, persistentUCSystem, s4, s3, s2, s1, ucExecStep], rfl⟩
  let s6 := (ucExecStep intSetPersistentSpec s5 true).1
  have h6 : sys.Reachable s6 :=
    h5.step (lbl := .exec true false)
      ⟨by simp [sys, persistentUCSystem, s5, s4, s3, s2, s1, ucExecStep], rfl⟩
  -- 5. P executes `CAS(0 → 1)` and succeeds.
  let s7 := (ucExecStep intSetPersistentSpec s6 false).1
  have h7 : sys.Reachable s7 :=
    h6.step (lbl := .exec false false)
      ⟨by simp [sys, persistentUCSystem, s6, s5, s4, s3, s2, s1, ucExecStep], rfl⟩
  -- 6. Q executes `CAS(0 → 2)`, fails (`rootPtr = 1 ≠ 0`), and retries from `modRead`.
  let s8 := (ucExecStep intSetPersistentSpec s7 true).1
  have h8 : sys.Reachable s8 :=
    h7.step (lbl := .exec true false)
      ⟨by simp [sys, persistentUCSystem, s7, s6, s5, s4, s3, s2, s1, ucExecStep], rfl⟩
  refine ⟨s8, h8, ?_, ?_, ?_, ?_⟩ <;>
    simp [s8, s7, s6, s5, s4, s3, s2, s1, s0, ucInit, ucExecStep, intSetPersistentSpec]

/-- Non-vacuity witness showing `persistentUC_isLockFree` and `persistentUC_isLinearizable`
jointly apply to the concrete persistent integer set with 2 processes (`Bool`). -/
theorem persistentUC_nonvacuity :
    (persistentUCSystem Bool intSetPersistentSpec).IsLockFree ∧
      ∃ s, (persistentUCSystem Bool intSetPersistentSpec).Reachable s ∧
        s.history ≠ [] ∧
        IsLinearizable (fun _ : Unit => ucSeqSpec intSetPersistentSpec) s.history := by
  obtain ⟨s, hs, _, _, _, hq⟩ := setContention_example_reachable
  refine ⟨persistentUC_isLockFree Bool intSetPersistentSpec, s, hs, ?_,
    persistentUC_isLinearizable hs⟩
  intro hnil
  have hinv := ucInv_of_reachable hs
  obtain ⟨_, _, _, _, _, _, _, hpm, _, _⟩ := hinv
  have hp := hq ▸ hpm true
  obtain ⟨_, cs, hHp⟩ := hp
  simp only [hnil, History.procSubhistory_nil] at hHp
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hHp.symm

end Papers.arxiv_2212_00521
