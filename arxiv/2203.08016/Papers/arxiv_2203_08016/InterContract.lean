module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eske Hoy Nielsen, Danil Annenkov, Bas
   Spitters, "Formalising Decentralised Exchanges in Coq", arXiv:2203.08016,
   https://arxiv.org/abs/2203.08016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08016.ExecutionModel

import Mathlib.Data.List.Perm.Basic

/-!
# Single-Contract Induction and Inter-Contract Communication

Formalization of the proof methodology from Section 4.2 (`subsec:proof-technique`) of Nielsen,
Annenkov, and Spitters, *Formalising Decentralised Exchanges in Coq* (`arXiv:2203.08016`).

## Main definitions

- `Papers.arxiv_2203_08016.ReachableInvariants`: Structural invariants maintained by every
  reachable `ChainState` (contract address typing, zero undeployed balances, sender deployment,
  and empty pre-deployment histories).
- `Papers.arxiv_2203_08016.TxMatchesActionBody`: Correspondence between a queued `ActionBody`
  and the executed `Tx` recorded when it fires.
- `Papers.arxiv_2203_08016.Tx.deserializeCall`: Typed deserialization of an executed call
  transaction into `ContractCallInfo`.

## Main results

- `Papers.arxiv_2203_08016.contract_induction`: Single-contract trace induction principle
  automatically handling both external calls and self-calls.
- `Papers.arxiv_2203_08016.incoming_eq_outgoing` (Theorem 1, `theorem:tx-eq-calls`,
  `main.tex:612–616`): For any reachable blockchain state with contract `B` deployed, the
  incoming calls from `A` to `B` match the outgoing calls from `A` to `B` 1-to-1 (both as
  ordered lists and as sets in `incoming_eq_outgoing_set`).
- `Papers.arxiv_2203_08016.inter_contract_composition`: Modular two-contract composition
  combining single-contract invariants `R` and `Q` via Theorem 1.
-/

public section

namespace Papers.arxiv_2203_08016

/-! ### Reverse Induction and Fundamental Reachability Invariants -/

/-- Reverse (right-extending) induction principle on `ChainTrace`. -/
theorem chainTrace_rev_ind {P : ∀ (μs : List ChainStepLabel) (s : ChainState),
    ChainTrace emptyState μs s → Prop}
    (hNil : P [] emptyState Cslib.LTS.MTr.refl)
    (hStep : ∀ {μs : List ChainStepLabel} {s₁ s₂ : ChainState} {μ : ChainStepLabel}
      (htr : ChainTrace emptyState μs s₁) (hstep : ChainStep s₁ μ s₂),
      P μs s₁ htr → P (μs ++ [μ]) s₂ (htr.stepR _ hstep)) :
    ∀ {μs : List ChainStepLabel} {s : ChainState} (htr : ChainTrace emptyState μs s),
      P μs s htr := by
  intro μs
  refine List.reverseRecOn (motive := fun l ↦
    ∀ {s : ChainState} (htr : ChainTrace emptyState l s), P l s htr) μs ?_ ?_
  · intro s htr
    cases htr
    exact hNil
  · intro l μ ih s htr
    obtain ⟨s₁, htr₁, htr₂⟩ := Cslib.LTS.MTr.split htr
    have hstep : ChainStep s₁ μ s := Cslib.LTS.MTr.single_invert _ _ _ _ htr₂
    exact hStep htr₁ hstep (ih htr₁)

/-- Core structural invariants maintained by every reachable `ChainState`. -/
structure ReachableInvariants (μs : List ChainStepLabel) (bstate : ChainState) : Prop where
  /-- Every deployed contract address satisfies `isContract = true`. -/
  deployed_isContract : ∀ a wc, bstate.contracts a = some wc → a.isContract = true
  /-- Every deployed contract has a serialized state stored. -/
  deployed_hasState : ∀ a wc, bstate.contracts a = some wc → (bstate.contractStates a).isSome
  /-- Every undeployed contract address has zero native currency balance. -/
  undeployed_bal_zero : ∀ a, a.isContract = true → bstate.contracts a = none →
    bstate.accountBalance a = 0
  /-- Every queued action sent from a contract address comes from an already-deployed contract. -/
  queue_sender_deployed : ∀ act ∈ bstate.chainStateQueue,
    act.actFrom.isContract = true → (bstate.contracts act.actFrom).isSome
  /-- Every undeployed contract address has no recorded deployment info yet. -/
  undeployed_no_depinfo : ∀ a, bstate.contracts a = none → deploymentInfoRaw μs a = none
  /-- Every undeployed contract address has no recorded outgoing transactions yet. -/
  undeployed_no_outTxs : ∀ a, a.isContract = true → bstate.contracts a = none →
    outgoingTxs μs a = []
  /-- Every undeployed contract address has no recorded incoming calls yet. -/
  undeployed_no_incCalls : ∀ a, bstate.contracts a = none → incomingRawCalls μs a = []

private theorem incomingCalls_eq_nil_of_raw_eq_nil {Msg : Type} [Serializable Msg]
    {μs : List ChainStepLabel} {caddr : Address} (h : incomingRawCalls μs caddr = []) :
    incomingCalls Msg μs caddr = [] := by
  induction μs with
  | nil => rfl
  | cons μ rest ih =>
    cases μ with
    | call o f t a m =>
      by_cases hEq : t = caddr
      · simp [hEq] at h
      · simp only [incomingRawCalls_cons_call, hEq, ↓reduceIte] at h
        simp only [incomingCalls_cons_call, hEq, ↓reduceIte]
        exact ih h
    | block _ _ => exact ih h
    | transfer _ _ _ _ => exact ih h
    | deploy _ _ _ _ _ _ => exact ih h
    | permute _ => exact ih h

/-- Every reachable blockchain state satisfies `ReachableInvariants`. -/
theorem reachable_invariants {μs : List ChainStepLabel} {bstate : ChainState}
    (htr : ChainTrace emptyState μs bstate) : ReachableInvariants μs bstate := by
  refine chainTrace_rev_ind (P := fun μs s _ ↦ ReachableInvariants μs s) ?_ ?_ htr
  · exact
      { deployed_isContract := fun _ _ h ↦ by simp at h
        deployed_hasState := fun _ _ h ↦ by simp at h
        undeployed_bal_zero := fun _ _ _ ↦ rfl
        queue_sender_deployed := fun _ h _ ↦ by simp at h
        undeployed_no_depinfo := fun _ _ ↦ rfl
        undeployed_no_outTxs := fun _ _ _ ↦ rfl
        undeployed_no_incCalls := fun _ _ ↦ rfl }
  · intro μs s₁ s₂ μ _ hstep ih
    cases hstep with
    | stepBlock hQueue hHeight hSlot hFinLe hFinLt hCreator hUserActs =>
      rename_i header acts
      refine
        { deployed_isContract := ih.deployed_isContract
          deployed_hasState := ih.deployed_hasState
          undeployed_bal_zero := fun a ha hnone ↦ by
            dsimp only at hnone ⊢
            have hne : a ≠ header.blockCreator := by
              intro heq; subst heq; simp [hCreator] at ha
            simp [hne, ih.undeployed_bal_zero a ha hnone]
          queue_sender_deployed := fun act hmem hcon ↦ by
            have := (hUserActs act hmem).1
            simp [this] at hcon
          undeployed_no_depinfo := fun a hnone ↦ by
            rw [deploymentInfoRaw_append_of_none (ih.undeployed_no_depinfo a hnone)]
            rfl
          undeployed_no_outTxs := fun a ha hnone ↦ by
            rw [outgoingTxs_append, ih.undeployed_no_outTxs a ha hnone]
            rfl
          undeployed_no_incCalls := fun a hnone ↦ by
            rw [incomingRawCalls_append, ih.undeployed_no_incCalls a hnone]
            rfl }
    | stepTransfer hQueue hBody hNotContract hNoContract hBal =>
      rename_i act rest toAddr amt
      refine
        { deployed_isContract := ih.deployed_isContract
          deployed_hasState := ih.deployed_hasState
          undeployed_bal_zero := fun a ha hnone ↦ by
            dsimp only at hnone ⊢
            have hneDst : a ≠ toAddr := by
              intro heq; subst heq; simp [hNotContract] at ha
            have hneSrc : a ≠ act.actFrom := by
              intro heq; subst heq
              have hdep := ih.queue_sender_deployed act (by simp [hQueue]) ha
              rw [hnone] at hdep; simp at hdep
            rw [transferBalance_other _ hneSrc hneDst]
            exact ih.undeployed_bal_zero a ha hnone
          queue_sender_deployed := fun a hmem hcon ↦
            ih.queue_sender_deployed a (by simp [hQueue, hmem]) hcon
          undeployed_no_depinfo := fun a hnone ↦ by
            rw [deploymentInfoRaw_append_of_none (ih.undeployed_no_depinfo a hnone)]
            rfl
          undeployed_no_outTxs := fun a ha hnone ↦ by
            dsimp only at hnone
            have hneSrc : act.actFrom ≠ a := by
              intro heq; subst heq
              have hdep := ih.queue_sender_deployed act (by simp [hQueue]) ha
              rw [hnone] at hdep; simp at hdep
            rw [outgoingTxs_append, ih.undeployed_no_outTxs a ha hnone]
            simp [hneSrc]
          undeployed_no_incCalls := fun a hnone ↦ by
            rw [incomingRawCalls_append, ih.undeployed_no_incCalls a hnone]
            rfl }
    | stepCall hQueue hTarget hBal hContract hState hRecv =>
      rename_i act rest toAddr amt msgSvOpt wc stSv newStSv newBodies
      refine
        { deployed_isContract := ih.deployed_isContract
          deployed_hasState := fun a wc' hwc ↦ by
            dsimp only at hwc ⊢
            by_cases hEq : a = toAddr
            · subst hEq; simp [Function.update]
            · rw [Function.update_of_ne hEq]
              exact ih.deployed_hasState a wc' hwc
          undeployed_bal_zero := fun a ha hnone ↦ by
            dsimp only at hnone ⊢
            have hneDst : a ≠ toAddr := by
              intro heq; subst heq; simp [hContract] at hnone
            have hneSrc : a ≠ act.actFrom := by
              intro heq; subst heq
              have hdep := ih.queue_sender_deployed act (by simp [hQueue]) ha
              rw [hnone] at hdep; simp at hdep
            rw [transferBalance_other _ hneSrc hneDst]
            exact ih.undeployed_bal_zero a ha hnone
          queue_sender_deployed := fun a hmem hcon ↦ by
            simp only [List.mem_append, List.mem_map] at hmem
            rcases hmem with ⟨b, _, rfl⟩ | hrest
            · simp [hContract]
            · exact ih.queue_sender_deployed a (by simp [hQueue, hrest]) hcon
          undeployed_no_depinfo := fun a hnone ↦ by
            rw [deploymentInfoRaw_append_of_none (ih.undeployed_no_depinfo a hnone)]
            rfl
          undeployed_no_outTxs := fun a ha hnone ↦ by
            dsimp only at hnone
            have hneSrc : act.actFrom ≠ a := by
              intro heq; subst heq
              have hdep := ih.queue_sender_deployed act (by simp [hQueue]) ha
              rw [hnone] at hdep; simp at hdep
            rw [outgoingTxs_append, ih.undeployed_no_outTxs a ha hnone]
            simp [hneSrc]
          undeployed_no_incCalls := fun a hnone ↦ by
            dsimp only at hnone
            have hneDst : toAddr ≠ a := by
              intro heq; subst heq; simp [hContract] at hnone
            rw [incomingRawCalls_append, ih.undeployed_no_incCalls a hnone]
            simp [hneDst] }
    | stepDeploy hQueue hBody hBal hIsContract hFresh hInit =>
      rename_i act rest amt wc setupSv initStSv toAddr
      refine
        { deployed_isContract := fun a wc' hwc ↦ by
            dsimp only at hwc
            by_cases hEq : a = toAddr
            · subst hEq; exact hIsContract
            · rw [Function.update_of_ne hEq] at hwc
              exact ih.deployed_isContract a wc' hwc
          deployed_hasState := fun a wc' hwc ↦ by
            dsimp only at hwc ⊢
            by_cases hEq : a = toAddr
            · subst hEq; simp [Function.update]
            · rw [Function.update_of_ne hEq] at hwc ⊢
              exact ih.deployed_hasState a wc' hwc
          undeployed_bal_zero := fun a ha hnone ↦ by
            dsimp only at hnone ⊢
            have hneDst : a ≠ toAddr := by
              intro heq; subst heq; simp [Function.update] at hnone
            rw [Function.update_of_ne hneDst] at hnone
            have hneSrc : a ≠ act.actFrom := by
              intro heq; subst heq
              have hdep := ih.queue_sender_deployed act (by simp [hQueue]) ha
              rw [hnone] at hdep; simp at hdep
            rw [transferBalance_other _ hneSrc hneDst]
            exact ih.undeployed_bal_zero a ha hnone
          queue_sender_deployed := fun a hmem hcon ↦ by
            dsimp only
            by_cases hEq : a.actFrom = toAddr
            · rw [hEq, Function.update_self]; simp
            · rw [Function.update_of_ne hEq]
              exact ih.queue_sender_deployed a (by simp [hQueue, hmem]) hcon
          undeployed_no_depinfo := fun a hnone ↦ by
            dsimp only at hnone
            have hneDst : a ≠ toAddr := by
              intro heq; subst heq; simp [Function.update] at hnone
            rw [Function.update_of_ne hneDst] at hnone
            rw [deploymentInfoRaw_append_of_none (ih.undeployed_no_depinfo a hnone)]
            simp [hneDst.symm]
          undeployed_no_outTxs := fun a ha hnone ↦ by
            dsimp only at hnone
            have hneDst : a ≠ toAddr := by
              intro heq; subst heq; simp [Function.update] at hnone
            rw [Function.update_of_ne hneDst] at hnone
            have hneSrc : act.actFrom ≠ a := by
              intro heq; subst heq
              have hdep := ih.queue_sender_deployed act (by simp [hQueue]) ha
              rw [hnone] at hdep; simp at hdep
            rw [outgoingTxs_append, ih.undeployed_no_outTxs a ha hnone]
            simp [hneSrc]
          undeployed_no_incCalls := fun a hnone ↦ by
            dsimp only at hnone
            have hneDst : a ≠ toAddr := by
              intro heq; subst heq; simp [Function.update] at hnone
            rw [Function.update_of_ne hneDst] at hnone
            rw [incomingRawCalls_append, ih.undeployed_no_incCalls a hnone]
            rfl }
    | stepPermute hPerm =>
      refine
        { deployed_isContract := ih.deployed_isContract
          deployed_hasState := ih.deployed_hasState
          undeployed_bal_zero := ih.undeployed_bal_zero
          queue_sender_deployed := fun a hmem hcon ↦
            ih.queue_sender_deployed a (hPerm.symm.subset hmem) hcon
          undeployed_no_depinfo := fun a hnone ↦ by
            rw [deploymentInfoRaw_append_of_none (ih.undeployed_no_depinfo a hnone)]
            rfl
          undeployed_no_outTxs := fun a ha hnone ↦ by
            rw [outgoingTxs_append, ih.undeployed_no_outTxs a ha hnone]
            rfl
          undeployed_no_incCalls := fun a hnone ↦ by
            rw [incomingRawCalls_append, ih.undeployed_no_incCalls a hnone]
            rfl }

/-- Undeployed contract addresses always have zero balance on reachable states. -/
theorem undeployed_contract_balance_zero {μs : List ChainStepLabel} {bstate : ChainState}
    (htr : ChainTrace emptyState μs bstate) {a : Address}
    (ha : a.isContract = true) (hnone : bstate.contracts a = none) :
    bstate.accountBalance a = 0 :=
  (reachable_invariants htr).undeployed_bal_zero a ha hnone

/-- Deployed contracts are never removed or replaced by a single `ChainStep`. -/
theorem contracts_monotone_step {s₁ s₂ : ChainState} {μ : ChainStepLabel}
    (hstep : ChainStep s₁ μ s₂) {a : Address} {wc : WeakContract}
    (h : s₁.contracts a = some wc) : s₂.contracts a = some wc := by
  cases hstep with
  | stepBlock => exact h
  | stepTransfer => exact h
  | stepCall => exact h
  | stepDeploy hQueue hBody hBal hIsContract hFresh hInit =>
    rename_i act rest amt wc' setupSv initStSv toAddr
    have hne : a ≠ toAddr := by
      intro heq; subst heq; simp [hFresh] at h
    dsimp only
    rw [Function.update_of_ne hne]
    exact h
  | stepPermute => exact h

/-- An undeployed contract address has no pending outgoing actions in `chainStateQueue`. -/
theorem undeployed_no_outgoingActs {μs : List ChainStepLabel} {bstate : ChainState}
    (htr : ChainTrace emptyState μs bstate) {a : Address}
    (ha : a.isContract = true) (hnone : bstate.contracts a = none) :
    outgoingActs bstate a = [] := by
  have hinv := reachable_invariants htr
  rw [outgoingActs_eq_filter_map]
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro act hmem
  simp only [beq_iff_eq]
  intro heq
  have hdep := hinv.queue_sender_deployed act hmem (heq ▸ ha)
  rw [heq, hnone] at hdep
  simp at hdep

/-! ### Helper Lemmas on `outgoingActs` -/

private theorem outgoingActs_cons_eq (bstate : ChainState) (act : Action) (rest : List Action)
    (caddr : Address) (hQueue : bstate.chainStateQueue = act :: rest) (heq : act.actFrom = caddr) :
    outgoingActs bstate caddr =
      act.actBody :: (rest.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody := by
  rw [outgoingActs_eq_filter_map, hQueue]
  simp [heq]

private theorem outgoingActs_cons_ne (bstate : ChainState) (act : Action) (rest : List Action)
    (caddr : Address) (hQueue : bstate.chainStateQueue = act :: rest) (hne : act.actFrom ≠ caddr) :
    outgoingActs bstate caddr =
      (rest.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody := by
  rw [outgoingActs_eq_filter_map, hQueue]
  simp [hne]

private theorem outgoingActs_map_append_eq (origin caddr : Address)
    (newBodies : List ActionBody) (rest : List Action) :
    ((newBodies.map (fun b ↦ Action.mk origin caddr b) ++ rest).filter
      (fun a ↦ a.actFrom == caddr)).map Action.actBody =
      newBodies ++ (rest.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody := by
  rw [List.filter_append, List.map_append]
  congr 1
  induction newBodies with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem outgoingActs_map_append_ne (origin toAddr caddr : Address)
    (hne : toAddr ≠ caddr) (newBodies : List ActionBody) (rest : List Action) :
    ((newBodies.map (fun b ↦ Action.mk origin toAddr b) ++ rest).filter
      (fun a ↦ a.actFrom == caddr)).map Action.actBody =
      (rest.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody := by
  rw [List.filter_append, List.map_append]
  have hnil : (newBodies.map (fun b ↦ Action.mk origin toAddr b)).filter
      (fun a ↦ a.actFrom == caddr) = [] := by
    induction newBodies with
    | nil => rfl
    | cons b bs ih => simp [hne, ih]
  rw [hnil]
  rfl

/-- An outgoing transaction `tx` corresponds to an executed action body `body`. -/
@[expose]
def TxMatchesActionBody (caddr : Address) (tx : Tx) (body : ActionBody) : Prop :=
  tx.txFrom = caddr ∧ tx.txAmount = body.amount ∧
    match body with
    | .transfer toAddr _ => tx.txTo = toAddr ∧ (tx.txBody = .transfer ∨ tx.txBody = .call none)
    | .call toAddr _ sv => tx.txTo = toAddr ∧ tx.txBody = .call (some sv)
    | .deploy _ wc setupSv => tx.txBody = .deploy wc setupSv

private theorem amount_of_toCallTarget {body : ActionBody} {toAddr : Address} {amt : ℕ}
    {msgSvOpt : Option SerializedValue}
    (hTarget : body.toCallTarget? = some (toAddr, amt, msgSvOpt)) :
    body.amount = amt := by
  cases body with
  | transfer t a =>
    simp only [ActionBody.toCallTarget?_transfer, Option.some.injEq, Prod.mk.injEq] at hTarget
    exact hTarget.2.1
  | call t a sv =>
    simp only [ActionBody.toCallTarget?_call, Option.some.injEq, Prod.mk.injEq] at hTarget
    exact hTarget.2.1
  | deploy _ _ _ =>
    simp at hTarget

private theorem txMatches_of_toCallTarget {caddr origin fromAddr toAddr : Address}
    {amt : ℕ} {msgSvOpt : Option SerializedValue} {body : ActionBody}
    (hFrom : fromAddr = caddr)
    (hTarget : body.toCallTarget? = some (toAddr, amt, msgSvOpt)) :
    TxMatchesActionBody caddr ⟨origin, fromAddr, toAddr, amt, .call msgSvOpt⟩ body := by
  refine ⟨hFrom, (amount_of_toCallTarget hTarget).symm, ?_⟩
  cases body with
  | transfer t a =>
    simp only [ActionBody.toCallTarget?_transfer, Option.some.injEq, Prod.mk.injEq] at hTarget
    rcases hTarget with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, Or.inr rfl⟩
  | call t a sv =>
    simp only [ActionBody.toCallTarget?_call, Option.some.injEq, Prod.mk.injEq] at hTarget
    rcases hTarget with ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | deploy _ _ _ =>
    simp at hTarget

/-! ### Single-Contract Induction (`contract_induction`) -/

/-- General single-contract trace induction principle (`contract_induction` in Section 2.2 & 4.2).
Given a typed contract `c`, any predicate `P` preserved by block advancement, deployment (`c.init`),
incoming calls (`c.receive`), execution of head pending outgoing actions, and queue permutations
holds for `c`'s deserialized state and deployment info on every reachable state where `c` is
deployed. Self-calls are handled automatically by composing `hOut` followed by `hReceive`. -/
theorem contract_induction {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State)
    (P : Chain → Address → DeploymentInfo Setup → State → ℕ →
      List ActionBody → List Tx → List (ContractCallInfo Msg) → Prop)
    (hBlock : ∀ {chain chain' : Chain} {caddr : Address} {depinfo : DeploymentInfo Setup}
      {state : State} {bal : ℕ} {outTxs : List Tx} {incCalls : List (ContractCallInfo Msg)},
      P chain caddr depinfo state bal [] outTxs incCalls →
      P chain' caddr depinfo state bal [] outTxs incCalls)
    (hDeploy : ∀ {chain : Chain} {ctx : ContractCallContext} {setup : Setup} {initSt : State},
      ctx.ctxContractBalance = ctx.ctxAmount →
      c.init chain ctx setup = some initSt →
      P chain ctx.ctxContractAddress
        ⟨ctx.ctxOrigin, ctx.ctxFrom, ctx.ctxAmount, setup⟩
        initSt ctx.ctxAmount [] [] [])
    (hReceive : ∀ {chain : Chain} {ctx : ContractCallContext} {depinfo : DeploymentInfo Setup}
      {state newState : State} {bal : ℕ} {msgOpt : Option Msg}
      {outActs newActs : List ActionBody} {outTxs : List Tx}
      {incCalls : List (ContractCallInfo Msg)},
      ctx.ctxContractBalance = bal + ctx.ctxAmount →
      c.receive chain ctx state msgOpt = some (newState, newActs) →
      P chain ctx.ctxContractAddress depinfo state bal outActs outTxs incCalls →
      P chain ctx.ctxContractAddress depinfo newState (bal + ctx.ctxAmount)
        (newActs ++ outActs) outTxs
        (incCalls ++ [⟨ctx.ctxOrigin, ctx.ctxFrom, ctx.ctxAmount, msgOpt⟩]))
    (hOut : ∀ {chain : Chain} {caddr : Address} {depinfo : DeploymentInfo Setup}
      {state : State} {bal : ℕ} {body : ActionBody} {restActs : List ActionBody}
      {outTxs : List Tx} {tx : Tx} {incCalls : List (ContractCallInfo Msg)},
      body.amount ≤ bal →
      TxMatchesActionBody caddr tx body →
      P chain caddr depinfo state bal (body :: restActs) outTxs incCalls →
      P chain caddr depinfo state (bal - body.amount) restActs (outTxs ++ [tx]) incCalls)
    (hPerm : ∀ {chain : Chain} {caddr : Address} {depinfo : DeploymentInfo Setup}
      {state : State} {bal : ℕ} {acts₁ acts₂ : List ActionBody}
      {outTxs : List Tx} {incCalls : List (ContractCallInfo Msg)},
      List.Perm acts₁ acts₂ →
      P chain caddr depinfo state bal acts₁ outTxs incCalls →
      P chain caddr depinfo state bal acts₂ outTxs incCalls)
    {μs : List ChainStepLabel} {bstate : ChainState} {caddr : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddr = some c.toWeakContract) :
    ∃ (state : State) (depinfo : DeploymentInfo Setup),
      contractState bstate caddr = some state ∧
      deploymentInfo Setup μs caddr = some depinfo ∧
      P bstate.chain caddr depinfo state (bstate.accountBalance caddr)
        (outgoingActs bstate caddr) (outgoingTxs μs caddr) (incomingCalls Msg μs caddr) := by
  have hMain : ∀ {μs : List ChainStepLabel} {s : ChainState}
      (htr : ChainTrace emptyState μs s),
      s.contracts caddr = some c.toWeakContract →
      ∃ (state : State) (depinfo : DeploymentInfo Setup),
        contractState s caddr = some state ∧
        deploymentInfo Setup μs caddr = some depinfo ∧
        P s.chain caddr depinfo state (s.accountBalance caddr)
          (outgoingActs s caddr) (outgoingTxs μs caddr) (incomingCalls Msg μs caddr) := by
    refine chainTrace_rev_ind (P := fun μs s _ ↦
      s.contracts caddr = some c.toWeakContract →
      ∃ (state : State) (depinfo : DeploymentInfo Setup),
        contractState s caddr = some state ∧
        deploymentInfo Setup μs caddr = some depinfo ∧
        P s.chain caddr depinfo state (s.accountBalance caddr)
          (outgoingActs s caddr) (outgoingTxs μs caddr) (incomingCalls Msg μs caddr)) ?_ ?_
    · intro h
      simp at h
    · intro μs s₁ s₂ μ htr₁ hstep ih hDep₂
      have hinv₁ := reachable_invariants htr₁
      cases hstep with
      | stepBlock hQueue hHeight hSlot hFinLe hFinLt hCreator hUserActs =>
        rename_i header acts
        obtain ⟨state, depinfo, hSt, hDepInfo, hP⟩ := ih hDep₂
        have hcIsContract : caddr.isContract = true :=
          hinv₁.deployed_isContract caddr c.toWeakContract hDep₂
        have hneCreator : caddr ≠ header.blockCreator := by
          intro heq; subst heq; simp [hCreator] at hcIsContract
        have hOutNil₁ : outgoingActs s₁ caddr = [] := by
          rw [outgoingActs_eq_filter_map, hQueue]; rfl
        have hOutNil₂ : (acts.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody = [] := by
          simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff, beq_iff_eq]
          intro a ha heq
          have husr := (hUserActs a ha).1
          rw [heq] at husr
          simp [hcIsContract] at husr
        refine ⟨state, depinfo, hSt, deploymentInfo_append_of_some hDepInfo, ?_⟩
        rw [hOutNil₁] at hP
        have hP' := hBlock (chain' := ⟨header.blockHeight, header.blockSlot,
          header.blockFinalizedHeight⟩) hP
        rw [outgoingActs_eq_filter_map]
        simpa [hOutNil₂, hneCreator] using hP'
      | stepTransfer hQueue hBody hNotContract hNoContract hBal =>
        rename_i act rest toAddr amt
        obtain ⟨state, depinfo, hSt, hDepInfo, hP⟩ := ih hDep₂
        have hcIsContract : caddr.isContract = true :=
          hinv₁.deployed_isContract caddr c.toWeakContract hDep₂
        have hneDst : caddr ≠ toAddr := by
          intro heq; subst heq; simp [hNotContract] at hcIsContract
        refine ⟨state, depinfo, hSt, deploymentInfo_append_of_some hDepInfo, ?_⟩
        by_cases hFrom : act.actFrom = caddr
        · have hOut₁ := outgoingActs_cons_eq s₁ act rest caddr hQueue hFrom
          rw [hOut₁] at hP
          have hMatch : TxMatchesActionBody caddr
              ⟨act.actOrigin, act.actFrom, toAddr, amt, .transfer⟩ act.actBody := by
            rw [hBody]
            exact ⟨hFrom, rfl, rfl, Or.inl rfl⟩
          have hBalC : act.actBody.amount ≤ s₁.accountBalance caddr := by
            rw [hBody, ← hFrom]; exact hBal
          have hP' := hOut hBalC hMatch hP
          have hBalEq : transferBalance s₁.accountBalance act.actFrom toAddr amt caddr =
              s₁.accountBalance caddr - act.actBody.amount := by
            rw [hFrom, hBody, transferBalance_src_of_ne _ hneDst]
            rfl
          have hTxAppend : outgoingTxs (μs ++ [.transfer act.actOrigin act.actFrom toAddr amt])
              caddr = outgoingTxs μs caddr ++
                [⟨act.actOrigin, act.actFrom, toAddr, amt, .transfer⟩] := by
            simp [hFrom]
          have hIncAppend : incomingCalls Msg (μs ++ [.transfer act.actOrigin act.actFrom
              toAddr amt]) caddr = incomingCalls Msg μs caddr := by
            simp
          rw [outgoingActs_eq_filter_map]
          simpa [hBalEq, hTxAppend, hIncAppend] using hP'
        · have hOut₁ := outgoingActs_cons_ne s₁ act rest caddr hQueue hFrom
          rw [hOut₁] at hP
          have hBalEq : transferBalance s₁.accountBalance act.actFrom toAddr amt caddr =
              s₁.accountBalance caddr :=
            transferBalance_other _ (Ne.symm hFrom) hneDst amt
          have hTxAppend : outgoingTxs (μs ++ [.transfer act.actOrigin act.actFrom toAddr amt])
              caddr = outgoingTxs μs caddr := by
            simp [hFrom]
          have hIncAppend : incomingCalls Msg (μs ++ [.transfer act.actOrigin act.actFrom
              toAddr amt]) caddr = incomingCalls Msg μs caddr := by
            simp
          rw [outgoingActs_eq_filter_map]
          simpa [hBalEq, hTxAppend, hIncAppend] using hP
      | stepCall hQueue hTarget hBal hContract hState hRecv =>
        rename_i act rest toAddr amt msgSvOpt wc stSv newStSv newBodies
        obtain ⟨state, depinfo, hSt, hDepInfo, hP⟩ := ih hDep₂
        have hDepInfo₂ := deploymentInfo_append_of_some
          (μs₂ := [.call act.actOrigin act.actFrom toAddr amt msgSvOpt]) hDepInfo
        by_cases hTo : toAddr = caddr
        · subst hTo
          rw [hDep₂] at hContract
          have hwc : wc = c.toWeakContract := Option.some.inj hContract.symm
          subst hwc
          rw [contractState_eq_bind, hState] at hSt
          simp only [Option.bind_some] at hSt
          rw [Contract.toWeakContract_receive_eq] at hRecv
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hRecv
          rcases hRecv with ⟨st', hDesSt, msgOpt, hDesMsg, ⟨newSt, newActs⟩, hCRecv, hPair⟩
          have hStEq : st' = state := Option.some.inj (hDesSt.symm.trans hSt)
          subst hStEq
          have hNewStSv : newStSv = Serializable.serialize newSt :=
            (Prod.mk.inj hPair).1.symm
          have hNewActsEq : newBodies = newActs :=
            (Prod.mk.inj hPair).2.symm
          subst hNewStSv
          rw [hNewActsEq]
          have hSt₂ : contractState
              { s₁ with
                accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                contractStates := Function.update s₁.contractStates toAddr
                  (some (Serializable.serialize newSt))
                chainStateQueue := newActs.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
              toAddr = some newSt :=
            contractState_eq_some_serialize (by simp [Function.update])
          have hIncAppend : incomingCalls Msg (μs ++ [.call act.actOrigin act.actFrom toAddr
              amt msgSvOpt]) toAddr =
              incomingCalls Msg μs toAddr ++ [⟨act.actOrigin, act.actFrom, amt, msgOpt⟩] := by
            simp [hDesMsg]
          by_cases hFrom : act.actFrom = toAddr
          · have hOut₁ := outgoingActs_cons_eq s₁ act rest toAddr hQueue hFrom
            rw [hOut₁] at hP
            have hAmtEq := amount_of_toCallTarget hTarget
            have hMatch := txMatches_of_toCallTarget (origin := act.actOrigin) hFrom hTarget
            have hBalLe : act.actBody.amount ≤ s₁.accountBalance toAddr := by
              rw [hAmtEq, ← hFrom]; exact hBal
            have hPmid := hOut hBalLe hMatch hP
            rw [hAmtEq] at hPmid
            have hBalCancel : s₁.accountBalance toAddr - amt + amt = s₁.accountBalance toAddr :=
              Nat.sub_add_cancel (hFrom ▸ hBal)
            have hCtxBal : transferBalance s₁.accountBalance act.actFrom toAddr amt toAddr =
                (s₁.accountBalance toAddr - amt) + amt := by
              rw [hFrom, transferBalance_same, hBalCancel]
            have hPfinal := hReceive (bal := s₁.accountBalance toAddr - amt) hCtxBal hCRecv hPmid
            have hTxAppend : outgoingTxs (μs ++ [.call act.actOrigin act.actFrom toAddr amt
                msgSvOpt]) toAddr = outgoingTxs μs toAddr ++
                  [⟨act.actOrigin, act.actFrom, toAddr, amt, .call msgSvOpt⟩] := by
              simp [hFrom]
            have hOut₂ : outgoingActs
                { s₁ with
                  accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                  contractStates := Function.update s₁.contractStates toAddr
                    (some (Serializable.serialize newSt))
                  chainStateQueue := newActs.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
                toAddr =
                newActs ++ (rest.filter (fun a ↦ a.actFrom == toAddr)).map Action.actBody :=
              outgoingActs_map_append_eq act.actOrigin toAddr newActs rest
            refine ⟨newSt, depinfo, hSt₂, hDepInfo₂, ?_⟩
            rw [hOut₂, hTxAppend, hIncAppend]
            simpa [hFrom, transferBalance_same, hBalCancel] using hPfinal
          · have hOut₁ := outgoingActs_cons_ne s₁ act rest toAddr hQueue hFrom
            rw [hOut₁] at hP
            have hCtxBal : transferBalance s₁.accountBalance act.actFrom toAddr amt toAddr =
                s₁.accountBalance toAddr + amt :=
              transferBalance_dst_of_ne _ hFrom amt
            have hPfinal := hReceive (bal := s₁.accountBalance toAddr) hCtxBal hCRecv hP
            have hTxAppend : outgoingTxs (μs ++ [.call act.actOrigin act.actFrom toAddr amt
                msgSvOpt]) toAddr = outgoingTxs μs toAddr := by
              simp [hFrom]
            have hOut₂ : outgoingActs
                { s₁ with
                  accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                  contractStates := Function.update s₁.contractStates toAddr
                    (some (Serializable.serialize newSt))
                  chainStateQueue := newActs.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
                toAddr =
                newActs ++ (rest.filter (fun a ↦ a.actFrom == toAddr)).map Action.actBody :=
              outgoingActs_map_append_eq act.actOrigin toAddr newActs rest
            refine ⟨newSt, depinfo, hSt₂, hDepInfo₂, ?_⟩
            rw [hOut₂, hTxAppend, hIncAppend]
            simpa [hCtxBal] using hPfinal
        · have hSt₂ : contractState
              { s₁ with
                accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                contractStates := Function.update s₁.contractStates toAddr (some newStSv)
                chainStateQueue := newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
              caddr = some state := by
            rw [contractState_eq_bind]
            dsimp only
            rw [Function.update_of_ne (Ne.symm hTo), ← contractState_eq_bind, hSt]
          have hOut₂ : outgoingActs
              { s₁ with
                accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                contractStates := Function.update s₁.contractStates toAddr (some newStSv)
                chainStateQueue := newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
              caddr = (rest.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody :=
            outgoingActs_map_append_ne act.actOrigin toAddr caddr hTo newBodies rest
          have hIncAppend : incomingCalls Msg (μs ++ [.call act.actOrigin act.actFrom toAddr
              amt msgSvOpt]) caddr = incomingCalls Msg μs caddr := by
            simp [hTo]
          refine ⟨state, depinfo, hSt₂, hDepInfo₂, ?_⟩
          by_cases hFrom : act.actFrom = caddr
          · have hOut₁ := outgoingActs_cons_eq s₁ act rest caddr hQueue hFrom
            rw [hOut₁] at hP
            have hAmtEq := amount_of_toCallTarget hTarget
            have hMatch := txMatches_of_toCallTarget (origin := act.actOrigin) hFrom hTarget
            have hBalLe : act.actBody.amount ≤ s₁.accountBalance caddr := by
              rw [hAmtEq, ← hFrom]; exact hBal
            have hP' := hOut hBalLe hMatch hP
            have hBalEq : transferBalance s₁.accountBalance act.actFrom toAddr amt caddr =
                s₁.accountBalance caddr - act.actBody.amount := by
              rw [hFrom, hAmtEq, transferBalance_src_of_ne _ (Ne.symm hTo)]
            have hTxAppend : outgoingTxs (μs ++ [.call act.actOrigin act.actFrom toAddr amt
                msgSvOpt]) caddr = outgoingTxs μs caddr ++
                  [⟨act.actOrigin, act.actFrom, toAddr, amt, .call msgSvOpt⟩] := by
              simp [hFrom]
            rw [hOut₂]
            dsimp only
            rw [hBalEq, hTxAppend, hIncAppend]
            exact hP'
          · have hOut₁ := outgoingActs_cons_ne s₁ act rest caddr hQueue hFrom
            rw [hOut₁] at hP
            have hBalEq : transferBalance s₁.accountBalance act.actFrom toAddr amt caddr =
                s₁.accountBalance caddr :=
              transferBalance_other _ (Ne.symm hFrom) (Ne.symm hTo) amt
            have hTxAppend : outgoingTxs (μs ++ [.call act.actOrigin act.actFrom toAddr amt
                msgSvOpt]) caddr = outgoingTxs μs caddr := by
              simp [hFrom]
            rw [hOut₂]
            dsimp only
            rw [hBalEq, hTxAppend, hIncAppend]
            exact hP
      | stepDeploy hQueue hBody hBal hIsContract hFresh hInit =>
        rename_i act rest amt wc setupSv initStSv toAddr
        by_cases hTo : toAddr = caddr
        · subst hTo
          dsimp only at hDep₂
          rw [Function.update_self] at hDep₂
          have hwc : wc = c.toWeakContract := Option.some.inj hDep₂
          subst hwc
          have hZeroBal : s₁.accountBalance toAddr = 0 :=
            hinv₁.undeployed_bal_zero toAddr hIsContract hFresh
          have hneFrom : act.actFrom ≠ toAddr := by
            intro heq; subst heq
            have hdep := hinv₁.queue_sender_deployed act (by simp [hQueue]) hIsContract
            simp [hFresh] at hdep
          have hNewBal : transferBalance s₁.accountBalance act.actFrom toAddr amt toAddr = amt := by
            rw [transferBalance_dst_of_ne _ hneFrom amt, hZeroBal, Nat.zero_add]
          rw [Contract.toWeakContract_init_eq] at hInit
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hInit
          rcases hInit with ⟨setup, hDesSetup, initSt, hCInit, hSerSt⟩
          have hInitStSv : initStSv = Serializable.serialize initSt := hSerSt.symm
          subst hInitStSv
          have hP₀ := hDeploy (ctx := ⟨act.actOrigin, act.actFrom, toAddr,
            transferBalance s₁.accountBalance act.actFrom toAddr amt toAddr, amt⟩) hNewBal hCInit
          have hSt₂ : contractState
              { s₁ with
                accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                contracts := Function.update s₁.contracts toAddr (some c.toWeakContract)
                contractStates := Function.update s₁.contractStates toAddr
                  (some (Serializable.serialize initSt))
                chainStateQueue := rest }
              toAddr = some initSt :=
            contractState_eq_some_serialize (by simp [Function.update])
          have hDepInfo₂ : deploymentInfo Setup (μs ++ [.deploy act.actOrigin act.actFrom toAddr
              amt c.toWeakContract setupSv]) toAddr =
              some ⟨act.actOrigin, act.actFrom, amt, setup⟩ := by
            rw [deploymentInfo_append_of_none (hinv₁.undeployed_no_depinfo toAddr hFresh),
              deploymentInfo_eq_bind]
            simp [hDesSetup]
          have hOutNil₁ := undeployed_no_outgoingActs htr₁ hIsContract hFresh
          have hOutNil₂ : (rest.filter (fun a ↦ a.actFrom == toAddr)).map Action.actBody = [] := by
            rw [outgoingActs_cons_ne s₁ act rest toAddr hQueue hneFrom] at hOutNil₁
            exact hOutNil₁
          have hTxNil : outgoingTxs (μs ++ [.deploy act.actOrigin act.actFrom toAddr amt
              c.toWeakContract setupSv]) toAddr = [] := by
            rw [outgoingTxs_append, hinv₁.undeployed_no_outTxs toAddr hIsContract hFresh]
            simp [hneFrom]
          have hIncNil : incomingCalls Msg (μs ++ [.deploy act.actOrigin act.actFrom toAddr amt
              c.toWeakContract setupSv]) toAddr = [] := by
            have h1 := incomingCalls_eq_nil_of_raw_eq_nil (Msg := Msg)
              (hinv₁.undeployed_no_incCalls toAddr hFresh)
            rw [incomingCalls_append, h1]
            rfl
          refine ⟨initSt, ⟨act.actOrigin, act.actFrom, amt, setup⟩, hSt₂, hDepInfo₂, ?_⟩
          rw [outgoingActs_eq_filter_map]
          simpa [hNewBal, hOutNil₂, hTxNil, hIncNil] using hP₀
        · dsimp only at hDep₂
          rw [Function.update_of_ne (Ne.symm hTo)] at hDep₂
          obtain ⟨state, depinfo, hSt, hDepInfo, hP⟩ := ih hDep₂
          have hSt₂ : contractState
              { s₁ with
                accountBalance := transferBalance s₁.accountBalance act.actFrom toAddr amt
                contracts := Function.update s₁.contracts toAddr (some wc)
                contractStates := Function.update s₁.contractStates toAddr (some initStSv)
                chainStateQueue := rest }
              caddr = some state := by
            rw [contractState_eq_bind]
            dsimp only
            rw [Function.update_of_ne (Ne.symm hTo), ← contractState_eq_bind, hSt]
          have hDepInfo₂ := deploymentInfo_append_of_some
            (μs₂ := [.deploy act.actOrigin act.actFrom toAddr amt wc setupSv]) hDepInfo
          have hIncAppend : incomingCalls Msg (μs ++ [.deploy act.actOrigin act.actFrom toAddr
              amt wc setupSv]) caddr = incomingCalls Msg μs caddr := by
            simp
          refine ⟨state, depinfo, hSt₂, hDepInfo₂, ?_⟩
          by_cases hFrom : act.actFrom = caddr
          · have hOut₁ := outgoingActs_cons_eq s₁ act rest caddr hQueue hFrom
            rw [hOut₁] at hP
            have hMatch : TxMatchesActionBody caddr
                ⟨act.actOrigin, act.actFrom, toAddr, amt, .deploy wc setupSv⟩ act.actBody := by
              rw [hBody]
              exact ⟨hFrom, rfl, rfl⟩
            have hBalLe : act.actBody.amount ≤ s₁.accountBalance caddr := by
              rw [hBody, ← hFrom]; exact hBal
            have hP' := hOut hBalLe hMatch hP
            have hBalEq : transferBalance s₁.accountBalance act.actFrom toAddr amt caddr =
                s₁.accountBalance caddr - act.actBody.amount := by
              rw [hFrom, hBody, transferBalance_src_of_ne _ (Ne.symm hTo)]
              rfl
            have hTxAppend : outgoingTxs (μs ++ [.deploy act.actOrigin act.actFrom toAddr amt
                wc setupSv]) caddr = outgoingTxs μs caddr ++
                  [⟨act.actOrigin, act.actFrom, toAddr, amt, .deploy wc setupSv⟩] := by
              simp [hFrom]
            rw [outgoingActs_eq_filter_map]
            simpa [hBalEq, hTxAppend, hIncAppend] using hP'
          · have hOut₁ := outgoingActs_cons_ne s₁ act rest caddr hQueue hFrom
            rw [hOut₁] at hP
            have hBalEq : transferBalance s₁.accountBalance act.actFrom toAddr amt caddr =
                s₁.accountBalance caddr :=
              transferBalance_other _ (Ne.symm hFrom) (Ne.symm hTo) amt
            have hTxAppend : outgoingTxs (μs ++ [.deploy act.actOrigin act.actFrom toAddr amt
                wc setupSv]) caddr = outgoingTxs μs caddr := by
              simp [hFrom]
            rw [outgoingActs_eq_filter_map]
            simpa [hBalEq, hTxAppend, hIncAppend] using hP
      | stepPermute hPermQueue =>
        rename_i q'
        obtain ⟨state, depinfo, hSt, hDepInfo, hP⟩ := ih hDep₂
        have hPermActs : List.Perm (outgoingActs s₁ caddr)
            ((q'.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody) :=
          (hPermQueue.filter _).map _
        have hP' := hPerm hPermActs hP
        refine ⟨state, depinfo, hSt, deploymentInfo_append_of_some hDepInfo, ?_⟩
        rw [outgoingActs_eq_filter_map]
        simpa using hP'
  exact hMain htr hDep

/-- Every deployed typed contract has both deserializable `contractState` and `deploymentInfo`
on every reachable blockchain state. -/
theorem deployed_state_and_info {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State) {μs : List ChainStepLabel} {bstate : ChainState}
    {caddr : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddr = some c.toWeakContract) :
    ∃ (state : State) (depinfo : DeploymentInfo Setup),
      contractState bstate caddr = some state ∧
      deploymentInfo Setup μs caddr = some depinfo := by
  obtain ⟨state, depinfo, hSt, hInfo, _⟩ :=
    contract_induction c (fun _ _ _ _ _ _ _ _ ↦ True)
      (fun _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial)
      (fun _ _ _ ↦ trivial) (fun _ _ ↦ trivial) htr hDep
  exact ⟨state, depinfo, hSt, hInfo⟩

/-! ### Theorem 1: Incoming Calls Equal Outgoing Calls (`theorem:tx-eq-calls`) -/

/-- Deserialize an executed call transaction into a typed `ContractCallInfo Msg`. -/
@[expose]
def Tx.deserializeCall (Msg : Type) [Serializable Msg] (tx : Tx) :
    Option (ContractCallInfo Msg) :=
  match tx.txBody with
  | .call msgSvOpt =>
    (deserializeOpt Msg msgSvOpt).map fun msgOpt ↦
      ⟨tx.txOrigin, tx.txFrom, tx.txAmount, msgOpt⟩
  | _ => none

@[simp]
theorem Tx.deserializeCall_transfer (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) :
    Tx.deserializeCall Msg ⟨o, f, t, amt, .transfer⟩ = none := rfl

@[simp]
theorem Tx.deserializeCall_deploy (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (wc : WeakContract) (setupSv : SerializedValue) :
    Tx.deserializeCall Msg ⟨o, f, t, amt, .deploy wc setupSv⟩ = none := rfl

/-- Characterization of `Tx.deserializeCall` on a call transaction. -/
theorem Tx.deserializeCall_call (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (msgSvOpt : Option SerializedValue) :
    Tx.deserializeCall Msg ⟨o, f, t, amt, .call msgSvOpt⟩ =
      (deserializeOpt Msg msgSvOpt).map fun msgOpt ↦ ⟨o, f, amt, msgOpt⟩ := rfl

@[simp]
theorem Tx.deserializeCall_call_none (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) :
    Tx.deserializeCall Msg ⟨o, f, t, amt, .call none⟩ = some ⟨o, f, amt, none⟩ := rfl

@[simp]
theorem Tx.deserializeCall_call_some (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (sv : SerializedValue) :
    Tx.deserializeCall Msg ⟨o, f, t, amt, .call (some sv)⟩ =
      (Serializable.deserialize sv).map fun msg ↦ ⟨o, f, amt, some msg⟩ := by
  simp [Tx.deserializeCall, deserializeOpt_some, Option.map_map, Function.comp_def]

/-- Raw trace equality: for any trace `μs` and addresses `addrA`, `addrB`, the executed raw
incoming calls from `addrA` to `addrB` equal the executed outgoing calls from `addrA` to `addrB`. -/
theorem incomingRawCallsFrom_eq_outgoingCallsTo (μs : List ChainStepLabel)
    (addrA addrB : Address) :
    incomingRawCallsFrom μs addrA addrB = outgoingCallsTo μs addrA addrB := by
  induction μs with
  | nil => rfl
  | cons μ μs ih =>
    cases μ with
    | block _ _ => exact ih
    | transfer _ _ _ _ => exact ih
    | deploy _ _ _ _ _ _ => exact ih
    | permute _ => exact ih
    | call o f t amt msg =>
      rw [incomingRawCallsFrom_eq_filter] at ih ⊢
      by_cases hTo : t = addrB
      · by_cases hFrom : f = addrA <;> simp [hTo, hFrom, ih]
      · simp [hTo, ih]

/-- **Theorem 1 (`theorem:tx-eq-calls`, `incomming_eq_outgoing`, `main.tex:612–616`) —
Typed List Form**: For any reachable blockchain state `bstate` with typed contract `cB` deployed
at `addrB`, every executed outgoing call from `addrA` to `addrB` deserializes cleanly to
`Option MsgB`, and the deserialized list equals `incomingCallsFrom MsgB μs addrA addrB` in exact
trace order. -/
theorem incoming_eq_outgoing {SetupB MsgB StateB : Type}
    [Serializable SetupB] [Serializable MsgB] [Serializable StateB]
    (cB : Contract SetupB MsgB StateB)
    {μs : List ChainStepLabel} {bstate : ChainState} {addrA addrB : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDepB : bstate.contracts addrB = some cB.toWeakContract) :
    (outgoingCallsTo μs addrA addrB).map (Tx.deserializeCall MsgB) =
      (incomingCallsFrom MsgB μs addrA addrB).map some := by
  have hMain : ∀ {μs : List ChainStepLabel} {s : ChainState}
      (htr : ChainTrace emptyState μs s),
      s.contracts addrB = some cB.toWeakContract →
      (outgoingCallsTo μs addrA addrB).map (Tx.deserializeCall MsgB) =
        (incomingCallsFrom MsgB μs addrA addrB).map some := by
    refine chainTrace_rev_ind (P := fun μs s _ ↦
      s.contracts addrB = some cB.toWeakContract →
      (outgoingCallsTo μs addrA addrB).map (Tx.deserializeCall MsgB) =
        (incomingCallsFrom MsgB μs addrA addrB).map some) ?_ ?_
    · intro h
      simp at h
    · intro μs s₁ s₂ μ htr₁ hstep ih hDep₂
      have hinv₁ := reachable_invariants htr₁
      cases hstep with
      | stepBlock =>
        simpa using ih hDep₂
      | stepTransfer =>
        simpa using ih hDep₂
      | stepPermute =>
        simpa using ih hDep₂
      | stepCall hQueue hTarget hBal hContract hState hRecv =>
        rename_i act rest toAddr amt msgSvOpt wc stSv newStSv newBodies
        have ih' := ih hDep₂
        rw [outgoingCallsTo_append, List.map_append, incomingCallsFrom_append, List.map_append,
          ih']
        congr 1
        by_cases hTo : toAddr = addrB
        · subst hTo
          rw [hDep₂] at hContract
          have hwc : wc = cB.toWeakContract := Option.some.inj hContract.symm
          subst hwc
          rw [Contract.toWeakContract_receive_eq] at hRecv
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hRecv
          rcases hRecv with ⟨_, _, msgOpt, hDesMsg, _, _, _⟩
          by_cases hFrom : act.actFrom = addrA
          · simp [Tx.deserializeCall, hFrom, hDesMsg]
          · simp [hFrom, hDesMsg]
        · simp [hTo]
      | stepDeploy hQueue hBody hBal hIsContract hFresh hInit =>
        rename_i act rest amt wc setupSv initStSv toAddr
        by_cases hTo : toAddr = addrB
        · subst hTo
          have hRawNil := hinv₁.undeployed_no_incCalls toAddr hFresh
          have hOutNil : outgoingCallsTo μs addrA toAddr = [] := by
            rw [← incomingRawCallsFrom_eq_outgoingCallsTo, incomingRawCallsFrom_eq_filter, hRawNil]
            rfl
          have hIncNil : incomingCalls MsgB μs toAddr = [] :=
            incomingCalls_eq_nil_of_raw_eq_nil hRawNil
          rw [outgoingCallsTo_append, incomingCallsFrom_append, hOutNil,
            incomingCallsFrom_eq_filter, hIncNil]
          simp
        · dsimp only at hDep₂
          rw [Function.update_of_ne (Ne.symm hTo)] at hDep₂
          simpa using ih hDep₂
  exact hMain htr hDepB

/-- **Theorem 1 (`theorem:tx-eq-calls`, `main.tex:612–616`) — Set Equality Form**:
The set of executed incoming calls from `addrA` to `addrB` equals the set of executed outgoing
calls from `addrA` to `addrB` (both at the raw transaction level and at the deserialized typed
call level). -/
theorem incoming_eq_outgoing_set {SetupB MsgB StateB : Type}
    [Serializable SetupB] [Serializable MsgB] [Serializable StateB]
    (cB : Contract SetupB MsgB StateB)
    {μs : List ChainStepLabel} {bstate : ChainState} {addrA addrB : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDepB : bstate.contracts addrB = some cB.toWeakContract) :
    { tx : Tx | tx ∈ incomingRawCallsFrom μs addrA addrB } =
      { tx : Tx | tx ∈ outgoingCallsTo μs addrA addrB } ∧
    { ci : ContractCallInfo MsgB | ci ∈ incomingCallsFrom MsgB μs addrA addrB } =
      { ci : ContractCallInfo MsgB |
        ∃ tx ∈ outgoingCallsTo μs addrA addrB, tx.deserializeCall MsgB = some ci } := by
  constructor
  · rw [incomingRawCallsFrom_eq_outgoingCallsTo]
  · have hEq := incoming_eq_outgoing cB (addrA := addrA) htr hDepB
    ext ci
    constructor
    · intro hMem
      have hSome : some ci ∈ (incomingCallsFrom MsgB μs addrA addrB).map some :=
        List.mem_map_of_mem hMem
      rw [← hEq] at hSome
      rcases List.mem_map.mp hSome with ⟨tx, hTxMem, hDes⟩
      exact ⟨tx, hTxMem, hDes⟩
    · rintro ⟨tx, hTxMem, hDes⟩
      have hSome : some ci ∈ (outgoingCallsTo μs addrA addrB).map (Tx.deserializeCall MsgB) :=
        List.mem_map.mpr ⟨tx, hTxMem, hDes⟩
      rw [hEq] at hSome
      rcases List.mem_map.mp hSome with ⟨ci', hCiMem, hEqCi⟩
      exact (Option.some.inj hEqCi) ▸ hCiMem

/-- Corollary of Theorem 1: mapping any function `f` over typed `incomingCallsFrom` yields the
exact same list as mapping the deserializing version of `f` over raw `outgoingCallsTo`. -/
theorem map_incomingCallsFrom_eq_outgoingCallsTo {SetupB MsgB StateB α : Type}
    [Serializable SetupB] [Serializable MsgB] [Serializable StateB]
    (cB : Contract SetupB MsgB StateB) (f : ContractCallInfo MsgB → α) (defaultVal : α)
    {μs : List ChainStepLabel} {bstate : ChainState} {addrA addrB : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDepB : bstate.contracts addrB = some cB.toWeakContract) :
    (incomingCallsFrom MsgB μs addrA addrB).map f =
      (outgoingCallsTo μs addrA addrB).map fun tx ↦
        match tx.deserializeCall MsgB with
        | some ci => f ci
        | none => defaultVal := by
  have hEq := incoming_eq_outgoing cB (addrA := addrA) htr hDepB
  have hMap := congrArg (List.map fun o : Option (ContractCallInfo MsgB) ↦
    match o with | some ci => f ci | none => defaultVal) hEq
  simpa [List.map_map, Function.comp_def] using hMap.symm

/-! ### Modular Two-Contract Invariant Composition (Section 4.2) -/

/-- Modular two-contract composition principle from Section 4.2 (`subsec:proof-technique`,
`main.tex:600–610`): if single-contract invariants `R` (on `cA`) and `Q` (on `cB`) hold on
reachable traces and imply a joint property `P` when coupled with Theorem 1's equality of
incoming and outgoing calls between `addrA` and `addrB`, then `P` holds on every reachable
blockchain state with both `cA` and `cB` deployed. -/
theorem inter_contract_composition
    {SetupA MsgA StateA SetupB MsgB StateB : Type}
    [Serializable SetupA] [Serializable MsgA] [Serializable StateA]
    [Serializable SetupB] [Serializable MsgB] [Serializable StateB]
    (cA : Contract SetupA MsgA StateA) (cB : Contract SetupB MsgB StateB)
    {R : Chain → Address → DeploymentInfo SetupA → StateA → ℕ →
      List ActionBody → List Tx → List (ContractCallInfo MsgA) → Prop}
    {Q : Chain → Address → DeploymentInfo SetupB → StateB → ℕ →
      List ActionBody → List Tx → List (ContractCallInfo MsgB) → Prop}
    {P : Chain → Address → Address → DeploymentInfo SetupA → DeploymentInfo SetupB →
      StateA → StateB → ℕ → ℕ → List ActionBody → List ActionBody →
      List Tx → List Tx → List (ContractCallInfo MsgA) → List (ContractCallInfo MsgB) → Prop}
    {μs : List ChainStepLabel} {bstate : ChainState} {addrA addrB : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDepA : bstate.contracts addrA = some cA.toWeakContract)
    (hDepB : bstate.contracts addrB = some cB.toWeakContract)
    (hR : bstate.contracts addrA = some cA.toWeakContract →
      ∃ stateA depA, contractState bstate addrA = some stateA ∧
        deploymentInfo SetupA μs addrA = some depA ∧
        R bstate.chain addrA depA stateA (bstate.accountBalance addrA)
          (outgoingActs bstate addrA) (outgoingTxs μs addrA) (incomingCalls MsgA μs addrA))
    (hQ : bstate.contracts addrB = some cB.toWeakContract →
      ∃ stateB depB, contractState bstate addrB = some stateB ∧
        deploymentInfo SetupB μs addrB = some depB ∧
        Q bstate.chain addrB depB stateB (bstate.accountBalance addrB)
          (outgoingActs bstate addrB) (outgoingTxs μs addrB) (incomingCalls MsgB μs addrB))
    (hComp : ∀ stateA stateB depA depB,
      R bstate.chain addrA depA stateA (bstate.accountBalance addrA)
        (outgoingActs bstate addrA) (outgoingTxs μs addrA) (incomingCalls MsgA μs addrA) →
      Q bstate.chain addrB depB stateB (bstate.accountBalance addrB)
        (outgoingActs bstate addrB) (outgoingTxs μs addrB) (incomingCalls MsgB μs addrB) →
      (outgoingCallsTo μs addrA addrB).map (Tx.deserializeCall MsgB) =
        (incomingCallsFrom MsgB μs addrA addrB).map some →
      P bstate.chain addrA addrB depA depB stateA stateB
        (bstate.accountBalance addrA) (bstate.accountBalance addrB)
        (outgoingActs bstate addrA) (outgoingActs bstate addrB)
        (outgoingTxs μs addrA) (outgoingTxs μs addrB)
        (incomingCalls MsgA μs addrA) (incomingCalls MsgB μs addrB)) :
    ∃ stateA stateB depA depB,
      contractState bstate addrA = some stateA ∧
      contractState bstate addrB = some stateB ∧
      deploymentInfo SetupA μs addrA = some depA ∧
      deploymentInfo SetupB μs addrB = some depB ∧
      P bstate.chain addrA addrB depA depB stateA stateB
        (bstate.accountBalance addrA) (bstate.accountBalance addrB)
        (outgoingActs bstate addrA) (outgoingActs bstate addrB)
        (outgoingTxs μs addrA) (outgoingTxs μs addrB)
        (incomingCalls MsgA μs addrA) (incomingCalls MsgB μs addrB) := by
  obtain ⟨stateA, depA, hStA, hInfoA, hRA⟩ := hR hDepA
  obtain ⟨stateB, depB, hStB, hInfoB, hQB⟩ := hQ hDepB
  have hComm := incoming_eq_outgoing cB (addrA := addrA) htr hDepB
  exact ⟨stateA, stateB, depA, depB, hStA, hStB, hInfoA, hInfoB,
    hComp stateA stateB depA depB hRA hQB hComm⟩

end Papers.arxiv_2203_08016
