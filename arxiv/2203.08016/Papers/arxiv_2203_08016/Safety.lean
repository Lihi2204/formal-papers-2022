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

public import Papers.arxiv_2203_08016.Dexter2CPMM

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Dexter2 Safety Properties and Inter-Contract Invariants

Formalization of Section 4.3.2 (`sec:inter-contract`) of Nielsen, Annenkov, and Spitters,
*Formalising Decentralised Exchanges in Coq* (`arXiv:2203.08016`), together with concrete
multi-contract execution witnesses demonstrating joint non-vacuity and hypothesis sharpness.

## Main definitions

- `Papers.arxiv_2203_08016.pendingOutAmount`: Total tez carried by pending outgoing actions.
- `Papers.arxiv_2203_08016.mintedAndBurnedOfTx`,
  `Papers.arxiv_2203_08016.mintedAndBurnedOfActionBody`,
  `Papers.arxiv_2203_08016.sumMintedAndBurnedTxs`,
  `Papers.arxiv_2203_08016.sumMintedAndBurnedActs`:
  Signed minted/burned liquidity token accounting for executed transactions and pending actions.

## Main results

- `Papers.arxiv_2203_08016.cpmm_xtzPool_balance_invariant`: General tez-pool invariant
  `xtzPool + pendingOutAmount + deploymentAmount = balance`.
- `Papers.arxiv_2203_08016.contract_balance_correct` (Theorem 2, `theorem:xtz-correct`,
  `main.tex:652–657`): If `deploymentAmount = 0` and no pending outgoing actions remain, then
  `xtzPool = balance`.
- `Papers.arxiv_2203_08016.cpmm_never_overdraws_balance` (`main.tex:658`): Dexter2 never
  attempts to transfer more tez than its current contract balance.
- `Papers.arxiv_2203_08016.lqt_total_correct` (Theorem 4, `lqt-main-correct`,
  `main.tex:718–723`): `lqtTotal = initialLqtTotal + sum T_L + sum T`.
- `Papers.arxiv_2203_08016.lqt_pool_correct_interface` (Theorem 3, `theorem:liquidity-correct`,
  `main.tex:680–714`): Modular inter-contract consistency `l_M = l_L` for any `LqtTokenInterface`.
- `Papers.arxiv_2203_08016.lqt_pool_correct_lqt_fa12` (`main.tex:729`): Concrete end-to-end
  instantiation for `Dexter2CPMM` paired with `Dexter2FA12`.
- `Papers.arxiv_2203_08016.dexter2_joint_nonvacuity_witness`: Unconditional concrete
  three-contract execution trace jointly inhabiting Theorems 1, 2, 3, and 4 on non-degenerate
  states, plus sharpness witnesses `theorem2_sharpness_nonzero_init` and
  `theorem3_sharpness_pending_tx`.
-/

public section

namespace Papers.arxiv_2203_08016

/-! ### Tez Pool Consistency (Theorem 2, `theorem:xtz-correct`, `main.tex:649–658`) -/

/-- Total native currency (tez) attached to a list of pending `ActionBody`s. -/
@[expose]
def pendingOutAmount (acts : List ActionBody) : ℕ :=
  (acts.map ActionBody.amount).sum

@[simp]
theorem pendingOutAmount_nil : pendingOutAmount [] = 0 := rfl

@[simp]
theorem pendingOutAmount_cons (b : ActionBody) (bs : List ActionBody) :
    pendingOutAmount (b :: bs) = b.amount + pendingOutAmount bs := rfl

@[simp]
theorem pendingOutAmount_append (l₁ l₂ : List ActionBody) :
    pendingOutAmount (l₁ ++ l₂) = pendingOutAmount l₁ + pendingOutAmount l₂ := by
  simp [pendingOutAmount, List.map_append, List.sum_append]

theorem pendingOutAmount_perm {l₁ l₂ : List ActionBody} (h : List.Perm l₁ l₂) :
    pendingOutAmount l₁ = pendingOutAmount l₂ :=
  (h.map ActionBody.amount).sum_eq

/-- General tez-pool balance invariant (`main.tex:658`): on every reachable blockchain state where
`dexter2CpmmContract` is deployed at `caddrMain`, its tracked `xtzPool` plus the total tez in
pending outgoing actions plus its initial deployment tez equals its actual blockchain balance. -/
theorem cpmm_xtzPool_balance_invariant {μs : List ChainStepLabel} {bstate : ChainState}
    {caddrMain : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract) :
    ∃ (state : CpmmState) (depinfo : DeploymentInfo CpmmSetup),
      contractState bstate caddrMain = some state ∧
      deploymentInfo CpmmSetup μs caddrMain = some depinfo ∧
      state.xtzPool + pendingOutAmount (outgoingActs bstate caddrMain) +
        depinfo.deploymentAmount = bstate.accountBalance caddrMain := by
  refine contract_induction dexter2CpmmContract
    (fun _ _ dep st bal outActs _ _ ↦
      st.xtzPool + pendingOutAmount outActs + dep.deploymentAmount = bal)
    (fun h ↦ h) ?_ ?_ ?_ ?_ htr hDep
  · intro chain ctx setup initSt _ hInit
    obtain ⟨hXtz, _⟩ := dexter2CpmmContract_init_eq_some hInit
    simp [hXtz]
  · intro chain ctx depinfo st newSt bal msgOpt outActs newActs outTxs incCalls _ hRecv ih
    cases msgOpt with
    | none =>
      have hc := (defaultEntrypoint_correct ctx st newSt newActs).mp hRecv
      rcases hc with ⟨_, rfl, rfl⟩
      simp only [List.nil_append]
      omega
    | some msg =>
      cases msg with
      | receiveBalanceOfParam rs =>
        have hc := (updateTokenPoolInternal_correct ctx st newSt rs newActs).mp hRecv
        rcases hc with ⟨_, hAmt, _, _, _, _, rfl, rfl⟩
        simp only [List.nil_append]
        omega
      | otherMsg dmsg =>
        cases dmsg with
        | addLiquidity p =>
          have hc := (addLiquidity_correct chain ctx st newSt p newActs).mp hRecv
          rcases hc with ⟨_, _, _, _, _, _, rfl, rfl⟩
          simp only [pendingOutAmount_append, pendingOutAmount_cons, pendingOutAmount_nil,
            tokenTransferOp_amount, mintOrBurnOp_amount]
          omega
        | removeLiquidity p =>
          have hc := (removeLiquidity_correct chain ctx st newSt p newActs).mp hRecv
          rcases hc with ⟨_, _, hAmt, _, _, _, _, _, _, hXtzLe, rfl, rfl⟩
          simp only [pendingOutAmount_append, pendingOutAmount_cons, pendingOutAmount_nil,
            tokenTransferOp_amount, mintOrBurnOp_amount, ActionBody.amount_transfer]
          omega
        | xtzToToken p =>
          have hc := (xtzToToken_correct chain ctx st newSt p newActs).mp hRecv
          rcases hc with ⟨_, _, _, _, _, rfl, rfl⟩
          simp only [pendingOutAmount_append, pendingOutAmount_cons, pendingOutAmount_nil,
            tokenTransferOp_amount]
          omega
        | tokenToXtz p =>
          have hc := (tokenToXtz_correct chain ctx st newSt p newActs).mp hRecv
          rcases hc with ⟨_, _, hAmt, _, _, hXtzLe, rfl, rfl⟩
          simp only [pendingOutAmount_append, pendingOutAmount_cons, pendingOutAmount_nil,
            tokenTransferOp_amount, ActionBody.amount_transfer]
          omega
        | tokenToToken p =>
          have hc := (tokenToToken_correct chain ctx st newSt p newActs).mp hRecv
          rcases hc with ⟨_, _, hAmt, _, hXtzLe, rfl, rfl⟩
          simp only [pendingOutAmount_append, pendingOutAmount_cons, pendingOutAmount_nil,
            tokenTransferOp_amount, ActionBody.amount_call]
          omega
        | setBaker p =>
          have hc := (setBaker_correct ctx st newSt p newActs).mp hRecv
          rcases hc with ⟨_, hAmt, _, _, rfl, rfl⟩
          simp only [List.nil_append]
          omega
        | setManager m =>
          have hc := (setManager_correct ctx st newSt m newActs).mp hRecv
          rcases hc with ⟨_, hAmt, _, rfl, rfl⟩
          simp only [List.nil_append]
          omega
        | setLqtAddress a =>
          have hc := (setLqtAddress_correct ctx st newSt a newActs).mp hRecv
          rcases hc with ⟨_, hAmt, _, _, rfl, rfl⟩
          simp only [List.nil_append]
          omega
        | updateTokenPool =>
          have hc := (updateTokenPool_correct ctx st newSt newActs).mp hRecv
          rcases hc with ⟨_, hAmt, _, rfl, rfl⟩
          simp only [pendingOutAmount_append, pendingOutAmount_cons, pendingOutAmount_nil,
            ActionBody.amount_call]
          omega
        | default =>
          have hc := (defaultEntrypoint_correct ctx st newSt newActs).mp hRecv
          rcases hc with ⟨_, rfl, rfl⟩
          simp only [List.nil_append]
          omega
  · intro chain caddr depinfo st bal body restActs outTxs tx incCalls hBalLe _ ih
    simp only [pendingOutAmount_cons] at ih
    omega
  · intro chain caddr depinfo st bal acts₁ acts₂ outTxs incCalls hPerm ih
    rw [← pendingOutAmount_perm hPerm]
    exact ih

/-- **Theorem 2 (`theorem:xtz-correct`, `contract_balance_correct`, `main.tex:652–657`)**:
Let `bstate` be a reachable blockchain state with `dexter2CpmmContract` deployed at `caddrMain`.
If the initial tez `x` sent at deployment is `0` and there are no pending outgoing transactions
from `caddrMain` in the queue, then `state.xtzPool` equals the contract's actual balance `b`. -/
theorem contract_balance_correct {μs : List ChainStepLabel} {bstate : ChainState}
    {caddrMain : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract) :
    ∃ (state : CpmmState) (depinfo : DeploymentInfo CpmmSetup),
      contractState bstate caddrMain = some state ∧
      deploymentInfo CpmmSetup μs caddrMain = some depinfo ∧
      (depinfo.deploymentAmount = 0 →
        outgoingActs bstate caddrMain = [] →
        state.xtzPool = bstate.accountBalance caddrMain) := by
  obtain ⟨state, depinfo, hSt, hInfo, hInv⟩ := cpmm_xtzPool_balance_invariant htr hDep
  refine ⟨state, depinfo, hSt, hInfo, fun hInitZero hActsNil ↦ ?_⟩
  rw [hInitZero, hActsNil, pendingOutAmount_nil] at hInv
  omega

private theorem nat_le_sum_of_mem {n : ℕ} {l : List ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [List.mem_cons, List.sum_cons] at h ⊢
    rcases h with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Solvency corollary (`main.tex:658`): Dexter2 never attempts to transfer more tez than it
actually owns — both the total tez across all pending outgoing actions and every individual
pending outgoing action are bounded above by the contract's current balance. -/
theorem cpmm_never_overdraws_balance {μs : List ChainStepLabel} {bstate : ChainState}
    {caddrMain : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract) :
    pendingOutAmount (outgoingActs bstate caddrMain) ≤ bstate.accountBalance caddrMain ∧
    ∀ act ∈ outgoingActs bstate caddrMain, act.amount ≤ bstate.accountBalance caddrMain := by
  obtain ⟨state, depinfo, _, _, hInv⟩ := cpmm_xtzPool_balance_invariant htr hDep
  have hTot : pendingOutAmount (outgoingActs bstate caddrMain) ≤ bstate.accountBalance caddrMain :=
    by omega
  refine ⟨hTot, fun act hMem ↦ ?_⟩
  have hLeSum : act.amount ≤ pendingOutAmount (outgoingActs bstate caddrMain) :=
    nat_le_sum_of_mem (List.mem_map_of_mem hMem)
  exact le_trans hLeSum hTot

/-! ### Main Contract Liquidity Counter (Theorem 4, `lqt-main-correct`, `main.tex:718–723`) -/

/-- Whether a `Tx` is a contract call transaction. -/
@[expose]
def isCallTx (tx : Tx) : Bool :=
  match tx.txBody with
  | .call _ => true
  | _ => false

/-- Signed minted/burned liquidity token delta carried by an executed transaction `tx`. -/
@[expose]
def mintedAndBurnedOfTx (tx : Tx) : ℤ :=
  match tx.deserializeCall LqtMsg with
  | some ci => mintedAndBurnedOfCall ci
  | none => 0

/-- Signed minted/burned liquidity token delta carried by a pending `ActionBody`. -/
@[expose]
def mintedAndBurnedOfActionBody : ActionBody → ℤ
  | .call _ _ sv =>
    match Serializable.deserialize (α := LqtMsg) sv with
    | some (.mintOrBurn p) => p.quantity
    | _ => 0
  | _ => 0

/-- Sum of minted/burned liquidity token deltas across a list of executed transactions. -/
@[expose]
def sumMintedAndBurnedTxs (txs : List Tx) : ℤ :=
  (txs.map mintedAndBurnedOfTx).sum

/-- Sum of minted/burned liquidity token deltas across a list of pending action bodies. -/
@[expose]
def sumMintedAndBurnedActs (acts : List ActionBody) : ℤ :=
  (acts.map mintedAndBurnedOfActionBody).sum

@[simp]
theorem sumMintedAndBurnedTxs_nil : sumMintedAndBurnedTxs [] = 0 := rfl

@[simp]
theorem sumMintedAndBurnedTxs_append (l₁ l₂ : List Tx) :
    sumMintedAndBurnedTxs (l₁ ++ l₂) =
      sumMintedAndBurnedTxs l₁ + sumMintedAndBurnedTxs l₂ := by
  simp [sumMintedAndBurnedTxs, List.map_append, List.sum_append]

@[simp]
theorem sumMintedAndBurnedActs_nil : sumMintedAndBurnedActs [] = 0 := rfl

@[simp]
theorem sumMintedAndBurnedActs_cons (b : ActionBody) (bs : List ActionBody) :
    sumMintedAndBurnedActs (b :: bs) =
      mintedAndBurnedOfActionBody b + sumMintedAndBurnedActs bs := rfl

@[simp]
theorem sumMintedAndBurnedActs_append (l₁ l₂ : List ActionBody) :
    sumMintedAndBurnedActs (l₁ ++ l₂) =
      sumMintedAndBurnedActs l₁ + sumMintedAndBurnedActs l₂ := by
  simp [sumMintedAndBurnedActs, List.map_append, List.sum_append]

theorem sumMintedAndBurnedActs_perm {l₁ l₂ : List ActionBody} (h : List.Perm l₁ l₂) :
    sumMintedAndBurnedActs l₁ = sumMintedAndBurnedActs l₂ :=
  (h.map mintedAndBurnedOfActionBody).sum_eq

private theorem sumMintedAndBurnedTxs_eq_zero_of_forall {txs : List Tx}
    (h : ∀ tx ∈ txs, mintedAndBurnedOfTx tx = 0) : sumMintedAndBurnedTxs txs = 0 := by
  induction txs with
  | nil => rfl
  | cons tx rest ih =>
    simp only [sumMintedAndBurnedTxs, List.map_cons, List.sum_cons] at ih ⊢
    rw [h tx (by simp), zero_add]
    exact ih (fun t ht ↦ h t (by simp [ht]))

private theorem sumMintedAndBurnedActs_eq_zero_of_forall {acts : List ActionBody}
    (h : ∀ act ∈ acts, mintedAndBurnedOfActionBody act = 0) : sumMintedAndBurnedActs acts = 0 := by
  induction acts with
  | nil => rfl
  | cons act rest ih =>
    simp only [sumMintedAndBurnedActs_cons]
    rw [h act (by simp), zero_add]
    exact ih (fun a ha ↦ h a (by simp [ha]))

@[simp]
private theorem mintedAndBurnedOfActionBody_tokenTransferOp (st : CpmmState)
    (f t : Address) (amt : ℕ) :
    mintedAndBurnedOfActionBody (tokenTransferOp st f t amt) = 0 := by
  rw [tokenTransferOp_eq]
  simp [mintedAndBurnedOfActionBody]

@[simp]
private theorem mintedAndBurnedOfActionBody_mintOrBurnOp (st : CpmmState)
    (q : ℤ) (target : Address) :
    mintedAndBurnedOfActionBody (mintOrBurnOp st q target) = q := by
  rw [mintOrBurnOp_eq]
  simp [mintedAndBurnedOfActionBody]

private theorem mintedAndBurnedOfTx_eq_of_matches {caddr : Address} {tx : Tx} {body : ActionBody}
    (hMatch : TxMatchesActionBody caddr tx body) :
    mintedAndBurnedOfTx tx = mintedAndBurnedOfActionBody body := by
  rcases tx with ⟨o, f, t, amt', tb⟩
  rcases hMatch with ⟨_, _, hBody⟩
  cases body with
  | transfer toAddr amt =>
    rcases hBody with ⟨_, hTr | hCallNone⟩
    · dsimp only at hTr
      subst hTr
      simp [mintedAndBurnedOfTx, mintedAndBurnedOfActionBody]
    · dsimp only at hCallNone
      subst hCallNone
      simp [mintedAndBurnedOfTx, mintedAndBurnedOfActionBody]
  | call toAddr amt sv =>
    rcases hBody with ⟨_, hCall⟩
    dsimp only at hCall
    subst hCall
    simp only [mintedAndBurnedOfTx, Tx.deserializeCall_call_some, mintedAndBurnedOfActionBody]
    cases Serializable.deserialize (α := LqtMsg) sv with
    | none => rfl
    | some msg => cases msg <;> rfl
  | deploy amt wc setupSv =>
    dsimp only at hBody
    subst hBody
    simp [mintedAndBurnedOfTx, mintedAndBurnedOfActionBody]

/-- **Theorem 4 (`lqt-main-correct`, `lqt_total_correct`, `main.tex:718–723`)**:
For any reachable blockchain state with `dexter2CpmmContract` deployed at `caddrMain`, its
liquidity token counter `state.lqtTotal` equals the initial liquidity token count `i_M` plus
the signed net minted/burned deltas over all executed call transactions `T_L` from `caddrMain`
to `state.lqtAddress` plus the signed net minted/burned deltas over all pending transactions `T`
from `caddrMain` to `state.lqtAddress` in the queue. -/
theorem lqt_total_correct {μs : List ChainStepLabel} {bstate : ChainState}
    {caddrMain : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract) :
    ∃ (state : CpmmState) (depinfo : DeploymentInfo CpmmSetup),
      contractState bstate caddrMain = some state ∧
      deploymentInfo CpmmSetup μs caddrMain = some depinfo ∧
      (state.lqtTotal : ℤ) =
        (depinfo.deploymentSetup.lqtTotal : ℤ) +
          sumMintedAndBurnedTxs (outgoingCallsTo μs caddrMain state.lqtAddress) +
          sumMintedAndBurnedActs (pendingActsTo bstate caddrMain state.lqtAddress) := by
  let P : Chain → Address → DeploymentInfo CpmmSetup → CpmmState → ℕ →
      List ActionBody → List Tx → List (ContractCallInfo CpmmMsg) → Prop :=
    fun _ _ dep st _ outActs outTxs _ ↦
      (st.lqtAddressSet = false →
        st.lqtTotal = dep.deploymentSetup.lqtTotal ∧
        (∀ tx ∈ outTxs, mintedAndBurnedOfTx tx = 0) ∧
        (∀ act ∈ outActs, mintedAndBurnedOfActionBody act = 0)) ∧
      (st.lqtTotal : ℤ) =
        (dep.deploymentSetup.lqtTotal : ℤ) +
          sumMintedAndBurnedTxs
            (outTxs.filter fun tx ↦ tx.txTo == st.lqtAddress && isCallTx tx) +
          sumMintedAndBurnedActs (outActs.filter (ActionBody.isTo st.lqtAddress))
  have hInd : ∃ (state : CpmmState) (depinfo : DeploymentInfo CpmmSetup),
      contractState bstate caddrMain = some state ∧
      deploymentInfo CpmmSetup μs caddrMain = some depinfo ∧
      P bstate.chain caddrMain depinfo state (bstate.accountBalance caddrMain)
        (outgoingActs bstate caddrMain) (outgoingTxs μs caddrMain)
        (incomingCalls CpmmMsg μs caddrMain) := by
    refine contract_induction dexter2CpmmContract P (fun h ↦ h) ?_ ?_ ?_ ?_ htr hDep
    · intro chain ctx setup initSt _ hInit
      obtain ⟨_, hTot⟩ := dexter2CpmmContract_init_eq_some hInit
      simp [P, hTot]
    · intro chain ctx depinfo st newSt bal msgOpt outActs newActs outTxs incCalls _ hRecv ih
      rcases ih with ⟨hUnset, hEq⟩
      cases msgOpt with
      | none =>
        have hc := (defaultEntrypoint_correct ctx st newSt newActs).mp hRecv
        rcases hc with ⟨_, rfl, rfl⟩
        exact ⟨hUnset, hEq⟩
      | some msg =>
        cases msg with
        | receiveBalanceOfParam rs =>
          have hc := (updateTokenPoolInternal_correct ctx st newSt rs newActs).mp hRecv
          rcases hc with ⟨_, _, _, _, _, _, rfl, rfl⟩
          exact ⟨hUnset, hEq⟩
        | otherMsg dmsg =>
          cases dmsg with
          | addLiquidity p =>
            have hc := (addLiquidity_correct chain ctx st newSt p newActs).mp hRecv
            rcases hc with ⟨_, _, hSet, _, _, _, rfl, rfl⟩
            refine ⟨fun hFalse ↦ by simp [hSet] at hFalse, ?_⟩
            dsimp only
            rw [List.filter_append, sumMintedAndBurnedActs_append]
            set tokD :=
              if ctx.ctxAmount * st.tokenPool % st.xtzPool = 0 then
                ctx.ctxAmount * st.tokenPool / st.xtzPool
              else ctx.ctxAmount * st.tokenPool / st.xtzPool + 1
            have hNewSum : sumMintedAndBurnedActs
                ([tokenTransferOp st ctx.ctxFrom ctx.ctxContractAddress tokD,
                  mintOrBurnOp st (↑(ctx.ctxAmount * st.lqtTotal / st.xtzPool)) p.owner].filter
                  (ActionBody.isTo st.lqtAddress)) =
                (ctx.ctxAmount * st.lqtTotal / st.xtzPool : ℕ) := by
              rw [List.filter_cons, List.filter_cons, List.filter_nil]
              have hMobTo : ActionBody.isTo st.lqtAddress
                  (mintOrBurnOp st (↑(ctx.ctxAmount * st.lqtTotal / st.xtzPool)) p.owner) = true :=
                by simp
              rw [hMobTo]
              by_cases hTokTo : ActionBody.isTo st.lqtAddress
                  (tokenTransferOp st ctx.ctxFrom ctx.ctxContractAddress tokD) = true
              · simp [hTokTo, mintedAndBurnedOfActionBody_tokenTransferOp,
                  mintedAndBurnedOfActionBody_mintOrBurnOp]
              · simp [hTokTo, mintedAndBurnedOfActionBody_mintOrBurnOp]
            rw [hNewSum, Nat.cast_add, hEq]
            linarith
          | removeLiquidity p =>
            have hc := (removeLiquidity_correct chain ctx st newSt p newActs).mp hRecv
            rcases hc with ⟨_, _, _, hSet, _, _, _, hBurnLe, _, _, rfl, rfl⟩
            refine ⟨fun hFalse ↦ by simp [hSet] at hFalse, ?_⟩
            dsimp only
            rw [List.filter_append, sumMintedAndBurnedActs_append]
            have hRestZero : sumMintedAndBurnedActs
                ([tokenTransferOp st ctx.ctxContractAddress p.toAddr
                    (p.lqtBurned * st.tokenPool / st.lqtTotal),
                  ActionBody.transfer p.toAddr
                    (p.lqtBurned * st.xtzPool / st.lqtTotal)].filter
                  (ActionBody.isTo st.lqtAddress)) = 0 := by
              refine sumMintedAndBurnedActs_eq_zero_of_forall fun act hMem ↦ ?_
              have hIn := List.mem_of_mem_filter hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
              rcases hIn with rfl | rfl
              · exact mintedAndBurnedOfActionBody_tokenTransferOp _ _ _ _
              · rfl
            have hMobTo : ActionBody.isTo st.lqtAddress
                (mintOrBurnOp st (-(p.lqtBurned : ℤ)) ctx.ctxFrom) = true := by
              simp
            rw [List.filter_cons]
            simp only [hMobTo, ↓reduceIte, sumMintedAndBurnedActs_cons,
              mintedAndBurnedOfActionBody_mintOrBurnOp]
            rw [hRestZero, add_zero, Int.ofNat_sub hBurnLe, hEq]
            linarith
          | xtzToToken p =>
            have hc := (xtzToToken_correct chain ctx st newSt p newActs).mp hRecv
            rcases hc with ⟨_, _, _, _, _, rfl, rfl⟩
            have hAllZero : ∀ act ∈
                [tokenTransferOp st ctx.ctxContractAddress p.tokensTo
                  (ctx.ctxAmount * 997 * st.tokenPool /
                    (st.xtzPool * 1000 + ctx.ctxAmount * 997))],
                mintedAndBurnedOfActionBody act = 0 := by
              intro act hMem
              simp only [List.mem_singleton] at hMem
              subst hMem
              exact mintedAndBurnedOfActionBody_tokenTransferOp _ _ _ _
            refine ⟨fun hFalse ↦ ?_, ?_⟩
            · rcases hUnset hFalse with ⟨hTot, hTxs, hActs⟩
              refine ⟨hTot, hTxs, fun act hMem ↦ ?_⟩
              rcases List.mem_append.mp hMem with hNew | hOld
              · exact hAllZero act hNew
              · exact hActs act hOld
            · dsimp only
              rw [List.filter_append, sumMintedAndBurnedActs_append,
                sumMintedAndBurnedActs_eq_zero_of_forall
                  (fun a ha ↦ hAllZero a (List.mem_of_mem_filter ha)),
                zero_add, hEq]
          | tokenToXtz p =>
            have hc := (tokenToXtz_correct chain ctx st newSt p newActs).mp hRecv
            rcases hc with ⟨_, _, _, _, _, _, rfl, rfl⟩
            have hAllZero : ∀ act ∈
                [tokenTransferOp st ctx.ctxFrom ctx.ctxContractAddress p.tokensSold,
                 ActionBody.transfer p.toAddr
                  (p.tokensSold * 997 * st.xtzPool /
                    (st.tokenPool * 1000 + p.tokensSold * 997))],
                mintedAndBurnedOfActionBody act = 0 := by
              intro act hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl | rfl
              · exact mintedAndBurnedOfActionBody_tokenTransferOp _ _ _ _
              · rfl
            refine ⟨fun hFalse ↦ ?_, ?_⟩
            · rcases hUnset hFalse with ⟨hTot, hTxs, hActs⟩
              refine ⟨hTot, hTxs, fun act hMem ↦ ?_⟩
              rcases List.mem_append.mp hMem with hNew | hOld
              · exact hAllZero act hNew
              · exact hActs act hOld
            · dsimp only
              rw [List.filter_append, sumMintedAndBurnedActs_append,
                sumMintedAndBurnedActs_eq_zero_of_forall
                  (fun a ha ↦ hAllZero a (List.mem_of_mem_filter ha)),
                zero_add, hEq]
          | tokenToToken p =>
            have hc := (tokenToToken_correct chain ctx st newSt p newActs).mp hRecv
            rcases hc with ⟨_, _, _, _, _, rfl, rfl⟩
            have hAllZero : ∀ act ∈
                [tokenTransferOp st ctx.ctxFrom ctx.ctxContractAddress p.tokensSold,
                 ActionBody.call p.outputDexterContract
                  (p.tokensSold * 997 * st.xtzPool /
                    (st.tokenPool * 1000 + p.tokensSold * 997))
                  (Serializable.serialize
                    (FA2ReceiverMsg.otherMsg
                      (DexterMsg.xtzToToken ⟨p.toAddr, p.minTokensBought, p.deadline⟩)))],
                mintedAndBurnedOfActionBody act = 0 := by
              intro act hMem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl | rfl
              · exact mintedAndBurnedOfActionBody_tokenTransferOp _ _ _ _
              · simp [mintedAndBurnedOfActionBody]
            refine ⟨fun hFalse ↦ ?_, ?_⟩
            · rcases hUnset hFalse with ⟨hTot, hTxs, hActs⟩
              refine ⟨hTot, hTxs, fun act hMem ↦ ?_⟩
              rcases List.mem_append.mp hMem with hNew | hOld
              · exact hAllZero act hNew
              · exact hActs act hOld
            · dsimp only
              rw [List.filter_append, sumMintedAndBurnedActs_append,
                sumMintedAndBurnedActs_eq_zero_of_forall
                  (fun a ha ↦ hAllZero a (List.mem_of_mem_filter ha)),
                zero_add, hEq]
          | setBaker p =>
            have hc := (setBaker_correct ctx st newSt p newActs).mp hRecv
            rcases hc with ⟨_, _, _, _, rfl, rfl⟩
            exact ⟨hUnset, hEq⟩
          | setManager m =>
            have hc := (setManager_correct ctx st newSt m newActs).mp hRecv
            rcases hc with ⟨_, _, _, rfl, rfl⟩
            exact ⟨hUnset, hEq⟩
          | setLqtAddress newAddr =>
            have hc := (setLqtAddress_correct ctx st newSt newAddr newActs).mp hRecv
            rcases hc with ⟨_, _, _, hSetFalse, rfl, rfl⟩
            rcases hUnset hSetFalse with ⟨hTot, hTxs, hActs⟩
            refine ⟨fun hContra ↦ by simp at hContra, ?_⟩
            dsimp only
            have hTxsZero : sumMintedAndBurnedTxs
                (outTxs.filter fun tx ↦ tx.txTo == newAddr && isCallTx tx) = 0 :=
              sumMintedAndBurnedTxs_eq_zero_of_forall fun tx hMem ↦
                hTxs tx (List.mem_of_mem_filter hMem)
            have hActsZero : sumMintedAndBurnedActs
                (([] ++ outActs).filter (ActionBody.isTo newAddr)) = 0 :=
              sumMintedAndBurnedActs_eq_zero_of_forall fun act hMem ↦
                hActs act (by simpa using List.mem_of_mem_filter hMem)
            rw [hTxsZero, hActsZero, hTot]
            simp
          | updateTokenPool =>
            have hc := (updateTokenPool_correct ctx st newSt newActs).mp hRecv
            rcases hc with ⟨_, _, _, rfl, rfl⟩
            refine ⟨fun hFalse ↦ ?_, ?_⟩
            · rcases hUnset hFalse with ⟨hTot, hTxs, hActs⟩
              refine ⟨hTot, hTxs, fun act hMem ↦ ?_⟩
              simp only [List.mem_append, List.mem_singleton] at hMem
              rcases hMem with rfl | hOld
              · simp [mintedAndBurnedOfActionBody]
              · exact hActs act hOld
            · dsimp only
              rw [List.filter_append, sumMintedAndBurnedActs_append, hEq]
              simp only [List.filter_cons, List.filter_nil]
              split_ifs <;> simp [mintedAndBurnedOfActionBody]
          | default =>
            have hc := (defaultEntrypoint_correct ctx st newSt newActs).mp hRecv
            rcases hc with ⟨_, rfl, rfl⟩
            exact ⟨hUnset, hEq⟩
    · intro chain caddr depinfo st bal body restActs outTxs tx incCalls _ hMatch ih
      rcases ih with ⟨hUnset, hEq⟩
      have hDeltaEq := mintedAndBurnedOfTx_eq_of_matches hMatch
      refine ⟨fun hFalse ↦ ?_, ?_⟩
      · rcases hUnset hFalse with ⟨hTot, hTxs, hActs⟩
        refine ⟨hTot, fun t ht ↦ ?_, fun a ha ↦ hActs a (by simp [ha])⟩
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with hOld | rfl
        · exact hTxs t hOld
        · rw [hDeltaEq]; exact hActs body (by simp)
      · rw [List.filter_append, sumMintedAndBurnedTxs_append]
        rw [List.filter_cons] at hEq
        cases body with
        | transfer toAddr amt =>
          rcases hMatch with ⟨_, _, hTo, hTr | hCallNone⟩
          · have hBodyZero : mintedAndBurnedOfActionBody (.transfer toAddr amt) = 0 := rfl
            simp only [List.filter_cons, List.filter_nil, isCallTx, hTr, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte, sumMintedAndBurnedTxs_nil, add_zero]
            split_ifs at hEq
            · simp only [sumMintedAndBurnedActs_cons, hBodyZero, zero_add] at hEq
              exact hEq
            · exact hEq
          · have hTxZero : mintedAndBurnedOfTx tx = 0 := by
              rcases tx with ⟨o, f, t, a, tb⟩
              dsimp only at hCallNone
              subst hCallNone
              simp [mintedAndBurnedOfTx]
            have hBodyZero : mintedAndBurnedOfActionBody (.transfer toAddr amt) = 0 := rfl
            simp only [List.filter_cons, List.filter_nil]
            split_ifs at hEq ⊢ <;>
              simp [sumMintedAndBurnedTxs, sumMintedAndBurnedActs_cons, hTxZero, hBodyZero]
                at hEq ⊢ <;> linarith
        | call toAddr amt sv =>
          rcases hMatch with ⟨_, _, hTo, hCall⟩
          have hIsCall : isCallTx tx = true := by simp [isCallTx, hCall]
          simp only [List.filter_cons, List.filter_nil, ActionBody.isTo_call, hTo, hIsCall,
            Bool.and_true] at hEq ⊢
          by_cases hAddr : toAddr = st.lqtAddress
          · subst hAddr
            simp only [beq_self_eq_true, ↓reduceIte, sumMintedAndBurnedActs_cons,
              sumMintedAndBurnedTxs, List.map_singleton, List.sum_singleton] at hEq ⊢
            rw [hDeltaEq]
            linarith
          · simp only [beq_eq_false_iff_ne.mpr hAddr, Bool.false_eq_true, ↓reduceIte,
              sumMintedAndBurnedTxs_nil] at hEq ⊢
            linarith
        | deploy amt wc setupSv =>
          rcases hMatch with ⟨_, _, hDepBody⟩
          simp only [List.filter_cons, List.filter_nil, ActionBody.isTo_deploy,
            isCallTx, hDepBody, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            sumMintedAndBurnedTxs_nil] at hEq ⊢
          linarith
    · intro chain caddr depinfo st bal acts₁ acts₂ outTxs incCalls hPerm ih
      rcases ih with ⟨hUnset, hEq⟩
      refine ⟨fun hFalse ↦ ?_, ?_⟩
      · rcases hUnset hFalse with ⟨hTot, hTxs, hActs⟩
        exact ⟨hTot, hTxs, fun a ha ↦ hActs a (hPerm.symm.subset ha)⟩
      · rw [← sumMintedAndBurnedActs_perm (hPerm.filter _)]
        exact hEq
  obtain ⟨state, depinfo, hSt, hInfo, _, hEq⟩ := hInd
  refine ⟨state, depinfo, hSt, hInfo, ?_⟩
  have hFilt : (outgoingTxs μs caddrMain).filter
      (fun tx ↦ tx.txTo == state.lqtAddress && isCallTx tx) =
      outgoingCallsTo μs caddrMain state.lqtAddress :=
    (outgoingCallsTo_eq_filter_outgoingTxs μs caddrMain state.lqtAddress).symm
  rw [hFilt] at hEq
  exact hEq

/-! ### Theorem 3: Modular Liquidity Supply Consistency (`theorem:liquidity-correct`) -/

/-- **Theorem 3 (`theorem:liquidity-correct`, `lqt_pool_correct_interface`, `main.tex:680–714`)**:
Given any compatible liquidity token contract `iLqt : LqtTokenInterface`, on every reachable
blockchain state where `dexter2CpmmContract` is deployed at `caddrMain` and `iLqt.lqtContract` is
deployed at `caddrLqt`: if the two contracts are mutually paired (`stateMain.lqtAddress = caddrLqt`
and `stateLqt.admin = caddrMain`), start with equal initial liquidity pools (`i_M = i_L`), and no
pending transactions from `caddrMain` to `caddrLqt` remain in the queue (`T = ∅`), then
`stateMain.lqtTotal = stateLqt.totalSupply`.

Proved modularly via `inter_contract_composition` combining Theorem 4 (`lqt_total_correct`),
Definition 1 (`iLqt.lqtCondition`), and Theorem 1 (`incoming_eq_outgoing`). -/
theorem lqt_pool_correct_interface (iLqt : LqtTokenInterface)
    {μs : List ChainStepLabel} {bstate : ChainState} {caddrMain caddrLqt : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hMain : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract)
    (hLqt : bstate.contracts caddrLqt = some iLqt.lqtContract.toWeakContract) :
    ∃ (stateMain : CpmmState) (stateLqt : LqtState)
      (depMain : DeploymentInfo CpmmSetup) (depLqt : DeploymentInfo LqtSetup),
      contractState bstate caddrMain = some stateMain ∧
      contractState bstate caddrLqt = some stateLqt ∧
      deploymentInfo CpmmSetup μs caddrMain = some depMain ∧
      deploymentInfo LqtSetup μs caddrLqt = some depLqt ∧
      (stateMain.lqtAddress = caddrLqt →
        stateLqt.admin = caddrMain →
        depMain.deploymentSetup.lqtTotal = depLqt.deploymentSetup.initialPool →
        pendingActsTo bstate caddrMain stateMain.lqtAddress = [] →
        stateMain.lqtTotal = stateLqt.totalSupply) := by
  refine inter_contract_composition dexter2CpmmContract iLqt.lqtContract
    (R := fun _ addrM depM stM _ _ _ _ ↦
      (stM.lqtTotal : ℤ) =
        (depM.deploymentSetup.lqtTotal : ℤ) +
          sumMintedAndBurnedTxs (outgoingCallsTo μs addrM stM.lqtAddress) +
          sumMintedAndBurnedActs (pendingActsTo bstate addrM stM.lqtAddress))
    (Q := fun _ addrL depL stL _ _ _ _ ↦
      stL.admin = depL.deploymentSetup.admin ∧
      (stL.totalSupply : ℤ) =
        (depL.deploymentSetup.initialPool : ℤ) +
          sumMintedAndBurned
            (incomingCallsFrom LqtMsg μs depL.deploymentSetup.admin addrL))
    (P := fun _ addrM addrL depM depL stM stL _ _ _ _ _ _ _ _ ↦
      stM.lqtAddress = addrL →
      stL.admin = addrM →
      depM.deploymentSetup.lqtTotal = depL.deploymentSetup.initialPool →
      pendingActsTo bstate addrM stM.lqtAddress = [] →
      stM.lqtTotal = stL.totalSupply)
    htr hMain hLqt
    (fun hM ↦ lqt_total_correct htr hM)
    (fun hL ↦ iLqt.lqtCondition htr hL)
    ?_
  intro stM stL depM depL hRM hQL hComm hPairedM hPairedL hInitEq hNoPend
  rcases hQL with ⟨hAdmEq, hSupEq⟩
  have hSetupAdm : depL.deploymentSetup.admin = caddrMain := hAdmEq.symm.trans hPairedL
  rw [hSetupAdm] at hSupEq
  rw [hNoPend, sumMintedAndBurnedActs_nil, add_zero, hPairedM] at hRM
  have hMapEq :
      (incomingCallsFrom LqtMsg μs caddrMain caddrLqt).map mintedAndBurnedOfCall =
      (outgoingCallsTo μs caddrMain caddrLqt).map mintedAndBurnedOfTx := by
    rw [map_incomingCallsFrom_eq_outgoingCallsTo iLqt.lqtContract
      mintedAndBurnedOfCall 0 (addrA := caddrMain) htr hLqt]
    refine List.map_congr_left fun tx _ ↦ ?_
    unfold mintedAndBurnedOfTx
    cases tx.deserializeCall LqtMsg <;> rfl
  have hSumEq :
      sumMintedAndBurned (incomingCallsFrom LqtMsg μs caddrMain caddrLqt) =
      sumMintedAndBurnedTxs (outgoingCallsTo μs caddrMain caddrLqt) := by
    rw [sumMintedAndBurned_eq_sum_map, hMapEq]
    rfl
  have hIntEq : (stM.lqtTotal : ℤ) = (stL.totalSupply : ℤ) := by
    rw [hRM, hSupEq, hInitEq, hSumEq]
  exact Int.ofNat.inj hIntEq

/-- **Concrete End-to-End Instantiation (`lqt_pool_correct_lqt_fa12`, `main.tex:729`)**:
Instantiating Theorem 3 with `dexter2FA12LqtInterface` proves consistency of `lqtTotal` and
`totalSupply` for the concrete Dexter2 exchange (`Dexter2CPMM` + `Dexter2FA12`). -/
theorem lqt_pool_correct_lqt_fa12
    {μs : List ChainStepLabel} {bstate : ChainState} {caddrMain caddrLqt : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hMain : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract)
    (hLqt : bstate.contracts caddrLqt = some dexter2FA12Contract.toWeakContract) :
    ∃ (stateMain : CpmmState) (stateLqt : LqtState)
      (depMain : DeploymentInfo CpmmSetup) (depLqt : DeploymentInfo LqtSetup),
      contractState bstate caddrMain = some stateMain ∧
      contractState bstate caddrLqt = some stateLqt ∧
      deploymentInfo CpmmSetup μs caddrMain = some depMain ∧
      deploymentInfo LqtSetup μs caddrLqt = some depLqt ∧
      (stateMain.lqtAddress = caddrLqt →
        stateLqt.admin = caddrMain →
        depMain.deploymentSetup.lqtTotal = depLqt.deploymentSetup.initialPool →
        pendingActsTo bstate caddrMain stateMain.lqtAddress = [] →
        stateMain.lqtTotal = stateLqt.totalSupply) :=
  lqt_pool_correct_interface dexter2FA12LqtInterface htr hMain
    (by simpa [dexter2FA12LqtInterface_lqtContract] using hLqt)

/-- Full combined exchange invariant: on any settled, properly paired Dexter2 deployment with
zero initial tez, `xtzPool` equals the contract's tez balance AND `lqtTotal` equals both
`stateLqt.totalSupply` and the sum of all individual liquidity token holder balances. -/
theorem dexter2_full_exchange_consistency
    {μs : List ChainStepLabel} {bstate : ChainState} {caddrMain caddrLqt : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hMain : bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract)
    (hLqt : bstate.contracts caddrLqt = some dexter2FA12Contract.toWeakContract) :
    ∃ (stateMain : CpmmState) (stateLqt : LqtState)
      (depMain : DeploymentInfo CpmmSetup) (depLqt : DeploymentInfo LqtSetup),
      contractState bstate caddrMain = some stateMain ∧
      contractState bstate caddrLqt = some stateLqt ∧
      deploymentInfo CpmmSetup μs caddrMain = some depMain ∧
      deploymentInfo LqtSetup μs caddrLqt = some depLqt ∧
      (depMain.deploymentAmount = 0 →
        outgoingActs bstate caddrMain = [] →
        stateMain.lqtAddress = caddrLqt →
        stateLqt.admin = caddrMain →
        depMain.deploymentSetup.lqtTotal = depLqt.deploymentSetup.initialPool →
        stateMain.xtzPool = bstate.accountBalance caddrMain ∧
        stateMain.lqtTotal = stateLqt.totalSupply ∧
        stateMain.lqtTotal = ∑ a ∈ stateLqt.tokens.support, stateLqt.tokens a) := by
  obtain ⟨stM, stL, depM, depL, hStM, hStL, hDepM, hDepL, hLqtEq⟩ :=
    lqt_pool_correct_lqt_fa12 htr hMain hLqt
  obtain ⟨stM', depM', hStM', hDepM', hXtzEq⟩ := contract_balance_correct htr hMain
  obtain ⟨stL', _, hStL', _, hSumEq⟩ := lqt_totalSupply_eq_sum_tokens htr hLqt
  have hEqM : stM' = stM := Option.some.inj (hStM'.symm.trans hStM)
  have hEqDepM : depM' = depM := Option.some.inj (hDepM'.symm.trans hDepM)
  have hEqL : stL' = stL := Option.some.inj (hStL'.symm.trans hStL)
  rw [hEqM, hEqDepM] at hXtzEq
  rw [hEqL] at hSumEq
  refine ⟨stM, stL, depM, depL, hStM, hStL, hDepM, hDepL,
    fun hInitZero hActsNil hPairM hPairL hPoolEq ↦ ?_⟩
  have hPendNil : pendingActsTo bstate caddrMain stM.lqtAddress = [] :=
    pendingActsTo_of_outgoingActs_nil hActsNil
  have h1 := hXtzEq hInitZero hActsNil
  have h2 := hLqtEq hPairM hPairL hPoolEq hPendNil
  exact ⟨h1, h2, h2.trans hSumEq⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness & Sharpness -/

/-- Simple concrete FA2 token contract used to construct an unconditional three-contract
execution trace witness for Dexter2 (`Dexter2CPMM` + `Dexter2FA12` + FA2 token). -/
@[expose]
def simpleFA2Contract : Contract (Cslib.FinFun Address ℕ) FA2Msg (Cslib.FinFun Address ℕ) where
  init _ _ setup := some setup
  receive _ _ st
    | some (.balanceOf reqs cb) =>
      let resps := reqs.map fun r ↦ BalanceOfResponse.mk r (st r.owner)
      let op := ActionBody.call cb 0
        (Serializable.serialize (FA2ReceiverMsg.receiveBalanceOfParam (Msg' := DexterMsg) resps))
      some (st, [op])
    | some (.transfer ts) =>
      let st' := ts.foldl (fun acc tr ↦
        tr.txs.foldl (fun acc2 d ↦
          let acc3 := acc2.update tr.fromAddr (acc2 tr.fromAddr - d.amount)
          acc3.update d.toAddr (acc3 d.toAddr + d.amount)) acc) st
      some (st', [])
    | none => none

private theorem stepDeploy_typed {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State) (bstate : ChainState)
    {act : Action} {rest : List Action}
    {amt : ℕ} {setup : Setup} {initSt : State} {toAddr : Address}
    (hQueue : bstate.chainStateQueue = act :: rest)
    (hBody : act.actBody = .deploy amt c.toWeakContract (Serializable.serialize setup))
    (hBal : amt ≤ bstate.accountBalance act.actFrom)
    (hIsContract : toAddr.isContract = true)
    (hFresh : bstate.contracts toAddr = none)
    (hInit : c.init bstate.chain
      ⟨act.actOrigin, act.actFrom, toAddr,
        transferBalance bstate.accountBalance act.actFrom toAddr amt toAddr, amt⟩
      setup = some initSt) :
    ChainStep bstate
      (.deploy act.actOrigin act.actFrom toAddr amt c.toWeakContract (Serializable.serialize setup))
      { bstate with
        accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
        contracts := Function.update bstate.contracts toAddr (some c.toWeakContract)
        contractStates := Function.update bstate.contractStates toAddr
          (some (Serializable.serialize initSt))
        chainStateQueue := rest } :=
  ChainStep.stepDeploy hQueue hBody hBal hIsContract hFresh (by
    rw [Contract.toWeakContract_init_eq]
    simp [hInit])

private theorem stepCall_typed {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State) (bstate : ChainState)
    {act : Action} {rest : List Action}
    {toAddr : Address} {amt : ℕ} {msgOpt : Option Msg}
    {st newSt : State} {newBodies : List ActionBody}
    (hQueue : bstate.chainStateQueue = act :: rest)
    (hTarget : act.actBody.toCallTarget? = some (toAddr, amt, serializeOpt msgOpt))
    (hBal : amt ≤ bstate.accountBalance act.actFrom)
    (hContract : bstate.contracts toAddr = some c.toWeakContract)
    (hState : bstate.contractStates toAddr = some (Serializable.serialize st))
    (hRecv : c.receive bstate.chain
      ⟨act.actOrigin, act.actFrom, toAddr,
        transferBalance bstate.accountBalance act.actFrom toAddr amt toAddr, amt⟩
      st msgOpt = some (newSt, newBodies)) :
    ChainStep bstate (.call act.actOrigin act.actFrom toAddr amt (serializeOpt msgOpt))
      { bstate with
        accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
        contractStates := Function.update bstate.contractStates toAddr
          (some (Serializable.serialize newSt))
        chainStateQueue := newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest } :=
  ChainStep.stepCall hQueue hTarget hBal hContract hState (by
    rw [Contract.toWeakContract_receive_eq]
    simp [hRecv])

private def mkBal (bU bM : ℕ) : Address → ℕ
  | .user 1 => bU
  | .contract 1 => bM
  | _ => 0

private def mkMap3 {α : Type} (v1 v2 v3 : Option α) : Address → Option α
  | .contract 1 => v1
  | .contract 2 => v2
  | .contract 3 => v3
  | _ => none

private theorem creditBalance_empty_eq_mkBal (r : ℕ) :
    creditBalance emptyState.accountBalance (.user 1) r = mkBal r 0 := by
  funext a
  rw [creditBalance_apply]
  rcases a with (_ | _ | _) | (_ | _ | _) <;> simp [mkBal]

private theorem transferBalance_mkBal_zero (bU bM : ℕ) (src dst : Address) :
    transferBalance (mkBal bU bM) src dst 0 = mkBal bU bM :=
  transferBalance_zero (mkBal bU bM) src dst

private theorem transferBalance_mkBal_u1_to_c1 {bU bM amt bU' bM' : ℕ}
    (hU : bU - amt = bU') (hM : bM + amt = bM') :
    transferBalance (mkBal bU bM) (.user 1) (.contract 1) amt = mkBal bU' bM' := by
  subst hU; subst hM
  funext a
  rw [transferBalance_apply]
  rcases a with (_ | _ | _) | (_ | _ | _) <;> simp [mkBal]

private theorem transferBalance_mkBal_c1_to_u1 {bU bM amt bU' bM' : ℕ}
    (hU : bU + amt = bU') (hM : bM - amt = bM') :
    transferBalance (mkBal bU bM) (.contract 1) (.user 1) amt = mkBal bU' bM' := by
  subst hU; subst hM
  funext a
  rw [transferBalance_apply]
  rcases a with (_ | _ | _) | (_ | _ | _) <;> simp [mkBal]

private theorem update_mkMap3_1 {α : Type} (v1 v1' v2 v3 : Option α) :
    Function.update (mkMap3 v1 v2 v3) (.contract 1) v1' = mkMap3 v1' v2 v3 := by
  funext a
  rcases a with n | (_ | _ | _ | _ | n) <;> simp [Function.update, mkMap3]

private theorem update_mkMap3_2 {α : Type} (v1 v2 v2' v3 : Option α) :
    Function.update (mkMap3 v1 v2 v3) (.contract 2) v2' = mkMap3 v1 v2' v3 := by
  funext a
  rcases a with n | (_ | _ | _ | _ | n) <;> simp [Function.update, mkMap3]

private theorem update_mkMap3_3 {α : Type} (v1 v2 v3 v3' : Option α) :
    Function.update (mkMap3 v1 v2 v3) (.contract 3) v3' = mkMap3 v1 v2 v3' := by
  funext a
  rcases a with n | (_ | _ | _ | _ | n) <;> simp [Function.update, mkMap3]

private theorem mkMap3_empty {α : Type} : (fun _ : Address ↦ (none : Option α)) =
    mkMap3 none none none := by
  funext a
  rcases a with n | (_ | _ | _ | _ | n) <;> rfl

private theorem step_to {s₁ s₂ s₂' : ChainState} {μ : ChainStepLabel}
    (h : ChainStep s₁ μ s₂) (heq : s₂ = s₂') : ChainStep s₁ μ s₂' := heq ▸ h

private def wU1 : Address := .user 1
private def wCMain : Address := .contract 1
private def wCLqt : Address := .contract 2
private def wCTok : Address := .contract 3
private def wCh1 : Chain := ⟨1, 10, 0⟩
private def wSetupMain : CpmmSetup := ⟨1000, wU1, wCTok, 0, none⟩
private def wSetupLqt : LqtSetup := ⟨wCMain, wU1, 1000⟩
private def wSetupTok : Cslib.FinFun Address ℕ :=
  ((emptyFinFun Address).update wCMain 2000).update wU1 5000
private def wHdr1 : BlockHeader := ⟨1, 10, 0, wU1, 10000⟩
private def wStM0 : CpmmState := ⟨0, 0, 1000, false, false, wU1, wCTok, 0, .contract 0, false⟩
private def wStM1 : CpmmState := ⟨0, 0, 1000, false, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStM2 : CpmmState := ⟨0, 1000, 1000, false, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStM3 : CpmmState := ⟨0, 1000, 1000, true, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStM4 : CpmmState := ⟨2000, 1000, 1000, false, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStM5 : CpmmState := ⟨3000, 1500, 1500, false, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStM6 : CpmmState := ⟨2502, 1800, 1500, false, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStM7 : CpmmState := ⟨2002, 1440, 1200, false, false, wU1, wCTok, 0, wCLqt, true⟩
private def wStL0 : LqtState :=
  ⟨(emptyFinFun Address).update wU1 1000, emptyFinFun (Address × Address), wCMain, 1000⟩
private def wStL1 : LqtState :=
  ⟨wStL0.tokens.update wU1 1500, wStL0.allowances, wCMain, 1500⟩
private def wStL2 : LqtState :=
  ⟨wStL1.tokens.update wU1 1200, wStL1.allowances, wCMain, 1200⟩
private def wStT1 : Cslib.FinFun Address ℕ :=
  let t := wSetupTok.update wU1 (wSetupTok wU1 - 1000)
  t.update wCMain (t wCMain + 1000)
private def wStT2 : Cslib.FinFun Address ℕ :=
  let t := wStT1.update wCMain (wStT1 wCMain - 498)
  t.update wU1 (t wU1 + 498)
private def wStT3 : Cslib.FinFun Address ℕ :=
  let t := wStT2.update wCMain (wStT2 wCMain - 500)
  t.update wU1 (t wU1 + 500)
private def wWcM : WeakContract := dexter2CpmmContract.toWeakContract
private def wWcL : WeakContract := dexter2FA12Contract.toWeakContract
private def wWcT : WeakContract := simpleFA2Contract.toWeakContract
private def wCs0 : Address → Option WeakContract := mkMap3 none none none
private def wCs1 : Address → Option WeakContract := mkMap3 (some wWcM) none none
private def wCs2 : Address → Option WeakContract := mkMap3 (some wWcM) (some wWcL) none
private def wCs3 : Address → Option WeakContract := mkMap3 (some wWcM) (some wWcL) (some wWcT)
private def wActDepMain : Action := ⟨wU1, wU1, .deploy 0 wWcM (Serializable.serialize wSetupMain)⟩
private def wActDepLqt : Action := ⟨wU1, wU1, .deploy 0 wWcL (Serializable.serialize wSetupLqt)⟩
private def wActDepTok : Action := ⟨wU1, wU1, .deploy 0 wWcT (Serializable.serialize wSetupTok)⟩
private def wActSetLqt : Action := ⟨wU1, wU1, .call wCMain 0
  (Serializable.serialize (FA2ReceiverMsg.otherMsg (DexterMsg.setLqtAddress wCLqt)))⟩
private def wActFundXtz : Action := ⟨wU1, wU1, .transfer wCMain 1000⟩
private def wActUpdPool : Action := ⟨wU1, wU1, .call wCMain 0
  (Serializable.serialize (FA2ReceiverMsg.otherMsg DexterMsg.updateTokenPool))⟩
private def wActAddLiq : Action := ⟨wU1, wU1, .call wCMain 500
  (Serializable.serialize (FA2ReceiverMsg.otherMsg
    (DexterMsg.addLiquidity ⟨wU1, 1, 2000, 100⟩)))⟩
private def wActSwap : Action := ⟨wU1, wU1, .call wCMain 300
  (Serializable.serialize (FA2ReceiverMsg.otherMsg
    (DexterMsg.xtzToToken ⟨wU1, 1, 100⟩)))⟩
private def wActRemLiq : Action := ⟨wU1, wU1, .call wCMain 0
  (Serializable.serialize (FA2ReceiverMsg.otherMsg
    (DexterMsg.removeLiquidity ⟨wU1, 300, 1, 1, 100⟩)))⟩
private def wActBalOf : Action := ⟨wU1, wCMain, .call wCTok 0
  (Serializable.serialize (FA2Msg.balanceOf [⟨wCMain, 0⟩] wCMain))⟩
private def wActBalCb : Action := ⟨wU1, wCTok, .call wCMain 0
  (Serializable.serialize
    (FA2ReceiverMsg.receiveBalanceOfParam (Msg' := DexterMsg) [⟨⟨wCMain, 0⟩, 2000⟩]))⟩
private def wActTok1 : Action := ⟨wU1, wCMain, tokenTransferOp wStM4 wU1 wCMain 1000⟩
private def wActMob1 : Action := ⟨wU1, wCMain, mintOrBurnOp wStM4 500 wU1⟩
private def wActTok2 : Action := ⟨wU1, wCMain, tokenTransferOp wStM5 wCMain wU1 498⟩
private def wActMob2 : Action := ⟨wU1, wCMain, mintOrBurnOp wStM6 (-300) wU1⟩
private def wActTok3 : Action := ⟨wU1, wCMain, tokenTransferOp wStM6 wCMain wU1 500⟩
private def wActXtz3 : Action := ⟨wU1, wCMain, .transfer wU1 360⟩
private def wS1 : ChainState := ⟨wCh1, mkBal 10000 0, wCs0, mkMap3 none none none,
  [wActDepMain, wActDepLqt, wActDepTok, wActSetLqt, wActFundXtz, wActUpdPool,
   wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS2 : ChainState := ⟨wCh1, mkBal 10000 0, wCs1,
  mkMap3 (some (Serializable.serialize wStM0)) none none,
  [wActDepLqt, wActDepTok, wActSetLqt, wActFundXtz, wActUpdPool, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS3 : ChainState := ⟨wCh1, mkBal 10000 0, wCs2,
  mkMap3 (some (Serializable.serialize wStM0)) (some (Serializable.serialize wStL0)) none,
  [wActDepTok, wActSetLqt, wActFundXtz, wActUpdPool, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS4 : ChainState := ⟨wCh1, mkBal 10000 0, wCs3,
  mkMap3 (some (Serializable.serialize wStM0)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActSetLqt, wActFundXtz, wActUpdPool, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS5 : ChainState := ⟨wCh1, mkBal 10000 0, wCs3,
  mkMap3 (some (Serializable.serialize wStM1)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActFundXtz, wActUpdPool, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS6 : ChainState := ⟨wCh1, mkBal 9000 1000, wCs3,
  mkMap3 (some (Serializable.serialize wStM2)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActUpdPool, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS7 : ChainState := ⟨wCh1, mkBal 9000 1000, wCs3,
  mkMap3 (some (Serializable.serialize wStM3)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActBalOf, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS8 : ChainState := ⟨wCh1, mkBal 9000 1000, wCs3,
  mkMap3 (some (Serializable.serialize wStM3)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActBalCb, wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS9 : ChainState := ⟨wCh1, mkBal 9000 1000, wCs3,
  mkMap3 (some (Serializable.serialize wStM4)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActAddLiq, wActSwap, wActRemLiq]⟩
private def wS10 : ChainState := ⟨wCh1, mkBal 8500 1500, wCs3,
  mkMap3 (some (Serializable.serialize wStM5)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wSetupTok)),
  [wActTok1, wActMob1, wActSwap, wActRemLiq]⟩
private def wS11 : ChainState := ⟨wCh1, mkBal 8500 1500, wCs3,
  mkMap3 (some (Serializable.serialize wStM5)) (some (Serializable.serialize wStL0))
    (some (Serializable.serialize wStT1)),
  [wActMob1, wActSwap, wActRemLiq]⟩
private def wS12 : ChainState := ⟨wCh1, mkBal 8500 1500, wCs3,
  mkMap3 (some (Serializable.serialize wStM5)) (some (Serializable.serialize wStL1))
    (some (Serializable.serialize wStT1)),
  [wActSwap, wActRemLiq]⟩
private def wS13 : ChainState := ⟨wCh1, mkBal 8200 1800, wCs3,
  mkMap3 (some (Serializable.serialize wStM6)) (some (Serializable.serialize wStL1))
    (some (Serializable.serialize wStT1)),
  [wActTok2, wActRemLiq]⟩
private def wS14 : ChainState := ⟨wCh1, mkBal 8200 1800, wCs3,
  mkMap3 (some (Serializable.serialize wStM6)) (some (Serializable.serialize wStL1))
    (some (Serializable.serialize wStT2)),
  [wActRemLiq]⟩
private def wS15 : ChainState := ⟨wCh1, mkBal 8200 1800, wCs3,
  mkMap3 (some (Serializable.serialize wStM7)) (some (Serializable.serialize wStL1))
    (some (Serializable.serialize wStT2)),
  [wActMob2, wActTok3, wActXtz3]⟩
private def wS16 : ChainState := ⟨wCh1, mkBal 8200 1800, wCs3,
  mkMap3 (some (Serializable.serialize wStM7)) (some (Serializable.serialize wStL2))
    (some (Serializable.serialize wStT2)),
  [wActTok3, wActXtz3]⟩
private def wS17 : ChainState := ⟨wCh1, mkBal 8200 1800, wCs3,
  mkMap3 (some (Serializable.serialize wStM7)) (some (Serializable.serialize wStL2))
    (some (Serializable.serialize wStT3)),
  [wActXtz3]⟩
private def wS18 : ChainState := ⟨wCh1, mkBal 8560 1440, wCs3,
  mkMap3 (some (Serializable.serialize wStM7)) (some (Serializable.serialize wStL2))
    (some (Serializable.serialize wStT3)), []⟩

private def wTraceLabels1 : List ChainStepLabel :=
  [.block wHdr1 wS1.chainStateQueue,
   .deploy wU1 wU1 wCMain 0 wWcM (Serializable.serialize wSetupMain),
   .deploy wU1 wU1 wCLqt 0 wWcL (Serializable.serialize wSetupLqt),
   .deploy wU1 wU1 wCTok 0 wWcT (Serializable.serialize wSetupTok),
   .call wU1 wU1 wCMain 0
     (serializeOpt (some (FA2ReceiverMsg.otherMsg (DexterMsg.setLqtAddress wCLqt)))),
   .call wU1 wU1 wCMain 1000 (serializeOpt (Msg := CpmmMsg) none),
   .call wU1 wU1 wCMain 0
     (serializeOpt (some (FA2ReceiverMsg.otherMsg DexterMsg.updateTokenPool))),
   .call wU1 wCMain wCTok 0
     (serializeOpt (some (FA2Msg.balanceOf [⟨wCMain, 0⟩] wCMain))),
   .call wU1 wCTok wCMain 0
     (serializeOpt (some (FA2ReceiverMsg.receiveBalanceOfParam (Msg' := DexterMsg)
       [⟨⟨wCMain, 0⟩, 2000⟩])))]

private def wTraceLabels2 : List ChainStepLabel :=
  [.call wU1 wU1 wCMain 500
     (serializeOpt (some (FA2ReceiverMsg.otherMsg (DexterMsg.addLiquidity ⟨wU1, 1, 2000, 100⟩)))),
   .call wU1 wCMain wCTok 0
     (serializeOpt (some (FA2Msg.transfer [⟨wU1, [⟨wCMain, 0, 1000⟩]⟩]))),
   .call wU1 wCMain wCLqt 0
     (serializeOpt (some (LqtMsg.mintOrBurn ⟨500, wU1⟩))),
   .call wU1 wU1 wCMain 300
     (serializeOpt (some (FA2ReceiverMsg.otherMsg (DexterMsg.xtzToToken ⟨wU1, 1, 100⟩)))),
   .call wU1 wCMain wCTok 0
     (serializeOpt (some (FA2Msg.transfer [⟨wCMain, [⟨wU1, 0, 498⟩]⟩]))),
   .call wU1 wU1 wCMain 0
     (serializeOpt (some (FA2ReceiverMsg.otherMsg
       (DexterMsg.removeLiquidity ⟨wU1, 300, 1, 1, 100⟩)))),
   .call wU1 wCMain wCLqt 0
     (serializeOpt (some (LqtMsg.mintOrBurn ⟨-300, wU1⟩))),
   .call wU1 wCMain wCTok 0
     (serializeOpt (some (FA2Msg.transfer [⟨wCMain, [⟨wU1, 0, 500⟩]⟩]))),
   .transfer wU1 wCMain wU1 360]

private theorem wTrace_part1 : ChainTrace emptyState wTraceLabels1 wS9 := by
  have hTokMain : wSetupTok wCMain = 2000 := by
    simp [wSetupTok, Cslib.FinFun.update_apply, wCMain, wU1]
  have hs1 : ChainStep emptyState (.block wHdr1 wS1.chainStateQueue) wS1 :=
    step_to (ChainStep.stepBlock rfl rfl (by decide) (by decide) (by decide) rfl (by
      intro a ha
      simp only [wS1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩))
      (ChainState.ext rfl (creditBalance_empty_eq_mkBal 10000) mkMap3_empty mkMap3_empty rfl)
  have hs2 : ChainStep wS1
      (.deploy wU1 wU1 wCMain 0 wWcM (Serializable.serialize wSetupMain)) wS2 :=
    step_to (stepDeploy_typed dexter2CpmmContract wS1 (toAddr := wCMain) (initSt := wStM0)
      rfl rfl (by decide) rfl rfl rfl)
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) (update_mkMap3_1 ..) (update_mkMap3_1 ..)
        rfl)
  have hs3 : ChainStep wS2
      (.deploy wU1 wU1 wCLqt 0 wWcL (Serializable.serialize wSetupLqt)) wS3 :=
    step_to (stepDeploy_typed dexter2FA12Contract wS2 (toAddr := wCLqt) (initSt := wStL0)
      rfl rfl (by decide) rfl rfl rfl)
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) (update_mkMap3_2 ..) (update_mkMap3_2 ..)
        rfl)
  have hs4 : ChainStep wS3
      (.deploy wU1 wU1 wCTok 0 wWcT (Serializable.serialize wSetupTok)) wS4 :=
    step_to (stepDeploy_typed simpleFA2Contract wS3 (toAddr := wCTok) (initSt := wSetupTok)
      rfl rfl (by decide) rfl rfl rfl)
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) (update_mkMap3_3 ..) (update_mkMap3_3 ..)
        rfl)
  have hs5 : ChainStep wS4 (.call wU1 wU1 wCMain 0
      (serializeOpt (some (FA2ReceiverMsg.otherMsg (DexterMsg.setLqtAddress wCLqt))))) wS5 :=
    step_to (stepCall_typed dexter2CpmmContract wS4 (st := wStM0) (newSt := wStM1) (newBodies := [])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_setLqtAddress, setLqtAddress_correct]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_1 ..) rfl)
  have hs6 : ChainStep wS5 (.call wU1 wU1 wCMain 1000 (serializeOpt (Msg := CpmmMsg) none)) wS6 :=
    step_to (stepCall_typed dexter2CpmmContract wS5 (msgOpt := none)
      (st := wStM1) (newSt := wStM2) (newBodies := [])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_none, defaultEntrypoint_correct]
        exact ⟨rfl, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_u1_to_c1 (by decide) (by decide))
        rfl (update_mkMap3_1 ..) rfl)
  have hs7 : ChainStep wS6 (.call wU1 wU1 wCMain 0
      (serializeOpt (some (FA2ReceiverMsg.otherMsg DexterMsg.updateTokenPool)))) wS7 :=
    step_to (stepCall_typed dexter2CpmmContract wS6 (st := wStM2) (newSt := wStM3)
      (newBodies := [wActBalOf.actBody]) rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_updateTokenPool, updateTokenPool_correct]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_1 ..) rfl)
  have hs8 : ChainStep wS7 (.call wU1 wCMain wCTok 0
      (serializeOpt (some (FA2Msg.balanceOf [⟨wCMain, 0⟩] wCMain)))) wS8 :=
    step_to (stepCall_typed simpleFA2Contract wS7 (st := wSetupTok) (newSt := wSetupTok)
      (newBodies := [wActBalCb.actBody]) rfl rfl (by decide) rfl rfl
      (by simp [simpleFA2Contract, hTokMain, wActBalCb, wActBalOf]))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_3 ..) rfl)
  have hs9 : ChainStep wS8 (.call wU1 wCTok wCMain 0
      (serializeOpt (some (FA2ReceiverMsg.receiveBalanceOfParam (Msg' := DexterMsg)
        [⟨⟨wCMain, 0⟩, 2000⟩])))) wS9 :=
    step_to (stepCall_typed dexter2CpmmContract wS8 (st := wStM3) (newSt := wStM4) (newBodies := [])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_balanceOf, updateTokenPoolInternal_correct]
        exact ⟨rfl, rfl, rfl, ⟨⟨wCMain, 0⟩, 2000⟩, [], rfl, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_1 ..) rfl)
  exact Cslib.LTS.MTr.stepL hs1 <| Cslib.LTS.MTr.stepL hs2 <| Cslib.LTS.MTr.stepL hs3 <|
    Cslib.LTS.MTr.stepL hs4 <| Cslib.LTS.MTr.stepL hs5 <| Cslib.LTS.MTr.stepL hs6 <|
    Cslib.LTS.MTr.stepL hs7 <| Cslib.LTS.MTr.stepL hs8 <| Cslib.LTS.MTr.single _ hs9

private theorem wTrace_part2 : ChainTrace wS9 wTraceLabels2 wS18 := by
  have hs10 : ChainStep wS9 (.call wU1 wU1 wCMain 500
      (serializeOpt (some (FA2ReceiverMsg.otherMsg
        (DexterMsg.addLiquidity ⟨wU1, 1, 2000, 100⟩))))) wS10 :=
    step_to (stepCall_typed dexter2CpmmContract wS9 (st := wStM4) (newSt := wStM5)
      (newBodies := [wActTok1.actBody, wActMob1.actBody])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_addLiquidity, addLiquidity_correct]
        exact ⟨rfl, by decide, rfl, by decide, by decide, by decide, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_u1_to_c1 (by decide) (by decide))
        rfl (update_mkMap3_1 ..) rfl)
  have hs11 : ChainStep wS10 (.call wU1 wCMain wCTok 0
      (serializeOpt (some (FA2Msg.transfer [⟨wU1, [⟨wCMain, 0, 1000⟩]⟩])))) wS11 :=
    step_to (stepCall_typed simpleFA2Contract wS10 (st := wSetupTok) (newSt := wStT1)
      (newBodies := []) rfl rfl (by decide) rfl rfl
      (by simp [simpleFA2Contract, wStT1, wActTok1]))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_3 ..) rfl)
  have hs12 : ChainStep wS11 (.call wU1 wCMain wCLqt 0
      (serializeOpt (some (LqtMsg.mintOrBurn ⟨500, wU1⟩)))) wS12 :=
    step_to (stepCall_typed dexter2FA12Contract wS11 (st := wStL0) (newSt := wStL1)
      (newBodies := []) rfl rfl (by decide) rfl rfl (by
        rw [dexter2FA12Contract_receive_mintOrBurn, lqtMintOrBurn_correct]
        refine ⟨rfl, rfl, by simp [wStL0], by decide, rfl, ?_⟩
        simp [wStL1, wStL0]))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_2 ..) rfl)
  have hs13 : ChainStep wS12 (.call wU1 wU1 wCMain 300
      (serializeOpt (some (FA2ReceiverMsg.otherMsg
        (DexterMsg.xtzToToken ⟨wU1, 1, 100⟩))))) wS13 :=
    step_to (stepCall_typed dexter2CpmmContract wS12 (st := wStM5) (newSt := wStM6)
      (newBodies := [wActTok2.actBody]) rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_xtzToToken, xtzToToken_correct]
        exact ⟨rfl, by decide, by decide, by decide, by decide, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_u1_to_c1 (by decide) (by decide))
        rfl (update_mkMap3_1 ..) rfl)
  have hs14 : ChainStep wS13 (.call wU1 wCMain wCTok 0
      (serializeOpt (some (FA2Msg.transfer [⟨wCMain, [⟨wU1, 0, 498⟩]⟩])))) wS14 :=
    step_to (stepCall_typed simpleFA2Contract wS13 (st := wStT1) (newSt := wStT2) (newBodies := [])
      rfl rfl (by decide) rfl rfl (by simp [simpleFA2Contract, wStT2, wActTok2]))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_3 ..) rfl)
  have hs15 : ChainStep wS14 (.call wU1 wU1 wCMain 0
      (serializeOpt (some (FA2ReceiverMsg.otherMsg
        (DexterMsg.removeLiquidity ⟨wU1, 300, 1, 1, 100⟩))))) wS15 :=
    step_to (stepCall_typed dexter2CpmmContract wS14 (st := wStM6) (newSt := wStM7)
      (newBodies := [wActMob2.actBody, wActTok3.actBody, wActXtz3.actBody])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_removeLiquidity, removeLiquidity_correct]
        exact ⟨rfl, by decide, rfl, rfl, by decide, by decide, by decide, by decide,
          by decide, by decide, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_1 ..) rfl)
  have hs16 : ChainStep wS15 (.call wU1 wCMain wCLqt 0
      (serializeOpt (some (LqtMsg.mintOrBurn ⟨-300, wU1⟩)))) wS16 :=
    step_to (stepCall_typed dexter2FA12Contract wS15 (st := wStL1) (newSt := wStL2)
      (newBodies := []) rfl rfl (by decide) rfl rfl (by
        rw [dexter2FA12Contract_receive_mintOrBurn, lqtMintOrBurn_correct]
        refine ⟨rfl, rfl, by simp [wStL1], by decide, rfl, ?_⟩
        simp [wStL2, wStL1]))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_2 ..) rfl)
  have hs17 : ChainStep wS16 (.call wU1 wCMain wCTok 0
      (serializeOpt (some (FA2Msg.transfer [⟨wCMain, [⟨wU1, 0, 500⟩]⟩])))) wS17 :=
    step_to (stepCall_typed simpleFA2Contract wS16 (st := wStT2) (newSt := wStT3) (newBodies := [])
      rfl rfl (by decide) rfl rfl (by simp [simpleFA2Contract, wStT3, wActTok3]))
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) rfl (update_mkMap3_3 ..) rfl)
  have hs18 : ChainStep wS17 (.transfer wU1 wCMain wU1 360) wS18 :=
    step_to (ChainStep.stepTransfer (bstate := wS17) rfl rfl rfl rfl (by decide))
      (ChainState.ext rfl (transferBalance_mkBal_c1_to_u1 (by decide) (by decide)) rfl rfl rfl)
  exact Cslib.LTS.MTr.stepL hs10 <| Cslib.LTS.MTr.stepL hs11 <| Cslib.LTS.MTr.stepL hs12 <|
    Cslib.LTS.MTr.stepL hs13 <| Cslib.LTS.MTr.stepL hs14 <| Cslib.LTS.MTr.stepL hs15 <|
    Cslib.LTS.MTr.stepL hs16 <| Cslib.LTS.MTr.stepL hs17 <| Cslib.LTS.MTr.single _ hs18

/-- **Unconditional Joint Non-Vacuity Witness**: constructs a concrete, multi-contract,
multi-step reachable `ChainTrace` deploying `Dexter2CPMM`, `Dexter2FA12`, and `simpleFA2Contract`,
pairing them via `setLqtAddress`, funding tez via `default`, syncing `tokenPool` via
`updateTokenPool` + callback, executing `addLiquidity` (`+500` lqt minted), `xtzToToken`
(strictly increasing `xtzPool * tokenPool`), and `removeLiquidity` (`-300` lqt burned), arriving
at a settled non-degenerate state (`xtzPool = 1440`, `tokenPool = 2002`, `lqtTotal = 1200 =
totalSupply`, two executed inter-contract `mintOrBurn` calls) satisfying all hypotheses of
Theorems 1, 2, 3, 4, and `lqt_pool_correct_lqt_fa12` simultaneously. -/
theorem dexter2_joint_nonvacuity_witness :
    ∃ (μs : List ChainStepLabel) (bstate : ChainState)
      (caddrMain caddrLqt : Address)
      (stateMain : CpmmState) (stateLqt : LqtState)
      (depMain : DeploymentInfo CpmmSetup) (depLqt : DeploymentInfo LqtSetup),
      ChainTrace emptyState μs bstate ∧
      bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract ∧
      bstate.contracts caddrLqt = some dexter2FA12Contract.toWeakContract ∧
      contractState bstate caddrMain = some stateMain ∧
      contractState bstate caddrLqt = some stateLqt ∧
      deploymentInfo CpmmSetup μs caddrMain = some depMain ∧
      deploymentInfo LqtSetup μs caddrLqt = some depLqt ∧
      depMain.deploymentAmount = 0 ∧
      outgoingActs bstate caddrMain = [] ∧
      stateMain.lqtAddress = caddrLqt ∧
      stateLqt.admin = caddrMain ∧
      depMain.deploymentSetup.lqtTotal = depLqt.deploymentSetup.initialPool ∧
      stateMain.xtzPool = 1440 ∧
      stateMain.tokenPool = 2002 ∧
      stateMain.lqtTotal = 1200 ∧
      stateLqt.totalSupply = 1200 ∧
      (incomingCallsFrom LqtMsg μs caddrMain caddrLqt).length = 2 := by
  refine ⟨wTraceLabels1 ++ wTraceLabels2, wS18, wCMain, wCLqt, wStM7, wStL2,
    ⟨wU1, wU1, 0, wSetupMain⟩, ⟨wU1, wU1, 0, wSetupLqt⟩,
    Cslib.LTS.MTr.comp blockchainLTS wTrace_part1 wTrace_part2,
    rfl, rfl,
    contractState_eq_some_serialize rfl,
    contractState_eq_some_serialize rfl,
    by rw [deploymentInfo_eq_bind]; simp [wTraceLabels1, wCMain],
    by rw [deploymentInfo_eq_bind]; simp [wTraceLabels1, wCMain, wCLqt],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [wTraceLabels1, wTraceLabels2, wCMain, wCLqt, wCTok]⟩

/-- **Hypothesis Sharpness for Theorem 2**: dropping `x = 0` (`deploymentAmount = 0`) breaks
`xtzPool = balance` — deploying `Dexter2CPMM` with `100` tez leaves `xtzPool = 0 ≠ 100 = balance`
with an empty pending queue. -/
theorem theorem2_sharpness_nonzero_init :
    ∃ (μs : List ChainStepLabel) (bstate : ChainState) (caddrMain : Address)
      (state : CpmmState) (depinfo : DeploymentInfo CpmmSetup),
      ChainTrace emptyState μs bstate ∧
      bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract ∧
      contractState bstate caddrMain = some state ∧
      deploymentInfo CpmmSetup μs caddrMain = some depinfo ∧
      outgoingActs bstate caddrMain = [] ∧
      depinfo.deploymentAmount = 100 ∧
      state.xtzPool ≠ bstate.accountBalance caddrMain := by
  let u1 := Address.user 1
  let cMain := Address.contract 1
  let ch1 : Chain := ⟨1, 10, 0⟩
  let setupMain : CpmmSetup := ⟨1000, u1, Address.contract 3, 0, none⟩
  let stM0 : CpmmState := ⟨0, 0, 1000, false, false, u1, Address.contract 3, 0,
    Address.contract 0, false⟩
  let hdr1 : BlockHeader := ⟨1, 10, 0, u1, 500⟩
  let actDep : Action := ⟨u1, u1, .deploy 100 dexter2CpmmContract.toWeakContract
    (Serializable.serialize setupMain)⟩
  let s1 : ChainState := ⟨ch1, mkBal 500 0, mkMap3 none none none, mkMap3 none none none, [actDep]⟩
  let s2 : ChainState := ⟨ch1, mkBal 400 100,
    mkMap3 (some dexter2CpmmContract.toWeakContract) none none,
    mkMap3 (some (Serializable.serialize stM0)) none none, []⟩
  have hs1 : ChainStep emptyState (.block hdr1 [actDep]) s1 :=
    step_to (ChainStep.stepBlock rfl rfl (by decide) (by decide) (by decide) rfl
      (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact ⟨rfl, rfl⟩))
      (ChainState.ext rfl (creditBalance_empty_eq_mkBal 500) mkMap3_empty mkMap3_empty rfl)
  have hs2 : ChainStep s1 (.deploy u1 u1 cMain 100 dexter2CpmmContract.toWeakContract
      (Serializable.serialize setupMain)) s2 :=
    step_to (stepDeploy_typed dexter2CpmmContract s1 (toAddr := cMain) (initSt := stM0)
      rfl rfl (by decide) rfl rfl rfl)
      (ChainState.ext rfl (transferBalance_mkBal_u1_to_c1 (by decide) (by decide))
        (update_mkMap3_1 ..) (update_mkMap3_1 ..) rfl)
  refine ⟨_, s2, cMain, stM0, ⟨u1, u1, 100, setupMain⟩,
    Cslib.LTS.MTr.stepL hs1 (Cslib.LTS.MTr.single _ hs2),
    rfl,
    contractState_eq_some_serialize rfl,
    by rw [deploymentInfo_eq_bind]; simp,
    rfl, rfl, by simp [s2, stM0, mkBal, cMain]⟩

/-- **Hypothesis Sharpness for Theorem 3**: dropping `T = ∅` (`pendingActsTo = []`) breaks
`stateMain.lqtTotal = stateLqt.totalSupply` — immediately after `addLiquidity` executes on
`Dexter2CPMM` and before the emitted `mintOrBurn` call executes on `Dexter2FA12`, the contracts
are paired with equal initial pools yet `lqtTotal = 1500 ≠ 1000 = totalSupply`. -/
theorem theorem3_sharpness_pending_tx :
    ∃ (μs : List ChainStepLabel) (bstate : ChainState)
      (caddrMain caddrLqt : Address)
      (stateMain : CpmmState) (stateLqt : LqtState)
      (depMain : DeploymentInfo CpmmSetup) (depLqt : DeploymentInfo LqtSetup),
      ChainTrace emptyState μs bstate ∧
      bstate.contracts caddrMain = some dexter2CpmmContract.toWeakContract ∧
      bstate.contracts caddrLqt = some dexter2FA12Contract.toWeakContract ∧
      contractState bstate caddrMain = some stateMain ∧
      contractState bstate caddrLqt = some stateLqt ∧
      deploymentInfo CpmmSetup μs caddrMain = some depMain ∧
      deploymentInfo LqtSetup μs caddrLqt = some depLqt ∧
      stateMain.lqtAddress = caddrLqt ∧
      stateLqt.admin = caddrMain ∧
      depMain.deploymentSetup.lqtTotal = depLqt.deploymentSetup.initialPool ∧
      pendingActsTo bstate caddrMain stateMain.lqtAddress ≠ [] ∧
      stateMain.lqtTotal ≠ stateLqt.totalSupply := by
  let u1 := Address.user 1
  let cMain := Address.contract 1
  let cLqt := Address.contract 2
  let cTok := Address.contract 3
  let ch1 : Chain := ⟨1, 10, 0⟩
  let setupMain : CpmmSetup := ⟨1000, u1, cTok, 0, some cLqt⟩
  let setupLqt : LqtSetup := ⟨cMain, u1, 1000⟩
  let stM0 : CpmmState := ⟨0, 0, 1000, false, false, u1, cTok, 0, cLqt, true⟩
  let stM1 : CpmmState := { stM0 with xtzPool := 1000 }
  let stM2 : CpmmState := { stM1 with lqtTotal := 1500, xtzPool := 1500 }
  let stL0 : LqtState :=
    ⟨(emptyFinFun Address).update u1 1000, emptyFinFun (Address × Address), cMain, 1000⟩
  let hdr1 : BlockHeader := ⟨1, 10, 0, u1, 5000⟩
  let wcM := dexter2CpmmContract.toWeakContract
  let wcL := dexter2FA12Contract.toWeakContract
  let actDepMain : Action := ⟨u1, u1, .deploy 0 wcM (Serializable.serialize setupMain)⟩
  let actDepLqt : Action := ⟨u1, u1, .deploy 0 wcL (Serializable.serialize setupLqt)⟩
  let actFundXtz : Action := ⟨u1, u1, .transfer cMain 1000⟩
  let actAddLiq : Action := ⟨u1, u1, .call cMain 500
    (Serializable.serialize (FA2ReceiverMsg.otherMsg
      (DexterMsg.addLiquidity ⟨u1, 1, 2000, 100⟩)))⟩
  let actTok : Action := ⟨u1, cMain, tokenTransferOp stM1 u1 cMain 0⟩
  let actMob : Action := ⟨u1, cMain, mintOrBurnOp stM1 500 u1⟩
  let s1 : ChainState := ⟨ch1, mkBal 5000 0, mkMap3 none none none, mkMap3 none none none,
    [actDepMain, actDepLqt, actFundXtz, actAddLiq]⟩
  let s2 : ChainState := ⟨ch1, mkBal 5000 0, mkMap3 (some wcM) none none,
    mkMap3 (some (Serializable.serialize stM0)) none none, [actDepLqt, actFundXtz, actAddLiq]⟩
  let s3 : ChainState := ⟨ch1, mkBal 5000 0, mkMap3 (some wcM) (some wcL) none,
    mkMap3 (some (Serializable.serialize stM0)) (some (Serializable.serialize stL0)) none,
    [actFundXtz, actAddLiq]⟩
  let s4 : ChainState := ⟨ch1, mkBal 4000 1000, mkMap3 (some wcM) (some wcL) none,
    mkMap3 (some (Serializable.serialize stM1)) (some (Serializable.serialize stL0)) none,
    [actAddLiq]⟩
  let s5 : ChainState := ⟨ch1, mkBal 3500 1500, mkMap3 (some wcM) (some wcL) none,
    mkMap3 (some (Serializable.serialize stM2)) (some (Serializable.serialize stL0)) none,
    [actTok, actMob]⟩
  have hs1 : ChainStep emptyState (.block hdr1 s1.chainStateQueue) s1 :=
    step_to (ChainStep.stepBlock rfl rfl (by decide) (by decide) (by decide) rfl (by
      intro a ha
      simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩))
      (ChainState.ext rfl (creditBalance_empty_eq_mkBal 5000) mkMap3_empty mkMap3_empty rfl)
  have hs2 : ChainStep s1 (.deploy u1 u1 cMain 0 wcM (Serializable.serialize setupMain)) s2 :=
    step_to (stepDeploy_typed dexter2CpmmContract s1 (toAddr := cMain) (initSt := stM0)
      rfl rfl (by decide) rfl rfl rfl)
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) (update_mkMap3_1 ..)
        (update_mkMap3_1 ..) rfl)
  have hs3 : ChainStep s2 (.deploy u1 u1 cLqt 0 wcL (Serializable.serialize setupLqt)) s3 :=
    step_to (stepDeploy_typed dexter2FA12Contract s2 (toAddr := cLqt) (initSt := stL0)
      rfl rfl (by decide) rfl rfl rfl)
      (ChainState.ext rfl (transferBalance_mkBal_zero ..) (update_mkMap3_2 ..)
        (update_mkMap3_2 ..) rfl)
  have hs4 : ChainStep s3 (.call u1 u1 cMain 1000 (serializeOpt (Msg := CpmmMsg) none)) s4 :=
    step_to (stepCall_typed dexter2CpmmContract s3 (msgOpt := none)
      (st := stM0) (newSt := stM1) (newBodies := [])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_none, defaultEntrypoint_correct]
        exact ⟨rfl, rfl, rfl⟩))
      (ChainState.ext rfl (transferBalance_mkBal_u1_to_c1 (by decide) (by decide))
        rfl (update_mkMap3_1 ..) rfl)
  have hs5 : ChainStep s4 (.call u1 u1 cMain 500
      (serializeOpt (some (FA2ReceiverMsg.otherMsg
        (DexterMsg.addLiquidity ⟨u1, 1, 2000, 100⟩))))) s5 :=
    step_to (stepCall_typed dexter2CpmmContract s4 (st := stM1) (newSt := stM2)
      (newBodies := [actTok.actBody, actMob.actBody])
      rfl rfl (by decide) rfl rfl (by
        rw [dexter2CpmmContract_receive_addLiquidity, addLiquidity_correct]
        exact ⟨rfl, by decide, rfl, by decide, by decide, by decide,
          by simp [stM1, stM2, stM0], by simp [actTok, actMob, stM1, stM0, actAddLiq]⟩))
      (ChainState.ext rfl (transferBalance_mkBal_u1_to_c1 (by decide) (by decide))
        rfl (update_mkMap3_1 ..) rfl)
  have hTrace : ChainTrace emptyState _ s5 :=
    Cslib.LTS.MTr.stepL hs1 <| Cslib.LTS.MTr.stepL hs2 <| Cslib.LTS.MTr.stepL hs3 <|
    Cslib.LTS.MTr.stepL hs4 <| Cslib.LTS.MTr.single _ hs5
  refine ⟨_, s5, cMain, cLqt, stM2, stL0, ⟨u1, u1, 0, setupMain⟩, ⟨u1, u1, 0, setupLqt⟩, hTrace,
    rfl, rfl,
    contractState_eq_some_serialize rfl,
    contractState_eq_some_serialize rfl,
    by rw [deploymentInfo_eq_bind]; simp [cMain],
    by rw [deploymentInfo_eq_bind]; simp [cMain, cLqt],
    rfl, rfl, rfl,
    by rw [pendingActsTo_eq_filter, outgoingActs_eq_filter_map]
       simp [s5, actTok, actMob, stM2, stM1, stM0, cMain, cLqt, cTok],
    by decide⟩

end Papers.arxiv_2203_08016
