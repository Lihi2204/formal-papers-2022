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

public import Cslib.Foundations.Semantics.LTS.Basic

import Mathlib.Data.List.Perm.Basic

/-!
# ConCert Smart Contract Execution Layer

Formalization of the account-based, message-passing blockchain execution layer from Section 2.2
(`sec:exec-model`) of Nielsen, Annenkov, and Spitters, *Formalising Decentralised Exchanges in Coq*
(`arXiv:2203.08016`), modeled as a labelled transition system (`Cslib.LTS`).

## Main definitions

- `Papers.arxiv_2203_08016.Address`: Partition of addresses into external user accounts and
  smart contract addresses, equipped with a computable linear order.
- `Papers.arxiv_2203_08016.SerializedValue` and `Papers.arxiv_2203_08016.Serializable`:
  Tagged computable serialization for heterogeneous contracts on the same blockchain.
- `Papers.arxiv_2203_08016.Contract`, `Papers.arxiv_2203_08016.WeakContract`, and
  `Papers.arxiv_2203_08016.ActionBody`: Typed (`init`/`receive`) and weakly-typed smart
  contract representations.
- `Papers.arxiv_2203_08016.ChainState`, `Papers.arxiv_2203_08016.ChainStep`,
  `Papers.arxiv_2203_08016.blockchainLTS`, and `Papers.arxiv_2203_08016.ChainTrace`:
  Blockchain execution semantics supporting arbitrary action-queue permutations (subsuming both
  depth-first and breadth-first execution orders).

## Main results

- `Papers.arxiv_2203_08016.chainTrace_step_dfs` and
  `Papers.arxiv_2203_08016.chainTrace_step_bfs`: Both DFS and BFS action scheduling are
  admissible trace transitions.
-/

public section

namespace Papers.arxiv_2203_08016

/-! ### Addresses and Linear Order -/

/-- A blockchain address, partitioned into external user accounts and smart contract addresses. -/
inductive Address where
  | user (id : ℕ)
  | contract (id : ℕ)
  deriving DecidableEq, Repr

/-- Whether an address is a smart contract address (`true`) or a user account (`false`). -/
@[expose]
def Address.isContract : Address → Bool
  | .user _ => false
  | .contract _ => true

@[simp]
theorem Address.isContract_user (n : ℕ) : (Address.user n).isContract = false := rfl

@[simp]
theorem Address.isContract_contract (n : ℕ) : (Address.contract n).isContract = true := rfl

/-- Order relation on `Address` (`user` addresses precede `contract` addresses). -/
@[expose]
def Address.le : Address → Address → Prop
  | .user a, .user b => a ≤ b
  | .user _, .contract _ => True
  | .contract _, .user _ => False
  | .contract a, .contract b => a ≤ b

/-- Strict order relation on `Address`. -/
@[expose]
def Address.lt : Address → Address → Prop
  | .user a, .user b => a < b
  | .user _, .contract _ => True
  | .contract _, .user _ => False
  | .contract a, .contract b => a < b

instance instLEAddress : LE Address where
  le := Address.le

instance instLTAddress : LT Address where
  lt := Address.lt

instance instDecidableLEAddress : DecidableLE Address := fun a b ↦
  match a, b with
  | .user x, .user y => inferInstanceAs (Decidable (x ≤ y))
  | .user _, .contract _ => isTrue trivial
  | .contract _, .user _ => isFalse id
  | .contract x, .contract y => inferInstanceAs (Decidable (x ≤ y))

instance instDecidableLTAddress : DecidableLT Address := fun a b ↦
  match a, b with
  | .user x, .user y => inferInstanceAs (Decidable (x < y))
  | .user _, .contract _ => isTrue trivial
  | .contract _, .user _ => isFalse id
  | .contract x, .contract y => inferInstanceAs (Decidable (x < y))

instance instLinearOrderAddress : LinearOrder Address where
  le_refl a := by
    cases a with
    | user x => exact Nat.le_refl x
    | contract x => exact Nat.le_refl x
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c
    · exact Nat.le_trans hab hbc
    · trivial
    · exact False.elim hbc
    · trivial
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hbc
    · exact Nat.le_trans hab hbc
  lt_iff_le_not_ge a b := by
    cases a <;> cases b
    · exact Nat.lt_iff_le_and_not_ge
    · exact ⟨fun _ ↦ ⟨trivial, id⟩, fun _ ↦ trivial⟩
    · exact ⟨False.elim, fun h ↦ h.1⟩
    · exact Nat.lt_iff_le_and_not_ge
  le_antisymm a b hab hba := by
    cases a <;> cases b
    · exact congrArg Address.user (Nat.le_antisymm hab hba)
    · cases hba
    · cases hab
    · exact congrArg Address.contract (Nat.le_antisymm hab hba)
  le_total a b := by
    cases a <;> cases b
    · exact Nat.le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact Nat.le_total _ _
  toDecidableLE := instDecidableLEAddress
  toDecidableEq := inferInstance
  toDecidableLT := instDecidableLTAddress

/-! ### Serialization -/

/-- Computable tagged serialization carrier for heterogeneous contract states, setups, and
messages on a single blockchain. -/
inductive SerializedValue where
  | unit
  | nat (n : ℕ)
  | int (z : ℤ)
  | bool (b : Bool)
  | addr (a : Address)
  | pair (fst snd : SerializedValue)
  | tagged (tag : String) (payload : SerializedValue)
  deriving DecidableEq, Repr

/-- Typeclass of serializable contract setups, states, and message types. -/
class Serializable (α : Type) where
  /-- Encode a value into `SerializedValue`. -/
  serialize : α → SerializedValue
  /-- Decode a `SerializedValue`, returning `none` if the tag or shape does not match `α`. -/
  deserialize : SerializedValue → Option α
  /-- Deserialization is a left inverse to serialization. -/
  deserialize_serialize (a : α) : deserialize (serialize a) = some a

/-- Deserialization is a left inverse to serialization (simp lemma). -/
@[simp]
theorem Serializable.deserialize_serialize_eq {α : Type} [Serializable α] (a : α) :
    Serializable.deserialize (Serializable.serialize a) = some a :=
  Serializable.deserialize_serialize a

instance instSerializableNat : Serializable ℕ where
  serialize := SerializedValue.nat
  deserialize
    | .nat n => some n
    | _ => none
  deserialize_serialize _ := rfl

instance instSerializableInt : Serializable ℤ where
  serialize := SerializedValue.int
  deserialize
    | .int z => some z
    | _ => none
  deserialize_serialize _ := rfl

instance instSerializableBool : Serializable Bool where
  serialize := SerializedValue.bool
  deserialize
    | .bool b => some b
    | _ => none
  deserialize_serialize _ := rfl

instance instSerializableAddress : Serializable Address where
  serialize := SerializedValue.addr
  deserialize
    | .addr a => some a
    | _ => none
  deserialize_serialize _ := rfl

instance instSerializableProd {α β : Type} [Serializable α] [Serializable β] :
    Serializable (α × β) where
  serialize p := SerializedValue.pair (Serializable.serialize p.1) (Serializable.serialize p.2)
  deserialize
    | .pair v₁ v₂ => do
      let a ← Serializable.deserialize v₁
      let b ← Serializable.deserialize v₂
      some (a, b)
    | _ => none
  deserialize_serialize p := by
    cases p
    simp

/-- Helper to encode a list into nested tagged pairs. -/
@[expose]
def serializeList {α : Type} [Serializable α] : List α → SerializedValue
  | [] => .tagged "List.nil" .unit
  | a :: as => .tagged "List.cons" (.pair (Serializable.serialize a) (serializeList as))

/-- Helper to decode a list from nested tagged pairs. -/
@[expose]
def deserializeList {α : Type} [Serializable α] : SerializedValue → Option (List α)
  | .tagged "List.nil" .unit => some []
  | .tagged "List.cons" (.pair v vs) => do
    let a ← Serializable.deserialize v
    let as ← deserializeList vs
    some (a :: as)
  | _ => none

theorem deserializeList_serializeList {α : Type} [Serializable α] (xs : List α) :
    deserializeList (serializeList xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [serializeList, deserializeList, ih]

instance instSerializableList {α : Type} [Serializable α] : Serializable (List α) where
  serialize := serializeList
  deserialize := deserializeList
  deserialize_serialize := deserializeList_serializeList

instance instSerializableOption {α : Type} [Serializable α] : Serializable (Option α) where
  serialize
    | none => .tagged "Option.none" .unit
    | some a => .tagged "Option.some" (Serializable.serialize a)
  deserialize
    | .tagged "Option.none" .unit => some none
    | .tagged "Option.some" v => do
      let a ← Serializable.deserialize v
      some (some a)
    | _ => none
  deserialize_serialize x := by
    cases x <;> simp

/-- Deserialize an optional message (`none` decodes to `some none`; `some v` decodes via
`Serializable.deserialize`). -/
@[expose]
def deserializeOpt (Msg : Type) [Serializable Msg] :
    Option SerializedValue → Option (Option Msg)
  | none => some none
  | some v => (Serializable.deserialize v).map some

/-- Serialize an optional message. -/
@[expose]
def serializeOpt {Msg : Type} [Serializable Msg] : Option Msg → Option SerializedValue
  | none => none
  | some m => some (Serializable.serialize m)

@[simp]
theorem serializeOpt_none (Msg : Type) [Serializable Msg] :
    serializeOpt (Msg := Msg) none = none := rfl

@[simp]
theorem serializeOpt_some {Msg : Type} [Serializable Msg] (m : Msg) :
    serializeOpt (some m) = some (Serializable.serialize m) := rfl

@[simp]
theorem deserializeOpt_none (Msg : Type) [Serializable Msg] :
    deserializeOpt Msg none = some none := rfl

theorem deserializeOpt_some (Msg : Type) [Serializable Msg] (sv : SerializedValue) :
    deserializeOpt Msg (some sv) = (Serializable.deserialize sv).map some := rfl

@[simp]
theorem deserializeOpt_some_serialize {Msg : Type} [Serializable Msg] (m : Msg) :
    deserializeOpt Msg (some (Serializable.serialize m)) = some (some m) := by
  simp [deserializeOpt]

@[simp]
theorem deserializeOpt_serializeOpt {Msg : Type} [Serializable Msg] (m : Option Msg) :
    deserializeOpt Msg (serializeOpt m) = some m := by
  cases m <;> simp [serializeOpt, deserializeOpt]

/-! ### Chain Metadata, Contexts, Contracts, and Actions -/

/-- Blockchain metadata visible to smart contracts during execution (`Chain` in Section 2.2). -/
@[ext]
structure Chain where
  /-- Current block height. -/
  chainHeight : ℕ
  /-- Current time slot (used for trade deadlines). -/
  currentSlot : ℕ
  /-- Latest finalized block height. -/
  finalizedHeight : ℕ
  deriving DecidableEq, Repr

/-- Metadata of the current contract invocation (`ContractCallContext` in Section 2.2). -/
@[ext]
structure ContractCallContext where
  /-- Original external account that initiated the transaction chain (`Tezos.source`). -/
  ctxOrigin : Address
  /-- Immediate caller address (`Tezos.sender`). -/
  ctxFrom : Address
  /-- Address of the currently executing contract (`Tezos.self_address`). -/
  ctxContractAddress : Address
  /-- Current balance of the executing contract, including `ctxAmount` (`Tezos.balance`). -/
  ctxContractBalance : ℕ
  /-- Native currency (tez/mutez) transferred with this call (`Tezos.amount`). -/
  ctxAmount : ℕ
  deriving DecidableEq, Repr

mutual
  /-- Weakly-typed smart contract stored on the blockchain (`WeakContract` in Section 2.2). -/
  inductive WeakContract where
    | mk
      (init : Chain → ContractCallContext → SerializedValue → Option SerializedValue)
      (receive : Chain → ContractCallContext → SerializedValue → Option SerializedValue →
        Option (SerializedValue × List ActionBody))

  /-- Actions emitted by smart contracts (`ActionBody` in Section 2.2). -/
  inductive ActionBody where
    | transfer (toAddr : Address) (amount : ℕ)
    | call (toAddr : Address) (amount : ℕ) (msg : SerializedValue)
    | deploy (amount : ℕ) (contract : WeakContract) (setup : SerializedValue)
end

/-- Extract the weakly-typed initialization function of a `WeakContract`. -/
@[expose]
def WeakContract.init :
    WeakContract → Chain → ContractCallContext → SerializedValue → Option SerializedValue
  | .mk f _ => f

/-- Extract the weakly-typed receive function of a `WeakContract`. -/
@[expose]
def WeakContract.receive :
    WeakContract → Chain → ContractCallContext → SerializedValue → Option SerializedValue →
      Option (SerializedValue × List ActionBody)
  | .mk _ g => g

/-- Typed smart contract with setup, message, and state types (`init`/`receive` in Section 2.2). -/
@[ext]
structure Contract (Setup Msg State : Type) where
  /-- Initialization function executed upon deployment. -/
  init : Chain → ContractCallContext → Setup → Option State
  /-- Main invocation function executed upon each incoming call or transfer. -/
  receive : Chain → ContractCallContext → State → Option Msg →
    Option (State × List ActionBody)

/-- Convert a typed `Contract` into a `WeakContract` via `Serializable` codecs. -/
@[expose]
def Contract.toWeakContract {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State) : WeakContract :=
  WeakContract.mk
    (fun chain ctx setupSv ↦ do
      let setup ← Serializable.deserialize setupSv
      let st ← c.init chain ctx setup
      some (Serializable.serialize st))
    (fun chain ctx stSv msgSvOpt ↦ do
      let st ← Serializable.deserialize stSv
      let msgOpt ← deserializeOpt Msg msgSvOpt
      let (newSt, acts) ← c.receive chain ctx st msgOpt
      some (Serializable.serialize newSt, acts))

/-- Semantic characterization of `(c.toWeakContract).init`. -/
theorem Contract.toWeakContract_init_eq {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State) (chain : Chain) (ctx : ContractCallContext)
    (setupSv : SerializedValue) :
    c.toWeakContract.init chain ctx setupSv =
      ((Serializable.deserialize setupSv).bind fun setup ↦
        (c.init chain ctx setup).map Serializable.serialize) := by
  simp only [Contract.toWeakContract, WeakContract.init, Option.bind_eq_bind]
  cases hDes : Serializable.deserialize (α := Setup) setupSv with
  | none => rfl
  | some setup =>
    simp only [Option.bind_some]
    cases c.init chain ctx setup <;> simp

/-- Semantic characterization of `(c.toWeakContract).receive`. -/
theorem Contract.toWeakContract_receive_eq {Setup Msg State : Type}
    [Serializable Setup] [Serializable Msg] [Serializable State]
    (c : Contract Setup Msg State) (chain : Chain) (ctx : ContractCallContext)
    (stSv : SerializedValue) (msgSvOpt : Option SerializedValue) :
    c.toWeakContract.receive chain ctx stSv msgSvOpt =
      ((Serializable.deserialize stSv).bind fun st ↦
        (deserializeOpt Msg msgSvOpt).bind fun msgOpt ↦
          (c.receive chain ctx st msgOpt).map fun p ↦
            (Serializable.serialize p.1, p.2)) := by
  simp only [Contract.toWeakContract, WeakContract.receive, Option.bind_eq_bind]
  cases hDes : Serializable.deserialize (α := State) stSv with
  | none => rfl
  | some st =>
    simp only [Option.bind_some]
    cases hMsg : deserializeOpt Msg msgSvOpt with
    | none => rfl
    | some msgOpt =>
      simp only [Option.bind_some]
      cases c.receive chain ctx st msgOpt <;> simp

/-- Native currency amount attached to an `ActionBody`. -/
@[expose]
def ActionBody.amount : ActionBody → ℕ
  | .transfer _ amt => amt
  | .call _ amt _ => amt
  | .deploy amt _ _ => amt

/-- Target address of a transfer or call action (`none` for deployments). -/
@[expose]
def ActionBody.toAddr? : ActionBody → Option Address
  | .transfer toAddr _ => some toAddr
  | .call toAddr _ _ => some toAddr
  | .deploy _ _ _ => none

/-- Extract `(toAddr, amount, msgOpt)` when an action can invoke a contract (`transfer` invokes
the `none` default entrypoint; `call` passes `some msg`). -/
@[expose]
def ActionBody.toCallTarget? : ActionBody → Option (Address × ℕ × Option SerializedValue)
  | .transfer toAddr amt => some (toAddr, amt, none)
  | .call toAddr amt msg => some (toAddr, amt, some msg)
  | .deploy _ _ _ => none

/-- Predicate testing whether an `ActionBody` targets `addr` (`actTo` in Section 4.3.2). -/
@[expose]
def ActionBody.isTo (addr : Address) (body : ActionBody) : Bool :=
  body.toAddr? == some addr

@[simp]
theorem ActionBody.amount_transfer (toAddr : Address) (amt : ℕ) :
    (ActionBody.transfer toAddr amt).amount = amt := rfl

@[simp]
theorem ActionBody.amount_call (toAddr : Address) (amt : ℕ) (msg : SerializedValue) :
    (ActionBody.call toAddr amt msg).amount = amt := rfl

@[simp]
theorem ActionBody.amount_deploy (amt : ℕ) (wc : WeakContract) (setup : SerializedValue) :
    (ActionBody.deploy amt wc setup).amount = amt := rfl

@[simp]
theorem ActionBody.toCallTarget?_transfer (toAddr : Address) (amt : ℕ) :
    (ActionBody.transfer toAddr amt).toCallTarget? = some (toAddr, amt, none) := rfl

@[simp]
theorem ActionBody.toCallTarget?_call (toAddr : Address) (amt : ℕ) (msg : SerializedValue) :
    (ActionBody.call toAddr amt msg).toCallTarget? = some (toAddr, amt, some msg) := rfl

@[simp]
theorem ActionBody.toCallTarget?_deploy (amt : ℕ) (wc : WeakContract) (setup : SerializedValue) :
    (ActionBody.deploy amt wc setup).toCallTarget? = none := rfl

@[simp]
theorem ActionBody.isTo_transfer (addr toAddr : Address) (amt : ℕ) :
    (ActionBody.transfer toAddr amt).isTo addr = (toAddr == addr) := rfl

@[simp]
theorem ActionBody.isTo_call (addr toAddr : Address) (amt : ℕ) (msg : SerializedValue) :
    (ActionBody.call toAddr amt msg).isTo addr = (toAddr == addr) := rfl

@[simp]
theorem ActionBody.isTo_deploy (addr : Address) (amt : ℕ) (wc : WeakContract)
    (setup : SerializedValue) :
    (ActionBody.deploy amt wc setup).isTo addr = false := rfl

/-- A queued blockchain action carrying its origin account, immediate sender, and body. -/
@[ext]
structure Action where
  /-- External account that initiated the enclosing transaction chain. -/
  actOrigin : Address
  /-- Immediate sender of this action. -/
  actFrom : Address
  /-- Action payload. -/
  actBody : ActionBody

/-- Body of an executed blockchain transaction. -/
inductive TxBody where
  | transfer
  | call (msg : Option SerializedValue)
  | deploy (contract : WeakContract) (setup : SerializedValue)

/-- Record of an executed blockchain transaction (`Tx` in ConCert). -/
@[ext]
structure Tx where
  /-- External account that initiated the transaction chain. -/
  txOrigin : Address
  /-- Immediate sender. -/
  txFrom : Address
  /-- Recipient (user account or contract address). -/
  txTo : Address
  /-- Transferred native currency amount. -/
  txAmount : ℕ
  /-- Transaction payload. -/
  txBody : TxBody

/-- Typed record of an incoming call executed by a contract (`ContractCallInfo` in ConCert). -/
@[ext]
structure ContractCallInfo (Msg : Type) where
  /-- External account that initiated the transaction chain. -/
  callOrigin : Address
  /-- Immediate caller address. -/
  callFrom : Address
  /-- Amount of native currency received with the call. -/
  callAmount : ℕ
  /-- Deserialized optional message payload (`none` for plain transfers to the contract). -/
  callMsg : Option Msg
  deriving DecidableEq, Repr

/-- Deployment metadata recorded when a contract is originated (`DeploymentInfo` in ConCert). -/
@[ext]
structure DeploymentInfo (Setup : Type) where
  /-- External account that initiated deployment. -/
  deploymentOrigin : Address
  /-- Immediate deployer address. -/
  deploymentFrom : Address
  /-- Initial tez sent to the contract during deployment. -/
  deploymentAmount : ℕ
  /-- Deserialized setup parameters. -/
  deploymentSetup : Setup
  deriving DecidableEq, Repr

/-- Block header added at each block step. -/
@[ext]
structure BlockHeader where
  /-- New block height (`prev.chainHeight + 1`). -/
  blockHeight : ℕ
  /-- Strictly increasing slot number. -/
  blockSlot : ℕ
  /-- Monotonically non-decreasing finalized height. -/
  blockFinalizedHeight : ℕ
  /-- External account (baker/validator) receiving the block reward. -/
  blockCreator : Address
  /-- Native currency reward credited to `blockCreator`. -/
  blockReward : ℕ
  deriving DecidableEq, Repr

/-! ### Blockchain State and Transition System -/

/-- Global blockchain state (`ChainState` in ConCert). -/
@[ext]
structure ChainState where
  /-- Current chain metadata. -/
  chain : Chain
  /-- Native currency (tez) balance of every address. -/
  accountBalance : Address → ℕ
  /-- Deployed contracts indexed by address. -/
  contracts : Address → Option WeakContract
  /-- Serialized state of each deployed contract. -/
  contractStates : Address → Option SerializedValue
  /-- Queue of pending actions yet to be executed. -/
  chainStateQueue : List Action

/-- Initial empty blockchain state before any blocks or deployments (`empty_state` in ConCert). -/
@[expose]
def emptyState : ChainState where
  chain := ⟨0, 0, 0⟩
  accountBalance _ := 0
  contracts _ := none
  contractStates _ := none
  chainStateQueue := []

/-- Credit `amt` to `addr` in a balance map. -/
@[expose]
def creditBalance (bal : Address → ℕ) (addr : Address) (amt : ℕ) (a : Address) : ℕ :=
  if a = addr then bal addr + amt else bal a

/-- Transfer `amt` from `src` to `dst` in a balance map (no-op when `src = dst`). -/
@[expose]
def transferBalance (bal : Address → ℕ) (src dst : Address) (amt : ℕ) (a : Address) : ℕ :=
  if src = dst then bal a
  else if a = src then bal src - amt
  else if a = dst then bal dst + amt
  else bal a

@[simp]
theorem emptyState_chain : emptyState.chain = ⟨0, 0, 0⟩ := rfl

@[simp]
theorem emptyState_accountBalance (a : Address) : emptyState.accountBalance a = 0 := rfl

@[simp]
theorem emptyState_contracts (a : Address) : emptyState.contracts a = none := rfl

@[simp]
theorem emptyState_contractStates (a : Address) : emptyState.contractStates a = none := rfl

@[simp]
theorem emptyState_chainStateQueue : emptyState.chainStateQueue = [] := rfl

/-- Pointwise evaluation of `creditBalance`. -/
theorem creditBalance_apply (bal : Address → ℕ) (addr : Address) (amt : ℕ) (a : Address) :
    creditBalance bal addr amt a = if a = addr then bal addr + amt else bal a := rfl

/-- Pointwise evaluation of `transferBalance`. -/
theorem transferBalance_apply (bal : Address → ℕ) (src dst : Address) (amt : ℕ) (a : Address) :
    transferBalance bal src dst amt a =
      if src = dst then bal a
      else if a = src then bal src - amt
      else if a = dst then bal dst + amt
      else bal a := rfl

@[simp]
theorem transferBalance_zero (bal : Address → ℕ) (src dst : Address) :
    transferBalance bal src dst 0 = bal := by
  funext a
  unfold transferBalance
  split_ifs <;> simp_all

@[simp]
theorem creditBalance_self (bal : Address → ℕ) (addr : Address) (amt : ℕ) :
    creditBalance bal addr amt addr = bal addr + amt := by
  simp [creditBalance]

@[simp]
theorem creditBalance_of_ne (bal : Address → ℕ) {addr a : Address} (h : a ≠ addr) (amt : ℕ) :
    creditBalance bal addr amt a = bal a := by
  simp [creditBalance, h]

@[simp]
theorem transferBalance_same (bal : Address → ℕ) (addr : Address) (amt : ℕ) (a : Address) :
    transferBalance bal addr addr amt a = bal a := by
  simp [transferBalance]

theorem transferBalance_src_of_ne (bal : Address → ℕ) {src dst : Address} (h : src ≠ dst)
    (amt : ℕ) : transferBalance bal src dst amt src = bal src - amt := by
  simp [transferBalance, h]

theorem transferBalance_dst_of_ne (bal : Address → ℕ) {src dst : Address} (h : src ≠ dst)
    (amt : ℕ) : transferBalance bal src dst amt dst = bal dst + amt := by
  simp [transferBalance, h, h.symm]

theorem transferBalance_other (bal : Address → ℕ) {src dst a : Address}
    (hs : a ≠ src) (hd : a ≠ dst) (amt : ℕ) :
    transferBalance bal src dst amt a = bal a := by
  by_cases h : src = dst <;> simp [transferBalance, h, hs, hd]

/-- Deserialized state of a deployed typed contract (`contract_state` in Section 4.3.2). -/
@[expose]
def contractState {State : Type} [Serializable State]
    (bstate : ChainState) (caddr : Address) : Option State :=
  (bstate.contractStates caddr).bind Serializable.deserialize

/-- Semantic characterization of `contractState`. -/
theorem contractState_eq_bind {State : Type} [Serializable State]
    (bstate : ChainState) (caddr : Address) :
    contractState (State := State) bstate caddr =
      (bstate.contractStates caddr).bind Serializable.deserialize := rfl

@[simp]
theorem contractState_eq_none_of_raw_none {State : Type} [Serializable State]
    {bstate : ChainState} {caddr : Address} (h : bstate.contractStates caddr = none) :
    contractState (State := State) bstate caddr = none := by
  simp [contractState, h]

theorem contractState_eq_some_serialize {State : Type} [Serializable State]
    {bstate : ChainState} {caddr : Address} {st : State}
    (h : bstate.contractStates caddr = some (Serializable.serialize st)) :
    contractState (State := State) bstate caddr = some st := by
  simp [contractState, h]

/-- Pending outgoing action bodies emitted by `caddr` (`outgoing_acts` in Section 4.3.2). -/
@[expose]
def outgoingActs (bstate : ChainState) (caddr : Address) : List ActionBody :=
  (bstate.chainStateQueue.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody

/-- Semantic characterization of `outgoingActs` in terms of `chainStateQueue`. -/
theorem outgoingActs_eq_filter_map (bstate : ChainState) (caddr : Address) :
    outgoingActs bstate caddr =
      (bstate.chainStateQueue.filter (fun a ↦ a.actFrom == caddr)).map Action.actBody := rfl

@[simp]
theorem outgoingActs_emptyState (caddr : Address) : outgoingActs emptyState caddr = [] := rfl

/-- Pending outgoing action bodies from `fromAddr` targeting `toAddr`. -/
@[expose]
def pendingActsTo (bstate : ChainState) (fromAddr toAddr : Address) : List ActionBody :=
  (outgoingActs bstate fromAddr).filter (ActionBody.isTo toAddr)

/-- Semantic characterization of `pendingActsTo`. -/
theorem pendingActsTo_eq_filter (bstate : ChainState) (fromAddr toAddr : Address) :
    pendingActsTo bstate fromAddr toAddr =
      (outgoingActs bstate fromAddr).filter (ActionBody.isTo toAddr) := rfl

@[simp]
theorem pendingActsTo_of_outgoingActs_nil {bstate : ChainState} {fromAddr toAddr : Address}
    (h : outgoingActs bstate fromAddr = []) :
    pendingActsTo bstate fromAddr toAddr = [] := by
  simp [pendingActsTo, h]

/-- Labels recording each atomic step in a blockchain execution trace. -/
inductive ChainStepLabel where
  | block (header : BlockHeader) (acts : List Action)
  | transfer (origin fromAddr toAddr : Address) (amount : ℕ)
  | call (origin fromAddr toAddr : Address) (amount : ℕ) (msg : Option SerializedValue)
  | deploy (origin fromAddr toAddr : Address) (amount : ℕ)
      (contract : WeakContract) (setup : SerializedValue)
  | permute (queue : List Action)

/-- Convert an executed transaction step label into its `Tx` record (`none` for block/permute). -/
@[expose]
def ChainStepLabel.toTx? : ChainStepLabel → Option Tx
  | .block _ _ => none
  | .transfer o f t amt => some ⟨o, f, t, amt, .transfer⟩
  | .call o f t amt msg => some ⟨o, f, t, amt, .call msg⟩
  | .deploy o f t amt wc setup => some ⟨o, f, t, amt, .deploy wc setup⟩
  | .permute _ => none

@[simp]
theorem ChainStepLabel.toTx?_block (h : BlockHeader) (acts : List Action) :
    (ChainStepLabel.block h acts).toTx? = none := rfl

@[simp]
theorem ChainStepLabel.toTx?_transfer (o f t : Address) (amt : ℕ) :
    (ChainStepLabel.transfer o f t amt).toTx? = some ⟨o, f, t, amt, .transfer⟩ := rfl

@[simp]
theorem ChainStepLabel.toTx?_call (o f t : Address) (amt : ℕ) (msg : Option SerializedValue) :
    (ChainStepLabel.call o f t amt msg).toTx? = some ⟨o, f, t, amt, .call msg⟩ := rfl

@[simp]
theorem ChainStepLabel.toTx?_deploy (o f t : Address) (amt : ℕ)
    (wc : WeakContract) (setup : SerializedValue) :
    (ChainStepLabel.deploy o f t amt wc setup).toTx? = some ⟨o, f, t, amt, .deploy wc setup⟩ := rfl

@[simp]
theorem ChainStepLabel.toTx?_permute (q : List Action) :
    (ChainStepLabel.permute q).toTx? = none := rfl

/-- Single-step blockchain transition relation (`ChainStep` in Section 2.2).
Action execution pops the head of `chainStateQueue` and prepends newly emitted actions;
`stepPermute` allows arbitrary queue permutations, making the semantics independent of whether
calls are scheduled depth-first (as on Tezos) or breadth-first. -/
inductive ChainStep : ChainState → ChainStepLabel → ChainState → Prop where
  | stepBlock {bstate : ChainState} {header : BlockHeader} {acts : List Action}
      (hQueue : bstate.chainStateQueue = [])
      (hHeight : header.blockHeight = bstate.chain.chainHeight + 1)
      (hSlot : bstate.chain.currentSlot < header.blockSlot)
      (hFinLe : bstate.chain.finalizedHeight ≤ header.blockFinalizedHeight)
      (hFinLt : header.blockFinalizedHeight < header.blockHeight)
      (hCreator : header.blockCreator.isContract = false)
      (hUserActs : ∀ a ∈ acts, a.actFrom.isContract = false ∧ a.actOrigin = a.actFrom) :
      ChainStep bstate (.block header acts)
        { bstate with
          chain := ⟨header.blockHeight, header.blockSlot, header.blockFinalizedHeight⟩
          accountBalance := creditBalance bstate.accountBalance header.blockCreator
            header.blockReward
          chainStateQueue := acts }
  | stepTransfer {bstate : ChainState} {act : Action} {rest : List Action}
      {toAddr : Address} {amt : ℕ}
      (hQueue : bstate.chainStateQueue = act :: rest)
      (hBody : act.actBody = .transfer toAddr amt)
      (hNotContract : toAddr.isContract = false)
      (hNoContract : bstate.contracts toAddr = none)
      (hBal : amt ≤ bstate.accountBalance act.actFrom) :
      ChainStep bstate (.transfer act.actOrigin act.actFrom toAddr amt)
        { bstate with
          accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
          chainStateQueue := rest }
  | stepCall {bstate : ChainState} {act : Action} {rest : List Action}
      {toAddr : Address} {amt : ℕ} {msgSvOpt : Option SerializedValue}
      {wc : WeakContract} {stSv newStSv : SerializedValue} {newBodies : List ActionBody}
      (hQueue : bstate.chainStateQueue = act :: rest)
      (hTarget : act.actBody.toCallTarget? = some (toAddr, amt, msgSvOpt))
      (hBal : amt ≤ bstate.accountBalance act.actFrom)
      (hContract : bstate.contracts toAddr = some wc)
      (hState : bstate.contractStates toAddr = some stSv)
      (hRecv : wc.receive bstate.chain
        ⟨act.actOrigin, act.actFrom, toAddr,
          transferBalance bstate.accountBalance act.actFrom toAddr amt toAddr, amt⟩
        stSv msgSvOpt = some (newStSv, newBodies)) :
      ChainStep bstate (.call act.actOrigin act.actFrom toAddr amt msgSvOpt)
        { bstate with
          accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
          contractStates := Function.update bstate.contractStates toAddr (some newStSv)
          chainStateQueue := newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
  | stepDeploy {bstate : ChainState} {act : Action} {rest : List Action}
      {amt : ℕ} {wc : WeakContract} {setupSv initStSv : SerializedValue} {toAddr : Address}
      (hQueue : bstate.chainStateQueue = act :: rest)
      (hBody : act.actBody = .deploy amt wc setupSv)
      (hBal : amt ≤ bstate.accountBalance act.actFrom)
      (hIsContract : toAddr.isContract = true)
      (hFresh : bstate.contracts toAddr = none)
      (hInit : wc.init bstate.chain
        ⟨act.actOrigin, act.actFrom, toAddr,
          transferBalance bstate.accountBalance act.actFrom toAddr amt toAddr, amt⟩
        setupSv = some initStSv) :
      ChainStep bstate (.deploy act.actOrigin act.actFrom toAddr amt wc setupSv)
        { bstate with
          accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
          contracts := Function.update bstate.contracts toAddr (some wc)
          contractStates := Function.update bstate.contractStates toAddr (some initStSv)
          chainStateQueue := rest }
  | stepPermute {bstate : ChainState} {q' : List Action}
      (hPerm : List.Perm bstate.chainStateQueue q') :
      ChainStep bstate (.permute q')
        { bstate with chainStateQueue := q' }

/-- The ConCert blockchain execution model as a `Cslib.LTS`. -/
@[expose]
def blockchainLTS : Cslib.LTS ChainState ChainStepLabel :=
  ⟨ChainStep⟩

/-- A valid blockchain execution trace (`ChainedList`/`ChainTrace` in Section 2.2), represented
via `Cslib.LTS.MTr` over `blockchainLTS`. -/
abbrev ChainTrace (s₁ : ChainState) (μs : List ChainStepLabel) (s₂ : ChainState) : Prop :=
  blockchainLTS.MTr s₁ μs s₂

/-- Depth-first call scheduling (newly emitted actions prepended before `rest`) is an admissible
single-step `ChainTrace`. -/
theorem chainTrace_step_dfs {bstate : ChainState} {act : Action} {rest : List Action}
    {toAddr : Address} {amt : ℕ} {msgSvOpt : Option SerializedValue}
    {wc : WeakContract} {stSv newStSv : SerializedValue} {newBodies : List ActionBody}
    (hQueue : bstate.chainStateQueue = act :: rest)
    (hTarget : act.actBody.toCallTarget? = some (toAddr, amt, msgSvOpt))
    (hBal : amt ≤ bstate.accountBalance act.actFrom)
    (hContract : bstate.contracts toAddr = some wc)
    (hState : bstate.contractStates toAddr = some stSv)
    (hRecv : wc.receive bstate.chain
      ⟨act.actOrigin, act.actFrom, toAddr,
        transferBalance bstate.accountBalance act.actFrom toAddr amt toAddr, amt⟩
      stSv msgSvOpt = some (newStSv, newBodies)) :
    ChainTrace bstate [.call act.actOrigin act.actFrom toAddr amt msgSvOpt]
      { bstate with
        accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
        contractStates := Function.update bstate.contractStates toAddr (some newStSv)
        chainStateQueue := newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest } :=
  Cslib.LTS.MTr.single _ (ChainStep.stepCall hQueue hTarget hBal hContract hState hRecv)

/-- Breadth-first call scheduling (newly emitted actions appended after `rest`) is an admissible
two-step `ChainTrace` via `stepCall` followed by `stepPermute`. -/
theorem chainTrace_step_bfs {bstate : ChainState} {act : Action} {rest : List Action}
    {toAddr : Address} {amt : ℕ} {msgSvOpt : Option SerializedValue}
    {wc : WeakContract} {stSv newStSv : SerializedValue} {newBodies : List ActionBody}
    (hQueue : bstate.chainStateQueue = act :: rest)
    (hTarget : act.actBody.toCallTarget? = some (toAddr, amt, msgSvOpt))
    (hBal : amt ≤ bstate.accountBalance act.actFrom)
    (hContract : bstate.contracts toAddr = some wc)
    (hState : bstate.contractStates toAddr = some stSv)
    (hRecv : wc.receive bstate.chain
      ⟨act.actOrigin, act.actFrom, toAddr,
        transferBalance bstate.accountBalance act.actFrom toAddr amt toAddr, amt⟩
      stSv msgSvOpt = some (newStSv, newBodies)) :
    ChainTrace bstate
      [ .call act.actOrigin act.actFrom toAddr amt msgSvOpt
      , .permute (rest ++ newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩)) ]
      { bstate with
        accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
        contractStates := Function.update bstate.contractStates toAddr (some newStSv)
        chainStateQueue := rest ++ newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) } := by
  have h1 := ChainStep.stepCall hQueue hTarget hBal hContract hState hRecv
  have h2 : ChainStep
      { bstate with
        accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
        contractStates := Function.update bstate.contractStates toAddr (some newStSv)
        chainStateQueue := newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) ++ rest }
      (.permute (rest ++ newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩)))
      { bstate with
        accountBalance := transferBalance bstate.accountBalance act.actFrom toAddr amt
        contractStates := Function.update bstate.contractStates toAddr (some newStSv)
        chainStateQueue := rest ++ newBodies.map (fun b ↦ ⟨act.actOrigin, toAddr, b⟩) } :=
    ChainStep.stepPermute List.perm_append_comm
  exact Cslib.LTS.MTr.stepL h1 (Cslib.LTS.MTr.single _ h2)

/-! ### Trace Extractors -/

/-- Extract the raw serialized deployment info for `caddr` from a trace label list. -/
@[expose]
def deploymentInfoRaw : List ChainStepLabel → Address → Option (DeploymentInfo SerializedValue)
  | [], _ => none
  | .deploy o f t amt _ setupSv :: μs, caddr =>
    if t = caddr then some ⟨o, f, amt, setupSv⟩ else deploymentInfoRaw μs caddr
  | _ :: μs, caddr => deploymentInfoRaw μs caddr

/-- Extract the typed `DeploymentInfo Setup` for `caddr` from a trace (`deployment_info`). -/
@[expose]
def deploymentInfo (Setup : Type) [Serializable Setup]
    (μs : List ChainStepLabel) (caddr : Address) : Option (DeploymentInfo Setup) :=
  (deploymentInfoRaw μs caddr).bind fun d ↦
    (Serializable.deserialize d.deploymentSetup).map fun setup ↦
      ⟨d.deploymentOrigin, d.deploymentFrom, d.deploymentAmount, setup⟩

/-- Extract all executed outgoing transactions sent by `caddr` in trace order (`outgoing_txs`). -/
@[expose]
def outgoingTxs (μs : List ChainStepLabel) (caddr : Address) : List Tx :=
  μs.filterMap fun μ ↦
    μ.toTx?.bind fun tx ↦ if tx.txFrom = caddr then some tx else none

/-- Extract all executed call transactions from `fromAddr` to `toAddr` in trace order. -/
@[expose]
def outgoingCallsTo (μs : List ChainStepLabel) (fromAddr toAddr : Address) : List Tx :=
  μs.filterMap fun
    | .call o f t amt msg =>
      if f = fromAddr ∧ t = toAddr then some ⟨o, f, t, amt, .call msg⟩ else none
    | _ => none

/-- Extract all executed incoming calls targeting `caddr` (raw serialized form). -/
@[expose]
def incomingRawCalls (μs : List ChainStepLabel) (caddr : Address) : List Tx :=
  μs.filterMap fun
    | .call o f t amt msg =>
      if t = caddr then some ⟨o, f, t, amt, .call msg⟩ else none
    | _ => none

/-- Extract all executed incoming calls from `fromAddr` to `toAddr` (raw serialized form). -/
@[expose]
def incomingRawCallsFrom (μs : List ChainStepLabel) (fromAddr toAddr : Address) : List Tx :=
  (incomingRawCalls μs toAddr).filter (fun tx ↦ tx.txFrom == fromAddr)

/-- Extract all deserializable incoming calls executed by a contract at `caddr`
(`incoming_calls` in ConCert). -/
@[expose]
def incomingCalls (Msg : Type) [Serializable Msg]
    (μs : List ChainStepLabel) (caddr : Address) : List (ContractCallInfo Msg) :=
  μs.filterMap fun
    | .call o f t amt msgSvOpt =>
      if t = caddr then
        (deserializeOpt Msg msgSvOpt).map fun msgOpt ↦ ⟨o, f, amt, msgOpt⟩
      else none
    | _ => none

/-- Extract all deserializable incoming calls from `fromAddr` to `toAddr` in trace order. -/
@[expose]
def incomingCallsFrom (Msg : Type) [Serializable Msg]
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) : List (ContractCallInfo Msg) :=
  (incomingCalls Msg μs toAddr).filter (fun ci ↦ ci.callFrom == fromAddr)

/-- Re-serialize a typed `ContractCallInfo` into the raw executed call `Tx` sent to `toAddr`. -/
@[expose]
def ContractCallInfo.toRawTx {Msg : Type} [Serializable Msg]
    (toAddr : Address) (ci : ContractCallInfo Msg) : Tx :=
  ⟨ci.callOrigin, ci.callFrom, toAddr, ci.callAmount, .call (serializeOpt ci.callMsg)⟩

@[simp]
theorem deploymentInfoRaw_nil (caddr : Address) : deploymentInfoRaw [] caddr = none := rfl

@[simp]
theorem deploymentInfoRaw_cons_block (h : BlockHeader) (acts : List Action)
    (μs : List ChainStepLabel) (caddr : Address) :
    deploymentInfoRaw (.block h acts :: μs) caddr = deploymentInfoRaw μs caddr := rfl

@[simp]
theorem deploymentInfoRaw_cons_transfer (o f t : Address) (amt : ℕ)
    (μs : List ChainStepLabel) (caddr : Address) :
    deploymentInfoRaw (.transfer o f t amt :: μs) caddr = deploymentInfoRaw μs caddr := rfl

@[simp]
theorem deploymentInfoRaw_cons_call (o f t : Address) (amt : ℕ) (msg : Option SerializedValue)
    (μs : List ChainStepLabel) (caddr : Address) :
    deploymentInfoRaw (.call o f t amt msg :: μs) caddr = deploymentInfoRaw μs caddr := rfl

@[simp]
theorem deploymentInfoRaw_cons_permute (q : List Action)
    (μs : List ChainStepLabel) (caddr : Address) :
    deploymentInfoRaw (.permute q :: μs) caddr = deploymentInfoRaw μs caddr := rfl

@[simp]
theorem deploymentInfoRaw_cons_deploy (o f t : Address) (amt : ℕ)
    (wc : WeakContract) (setupSv : SerializedValue) (μs : List ChainStepLabel) (caddr : Address) :
    deploymentInfoRaw (.deploy o f t amt wc setupSv :: μs) caddr =
      if t = caddr then some ⟨o, f, amt, setupSv⟩ else deploymentInfoRaw μs caddr := rfl

/-- Semantic characterization of `deploymentInfo`. -/
theorem deploymentInfo_eq_bind (Setup : Type) [Serializable Setup]
    (μs : List ChainStepLabel) (caddr : Address) :
    deploymentInfo Setup μs caddr =
      (deploymentInfoRaw μs caddr).bind fun d ↦
        (Serializable.deserialize d.deploymentSetup).map fun setup ↦
          ⟨d.deploymentOrigin, d.deploymentFrom, d.deploymentAmount, setup⟩ := rfl

@[simp]
theorem deploymentInfo_nil (Setup : Type) [Serializable Setup] (caddr : Address) :
    deploymentInfo Setup [] caddr = none := rfl

@[simp]
theorem outgoingTxs_nil (caddr : Address) : outgoingTxs [] caddr = [] := rfl

@[simp]
theorem outgoingTxs_cons_block (h : BlockHeader) (acts : List Action)
    (μs : List ChainStepLabel) (caddr : Address) :
    outgoingTxs (.block h acts :: μs) caddr = outgoingTxs μs caddr := rfl

@[simp]
theorem outgoingTxs_cons_permute (q : List Action) (μs : List ChainStepLabel) (caddr : Address) :
    outgoingTxs (.permute q :: μs) caddr = outgoingTxs μs caddr := rfl

@[simp]
theorem outgoingTxs_cons_transfer (o f t : Address) (amt : ℕ)
    (μs : List ChainStepLabel) (caddr : Address) :
    outgoingTxs (.transfer o f t amt :: μs) caddr =
      if f = caddr then ⟨o, f, t, amt, .transfer⟩ :: outgoingTxs μs caddr
      else outgoingTxs μs caddr := by
  by_cases h : f = caddr <;> simp [outgoingTxs, h]

@[simp]
theorem outgoingTxs_cons_call (o f t : Address) (amt : ℕ) (msg : Option SerializedValue)
    (μs : List ChainStepLabel) (caddr : Address) :
    outgoingTxs (.call o f t amt msg :: μs) caddr =
      if f = caddr then ⟨o, f, t, amt, .call msg⟩ :: outgoingTxs μs caddr
      else outgoingTxs μs caddr := by
  by_cases h : f = caddr <;> simp [outgoingTxs, h]

@[simp]
theorem outgoingTxs_cons_deploy (o f t : Address) (amt : ℕ)
    (wc : WeakContract) (setupSv : SerializedValue) (μs : List ChainStepLabel) (caddr : Address) :
    outgoingTxs (.deploy o f t amt wc setupSv :: μs) caddr =
      if f = caddr then ⟨o, f, t, amt, .deploy wc setupSv⟩ :: outgoingTxs μs caddr
      else outgoingTxs μs caddr := by
  by_cases h : f = caddr <;> simp [outgoingTxs, h]

@[simp]
theorem outgoingTxs_append (μs₁ μs₂ : List ChainStepLabel) (caddr : Address) :
    outgoingTxs (μs₁ ++ μs₂) caddr = outgoingTxs μs₁ caddr ++ outgoingTxs μs₂ caddr := by
  simp [outgoingTxs, List.filterMap_append]

@[simp]
theorem outgoingCallsTo_nil (fromAddr toAddr : Address) :
    outgoingCallsTo [] fromAddr toAddr = [] := rfl

@[simp]
theorem outgoingCallsTo_cons_block (h : BlockHeader) (acts : List Action)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    outgoingCallsTo (.block h acts :: μs) fromAddr toAddr =
      outgoingCallsTo μs fromAddr toAddr := rfl

@[simp]
theorem outgoingCallsTo_cons_transfer (o f t : Address) (amt : ℕ)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    outgoingCallsTo (.transfer o f t amt :: μs) fromAddr toAddr =
      outgoingCallsTo μs fromAddr toAddr := rfl

@[simp]
theorem outgoingCallsTo_cons_deploy (o f t : Address) (amt : ℕ)
    (wc : WeakContract) (setupSv : SerializedValue)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    outgoingCallsTo (.deploy o f t amt wc setupSv :: μs) fromAddr toAddr =
      outgoingCallsTo μs fromAddr toAddr := rfl

@[simp]
theorem outgoingCallsTo_cons_permute (q : List Action)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    outgoingCallsTo (.permute q :: μs) fromAddr toAddr =
      outgoingCallsTo μs fromAddr toAddr := rfl

@[simp]
theorem outgoingCallsTo_cons_call (o f t : Address) (amt : ℕ) (msg : Option SerializedValue)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    outgoingCallsTo (.call o f t amt msg :: μs) fromAddr toAddr =
      if f = fromAddr ∧ t = toAddr then
        ⟨o, f, t, amt, .call msg⟩ :: outgoingCallsTo μs fromAddr toAddr
      else outgoingCallsTo μs fromAddr toAddr := by
  by_cases h : f = fromAddr ∧ t = toAddr <;> simp [outgoingCallsTo, h]

@[simp]
theorem outgoingCallsTo_append (μs₁ μs₂ : List ChainStepLabel) (fromAddr toAddr : Address) :
    outgoingCallsTo (μs₁ ++ μs₂) fromAddr toAddr =
      outgoingCallsTo μs₁ fromAddr toAddr ++ outgoingCallsTo μs₂ fromAddr toAddr := by
  simp [outgoingCallsTo, List.filterMap_append]

@[simp]
theorem incomingRawCalls_nil (caddr : Address) : incomingRawCalls [] caddr = [] := rfl

@[simp]
theorem incomingRawCalls_cons_block (h : BlockHeader) (acts : List Action)
    (μs : List ChainStepLabel) (caddr : Address) :
    incomingRawCalls (.block h acts :: μs) caddr = incomingRawCalls μs caddr := rfl

@[simp]
theorem incomingRawCalls_cons_transfer (o f t : Address) (amt : ℕ)
    (μs : List ChainStepLabel) (caddr : Address) :
    incomingRawCalls (.transfer o f t amt :: μs) caddr = incomingRawCalls μs caddr := rfl

@[simp]
theorem incomingRawCalls_cons_deploy (o f t : Address) (amt : ℕ)
    (wc : WeakContract) (setupSv : SerializedValue) (μs : List ChainStepLabel) (caddr : Address) :
    incomingRawCalls (.deploy o f t amt wc setupSv :: μs) caddr =
      incomingRawCalls μs caddr := rfl

@[simp]
theorem incomingRawCalls_cons_permute (q : List Action)
    (μs : List ChainStepLabel) (caddr : Address) :
    incomingRawCalls (.permute q :: μs) caddr = incomingRawCalls μs caddr := rfl

@[simp]
theorem incomingRawCalls_cons_call (o f t : Address) (amt : ℕ) (msg : Option SerializedValue)
    (μs : List ChainStepLabel) (caddr : Address) :
    incomingRawCalls (.call o f t amt msg :: μs) caddr =
      if t = caddr then ⟨o, f, t, amt, .call msg⟩ :: incomingRawCalls μs caddr
      else incomingRawCalls μs caddr := by
  by_cases h : t = caddr <;> simp [incomingRawCalls, h]

@[simp]
theorem incomingRawCalls_append (μs₁ μs₂ : List ChainStepLabel) (caddr : Address) :
    incomingRawCalls (μs₁ ++ μs₂) caddr =
      incomingRawCalls μs₁ caddr ++ incomingRawCalls μs₂ caddr := by
  simp [incomingRawCalls, List.filterMap_append]

/-- Semantic characterization of `incomingRawCallsFrom`. -/
theorem incomingRawCallsFrom_eq_filter (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingRawCallsFrom μs fromAddr toAddr =
      (incomingRawCalls μs toAddr).filter (fun tx ↦ tx.txFrom == fromAddr) := rfl

@[simp]
theorem incomingRawCallsFrom_nil (fromAddr toAddr : Address) :
    incomingRawCallsFrom [] fromAddr toAddr = [] := rfl

@[simp]
theorem incomingCalls_nil (Msg : Type) [Serializable Msg] (caddr : Address) :
    incomingCalls Msg [] caddr = [] := rfl

@[simp]
theorem incomingCalls_cons_block (Msg : Type) [Serializable Msg]
    (h : BlockHeader) (acts : List Action) (μs : List ChainStepLabel) (caddr : Address) :
    incomingCalls Msg (.block h acts :: μs) caddr = incomingCalls Msg μs caddr := rfl

@[simp]
theorem incomingCalls_cons_transfer (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (μs : List ChainStepLabel) (caddr : Address) :
    incomingCalls Msg (.transfer o f t amt :: μs) caddr = incomingCalls Msg μs caddr := rfl

@[simp]
theorem incomingCalls_cons_deploy (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (wc : WeakContract) (setupSv : SerializedValue)
    (μs : List ChainStepLabel) (caddr : Address) :
    incomingCalls Msg (.deploy o f t amt wc setupSv :: μs) caddr =
      incomingCalls Msg μs caddr := rfl

@[simp]
theorem incomingCalls_cons_permute (Msg : Type) [Serializable Msg]
    (q : List Action) (μs : List ChainStepLabel) (caddr : Address) :
    incomingCalls Msg (.permute q :: μs) caddr = incomingCalls Msg μs caddr := rfl

@[simp]
theorem incomingCalls_cons_call (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (msgSvOpt : Option SerializedValue)
    (μs : List ChainStepLabel) (caddr : Address) :
    incomingCalls Msg (.call o f t amt msgSvOpt :: μs) caddr =
      if t = caddr then
        match deserializeOpt Msg msgSvOpt with
        | some msgOpt => ⟨o, f, amt, msgOpt⟩ :: incomingCalls Msg μs caddr
        | none => incomingCalls Msg μs caddr
      else incomingCalls Msg μs caddr := by
  by_cases h : t = caddr
  · subst h
    cases hDes : deserializeOpt Msg msgSvOpt <;> simp [incomingCalls, hDes]
  · simp [incomingCalls, h]

@[simp]
theorem incomingCalls_append (Msg : Type) [Serializable Msg]
    (μs₁ μs₂ : List ChainStepLabel) (caddr : Address) :
    incomingCalls Msg (μs₁ ++ μs₂) caddr =
      incomingCalls Msg μs₁ caddr ++ incomingCalls Msg μs₂ caddr := by
  simp [incomingCalls, List.filterMap_append]

/-- Semantic characterization of `incomingCallsFrom`. -/
theorem incomingCallsFrom_eq_filter (Msg : Type) [Serializable Msg]
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg μs fromAddr toAddr =
      (incomingCalls Msg μs toAddr).filter (fun ci ↦ ci.callFrom == fromAddr) := rfl

@[simp]
theorem incomingCallsFrom_nil (Msg : Type) [Serializable Msg] (fromAddr toAddr : Address) :
    incomingCallsFrom Msg [] fromAddr toAddr = [] := rfl

@[simp]
theorem incomingCallsFrom_cons_block (Msg : Type) [Serializable Msg]
    (h : BlockHeader) (acts : List Action) (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg (.block h acts :: μs) fromAddr toAddr =
      incomingCallsFrom Msg μs fromAddr toAddr := rfl

@[simp]
theorem incomingCallsFrom_cons_transfer (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg (.transfer o f t amt :: μs) fromAddr toAddr =
      incomingCallsFrom Msg μs fromAddr toAddr := rfl

@[simp]
theorem incomingCallsFrom_cons_deploy (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (wc : WeakContract) (setupSv : SerializedValue)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg (.deploy o f t amt wc setupSv :: μs) fromAddr toAddr =
      incomingCallsFrom Msg μs fromAddr toAddr := rfl

@[simp]
theorem incomingCallsFrom_cons_permute (Msg : Type) [Serializable Msg]
    (q : List Action) (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg (.permute q :: μs) fromAddr toAddr =
      incomingCallsFrom Msg μs fromAddr toAddr := rfl

@[simp]
theorem incomingCallsFrom_cons_call (Msg : Type) [Serializable Msg]
    (o f t : Address) (amt : ℕ) (msgSvOpt : Option SerializedValue)
    (μs : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg (.call o f t amt msgSvOpt :: μs) fromAddr toAddr =
      if t = toAddr then
        match deserializeOpt Msg msgSvOpt with
        | some msgOpt =>
          if f = fromAddr then ⟨o, f, amt, msgOpt⟩ :: incomingCallsFrom Msg μs fromAddr toAddr
          else incomingCallsFrom Msg μs fromAddr toAddr
        | none => incomingCallsFrom Msg μs fromAddr toAddr
      else incomingCallsFrom Msg μs fromAddr toAddr := by
  simp only [incomingCallsFrom, incomingCalls_cons_call]
  by_cases hTo : t = toAddr
  · simp only [hTo, ↓reduceIte]
    cases hDes : deserializeOpt Msg msgSvOpt with
    | none => rfl
    | some msgOpt =>
      by_cases hFrom : f = fromAddr <;> simp [hFrom]
  · simp [hTo]

@[simp]
theorem incomingCallsFrom_append (Msg : Type) [Serializable Msg]
    (μs₁ μs₂ : List ChainStepLabel) (fromAddr toAddr : Address) :
    incomingCallsFrom Msg (μs₁ ++ μs₂) fromAddr toAddr =
      incomingCallsFrom Msg μs₁ fromAddr toAddr ++ incomingCallsFrom Msg μs₂ fromAddr toAddr := by
  simp [incomingCallsFrom, List.filter_append]

/-- Appending steps after a deployment preserves `deploymentInfoRaw`. -/
theorem deploymentInfoRaw_append_of_some {μs₁ μs₂ : List ChainStepLabel} {caddr : Address}
    {d : DeploymentInfo SerializedValue} (h : deploymentInfoRaw μs₁ caddr = some d) :
    deploymentInfoRaw (μs₁ ++ μs₂) caddr = some d := by
  induction μs₁ with
  | nil => simp [deploymentInfoRaw] at h
  | cons μ μs ih =>
    cases μ with
    | deploy o f t amt wc setupSv =>
      simp only [List.cons_append, deploymentInfoRaw] at h ⊢
      split_ifs at h ⊢ with hEq
      · exact h
      · exact ih h
    | block _ _ => exact ih h
    | transfer _ _ _ _ => exact ih h
    | call _ _ _ _ _ => exact ih h
    | permute _ => exact ih h

/-- If no deployment for `caddr` occurred in `μs₁`, `deploymentInfoRaw` on `μs₁ ++ μs₂` reduces to
`μs₂`. -/
theorem deploymentInfoRaw_append_of_none {μs₁ μs₂ : List ChainStepLabel} {caddr : Address}
    (h : deploymentInfoRaw μs₁ caddr = none) :
    deploymentInfoRaw (μs₁ ++ μs₂) caddr = deploymentInfoRaw μs₂ caddr := by
  induction μs₁ with
  | nil => rfl
  | cons μ μs ih =>
    cases μ with
    | deploy o f t amt wc setupSv =>
      simp only [List.cons_append, deploymentInfoRaw] at h ⊢
      split_ifs at h ⊢ with hEq
      exact ih h
    | block _ _ => exact ih h
    | transfer _ _ _ _ => exact ih h
    | call _ _ _ _ _ => exact ih h
    | permute _ => exact ih h

/-- Appending steps after a deployment preserves typed `deploymentInfo`. -/
theorem deploymentInfo_append_of_some {Setup : Type} [Serializable Setup]
    {μs₁ μs₂ : List ChainStepLabel} {caddr : Address} {d : DeploymentInfo Setup}
    (h : deploymentInfo Setup μs₁ caddr = some d) :
    deploymentInfo Setup (μs₁ ++ μs₂) caddr = some d := by
  simp only [deploymentInfo] at h ⊢
  cases hRaw : deploymentInfoRaw μs₁ caddr with
  | none => simp [hRaw] at h
  | some dRaw =>
    rw [hRaw] at h
    rw [deploymentInfoRaw_append_of_some hRaw]
    exact h

/-- If no deployment for `caddr` occurred in `μs₁`, typed `deploymentInfo` reduces to `μs₂`. -/
theorem deploymentInfo_append_of_none {Setup : Type} [Serializable Setup]
    {μs₁ μs₂ : List ChainStepLabel} {caddr : Address}
    (h : deploymentInfoRaw μs₁ caddr = none) :
    deploymentInfo Setup (μs₁ ++ μs₂) caddr = deploymentInfo Setup μs₂ caddr := by
  simp [deploymentInfo, deploymentInfoRaw_append_of_none h]

/-- Filtering `outgoingTxs` for calls to `toAddr` equals `outgoingCallsTo`. -/
theorem outgoingCallsTo_eq_filter_outgoingTxs (μs : List ChainStepLabel)
    (fromAddr toAddr : Address) :
    outgoingCallsTo μs fromAddr toAddr =
      (outgoingTxs μs fromAddr).filter fun tx ↦
        tx.txTo == toAddr && match tx.txBody with | .call _ => true | _ => false := by
  induction μs with
  | nil => rfl
  | cons μ μs ih =>
    cases μ with
    | block _ _ => exact ih
    | permute _ => exact ih
    | transfer o f t amt =>
      simp only [outgoingCallsTo, outgoingTxs, ChainStepLabel.toTx?, List.filterMap_cons] at ih ⊢
      by_cases hFrom : f = fromAddr <;> simp [hFrom, ih]
    | deploy o f t amt wc setup =>
      simp only [outgoingCallsTo, outgoingTxs, ChainStepLabel.toTx?, List.filterMap_cons] at ih ⊢
      by_cases hFrom : f = fromAddr <;> simp [hFrom, ih]
    | call o f t amt msg =>
      simp only [outgoingCallsTo, outgoingTxs, ChainStepLabel.toTx?, List.filterMap_cons] at ih ⊢
      by_cases hFrom : f = fromAddr
      · by_cases hTo : t = toAddr <;> simp [hFrom, hTo, ih]
      · simp [hFrom, ih]

end Papers.arxiv_2203_08016
