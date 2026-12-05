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

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2203_08016.Dexter2FA12

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dexter2 Constant Product Market Maker (`Dexter2CPMM`)

Formalization of the main Dexter2 Constant Product Market Maker (CPMM) contract (Sections 3.1,
4.1.2, and 4.3.1) from Nielsen, Annenkov, and Spitters, *Formalising Decentralised Exchanges in
Coq* (`arXiv:2203.08016`).

## Main definitions

- `Papers.arxiv_2203_08016.FA2Msg` and `Papers.arxiv_2203_08016.FA2ReceiverMsg`: FA2 token
  interface and callback wrapper (`main.tex:558–563`).
- `Papers.arxiv_2203_08016.CpmmSetup`, `Papers.arxiv_2203_08016.CpmmState`,
  `Papers.arxiv_2203_08016.DexterMsg`, `Papers.arxiv_2203_08016.CpmmMsg`, and
  `Papers.arxiv_2203_08016.dexter2CpmmContract`: Complete 11-entrypoint CPMM contract
  implementation, including verbatim `xtzToToken` (Figure 3, `main.tex:576–588`).

## Main results

- Functional correctness (necessary & sufficient success conditions, exact state updates, and
  emitted actions) for all 11 entrypoints: `addLiquidity_correct`, `removeLiquidity_correct`,
  `xtzToToken_correct`, `tokenToXtz_correct`, `tokenToToken_correct`, `setBaker_correct`,
  `setManager_correct`, `setLqtAddress_correct`, `updateTokenPool_correct`,
  `updateTokenPoolInternal_correct`, and `defaultEntrypoint_correct`.
- Constant-product market invariant (`main.tex:483`): `xtzToToken_constant_product_nondecreasing`,
  `tokenToXtz_constant_product_nondecreasing`, `tokenToToken_constant_product_nondecreasing`, and
  `zeroFee_constant_product`.
-/

public section

namespace Papers.arxiv_2203_08016

/-! ### FA2 Token Communication Types (Section 4.1.2) -/

/-- A single transfer destination inside an FA2 `transfer` batch. -/
@[ext]
structure FA2TransferDest where
  /-- Recipient address. -/
  toAddr : Address
  /-- FA2 token identifier. -/
  tokenId : ℕ
  /-- Token amount transferred. -/
  amount : ℕ
  deriving DecidableEq, Repr

/-- An FA2 transfer batch item from a single sender. -/
@[ext]
structure FA2Transfer where
  /-- Source account debited by the transfer. -/
  fromAddr : Address
  /-- Destination transfers. -/
  txs : List FA2TransferDest
  deriving DecidableEq, Repr

/-- A single balance query inside an FA2 `balance_of` request. -/
@[ext]
structure BalanceOfRequest where
  /-- Account whose balance is queried. -/
  owner : Address
  /-- FA2 token identifier. -/
  tokenId : ℕ
  deriving DecidableEq, Repr

/-- A single balance response returned by an FA2 token contract callback. -/
@[ext]
structure BalanceOfResponse where
  /-- Original query echoed back. -/
  request : BalanceOfRequest
  /-- Token balance held by `request.owner`. -/
  balance : ℕ
  deriving DecidableEq, Repr

/-- Outgoing calls to an FA2 token contract used by Dexter2. -/
inductive FA2Msg where
  | transfer (transfers : List FA2Transfer)
  | balanceOf (requests : List BalanceOfRequest) (callback : Address)
  deriving DecidableEq, Repr

/-- Callback message wrapper enabling contracts to receive FA2 `balance_of` responses
(`FA2Token.FA2ReceiverMsg` in `main.tex:560–563`). -/
inductive FA2ReceiverMsg (Msg' : Type) where
  | receiveBalanceOfParam (responses : List BalanceOfResponse)
  | otherMsg (msg : Msg')
  deriving DecidableEq, Repr

instance instSerializableFA2TransferDest : Serializable FA2TransferDest where
  serialize d := .tagged "FA2.TransferDest"
    (Serializable.serialize (d.toAddr, (d.tokenId, d.amount)))
  deserialize
    | .tagged "FA2.TransferDest" v => do
      let (t, (tid, amt)) ← Serializable.deserialize (α := Address × ℕ × ℕ) v
      some ⟨t, tid, amt⟩
    | _ => none
  deserialize_serialize d := by cases d; simp

instance instSerializableFA2Transfer : Serializable FA2Transfer where
  serialize t := .tagged "FA2.Transfer" (Serializable.serialize (t.fromAddr, t.txs))
  deserialize
    | .tagged "FA2.Transfer" v => do
      let (f, txs) ← Serializable.deserialize (α := Address × List FA2TransferDest) v
      some ⟨f, txs⟩
    | _ => none
  deserialize_serialize t := by cases t; simp

instance instSerializableBalanceOfRequest : Serializable BalanceOfRequest where
  serialize r := .tagged "FA2.BalanceOfRequest" (Serializable.serialize (r.owner, r.tokenId))
  deserialize
    | .tagged "FA2.BalanceOfRequest" v => do
      let (o, tid) ← Serializable.deserialize (α := Address × ℕ) v
      some ⟨o, tid⟩
    | _ => none
  deserialize_serialize r := by cases r; simp

instance instSerializableBalanceOfResponse : Serializable BalanceOfResponse where
  serialize r := .tagged "FA2.BalanceOfResponse" (Serializable.serialize (r.request, r.balance))
  deserialize
    | .tagged "FA2.BalanceOfResponse" v => do
      let (req, bal) ← Serializable.deserialize (α := BalanceOfRequest × ℕ) v
      some ⟨req, bal⟩
    | _ => none
  deserialize_serialize r := by cases r; simp

instance instSerializableFA2Msg : Serializable FA2Msg where
  serialize
    | .transfer ts => .tagged "FA2.Msg.transfer" (Serializable.serialize ts)
    | .balanceOf reqs cb => .tagged "FA2.Msg.balanceOf" (Serializable.serialize (reqs, cb))
  deserialize
    | .tagged "FA2.Msg.transfer" v => (Serializable.deserialize v).map FA2Msg.transfer
    | .tagged "FA2.Msg.balanceOf" v => do
      let (reqs, cb) ← Serializable.deserialize (α := List BalanceOfRequest × Address) v
      some (.balanceOf reqs cb)
    | _ => none
  deserialize_serialize m := by cases m <;> simp

instance instSerializableFA2ReceiverMsg {Msg' : Type} [Serializable Msg'] :
    Serializable (FA2ReceiverMsg Msg') where
  serialize
    | .receiveBalanceOfParam rs => .tagged "FA2ReceiverMsg.balanceOf" (Serializable.serialize rs)
    | .otherMsg m => .tagged "FA2ReceiverMsg.other" (Serializable.serialize m)
  deserialize
    | .tagged "FA2ReceiverMsg.balanceOf" v =>
      (Serializable.deserialize v).map FA2ReceiverMsg.receiveBalanceOfParam
    | .tagged "FA2ReceiverMsg.other" v =>
      (Serializable.deserialize v).map FA2ReceiverMsg.otherMsg
    | _ => none
  deserialize_serialize m := by cases m <;> simp

/-- Serialized `FA2Msg` values never deserialize as `LqtMsg` (distinct type tags). -/
@[simp]
theorem deserialize_lqtMsg_of_serialize_fa2Msg (m : FA2Msg) :
    Serializable.deserialize (α := LqtMsg) (Serializable.serialize m) = none := by
  cases m <;> rfl

/-- Serialized `FA2ReceiverMsg` values never deserialize as `LqtMsg` (distinct type tags). -/
@[simp]
theorem deserialize_lqtMsg_of_serialize_fa2ReceiverMsg {Msg' : Type} [Serializable Msg']
    (m : FA2ReceiverMsg Msg') :
    Serializable.deserialize (α := LqtMsg) (Serializable.serialize m) = none := by
  cases m <;> rfl

/-! ### Dexter2CPMM Parameters, Messages, Setup, and State (Section 4.1.2) -/

/-- Parameters for `addLiquidity`. -/
@[ext]
structure AddLiquidityParam where
  /-- Recipient of newly minted liquidity tokens. -/
  owner : Address
  /-- Minimum acceptable minted liquidity tokens. -/
  minLqtMinted : ℕ
  /-- Maximum acceptable traded tokens deposited. -/
  maxTokensDeposited : ℕ
  /-- Expiration slot (`deadline > currentSlot` required). -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Parameters for `removeLiquidity`. -/
@[ext]
structure RemoveLiquidityParam where
  /-- Recipient of withdrawn tez and tokens. -/
  toAddr : Address
  /-- Amount of liquidity tokens to burn. -/
  lqtBurned : ℕ
  /-- Minimum acceptable tez withdrawn. -/
  minXtzWithdrawn : ℕ
  /-- Minimum acceptable traded tokens withdrawn. -/
  minTokensWithdrawn : ℕ
  /-- Expiration slot (`deadline > currentSlot` required). -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Parameters for `xtzToToken` (`xtz_to_token_param` in Figure 3, `main.tex:576–588`). -/
@[ext]
structure XtzToTokenParam where
  /-- Recipient of purchased tokens (`tokens_to`). -/
  tokensTo : Address
  /-- Minimum acceptable purchased tokens (`minTokensBought`). -/
  minTokensBought : ℕ
  /-- Expiration slot (`xtt_deadline`). -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Parameters for `tokenToXtz`. -/
@[ext]
structure TokenToXtzParam where
  /-- Recipient of purchased tez. -/
  toAddr : Address
  /-- Amount of traded tokens sold. -/
  tokensSold : ℕ
  /-- Minimum acceptable tez purchased. -/
  minXtzBought : ℕ
  /-- Expiration slot. -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Parameters for `tokenToToken` (two-hop exchange via a second Dexter2 contract). -/
@[ext]
structure TokenToTokenParam where
  /-- Address of the destination Dexter2 main contract. -/
  outputDexterContract : Address
  /-- Minimum acceptable target tokens bought from the second Dexter2 contract. -/
  minTokensBought : ℕ
  /-- Final recipient of target tokens. -/
  toAddr : Address
  /-- Amount of source tokens sold. -/
  tokensSold : ℕ
  /-- Expiration slot. -/
  deadline : ℕ
  deriving DecidableEq, Repr

/-- Parameters for `setBaker`. -/
@[ext]
structure SetBakerParam where
  /-- Optional delegate baker address (baker delegation action omitted in ConCert, §4.1.2). -/
  baker : Option Address
  /-- Whether to permanently freeze baker changes. -/
  freezeBaker : Bool
  deriving DecidableEq, Repr

/-- Non-callback entrypoints of the Dexter2 main CPMM contract (10 constructors; together with
`FA2ReceiverMsg.receiveBalanceOfParam` this gives all 11 entrypoints of Section 3.1). -/
inductive DexterMsg where
  | addLiquidity (param : AddLiquidityParam)
  | removeLiquidity (param : RemoveLiquidityParam)
  | xtzToToken (param : XtzToTokenParam)
  | tokenToXtz (param : TokenToXtzParam)
  | tokenToToken (param : TokenToTokenParam)
  | setBaker (param : SetBakerParam)
  | setManager (newManager : Address)
  | setLqtAddress (newLqtAddress : Address)
  | updateTokenPool
  | default
  deriving DecidableEq, Repr

/-- Full message type of the Dexter2 main contract (`Msg := FA2ReceiverMsg DexterMsg`,
`main.tex:562`). -/
abbrev CpmmMsg := FA2ReceiverMsg DexterMsg

/-- Deployment setup of the Dexter2 main contract (`Setup` in `main.tex:700, 703`). -/
@[ext]
structure CpmmSetup where
  /-- Initial liquidity token supply counter (`lqtTotal_`). -/
  lqtTotal : ℕ
  /-- Initial manager address. -/
  manager : Address
  /-- Address of the traded FA2 token contract. -/
  tokenAddress : Address
  /-- FA2 token identifier. -/
  tokenId : ℕ
  /-- Optional initial liquidity token address (`none` if to be set later via `setLqtAddress`). -/
  lqtAddress : Option Address
  deriving DecidableEq, Repr

/-- Storage state of the Dexter2 main CPMM contract (`State` in `main.tex:554–555`). -/
@[ext]
structure CpmmState where
  /-- Internal counter of traded token reserves (`tokenPool`). -/
  tokenPool : ℕ
  /-- Internal counter of native tez reserves (`xtzPool`). -/
  xtzPool : ℕ
  /-- Internal counter of total liquidity token supply (`lqtTotal`). -/
  lqtTotal : ℕ
  /-- Reentrancy lock set while awaiting `updateTokenPoolInternal` callback. -/
  selfIsUpdatingTokenPool : Bool
  /-- Whether baker delegation has been permanently frozen. -/
  freezeBaker : Bool
  /-- Manager address authorized for administrative entrypoints. -/
  manager : Address
  /-- Paired FA2 traded token contract address. -/
  tokenAddress : Address
  /-- Paired FA2 token identifier. -/
  tokenId : ℕ
  /-- Paired liquidity token contract address (`lqtAddress`). -/
  lqtAddress : Address
  /-- Whether `lqtAddress` has been initialized (either at deploy or via `setLqtAddress`). -/
  lqtAddressSet : Bool
  deriving DecidableEq, Repr

instance instSerializableDexterMsg : Serializable DexterMsg where
  serialize
    | .addLiquidity p => .tagged "Dexter2CPMM.addLiquidity"
        (Serializable.serialize (p.owner, (p.minLqtMinted, (p.maxTokensDeposited, p.deadline))))
    | .removeLiquidity p => .tagged "Dexter2CPMM.removeLiquidity"
        (Serializable.serialize (p.toAddr,
          (p.lqtBurned, (p.minXtzWithdrawn, (p.minTokensWithdrawn, p.deadline)))))
    | .xtzToToken p => .tagged "Dexter2CPMM.xtzToToken"
        (Serializable.serialize (p.tokensTo, (p.minTokensBought, p.deadline)))
    | .tokenToXtz p => .tagged "Dexter2CPMM.tokenToXtz"
        (Serializable.serialize (p.toAddr, (p.tokensSold, (p.minXtzBought, p.deadline))))
    | .tokenToToken p => .tagged "Dexter2CPMM.tokenToToken"
        (Serializable.serialize (p.outputDexterContract,
          (p.minTokensBought, (p.toAddr, (p.tokensSold, p.deadline)))))
    | .setBaker p => .tagged "Dexter2CPMM.setBaker"
        (Serializable.serialize (p.baker, p.freezeBaker))
    | .setManager a => .tagged "Dexter2CPMM.setManager" (Serializable.serialize a)
    | .setLqtAddress a => .tagged "Dexter2CPMM.setLqtAddress" (Serializable.serialize a)
    | .updateTokenPool => .tagged "Dexter2CPMM.updateTokenPool" .unit
    | .default => .tagged "Dexter2CPMM.default" .unit
  deserialize
    | .tagged "Dexter2CPMM.addLiquidity" v => do
      let (o, (minL, (maxT, dl))) ← Serializable.deserialize (α := Address × ℕ × ℕ × ℕ) v
      some (.addLiquidity ⟨o, minL, maxT, dl⟩)
    | .tagged "Dexter2CPMM.removeLiquidity" v => do
      let (toA, (lb, (minX, (minT, dl)))) ←
        Serializable.deserialize (α := Address × ℕ × ℕ × ℕ × ℕ) v
      some (.removeLiquidity ⟨toA, lb, minX, minT, dl⟩)
    | .tagged "Dexter2CPMM.xtzToToken" v => do
      let (toA, (minT, dl)) ← Serializable.deserialize (α := Address × ℕ × ℕ) v
      some (.xtzToToken ⟨toA, minT, dl⟩)
    | .tagged "Dexter2CPMM.tokenToXtz" v => do
      let (toA, (ts, (minX, dl))) ← Serializable.deserialize (α := Address × ℕ × ℕ × ℕ) v
      some (.tokenToXtz ⟨toA, ts, minX, dl⟩)
    | .tagged "Dexter2CPMM.tokenToToken" v => do
      let (outC, (minT, (toA, (ts, dl)))) ←
        Serializable.deserialize (α := Address × ℕ × Address × ℕ × ℕ) v
      some (.tokenToToken ⟨outC, minT, toA, ts, dl⟩)
    | .tagged "Dexter2CPMM.setBaker" v => do
      let (bk, frz) ← Serializable.deserialize (α := Option Address × Bool) v
      some (.setBaker ⟨bk, frz⟩)
    | .tagged "Dexter2CPMM.setManager" v =>
      (Serializable.deserialize v).map DexterMsg.setManager
    | .tagged "Dexter2CPMM.setLqtAddress" v =>
      (Serializable.deserialize v).map DexterMsg.setLqtAddress
    | .tagged "Dexter2CPMM.updateTokenPool" .unit => some .updateTokenPool
    | .tagged "Dexter2CPMM.default" .unit => some .default
    | _ => none
  deserialize_serialize m := by
    cases m <;> simp

instance instSerializableCpmmSetup : Serializable CpmmSetup where
  serialize s := .tagged "Dexter2CPMM.Setup"
    (Serializable.serialize (s.lqtTotal, (s.manager, (s.tokenAddress, (s.tokenId, s.lqtAddress)))))
  deserialize
    | .tagged "Dexter2CPMM.Setup" v => do
      let (lt, (mgr, (tAddr, (tid, lAddr)))) ←
        Serializable.deserialize (α := ℕ × Address × Address × ℕ × Option Address) v
      some ⟨lt, mgr, tAddr, tid, lAddr⟩
    | _ => none
  deserialize_serialize s := by cases s; simp

instance instSerializableCpmmState : Serializable CpmmState where
  serialize s := .tagged "Dexter2CPMM.State"
    (Serializable.serialize
      ((s.tokenPool, (s.xtzPool, s.lqtTotal)),
       ((s.selfIsUpdatingTokenPool, (s.freezeBaker, s.lqtAddressSet)),
        (s.manager, (s.tokenAddress, (s.tokenId, s.lqtAddress))))))
  deserialize
    | .tagged "Dexter2CPMM.State" v => do
      let ((tp, (xp, lt)), ((upd, (frz, lset)), (mgr, (tAddr, (tid, lAddr))))) ←
        Serializable.deserialize
          (α := (ℕ × ℕ × ℕ) × ((Bool × Bool × Bool) × (Address × Address × ℕ × Address))) v
      some ⟨tp, xp, lt, upd, frz, mgr, tAddr, tid, lAddr, lset⟩
    | _ => none
  deserialize_serialize s := by cases s; simp

/-! ### Dexter2CPMM Helper Operations and All 11 Entrypoints -/

/-- Construct an FA2 token transfer operation (`token_transfer` in Figure 3, `main.tex:587`). -/
@[expose]
def tokenTransferOp (state : CpmmState) (fromAddr toAddr : Address) (amount : ℕ) : ActionBody :=
  ActionBody.call state.tokenAddress 0
    (Serializable.serialize
      (FA2Msg.transfer [⟨fromAddr, [⟨toAddr, state.tokenId, amount⟩]⟩]))

/-- Semantic characterization of `tokenTransferOp`. -/
theorem tokenTransferOp_eq (state : CpmmState) (fromAddr toAddr : Address) (amount : ℕ) :
    tokenTransferOp state fromAddr toAddr amount =
      ActionBody.call state.tokenAddress 0
        (Serializable.serialize
          (FA2Msg.transfer [⟨fromAddr, [⟨toAddr, state.tokenId, amount⟩]⟩])) := rfl

@[simp]
theorem tokenTransferOp_amount (state : CpmmState) (fromAddr toAddr : Address) (amount : ℕ) :
    (tokenTransferOp state fromAddr toAddr amount).amount = 0 := rfl

@[simp]
theorem tokenTransferOp_isTo (state : CpmmState) (fromAddr toAddr target : Address) (amount : ℕ) :
    (tokenTransferOp state fromAddr toAddr amount).isTo target =
      (state.tokenAddress == target) := rfl

/-- Construct a `mintOrBurn` operation targeting `state.lqtAddress`. -/
@[expose]
def mintOrBurnOp (state : CpmmState) (quantity : ℤ) (target : Address) : ActionBody :=
  ActionBody.call state.lqtAddress 0
    (Serializable.serialize (LqtMsg.mintOrBurn ⟨quantity, target⟩))

/-- Semantic characterization of `mintOrBurnOp`. -/
theorem mintOrBurnOp_eq (state : CpmmState) (quantity : ℤ) (target : Address) :
    mintOrBurnOp state quantity target =
      ActionBody.call state.lqtAddress 0
        (Serializable.serialize (LqtMsg.mintOrBurn ⟨quantity, target⟩)) := rfl

@[simp]
theorem mintOrBurnOp_amount (state : CpmmState) (quantity : ℤ) (target : Address) :
    (mintOrBurnOp state quantity target).amount = 0 := rfl

@[simp]
theorem mintOrBurnOp_isTo (state : CpmmState) (quantity : ℤ) (target addr : Address) :
    (mintOrBurnOp state quantity target).isTo addr = (state.lqtAddress == addr) := rfl

/-- Entrypoint 1: `addLiquidity` — deposit tez and FA2 tokens proportionally to mint liquidity
tokens. -/
@[expose]
def addLiquidity (chain : Chain) (ctx : ContractCallContext) (state : CpmmState)
    (param : AddLiquidityParam) : Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if param.deadline ≤ chain.currentSlot then none
  if !state.lqtAddressSet then none
  let lqtMinted ← divNat (ctx.ctxAmount * state.lqtTotal) state.xtzPool
  let tokensDeposited ← ceildivNat (ctx.ctxAmount * state.tokenPool) state.xtzPool
  if param.maxTokensDeposited < tokensDeposited then none
  if lqtMinted < param.minLqtMinted then none
  let newState :=
    { state with
      lqtTotal := state.lqtTotal + lqtMinted
      tokenPool := state.tokenPool + tokensDeposited
      xtzPool := state.xtzPool + ctx.ctxAmount }
  let opToken := tokenTransferOp state ctx.ctxFrom ctx.ctxContractAddress tokensDeposited
  let opLqt := mintOrBurnOp state (lqtMinted : ℤ) param.owner
  some (newState, [opToken, opLqt])

/-- Entrypoint 2: `removeLiquidity` — burn liquidity tokens to withdraw proportional tez and FA2
tokens. -/
@[expose]
def removeLiquidity (chain : Chain) (ctx : ContractCallContext) (state : CpmmState)
    (param : RemoveLiquidityParam) : Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if param.deadline ≤ chain.currentSlot then none
  if ctx.ctxAmount ≠ 0 then none
  if !state.lqtAddressSet then none
  let xtzWithdrawn ← divNat (param.lqtBurned * state.xtzPool) state.lqtTotal
  let tokensWithdrawn ← divNat (param.lqtBurned * state.tokenPool) state.lqtTotal
  if xtzWithdrawn < param.minXtzWithdrawn then none
  if tokensWithdrawn < param.minTokensWithdrawn then none
  let newLqtTotal ← subNat state.lqtTotal param.lqtBurned
  let newTokenPool ← subNat state.tokenPool tokensWithdrawn
  let newXtzPool ← subNat state.xtzPool xtzWithdrawn
  let newState :=
    { state with
      lqtTotal := newLqtTotal
      tokenPool := newTokenPool
      xtzPool := newXtzPool }
  let opLqt := mintOrBurnOp state (-(param.lqtBurned : ℤ)) ctx.ctxFrom
  let opToken := tokenTransferOp state ctx.ctxContractAddress param.toAddr tokensWithdrawn
  let opXtz := ActionBody.transfer param.toAddr xtzWithdrawn
  some (newState, [opLqt, opToken, opXtz])

/-- Entrypoint 3: `xtzToToken` — verbatim translation of Figure 3 (`main.tex:576–588`). -/
@[expose]
def xtzToToken (chain : Chain) (ctx : ContractCallContext) (state : CpmmState)
    (param : XtzToTokenParam) : Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if param.deadline ≤ chain.currentSlot then none
  let tokensBought ← divNat (ctx.ctxAmount * 997 * state.tokenPool)
    (state.xtzPool * 1000 + ctx.ctxAmount * 997)
  if tokensBought < param.minTokensBought then none
  let newTokenPool ← subNat state.tokenPool tokensBought
  let newState :=
    { state with
      xtzPool := state.xtzPool + ctx.ctxAmount
      tokenPool := newTokenPool }
  let op := tokenTransferOp state ctx.ctxContractAddress param.tokensTo tokensBought
  some (newState, [op])

/-- Entrypoint 4: `tokenToXtz` — sell FA2 tokens for tez with a 0.3% fee (`997 / 1000`). -/
@[expose]
def tokenToXtz (chain : Chain) (ctx : ContractCallContext) (state : CpmmState)
    (param : TokenToXtzParam) : Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if param.deadline ≤ chain.currentSlot then none
  if ctx.ctxAmount ≠ 0 then none
  let xtzBought ← divNat (param.tokensSold * 997 * state.xtzPool)
    (state.tokenPool * 1000 + param.tokensSold * 997)
  if xtzBought < param.minXtzBought then none
  let newXtzPool ← subNat state.xtzPool xtzBought
  let newState :=
    { state with
      tokenPool := state.tokenPool + param.tokensSold
      xtzPool := newXtzPool }
  let opToken := tokenTransferOp state ctx.ctxFrom ctx.ctxContractAddress param.tokensSold
  let opXtz := ActionBody.transfer param.toAddr xtzBought
  some (newState, [opToken, opXtz])

/-- Entrypoint 5: `tokenToToken` — swap FA2 tokens for another token by forwarding `xtzBought`
to `param.outputDexterContract`'s `xtzToToken` entrypoint. -/
@[expose]
def tokenToToken (chain : Chain) (ctx : ContractCallContext) (state : CpmmState)
    (param : TokenToTokenParam) : Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if param.deadline ≤ chain.currentSlot then none
  if ctx.ctxAmount ≠ 0 then none
  let xtzBought ← divNat (param.tokensSold * 997 * state.xtzPool)
    (state.tokenPool * 1000 + param.tokensSold * 997)
  let newXtzPool ← subNat state.xtzPool xtzBought
  let newState :=
    { state with
      tokenPool := state.tokenPool + param.tokensSold
      xtzPool := newXtzPool }
  let opToken := tokenTransferOp state ctx.ctxFrom ctx.ctxContractAddress param.tokensSold
  let xttParam : XtzToTokenParam :=
    { tokensTo := param.toAddr
      minTokensBought := param.minTokensBought
      deadline := param.deadline }
  let opCall := ActionBody.call param.outputDexterContract xtzBought
    (Serializable.serialize (FA2ReceiverMsg.otherMsg (DexterMsg.xtzToToken xttParam)))
  some (newState, [opToken, opCall])

/-- Entrypoint 6: `setBaker` — update `freezeBaker` (baker delegation action omitted in ConCert,
Section 4.1.2 `main.tex:565–566`). -/
@[expose]
def setBaker (ctx : ContractCallContext) (state : CpmmState) (param : SetBakerParam) :
    Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if ctx.ctxAmount ≠ 0 then none
  if ctx.ctxFrom ≠ state.manager then none
  if state.freezeBaker then none
  some ({ state with freezeBaker := param.freezeBaker }, [])

/-- Entrypoint 7: `setManager` — update the contract manager. -/
@[expose]
def setManager (ctx : ContractCallContext) (state : CpmmState) (newManager : Address) :
    Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if ctx.ctxAmount ≠ 0 then none
  if ctx.ctxFrom ≠ state.manager then none
  some ({ state with manager := newManager }, [])

/-- Entrypoint 8: `setLqtAddress` — one-time pairing with the liquidity token contract. -/
@[expose]
def setLqtAddress (ctx : ContractCallContext) (state : CpmmState) (newLqtAddress : Address) :
    Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if ctx.ctxAmount ≠ 0 then none
  if ctx.ctxFrom ≠ state.manager then none
  if state.lqtAddressSet then none
  some ({ state with lqtAddress := newLqtAddress, lqtAddressSet := true }, [])

/-- Entrypoint 9: `updateTokenPool` — lock contract and query `balance_of` from the FA2 token
contract. -/
@[expose]
def updateTokenPool (ctx : ContractCallContext) (state : CpmmState) :
    Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  if ctx.ctxAmount ≠ 0 then none
  if ctx.ctxFrom ≠ ctx.ctxOrigin then none
  let newState := { state with selfIsUpdatingTokenPool := true }
  let op := ActionBody.call state.tokenAddress 0
    (Serializable.serialize
      (FA2Msg.balanceOf [⟨ctx.ctxContractAddress, state.tokenId⟩] ctx.ctxContractAddress))
  some (newState, [op])

/-- Entrypoint 10: `updateTokenPoolInternal` — callback from the FA2 token contract updating
`tokenPool` and clearing `selfIsUpdatingTokenPool`. -/
@[expose]
def updateTokenPoolInternal (ctx : ContractCallContext) (state : CpmmState)
    (responses : List BalanceOfResponse) : Option (CpmmState × List ActionBody) := do
  if !state.selfIsUpdatingTokenPool then none
  if ctx.ctxAmount ≠ 0 then none
  if ctx.ctxFrom ≠ state.tokenAddress then none
  match responses with
  | [] => none
  | resp :: _ =>
    let newState := { state with tokenPool := resp.balance, selfIsUpdatingTokenPool := false }
    some (newState, [])

/-- Entrypoint 11: `default` — accept tez donations and credit `xtzPool`. -/
@[expose]
def defaultEntrypoint (ctx : ContractCallContext) (state : CpmmState) :
    Option (CpmmState × List ActionBody) := do
  if state.selfIsUpdatingTokenPool then none
  some ({ state with xtzPool := state.xtzPool + ctx.ctxAmount }, [])

/-- Initialization function of `Dexter2CPMM`. Always initializes `tokenPool = 0` and
`xtzPool = 0` (footnote 8, `main.tex:654–656`). -/
@[expose]
def cpmmInit (_chain : Chain) (_ctx : ContractCallContext) (setup : CpmmSetup) :
    Option CpmmState :=
  match setup.lqtAddress with
  | some lAddr =>
    some
      { tokenPool := 0
        xtzPool := 0
        lqtTotal := setup.lqtTotal
        selfIsUpdatingTokenPool := false
        freezeBaker := false
        manager := setup.manager
        tokenAddress := setup.tokenAddress
        tokenId := setup.tokenId
        lqtAddress := lAddr
        lqtAddressSet := true }
  | none =>
    some
      { tokenPool := 0
        xtzPool := 0
        lqtTotal := setup.lqtTotal
        selfIsUpdatingTokenPool := false
        freezeBaker := false
        manager := setup.manager
        tokenAddress := setup.tokenAddress
        tokenId := setup.tokenId
        lqtAddress := Address.contract 0
        lqtAddressSet := false }

/-- Main receive dispatcher of `Dexter2CPMM` across all 11 entrypoints (and bare tez transfers
routed to `defaultEntrypoint`). -/
@[expose]
def cpmmReceive (chain : Chain) (ctx : ContractCallContext) (state : CpmmState) :
    Option CpmmMsg → Option (CpmmState × List ActionBody)
  | none => defaultEntrypoint ctx state
  | some (.receiveBalanceOfParam responses) => updateTokenPoolInternal ctx state responses
  | some (.otherMsg (.addLiquidity p)) => addLiquidity chain ctx state p
  | some (.otherMsg (.removeLiquidity p)) => removeLiquidity chain ctx state p
  | some (.otherMsg (.xtzToToken p)) => xtzToToken chain ctx state p
  | some (.otherMsg (.tokenToXtz p)) => tokenToXtz chain ctx state p
  | some (.otherMsg (.tokenToToken p)) => tokenToToken chain ctx state p
  | some (.otherMsg (.setBaker p)) => setBaker ctx state p
  | some (.otherMsg (.setManager m)) => setManager ctx state m
  | some (.otherMsg (.setLqtAddress a)) => setLqtAddress ctx state a
  | some (.otherMsg .updateTokenPool) => updateTokenPool ctx state
  | some (.otherMsg .default) => defaultEntrypoint ctx state

/-- The Dexter2 main CPMM contract as a typed ConCert `Contract`. -/
@[expose]
def dexter2CpmmContract : Contract CpmmSetup CpmmMsg CpmmState where
  init := cpmmInit
  receive := cpmmReceive

/-- Characterization of `dexter2CpmmContract.init`: initializes `xtzPool = 0` and
`lqtTotal = setup.lqtTotal`. -/
theorem dexter2CpmmContract_init_eq_some {chain : Chain} {ctx : ContractCallContext}
    {setup : CpmmSetup} {st : CpmmState}
    (h : dexter2CpmmContract.init chain ctx setup = some st) :
    st.xtzPool = 0 ∧ st.lqtTotal = setup.lqtTotal := by
  simp only [dexter2CpmmContract, cpmmInit] at h
  cases hOpt : setup.lqtAddress <;> simp only [hOpt] at h <;>
    cases Option.some.inj h <;> exact ⟨rfl, rfl⟩

@[simp]
theorem dexter2CpmmContract_receive_none (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) :
    dexter2CpmmContract.receive chain ctx state none = defaultEntrypoint ctx state := rfl

@[simp]
theorem dexter2CpmmContract_receive_balanceOf (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (responses : List BalanceOfResponse) :
    dexter2CpmmContract.receive chain ctx state (some (.receiveBalanceOfParam responses)) =
      updateTokenPoolInternal ctx state responses := rfl

@[simp]
theorem dexter2CpmmContract_receive_addLiquidity (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (p : AddLiquidityParam) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.addLiquidity p))) =
      addLiquidity chain ctx state p := rfl

@[simp]
theorem dexter2CpmmContract_receive_removeLiquidity (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (p : RemoveLiquidityParam) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.removeLiquidity p))) =
      removeLiquidity chain ctx state p := rfl

@[simp]
theorem dexter2CpmmContract_receive_xtzToToken (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (p : XtzToTokenParam) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.xtzToToken p))) =
      xtzToToken chain ctx state p := rfl

@[simp]
theorem dexter2CpmmContract_receive_tokenToXtz (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (p : TokenToXtzParam) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.tokenToXtz p))) =
      tokenToXtz chain ctx state p := rfl

@[simp]
theorem dexter2CpmmContract_receive_tokenToToken (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (p : TokenToTokenParam) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.tokenToToken p))) =
      tokenToToken chain ctx state p := rfl

@[simp]
theorem dexter2CpmmContract_receive_setBaker (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (p : SetBakerParam) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.setBaker p))) =
      setBaker ctx state p := rfl

@[simp]
theorem dexter2CpmmContract_receive_setManager (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (m : Address) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.setManager m))) =
      setManager ctx state m := rfl

@[simp]
theorem dexter2CpmmContract_receive_setLqtAddress (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) (a : Address) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg (.setLqtAddress a))) =
      setLqtAddress ctx state a := rfl

@[simp]
theorem dexter2CpmmContract_receive_updateTokenPool (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg .updateTokenPool)) =
      updateTokenPool ctx state := rfl

@[simp]
theorem dexter2CpmmContract_receive_default (chain : Chain) (ctx : ContractCallContext)
    (state : CpmmState) :
    dexter2CpmmContract.receive chain ctx state (some (.otherMsg .default)) =
      defaultEntrypoint ctx state := rfl

/-! ### Functional Correctness of All 11 Entrypoints (Section 4.3.1) -/

/-- Functional correctness of `addLiquidity` (Section 4.3.1). -/
theorem addLiquidity_correct (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : AddLiquidityParam) (acts : List ActionBody) :
    addLiquidity chain ctx state param = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      chain.currentSlot < param.deadline ∧
      state.lqtAddressSet = true ∧
      state.xtzPool ≠ 0 ∧
      let lqtMinted := (ctx.ctxAmount * state.lqtTotal) / state.xtzPool
      let tokensDeposited :=
        if (ctx.ctxAmount * state.tokenPool) % state.xtzPool = 0 then
          (ctx.ctxAmount * state.tokenPool) / state.xtzPool
        else (ctx.ctxAmount * state.tokenPool) / state.xtzPool + 1
      tokensDeposited ≤ param.maxTokensDeposited ∧
      param.minLqtMinted ≤ lqtMinted ∧
      newState =
        { state with
          lqtTotal := state.lqtTotal + lqtMinted
          tokenPool := state.tokenPool + tokensDeposited
          xtzPool := state.xtzPool + ctx.ctxAmount } ∧
      acts =
        [ tokenTransferOp state ctx.ctxFrom ctx.ctxContractAddress tokensDeposited
        , mintOrBurnOp state (lqtMinted : ℤ) param.owner ] := by
  unfold addLiquidity
  cases hUpd : state.selfIsUpdatingTokenPool
  · by_cases hDl : param.deadline ≤ chain.currentSlot
    · simp only [hDl, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨_, hlt, _⟩; omega
    · cases hLqt : state.lqtAddressSet
      · simp [hDl]
      · by_cases hXtz : state.xtzPool = 0
        · simp [hDl, hXtz]
        · simp only [hDl, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
            divNat_of_ne_zero hXtz, ceildivNat_of_ne_zero hXtz,
            Option.bind_eq_bind, Option.bind_some]
          set lqtM := ctx.ctxAmount * state.lqtTotal / state.xtzPool
          set tokD :=
            if ctx.ctxAmount * state.tokenPool % state.xtzPool = 0 then
              ctx.ctxAmount * state.tokenPool / state.xtzPool
            else ctx.ctxAmount * state.tokenPool / state.xtzPool + 1
          by_cases hMax : param.maxTokensDeposited < tokD
          · simp only [hMax, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
            rintro ⟨_, _, _, _, hle, _⟩; omega
          · by_cases hMin : lqtM < param.minLqtMinted
            · simp only [hMax, hMin, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
              rintro ⟨_, _, _, _, _, hle, _⟩; omega
            · simp only [hMax, hMin, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨trivial, by omega, trivial, hXtz, by omega, by omega, rfl, rfl⟩
              · rintro ⟨_, _, _, _, _, _, rfl, rfl⟩
                exact ⟨rfl, rfl⟩
  · simp

/-- Functional correctness of `removeLiquidity` (Section 4.3.1). -/
theorem removeLiquidity_correct (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : RemoveLiquidityParam) (acts : List ActionBody) :
    removeLiquidity chain ctx state param = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      chain.currentSlot < param.deadline ∧
      ctx.ctxAmount = 0 ∧
      state.lqtAddressSet = true ∧
      state.lqtTotal ≠ 0 ∧
      let xtzWithdrawn := (param.lqtBurned * state.xtzPool) / state.lqtTotal
      let tokensWithdrawn := (param.lqtBurned * state.tokenPool) / state.lqtTotal
      param.minXtzWithdrawn ≤ xtzWithdrawn ∧
      param.minTokensWithdrawn ≤ tokensWithdrawn ∧
      param.lqtBurned ≤ state.lqtTotal ∧
      tokensWithdrawn ≤ state.tokenPool ∧
      xtzWithdrawn ≤ state.xtzPool ∧
      newState =
        { state with
          lqtTotal := state.lqtTotal - param.lqtBurned
          tokenPool := state.tokenPool - tokensWithdrawn
          xtzPool := state.xtzPool - xtzWithdrawn } ∧
      acts =
        [ mintOrBurnOp state (-(param.lqtBurned : ℤ)) ctx.ctxFrom
        , tokenTransferOp state ctx.ctxContractAddress param.toAddr tokensWithdrawn
        , ActionBody.transfer param.toAddr xtzWithdrawn ] := by
  unfold removeLiquidity
  cases hUpd : state.selfIsUpdatingTokenPool
  · by_cases hDl : param.deadline ≤ chain.currentSlot
    · simp only [hDl, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨_, hlt, _⟩; omega
    · by_cases hAmt : ctx.ctxAmount = 0
      · cases hLqt : state.lqtAddressSet
        · simp [hDl, hAmt]
        · by_cases hTot : state.lqtTotal = 0
          · simp [hDl, hAmt, hTot]
          · simp only [hDl, hAmt, ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_true,
              Bool.false_eq_true, divNat_of_ne_zero hTot, Option.bind_eq_bind, Option.bind_some]
            set xtzW := param.lqtBurned * state.xtzPool / state.lqtTotal
            set tokW := param.lqtBurned * state.tokenPool / state.lqtTotal
            by_cases hMinX : xtzW < param.minXtzWithdrawn
            · simp only [hMinX, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
              rintro ⟨_, _, _, _, _, hle, _⟩; omega
            · by_cases hMinT : tokW < param.minTokensWithdrawn
              · simp only [hMinX, hMinT, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
                rintro ⟨_, _, _, _, _, _, hle, _⟩; omega
              · simp only [hMinX, hMinT, ↓reduceIte]
                by_cases hSubL : state.lqtTotal < param.lqtBurned
                · simp only [subNat_of_lt hSubL, Option.bind_none, reduceCtorEq, false_iff]
                  rintro ⟨_, _, _, _, _, _, _, hle, _⟩; omega
                · rw [subNat_of_le (Nat.le_of_not_lt hSubL)]
                  simp only [Option.bind_some]
                  by_cases hSubT : state.tokenPool < tokW
                  · simp only [subNat_of_lt hSubT, Option.bind_none, reduceCtorEq, false_iff]
                    rintro ⟨_, _, _, _, _, _, _, _, hle, _⟩; omega
                  · rw [subNat_of_le (Nat.le_of_not_lt hSubT)]
                    simp only [Option.bind_some]
                    by_cases hSubX : state.xtzPool < xtzW
                    · simp only [subNat_of_lt hSubX, Option.bind_none, reduceCtorEq, false_iff]
                      rintro ⟨_, _, _, _, _, _, _, _, _, hle, _⟩; omega
                    · rw [subNat_of_le (Nat.le_of_not_lt hSubX)]
                      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
                      constructor
                      · rintro ⟨rfl, rfl⟩
                        exact ⟨trivial, by omega, trivial, trivial, hTot, by omega, by omega,
                          by omega, by omega, by omega, rfl, rfl⟩
                      · rintro ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
                        exact ⟨rfl, rfl⟩
      · simp [hDl, hAmt]
  · simp

/-- Functional correctness of `xtzToToken` (Figure 3, `main.tex:576–588`, Section 4.3.1). -/
theorem xtzToToken_correct (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : XtzToTokenParam) (acts : List ActionBody) :
    xtzToToken chain ctx state param = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      chain.currentSlot < param.deadline ∧
      state.xtzPool * 1000 + ctx.ctxAmount * 997 ≠ 0 ∧
      let tokensBought :=
        (ctx.ctxAmount * 997 * state.tokenPool) / (state.xtzPool * 1000 + ctx.ctxAmount * 997)
      param.minTokensBought ≤ tokensBought ∧
      tokensBought ≤ state.tokenPool ∧
      newState =
        { state with
          xtzPool := state.xtzPool + ctx.ctxAmount
          tokenPool := state.tokenPool - tokensBought } ∧
      acts = [tokenTransferOp state ctx.ctxContractAddress param.tokensTo tokensBought] := by
  unfold xtzToToken
  cases hUpd : state.selfIsUpdatingTokenPool
  · by_cases hDl : param.deadline ≤ chain.currentSlot
    · simp only [hDl, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨_, hlt, _⟩; omega
    · by_cases hDen : state.xtzPool * 1000 + ctx.ctxAmount * 997 = 0
      · simp [hDl, hDen]
      · simp only [hDl, ↓reduceIte, divNat_of_ne_zero hDen, Option.bind_eq_bind, Option.bind_some]
        set tokB := ctx.ctxAmount * 997 * state.tokenPool /
          (state.xtzPool * 1000 + ctx.ctxAmount * 997)
        by_cases hMin : tokB < param.minTokensBought
        · simp only [hMin, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
          rintro ⟨_, _, _, hle, _⟩; omega
        · simp only [hMin, ↓reduceIte]
          by_cases hSub : state.tokenPool < tokB
          · simp only [subNat_of_lt hSub, Option.bind_none, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨_, _, _, _, hle, _⟩; omega
          · rw [subNat_of_le (Nat.le_of_not_lt hSub)]
            simp only [Option.bind_some]
            constructor
            · intro h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              exact ⟨trivial, by omega, hDen, by omega, by omega, rfl, rfl⟩
            · rintro ⟨_, _, _, _, _, rfl, rfl⟩
              rfl
  · simp

/-- Functional correctness of `tokenToXtz` (Section 4.3.1). -/
theorem tokenToXtz_correct (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : TokenToXtzParam) (acts : List ActionBody) :
    tokenToXtz chain ctx state param = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      chain.currentSlot < param.deadline ∧
      ctx.ctxAmount = 0 ∧
      state.tokenPool * 1000 + param.tokensSold * 997 ≠ 0 ∧
      let xtzBought :=
        (param.tokensSold * 997 * state.xtzPool) /
          (state.tokenPool * 1000 + param.tokensSold * 997)
      param.minXtzBought ≤ xtzBought ∧
      xtzBought ≤ state.xtzPool ∧
      newState =
        { state with
          tokenPool := state.tokenPool + param.tokensSold
          xtzPool := state.xtzPool - xtzBought } ∧
      acts =
        [ tokenTransferOp state ctx.ctxFrom ctx.ctxContractAddress param.tokensSold
        , ActionBody.transfer param.toAddr xtzBought ] := by
  unfold tokenToXtz
  cases hUpd : state.selfIsUpdatingTokenPool
  · by_cases hDl : param.deadline ≤ chain.currentSlot
    · simp only [hDl, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨_, hlt, _⟩; omega
    · by_cases hAmt : ctx.ctxAmount = 0
      · by_cases hDen : state.tokenPool * 1000 + param.tokensSold * 997 = 0
        · simp [hDl, hAmt, hDen]
        · simp only [hDl, hAmt, ne_eq, not_true_eq_false, ↓reduceIte, divNat_of_ne_zero hDen,
            Option.bind_eq_bind, Option.bind_some]
          set xtzB := param.tokensSold * 997 * state.xtzPool /
            (state.tokenPool * 1000 + param.tokensSold * 997)
          by_cases hMin : xtzB < param.minXtzBought
          · simp only [hMin, ↓reduceIte, Option.bind_none, reduceCtorEq, false_iff]
            rintro ⟨_, _, _, _, hle, _⟩; omega
          · simp only [hMin, ↓reduceIte]
            by_cases hSub : state.xtzPool < xtzB
            · simp only [subNat_of_lt hSub, Option.bind_none, ↓reduceIte, reduceCtorEq, false_iff]
              rintro ⟨_, _, _, _, _, hle, _⟩; omega
            · rw [subNat_of_le (Nat.le_of_not_lt hSub)]
              simp only [Option.bind_some]
              constructor
              · intro h
                rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
                exact ⟨trivial, by omega, trivial, hDen, by omega, by omega, rfl, rfl⟩
              · rintro ⟨_, _, _, _, _, _, rfl, rfl⟩
                rfl
      · simp [hDl, hAmt]
  · simp

/-- Functional correctness of `tokenToToken` (Section 4.3.1). -/
theorem tokenToToken_correct (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : TokenToTokenParam) (acts : List ActionBody) :
    tokenToToken chain ctx state param = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      chain.currentSlot < param.deadline ∧
      ctx.ctxAmount = 0 ∧
      state.tokenPool * 1000 + param.tokensSold * 997 ≠ 0 ∧
      let xtzBought :=
        (param.tokensSold * 997 * state.xtzPool) /
          (state.tokenPool * 1000 + param.tokensSold * 997)
      xtzBought ≤ state.xtzPool ∧
      newState =
        { state with
          tokenPool := state.tokenPool + param.tokensSold
          xtzPool := state.xtzPool - xtzBought } ∧
      acts =
        [ tokenTransferOp state ctx.ctxFrom ctx.ctxContractAddress param.tokensSold
        , ActionBody.call param.outputDexterContract xtzBought
            (Serializable.serialize
              (FA2ReceiverMsg.otherMsg
                (DexterMsg.xtzToToken ⟨param.toAddr, param.minTokensBought, param.deadline⟩))) ] :=
  by
  unfold tokenToToken
  cases hUpd : state.selfIsUpdatingTokenPool
  · by_cases hDl : param.deadline ≤ chain.currentSlot
    · simp only [hDl, ↓reduceIte, Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
      rintro ⟨_, hlt, _⟩; omega
    · by_cases hAmt : ctx.ctxAmount = 0
      · by_cases hDen : state.tokenPool * 1000 + param.tokensSold * 997 = 0
        · simp [hDl, hAmt, hDen]
        · simp only [hDl, hAmt, ne_eq, not_true_eq_false, ↓reduceIte, divNat_of_ne_zero hDen,
            Option.bind_eq_bind, Option.bind_some]
          set xtzB := param.tokensSold * 997 * state.xtzPool /
            (state.tokenPool * 1000 + param.tokensSold * 997)
          by_cases hSub : state.xtzPool < xtzB
          · simp only [subNat_of_lt hSub, Option.bind_none, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨_, _, _, _, hle, _⟩; omega
          · rw [subNat_of_le (Nat.le_of_not_lt hSub)]
            simp only [Option.bind_some]
            constructor
            · intro h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              exact ⟨trivial, by omega, trivial, hDen, by omega, rfl, rfl⟩
            · rintro ⟨_, _, _, _, _, rfl, rfl⟩
              rfl
      · simp [hDl, hAmt]
  · simp

/-- Functional correctness of `setBaker` (Section 4.3.1; baker delegation action omitted per
Section 4.1.2 `main.tex:565–566, 625`). -/
theorem setBaker_correct (ctx : ContractCallContext) (state newState : CpmmState)
    (param : SetBakerParam) (acts : List ActionBody) :
    setBaker ctx state param = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      ctx.ctxAmount = 0 ∧
      ctx.ctxFrom = state.manager ∧
      state.freezeBaker = false ∧
      newState = { state with freezeBaker := param.freezeBaker } ∧
      acts = [] := by
  unfold setBaker
  cases state.selfIsUpdatingTokenPool <;> cases state.freezeBaker
  · by_cases hAmt : ctx.ctxAmount = 0 <;> by_cases hMgr : ctx.ctxFrom = state.manager <;>
      simp [hAmt, hMgr, eq_comm]
  · by_cases hAmt : ctx.ctxAmount = 0 <;> by_cases hMgr : ctx.ctxFrom = state.manager <;>
      simp [hAmt, hMgr]
  · simp
  · simp

/-- Functional correctness of `setManager` (Section 4.3.1). -/
theorem setManager_correct (ctx : ContractCallContext) (state newState : CpmmState)
    (newManager : Address) (acts : List ActionBody) :
    setManager ctx state newManager = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      ctx.ctxAmount = 0 ∧
      ctx.ctxFrom = state.manager ∧
      newState = { state with manager := newManager } ∧
      acts = [] := by
  unfold setManager
  cases state.selfIsUpdatingTokenPool
  · by_cases hAmt : ctx.ctxAmount = 0 <;> by_cases hMgr : ctx.ctxFrom = state.manager <;>
      simp [hAmt, hMgr, eq_comm]
  · simp

/-- Functional correctness of `setLqtAddress` (Section 4.3.1). -/
theorem setLqtAddress_correct (ctx : ContractCallContext) (state newState : CpmmState)
    (newLqtAddress : Address) (acts : List ActionBody) :
    setLqtAddress ctx state newLqtAddress = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      ctx.ctxAmount = 0 ∧
      ctx.ctxFrom = state.manager ∧
      state.lqtAddressSet = false ∧
      newState = { state with lqtAddress := newLqtAddress, lqtAddressSet := true } ∧
      acts = [] := by
  unfold setLqtAddress
  cases state.selfIsUpdatingTokenPool <;> cases state.lqtAddressSet
  · by_cases hAmt : ctx.ctxAmount = 0 <;> by_cases hMgr : ctx.ctxFrom = state.manager <;>
      simp [hAmt, hMgr, eq_comm]
  · by_cases hAmt : ctx.ctxAmount = 0 <;> by_cases hMgr : ctx.ctxFrom = state.manager <;>
      simp [hAmt, hMgr]
  · simp
  · simp

/-- Functional correctness of `updateTokenPool` (Section 4.3.1). -/
theorem updateTokenPool_correct (ctx : ContractCallContext) (state newState : CpmmState)
    (acts : List ActionBody) :
    updateTokenPool ctx state = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      ctx.ctxAmount = 0 ∧
      ctx.ctxFrom = ctx.ctxOrigin ∧
      newState = { state with selfIsUpdatingTokenPool := true } ∧
      acts = [ActionBody.call state.tokenAddress 0
        (Serializable.serialize
          (FA2Msg.balanceOf [⟨ctx.ctxContractAddress, state.tokenId⟩]
            ctx.ctxContractAddress))] := by
  unfold updateTokenPool
  cases state.selfIsUpdatingTokenPool
  · by_cases hAmt : ctx.ctxAmount = 0 <;> by_cases hOrig : ctx.ctxFrom = ctx.ctxOrigin <;>
      simp [hAmt, hOrig, eq_comm]
  · simp

/-- Functional correctness of `updateTokenPoolInternal` (Section 4.3.1). -/
theorem updateTokenPoolInternal_correct (ctx : ContractCallContext) (state newState : CpmmState)
    (responses : List BalanceOfResponse) (acts : List ActionBody) :
    updateTokenPoolInternal ctx state responses = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = true ∧
      ctx.ctxAmount = 0 ∧
      ctx.ctxFrom = state.tokenAddress ∧
      ∃ resp rest, responses = resp :: rest ∧
        newState = { state with tokenPool := resp.balance, selfIsUpdatingTokenPool := false } ∧
        acts = [] := by
  unfold updateTokenPoolInternal
  cases state.selfIsUpdatingTokenPool
  · simp
  · by_cases hAmt : ctx.ctxAmount = 0
    · by_cases hTok : ctx.ctxFrom = state.tokenAddress
      · cases responses with
        | nil => simp [hAmt, hTok]
        | cons resp rest => simp [hAmt, hTok, eq_comm]
      · simp [hAmt, hTok]
    · simp [hAmt]

/-- Functional correctness of `defaultEntrypoint` (Section 4.3.1). -/
theorem defaultEntrypoint_correct (ctx : ContractCallContext) (state newState : CpmmState)
    (acts : List ActionBody) :
    defaultEntrypoint ctx state = some (newState, acts) ↔
      state.selfIsUpdatingTokenPool = false ∧
      newState = { state with xtzPool := state.xtzPool + ctx.ctxAmount } ∧
      acts = [] := by
  unfold defaultEntrypoint
  cases state.selfIsUpdatingTokenPool <;> simp [eq_comm]

/-! ### Constant Product Market Maker Invariants (Section 3.1, `main.tex:483`) -/

private theorem constant_product_step (rIn rOut delta : ℕ)
    (hDen : rIn * 1000 + delta * 997 ≠ 0) :
    let bought := (delta * 997 * rOut) / (rIn * 1000 + delta * 997)
    rIn * rOut ≤ (rIn + delta) * (rOut - bought) := by
  intro bought
  set D := rIn * 1000 + delta * 997
  have hDpos : 0 < D := Nat.pos_of_ne_zero hDen
  have hMulLe : bought * D ≤ delta * 997 * rOut := Nat.div_mul_le_self _ _
  have hBoughtLe : bought ≤ rOut := by
    have h1 : delta * 997 * rOut ≤ rOut * D := by
      have : rOut * D = delta * 997 * rOut + rOut * rIn * 1000 := by dsimp [D]; ring
      omega
    exact Nat.le_of_mul_le_mul_right (le_trans hMulLe h1) hDpos
  have hSubMul : (rOut - bought) * D = rOut * D - bought * D := Nat.sub_mul rOut bought D
  have hStep1 : rIn * 1000 * rOut ≤ (rOut - bought) * D := by
    have hSub : rOut * D - bought * D ≥ rOut * D - delta * 997 * rOut :=
      Nat.sub_le_sub_left hMulLe (rOut * D)
    have hId : rOut * D - delta * 997 * rOut = rIn * 1000 * rOut := by
      have : rOut * D = rIn * 1000 * rOut + delta * 997 * rOut := by dsimp [D]; ring
      omega
    omega
  have hStep2 : rIn * rOut * D ≤ (rIn + delta) * (rOut - bought) * D := by
    have h1 : (rIn + delta) * (rIn * 1000 * rOut) ≤ (rIn + delta) * ((rOut - bought) * D) :=
      Nat.mul_le_mul_left (rIn + delta) hStep1
    have h2 : rIn * rOut * D ≤ (rIn + delta) * (rIn * 1000 * rOut) := by
      have : (rIn + delta) * (rIn * 1000 * rOut) =
          rIn * rOut * D + 3 * rIn * rOut * delta := by dsimp [D]; ring
      omega
    have h3 : (rIn + delta) * ((rOut - bought) * D) = (rIn + delta) * (rOut - bought) * D := by
      ring
    linarith
  exact Nat.le_of_mul_le_mul_right hStep2 hDpos

/-- **Constant Product Market Maker invariant for `xtzToToken`** (`main.tex:483`): trading tez for
tokens at the 0.3% fee (`997/1000`) never decreases the reserve product `xtzPool * tokenPool`. -/
theorem xtzToToken_constant_product_nondecreasing (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : XtzToTokenParam) (acts : List ActionBody)
    (h : xtzToToken chain ctx state param = some (newState, acts)) :
    state.xtzPool * state.tokenPool ≤ newState.xtzPool * newState.tokenPool := by
  have hc := (xtzToToken_correct chain ctx state newState param acts).mp h
  rcases hc with ⟨_, _, hDen, _, _, rfl, _⟩
  exact constant_product_step state.xtzPool state.tokenPool ctx.ctxAmount hDen

/-- **Constant Product Market Maker invariant for `tokenToXtz`** (`main.tex:483`): trading tokens
for tez at the 0.3% fee never decreases `k = xtzPool * tokenPool`. -/
theorem tokenToXtz_constant_product_nondecreasing (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : TokenToXtzParam) (acts : List ActionBody)
    (h : tokenToXtz chain ctx state param = some (newState, acts)) :
    state.xtzPool * state.tokenPool ≤ newState.xtzPool * newState.tokenPool := by
  have hc := (tokenToXtz_correct chain ctx state newState param acts).mp h
  rcases hc with ⟨_, _, _, hDen, _, _, rfl, _⟩
  have hStep := constant_product_step state.tokenPool state.xtzPool param.tokensSold hDen
  simpa [mul_comm] using hStep

/-- **Constant Product Market Maker invariant for `tokenToToken`** (`main.tex:483`): the source
pool's reserve product `k = xtzPool * tokenPool` never decreases during a token-to-token swap. -/
theorem tokenToToken_constant_product_nondecreasing (chain : Chain) (ctx : ContractCallContext)
    (state newState : CpmmState) (param : TokenToTokenParam) (acts : List ActionBody)
    (h : tokenToToken chain ctx state param = some (newState, acts)) :
    state.xtzPool * state.tokenPool ≤ newState.xtzPool * newState.tokenPool := by
  have hc := (tokenToToken_correct chain ctx state newState param acts).mp h
  rcases hc with ⟨_, _, _, hDen, _, rfl, _⟩
  have hStep := constant_product_step state.tokenPool state.xtzPool param.tokensSold hDen
  simpa [mul_comm] using hStep

/-- Exact zero-fee constant-product identity (`main.tex:483`): when the trading fee is zero and
reserves are positive rational numbers `rA, rB > 0`, trading `Δ ≥ 0` of currency `α` yields
output `out = Δ * rB / (rA + Δ)` preserving `(rA + Δ) * (rB - out) = rA * rB`. -/
theorem zeroFee_constant_product (rA rB delta : ℚ) (hPos : 0 < rA + delta) :
    (rA + delta) * (rB - delta * rB / (rA + delta)) = rA * rB := by
  have hne : rA + delta ≠ 0 := ne_of_gt hPos
  field_simp [hne]
  ring

end Papers.arxiv_2203_08016
