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

public import Cslib.Foundations.Data.FinFun.Basic
public import Cslib.Foundations.Data.FinFun.Update
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2203_08016.InterContract

import Mathlib.Tactic.Linarith

/-!
# Dexter2 Liquidity Token Contract (`Dexter2FA12`) and Liquidity Token Interface

Formalization of the Dexter2 liquidity token contract (Sections 3.1, 4.1.1, 4.3.1, 4.3.2, and 4.4)
from Nielsen, Annenkov, and Spitters, *Formalising Decentralised Exchanges in Coq*
(`arXiv:2203.08016`), using `Cslib.FinFun` for computable finite key-value maps.

## Main definitions

- `Papers.arxiv_2203_08016.subNat`, `Papers.arxiv_2203_08016.divNat`,
  `Papers.arxiv_2203_08016.ceildivNat`, `Papers.arxiv_2203_08016.zToNat`:
  Safe partial arithmetic matching Dexter2 and its CameLIGO prelude (Sections 4.1.2 & 4.4).
- `Papers.arxiv_2203_08016.FA12ReceiverMsg`: Callback wrapper for FA1.2 view entrypoints
  (`main.tex:538–542`).
- `Papers.arxiv_2203_08016.LqtSetup`, `Papers.arxiv_2203_08016.LqtState`,
  `Papers.arxiv_2203_08016.LqtMsg`, and `Papers.arxiv_2203_08016.dexter2FA12Contract`:
  Full FA1.2 + `mintOrBurn` liquidity token contract implementation.
- `Papers.arxiv_2203_08016.LqtTokenInterface`: Definition 1 (`def:lqt-interface`,
  `main.tex:671–676`), modular liquidity token interface condition.

## Main results

- Functional correctness (necessary & sufficient success conditions, state update, emitted actions)
  for all 6 entrypoints: `lqtTransfer_correct`, `lqtApprove_correct`, `lqtMintOrBurn_correct`,
  `lqtGetAllowance_correct`, `lqtGetBalance_correct`, and `lqtGetTotalSupply_correct`.
- `Papers.arxiv_2203_08016.lqt_totalSupply_eq_sum_tokens`: Total supply equals the sum of all
  holder balances across reachable traces.
- `Papers.arxiv_2203_08016.lqt_totalSupply_eq_initial_add_mintedAndBurned` and
  `Papers.arxiv_2203_08016.dexter2FA12LqtInterface`: `dexter2FA12Contract` satisfies Definition 1.
-/

public section

namespace Papers.arxiv_2203_08016

/-! ### Safe Partial Arithmetic Operations (Sections 4.1.2 & 4.4) -/

/-- Partial subtraction on `ℕ` returning `none` on underflow (`sub` in `main.tex:571`). -/
@[expose]
def subNat (n m : ℕ) : Option ℕ :=
  if n < m then none else some (n - m)

/-- Partial Euclidean division on `ℕ` returning `none` when dividing by `0`
(`div` in `main.tex:572`). -/
@[expose]
def divNat (n m : ℕ) : Option ℕ :=
  if m = 0 then none else some (n / m)

/-- Partial ceiling division on `ℕ` returning `none` when dividing by `0`. -/
@[expose]
def ceildivNat (n m : ℕ) : Option ℕ :=
  if m = 0 then none
  else if n % m = 0 then some (n / m)
  else some (n / m + 1)

/-- Truncating conversion from `ℤ` to `ℕ` matching `z_to_N` in Figure 4 (`main.tex:770`). -/
@[expose]
def zToNat (z : ℤ) : ℕ :=
  if z < 0 then 0 else z.toNat

/-- Characterization of `subNat` success and value. -/
theorem subNat_eq_some_iff (n m r : ℕ) : subNat n m = some r ↔ m ≤ n ∧ r = n - m := by
  unfold subNat
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · rintro ⟨hle, _⟩; omega
  · constructor
    · intro heq; exact ⟨by omega, (Option.some.inj heq).symm⟩
    · rintro ⟨_, rfl⟩; rfl

/-- Characterization of `divNat` success and value (Section 4.4 Euclidean division semantics). -/
theorem divNat_eq_some_iff (n m r : ℕ) : divNat n m = some r ↔ m ≠ 0 ∧ r = n / m := by
  unfold divNat
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · rintro ⟨hne, _⟩; exact (hne h).elim
  · constructor
    · intro heq; exact ⟨h, (Option.some.inj heq).symm⟩
    · rintro ⟨_, rfl⟩; rfl

/-- Characterization of `ceildivNat` success and value. -/
theorem ceildivNat_eq_some_iff (n m r : ℕ) :
    ceildivNat n m = some r ↔
      m ≠ 0 ∧ r = if n % m = 0 then n / m else n / m + 1 := by
  by_cases h0 : m = 0
  · simp [ceildivNat, h0]
  · by_cases hmod : n % m = 0
    · simp [ceildivNat, h0, hmod, eq_comm]
    · simp [ceildivNat, h0, hmod, eq_comm]

theorem subNat_of_le {n m : ℕ} (h : m ≤ n) : subNat n m = some (n - m) :=
  (subNat_eq_some_iff n m (n - m)).mpr ⟨h, rfl⟩

theorem subNat_of_lt {n m : ℕ} (h : n < m) : subNat n m = none := by
  simp [subNat, h]

@[simp]
theorem divNat_zero (n : ℕ) : divNat n 0 = none := rfl

theorem divNat_of_ne_zero {n m : ℕ} (h : m ≠ 0) : divNat n m = some (n / m) :=
  (divNat_eq_some_iff n m (n / m)).mpr ⟨h, rfl⟩

@[simp]
theorem ceildivNat_zero (n : ℕ) : ceildivNat n 0 = none := rfl

theorem ceildivNat_of_ne_zero {n m : ℕ} (h : m ≠ 0) :
    ceildivNat n m = some (if n % m = 0 then n / m else n / m + 1) :=
  (ceildivNat_eq_some_iff n m _).mpr ⟨h, rfl⟩

/-- `zToNat` agrees with `Int.toNat` on every integer (`main.tex:770`). -/
theorem zToNat_eq_toNat (z : ℤ) : zToNat z = z.toNat := by
  unfold zToNat
  split_ifs with h
  · exact (Int.toNat_of_nonpos (le_of_lt h)).symm
  · rfl

/-! ### Computable Finite Maps (`Cslib.FinFun`) Helpers and Serialization -/

/-- Empty finite map sending every key to `0`. -/
@[expose]
def emptyFinFun (α : Type) : Cslib.FinFun α ℕ where
  fn _ := 0
  support := ∅
  mem_support_fn := by simp

@[simp]
theorem emptyFinFun_apply (α : Type) (a : α) : emptyFinFun α a = 0 := rfl

@[simp]
theorem emptyFinFun_support (α : Type) : (emptyFinFun α).support = ∅ := rfl

/-- Build a `Cslib.FinFun` from a list of `(key, value)` pairs by iterated updates. -/
@[expose]
def finFunOfList {α : Type} [DecidableEq α] : List (α × ℕ) → Cslib.FinFun α ℕ
  | [] => emptyFinFun α
  | (k, v) :: rest => (finFunOfList rest).update k v

private theorem finFunOfList_apply_of_nodup {α : Type} [DecidableEq α]
    (l : List (α × ℕ)) (hNodup : (l.map Prod.fst).Nodup) :
    (∀ p ∈ l, finFunOfList l p.1 = p.2) ∧
    (∀ a, a ∉ l.map Prod.fst → finFunOfList l a = 0) := by
  induction l with
  | nil => simp [finFunOfList]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    obtain ⟨hkNotMem, hRestNodup⟩ := hNodup
    obtain ⟨ihMem, ihNotMem⟩ := ih hRestNodup
    constructor
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hqRest
      · simp [finFunOfList, Cslib.FinFun.update_apply]
      · have hne : q.1 ≠ k := fun heq ↦ hkNotMem (heq ▸ List.mem_map_of_mem hqRest)
        simp [finFunOfList, Cslib.FinFun.update_apply, hne, ihMem q hqRest]
    · intro a ha
      simp only [List.map_cons, List.mem_cons, not_or] at ha
      simp [finFunOfList, Cslib.FinFun.update_apply, ha.1, ihNotMem a ha.2]

/-- Total lexicographic order relation on `Address × Address` for canonical serialization. -/
@[expose]
def addrPairLE (p q : Address × Address) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance instDecidableRelAddrPairLE : DecidableRel addrPairLE :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))

instance instIsTotalAddrPairLE : Std.Total addrPairLE where
  total p q := by
    rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total p.2 q.2 with hle | hge
      · exact Or.inl (Or.inr ⟨heq, hle⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
    · exact Or.inr (Or.inl hgt)

instance instIsTransAddrPairLE : IsTrans (Address × Address) addrPairLE where
  trans a b c hab hbc := by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, le_trans l1 l2⟩

instance instIsAntisymmAddrPairLE : Std.Antisymm addrPairLE where
  antisymm a b hab hba := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hba with h2 | ⟨e2, l2⟩
    · exact (lt_asymm h1 h2).elim
    · dsimp only at h1 e2; rw [e2] at h1; exact (lt_irrefl a1 h1).elim
    · dsimp only at h2 e1; rw [e1] at h2; exact (lt_irrefl b1 h2).elim
    · exact Prod.ext e1 (le_antisymm l1 l2)

private theorem finFunOfList_sort_eq {α : Type} [DecidableEq α] (r : α → α → Prop)
    [DecidableRel r] [IsTrans α r] [Std.Antisymm r] [Std.Total r]
    (f : Cslib.FinFun α ℕ) :
    finFunOfList ((f.support.sort r).map fun k ↦ (k, f k)) = f := by
  have hNodupKeys : (f.support.sort r).Nodup := f.support.sort_nodup r
  have hMapFst : (((f.support.sort r).map fun k ↦ (k, f k)).map Prod.fst) = f.support.sort r := by
    simp [List.map_map, Function.comp_def]
  have hNodup : (((f.support.sort r).map fun k ↦ (k, f k)).map Prod.fst).Nodup := by
    rw [hMapFst]; exact hNodupKeys
  obtain ⟨hMem, hNotMem⟩ := finFunOfList_apply_of_nodup _ hNodup
  apply Cslib.FinFun.ext
  intro a
  by_cases ha : a ∈ f.support
  · have hInSort : a ∈ f.support.sort r := (Finset.mem_sort r).mpr ha
    have hPairMem : (a, f a) ∈ (f.support.sort r).map fun k ↦ (k, f k) :=
      List.mem_map_of_mem hInSort
    exact hMem (a, f a) hPairMem
  · have hNotInSort : a ∉ (((f.support.sort r).map fun k ↦ (k, f k)).map Prod.fst) := by
      rw [hMapFst, Finset.mem_sort]
      exact ha
    rw [hNotMem a hNotInSort]
    exact ((Cslib.FinFun.not_mem_support_zero).mp ha).symm

instance instSerializableFinFunAddress : Serializable (Cslib.FinFun Address ℕ) where
  serialize f :=
    .tagged "FinFun.Address"
      (Serializable.serialize ((f.support.sort (· ≤ ·)).map fun k ↦ (k, f k)))
  deserialize
    | .tagged "FinFun.Address" v => do
      let pairs : List (Address × ℕ) ← Serializable.deserialize v
      some (finFunOfList pairs)
    | _ => none
  deserialize_serialize f := by
    simp [finFunOfList_sort_eq]

instance instSerializableFinFunAddrPair : Serializable (Cslib.FinFun (Address × Address) ℕ) where
  serialize f :=
    .tagged "FinFun.AddrPair"
      (Serializable.serialize ((f.support.sort addrPairLE).map fun k ↦ (k, f k)))
  deserialize
    | .tagged "FinFun.AddrPair" v => do
      let pairs : List ((Address × Address) × ℕ) ← Serializable.deserialize v
      some (finFunOfList pairs)
    | _ => none
  deserialize_serialize f := by
    simp [finFunOfList_sort_eq]

/-- Conservation identity for summing a `Cslib.FinFun α ℕ` after updating a single key. -/
theorem sum_finFun_update {α : Type} [DecidableEq α]
    (f : Cslib.FinFun α ℕ) (a : α) (v : ℕ) :
    (∑ x ∈ (f.update a v).support, f.update a v x) + f a =
      (∑ x ∈ f.support, f x) + v := by
  have hEqOn : ∀ x ∈ f.support \ {a}, f.update a v x = f x := by
    intro x hx
    have hne : x ≠ a := (Finset.mem_sdiff.mp hx).2 |> Finset.notMem_singleton.mp
    simp [Cslib.FinFun.update_apply, hne]
  have hSplitF : ∑ x ∈ f.support, f x = (∑ x ∈ f.support \ {a}, f x) + f a := by
    by_cases ha : a ∈ f.support
    · rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr ha)]
      simp [add_comm]
    · have hZero : f a = 0 := Cslib.FinFun.not_mem_support_zero.mp ha
      have hSdiff : f.support \ {a} = f.support := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_singleton, and_iff_left_iff_imp]
        intro hx heq
        exact ha (heq ▸ hx)
      rw [hSdiff, hZero, Nat.add_zero]
  rw [Cslib.FinFun.update_support]
  split_ifs with hv
  · subst hv
    rw [Finset.sum_congr rfl hEqOn, hSplitF, Nat.add_zero]
  · have hUnion : f.support ∪ {a} = insert a (f.support \ {a}) := by
      ext x; by_cases hx : x = a <;> simp [hx]
    have hNotMem : a ∉ f.support \ {a} := by simp
    rw [hUnion, Finset.sum_insert hNotMem, Cslib.FinFun.update_apply]
    simp only [↓reduceIte]
    rw [Finset.sum_congr rfl hEqOn, hSplitF]
    linarith

/-! ### FA1.2 Callback Wrapper and Dexter2FA12 Types (Section 4.1.1) -/

/-- Callback message wrapper enabling contracts to receive FA1.2 view responses
(`FA12ReceiverMsg` in `main.tex:538–542`). -/
inductive FA12ReceiverMsg (Msg' : Type) where
  | receiveAllowance (allowance : ℕ)
  | receiveBalance (balance : ℕ)
  | receiveTotalSupply (totalSupply : ℕ)
  | otherMsg (msg : Msg')
  deriving DecidableEq, Repr

instance instSerializableFA12ReceiverMsg {Msg' : Type} [Serializable Msg'] :
    Serializable (FA12ReceiverMsg Msg') where
  serialize
    | .receiveAllowance n => .tagged "FA12ReceiverMsg.allowance" (Serializable.serialize n)
    | .receiveBalance n => .tagged "FA12ReceiverMsg.balance" (Serializable.serialize n)
    | .receiveTotalSupply n => .tagged "FA12ReceiverMsg.totalSupply" (Serializable.serialize n)
    | .otherMsg m => .tagged "FA12ReceiverMsg.other" (Serializable.serialize m)
  deserialize
    | .tagged "FA12ReceiverMsg.allowance" v =>
      (Serializable.deserialize v).map FA12ReceiverMsg.receiveAllowance
    | .tagged "FA12ReceiverMsg.balance" v =>
      (Serializable.deserialize v).map FA12ReceiverMsg.receiveBalance
    | .tagged "FA12ReceiverMsg.totalSupply" v =>
      (Serializable.deserialize v).map FA12ReceiverMsg.receiveTotalSupply
    | .tagged "FA12ReceiverMsg.other" v =>
      (Serializable.deserialize v).map FA12ReceiverMsg.otherMsg
    | _ => none
  deserialize_serialize m := by
    cases m <;> simp

/-- Parameters for the FA1.2 `transfer` entrypoint. -/
@[ext]
structure TransferParam where
  /-- Source account whose tokens are debited. -/
  fromAddr : Address
  /-- Destination account receiving the tokens. -/
  toAddr : Address
  /-- Number of tokens to transfer. -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Parameters for the FA1.2 `approve` entrypoint. -/
@[ext]
structure ApproveParam where
  /-- Account authorized to spend caller's tokens. -/
  spender : Address
  /-- New allowance amount. -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Parameters for the Dexter2 `mintOrBurn` entrypoint (`mintOrBurn_param`). -/
@[ext]
structure MintOrBurnParam where
  /-- Signed token quantity (`> 0` mints, `< 0` burns). -/
  quantity : ℤ
  /-- Account whose balance is minted or burned. -/
  target : Address
  deriving DecidableEq, Repr

/-- Parameters for the FA1.2 `getAllowance` view entrypoint. -/
@[ext]
structure GetAllowanceParam where
  /-- Token owner. -/
  owner : Address
  /-- Authorized spender. -/
  spender : Address
  /-- Callback contract address. -/
  callback : Address
  deriving DecidableEq, Repr

/-- Parameters for the FA1.2 `getBalance` view entrypoint. -/
@[ext]
structure GetBalanceParam where
  /-- Account whose balance is queried. -/
  owner : Address
  /-- Callback contract address. -/
  callback : Address
  deriving DecidableEq, Repr

/-- Parameters for the FA1.2 `getTotalSupply` view entrypoint. -/
@[ext]
structure GetTotalSupplyParam where
  /-- Callback contract address. -/
  callback : Address
  deriving DecidableEq, Repr

/-- Entrypoints of the Dexter2 FA1.2 liquidity token contract (`Msg` in `main.tex:521–525`). -/
inductive LqtMsg where
  | transfer (param : TransferParam)
  | approve (param : ApproveParam)
  | mintOrBurn (param : MintOrBurnParam)
  | getAllowance (param : GetAllowanceParam)
  | getBalance (param : GetBalanceParam)
  | getTotalSupply (param : GetTotalSupplyParam)
  deriving DecidableEq, Repr

/-- Deployment setup for `Dexter2FA12` (`Dexter2FA12.Setup` in `main.tex:701, 705`). -/
@[ext]
structure LqtSetup where
  /-- Admin address authorized to call `mintOrBurn` (the paired Dexter2 main contract). -/
  admin : Address
  /-- Initial liquidity provider receiving `initialPool` liquidity tokens. -/
  lqtProvider : Address
  /-- Initial total supply of liquidity tokens (`initial_pool`). -/
  initialPool : ℕ
  deriving DecidableEq, Repr

/-- Storage state of `Dexter2FA12` (`State` in `main.tex:529–530`). -/
@[ext]
structure LqtState where
  /-- Finite map of account balances (`tokens : FMap Address N`). -/
  tokens : Cslib.FinFun Address ℕ
  /-- Finite map of `(owner, spender)` allowances (`allowances : FMap (Address * Address) N`). -/
  allowances : Cslib.FinFun (Address × Address) ℕ
  /-- Authorized administrator address (`admin : Address`). -/
  admin : Address
  /-- Total supply of liquidity tokens (`total_supply : N`). -/
  totalSupply : ℕ
  deriving DecidableEq

instance instSerializableLqtMsg : Serializable LqtMsg where
  serialize
    | .transfer p => .tagged "Dexter2FA12.transfer"
        (Serializable.serialize (p.fromAddr, (p.toAddr, p.value)))
    | .approve p => .tagged "Dexter2FA12.approve"
        (Serializable.serialize (p.spender, p.value))
    | .mintOrBurn p => .tagged "Dexter2FA12.mintOrBurn"
        (Serializable.serialize (p.quantity, p.target))
    | .getAllowance p => .tagged "Dexter2FA12.getAllowance"
        (Serializable.serialize (p.owner, (p.spender, p.callback)))
    | .getBalance p => .tagged "Dexter2FA12.getBalance"
        (Serializable.serialize (p.owner, p.callback))
    | .getTotalSupply p => .tagged "Dexter2FA12.getTotalSupply"
        (Serializable.serialize p.callback)
  deserialize
    | .tagged "Dexter2FA12.transfer" v => do
      let (f, (t, val)) ← Serializable.deserialize (α := Address × Address × ℕ) v
      some (.transfer ⟨f, t, val⟩)
    | .tagged "Dexter2FA12.approve" v => do
      let (s, val) ← Serializable.deserialize (α := Address × ℕ) v
      some (.approve ⟨s, val⟩)
    | .tagged "Dexter2FA12.mintOrBurn" v => do
      let (q, t) ← Serializable.deserialize (α := ℤ × Address) v
      some (.mintOrBurn ⟨q, t⟩)
    | .tagged "Dexter2FA12.getAllowance" v => do
      let (o, (s, cb)) ← Serializable.deserialize (α := Address × Address × Address) v
      some (.getAllowance ⟨o, s, cb⟩)
    | .tagged "Dexter2FA12.getBalance" v => do
      let (o, cb) ← Serializable.deserialize (α := Address × Address) v
      some (.getBalance ⟨o, cb⟩)
    | .tagged "Dexter2FA12.getTotalSupply" v => do
      let cb ← Serializable.deserialize (α := Address) v
      some (.getTotalSupply ⟨cb⟩)
    | _ => none
  deserialize_serialize m := by
    cases m <;> simp

instance instSerializableLqtSetup : Serializable LqtSetup where
  serialize s := .tagged "Dexter2FA12.Setup"
    (Serializable.serialize (s.admin, (s.lqtProvider, s.initialPool)))
  deserialize
    | .tagged "Dexter2FA12.Setup" v => do
      let (a, (p, init)) ← Serializable.deserialize (α := Address × Address × ℕ) v
      some ⟨a, p, init⟩
    | _ => none
  deserialize_serialize s := by
    cases s; simp

instance instSerializableLqtState : Serializable LqtState where
  serialize s := .tagged "Dexter2FA12.State"
    (Serializable.serialize (s.tokens, (s.allowances, (s.admin, s.totalSupply))))
  deserialize
    | .tagged "Dexter2FA12.State" v => do
      let (toks, (allows, (adm, sup))) ← Serializable.deserialize
        (α := Cslib.FinFun Address ℕ × Cslib.FinFun (Address × Address) ℕ × Address × ℕ) v
      some ⟨toks, allows, adm, sup⟩
    | _ => none
  deserialize_serialize s := by
    cases s; simp

/-! ### Dexter2FA12 Contract Implementation (Section 4.1.1) -/

/-- FA1.2 `transfer` entrypoint. -/
@[expose]
def lqtTransfer (ctx : ContractCallContext) (state : LqtState) (param : TransferParam) :
    Option (LqtState × List ActionBody) := do
  if ctx.ctxAmount ≠ 0 then none
  let newAllowances ←
    if param.fromAddr = ctx.ctxFrom then
      some state.allowances
    else
      let remAllow ← subNat (state.allowances (param.fromAddr, ctx.ctxFrom)) param.value
      some (state.allowances.update (param.fromAddr, ctx.ctxFrom) remAllow)
  let remFrom ← subNat (state.tokens param.fromAddr) param.value
  let tokens1 := state.tokens.update param.fromAddr remFrom
  let tokens2 := tokens1.update param.toAddr (tokens1 param.toAddr + param.value)
  some ({ state with tokens := tokens2, allowances := newAllowances }, [])

/-- FA1.2 `approve` entrypoint (with unsafe-allowance-change protection). -/
@[expose]
def lqtApprove (ctx : ContractCallContext) (state : LqtState) (param : ApproveParam) :
    Option (LqtState × List ActionBody) := do
  if ctx.ctxAmount ≠ 0 then none
  if state.allowances (ctx.ctxFrom, param.spender) > 0 ∧ param.value > 0 then none
  let newAllowances := state.allowances.update (ctx.ctxFrom, param.spender) param.value
  some ({ state with allowances := newAllowances }, [])

/-- Dexter2 `mintOrBurn` entrypoint (admin-only minting and burning). -/
@[expose]
def lqtMintOrBurn (ctx : ContractCallContext) (state : LqtState) (param : MintOrBurnParam) :
    Option (LqtState × List ActionBody) := do
  if ctx.ctxAmount ≠ 0 then none
  if ctx.ctxFrom ≠ state.admin then none
  let newTargetBal : ℤ := (state.tokens param.target : ℤ) + param.quantity
  if newTargetBal < 0 then none
  let newTotal : ℤ := (state.totalSupply : ℤ) + param.quantity
  if newTotal < 0 then none
  let newTokens := state.tokens.update param.target newTargetBal.toNat
  some ({ state with tokens := newTokens, totalSupply := newTotal.toNat }, [])

/-- FA1.2 `getAllowance` view entrypoint emitting a callback carrying the queried allowance. -/
@[expose]
def lqtGetAllowance (ctx : ContractCallContext) (state : LqtState) (param : GetAllowanceParam) :
    Option (LqtState × List ActionBody) := do
  if ctx.ctxAmount ≠ 0 then none
  let val := state.allowances (param.owner, param.spender)
  let op := ActionBody.call param.callback 0
    (Serializable.serialize (FA12ReceiverMsg.receiveAllowance (Msg' := ℕ) val))
  some (state, [op])

/-- FA1.2 `getBalance` view entrypoint emitting a callback carrying the queried balance. -/
@[expose]
def lqtGetBalance (ctx : ContractCallContext) (state : LqtState) (param : GetBalanceParam) :
    Option (LqtState × List ActionBody) := do
  if ctx.ctxAmount ≠ 0 then none
  let val := state.tokens param.owner
  let op := ActionBody.call param.callback 0
    (Serializable.serialize (FA12ReceiverMsg.receiveBalance (Msg' := ℕ) val))
  some (state, [op])

/-- FA1.2 `getTotalSupply` view entrypoint emitting a callback carrying `state.totalSupply`. -/
@[expose]
def lqtGetTotalSupply (ctx : ContractCallContext) (state : LqtState)
    (param : GetTotalSupplyParam) : Option (LqtState × List ActionBody) := do
  if ctx.ctxAmount ≠ 0 then none
  let op := ActionBody.call param.callback 0
    (Serializable.serialize (FA12ReceiverMsg.receiveTotalSupply (Msg' := ℕ) state.totalSupply))
  some (state, [op])

/-- Deployment initialization function of `Dexter2FA12`. -/
@[expose]
def lqtInit (_chain : Chain) (ctx : ContractCallContext) (setup : LqtSetup) : Option LqtState :=
  if ctx.ctxAmount ≠ 0 then none
  else
    some
      { tokens := (emptyFinFun Address).update setup.lqtProvider setup.initialPool
        allowances := emptyFinFun (Address × Address)
        admin := setup.admin
        totalSupply := setup.initialPool }

/-- Main receive dispatcher of `Dexter2FA12`. -/
@[expose]
def lqtReceive (_chain : Chain) (ctx : ContractCallContext) (state : LqtState) :
    Option LqtMsg → Option (LqtState × List ActionBody)
  | some (.transfer p) => lqtTransfer ctx state p
  | some (.approve p) => lqtApprove ctx state p
  | some (.mintOrBurn p) => lqtMintOrBurn ctx state p
  | some (.getAllowance p) => lqtGetAllowance ctx state p
  | some (.getBalance p) => lqtGetBalance ctx state p
  | some (.getTotalSupply p) => lqtGetTotalSupply ctx state p
  | none => none

/-- The Dexter2 FA1.2 liquidity token contract as a typed ConCert `Contract`. -/
@[expose]
def dexter2FA12Contract : Contract LqtSetup LqtMsg LqtState where
  init := lqtInit
  receive := lqtReceive

@[simp]
theorem dexter2FA12Contract_receive_mintOrBurn (chain : Chain) (ctx : ContractCallContext)
    (state : LqtState) (p : MintOrBurnParam) :
    dexter2FA12Contract.receive chain ctx state (some (.mintOrBurn p)) =
      lqtMintOrBurn ctx state p := rfl

/-! ### Functional Correctness of All 6 Entrypoints (Section 4.3.1) -/

/-- Bare tez transfers (`msg = none`) to `Dexter2FA12` always fail. -/
theorem lqtReceive_none_eq_none (chain : Chain) (ctx : ContractCallContext) (state : LqtState) :
    lqtReceive chain ctx state none = none := rfl

/-- Functional correctness of `transfer` (Section 4.3.1): necessary and sufficient conditions,
exact state update (balances and allowances), and zero emitted actions. -/
theorem lqtTransfer_correct (ctx : ContractCallContext) (state newState : LqtState)
    (param : TransferParam) (acts : List ActionBody) :
    lqtTransfer ctx state param = some (newState, acts) ↔
      ctx.ctxAmount = 0 ∧
      (param.fromAddr ≠ ctx.ctxFrom →
        param.value ≤ state.allowances (param.fromAddr, ctx.ctxFrom)) ∧
      param.value ≤ state.tokens param.fromAddr ∧
      acts = [] ∧
      newState.admin = state.admin ∧
      newState.totalSupply = state.totalSupply ∧
      newState.allowances =
        (if param.fromAddr = ctx.ctxFrom then state.allowances
         else state.allowances.update (param.fromAddr, ctx.ctxFrom)
           (state.allowances (param.fromAddr, ctx.ctxFrom) - param.value)) ∧
      newState.tokens =
        let tokens1 :=
          state.tokens.update param.fromAddr (state.tokens param.fromAddr - param.value)
        tokens1.update param.toAddr (tokens1 param.toAddr + param.value) := by
  unfold lqtTransfer
  by_cases hAmt : ctx.ctxAmount = 0
  · by_cases hSelf : param.fromAddr = ctx.ctxFrom
    · simp only [hAmt, ne_eq, not_true_eq_false, ↓reduceIte, hSelf, Option.bind_eq_bind,
        Option.bind_some, subNat]
      split_ifs with hlt
      · constructor
        · intro h; cases h
        · rintro ⟨_, _, hle, _⟩; omega
      · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨trivial, fun h ↦ h.elim, by omega, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨_, _, _, rfl, hAdm, hSup, hAll, hTok⟩
          exact ⟨LqtState.ext hTok.symm hAll.symm hAdm.symm hSup.symm, rfl⟩
    · simp only [hAmt, ne_eq, not_true_eq_false, ↓reduceIte, hSelf, Option.bind_eq_bind, subNat]
      split_ifs with hAllow hBal
      · constructor
        · intro h; cases h
        · rintro ⟨_, hA, _, _⟩; have := hA not_false; omega
      · constructor
        · intro h; cases h
        · rintro ⟨_, hA, _, _⟩; have := hA not_false; omega
      · constructor
        · intro h; cases h
        · rintro ⟨_, _, hB, _⟩; omega
      · simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨trivial, fun _ ↦ by omega, by omega, rfl, rfl, rfl, rfl, rfl⟩
        · rintro ⟨_, _, _, rfl, hAdm, hSup, hAll, hTok⟩
          exact ⟨LqtState.ext hTok.symm hAll.symm hAdm.symm hSup.symm, rfl⟩
  · simp [hAmt]

/-- Functional correctness of `approve` (Section 4.3.1): necessary and sufficient conditions
(zero tez and safe allowance transition), exact allowance update, and zero emitted actions. -/
theorem lqtApprove_correct (ctx : ContractCallContext) (state newState : LqtState)
    (param : ApproveParam) (acts : List ActionBody) :
    lqtApprove ctx state param = some (newState, acts) ↔
      ctx.ctxAmount = 0 ∧
      ¬(state.allowances (ctx.ctxFrom, param.spender) > 0 ∧ param.value > 0) ∧
      acts = [] ∧
      newState = { state with
        allowances := state.allowances.update (ctx.ctxFrom, param.spender) param.value } := by
  unfold lqtApprove
  by_cases hAmt : ctx.ctxAmount = 0
  · by_cases hUnsafe : state.allowances (ctx.ctxFrom, param.spender) > 0 ∧ param.value > 0
    · simp [hAmt, hUnsafe]
    · simp only [hAmt, ne_eq, not_true_eq_false, ↓reduceIte, hUnsafe, Option.some.injEq,
        Prod.mk.injEq]
      tauto
  · simp [hAmt]

/-- Functional correctness of `mintOrBurn` (Section 4.3.1): necessary and sufficient conditions
(zero tez, admin authorization, non-negative target balance and total supply), exact signed
delta on `tokens` and `totalSupply`, and zero emitted actions. -/
theorem lqtMintOrBurn_correct (ctx : ContractCallContext) (state newState : LqtState)
    (param : MintOrBurnParam) (acts : List ActionBody) :
    lqtMintOrBurn ctx state param = some (newState, acts) ↔
      ctx.ctxAmount = 0 ∧
      ctx.ctxFrom = state.admin ∧
      0 ≤ (state.tokens param.target : ℤ) + param.quantity ∧
      0 ≤ (state.totalSupply : ℤ) + param.quantity ∧
      acts = [] ∧
      newState =
        { state with
          tokens := state.tokens.update param.target
            ((state.tokens param.target : ℤ) + param.quantity).toNat
          totalSupply := ((state.totalSupply : ℤ) + param.quantity).toNat } := by
  unfold lqtMintOrBurn
  by_cases hAmt : ctx.ctxAmount = 0
  · by_cases hAdm : ctx.ctxFrom = state.admin
    · by_cases h1 : (state.tokens param.target : ℤ) + param.quantity < 0
      · simp only [hAmt, hAdm, ne_eq, not_true_eq_false, ↓reduceIte, h1, Option.bind_eq_bind,
          Option.bind_none, reduceCtorEq, false_iff]
        rintro ⟨_, _, hge, _⟩; omega
      · by_cases h2 : (state.totalSupply : ℤ) + param.quantity < 0
        · simp only [hAmt, hAdm, ne_eq, not_true_eq_false, ↓reduceIte, h1, h2,
            Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff]
          rintro ⟨_, _, _, hge, _⟩; omega
        · simp only [hAmt, hAdm, ne_eq, not_true_eq_false, ↓reduceIte, h1, h2,
            Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨trivial, trivial, by omega, by omega, rfl, rfl⟩
          · rintro ⟨_, _, _, _, rfl, rfl⟩
            exact ⟨rfl, rfl⟩
    · simp [hAmt, hAdm]
  · simp [hAmt]

/-- Functional correctness of `getAllowance` (Section 4.3.1). -/
theorem lqtGetAllowance_correct (ctx : ContractCallContext) (state newState : LqtState)
    (param : GetAllowanceParam) (acts : List ActionBody) :
    lqtGetAllowance ctx state param = some (newState, acts) ↔
      ctx.ctxAmount = 0 ∧
      newState = state ∧
      acts = [ActionBody.call param.callback 0
        (Serializable.serialize
          (FA12ReceiverMsg.receiveAllowance (Msg' := ℕ)
            (state.allowances (param.owner, param.spender))))] := by
  unfold lqtGetAllowance
  by_cases hAmt : ctx.ctxAmount = 0
  · simp [hAmt, eq_comm]
  · simp [hAmt]

/-- Functional correctness of `getBalance` (Section 4.3.1). -/
theorem lqtGetBalance_correct (ctx : ContractCallContext) (state newState : LqtState)
    (param : GetBalanceParam) (acts : List ActionBody) :
    lqtGetBalance ctx state param = some (newState, acts) ↔
      ctx.ctxAmount = 0 ∧
      newState = state ∧
      acts = [ActionBody.call param.callback 0
        (Serializable.serialize
          (FA12ReceiverMsg.receiveBalance (Msg' := ℕ) (state.tokens param.owner)))] := by
  unfold lqtGetBalance
  by_cases hAmt : ctx.ctxAmount = 0
  · simp [hAmt, eq_comm]
  · simp [hAmt]

/-- Functional correctness of `getTotalSupply` (Section 4.3.1). -/
theorem lqtGetTotalSupply_correct (ctx : ContractCallContext) (state newState : LqtState)
    (param : GetTotalSupplyParam) (acts : List ActionBody) :
    lqtGetTotalSupply ctx state param = some (newState, acts) ↔
      ctx.ctxAmount = 0 ∧
      newState = state ∧
      acts = [ActionBody.call param.callback 0
        (Serializable.serialize
          (FA12ReceiverMsg.receiveTotalSupply (Msg' := ℕ) state.totalSupply))] := by
  unfold lqtGetTotalSupply
  by_cases hAmt : ctx.ctxAmount = 0
  · simp [hAmt, eq_comm]
  · simp [hAmt]

/-! ### Net Minted and Burned Tokens Accounting (Section 4.3.2) -/

/-- Signed liquidity token delta carried by an optional `LqtMsg`
(`mintedAndBurnedTokens` in `main.tex:675`). -/
@[expose]
def mintedAndBurnedOfMsg : Option LqtMsg → ℤ
  | some (.mintOrBurn p) => p.quantity
  | _ => 0

@[simp]
theorem mintedAndBurnedOfMsg_none : mintedAndBurnedOfMsg none = 0 := rfl

@[simp]
theorem mintedAndBurnedOfMsg_mintOrBurn (p : MintOrBurnParam) :
    mintedAndBurnedOfMsg (some (.mintOrBurn p)) = p.quantity := rfl

@[simp]
theorem mintedAndBurnedOfMsg_transfer (p : TransferParam) :
    mintedAndBurnedOfMsg (some (.transfer p)) = 0 := rfl

@[simp]
theorem mintedAndBurnedOfMsg_approve (p : ApproveParam) :
    mintedAndBurnedOfMsg (some (.approve p)) = 0 := rfl

@[simp]
theorem mintedAndBurnedOfMsg_getAllowance (p : GetAllowanceParam) :
    mintedAndBurnedOfMsg (some (.getAllowance p)) = 0 := rfl

@[simp]
theorem mintedAndBurnedOfMsg_getBalance (p : GetBalanceParam) :
    mintedAndBurnedOfMsg (some (.getBalance p)) = 0 := rfl

@[simp]
theorem mintedAndBurnedOfMsg_getTotalSupply (p : GetTotalSupplyParam) :
    mintedAndBurnedOfMsg (some (.getTotalSupply p)) = 0 := rfl

/-- Signed liquidity token delta carried by a typed incoming `ContractCallInfo LqtMsg`. -/
@[expose]
def mintedAndBurnedOfCall (ci : ContractCallInfo LqtMsg) : ℤ :=
  mintedAndBurnedOfMsg ci.callMsg

@[simp]
theorem mintedAndBurnedOfCall_eq (ci : ContractCallInfo LqtMsg) :
    mintedAndBurnedOfCall ci = mintedAndBurnedOfMsg ci.callMsg := rfl

/-- Sum of signed minted/burned token quantities over a list of incoming calls
(`sum (map mintedAndBurnedTokens C_M)` in `main.tex:675`). -/
@[expose]
def sumMintedAndBurned (calls : List (ContractCallInfo LqtMsg)) : ℤ :=
  (calls.map mintedAndBurnedOfCall).sum

/-- Semantic characterization of `sumMintedAndBurned`. -/
theorem sumMintedAndBurned_eq_sum_map (calls : List (ContractCallInfo LqtMsg)) :
    sumMintedAndBurned calls = (calls.map mintedAndBurnedOfCall).sum := rfl

@[simp]
theorem sumMintedAndBurned_nil : sumMintedAndBurned [] = 0 := rfl

@[simp]
theorem sumMintedAndBurned_append (l₁ l₂ : List (ContractCallInfo LqtMsg)) :
    sumMintedAndBurned (l₁ ++ l₂) = sumMintedAndBurned l₁ + sumMintedAndBurned l₂ := by
  simp [sumMintedAndBurned, List.map_append, List.sum_append]

@[simp]
theorem sumMintedAndBurned_singleton (ci : ContractCallInfo LqtMsg) :
    sumMintedAndBurned [ci] = mintedAndBurnedOfCall ci := by
  simp [sumMintedAndBurned]

/-! ### Single-Contract Invariants of `Dexter2FA12` -/

/-- Conservation of liquidity tokens: on every reachable state where `dexter2FA12Contract` is
deployed, `state.totalSupply` equals the sum of all account balances in `state.tokens`. -/
theorem lqt_totalSupply_eq_sum_tokens {μs : List ChainStepLabel} {bstate : ChainState}
    {caddr : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddr = some dexter2FA12Contract.toWeakContract) :
    ∃ (state : LqtState) (depinfo : DeploymentInfo LqtSetup),
      contractState bstate caddr = some state ∧
      deploymentInfo LqtSetup μs caddr = some depinfo ∧
      state.totalSupply = ∑ a ∈ state.tokens.support, state.tokens a := by
  refine contract_induction dexter2FA12Contract
    (fun _ _ _ st _ _ _ _ ↦ st.totalSupply = ∑ a ∈ st.tokens.support, st.tokens a)
    (fun h ↦ h) ?_ ?_ (fun _ _ h ↦ h) (fun _ h ↦ h) htr hDep
  · intro chain ctx setup initSt _ hInit
    simp only [dexter2FA12Contract, lqtInit] at hInit
    split_ifs at hInit with hAmt
    have hEq := Option.some.inj hInit
    subst hEq
    have hSum := sum_finFun_update (emptyFinFun Address) setup.lqtProvider setup.initialPool
    simp only [emptyFinFun_apply, emptyFinFun_support, Finset.sum_empty, Nat.add_zero,
      Nat.zero_add] at hSum
    exact hSum.symm
  · intro chain ctx depinfo st newSt bal msgOpt outActs newActs outTxs incCalls _ hRecv ih
    cases msgOpt with
    | none => simp [dexter2FA12Contract, lqtReceive] at hRecv
    | some msg =>
      cases msg with
      | transfer p =>
        have hc := (lqtTransfer_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, _, hBal, _, _, hSup, _, hTok⟩
        rw [hSup, hTok]
        dsimp only
        have h1 := sum_finFun_update st.tokens p.fromAddr (st.tokens p.fromAddr - p.value)
        have h2 := sum_finFun_update
          (st.tokens.update p.fromAddr (st.tokens p.fromAddr - p.value))
          p.toAddr ((st.tokens.update p.fromAddr (st.tokens p.fromAddr - p.value)) p.toAddr +
            p.value)
        omega
      | approve p =>
        have hc := (lqtApprove_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, _, _, rfl⟩
        exact ih
      | mintOrBurn p =>
        have hc := (lqtMintOrBurn_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, _, hTgt, hTot, _, rfl⟩
        have hUpd := sum_finFun_update st.tokens p.target
          ((st.tokens p.target : ℤ) + p.quantity).toNat
        dsimp only
        omega
      | getAllowance p =>
        have hc := (lqtGetAllowance_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, rfl, _⟩
        exact ih
      | getBalance p =>
        have hc := (lqtGetBalance_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, rfl, _⟩
        exact ih
      | getTotalSupply p =>
        have hc := (lqtGetTotalSupply_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, rfl, _⟩
        exact ih

/-- Combined single-contract invariant for `Dexter2FA12`: `admin` never changes from its initial
deployment value, and `totalSupply` equals `initialPool` plus the net minted/burned quantity of
all executed incoming calls from `admin`. -/
theorem lqt_totalSupply_eq_initial_add_mintedAndBurned
    {μs : List ChainStepLabel} {bstate : ChainState} {caddr : Address}
    (htr : ChainTrace emptyState μs bstate)
    (hDep : bstate.contracts caddr = some dexter2FA12Contract.toWeakContract) :
    ∃ (state : LqtState) (depinfo : DeploymentInfo LqtSetup),
      contractState bstate caddr = some state ∧
      deploymentInfo LqtSetup μs caddr = some depinfo ∧
      state.admin = depinfo.deploymentSetup.admin ∧
      (state.totalSupply : ℤ) =
        (depinfo.deploymentSetup.initialPool : ℤ) +
          sumMintedAndBurned (incomingCallsFrom LqtMsg μs depinfo.deploymentSetup.admin caddr) := by
  have hInd := contract_induction dexter2FA12Contract
    (fun _ _ dep st _ _ _ incCalls ↦
      st.admin = dep.deploymentSetup.admin ∧
      (st.totalSupply : ℤ) =
        (dep.deploymentSetup.initialPool : ℤ) +
          sumMintedAndBurned (incCalls.filter fun ci ↦ ci.callFrom == dep.deploymentSetup.admin))
    (fun h ↦ h) ?_ ?_ (fun _ _ h ↦ h) (fun _ h ↦ h) htr hDep
  · exact hInd
  · intro chain ctx setup initSt _ hInit
    simp only [dexter2FA12Contract, lqtInit] at hInit
    split_ifs at hInit with hAmt
    have hEq := Option.some.inj hInit
    subst hEq
    simp
  · intro chain ctx depinfo st newSt bal msgOpt outActs newActs outTxs incCalls _ hRecv ih
    rcases ih with ⟨hAdmEq, hSupEq⟩
    cases msgOpt with
    | none => simp [dexter2FA12Contract, lqtReceive] at hRecv
    | some msg =>
      cases msg with
      | transfer p =>
        have hc := (lqtTransfer_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, _, _, _, hAdm', hSup', _, _⟩
        refine ⟨hAdm'.trans hAdmEq, ?_⟩
        rw [hSup', List.filter_append, sumMintedAndBurned_append, hSupEq]
        by_cases hFrom : ctx.ctxFrom = depinfo.deploymentSetup.admin <;>
          simp [hFrom, mintedAndBurnedOfCall, mintedAndBurnedOfMsg]
      | approve p =>
        have hc := (lqtApprove_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, _, _, rfl⟩
        refine ⟨hAdmEq, ?_⟩
        rw [List.filter_append, sumMintedAndBurned_append, hSupEq]
        by_cases hFrom : ctx.ctxFrom = depinfo.deploymentSetup.admin <;>
          simp [hFrom, mintedAndBurnedOfCall, mintedAndBurnedOfMsg]
      | mintOrBurn p =>
        have hc := (lqtMintOrBurn_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, hFromAdm, _, hTotNonneg, _, rfl⟩
        have hFromSetup : ctx.ctxFrom = depinfo.deploymentSetup.admin := hFromAdm.trans hAdmEq
        refine ⟨hAdmEq, ?_⟩
        rw [List.filter_append, sumMintedAndBurned_append]
        dsimp only
        have hCast : ((((st.totalSupply : ℤ) + p.quantity).toNat : ℕ) : ℤ) =
            (st.totalSupply : ℤ) + p.quantity := Int.toNat_of_nonneg hTotNonneg
        rw [hCast, hSupEq]
        simp [hFromSetup, mintedAndBurnedOfCall, mintedAndBurnedOfMsg, add_assoc]
      | getAllowance p =>
        have hc := (lqtGetAllowance_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, rfl, _⟩
        refine ⟨hAdmEq, ?_⟩
        rw [List.filter_append, sumMintedAndBurned_append, hSupEq]
        by_cases hFrom : ctx.ctxFrom = depinfo.deploymentSetup.admin <;>
          simp [hFrom, mintedAndBurnedOfCall, mintedAndBurnedOfMsg]
      | getBalance p =>
        have hc := (lqtGetBalance_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, rfl, _⟩
        refine ⟨hAdmEq, ?_⟩
        rw [List.filter_append, sumMintedAndBurned_append, hSupEq]
        by_cases hFrom : ctx.ctxFrom = depinfo.deploymentSetup.admin <;>
          simp [hFrom, mintedAndBurnedOfCall, mintedAndBurnedOfMsg]
      | getTotalSupply p =>
        have hc := (lqtGetTotalSupply_correct ctx st newSt p newActs).mp hRecv
        rcases hc with ⟨_, rfl, _⟩
        refine ⟨hAdmEq, ?_⟩
        rw [List.filter_append, sumMintedAndBurned_append, hSupEq]
        by_cases hFrom : ctx.ctxFrom = depinfo.deploymentSetup.admin <;>
          simp [hFrom, mintedAndBurnedOfCall, mintedAndBurnedOfMsg]

/-! ### Definition 1: Liquidity Token Interface (`def:lqt-interface`, `main.tex:671–676`) -/

/-- **Definition 1 (`def:lqt-interface`, `LqtTokenInterface`, `main.tex:671–676`)**:
Modular interface for any liquidity token contract `lqtContract` with compatible setup, message,
and state types. On every reachable blockchain state where `lqtContract` is deployed at `caddrLqt`,
its recorded `admin` matches the initial admin from deployment and its `totalSupply` equals the
initial supply plus the net minted/burned token deltas across all executed calls from `admin` to
`caddrLqt`. -/
structure LqtTokenInterface where
  /-- The underlying liquidity token contract implementation. -/
  lqtContract : Contract LqtSetup LqtMsg LqtState
  /-- On every reachable state where `lqtContract` is deployed, its admin equals the initial
  deployment admin and its `totalSupply` equals `initialPool + sum (map mintedAndBurned C_M)`. -/
  lqtCondition :
    ∀ {μs : List ChainStepLabel} {bstate : ChainState} {caddrLqt : Address},
      ChainTrace emptyState μs bstate →
      bstate.contracts caddrLqt = some lqtContract.toWeakContract →
      ∃ (stateLqt : LqtState) (depinfoLqt : DeploymentInfo LqtSetup),
        contractState bstate caddrLqt = some stateLqt ∧
        deploymentInfo LqtSetup μs caddrLqt = some depinfoLqt ∧
        stateLqt.admin = depinfoLqt.deploymentSetup.admin ∧
        (stateLqt.totalSupply : ℤ) =
          (depinfoLqt.deploymentSetup.initialPool : ℤ) +
            sumMintedAndBurned
              (incomingCallsFrom LqtMsg μs depinfoLqt.deploymentSetup.admin caddrLqt)

/-- Constructive proof that our Dexter2 FA1.2 contract (`dexter2FA12Contract`) satisfies
Definition 1 (`LqtTokenInterface`, `main.tex:727`). -/
@[expose]
def dexter2FA12LqtInterface : LqtTokenInterface where
  lqtContract := dexter2FA12Contract
  lqtCondition htr hDep := lqt_totalSupply_eq_initial_add_mintedAndBurned htr hDep

/-- The underlying contract of `dexter2FA12LqtInterface` is `dexter2FA12Contract`. -/
theorem dexter2FA12LqtInterface_lqtContract :
    dexter2FA12LqtInterface.lqtContract = dexter2FA12Contract := rfl

end Papers.arxiv_2203_08016
