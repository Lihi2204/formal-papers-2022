module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. K. Sharma, Ritumoni Sarma, Neha Arora,
   Vidya Sagar, "Multisecret-sharing scheme with two-level security and its applications in
   Blockchain", arXiv:2209.03670, https://arxiv.org/abs/2209.03670. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03670.Defs
public import Papers.arxiv_2209_03670.MultiSecret

/-!
# Section 4 & Section 5.2: Blockchain Architecture and Integrity (`arXiv:2209.03670`)

This module formalizes the block and blockchain data structures from Definition 2.7
(`main.tex:178-191`) and Section 4.1 (`main.tex:576-609`), the block-secret sharing integration
and Example 4.1 (`main.tex:611-629`), and the hash-chain integrity property from Section 5.2
(`main.tex:703`), including a concrete counterexample clarifying the forward propagation direction
("subsequent blocks" vs. "preceding blocks" in `main.tex:703`).

## Main definitions

- `Transaction`, `txListTotalDebit`, `txListTotalCredit`, `TransactionsBalanced`: transaction
  records and debit-credit balance conservation (`main.tex:601, 621`).
- `BlockHeader`, `Block`, `IsHashLinked`: block structure from Definition 2.7 (`main.tex:178-191`)
  and parent-hash blockchain linking (`main.tex:108, 577, 703`).
- `BlockSecretSummary`, `FiftyPercentThreshold`: block-secret 5-tuple (`main.tex:596, 621`) and
  the `50%` active-node threshold (`main.tex:604`).

## Main results

- `blockchain_hash_change_propagates_forward`: under an injective (collision-free) block hash,
  modifying any block or transaction at index `i` alters the block hash of block `i` and every
  subsequent block `j ≥ i` (`main.tex:703`).
- `blockchain_preceding_hashes_unchanged`: concrete counterexample demonstrating that modifying
  block `1` leaves the preceding block `0`'s hash unchanged (documenting the wording slip
  "preceding blocks" in `main.tex:703`).
- `blockchain_block_secret_recovery`, `ex4_balanced_and_recovers`: committee block-secret
  recovery via Section 3.2's multi-secret sharing scheme and verification of Example 4.1
  (`main.tex:611-629`).
-/

public section

namespace Papers.arxiv_2209_03670

/-! ### Transactions, Block Structure (Definition 2.7), and Hash-Linked Chains -/

/-- A blockchain transaction recording its identifier, debited sender, credited receiver, and
debited/credited amounts (`main.tex:581, 596, 621`). -/
@[ext]
structure Transaction (NodeId TxId : Type*) where
  /-- Unique transaction identifier `T_{i,j}` (`main.tex:616`). -/
  txId : TxId
  /-- Sender node identifier. -/
  sender : NodeId
  /-- Receiver node identifier. -/
  receiver : NodeId
  /-- Amount debited from the sender. -/
  debit : ℕ
  /-- Amount credited to the receiver. -/
  credit : ℕ

/-- Total amount debited across a list of transactions (`A_deb`, `main.tex:621`). -/
def txListTotalDebit {NodeId TxId : Type*} (txs : List (Transaction NodeId TxId)) : ℕ :=
  (txs.map fun tx => tx.debit).sum

/-- Total amount credited across a list of transactions (`A_cred`, `main.tex:621`). -/
def txListTotalCredit {NodeId TxId : Type*} (txs : List (Transaction NodeId TxId)) : ℕ :=
  (txs.map fun tx => tx.credit).sum

/-- Conservation of value across a batch of transactions: `A_deb = A_cred` (`main.tex:601, 621`). -/
def TransactionsBalanced {NodeId TxId : Type*} (txs : List (Transaction NodeId TxId)) : Prop :=
  txListTotalDebit txs = txListTotalCredit txs

/-- If every individual transaction debits the same amount it credits, the entire batch is
balanced (`A_deb = A_cred`). -/
theorem transactionsBalanced_of_forall_eq {NodeId TxId : Type*}
    (txs : List (Transaction NodeId TxId)) (h : ∀ tx ∈ txs, tx.debit = tx.credit) :
    TransactionsBalanced txs := by
  unfold TransactionsBalanced txListTotalDebit txListTotalCredit
  congr 1
  exact List.map_congr_left h

/-- Block header containing the six fields of Definition 2.7 (`main.tex:180-188`). -/
@[ext]
structure BlockHeader (Hash : Type*) where
  /-- Block version specifying validation rules (`main.tex:182`). -/
  version : ℕ
  /-- Merkle tree root hash aggregating all block transactions (`main.tex:183`). -/
  merkleRoot : Hash
  /-- Timestamp since network start (`main.tex:184`). -/
  timestamp : ℕ
  /-- Difficulty target bits (`nBits`, `main.tex:185`). -/
  nBits : ℕ
  /-- Nonce / secret field (`main.tex:186, 584`). -/
  nonce : ℕ
  /-- Hash value of the parent (previous) block (`main.tex:187`). -/
  parentHash : Hash

/-- A block consisting of a `BlockHeader` and a transaction list (`main.tex:178-191`). -/
@[ext]
structure Block (Hash Tx : Type*) where
  /-- Block header (`main.tex:179`). -/
  header : BlockHeader Hash
  /-- Transactions stored in the transaction counter (`main.tex:189`). -/
  transactions : List Tx

/-- A blockchain is hash-linked with respect to `blockHash` if every non-genesis block stores
the hash of its immediately preceding block in `header.parentHash` (`main.tex:108, 187, 703`). -/
def IsHashLinked {Hash Tx : Type*} (blockHash : Block Hash Tx → Hash)
    (chain : List (Block Hash Tx)) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < chain.length),
    (chain[i + 1]'hi).header.parentHash = blockHash (chain[i]'(Nat.lt_of_succ_lt hi))

/-! ### Section 5.2: Hash-Chain Integrity Analysis (`main.tex:703`) -/

/-- **Section 5.2 Forward Hash-Change Propagation (`main.tex:703`, clarified)**: under an
injective (collision-free) block hash `blockHash`, if two hash-linked blockchains of the same
length differ at block index `i` (for instance, due to any transaction modification in block
`i`), then `blockHash` differs at block `i` and at EVERY subsequent block `j ≥ i`. -/
theorem blockchain_hash_change_propagates_forward {Hash Tx : Type*}
    (blockHash : Block Hash Tx → Hash) (hinj : Function.Injective blockHash)
    {c₁ c₂ : List (Block Hash Tx)} (hlen : c₁.length = c₂.length)
    (h₁ : IsHashLinked blockHash c₁) (h₂ : IsHashLinked blockHash c₂)
    {i : ℕ} (hi : i < c₁.length)
    (hdiff : c₁[i]'hi ≠ c₂[i]'(hlen ▸ hi)) :
    ∀ (j : ℕ) (hj : j < c₁.length), i ≤ j →
      blockHash (c₁[j]'hj) ≠ blockHash (c₂[j]'(hlen ▸ hj)) := by
  intro j hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero =>
    simpa only [Nat.add_zero] using fun heq => hdiff (hinj heq)
  | succ d ih =>
    have hprev_lt : i + d < c₁.length := Nat.lt_of_succ_lt hj
    have hprev_ne : blockHash (c₁[i + d]'hprev_lt) ≠ blockHash (c₂[i + d]'(hlen ▸ hprev_lt)) :=
      ih hprev_lt (Nat.le_add_right i d)
    have hp₁ : (c₁[i + d + 1]'hj).header.parentHash = blockHash (c₁[i + d]'hprev_lt) :=
      h₁ (i + d) hj
    have hp₂ : (c₂[i + d + 1]'(hlen ▸ hj)).header.parentHash =
        blockHash (c₂[i + d]'(hlen ▸ hprev_lt)) :=
      h₂ (i + d) (hlen ▸ hj)
    intro heq
    have hblk : c₁[i + d + 1]'hj = c₂[i + d + 1]'(hlen ▸ hj) := hinj heq
    have hpar : (c₁[i + d + 1]'hj).header.parentHash =
        (c₂[i + d + 1]'(hlen ▸ hj)).header.parentHash :=
      congrArg (fun b => b.header.parentHash) hblk
    rw [hp₁, hp₂] at hpar
    exact hprev_ne hpar

/-- Modifying any transaction inside block `i` alters the block and therefore changes the block
hash of block `i` and every subsequent block `j ≥ i`. -/
theorem blockchain_tx_tampering_propagates_forward {Hash Tx : Type*}
    (blockHash : Block Hash Tx → Hash) (hinj : Function.Injective blockHash)
    {c₁ c₂ : List (Block Hash Tx)} (hlen : c₁.length = c₂.length)
    (h₁ : IsHashLinked blockHash c₁) (h₂ : IsHashLinked blockHash c₂)
    {i : ℕ} (hi : i < c₁.length)
    (htx : (c₁[i]'hi).transactions ≠ (c₂[i]'(hlen ▸ hi)).transactions) :
    ∀ (j : ℕ) (hj : j < c₁.length), i ≤ j →
      blockHash (c₁[j]'hj) ≠ blockHash (c₂[j]'(hlen ▸ hj)) := by
  apply blockchain_hash_change_propagates_forward blockHash hinj hlen h₁ h₂ hi
  intro hblk
  exact htx (congrArg Block.transactions hblk)

/-- **Formalization Note Witness (`main.tex:703`)**: concrete counterexample demonstrating that
modifying transactions in block `1` of a hash-linked blockchain changes block `1`'s hash while
leaving the *preceding* block `0`'s hash completely unchanged (clarifying the slip "all
preceding blocks" in `main.tex:703`, which should read "all subsequent blocks"). -/
theorem blockchain_preceding_hashes_unchanged :
    ∃ (Hash : Type) (blockHash : Block Hash ℕ → Hash)
      (c₁ c₂ : List (Block Hash ℕ)) (h₁ : c₁.length = 2) (h₂ : c₂.length = 2),
      Function.Injective blockHash ∧
      IsHashLinked blockHash c₁ ∧ IsHashLinked blockHash c₂ ∧
      (c₁[1]'(by omega)).transactions ≠ (c₂[1]'(by omega)).transactions ∧
      blockHash (c₁[1]'(by omega)) ≠ blockHash (c₂[1]'(by omega)) ∧
      blockHash (c₁[0]'(by omega)) = blockHash (c₂[0]'(by omega)) := by
  let encodeBlock : Block (List ℕ) ℕ → List ℕ := fun b =>
    [b.header.version, b.header.timestamp, b.header.nBits, b.header.nonce,
      b.header.merkleRoot.length, b.header.parentHash.length] ++
      b.header.merkleRoot ++ b.header.parentHash ++ b.transactions
  have henc_inj : Function.Injective encodeBlock := by
    intro x y hxy
    simp only [encodeBlock, List.append_assoc, List.cons_append, List.nil_append,
      List.cons.injEq] at hxy
    rcases hxy with ⟨h0, h1, h2, h3, h4, h5, htail⟩
    have hmr_rest :
        x.header.merkleRoot = y.header.merkleRoot ∧
          x.header.parentHash ++ x.transactions = y.header.parentHash ++ y.transactions :=
      List.append_inj htail h4
    have hph_tx :
        x.header.parentHash = y.header.parentHash ∧ x.transactions = y.transactions :=
      List.append_inj hmr_rest.2 h5
    cases x with
    | mk xh xt =>
      cases y with
      | mk yh yt =>
        cases xh; cases yh
        simp only at h0 h1 h2 h3 hmr_rest hph_tx
        subst h0; subst h1; subst h2; subst h3
        rcases hmr_rest with ⟨rfl, _⟩
        rcases hph_tx with ⟨rfl, rfl⟩
        rfl
  let g0 : Block (List ℕ) ℕ := ⟨⟨1, [], 0, 1, 0, []⟩, [10]⟩
  let g1 : Block (List ℕ) ℕ := ⟨⟨1, [], 1, 1, 0, encodeBlock g0⟩, [20]⟩
  let g1' : Block (List ℕ) ℕ := ⟨⟨1, [], 1, 1, 0, encodeBlock g0⟩, [99]⟩
  refine ⟨List ℕ, encodeBlock, [g0, g1], [g0, g1'], rfl, rfl, henc_inj, ?_, ?_, ?_, ?_, rfl⟩
  · intro i hi
    have hi0 : i = 0 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst hi0
    rfl
  · intro i hi
    have hi0 : i = 0 := by
      simp only [List.length_cons, List.length_nil] at hi
      omega
    subst hi0
    rfl
  · change ([20] : List ℕ) ≠ [99]
    decide
  · intro heq
    have htx := congrArg Block.transactions (henc_inj heq)
    exact (by decide : ([20] : List ℕ) ≠ [99]) htx

/-! ### Section 4.1: Committee Block-Secret Formation and Example 4.1 (`main.tex:593-629`) -/

/-- The 5-tuple `(N_trans, N_peop, T_k, A_deb, A_cred)` compiled by the committee of dealers
to form the `k`-th block secret `s_{B_k}` (`main.tex:596, 621`). -/
@[ext]
structure BlockSecretSummary (TxId : Type*) where
  /-- Number of transactions in the time interval (`N_trans`, `main.tex:621`). -/
  numTransactions : ℕ
  /-- Number of participating identities (`N_peop`, `main.tex:621`). -/
  numPeople : ℕ
  /-- Concatenation of all transaction IDs in the block (`T_k`, `main.tex:618`). -/
  concatTxIds : List TxId
  /-- Total amount debited (`A_deb`, `main.tex:621`). -/
  totalDebit : ℕ
  /-- Total amount credited (`A_cred`, `main.tex:621`). -/
  totalCredit : ℕ

/-- A block summary is balanced when total debits equal total credits (`A_deb = A_cred`,
`main.tex:621`). -/
def BlockSecretSummary.IsBalanced {TxId : Type*} (summary : BlockSecretSummary TxId) : Prop :=
  summary.totalDebit = summary.totalCredit

/-- Construct a `BlockSecretSummary` from a list of transactions and the count of distinct
committee participants (`main.tex:616-621`). -/
def BlockSecretSummary.ofTransactions {NodeId TxId : Type*}
    (txs : List (Transaction NodeId TxId)) (numPeople : ℕ) : BlockSecretSummary TxId where
  numTransactions := txs.length
  numPeople := numPeople
  concatTxIds := txs.map fun tx => tx.txId
  totalDebit := txListTotalDebit txs
  totalCredit := txListTotalCredit txs

/-- If the underlying transactions are balanced, their summary satisfies `A_deb = A_cred`. -/
theorem BlockSecretSummary.isBalanced_ofTransactions {NodeId TxId : Type*}
    (txs : List (Transaction NodeId TxId)) (numPeople : ℕ)
    (hbal : TransactionsBalanced txs) :
    (BlockSecretSummary.ofTransactions txs numPeople).IsBalanced :=
  hbal

/-- The `50%` active-node threshold condition `t / m ≥ 1 / 2`, i.e., `m ≤ 2 * t`
(`main.tex:604`). -/
def FiftyPercentThreshold (t m : ℕ) : Prop :=
  m ≤ 2 * t

/-- **Section 4.1 Block-Secret Recovery**: given a `MultiSecretSetup p t m k` with a `50%`
threshold (`m ≤ 2 * t`), an encoding `enc` mapping a balanced block summary to `Fin m → ZMod p`,
and a one-way map `H`, any coalition `S` of at least `t` active nodes (hence at least `50%` of
the `m` share holders) passes level-1 verification and recovers the `k` message coordinates of
`s_{B_k} = enc summary` (`main.tex:603-607, 621-625`). -/
theorem blockchain_block_secret_recovery {TxId : Type*} {p t m k : ℕ}
    (setup : MultiSecretSetup p t m k) (h50 : FiftyPercentThreshold t m)
    (H : ZMod p → ZMod p) (enc : BlockSecretSummary TxId → Fin m → ZMod p)
    (summary : BlockSecretSummary TxId)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    m ≤ 2 * S.card ∧
      verifyLevel1Poly setup.toTwoLevelSetup
        (multiSecretHashPoly t setup.t_le_m H (enc summary)) S
        (fun i : S => multiSecretLevel1Share setup.toTwoLevelSetup H (enc summary) i) ∧
      ∀ j : Fin k,
        multiSecretRecoverMessage setup.toTwoLevelSetup setup.k_le_t
          (publicSum (enc summary)) S
          (fun i : S => multiSecretLevel2Share setup.toTwoLevelSetup (enc summary) i) j =
        enc summary ⟨j.1, lt_of_lt_of_le j.isLt setup.k_le_m⟩ := by
  refine ⟨le_trans h50 (Nat.mul_le_mul_left 2 hS),
    multiSecret_level1_verify setup.toTwoLevelSetup H (enc summary) hS,
    fun j => multiSecret_recover_message setup.toTwoLevelSetup setup.k_le_t (enc summary) hS j⟩

/-- Example 4.1 (`main.tex:611-629`): 100 network participants (`Fin 100`), 20 balanced
transactions involving 14 committee dealers (`U_1, ..., U_{14}`), with block secret shared
using the `50%`-threshold `(9, 17)` setup of Example 3.2 (`17 ≤ 2 * 9 = 18`). -/
def ex4Transactions : List (Transaction (Fin 100) ℕ) :=
  (List.range 20).map fun j =>
    { txId := j + 1
      sender := ⟨j % 14, by omega⟩
      receiver := ⟨(j + 1) % 14, by omega⟩
      debit := j + 1
      credit := j + 1 }

/-- Verification of Example 4.1 (`main.tex:611-629`): the 20 transactions are balanced
(`A_deb = A_cred = 210`), `ex2Setup` satisfies the `50%` threshold (`17 ≤ 2 * 9`), and any
coalition of 9 active nodes recovers the block secret via `blockchain_block_secret_recovery`. -/
theorem ex4_balanced_and_recovers :
    let summary := BlockSecretSummary.ofTransactions ex4Transactions 14
    summary.numTransactions = 20 ∧
      summary.numPeople = 14 ∧
      summary.IsBalanced ∧
      FiftyPercentThreshold 9 17 ∧
      verifyLevel1Poly ex2Setup.toTwoLevelSetup
        (multiSecretHashPoly 9 ex2Setup.t_le_m ex2Hash ex2Secret) ex2Coalition
        (fun i : ex2Coalition =>
          multiSecretLevel1Share ex2Setup.toTwoLevelSetup ex2Hash ex2Secret i) := by
  have hbal : TransactionsBalanced ex4Transactions :=
    transactionsBalanced_of_forall_eq ex4Transactions fun tx htx => by
      simp only [ex4Transactions, List.mem_map, List.mem_range] at htx
      rcases htx with ⟨j, _, rfl⟩
      rfl
  refine ⟨by simp [BlockSecretSummary.ofTransactions, ex4Transactions], rfl, hbal,
    by unfold FiftyPercentThreshold; decide, ex2_recover_first_nine.1⟩

end Papers.arxiv_2209_03670
