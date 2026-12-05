module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Sober, Max Kobelt, Giulia Scaffino,
   Dominik Kaaser, Stefan Schulte, "Distributed Key Generation with Smart Contracts using
   zk-SNARKs", arXiv:2212.10324, https://arxiv.org/abs/2212.10324, DOI:
   https://doi.org/10.1145/3555776.3577677. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2212_10324.EncryptionAndAlgorithms
public import Papers.arxiv_2212_10324.FeldmanVSS

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `zkDKG` Smart Contract State Machine, Thresholds, and Protocol Security (`arXiv:2212.10324` §3–4)

This module formalizes the threshold and quorum arithmetic (§4.1, `main.tex:421`), the
Proof-of-Stake Sybil-resistance stake lower bound (§3.4, `main.tex:259–269`), the zk-SNARK
proof-system interface (§2.3, §3.3), and the `zkDKG` smart-contract state machine implementing
Protocol 1 (`prot:dkg`, `main.tex:278–388`) of Sober et al., *"Distributed Key Generation with
Smart Contracts using zk-SNARKs"* (`arXiv:2212.10324`).

## Main definitions

- `Papers.arxiv_2212_10324.dkgThreshold` and `dkgMinQualified`: the contract's threshold
  `⌈(n + 1) / 2⌉` and minimum qualified participant count `⌈(2n + 1) / 3⌉` (`main.tex:421`).
- `Papers.arxiv_2212_10324.ProofSystem`: non-interactive proof system `(prove, verify)` with
  standalone `Complete` and `Sound` predicates.
- `Papers.arxiv_2212_10324.ProtocolPhase`, `DisputeRecord`, `ShareSubmission`,
  `ContractConfig`, `ContractState`: the `zkDKG` smart contract state machine (`main.tex:278–388`).
- `Papers.arxiv_2212_10324.stepDistribute`, `stepEnterDispute`, `stepDispute`, `stepJustify`,
  `stepEnterKeyDerivation`, `stepDerive`: deterministic smart-contract transitions matching
  Protocol 1 Steps 1–3 (`none` models transaction revert).

## Main results

- `Papers.arxiv_2212_10324.dkgThreshold_eq_ceil`, `dkgMinQualified_eq_ceil`,
  `two_mul_dkgThreshold_gt`, `three_mul_dkgMinQualified_gt`, `dkgThreshold_le_dkgMinQualified`,
  `dkg_quorum_is_authorized`: exact arithmetic properties of the contract thresholds.
- `Papers.arxiv_2212_10324.protocol_step1c_literal_card_ne` and
  `protocol_step1d_commit_count_ne`: formalization-note counterexamples for the two printed
  off-by-one expressions in Protocol 1 Steps 1(c) and 1(d)(iv) (`main.tex:290, 296`).
- `Papers.arxiv_2212_10324.honest_dealer_justify_succeeds`: an honest dealer always resolves
  a dispute via `stepJustify`, excluding the false disputer (`main.tex:336–344`).
- `Papers.arxiv_2212_10324.dishonest_dealer_justify_fails`: under SNARK soundness and
  collision-free hashing, no proof justifies an invalid share, so the dealer is excluded and its
  first commitment zeroed out (`main.tex:336–344, 383`).
- `Papers.arxiv_2212_10324.stepEnterKeyDerivation_aborts_of_worst_case`: when
  `minQualified = n` (the worst case `t = n`), a single exclusion aborts the protocol
  (`main.tex:383`).
- `Papers.arxiv_2212_10324.zkDKG_end_to_end_correctness`: end-to-end consistency of the
  on-chain derived public key `pk`, threshold Lagrange reconstruction, share verification, and
  collateral preservation/slashing.
- `Papers.arxiv_2212_10324.sybil_control_stake_lower_bound`: PoS Sybil-resistance bound
  showing that controlling `≥ t` committee seats requires at least `t * minStake` total stake
  (`main.tex:266–268`).
-/

public section

namespace Papers.arxiv_2212_10324

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open scoped BigOperators

/-! ### 1. Contract Thresholds & Protocol 1 Step 1 Discrepancies (`main.tex:290, 296, 421`) -/

section ThresholdArithmetic

/-- Reconstruction threshold computed by the `zkDKG` contract (`main.tex:421`):
`t = ⌈(n + 1) / 2⌉ = (n + 2) / 2`. -/
def dkgThreshold (n : ℕ) : ℕ :=
  (n + 2) / 2

/-- Explicit integer-division formula for `dkgThreshold n`. -/
theorem dkgThreshold_eq (n : ℕ) : dkgThreshold n = (n + 2) / 2 := by
  rfl

/-- Minimum number of qualified participants required to submit the derived public key
(`main.tex:421`): `q_min = ⌈(2n + 1) / 3⌉ = (2n + 3) / 3`. -/
def dkgMinQualified (n : ℕ) : ℕ :=
  (2 * n + 3) / 3

/-- Explicit integer-division formula for `dkgMinQualified n`. -/
theorem dkgMinQualified_eq (n : ℕ) : dkgMinQualified n = (2 * n + 3) / 3 := by
  rfl

/-- `dkgThreshold n` equals `⌈(n + 1) / 2⌉` over `ℚ` (`main.tex:421`). -/
theorem dkgThreshold_eq_ceil (n : ℕ) :
    dkgThreshold n = Nat.ceil (((n : ℚ) + 1) / 2) := by
  symm
  rw [Nat.ceil_eq_iff (by unfold dkgThreshold; omega)]
  unfold dkgThreshold
  constructor
  · have h : 2 * ((n + 2) / 2) - 1 ≤ n + 1 := by omega
    have hq : (2 : ℚ) * (((n + 2) / 2 : ℕ) : ℚ) - 2 < (n : ℚ) + 1 := by
      have hnat : 2 * ((n + 2) / 2) < n + 3 := by omega
      have hq' : ((2 * ((n + 2) / 2) : ℕ) : ℚ) < ((n + 3 : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq'
      linarith
    have hcast : (((n + 2) / 2 - 1 : ℕ) : ℚ) = (((n + 2) / 2 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast]
    linarith
  · have hnat : n + 1 ≤ 2 * ((n + 2) / 2) := by omega
    have hq : ((n + 1 : ℕ) : ℚ) ≤ ((2 * ((n + 2) / 2) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith

/-- `dkgMinQualified n` equals `⌈(2n + 1) / 3⌉` over `ℚ` (`main.tex:421`). -/
theorem dkgMinQualified_eq_ceil (n : ℕ) :
    dkgMinQualified n = Nat.ceil ((2 * (n : ℚ) + 1) / 3) := by
  symm
  rw [Nat.ceil_eq_iff (by unfold dkgMinQualified; omega)]
  unfold dkgMinQualified
  constructor
  · have hnat : 3 * ((2 * n + 3) / 3) < 2 * n + 4 := by omega
    have hq' : ((3 * ((2 * n + 3) / 3) : ℕ) : ℚ) < ((2 * n + 4 : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq'
    have hcast : (((2 * n + 3) / 3 - 1 : ℕ) : ℚ) = (((2 * n + 3) / 3 : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast]
    linarith
  · have hnat : 2 * n + 1 ≤ 3 * ((2 * n + 3) / 3) := by omega
    have hq : ((2 * n + 1 : ℕ) : ℚ) ≤ ((3 * ((2 * n + 3) / 3) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith

/-- The threshold `⌈(n + 1) / 2⌉` is strictly greater than `n / 2` (`main.tex:421`). -/
theorem two_mul_dkgThreshold_gt (n : ℕ) : n < 2 * dkgThreshold n := by
  unfold dkgThreshold
  omega

/-- `dkgThreshold n ≥ 1` for every `n`. -/
theorem one_le_dkgThreshold (n : ℕ) : 1 ≤ dkgThreshold n := by
  unfold dkgThreshold
  omega

/-- For `n ≥ 1`, `dkgThreshold n ≤ n`. -/
theorem dkgThreshold_le {n : ℕ} (hn : 1 ≤ n) : dkgThreshold n ≤ n := by
  unfold dkgThreshold
  omega

/-- The quorum `⌈(2n + 1) / 3⌉` is strictly greater than `2n / 3` (`main.tex:421`). -/
theorem three_mul_dkgMinQualified_gt (n : ℕ) : 2 * n < 3 * dkgMinQualified n := by
  unfold dkgMinQualified
  omega

/-- The reconstruction threshold never exceeds the minimum qualified quorum:
`⌈(n + 1) / 2⌉ ≤ ⌈(2n + 1) / 3⌉`. -/
theorem dkgThreshold_le_dkgMinQualified (n : ℕ) : dkgThreshold n ≤ dkgMinQualified n := by
  unfold dkgThreshold dkgMinQualified
  omega

/-- For `n ≥ 1`, `dkgMinQualified n ≤ n`. -/
theorem dkgMinQualified_le {n : ℕ} (hn : 1 ≤ n) : dkgMinQualified n ≤ n := by
  unfold dkgMinQualified
  omega

/-- Whenever a qualified set `Q` meets the contract's `dkgMinQualified n` quorum, `Q` is
automatically authorized to reconstruct the threshold-`dkgThreshold n` Shamir secret. -/
theorem dkg_quorum_is_authorized {F : Type*} [Field F] {n : ℕ}
    (params : Params F (Fin n)) (ht : params.threshold + 1 = dkgThreshold n)
    {Q : Finset (Fin n)} (hQ : dkgMinQualified n ≤ Q.card) :
    authorized params Q := by
  change params.threshold + 1 ≤ Q.card
  rw [ht]
  exact (dkgThreshold_le_dkgMinQualified n).trans hQ

/-- Formalization-note witness for Protocol 1 Step 1(c) (`main.tex:290`): the strict inequality
`0 < j < n, j ≠ i` yields only `n - 2` indices for `1 ≤ i < n`, disagreeing with Step 1(d)(iii)
`|S_i| = |P \ P_i| = n - 1` (`main.tex:295`). -/
theorem protocol_step1c_literal_card_ne {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    ((Finset.Ioo 0 n).erase i).card = n - 2 ∧
      ((Finset.Ioo 0 n).erase i).card ≠ n - 1 := by
  have hmem : i ∈ Finset.Ioo 0 n := Finset.mem_Ioo.mpr ⟨hi1, hin⟩
  have hcard : ((Finset.Ioo 0 n).erase i).card = n - 2 := by
    rw [Finset.card_erase_of_mem hmem, Nat.card_Ioo]
    omega
  exact ⟨hcard, by omega⟩

/-- Repaired Protocol 1 Step 1(c) index set `0 < j ≤ n, j ≠ i` (`Finset.Ioc 0 n` minus `i`)
has exact cardinality `n - 1 = |P \ P_i|`, matching Step 1(d)(iii) (`main.tex:295`). -/
theorem protocol_step1c_repaired_card {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ((Finset.Ioc 0 n).erase i).card = n - 1 := by
  have hmem : i ∈ Finset.Ioc 0 n := Finset.mem_Ioc.mpr ⟨hi1, hin⟩
  rw [Finset.card_erase_of_mem hmem, Nat.card_Ioc]
  omega

/-- Formalization-note witness for Protocol 1 Step 1(d)(iv) (`main.tex:296`): a degree-`(t - 1)`
polynomial `c_0 G, ..., c_{t-1} G` (Step 1(b), `main.tex:289`) has `t` coefficients (`Fin t`),
never `t - 1`, for every `t ≥ 1`. -/
theorem protocol_step1d_commit_count_ne {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card (Fin t) = t ∧ Fintype.card (Fin t) ≠ t - 1 := by
  simp only [Fintype.card_fin, true_and]
  omega

end ThresholdArithmetic

/-! ### 2. Non-Interactive Proof System Interface (`main.tex:218–228, 253–257`) -/

/-- A non-interactive proof system `(prove, verify)` for statements `Stmt`, private witnesses
`Wit`, and proofs `Proof` (modeling the ZoKrates Groth16 verifier contracts of §3.3). -/
@[ext]
structure ProofSystem (Stmt Wit Proof : Type*) where
  /-- Off-chain prover algorithm generating a proof from a statement and private witness. -/
  prove : Stmt → Wit → Proof
  /-- On-chain verifier contract returning `true` iff the proof is accepted for the statement. -/
  verify : Stmt → Proof → Bool

/-- Completeness of a proof system for relation `R`: every valid `(statement, witness)` pair
produces an accepting proof. -/
def ProofSystem.Complete {Stmt Wit Proof : Type*} (ps : ProofSystem Stmt Wit Proof)
    (R : Stmt → Wit → Prop) : Prop :=
  ∀ x w, R x w → ps.verify x (ps.prove x w) = true

/-- Characterization of proof-system completeness. -/
theorem ProofSystem.complete_iff {Stmt Wit Proof : Type*} (ps : ProofSystem Stmt Wit Proof)
    (R : Stmt → Wit → Prop) :
    ps.Complete R ↔ ∀ x w, R x w → ps.verify x (ps.prove x w) = true := by
  rfl

/-- Soundness of a proof system for relation `R`: any accepting proof certifies the existence of
a valid witness satisfying `R`. -/
def ProofSystem.Sound {Stmt Wit Proof : Type*} (ps : ProofSystem Stmt Wit Proof)
    (R : Stmt → Wit → Prop) : Prop :=
  ∀ x π, ps.verify x π = true → ∃ w, R x w

/-- Characterization of proof-system soundness. -/
theorem ProofSystem.sound_iff {Stmt Wit Proof : Type*} (ps : ProofSystem Stmt Wit Proof)
    (R : Stmt → Wit → Prop) :
    ps.Sound R ↔ ∀ x π, ps.verify x π = true → ∃ w, R x w := by
  rfl

/-! ### 3. `zkDKG` Smart Contract State Machine (`prot:dkg`, `main.tex:278–388`) -/

/-- Lifecycle phases of the `zkDKG` smart contract (`main.tex:278–388`). -/
inductive ProtocolPhase where
  /-- Phase 1: participants submit commitments and encrypted shares (`main.tex:286`). -/
  | shareDistribution
  /-- Phase 2: participants dispute invalid shares and dealers justify (`main.tex:302`). -/
  | dispute
  /-- Phase 3: any participant submits the derived public key and zk-SNARK (`main.tex:316`). -/
  | keyDerivation
  /-- Terminal success state with stored distributed public key (`main.tex:322`). -/
  | completed
  /-- Terminal abort state when too many participants are excluded (`main.tex:383`). -/
  | aborted
  deriving DecidableEq

/-- An active dispute filed against a dealer during Phase 2 (`main.tex:305–313`). -/
@[ext]
structure DisputeRecord (n : ℕ) where
  /-- Index of the disputing participant `P_j`. -/
  disputer : Fin n
  /-- Time limit `τ` by which the accused dealer must submit a justification proof. -/
  deadline : ℕ
  deriving DecidableEq

/-- On-chain data stored by `zkDKG` when participant `P_i` calls `distribute`
(`main.tex:298, 423`): only `c_0^i G` and the hashes of `C_i` and `S_i` are placed in storage. -/
@[ext]
structure ShareSubmission (E Digest : Type*) where
  /-- Constant-term commitment `c_0^i G` stored directly on-chain. -/
  c0 : E
  /-- Stored hash `hash(compress(C_i))` of the full commitment list. -/
  commitHash : Digest
  /-- Stored hash `hash(S_i)` of the encrypted share list. -/
  sharesHash : Digest

/-- Static deployment configuration of the `zkDKG` smart contract (`main.tex:257, 419–425`). -/
@[ext]
structure ContractConfig (F E Comp Digest JProof DProof : Type*) (n : ℕ) where
  /-- Threshold `t` (number of polynomial coefficients and minimum reconstruction coalition). -/
  threshold : ℕ
  /-- Minimum qualified participant count required to complete key derivation (`main.tex:383`). -/
  minQualified : ℕ
  /-- Initial collateral deposited by each registered participant (`main.tex:419`). -/
  collateral : ℕ
  /-- Time extension `τ` granted to justify each newly opened dispute (`main.tex:311, 336`). -/
  disputeGracePeriod : ℕ
  /-- Registered communication public keys of participants (`main.tex:241`). -/
  pk : Fin n → E
  /-- Public evaluation point assigned to each participant (`main.tex:197`). -/
  evalPoint : Fin n → F
  /-- Compression and hash functions shared between the contracts and circuits. -/
  prim : CircuitPrimitives F E Comp Digest
  /-- On-chain hash applied to encrypted share lists (`main.tex:298, 309`). -/
  hashShares : List F → Digest
  /-- `Justification` verifier contract for Algorithm 1 (`main.tex:255, 344`). -/
  justifySystem : ProofSystem (JustifyStatement Digest) (JustifyWitness F E) JProof
  /-- `Key Derivation` verifier contract for Algorithm 2 (`main.tex:255, 385`). -/
  deriveSystem : ProofSystem (DeriveStatement E Digest) (DeriveWitness E) DProof

/-- Mutable on-chain state of the `zkDKG` smart contract (`main.tex:278–388`). -/
@[ext]
structure ContractState (E Digest : Type*) (n : ℕ) where
  /-- Current protocol phase. -/
  phase : ProtocolPhase
  /-- Current logical blockchain timestamp. -/
  now : ℕ
  /-- Per-participant distribution record stored during Phase 1. -/
  submissions : Fin n → Option (ShareSubmission E Digest)
  /-- Currently open dispute against each dealer during Phase 2. -/
  activeDispute : Fin n → Option (DisputeRecord n)
  /-- Whether participant `i` has been excluded/disqualified. -/
  excluded : Fin n → Bool
  /-- Remaining withdrawable collateral held for each participant. -/
  collateralHeld : Fin n → ℕ
  /-- Derived distributed public key once Phase 3 completes. -/
  derivedPK : Option E

section ContractTransitions

variable {F E Comp Digest JProof DProof : Type*} {n : ℕ}

/-- Initial `zkDKG` contract state immediately after participant registration completes:
all `n` participants hold `collateral`, none are excluded, and Phase 1 begins. -/
def initContractState (collateral : ℕ) : ContractState E Digest n where
  phase := .shareDistribution
  now := 0
  submissions := fun _ => none
  activeDispute := fun _ => none
  excluded := fun _ => false
  collateralHeld := fun _ => collateral
  derivedPK := none

/-- Set of qualified participants: those who distributed shares and are not excluded. -/
def qualifiedSet (st : ContractState E Digest n) : Finset (Fin n) :=
  Finset.univ.filter fun i => st.excluded i = false ∧ (st.submissions i).isSome

/-- Membership characterization for `qualifiedSet`. -/
theorem mem_qualifiedSet_iff (st : ContractState E Digest n) (i : Fin n) :
    i ∈ qualifiedSet st ↔ st.excluded i = false ∧ (st.submissions i).isSome := by
  simp [qualifiedSet]

/-- Effective first commitment `c_0^i G` used during Key Derivation (`main.tex:319, 383`):
excluded or non-submitting participants have their coefficient set to `0` (`Infinity`). -/
def effectiveFirstCommit [Zero E] (st : ContractState E Digest n) (i : Fin n) : E :=
  if st.excluded i then 0
  else match st.submissions i with
    | some sub => sub.c0
    | none => 0

/-- Ordered list of effective first commitments passed to Algorithm 2 (`main.tex:383–385`). -/
def effectiveFirstCommits [Zero E] (st : ContractState E Digest n) : List E :=
  List.ofFn (effectiveFirstCommit st)

/-- Phase 1 `distribute` transition (Protocol 1 Step 1(d)–(e), `main.tex:291–298`):
verifies phase, no prior submission, `|S_i| = n - 1`, and `|C_i| = t` (repaired from `t - 1`),
and stores `c_0^i G`, `hash(compress(C_i))`, and `hash(S_i)`. Returns `none` on revert. -/
def stepDistribute [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (dealer : Fin n)
    (commits : List E) (encShares : List F) : Option (ContractState E Digest n) :=
  if st.phase = .shareDistribution ∧
      (st.submissions dealer).isNone ∧
      encShares.length = n - 1 ∧
      commits.length = cfg.threshold ∧
      commits ≠ [] then
    let sub : ShareSubmission E Digest :=
      { c0 := commits.headD 0
        commitHash := cfg.prim.hashCommits (cfg.prim.compress commits)
        sharesHash := cfg.hashShares encShares }
    some { st with
      submissions := Function.update st.submissions dealer (some sub) }
  else
    none

/-- Transition from Phase 1 (`shareDistribution`) to Phase 2 (`dispute`) once all participants
have distributed or the Phase 1 timeout is reached (`main.tex:331, 336`). -/
def stepEnterDispute (st : ContractState E Digest n) : Option (ContractState E Digest n) :=
  if st.phase = .shareDistribution then
    some { st with phase := .dispute }
  else
    none

/-- Phase 2 `dispute` transition (Protocol 1 Step 2(a)–(b), `main.tex:305–311, 336`):
verifies phase, no active dispute on `dealer`, non-excluded disputer, and matching `hash(S_i)`.
Opens a dispute with justification deadline `st.now + cfg.disputeGracePeriod`. -/
def stepDispute [DecidableEq Digest]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (disputer dealer : Fin n)
    (encShares : List F) : Option (ContractState E Digest n) :=
  if st.phase = .dispute ∧
      (st.activeDispute dealer).isNone ∧
      st.excluded disputer = false then
    match st.submissions dealer with
    | some sub =>
        if cfg.hashShares encShares = sub.sharesHash then
          let disp : DisputeRecord n :=
            { disputer := disputer, deadline := st.now + cfg.disputeGracePeriod }
          some { st with
            activeDispute := Function.update st.activeDispute dealer (some disp) }
        else
          none
    | none => none
  else
    none

/-- On-chain hash computed by `zkDKG` inside `justify` (`main.tex:344`):
combines the stored commitment digest `sub.commitHash` with `(pk_dealer, pk_disputer, i, s_enc)`.
-/
def onChainJustifyHash
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (sub : ShareSubmission E Digest) (dealer disputer : Fin n) (encShare : F) : Digest :=
  cfg.prim.hashJustifyPublic
    (sub.commitHash, cfg.pk dealer, cfg.pk disputer, cfg.evalPoint disputer, encShare)

/-- Phase 2 `justify` transition (Protocol 1 Step 2(c)–(d), `main.tex:312–313, 344`):
checks active dispute within deadline and verifies the zk-SNARK `proof` via `Justification`.
If valid, clears the dispute and excludes the disputer for filing an unjustified dispute. -/
def stepJustify
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (dealer : Fin n)
    (encShare : F) (proof : JProof) : Option (ContractState E Digest n) :=
  if st.phase = .dispute then
    match st.activeDispute dealer, st.submissions dealer with
    | some disp, some sub =>
        if st.now ≤ disp.deadline then
          let h := onChainJustifyHash cfg sub dealer disp.disputer encShare
          if cfg.justifySystem.verify ⟨h⟩ proof then
            some { st with
              activeDispute := Function.update st.activeDispute dealer none
              excluded := Function.update st.excluded disp.disputer true }
          else
            none
        else
          none
    | _, _ => none
  else
    none

/-- Transition from Phase 2 (`dispute`) to Phase 3 (`keyDerivation`) or `aborted`
(Protocol 1 Step 3(a)–(b), `main.tex:318–319, 383`): marks every non-submitting participant and
every dealer with an unresolved dispute as excluded, clears disputes, and aborts (slashing
excluded collateral) if fewer than `cfg.minQualified` qualified participants remain. -/
def stepEnterKeyDerivation
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) : Option (ContractState E Digest n) :=
  if st.phase = .dispute then
    let excl' : Fin n → Bool := fun i =>
      st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone
    let stMid : ContractState E Digest n :=
      { st with
        activeDispute := fun _ => none
        excluded := excl' }
    if cfg.minQualified ≤ (qualifiedSet stMid).card then
      some { stMid with phase := .keyDerivation }
    else
      some { stMid with
        phase := .aborted
        collateralHeld := fun i => if excl' i then 0 else st.collateralHeld i }
  else
    none

/-- Phase 3 `derive` transition (Protocol 1 Step 3(d)–(f), `main.tex:321–323, 385`):
verifies phase, sufficient qualified participants, and the `Key Derivation` zk-SNARK `proof`
against `hash(compress(effectiveFirstCommits st))` and `pk`; stores `pk`, slashes collateral of
all excluded participants to `0`, and completes the protocol. -/
def stepDerive [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (pk : E) (proof : DProof) :
    Option (ContractState E Digest n) :=
  if st.phase = .keyDerivation ∧ cfg.minQualified ≤ (qualifiedSet st).card then
    let h := cfg.prim.hashCommits (cfg.prim.compress (effectiveFirstCommits st))
    if cfg.deriveSystem.verify ⟨h, pk⟩ proof then
      some { st with
        phase := .completed
        derivedPK := some pk
        collateralHeld := fun i => if st.excluded i then 0 else st.collateralHeld i }
    else
      none
  else
    none

end ContractTransitions

/-! ### 4. Protocol Invariants, Dispute Accountability & End-to-End Correctness -/

section ContractStateInvariants

variable {F E Comp Digest JProof DProof : Type*} {n : ℕ}

/-- Any accepted `stepDistribute` call enforces exact share and commitment counts (`|S_i| = n - 1`
and `|C_i| = t`) and stores the dealer's submission (`main.tex:291–298`). -/
theorem stepDistribute_spec [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st st' : ContractState E Digest n) (dealer : Fin n)
    (commits : List E) (encShares : List F)
    (hstep : stepDistribute cfg st dealer commits encShares = some st') :
    encShares.length = n - 1 ∧
      commits.length = cfg.threshold ∧
      st'.submissions dealer = some
        { c0 := commits.headD 0
          commitHash := cfg.prim.hashCommits (cfg.prim.compress commits)
          sharesHash := cfg.hashShares encShares } := by
  unfold stepDistribute at hstep
  split_ifs at hstep with hcond
  · cases hstep
    refine ⟨hcond.2.2.1, hcond.2.2.2.1, ?_⟩
    simp

/-- A participant that has already distributed shares cannot call `stepDistribute` a second time
(Protocol 1 Step 1(d)(ii), `main.tex:294`). -/
theorem stepDistribute_no_double [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (dealer : Fin n)
    (sub : ShareSubmission E Digest) (hsub : st.submissions dealer = some sub)
    (commits : List E) (encShares : List F) :
    stepDistribute cfg st dealer commits encShares = none := by
  unfold stepDistribute
  simp [hsub]

/-- Any dealer with an unresolved dispute at the end of Phase 2 is excluded by
`stepEnterKeyDerivation`, and its `effectiveFirstCommit` is zeroed out to `0` (`Infinity`)
(`main.tex:319, 383`). -/
theorem stepEnterKeyDerivation_excludes_unresolved [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st st' : ContractState E Digest n) (dealer : Fin n) (disp : DisputeRecord n)
    (hdisp : st.activeDispute dealer = some disp)
    (hstep : stepEnterKeyDerivation cfg st = some st') :
    st'.excluded dealer = true ∧ effectiveFirstCommit st' dealer = 0 := by
  unfold stepEnterKeyDerivation at hstep
  dsimp only at hstep
  split_ifs at hstep with hphase hquorum
  · cases hstep
    refine ⟨by simp [hdisp], ?_⟩
    simp [effectiveFirstCommit, hdisp]
  · cases hstep
    refine ⟨by simp [hdisp], ?_⟩
    simp [effectiveFirstCommit, hdisp]

/-- **Worst-Case Abort Boundary** (`main.tex:383`): when `cfg.minQualified = n` (the worst case
where threshold equals `n`), even a single excluded participant forces `stepEnterKeyDerivation`
to abort (`st'.phase = .aborted`). -/
theorem stepEnterKeyDerivation_aborts_of_worst_case
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (hmin : cfg.minQualified = n)
    (st st' : ContractState E Digest n) (i : Fin n)
    (hexcl : st.excluded i = true ∨ (st.activeDispute i).isSome ∨ (st.submissions i).isNone)
    (hstep : stepEnterKeyDerivation cfg st = some st') :
    st'.phase = .aborted := by
  unfold stepEnterKeyDerivation at hstep
  dsimp only at hstep
  split_ifs at hstep with hphase hquorum
  · exfalso
    have hnotmem : i ∉ qualifiedSet
        { st with
          activeDispute := fun _ => none
          excluded := fun j =>
            st.excluded j || (st.activeDispute j).isSome || (st.submissions j).isNone } := by
      simp only [qualifiedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hfalse
      rcases hexcl with h1 | h2 | h3
      · simp [h1] at hfalse
      · simp [h2] at hfalse
      · simp [h3] at hfalse
    have hlt : (qualifiedSet
        { st with
          activeDispute := fun _ => none
          excluded := fun j =>
            st.excluded j || (st.activeDispute j).isSome || (st.submissions j).isNone }).card <
        Fintype.card (Fin n) := by
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (by
        intro huniv
        exact hnotmem (huniv ▸ Finset.mem_univ i)))
    simp only [Fintype.card_fin] at hlt
    omega
  · cases hstep
    rfl

/-- On successful `stepDerive`, every non-excluded participant retains its full collateral while
every excluded participant has its collateral slashed to `0` (`main.tex:323, 383, 419`). -/
theorem stepDerive_collateral [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st st' : ContractState E Digest n) (pk : E) (proof : DProof)
    (hstep : stepDerive cfg st pk proof = some st') :
    (∀ i : Fin n, st.excluded i = false → st'.collateralHeld i = st.collateralHeld i) ∧
      (∀ i : Fin n, st.excluded i = true → st'.collateralHeld i = 0) := by
  unfold stepDerive at hstep
  dsimp only at hstep
  split_ifs at hstep with hcond hver
  · cases hstep
    exact ⟨fun i hi => by simp [hi], fun i hi => by simp [hi]⟩

/-- Characterization of `stepJustify` when it succeeds: the returned state clears `dealer`'s
active dispute, marks `disp.disputer` excluded, and preserves `phase`, `now`, `submissions`,
and `collateralHeld`. -/
theorem stepJustify_eq_some_iff
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st st' : ContractState E Digest n) (dealer : Fin n) (encShare : F) (proof : JProof)
    (disp : DisputeRecord n) (sub : ShareSubmission E Digest)
    (hdisp : st.activeDispute dealer = some disp)
    (hsub : st.submissions dealer = some sub)
    (hstep : stepJustify cfg st dealer encShare proof = some st') :
    st' = { st with
      activeDispute := Function.update st.activeDispute dealer none
      excluded := Function.update st.excluded disp.disputer true } := by
  unfold stepJustify at hstep
  split_ifs at hstep with hphase
  · rw [hdisp, hsub] at hstep
    dsimp only at hstep
    split_ifs at hstep with htime hver
    cases hstep
    rfl

/-- Constructor lemma for `stepEnterKeyDerivation` when the quorum `cfg.minQualified` is met. -/
theorem stepEnterKeyDerivation_eq_keyDerivation
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (hphase : st.phase = .dispute)
    (hquorum : cfg.minQualified ≤ (qualifiedSet
      { st with
        activeDispute := fun _ => none
        excluded := fun i =>
          st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone }).card) :
    stepEnterKeyDerivation cfg st = some
      { st with
        phase := .keyDerivation
        activeDispute := fun _ => none
        excluded := fun i =>
          st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone } := by
  unfold stepEnterKeyDerivation
  have hq' : cfg.minQualified ≤ (qualifiedSet
      { st with
        phase := .dispute
        activeDispute := fun _ => none
        excluded := fun i =>
          st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone }).card := by
    simpa [hphase] using hquorum
  simp only [hphase, ↓reduceIte, hq']

/-- Constructor lemma for `stepEnterKeyDerivation` when fewer than `cfg.minQualified`
participants remain qualified, transitioning to `.aborted` and slashing excluded collateral. -/
theorem stepEnterKeyDerivation_eq_aborted
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (hphase : st.phase = .dispute)
    (hquorum : ¬ cfg.minQualified ≤ (qualifiedSet
      { st with
        activeDispute := fun _ => none
        excluded := fun i =>
          st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone }).card) :
    let excl' : Fin n → Bool := fun i =>
      st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone
    stepEnterKeyDerivation cfg st = some
      { st with
        phase := .aborted
        activeDispute := fun _ => none
        excluded := excl'
        collateralHeld := fun i => if excl' i then 0 else st.collateralHeld i } := by
  unfold stepEnterKeyDerivation
  have hq' : ¬ cfg.minQualified ≤ (qualifiedSet
      { st with
        phase := .dispute
        activeDispute := fun _ => none
        excluded := fun i =>
          st.excluded i || (st.activeDispute i).isSome || (st.submissions i).isNone }).card := by
    simpa [hphase] using hquorum
  simp only [hphase, ↓reduceIte, hq']

/-- Constructor lemma for `stepDerive` when the contract is in `.keyDerivation`, the quorum
holds, and the `Key Derivation` verifier accepts the proof. -/
theorem stepDerive_eq_some [Zero E]
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (st : ContractState E Digest n) (pk : E) (proof : DProof)
    (hphase : st.phase = .keyDerivation)
    (hquorum : cfg.minQualified ≤ (qualifiedSet st).card)
    (hver : cfg.deriveSystem.verify
      ⟨cfg.prim.hashCommits (cfg.prim.compress (effectiveFirstCommits st)), pk⟩ proof = true) :
    stepDerive cfg st pk proof = some
      { st with
        phase := .completed
        derivedPK := some pk
        collateralHeld := fun i => if st.excluded i then 0 else st.collateralHeld i } := by
  unfold stepDerive
  simp [hphase, hquorum, hver]

end ContractStateInvariants

section ProtocolSecurity

variable {F E Comp Digest JProof DProof : Type*} {n : ℕ}
variable [Field F] [AddCommGroup E] [Module F E]

/-- **Honest Dealer Dispute Immunity & False-Disputer Exclusion** (`main.tex:336–344`):
suppose dealer `dealer` with keypair `(skDealer, cfg.pk dealer = skDealer • G)` honestly
committed to `(secret, tail)` and encrypted the valid Shamir share `encShare` for `disputer`,
and an active dispute by `disputer` is open within its deadline. Under `justifySystem.Complete`,
the dealer's generated proof `π_J` is accepted by `stepJustify`, clearing the dispute against
`dealer` and marking `disputer` as excluded (`excluded disputer = true`). -/
theorem honest_dealer_justify_succeeds
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (params : Params F (Fin n)) (G : E)
    (hcomp : cfg.justifySystem.Complete (justifyRelation cfg.prim G))
    (heval : ∀ j : Fin n, cfg.evalPoint j = params.point j)
    (st : ContractState E Digest n) (dealer disputer : Fin n)
    (skDealer : F) (hpk : cfg.pk dealer = skDealer • G)
    (secret : F) (tail : Randomness params)
    (hphase : st.phase = .dispute)
    (deadline : ℕ) (hdisp : st.activeDispute dealer = some ⟨disputer, deadline⟩)
    (htime : st.now ≤ deadline)
    (sub : ShareSubmission E Digest) (hsub : st.submissions dealer = some sub)
    (hcommit : sub.commitHash =
      cfg.prim.hashCommits (cfg.prim.compress (List.ofFn (feldmanCommitments G secret tail)))) :
    let commits := List.ofFn (feldmanCommitments G secret tail)
    let encShare := cfg.prim.encryptShare skDealer (cfg.pk disputer) (commits.headD 0)
      (share params tail secret disputer)
    let stmt : JustifyStatement Digest := ⟨onChainJustifyHash cfg sub dealer disputer encShare⟩
    let wit : JustifyWitness F E :=
      ⟨commits, skDealer, cfg.pk dealer, cfg.pk disputer, cfg.evalPoint disputer, encShare⟩
    let proof := cfg.justifySystem.prove stmt wit
    ∃ st' : ContractState E Digest n,
      stepJustify cfg st dealer encShare proof = some st' ∧
        st'.activeDispute dealer = none ∧
        st'.excluded disputer = true ∧
        (dealer ≠ disputer → st'.excluded dealer = st.excluded dealer) := by
  intro commits encShare stmt wit proof
  have hstmt : stmt =
      ⟨cfg.prim.justifyPublicHash commits (skDealer • G) (cfg.pk disputer)
        (params.point disputer) encShare⟩ := by
    simp only [stmt, onChainJustifyHash, CircuitPrimitives.justifyPublicHash_eq, hcommit, hpk,
      heval]
    rfl
  have hwit : wit =
      ⟨commits, skDealer, skDealer • G, cfg.pk disputer, params.point disputer, encShare⟩ := by
    simp only [wit, hpk, heval]
  have hrel : justifyRelation cfg.prim G stmt wit := by
    rw [hstmt, hwit]
    exact justify_complete cfg.prim params G skDealer (cfg.pk disputer) secret tail disputer
  have hver : cfg.justifySystem.verify stmt proof = true := hcomp stmt wit hrel
  refine ⟨{ st with
      activeDispute := Function.update st.activeDispute dealer none
      excluded := Function.update st.excluded disputer true }, ?_, ?_, ?_, ?_⟩
  · unfold stepJustify
    simp only [hphase, ↓reduceIte, hdisp, hsub, htime]
    change (if cfg.justifySystem.verify stmt proof then _ else none) = _
    simp [hver]
  · simp
  · simp
  · intro hne
    simp [hne]

/-- **Dishonest Dealer Detection / Impossibility of Justification** (`main.tex:336–344`):
suppose `G ≠ 0`, the hash and compression primitives are collision-free (injective), and
`justifySystem` is sound for `justifyRelation`. If dealer `dealer` (with `pk = skDealer • G`)
submitted commitments `commits` and an encrypted share `encShare` whose decryption by `disputer`
(with `pk = skDisputer • G`) fails Feldman verification, then `stepJustify` reverts (`= none`)
for EVERY proof `proof : JProof`. -/
theorem dishonest_dealer_justify_fails
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    {G : E} (hG : G ≠ 0)
    (hsound : cfg.justifySystem.Sound (justifyRelation cfg.prim G))
    (hcomp : Function.Injective cfg.prim.compress)
    (hhc : Function.Injective cfg.prim.hashCommits)
    (hhp : Function.Injective cfg.prim.hashJustifyPublic)
    (st : ContractState E Digest n) (dealer disputer : Fin n)
    (skDealer skDisputer : F)
    (hpkDealer : cfg.pk dealer = skDealer • G)
    (hpkDisputer : cfg.pk disputer = skDisputer • G)
    (deadline : ℕ) (hdisp : st.activeDispute dealer = some ⟨disputer, deadline⟩)
    (sub : ShareSubmission E Digest) (hsub : st.submissions dealer = some sub)
    (commits : List E)
    (hcommit : sub.commitHash = cfg.prim.hashCommits (cfg.prim.compress commits))
    (encShare : F)
    (hinvalid :
      (cfg.prim.decryptShare skDisputer (skDealer • G) (commits.headD 0) encShare) • G ≠
        evalPubPolyHorner (cfg.evalPoint disputer) commits)
    (proof : JProof) :
    stepJustify cfg st dealer encShare proof = none := by
  unfold stepJustify
  split_ifs with hphase
  · rw [hdisp, hsub]
    dsimp only
    split_ifs with htime hver
    · exfalso
      obtain ⟨w, hw⟩ := hsound _ proof hver
      have hstmtEq :
          onChainJustifyHash cfg sub dealer disputer encShare =
            cfg.prim.justifyPublicHash commits (skDealer • G) (skDisputer • G)
              (cfg.evalPoint disputer) encShare := by
        simp only [onChainJustifyHash, CircuitPrimitives.justifyPublicHash_eq, hcommit, hpkDealer,
          hpkDisputer]
      rw [hstmtEq] at hw
      exact justify_unsatisfiable_of_invalid_share cfg.prim hG hcomp hhc hhp skDealer skDisputer
        commits (cfg.evalPoint disputer) encShare hinvalid ⟨w, hw⟩
    · rfl
    · rfl
  · rfl

/-- **End-to-End `zkDKG` Protocol Correctness Theorem** (Protocol 1, `main.tex:278–388, 421`):
suppose the `zkDKG` contract transitions to `.completed` via `stepDerive` storing `pk`, under
`deriveSystem.Sound` and collision-free commitment hashing/compression, where:
- the Shamir threshold satisfies `params.threshold + 1 = cfg.threshold ≤ cfg.minQualified`
  (as guaranteed by `dkgThreshold n ≤ dkgMinQualified n`),
- every qualified participant `i ∈ Q = qualifiedSet st` submitted a commitment vector `C i`
  whose constant term matches its on-chain `sub.c0`, and
- every qualified participant `i ∈ Q` gave every member of an authorized coalition `s` a
  Feldman-verified share `shares i j`.

Then:
1. `st'.phase = .completed` and `st'.derivedPK = some pk`,
2. `pk = dkgPublicKey Q C` (the on-chain derived public key equals `H(0) = ∑ i ∈ Q, C_i(0)`),
3. `Q` itself is an authorized reconstruction coalition (`authorized params Q`),
4. every `j ∈ s` has an aggregated share verifying against `dkgAggPublicPoly Q C (params.point j)`,
5. Lagrange reconstruction over `s` yields a distributed private key `sk` satisfying `sk • G = pk`,
6. every qualified participant retains its collateral while every excluded participant is slashed.
-/
theorem zkDKG_end_to_end_correctness
    (cfg : ContractConfig F E Comp Digest JProof DProof n)
    (params : Params F (Fin n)) (G : E)
    (ht : params.threshold + 1 = cfg.threshold)
    (hle : cfg.threshold ≤ cfg.minQualified)
    (hsound : cfg.deriveSystem.Sound (deriveRelation cfg.prim))
    (hcomp : Function.Injective cfg.prim.compress)
    (hhc : Function.Injective cfg.prim.hashCommits)
    (st st' : ContractState E Digest n) (pk : E) (proof : DProof)
    (hstep : stepDerive cfg st pk proof = some st')
    (C : Fin n → Fin (params.threshold + 1) → E)
    (hc0 : ∀ i ∈ qualifiedSet st,
      ∃ sub : ShareSubmission E Digest, st.submissions i = some sub ∧ sub.c0 = C i 0)
    (shares : Fin n → Fin n → F)
    {s : Finset (Fin n)} (hs : authorized params s)
    (hver : ∀ i ∈ qualifiedSet st, ∀ j : s,
      feldmanVerify G (C i) (params.point j) (shares i j)) :
    st'.phase = .completed ∧
      st'.derivedPK = some pk ∧
      pk = dkgPublicKey (qualifiedSet st) C ∧
      authorized params (qualifiedSet st) ∧
      (∀ j : s,
        dkgAggShare (qualifiedSet st) shares j • G =
          dkgAggPublicPoly (qualifiedSet st) C (params.point j)) ∧
      reconstruct params s (fun j : s => dkgAggShare (qualifiedSet st) shares j) • G = pk ∧
      (∀ i ∈ qualifiedSet st, st'.collateralHeld i = st.collateralHeld i) ∧
      (∀ i : Fin n, st.excluded i = true → st'.collateralHeld i = 0) := by
  have hcol := stepDerive_collateral cfg st st' pk proof hstep
  unfold stepDerive at hstep
  dsimp only at hstep
  split_ifs at hstep with hcond hverify
  · cases hstep
    obtain ⟨w, hw⟩ := hsound _ proof hverify
    have hpkRaw : pk = derivePublicKey (effectiveFirstCommits st) :=
      derive_sound_of_injective_hash cfg.prim hcomp hhc (effectiveFirstCommits st) pk w hw
    have heff :
        effectiveFirstCommits st =
          List.ofFn (fun i : Fin n => if i ∈ qualifiedSet st then C i 0 else 0) := by
      unfold effectiveFirstCommits
      congr 1
      funext i
      by_cases hi : i ∈ qualifiedSet st
      · obtain ⟨sub, hsub, hsubc0⟩ := hc0 i hi
        have hexcl : st.excluded i = false := (Finset.mem_filter.mp hi).2.1
        simp [effectiveFirstCommit, hi, hexcl, hsub, hsubc0]
      · simp only [hi, ↓reduceIte, effectiveFirstCommit]
        by_cases hexcl : st.excluded i = true
        · simp [hexcl]
        · have hexclF : st.excluded i = false := Bool.eq_false_iff.mpr hexcl
          have hnone : st.submissions i = none := by
            cases hsub : st.submissions i with
            | none => rfl
            | some sub =>
                exfalso
                exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hexclF, by simp [hsub]⟩)
          simp [hexclF, hnone]
    have hpk : pk = dkgPublicKey (qualifiedSet st) C := by
      rw [hpkRaw, heff, derivePublicKey_qualified]
    refine ⟨rfl, rfl, hpk, ?_, ?_, ?_, ?_, hcol.2⟩
    · change params.threshold + 1 ≤ (qualifiedSet st).card
      rw [ht]
      exact hle.trans hcond.2
    · intro j
      exact dkgAggShare_verify G (qualifiedSet st) C shares (params.point j) j
        (fun i hi => hver i hi j)
    · rw [hpk]
      exact dkg_reconstruct_smul_eq_publicKey params G (qualifiedSet st) C shares hs hver
    · intro i hi
      exact hcol.1 i (Finset.mem_filter.mp hi).2.1

end ProtocolSecurity

/-! ### 5. Dynamic Participation: PoS Sybil-Resistance Stake Lower Bound (`main.tex:259–269`) -/

section DynamicParticipation

/-- **Proof-of-Stake Sybil Cost Lower Bound** (§3.4, `main.tex:266–268`):
suppose `committee` is the elected set of `n` participants, each required to deposit at least
`minStake` tokens, and an adversary seeks sole control of the generated threshold key by
controlling a subset `sybilSet ⊆ committee` of size at least `t`. Then the adversary's total
deposited stake across its identities is at least `t * minStake`. -/
theorem sybil_control_stake_lower_bound {Party : Type*}
    (committee sybilSet : Finset Party) (stake : Party → ℕ) (t minStake : ℕ)
    (hsub : sybilSet ⊆ committee)
    (hmin : ∀ i ∈ committee, minStake ≤ stake i)
    (ht : t ≤ sybilSet.card) :
    t * minStake ≤ ∑ i ∈ sybilSet, stake i := by
  calc
    t * minStake ≤ sybilSet.card * minStake := Nat.mul_le_mul_right minStake ht
    _ = ∑ _i ∈ sybilSet, minStake := by simp
    _ ≤ ∑ i ∈ sybilSet, stake i := Finset.sum_le_sum fun i hi => hmin i (hsub hi)

/-- With the `zkDKG` threshold `t = dkgThreshold n = ⌈(n + 1) / 2⌉`, any adversary controlling
an authorized subset of the `n`-party committee with positive minimum stake `minStake` must lock
strictly more than half of the baseline committee stake `n * minStake` (`main.tex:268, 421`). -/
theorem sybil_control_exceeds_half_baseline_stake {Party : Type*}
    (committee sybilSet : Finset Party) (stake : Party → ℕ) (n minStake : ℕ)
    (hsub : sybilSet ⊆ committee)
    (hmin : ∀ i ∈ committee, minStake ≤ stake i)
    (hpos : 0 < minStake)
    (ht : dkgThreshold n ≤ sybilSet.card) :
    n * minStake < 2 * ∑ i ∈ sybilSet, stake i := by
  have h1 := sybil_control_stake_lower_bound committee sybilSet stake (dkgThreshold n) minStake
    hsub hmin ht
  have h2 : n < 2 * dkgThreshold n := two_mul_dkgThreshold_gt n
  have h3 : n * minStake < (2 * dkgThreshold n) * minStake :=
    Nat.mul_lt_mul_of_pos_right h2 hpos
  calc
    n * minStake < 2 * (dkgThreshold n * minStake) := by simpa [Nat.mul_assoc] using h3
    _ ≤ 2 * ∑ i ∈ sybilSet, stake i := Nat.mul_le_mul_left 2 h1

end DynamicParticipation

end Papers.arxiv_2212_10324
