module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11784.Analysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bandwidth-Bounded CONGEST Message Encoding and Protocol Definitions

Concrete synchronous Broadcast-CONGEST protocols (built on
`Cslib.Distributed.LocalGraph.BroadcastProtocol`, and hence also valid `PortProtocol`s via
`BroadcastProtocol.toPortProtocol`) with explicit `BitVec (5 * b + 10)` messages for the clustering
algorithm (`thm:clustering_theorem`, `thm:main`) and iterated network decomposition (`cor:main`)
of `arXiv:2210.11784`.

## Main definitions

* `Papers.arxiv_2210_11784.ClusterMsg`, `ValidMsg`, `msgBits`, `encodeMsg`, `decodeMsg`,
  `two_pow_lt_two_pow_three_add_four`, `two_pow_lt_two_pow_succ`: `O(b)`-bit (`5 * b + 10` bits)
  message alphabet, bit-width bounds, and round-trip codec into `BitVec (msgBits b)`.
* `Papers.arxiv_2210_11784.ClusterNodeState`, `MatchesForest`: per-node local state and forest
  correspondence invariant.
* `Papers.arxiv_2210_11784.bfsProto`, `stage2A`–`stage2FDown`, `stepProto`, `phaseProto`,
  `clusteringEndo`, `clusteringProtoRaw`, `clusteringProto`: deterministic clustering protocol
  running in `clusteringRounds b ≤ 50 * b ^ 6` rounds.
* `Papers.arxiv_2210_11784.ndProtoRaw`, `ndProto`: deterministic `(b + 1)`-color network
  decomposition protocol running in `ndRounds b ≤ 102 * b ^ 7` rounds.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

/-! ### `O(b)`-bit message alphabet and `BitVec` codec -/

/-- Bit-width of every CONGEST message in a `b`-bit-identifier network: `5 b + 10` bits. -/
@[expose] def msgBits (b : ℕ) : ℕ := 5 * b + 10

/-- Structured message type sent across all stages of the clustering and network-decomposition
protocols. -/
inductive ClusterMsg where
  /-- Silence (no message). -/
  | silent
  /-- Pair `(a, c)` used for BFS `(rootId, senderId)`, red-neighbor detection, subtree-size
  convergecast `(parentId, subSize)`, and proposals `(targetId, subSize)`. -/
  | pair (a c : ℕ)
  /-- Flag `(senderId, flag)` used for top-down proposer propagation and red-tree accept/decline
  broadcast. -/
  | flag (a : ℕ) (f : Bool)
  /-- Triple `(parentId, redSubSize, redSubProp)` used for bottom-up aggregation in red trees. -/
  | triple (a c d : ℕ)
  /-- Acceptance notification `(senderId, rootId, depth)` from a red node to proposing neighbors. -/
  | notifyAcc (a c d : ℕ)
  /-- Decline notification `(senderId)` from a red node to proposing neighbors. -/
  | notifyDec (a : ℕ)
  /-- Top-down acceptance propagation `(senderId, rootId, depth)` inside a rehung blue subtree. -/
  | downAcc (a c d : ℕ)
  /-- Top-down deletion propagation `(senderId)` inside a declined blue subtree. -/
  | downDec (a : ℕ)
  deriving DecidableEq

/-- Bandwidth validity predicate guaranteeing that every field of `m : ClusterMsg` fits inside the
`5 b + 10` bit layout (`a < 2 ^ (b + 1)`, `c < 2 ^ (b + 1)`, `d < 2 ^ (3 * b + 4)`). -/
@[expose] def ValidMsg (b : ℕ) : ClusterMsg → Prop
  | .silent => True
  | .pair a c => a < 2 ^ (b + 1) ∧ c < 2 ^ (b + 1)
  | .flag a _ => a < 2 ^ (b + 1)
  | .triple a c d => a < 2 ^ (b + 1) ∧ c < 2 ^ (b + 1) ∧ d < 2 ^ (3 * b + 4)
  | .notifyAcc a c d => a < 2 ^ (b + 1) ∧ c < 2 ^ (b + 1) ∧ d < 2 ^ (3 * b + 4)
  | .notifyDec a => a < 2 ^ (b + 1)
  | .downAcc a c d => a < 2 ^ (b + 1) ∧ c < 2 ^ (b + 1) ∧ d < 2 ^ (3 * b + 4)
  | .downDec a => a < 2 ^ (b + 1)

/-- Elementary bound `4 * b ^ 3 < 2 ^ (3 * b + 4)` for all `b : ℕ`. -/
theorem four_mul_cube_lt_two_pow (b : ℕ) : 4 * b ^ 3 < 2 ^ (3 * b + 4) := by
  have hb : b < 2 ^ b := Nat.lt_two_pow_self
  have hcb : b ^ 3 < (2 ^ b) ^ 3 := Nat.pow_lt_pow_left hb (by omega)
  have hpow : (2 ^ b) ^ 3 = 2 ^ (3 * b) := by rw [← pow_mul, mul_comm]
  have hshift : 2 ^ (3 * b + 4) = 16 * 2 ^ (3 * b) := by
    rw [pow_add]
    ring
  omega

/-- Elementary bound `2 ^ b < 2 ^ (3 * b + 4)` for all `b : ℕ`. -/
theorem two_pow_lt_two_pow_three_add_four (b : ℕ) : 2 ^ b < 2 ^ (3 * b + 4) :=
  Nat.pow_lt_pow_right (by omega) (by omega)

/-- Elementary bound `2 ^ b < 2 ^ (b + 1)` for all `b : ℕ`. -/
theorem two_pow_lt_two_pow_succ (b : ℕ) : 2 ^ b < 2 ^ (b + 1) :=
  Nat.pow_lt_pow_right (by omega) (by omega)

/-- Mixed-radix packing of `(tag, a, c, d)` into a single natural number below `2 ^ (5 * b + 10)`.
-/
def packFields (b tag a c d : ℕ) : ℕ :=
  tag + 16 * (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d))

/-- Packing bound: valid fields pack strictly below `2 ^ (msgBits b)`. -/
theorem packFields_lt {b tag a c d : ℕ} (ht : tag < 16) (ha : a < 2 ^ (b + 1))
    (hc : c < 2 ^ (b + 1)) (hd : d < 2 ^ (3 * b + 4)) :
    packFields b tag a c d < 2 ^ (msgBits b) := by
  unfold packFields msgBits
  have hW₁_pos : 0 < 2 ^ (b + 1) := Nat.pow_pos (by omega)
  have h1 : c + 2 ^ (b + 1) * d < 2 ^ (b + 1) * 2 ^ (3 * b + 4) := by
    have : c + 2 ^ (b + 1) * d < 2 ^ (b + 1) + 2 ^ (b + 1) * d := by omega
    have h2 : 2 ^ (b + 1) + 2 ^ (b + 1) * d = 2 ^ (b + 1) * (d + 1) := by ring
    have h3 : 2 ^ (b + 1) * (d + 1) ≤ 2 ^ (b + 1) * 2 ^ (3 * b + 4) :=
      Nat.mul_le_mul_left _ hd
    omega
  have h2 : a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d) <
      2 ^ (b + 1) * (2 ^ (b + 1) * 2 ^ (3 * b + 4)) := by
    have ha1 : a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d) <
        2 ^ (b + 1) + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d) := by omega
    have ha2 : 2 ^ (b + 1) + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d) =
        2 ^ (b + 1) * ((c + 2 ^ (b + 1) * d) + 1) := by ring
    have ha3 : 2 ^ (b + 1) * ((c + 2 ^ (b + 1) * d) + 1) ≤
        2 ^ (b + 1) * (2 ^ (b + 1) * 2 ^ (3 * b + 4)) :=
      Nat.mul_le_mul_left _ h1
    omega
  have h3 : tag + 16 * (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) <
      16 * (2 ^ (b + 1) * (2 ^ (b + 1) * 2 ^ (3 * b + 4))) := by
    have ht1 : tag + 16 * (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) <
        16 + 16 * (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) := by omega
    have ht2 : 16 + 16 * (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) =
        16 * ((a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) + 1) := by ring
    have ht3 : 16 * ((a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) + 1) ≤
        16 * (2 ^ (b + 1) * (2 ^ (b + 1) * 2 ^ (3 * b + 4))) :=
      Nat.mul_le_mul_left _ h2
    omega
  have hpow : 16 * (2 ^ (b + 1) * (2 ^ (b + 1) * 2 ^ (3 * b + 4))) = 2 ^ (5 * b + 10) := by
    have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [h16, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  omega

/-- Exact field recovery from `packFields`. -/
theorem unpackFields_packFields {b tag a c d : ℕ} (ht : tag < 16) (ha : a < 2 ^ (b + 1))
    (hc : c < 2 ^ (b + 1)) :
    let n := packFields b tag a c d
    let n₁ := n / 16
    let n₂ := n₁ / 2 ^ (b + 1)
    n % 16 = tag ∧ n₁ % 2 ^ (b + 1) = a ∧ n₂ % 2 ^ (b + 1) = c ∧ n₂ / 2 ^ (b + 1) = d := by
  have hW_pos : 0 < 2 ^ (b + 1) := Nat.pow_pos (by omega)
  have hmod0 : packFields b tag a c d % 16 = tag := by
    unfold packFields
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  have hdiv0 : packFields b tag a c d / 16 = a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d) := by
    unfold packFields
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < 16), Nat.div_eq_of_lt ht, zero_add]
  have hmod1 : (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) % 2 ^ (b + 1) = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv1 : (a + 2 ^ (b + 1) * (c + 2 ^ (b + 1) * d)) / 2 ^ (b + 1) = c + 2 ^ (b + 1) * d := by
    rw [Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt ha, zero_add]
  have hmod2 : (c + 2 ^ (b + 1) * d) % 2 ^ (b + 1) = c := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  have hdiv2 : (c + 2 ^ (b + 1) * d) / 2 ^ (b + 1) = d := by
    rw [Nat.add_mul_div_left _ _ hW_pos, Nat.div_eq_of_lt hc, zero_add]
  dsimp only
  rw [hmod0, hdiv0, hmod1, hdiv1, hmod2, hdiv2]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Encode a `ClusterMsg` into a `(5 b + 10)`-bit vector `BitVec (msgBits b)`. -/
def encodeMsg (b : ℕ) : ClusterMsg → BitVec (msgBits b)
  | .silent => BitVec.ofNat (msgBits b) (packFields b 0 0 0 0)
  | .pair a c => BitVec.ofNat (msgBits b) (packFields b 1 a c 0)
  | .flag a false => BitVec.ofNat (msgBits b) (packFields b 2 a 0 0)
  | .flag a true => BitVec.ofNat (msgBits b) (packFields b 3 a 0 0)
  | .triple a c d => BitVec.ofNat (msgBits b) (packFields b 4 a c d)
  | .notifyAcc a c d => BitVec.ofNat (msgBits b) (packFields b 5 a c d)
  | .notifyDec a => BitVec.ofNat (msgBits b) (packFields b 6 a 0 0)
  | .downAcc a c d => BitVec.ofNat (msgBits b) (packFields b 7 a c d)
  | .downDec a => BitVec.ofNat (msgBits b) (packFields b 8 a 0 0)

/-- Decode a `(5 b + 10)`-bit vector `BitVec (msgBits b)` back to `ClusterMsg`. -/
def decodeMsg (b : ℕ) (bv : BitVec (msgBits b)) : ClusterMsg :=
  let n := bv.toNat
  let tag := n % 16
  let n₁ := n / 16
  let a := n₁ % 2 ^ (b + 1)
  let n₂ := n₁ / 2 ^ (b + 1)
  let c := n₂ % 2 ^ (b + 1)
  let d := n₂ / 2 ^ (b + 1)
  match tag with
  | 0 => .silent
  | 1 => .pair a c
  | 2 => .flag a false
  | 3 => .flag a true
  | 4 => .triple a c d
  | 5 => .notifyAcc a c d
  | 6 => .notifyDec a
  | 7 => .downAcc a c d
  | 8 => .downDec a
  | _ => .silent

/-- Exact round-trip property: `decodeMsg b (encodeMsg b m) = m` for every `ValidMsg b m`. -/
theorem decodeMsg_encodeMsg {b : ℕ} {m : ClusterMsg} (hm : ValidMsg b m) :
    decodeMsg b (encodeMsg b m) = m := by
  have h0₁ : 0 < 2 ^ (b + 1) := Nat.pow_pos (by omega)
  have h0₂ : 0 < 2 ^ (3 * b + 4) := Nat.pow_pos (by omega)
  cases m with
  | silent =>
    have hlt := packFields_lt (b := b) (by omega : 0 < 16) h0₁ h0₁ h0₂
    have hto : (BitVec.ofNat (msgBits b) (packFields b 0 0 0 0)).toNat = packFields b 0 0 0 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (d := 0) (by omega : 0 < 16) h0₁ h0₁
    simp only [encodeMsg, decodeMsg, hto, hup.1]
  | pair a c =>
    obtain ⟨ha, hc⟩ := hm
    have hlt := packFields_lt (b := b) (by omega : 1 < 16) ha hc h0₂
    have hto : (BitVec.ofNat (msgBits b) (packFields b 1 a c 0)).toNat = packFields b 1 a c 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (d := 0) (by omega : 1 < 16) ha hc
    simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1, hup.2.2.1]
  | flag a f =>
    cases f with
    | false =>
      have hlt := packFields_lt (b := b) (by omega : 2 < 16) hm h0₁ h0₂
      have hto :
          (BitVec.ofNat (msgBits b) (packFields b 2 a 0 0)).toNat = packFields b 2 a 0 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hup := unpackFields_packFields (b := b) (c := 0) (d := 0) (by omega : 2 < 16) hm h0₁
      simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1]
    | true =>
      have hlt := packFields_lt (b := b) (by omega : 3 < 16) hm h0₁ h0₂
      have hto :
          (BitVec.ofNat (msgBits b) (packFields b 3 a 0 0)).toNat = packFields b 3 a 0 0 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have hup := unpackFields_packFields (b := b) (c := 0) (d := 0) (by omega : 3 < 16) hm h0₁
      simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1]
  | triple a c d =>
    obtain ⟨ha, hc, hd⟩ := hm
    have hlt := packFields_lt (b := b) (by omega : 4 < 16) ha hc hd
    have hto : (BitVec.ofNat (msgBits b) (packFields b 4 a c d)).toNat = packFields b 4 a c d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (d := d) (by omega : 4 < 16) ha hc
    simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1, hup.2.2.1, hup.2.2.2]
  | notifyAcc a c d =>
    obtain ⟨ha, hc, hd⟩ := hm
    have hlt := packFields_lt (b := b) (by omega : 5 < 16) ha hc hd
    have hto : (BitVec.ofNat (msgBits b) (packFields b 5 a c d)).toNat = packFields b 5 a c d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (d := d) (by omega : 5 < 16) ha hc
    simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1, hup.2.2.1, hup.2.2.2]
  | notifyDec a =>
    have hlt := packFields_lt (b := b) (by omega : 6 < 16) hm h0₁ h0₂
    have hto : (BitVec.ofNat (msgBits b) (packFields b 6 a 0 0)).toNat = packFields b 6 a 0 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (c := 0) (d := 0) (by omega : 6 < 16) hm h0₁
    simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1]
  | downAcc a c d =>
    obtain ⟨ha, hc, hd⟩ := hm
    have hlt := packFields_lt (b := b) (by omega : 7 < 16) ha hc hd
    have hto : (BitVec.ofNat (msgBits b) (packFields b 7 a c d)).toNat = packFields b 7 a c d := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (d := d) (by omega : 7 < 16) ha hc
    simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1, hup.2.2.1, hup.2.2.2]
  | downDec a =>
    have hlt := packFields_lt (b := b) (by omega : 8 < 16) hm h0₁ h0₂
    have hto : (BitVec.ofNat (msgBits b) (packFields b 8 a 0 0)).toNat = packFields b 8 a 0 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have hup := unpackFields_packFields (b := b) (c := 0) (d := 0) (by omega : 8 < 16) hm h0₁
    simp only [encodeMsg, decodeMsg, hto, hup.1, hup.2.1]

/-! ### Multiset message aggregation helpers -/

/-- Local commutativity instance for `pickMinPair`. -/
local instance instStdCommutativePickMinPairMsg : Std.Commutative pickMinPair :=
  ⟨pickMinPair_comm⟩

/-- Local associativity instance for `pickMinPair`. -/
local instance instStdAssociativePickMinPairMsg : Std.Associative pickMinPair :=
  ⟨pickMinPair_assoc⟩

/-- Extract `(a, c)` from `ClusterMsg.pair a c`, returning `none` for other messages. -/
@[expose] def extractPair : ClusterMsg → Option (ℕ × ℕ)
  | .pair a c => some (a, c)
  | _ => none

/-- `extractPair` on `ClusterMsg.pair a c`. -/
theorem extractPair_pair (a c : ℕ) : extractPair (ClusterMsg.pair a c) = some (a, c) := rfl

/-- `extractPair` on `ClusterMsg.silent`. -/
theorem extractPair_silent : extractPair ClusterMsg.silent = none := rfl

/-- Fold `pickMinPair` over all `ClusterMsg.pair` entries in a multiset of messages. -/
@[expose] def foldMinPair (msgs : Multiset ClusterMsg) : Option (ℕ × ℕ) :=
  (msgs.map extractPair).fold pickMinPair none

/-- Folding characterization of `foldMinPair`. -/
theorem foldMinPair_eq_fold (msgs : Multiset ClusterMsg) :
    foldMinPair msgs = (msgs.map extractPair).fold pickMinPair none := rfl

/-- Check whether `ClusterMsg.flag pid true` occurs in `msgs`. -/
@[expose] def hasFlagTrue (pid : ℕ) (msgs : Multiset ClusterMsg) : Bool :=
  decide (ClusterMsg.flag pid true ∈ msgs)

/-- Characterization of `hasFlagTrue pid msgs = true`. -/
theorem hasFlagTrue_eq_true_iff (pid : ℕ) (msgs : Multiset ClusterMsg) :
    hasFlagTrue pid msgs = true ↔ ClusterMsg.flag pid true ∈ msgs := by
  simp only [hasFlagTrue, decide_eq_true_eq]

/-- Sum of `sz` over all `ClusterMsg.pair target sz` entries with `target = pid`. -/
@[expose] def sumPairsFor (pid : ℕ) (msgs : Multiset ClusterMsg) : ℕ :=
  (msgs.map fun m => match m with | .pair a c => if a = pid then c else 0 | _ => 0).sum

/-- Mapped-sum characterization of `sumPairsFor`. -/
theorem sumPairsFor_map {V : Type*} (s : Multiset V) (pid : ℕ) (f : V → ClusterMsg) :
    sumPairsFor pid (s.map f) =
      (s.map fun w => match f w with | .pair a c => if a = pid then c else 0 | _ => 0).sum := by
  simp only [sumPairsFor, Multiset.map_map, Function.comp_def]

/-- Sum of `c` over all `ClusterMsg.triple target c d` entries with `target = pid`. -/
@[expose] def sumTripleFst (pid : ℕ) (msgs : Multiset ClusterMsg) : ℕ :=
  (msgs.map fun m => match m with | .triple a c _ => if a = pid then c else 0 | _ => 0).sum

/-- Mapped-sum characterization of `sumTripleFst`. -/
theorem sumTripleFst_map {V : Type*} (s : Multiset V) (pid : ℕ) (f : V → ClusterMsg) :
    sumTripleFst pid (s.map f) =
      (s.map fun w => match f w with | .triple a c _ => if a = pid then c else 0 | _ => 0).sum := by
  simp only [sumTripleFst, Multiset.map_map, Function.comp_def]

/-- Sum of `d` over all `ClusterMsg.triple target c d` entries with `target = pid`. -/
@[expose] def sumTripleSnd (pid : ℕ) (msgs : Multiset ClusterMsg) : ℕ :=
  (msgs.map fun m => match m with | .triple a _ d => if a = pid then d else 0 | _ => 0).sum

/-- Mapped-sum characterization of `sumTripleSnd`. -/
theorem sumTripleSnd_map {V : Type*} (s : Multiset V) (pid : ℕ) (f : V → ClusterMsg) :
    sumTripleSnd pid (s.map f) =
      (s.map fun w => match f w with | .triple a _ d => if a = pid then d else 0 | _ => 0).sum := by
  simp only [sumTripleSnd, Multiset.map_map, Function.comp_def]

/-- Extract `(rootId, depth)` from `ClusterMsg.notifyAcc wid rid dep` when `a = wid`. -/
@[expose] def extractNotifyAcc (wid : ℕ) : ClusterMsg → Option (ℕ × ℕ)
  | .notifyAcc a rid dep => if a = wid then some (rid, dep) else none
  | _ => none

/-- `extractNotifyAcc` on matching `notifyAcc`. -/
theorem extractNotifyAcc_notifyAcc_eq (wid rid dep : ℕ) :
    extractNotifyAcc wid (ClusterMsg.notifyAcc wid rid dep) = some (rid, dep) := by
  simp [extractNotifyAcc]

/-- `extractNotifyAcc` on non-matching `notifyAcc`. -/
theorem extractNotifyAcc_notifyAcc_ne {wid a : ℕ} (h : a ≠ wid) (rid dep : ℕ) :
    extractNotifyAcc wid (ClusterMsg.notifyAcc a rid dep) = none := by
  simp [extractNotifyAcc, h]

/-- `extractNotifyAcc` on `notifyDec`. -/
theorem extractNotifyAcc_notifyDec (wid a : ℕ) :
    extractNotifyAcc wid (ClusterMsg.notifyDec a) = none := rfl

/-- `extractNotifyAcc` on `silent`. -/
theorem extractNotifyAcc_silent (wid : ℕ) :
    extractNotifyAcc wid ClusterMsg.silent = none := rfl

/-- Decode the red-neighbor accept/decline notification from neighbor `wid`. -/
@[expose] def findNotify (wid : ℕ) (msgs : Multiset ClusterMsg) : Option (Option (ℕ × ℕ)) :=
  if ClusterMsg.notifyDec wid ∈ msgs then some none
  else ((msgs.map (extractNotifyAcc wid)).fold pickMinPair none).map some

/-- `findNotify` when a decline notification `notifyDec wid` is present. -/
theorem findNotify_of_mem_notifyDec {wid : ℕ} {msgs : Multiset ClusterMsg}
    (h : ClusterMsg.notifyDec wid ∈ msgs) : findNotify wid msgs = some none := by
  simp [findNotify, h]

/-- `findNotify` when no decline notification `notifyDec wid` is present. -/
theorem findNotify_of_notMem_notifyDec {wid : ℕ} {msgs : Multiset ClusterMsg}
    (h : ClusterMsg.notifyDec wid ∉ msgs) :
    findNotify wid msgs = ((msgs.map (extractNotifyAcc wid)).fold pickMinPair none).map some := by
  simp [findNotify, h]

/-- Extract `(rootId, depth)` from `ClusterMsg.downAcc pid rid dep` when `a = pid`. -/
@[expose] def extractDownAcc (pid : ℕ) : ClusterMsg → Option (ℕ × ℕ)
  | .downAcc a rid dep => if a = pid then some (rid, dep) else none
  | _ => none

/-- `extractDownAcc` on matching `downAcc`. -/
theorem extractDownAcc_downAcc_eq (pid rid dep : ℕ) :
    extractDownAcc pid (ClusterMsg.downAcc pid rid dep) = some (rid, dep) := by
  simp [extractDownAcc]

/-- `extractDownAcc` on non-matching `downAcc`. -/
theorem extractDownAcc_downAcc_ne {pid a : ℕ} (h : a ≠ pid) (rid dep : ℕ) :
    extractDownAcc pid (ClusterMsg.downAcc a rid dep) = none := by
  simp [extractDownAcc, h]

/-- `extractDownAcc` on `downDec`. -/
theorem extractDownAcc_downDec (pid a : ℕ) :
    extractDownAcc pid (ClusterMsg.downDec a) = none := rfl

/-- `extractDownAcc` on `silent`. -/
theorem extractDownAcc_silent (pid : ℕ) :
    extractDownAcc pid ClusterMsg.silent = none := rfl

/-- Decode the top-down accept/delete propagation from old parent `pid`. -/
@[expose] def findDown (pid : ℕ) (msgs : Multiset ClusterMsg) : Option (Option (ℕ × ℕ)) :=
  if ClusterMsg.downDec pid ∈ msgs then some none
  else ((msgs.map (extractDownAcc pid)).fold pickMinPair none).map some

/-- `findDown` when a deletion message `downDec pid` is present. -/
theorem findDown_of_mem_downDec {pid : ℕ} {msgs : Multiset ClusterMsg}
    (h : ClusterMsg.downDec pid ∈ msgs) : findDown pid msgs = some none := by
  simp [findDown, h]

/-- `findDown` when no deletion message `downDec pid` is present. -/
theorem findDown_of_notMem_downDec {pid : ℕ} {msgs : Multiset ClusterMsg}
    (h : ClusterMsg.downDec pid ∉ msgs) :
    findDown pid msgs = ((msgs.map (extractDownAcc pid)).fold pickMinPair none).map some := by
  simp [findDown, h]

/-! ### Per-node local state and forest-correspondence predicate -/

/-- Local state held by each node during the clustering and network-decomposition CONGEST
protocols. -/
structure ClusterNodeState where
  /-- Unique `b`-bit identifier of this node. -/
  nodeId : ℕ
  /-- Whether this node is currently alive (`∈ V(F)`). -/
  alive : Bool
  /-- Whether this node has joined the BFS forest `F_0`. -/
  inTree : Bool
  /-- Identifier of the root of this node's current tree. -/
  rootId : ℕ
  /-- Identifier of this node's current parent (`none` at a root). -/
  parentId : Option ℕ
  /-- Distance from this node to its current root in the forest. -/
  depth : ℕ
  /-- Saved step-start flag: whether this node was blue at the start of the current step. -/
  wasBlue : Bool
  /-- Saved step-start depth used for top-down propagation in Stage 2F. -/
  oldDepth : ℕ
  /-- Saved step-start parent ID used for top-down propagation in Stage 2F. -/
  oldParentId : Option ℕ
  /-- Minimum-ID red neighbor `(rootId, nbrId)` detected in Stage 2A. -/
  bestRedNbr : Option (ℕ × ℕ)
  /-- Whether any ancestor (including self) has a red neighbor (Stage 2B). -/
  ancHasRedAdj : Bool
  /-- Whether this node belongs to `V_j^{propose}` (Stage 2B). -/
  isProposer : Bool
  /-- Subtree size `|V(T_u)|` computed bottom-up in Stage 2C. -/
  subSize : ℕ
  /-- Red subtree vertex count aggregated bottom-up in Stage 2E. -/
  redSubSize : ℕ
  /-- Red subtree proposed-weight sum aggregated bottom-up in Stage 2E. -/
  redSubProp : ℕ
  /-- Red tree accept/decline decision broadcast top-down in Stage 2E. -/
  accepted : Bool
  /-- Top-down rehang/delete decision propagated in Stage 2F (`none`: unaffected, `some none`:
  deleted, `some (some (rid, dep))`: rehung to root `rid` at depth `dep`). -/
  propOutcome : Option (Option (ℕ × ℕ))
  /-- Assigned network-decomposition color (`none` while uncolored; used by `ndProto`). -/
  ndColor : Option ℕ

/-- Initial local state for a node with input `(nodeId, active)`. -/
@[expose] def initNodeState (x : ℕ × Bool) : ClusterNodeState where
  nodeId := x.1
  alive := x.2
  inTree := x.2
  rootId := x.1
  parentId := none
  depth := 0
  wasBlue := false
  oldDepth := 0
  oldParentId := none
  bestRedNbr := none
  ancHasRedAdj := false
  isProposer := false
  subSize := 1
  redSubSize := 1
  redSubProp := 0
  accepted := false
  propOutcome := none
  ndColor := none

/-- Agreement predicate between a combinatorial forest `F : ForestState V` and a distributed node
state assignment `s : V → ClusterNodeState` under identifier map `id : V → ℕ`. -/
structure MatchesForest {V : Type*} (id : V → ℕ) (F : ForestState V)
    (s : V → ClusterNodeState) : Prop where
  /-- Every node stores its own identifier `id u`. -/
  nodeId_eq : ∀ u, (s u).nodeId = id u
  /-- Every node's `alive` flag matches `F.alive u`. -/
  alive_eq : ∀ u, (s u).alive = F.alive u
  /-- Every alive node stores `id (F.root u)`. -/
  rootId_eq : ∀ u, F.alive u = true → (s u).rootId = id (F.root u)
  /-- Every alive node stores `(F.parent u).map id`. -/
  parentId_eq : ∀ u, F.alive u = true → (s u).parentId = (F.parent u).map id
  /-- Every alive node stores `F.depth u`. -/
  depth_eq : ∀ u, F.alive u = true → (s u).depth = F.depth u

/-! ### Micro-stage Broadcast-CONGEST protocols and exact round counts -/

/-- Stage 1 (`D = 4 b³` rounds): synchronous BFS forest construction from roots (`parentId = none`).
-/
@[expose] def bfsProto : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send r s :=
    if r = 0 then
      if s.alive && s.parentId.isNone then ClusterMsg.pair s.nodeId s.nodeId
      else ClusterMsg.silent
    else
      if s.alive && s.inTree then ClusterMsg.pair s.rootId s.nodeId
      else ClusterMsg.silent
  recv r s msgs :=
    if r = 0 then
      if s.alive && s.parentId.isNone then
        { s with inTree := true, rootId := s.nodeId, parentId := none, depth := 0 }
      else if s.alive then
        match foldMinPair msgs with
        | some (rid, wid) =>
          { s with inTree := true, rootId := rid, parentId := some wid, depth := 1 }
        | none => { s with inTree := false }
      else { s with inTree := false }
    else
      if s.alive && !s.inTree then
        match foldMinPair msgs with
        | some (rid, wid) =>
          { s with inTree := true, rootId := rid, parentId := some wid, depth := r + 1 }
        | none => s
      else s
  output s := s

/-- Stage 2A (`1` round): red nodes broadcast `(rootId, nodeId)`; every node detects its minimum-ID
red neighbor and initializes step-local scratch fields. -/
@[expose] def stage2A (i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send _ s :=
    if s.alive && !(s.rootId.testBit i) then ClusterMsg.pair s.rootId s.nodeId
    else ClusterMsg.silent
  recv _ s msgs :=
    let best := foldMinPair msgs
    let blue := s.alive && s.rootId.testBit i
    { s with
      wasBlue := blue
      oldDepth := s.depth
      oldParentId := s.parentId
      bestRedNbr := best
      ancHasRedAdj := if s.depth == 0 then best.isSome else false
      isProposer := if s.depth == 0 then best.isSome else false
      subSize := 1
      propOutcome := none }
  output s := s

/-- Stage 2B (`D` rounds): top-down propagation in blue trees to identify `V_j^{propose}`. -/
@[expose] def stage2B (i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send r s :=
    if s.alive && s.rootId.testBit i && s.depth == r then
      ClusterMsg.flag s.nodeId s.ancHasRedAdj
    else ClusterMsg.silent
  recv r s msgs :=
    if s.alive && s.rootId.testBit i && s.depth == r + 1 then
      match s.parentId with
      | some pid =>
        let parentAnc := hasFlagTrue pid msgs
        { s with
          isProposer := !parentAnc && s.bestRedNbr.isSome
          ancHasRedAdj := parentAnc || s.bestRedNbr.isSome }
      | none => s
    else s
  output s := s

/-- Stage 2C (`D` rounds): bottom-up convergecast in blue trees computing subtree sizes `|V(T_u)|`.
-/
@[expose] def stage2C (b i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send r s :=
    let d := phaseDepthBound b - r
    if s.alive && s.rootId.testBit i && s.depth == d then
      match s.parentId with
      | some pid => ClusterMsg.pair pid s.subSize
      | none => ClusterMsg.silent
    else ClusterMsg.silent
  recv r s msgs :=
    let d := phaseDepthBound b - r
    if s.alive && s.rootId.testBit i && s.depth + 1 == d then
      { s with subSize := s.subSize + sumPairsFor s.nodeId msgs }
    else s
  output s := s

/-- Stage 2D (`1` round): proposers send their subtree size to their chosen red neighbor, and red
nodes initialize bottom-up aggregation fields. -/
@[expose] def stage2D (i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send _ s :=
    if s.alive && s.rootId.testBit i && s.isProposer then
      match s.bestRedNbr with
      | some (_, wid) => ClusterMsg.pair wid s.subSize
      | none => ClusterMsg.silent
    else ClusterMsg.silent
  recv _ s msgs :=
    { s with redSubSize := 1, redSubProp := sumPairsFor s.nodeId msgs }
  output s := s

/-- Stage 2E-up (`D` rounds): bottom-up convergecast in red trees computing `|V(T)|` and
`∑ |V(T_v)|`. -/
@[expose] def stage2EUp (b i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send r s :=
    let d := phaseDepthBound b - r
    if s.alive && !(s.rootId.testBit i) && s.depth == d then
      match s.parentId with
      | some pid => ClusterMsg.triple pid s.redSubSize s.redSubProp
      | none => ClusterMsg.silent
    else ClusterMsg.silent
  recv r s msgs :=
    let d := phaseDepthBound b - r
    if s.alive && !(s.rootId.testBit i) && s.depth + 1 == d then
      { s with
        redSubSize := s.redSubSize + sumTripleFst s.nodeId msgs
        redSubProp := s.redSubProp + sumTripleSnd s.nodeId msgs }
    else s
  output s := s

/-- Stage 2E-down (`D` rounds): red roots decide grow/decline and broadcast the decision top-down
to all nodes in their red tree. -/
@[expose] def stage2EDown (b i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send r s :=
    if s.alive && !(s.rootId.testBit i) && s.depth == r then
      let dec := if r = 0 then decide (s.redSubSize ≤ 2 * b * s.redSubProp) else s.accepted
      ClusterMsg.flag s.nodeId dec
    else ClusterMsg.silent
  recv r s msgs :=
    if s.alive && !(s.rootId.testBit i) then
      if r = 0 && s.depth == 0 then
        { s with accepted := decide (s.redSubSize ≤ 2 * b * s.redSubProp) }
      else if s.depth == r + 1 then
        match s.parentId with
        | some pid => { s with accepted := hasFlagTrue pid msgs }
        | none => s
      else s
    else s
  output s := s

/-- Stage 2F-notify (`1` round): red nodes notify adjacent blue proposers of accept/decline and
their `(rootId, depth)`. -/
@[expose] def stage2FNotify (i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send _ s :=
    if s.alive && !(s.rootId.testBit i) then
      if s.accepted then ClusterMsg.notifyAcc s.nodeId s.rootId s.depth
      else ClusterMsg.notifyDec s.nodeId
    else ClusterMsg.silent
  recv _ s msgs :=
    if s.alive && s.rootId.testBit i && s.isProposer then
      match s.bestRedNbr with
      | some (_, wid) =>
        match findNotify wid msgs with
        | some (some (rid, dep)) =>
          { s with
            rootId := rid
            parentId := some wid
            depth := dep + 1
            propOutcome := some (some (rid, dep + 1)) }
        | some none =>
          { s with alive := false, propOutcome := some none }
        | none => s
      | none => s
    else s
  output s := s

/-- Stage 2F-down (`D` rounds): top-down propagation of rehang/delete outcomes along old blue
trees. -/
@[expose] def stage2FDown : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send r s :=
    if s.wasBlue && s.oldDepth == r then
      match s.propOutcome with
      | none => ClusterMsg.silent
      | some none => ClusterMsg.downDec s.nodeId
      | some (some (rid, dep)) => ClusterMsg.downAcc s.nodeId rid dep
    else ClusterMsg.silent
  recv r s msgs :=
    if s.wasBlue && s.oldDepth == r + 1 then
      match s.oldParentId with
      | some pid =>
        match findDown pid msgs with
        | some none => { s with alive := false, propOutcome := some none }
        | some (some (rid, pdep)) =>
          { s with
            alive := true
            rootId := rid
            depth := pdep + 1
            propOutcome := some (some (rid, pdep + 1)) }
        | none => s
      | none => s
    else s
  output s := s

/-! ### Composed step, phase, clustering, and network-decomposition protocols -/

/-- Number of CONGEST rounds in one growing/deletion step: `5 D + 3 = 20 b³ + 3`. -/
@[expose] def stepRounds (b : ℕ) : ℕ :=
  1 + phaseDepthBound b + phaseDepthBound b + 1 + phaseDepthBound b + phaseDepthBound b + 1 +
    phaseDepthBound b

/-- `stepRounds b` is always positive. -/
theorem stepRounds_pos (b : ℕ) : 0 < stepRounds b := by
  unfold stepRounds; omega

/-- Right-associated decomposition of `stepRounds b` matching the 8 micro-stages of `stepProto`. -/
theorem stepRounds_eq_nested (b : ℕ) :
    stepRounds b =
      1 + (phaseDepthBound b + (phaseDepthBound b +
        (1 + (phaseDepthBound b + (phaseDepthBound b + (1 + phaseDepthBound b)))))) := by
  unfold stepRounds; omega

/-- Number of CONGEST rounds in one full phase: `D + t · (5 D + 3)`. -/
@[expose] def phaseRounds (b : ℕ) : ℕ :=
  phaseDepthBound b + phaseSteps b * stepRounds b

/-- For `b ≥ 1`, `phaseRounds b` is positive. -/
theorem phaseRounds_pos {b : ℕ} (hb : 1 ≤ b) : 0 < phaseRounds b := by
  have hD : 1 ≤ phaseDepthBound b := phaseDepthBound_pos hb
  unfold phaseRounds; omega

/-- Total number of CONGEST rounds for the `b`-phase low-diameter clustering algorithm. -/
@[expose] def clusteringRounds (b : ℕ) : ℕ :=
  b * phaseRounds b

/-- At `b = 0`, `clusteringRounds 0 = 0`. -/
theorem clusteringRounds_zero : clusteringRounds 0 = 0 := rfl

/-- Total number of CONGEST rounds for the `(b + 1)`-color network decomposition algorithm. -/
@[expose] def ndRounds (b : ℕ) : ℕ :=
  (b + 1) * (clusteringRounds b + 1)

/-- Explicit polynomial round bound for clustering: `clusteringRounds b ≤ 50 * b ^ 6` for all `b`.
-/
theorem clusteringRounds_le (b : ℕ) : clusteringRounds b ≤ 50 * b ^ 6 := by
  unfold clusteringRounds phaseRounds stepRounds
  rw [phaseDepthBound_eq_four_mul_cube, phaseSteps_eq_two_mul_sq]
  rcases b with _ | b
  · simp
  · have h1 : (b + 1) ^ 3 ≤ (b + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (b + 1) ^ 4 ≤ (b + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith

/-- Explicit polynomial round bound for network decomposition: `ndRounds b ≤ 102 * b ^ 7` for all
`b ≥ 1`. -/
theorem ndRounds_le {b : ℕ} (hb : 1 ≤ b) : ndRounds b ≤ 102 * b ^ 7 := by
  have hc := clusteringRounds_le b
  have hb6 : 1 ≤ b ^ 6 := Nat.one_le_pow 6 b (by omega)
  have h1 : (b + 1) * (clusteringRounds b + 1) ≤ (2 * b) * (50 * b ^ 6 + b ^ 6) := by
    apply Nat.mul_le_mul <;> omega
  have h2 : (2 * b) * (50 * b ^ 6 + b ^ 6) = 102 * b ^ 7 := by ring
  unfold ndRounds
  omega

/-- Composed one-step protocol (`stepRounds b = 5 D + 3` rounds) executing Stages 2A through 2F. -/
@[expose] def stepProto (b i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState :=
  let D := phaseDepthBound b
  seqEndo (stage2A i) 1
    (seqEndo (stage2B i) D
      (seqEndo (stage2C b i) D
        (seqEndo (stage2D i) 1
          (seqEndo (stage2EUp b i) D
            (seqEndo (stage2EDown b i) D
              (seqEndo (stage2FNotify i) 1 stage2FDown))))))

/-- Composed one-phase protocol (`phaseRounds b` rounds): `D`-round BFS followed by `2 b²` steps of
`stepProto b i`. -/
@[expose] def phaseProto (b i : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState :=
  seqEndo bfsProto (phaseDepthBound b)
    (iterEndo (fun _ => stepProto b i) (stepRounds b))

/-- Endomorphism executing phases `0, 1, …, b - 1` sequentially (`clusteringRounds b` rounds). -/
@[expose] def clusteringEndo (b : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState :=
  iterEndo (fun i => phaseProto b i) (phaseRounds b)

/-- Unencoded clustering protocol taking input `(id, active)` and outputting `Option ℕ` (`some rid`
for clustered nodes, `none` for unclustered nodes). -/
@[expose] def clusteringProtoRaw (b : ℕ) :
    BroadcastProtocol (ℕ × Bool) ClusterNodeState ClusterMsg (Option ℕ) where
  init := initNodeState
  send := (clusteringEndo b).send
  recv := (clusteringEndo b).recv
  output s := if s.alive then some s.rootId else none

/-- Bandwidth-bounded Broadcast-CONGEST clustering protocol with explicit `BitVec (5 * b + 10)`
messages, taking input `(id, active)` and outputting `Option ℕ`. -/
@[expose] def clusteringProto (b : ℕ) :
    BroadcastProtocol (ℕ × Bool) ClusterNodeState (BitVec (msgBits b)) (Option ℕ) :=
  encodeProtocol (clusteringProtoRaw b) (msgBits b) (encodeMsg b) (decodeMsg b)

/-- Round-trip execution of `clusteringProto b` agrees with `clusteringProtoRaw b` whenever every
transmitted message satisfies `ValidMsg b`. -/
theorem clusteringProto_run_eq_raw {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℕ) (inp : V → ℕ × Bool) (T : ℕ)
    (hvalid : ∀ r < T, ∀ v,
      ValidMsg b ((clusteringProtoRaw b).send r ((clusteringProtoRaw b).state G inp r v)))
    (u : V) :
    (clusteringProto b).run G inp T u = (clusteringProtoRaw b).run G inp T u :=
  encodeProtocol_run (clusteringProtoRaw b) (msgBits b) (encodeMsg b) (decodeMsg b) inp
    (fun r hr v => decodeMsg_encodeMsg (hvalid r hr v)) u

/-- Full-graph Broadcast-CONGEST clustering protocol taking only each node's `b`-bit identifier
`id : ℕ` (`active = true` everywhere) with `BitVec (5 * b + 10)` messages. -/
@[expose] def clusteringProtoOfId (b : ℕ) :
    BroadcastProtocol ℕ ClusterNodeState (BitVec (msgBits b)) (Option ℕ) :=
  (clusteringProto b).comapInput fun id => (id, true)

/-- Execution of `clusteringProtoOfId b` equals `clusteringProto b` with all nodes active. -/
theorem clusteringProtoOfId_run_eq_clusteringProto {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : ℕ) (id : V → ℕ) (T : ℕ) (u : V) :
    (clusteringProtoOfId b).run G id T u =
      (clusteringProto b).run G (fun v => (id v, true)) T u := by
  rw [clusteringProtoOfId, BroadcastProtocol.comapInput_run]; rfl

/-- One silent local-update round finalizing color class `k` in network decomposition: nodes newly
clustered in iteration `k` receive color `some k` and become inactive; remaining uncolored nodes
reset to `alive = true, parentId = none, rootId = nodeId, depth = 0`. -/
@[expose] def ndFinalizeRound (k : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState where
  init s := s
  send _ _ := ClusterMsg.silent
  recv _ s _ :=
    match s.ndColor with
    | some c => { s with alive := false, inTree := false, ndColor := some c }
    | none =>
      if s.alive then
        { s with alive := false, inTree := false, ndColor := some k }
      else
        { s with
          alive := true
          inTree := true
          rootId := s.nodeId
          parentId := none
          depth := 0
          ndColor := none }
  output s := s

/-- One full color-class iteration (`clusteringRounds b + 1` rounds) of network decomposition. -/
@[expose] def ndIterProto (b k : ℕ) : BroadcastProtocol ClusterNodeState ClusterNodeState
    ClusterMsg ClusterNodeState :=
  seqEndo (clusteringEndo b) (clusteringRounds b) (ndFinalizeRound k)

/-- Unencoded `(b + 1)`-color network-decomposition protocol running `b + 1` iterations of
`ndIterProto`. -/
@[expose] def ndProtoRaw (b : ℕ) :
    BroadcastProtocol ℕ ClusterNodeState ClusterMsg (Fin (b + 1)) where
  init id := initNodeState (id, true)
  send := (iterEndo (ndIterProto b) (clusteringRounds b + 1)).send
  recv := (iterEndo (ndIterProto b) (clusteringRounds b + 1)).recv
  output s :=
    match s.ndColor with
    | some c => if h : c < b + 1 then ⟨c, h⟩ else ⟨0, Nat.zero_lt_succ b⟩
    | none => ⟨0, Nat.zero_lt_succ b⟩

/-- Bandwidth-bounded Broadcast-CONGEST network decomposition protocol with explicit
`BitVec (5 * b + 10)` messages, taking each node's `b`-bit identifier and outputting a color in
`Fin (b + 1)`. -/
@[expose] def ndProto (b : ℕ) :
    BroadcastProtocol ℕ ClusterNodeState (BitVec (msgBits b)) (Fin (b + 1)) :=
  encodeProtocol (ndProtoRaw b) (msgBits b) (encodeMsg b) (decodeMsg b)

/-- Round-trip execution of `ndProto b` agrees with `ndProtoRaw b` whenever every transmitted
message satisfies `ValidMsg b`. -/
theorem ndProto_run_eq_raw {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) (id : V → ℕ) (T : ℕ)
    (hvalid : ∀ r < T, ∀ v,
      ValidMsg b ((ndProtoRaw b).send r ((ndProtoRaw b).state G id r v)))
    (u : V) :
    (ndProto b).run G id T u = (ndProtoRaw b).run G id T u :=
  encodeProtocol_run (ndProtoRaw b) (msgBits b) (encodeMsg b) (decodeMsg b) id
    (fun r hr v => decodeMsg_encodeMsg (hvalid r hr v)) u

end Papers.arxiv_2210_11784
