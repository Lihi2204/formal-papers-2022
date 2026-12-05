module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2208_11152.StandardProtocol
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stateful Fixed-Length Randomized Protocols and Hash-Window Lemmas

This module provides infrastructure for constructing and analyzing the compression protocol `τ`
in `compression.tex:328-590`:

* Fixed-length `BitString` packing/unpacking (`appendBitString`, `finToBitString`,
  `bitStringToFin`).
* `StatefulProtocol X Y r`: an $r$-round alternating randomized protocol with finite public
  randomness, fixed per-round message bit-lengths, per-round private states for Alice and Bob,
  and per-round randomized message/state kernels.
* `exists_det_of_statefulProtocol` and `exists_standardProtocol_of_statefulProtocol`:
  coin-fixing reduction from any `StatefulProtocol` to a `DetRoundProtocol` and hence to a
  `StandardProtocol` with identical per-round bit budgets and at least the same success
  probability.
* Exact finite hash-window uniqueness and collision probabilities (`part2_hash_unique_prob`,
  `part2_hash_outside_prob`) used in Part II of `compression.tex:467-492`.
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Fixed-length `BitString` encoding helpers -/

section BitStringHelpers

/-- Convert a fixed-length `BitString n` to a `List Bool` of length `n`. -/
@[expose] def bitStringToList {n : ℕ} (b : BitString n) : List Bool :=
  List.ofFn b

@[simp] theorem length_bitStringToList {n : ℕ} (b : BitString n) :
    (bitStringToList b).length = n := by
  simp [bitStringToList]

/-- Read a `List Bool` into a `BitString n`, padding with `false` if shorter. -/
@[expose] def listToBitString (n : ℕ) (l : List Bool) : BitString n :=
  fun i => l.getD i.val false

@[simp] theorem listToBitString_bitStringToList {n : ℕ} (b : BitString n) :
    listToBitString n (bitStringToList b) = b := by
  funext i
  simp [listToBitString, bitStringToList, List.getD_eq_getElem?_getD]

/-- Concatenate two fixed-length bitstrings. -/
@[expose] def appendBitString {m n : ℕ} (a : BitString m) (b : BitString n) :
    BitString (m + n) :=
  Fin.append a b

/-- Extract the left `m` bits of a `BitString (m + n)`. -/
@[expose] def splitBitStringLeft {m n : ℕ} (c : BitString (m + n)) : BitString m :=
  fun i => c (Fin.castAdd n i)

/-- Extract the right `n` bits of a `BitString (m + n)`. -/
@[expose] def splitBitStringRight {m n : ℕ} (c : BitString (m + n)) : BitString n :=
  fun j => c (Fin.natAdd m j)

@[simp] theorem splitBitStringLeft_append {m n : ℕ} (a : BitString m) (b : BitString n) :
    splitBitStringLeft (appendBitString a b) = a := by
  funext i
  simp [splitBitStringLeft, appendBitString, Fin.append_left]

@[simp] theorem splitBitStringRight_append {m n : ℕ} (a : BitString m) (b : BitString n) :
    splitBitStringRight (appendBitString a b) = b := by
  funext j
  simp [splitBitStringRight, appendBitString, Fin.append_right]

/-- Interpret a `BitString k` as a natural number in little-endian binary. -/
@[expose] def bitStringToNat {k : ℕ} (b : BitString k) : ℕ :=
  ∑ i : Fin k, if b i then 2 ^ i.val else 0

private theorem bitStringToNat_testBit (k : ℕ) :
    ∀ n : ℕ, n < 2 ^ k → bitStringToNat (fun i : Fin k => n.testBit i.val) = n := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this; simp [bitStringToNat]
  | succ k ih =>
    intro n hn
    unfold bitStringToNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_zero]
    have hshift : ∀ i : Fin k, n.testBit (i.val + 1) = (n / 2).testBit i.val := fun i => by
      rw [← Nat.testBit_div_two]
    have hdiv : n / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have htail :
        (∑ x : Fin k, if n.testBit (x.val + 1) then 2 ^ (x.val + 1) else 0) =
          2 * bitStringToNat (fun i : Fin k => (n / 2).testBit i.val) := by
      unfold bitStringToNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hshift i]
      split_ifs <;> ring
    rw [htail, ih (n / 2) hdiv]
    by_cases hodd : n % 2 = 1
    · have : decide (n % 2 = 1) = true := decide_eq_true hodd
      rw [this]; simp; omega
    · have : decide (n % 2 = 1) = false := decide_eq_false hodd
      rw [this]; simp; omega

/-- Encode `x : Fin R` as a fixed-length `BitString (Nat.clog 2 R)`. -/
@[expose] def finToBitString {R : ℕ} (x : Fin R) : BitString (Nat.clog 2 R) :=
  fun i => x.val.testBit i.val

/-- Decode a `BitString (Nat.clog 2 R)` to `Fin R` (defaulting to `0` on out-of-range inputs). -/
@[expose] def bitStringToFin {R : ℕ} (hR : 0 < R) (b : BitString (Nat.clog 2 R)) : Fin R :=
  if h : bitStringToNat b < R then ⟨bitStringToNat b, h⟩ else ⟨0, hR⟩

@[simp] theorem bitStringToFin_finToBitString {R : ℕ} (hR : 0 < R) (x : Fin R) :
    bitStringToFin hR (finToBitString x) = x := by
  have hlt : x.val < 2 ^ Nat.clog 2 R := lt_of_lt_of_le x.isLt (Nat.le_pow_clog (by norm_num) R)
  have heq : bitStringToNat (finToBitString x) = x.val :=
    bitStringToNat_testBit (Nat.clog 2 R) x.val hlt
  unfold bitStringToFin
  rw [dite_eq_left (heq.symm ▸ x.isLt)]
  exact Fin.ext heq

end BitStringHelpers

/-! ### Stateful Fixed-Length Randomized Protocols -/

/-- An $r$-round alternating randomized protocol with finite public randomness, fixed per-round
message bit-lengths `len`, per-round finite private states `StateA`/`StateB`, and randomized
per-round message/state transition kernels. -/
structure StatefulProtocol (X Y : Type*) (r : ℕ) where
  /-- Public randomness type. -/
  Pub : Type*
  /-- `Pub` is finite. -/
  [fintypePub : Fintype Pub]
  /-- Public randomness distribution. -/
  pubDist : PMF Pub
  /-- Fixed bit-length of the message sent in round `i` (0-based). -/
  len : Fin r → ℕ
  /-- Alice's private state type after `k` rounds (`0 ≤ k ≤ r`). -/
  StateA : Fin (r + 1) → Type*
  /-- Alice's state spaces are finite. -/
  [fintypeStateA : ∀ k, Fintype (StateA k)]
  /-- Bob's private state type after `k` rounds (`0 ≤ k ≤ r`). -/
  StateB : Fin (r + 1) → Type*
  /-- Bob's state spaces are finite. -/
  [fintypeStateB : ∀ k, Fintype (StateB k)]
  /-- Alice's initial private state given public randomness and input `x`. -/
  initA : Pub → X → StateA 0
  /-- Bob's initial private state given public randomness and input `y`. -/
  initB : Pub → Y → StateB 0
  /-- Alice's randomized message and state-update kernel on odd 1-based rounds (`i.val % 2 = 0`). -/
  aliceStep : ∀ i : Fin r, i.val % 2 = 0 →
    Pub → X → StateA i.castSucc → PMF (BitString (len i) × StateA i.succ)
  /-- Bob's deterministic state update upon receiving Alice's message in round `i`. -/
  bobRecv : ∀ i : Fin r, i.val % 2 = 0 →
    Pub → Y → StateB i.castSucc → BitString (len i) → StateB i.succ
  /-- Bob's randomized message and state-update kernel on even 1-based rounds (`i.val % 2 = 1`). -/
  bobStep : ∀ i : Fin r, i.val % 2 = 1 →
    Pub → Y → StateB i.castSucc → PMF (BitString (len i) × StateB i.succ)
  /-- Alice's deterministic state update upon receiving Bob's message in round `i`. -/
  aliceRecv : ∀ i : Fin r, i.val % 2 = 1 →
    Pub → X → StateA i.castSucc → BitString (len i) → StateA i.succ
  /-- Output bit as a function of public randomness and the full transcript. -/
  output : Pub → (∀ i : Fin r, BitString (len i)) → Bool

/-- `Fintype` instance for the public-randomness type of a `StatefulProtocol`. -/
instance instFintypePub {X Y : Type*} {r : ℕ} (P : StatefulProtocol X Y r) :
    Fintype P.Pub := P.fintypePub

/-- `Fintype` instance for Alice's state type of a `StatefulProtocol`. -/
instance instFintypeStateA {X Y : Type*} {r : ℕ} (P : StatefulProtocol X Y r)
    (i : Fin (r + 1)) : Fintype (P.StateA i) := P.fintypeStateA i

/-- `Fintype` instance for Bob's state type of a `StatefulProtocol`. -/
instance instFintypeStateB {X Y : Type*} {r : ℕ} (P : StatefulProtocol X Y r)
    (i : Fin (r + 1)) : Fintype (P.StateB i) := P.fintypeStateB i

namespace StatefulProtocol

variable {X Y : Type*} {r : ℕ}

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext y
  rw [PMF.map_apply, PMF.pure_apply, tsum_eq_single a]
  · simp
  · intro x hx; simp [PMF.pure_apply_of_ne _ _ hx]

/-- Prefix transcript type for the first `k` rounds (`k ≤ r`). -/
abbrev PrefixTr (P : StatefulProtocol X Y r) (k : ℕ) (hk : k ≤ r) : Type :=
  ∀ j : Fin k, BitString (P.len ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)

/-- Append a round-`k` bitstring to a `k`-round prefix transcript. -/
@[expose] def snocTr (P : StatefulProtocol X Y r) {k : ℕ} (hk : k < r)
    (tr : P.PrefixTr k hk.le) (w : BitString (P.len ⟨k, hk⟩)) :
    P.PrefixTr (k + 1) hk := fun j =>
  if h : j.val < k then tr ⟨j.val, h⟩
  else
    have hjk_val : k = j.val := by have := j.isLt; omega
    have hjk : (⟨k, hk⟩ : Fin r) = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := Fin.ext hjk_val
    cast (congrArg (fun idx => BitString (P.len idx)) hjk) w

/-- Distribution of `(prefix transcript, Alice state, Bob state)` after `k` rounds given fixed
public randomness `pub` and inputs `(x, y)`. -/
@[expose] noncomputable def runPrefix (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y) :
    ∀ (k : ℕ) (hk : k ≤ r), PMF (P.PrefixTr k hk × P.StateA ⟨k, Nat.lt_succ_of_le hk⟩ ×
      P.StateB ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => PMF.pure (fun j => j.elim0, P.initA pub x, P.initB pub y)
  | k + 1, hk =>
    (runPrefix P pub x y k (Nat.le_of_succ_le hk)).bind fun ⟨tr, sA, sB⟩ =>
      if hpar : k % 2 = 0 then
        (P.aliceStep ⟨k, hk⟩ hpar pub x sA).map fun ⟨w, sA'⟩ =>
          (P.snocTr hk tr w, sA', P.bobRecv ⟨k, hk⟩ hpar pub y sB w)
      else
        have hpar' : k % 2 = 1 := by omega
        (P.bobStep ⟨k, hk⟩ hpar' pub y sB).map fun ⟨w, sB'⟩ =>
          (P.snocTr hk tr w, P.aliceRecv ⟨k, hk⟩ hpar' pub x sA w, sB')

/-- Evaluation of `snocTr` at any round index. -/
theorem snocTr_apply (P : StatefulProtocol X Y r) {k : ℕ} (hk : k < r)
    (tr : P.PrefixTr k hk.le) (w : BitString (P.len ⟨k, hk⟩)) (j : Fin (k + 1)) :
    P.snocTr hk tr w j =
      if h : j.val < k then tr ⟨j.val, h⟩
      else
        have hjk_val : k = j.val := by have := j.isLt; omega
        have hjk : (⟨k, hk⟩ : Fin r) = ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ := Fin.ext hjk_val
        cast (congrArg (fun idx => BitString (P.len idx)) hjk) w := by rfl

/-- Base step of `runPrefix` at round `0`. -/
theorem runPrefix_zero (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y) :
    P.runPrefix pub x y 0 (Nat.zero_le r) =
      PMF.pure (fun j => j.elim0, P.initA pub x, P.initB pub y) := by rfl

/-- Inductive step of `runPrefix` at round `k + 1`. -/
theorem runPrefix_succ (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y)
    (k : ℕ) (hk : k + 1 ≤ r) :
    P.runPrefix pub x y (k + 1) hk =
      (P.runPrefix pub x y k (Nat.le_of_succ_le hk)).bind fun ⟨tr, sA, sB⟩ =>
        if hpar : k % 2 = 0 then
          (P.aliceStep ⟨k, hk⟩ hpar pub x sA).map fun ⟨w, sA'⟩ =>
            (P.snocTr hk tr w, sA', P.bobRecv ⟨k, hk⟩ hpar pub y sB w)
        else
          have hpar' : k % 2 = 1 := by omega
          (P.bobStep ⟨k, hk⟩ hpar' pub y sB).map fun ⟨w, sB'⟩ =>
            (P.snocTr hk tr w, P.aliceRecv ⟨k, hk⟩ hpar' pub x sA w, sB') := by rfl

/-- Full-transcript distribution given fixed `pub` and `(x, y)`. -/
@[expose] noncomputable def runTranscript (P : StatefulProtocol X Y r) (pub : P.Pub)
    (x : X) (y : Y) : PMF (∀ i : Fin r, BitString (P.len i)) :=
  (P.runPrefix pub x y r le_rfl).map Prod.fst

/-- Map characterization of `runTranscript`. -/
theorem runTranscript_eq (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y) :
    P.runTranscript pub x y = (P.runPrefix pub x y r le_rfl).map Prod.fst := by rfl

/-- Output-bit distribution given fixed `pub` and `(x, y)`. -/
@[expose] noncomputable def runBit (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y) :
    PMF Bool :=
  (P.runTranscript pub x y).map (P.output pub)

/-- Map characterization of `runBit`. -/
theorem runBit_eq (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y) :
    P.runBit pub x y = (P.runTranscript pub x y).map (P.output pub) := by rfl

/-- Success probability of `P` conditioned on fixed public randomness `pub` under input
distribution `μ`. -/
@[expose] noncomputable def sucProbGivenPub [Fintype X] [Fintype Y] (P : StatefulProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) (pub : P.Pub) : ℝ :=
  ∑ x : X, ∑ y : Y, (μ (x, y)).toReal * (P.runBit pub x y (f x y)).toReal

/-- Sum characterization of `sucProbGivenPub`. -/
theorem sucProbGivenPub_eq [Fintype X] [Fintype Y] (P : StatefulProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) (pub : P.Pub) :
    P.sucProbGivenPub μ f pub =
      ∑ x : X, ∑ y : Y, (μ (x, y)).toReal * (P.runBit pub x y (f x y)).toReal := by rfl

/-- Overall success probability of `P` on `(X, Y) ~ μ` averaged over public randomness. -/
@[expose] noncomputable def sucProb [Fintype X] [Fintype Y] (P : StatefulProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) : ℝ :=
  ∑ pub : P.Pub, (P.pubDist pub).toReal * P.sucProbGivenPub μ f pub

/-- Sum characterization of `StatefulProtocol.sucProb`. -/
theorem sucProb_eq [Fintype X] [Fintype Y] (P : StatefulProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) :
    P.sucProb μ f = ∑ pub : P.Pub, (P.pubDist pub).toReal * P.sucProbGivenPub μ f pub := by rfl

/-- Per-round communication cost predicate for a `StatefulProtocol`. -/
@[expose] def HasRoundCost (P : StatefulProtocol X Y r) (C_A C_B : ℝ) : Prop :=
  (∀ i : Fin r, i.val % 2 = 0 → (P.len i : ℝ) ≤ C_A) ∧
  (∀ i : Fin r, i.val % 2 = 1 → (P.len i : ℝ) ≤ C_B)

/-- Continuation distribution from round `k` to round `r`, starting from state `(tr, sA, sB)`. -/
private noncomputable def runFrom (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y)
    (k : ℕ) (hk : k ≤ r) (tr : P.PrefixTr k hk)
    (sA : P.StateA ⟨k, Nat.lt_succ_of_le hk⟩) (sB : P.StateB ⟨k, Nat.lt_succ_of_le hk⟩) :
    PMF (∀ i : Fin r, BitString (P.len i)) :=
  if hlt : k < r then
    if hpar : k % 2 = 0 then
      (P.aliceStep ⟨k, hlt⟩ hpar pub x sA).bind fun ⟨w, sA'⟩ =>
        runFrom P pub x y (k + 1) hlt (P.snocTr hlt tr w) sA'
          (P.bobRecv ⟨k, hlt⟩ hpar pub y sB w)
    else
      have hpar' : k % 2 = 1 := by omega
      (P.bobStep ⟨k, hlt⟩ hpar' pub y sB).bind fun ⟨w, sB'⟩ =>
        runFrom P pub x y (k + 1) hlt (P.snocTr hlt tr w)
          (P.aliceRecv ⟨k, hlt⟩ hpar' pub x sA w) sB'
  else
    PMF.pure fun i => tr ⟨i.val, by omega⟩
termination_by r - k

private theorem runPrefix_bind_runFrom (P : StatefulProtocol X Y r) (pub : P.Pub) (x : X) (y : Y)
    (k : ℕ) (hk : k ≤ r) :
    (P.runPrefix pub x y k hk).bind (fun ⟨tr, sA, sB⟩ => P.runFrom pub x y k hk tr sA sB) =
      P.runTranscript pub x y := by
  suffices ∀ d : ℕ, ∀ k : ℕ, (hk : k ≤ r) → r - k = d →
      (P.runPrefix pub x y k hk).bind (fun ⟨tr, sA, sB⟩ => P.runFrom pub x y k hk tr sA sB) =
        P.runTranscript pub x y from this (r - k) k hk rfl
  intro d
  induction d with
  | zero =>
    intro k hk hdk
    have hkr : k = r := by omega
    subst k
    unfold runTranscript
    have hrf : ∀ tr sA sB, P.runFrom pub x y r le_rfl tr sA sB = PMF.pure tr := fun tr sA sB => by
      rw [runFrom, dite_eq_right (Nat.lt_irrefl r)]
    simp_rw [hrf]
    rfl
  | succ d ih =>
    intro k hk hdk
    have hlt : k < r := by omega
    have hstep := ih (k + 1) hlt (by omega)
    rw [← hstep]
    change _ = ((P.runPrefix pub x y k hk).bind _).bind _
    rw [PMF.bind_bind]
    congr 1
    funext ⟨tr, sA, sB⟩
    dsimp only
    rw [runFrom, dite_eq_left hlt]
    by_cases hpar : k % 2 = 0
    · rw [dite_eq_left hpar, dite_eq_left hpar, PMF.bind_map]; rfl
    · rw [dite_eq_right hpar, dite_eq_right hpar, PMF.bind_map]; rfl

/-- A step `i` of `P` at fixed `pub` is deterministic if its kernel is always a point mass. -/
private def IsDetAt (P : StatefulProtocol X Y r) (pub : P.Pub) (i : Fin r) : Prop :=
  (∀ hi : i.val % 2 = 0, ∀ x sA, ∃ a, P.aliceStep i hi pub x sA = PMF.pure a) ∧
  (∀ hi : i.val % 2 = 1, ∀ y sB, ∃ b, P.bobStep i hi pub y sB = PMF.pure b)

private theorem exists_argmax_weighted {α : Type*} [Fintype α] (q : PMF α) (g : α → ℝ) :
    ∃ a : α, ∑ x : α, (q x).toReal * g x ≤ g a := by
  classical
  have hne : (Finset.univ : Finset α).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum := Cslib.Probability.PMF.sum_toReal q
    rw [hemp, Finset.sum_empty] at hsum
    linarith
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ g hne
  refine ⟨a, ?_⟩
  calc
    ∑ x : α, (q x).toReal * g x ≤ ∑ x : α, (q x).toReal * g a :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x (Finset.mem_univ x))
        ENNReal.toReal_nonneg
    _ = g a := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal q, one_mul]

/-- Replace round `k`'s randomized kernel with a deterministic best-response kernel at fixed `pub`,
without decreasing `sucProbGivenPub`. -/
private theorem derandomize_one_step.{u₁, u₂, u₃, u₄, u₅}
    {X : Type u₁} {Y : Type u₂} [Fintype X] [Fintype Y] {r : ℕ}
    (P : StatefulProtocol.{u₁, u₂, u₃, u₄, u₅} X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) (pub : P.Pub) (k : Fin r) :
    ∃ P' : StatefulProtocol.{u₁, u₂, u₃, u₄, u₅} X Y r,
      P'.Pub = P.Pub ∧ P'.len = P.len ∧
      ∃ pub' : P'.Pub,
        (∀ i : Fin r, i.val < k.val → P.IsDetAt pub i → P'.IsDetAt pub' i) ∧
        P'.IsDetAt pub' k ∧
        P.sucProbGivenPub μ f pub ≤ P'.sucProbGivenPub μ f pub' := by
  classical
  have hrunBit_decomp : ∀ (Q : StatefulProtocol X Y r) (qpub : Q.Pub) (x : X) (y : Y),
      (Q.runBit qpub x y (f x y)).toReal =
        ∑ s : Q.PrefixTr k.val k.isLt.le × Q.StateA k.castSucc × Q.StateB k.castSucc,
          (Q.runPrefix qpub x y k.val k.isLt.le s).toReal *
            (((Q.runFrom qpub x y k.val k.isLt.le s.1 s.2.1 s.2.2).map
              (Q.output qpub)) (f x y)).toReal := by
    intro Q qpub x y
    unfold runBit
    rw [← Q.runPrefix_bind_runFrom qpub x y k.val k.isLt.le, PMF.map_bind, PMF.bind_apply,
      tsum_fintype, ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ s)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun s _ => ENNReal.toReal_mul
  by_cases hpar : k.val % 2 = 0
  · let scoreA : X → P.StateA k.castSucc → (BitString (P.len k) × P.StateA k.succ) → ℝ :=
      fun x sA wa =>
        ∑ y : Y, (μ (x, y)).toReal *
          ∑ tr : P.PrefixTr k.val k.isLt.le,
          ∑ sB : P.StateB k.castSucc,
            (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
            (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr wa.1) wa.2
              (P.bobRecv k hpar pub y sB wa.1)).map (P.output pub)) (f x y)).toReal
    have hbest : ∀ x sA, ∃ wa,
        ∑ u, (P.aliceStep k hpar pub x sA u).toReal * scoreA x sA u ≤ scoreA x sA wa :=
      fun x sA => exists_argmax_weighted (P.aliceStep k hpar pub x sA) (scoreA x sA)
    let bestA : X → P.StateA k.castSucc → BitString (P.len k) × P.StateA k.succ :=
      fun x sA => Classical.choose (hbest x sA)
    have hbest_spec : ∀ x sA,
        ∑ u, (P.aliceStep k hpar pub x sA u).toReal * scoreA x sA u ≤ scoreA x sA (bestA x sA) :=
      fun x sA => Classical.choose_spec (hbest x sA)
    let P' : StatefulProtocol X Y r :=
      { P with
        aliceStep := fun i hi p x sA =>
          if hik : i = k then
            cast (by subst hik; rfl) (PMF.pure (bestA x (cast (by subst hik; rfl) sA)))
          else P.aliceStep i hi p x sA }
    have hpref_eq : ∀ x y (m : ℕ) (hm : m ≤ k.val),
        P'.runPrefix pub x y m (le_trans hm k.isLt.le) =
          P.runPrefix pub x y m (le_trans hm k.isLt.le) := by
      intro x y m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hne : (⟨m, le_trans hm k.isLt.le⟩ : Fin r) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        change (P'.runPrefix pub x y m _).bind _ = (P.runPrefix pub x y m _).bind _
        rw [ih (Nat.le_of_succ_le hm)]
        ext z
        simp only [PMF.bind_apply]
        refine tsum_congr fun s => ?_
        rcases s with ⟨tr, sA, sB⟩
        congr 1
        by_cases hmp : m % 2 = 0
        · rw [dite_eq_left hmp, dite_eq_left hmp]
          have hst : P'.aliceStep ⟨m, le_trans hm k.isLt.le⟩ hmp pub x sA =
              P.aliceStep ⟨m, le_trans hm k.isLt.le⟩ hmp pub x sA := by simp [P', hne]
          rw [hst]; rfl
        · rw [dite_eq_right hmp, dite_eq_right hmp]; rfl
    have hfrom_eq : ∀ x y (d : ℕ) (m : ℕ) (hm : m ≤ r),
        r - m = d → k.val < m →
        ∀ tr sA sB, P'.runFrom pub x y m hm tr sA sB = P.runFrom pub x y m hm tr sA sB := by
      intro x y d
      induction d with
      | zero =>
        intro m hm hdm _ tr sA sB
        have hmr : m = r := by omega
        subst m
        rw [runFrom, runFrom, dite_eq_right (Nat.lt_irrefl r), dite_eq_right (Nat.lt_irrefl r)]
      | succ d ih =>
        intro m hm hdm hkm tr sA sB
        have hlt : m < r := by omega
        have hne : (⟨m, hlt⟩ : Fin r) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [runFrom, runFrom, dite_eq_left hlt, dite_eq_left hlt]
        by_cases hmp : m % 2 = 0
        · rw [dite_eq_left hmp, dite_eq_left hmp]
          have hst : P'.aliceStep ⟨m, hlt⟩ hmp pub x sA = P.aliceStep ⟨m, hlt⟩ hmp pub x sA := by
            simp [P', hne]
          rw [hst]
          ext z; simp only [PMF.bind_apply]
          refine tsum_congr fun u => ?_
          rcases u with ⟨w, sA'⟩
          congr 1
          exact congrFun (congrArg DFunLike.coe (ih (m + 1) hlt (by omega) (by omega) _ _ _)) z
        · rw [dite_eq_right hmp, dite_eq_right hmp]
          dsimp only
          ext z; simp only [PMF.bind_apply]
          refine tsum_congr fun u => ?_
          rcases u with ⟨w, sB'⟩
          congr 1
          exact congrFun (congrArg DFunLike.coe (ih (m + 1) hlt (by omega) (by omega) _ _ _)) z
    have hP_eq : P.sucProbGivenPub μ f pub =
        ∑ x : X, ∑ sA : P.StateA k.castSucc,
          ∑ u : BitString (P.len k) × P.StateA k.succ,
            (P.aliceStep k hpar pub x sA u).toReal * scoreA x sA u := by
      unfold sucProbGivenPub
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxy : ∀ y : Y, (P.runBit pub x y (f x y)).toReal =
          ∑ sA : P.StateA k.castSucc, ∑ u : BitString (P.len k) × P.StateA k.succ,
            (P.aliceStep k hpar pub x sA u).toReal *
              ∑ tr : P.PrefixTr k.val k.isLt.le, ∑ sB : P.StateB k.castSucc,
                (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
                (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1) u.2
                  (P.bobRecv k hpar pub y sB u.1)).map (P.output pub)) (f x y)).toReal := by
        intro y
        rw [hrunBit_decomp P pub x y]
        conv_lhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext tr; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun sA _ => ?_
        have hstep_y : ∀ tr sB,
            (((P.runFrom pub x y k.val k.isLt.le tr sA sB).map (P.output pub)) (f x y)).toReal =
              ∑ u : BitString (P.len k) × P.StateA k.succ,
                (P.aliceStep k hpar pub x sA u).toReal *
                  (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1) u.2
                    (P.bobRecv k hpar pub y sB u.1)).map (P.output pub)) (f x y)).toReal := by
          intro tr sB
          rw [runFrom, dite_eq_left k.isLt, dite_eq_left hpar, PMF.map_bind, PMF.bind_apply,
            tsum_fintype, ENNReal.toReal_sum (fun u _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ u)
              (PMF.apply_ne_top _ _))]
          exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_mul
        simp_rw [hstep_y, Finset.mul_sum]
        trans ∑ tr, ∑ u, ∑ sB,
          (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
            ((P.aliceStep k hpar pub x sA u).toReal *
              (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1) u.2
                (P.bobRecv k hpar pub y sB u.1)).map (P.output pub)) (f x y)).toReal)
        · exact Finset.sum_congr rfl fun tr _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          refine Finset.sum_congr rfl fun tr _ => ?_
          exact Finset.sum_congr rfl fun sB _ => by ring
      simp_rw [hxy, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sA _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [scoreA]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hP'_eq : P'.sucProbGivenPub μ f pub =
        ∑ x : X, ∑ sA : P.StateA k.castSucc, scoreA x sA (bestA x sA) := by
      unfold sucProbGivenPub
      refine Finset.sum_congr rfl fun x _ => ?_
      have hxy : ∀ y : Y, (P'.runBit pub x y (f x y)).toReal =
          ∑ sA : P.StateA k.castSucc,
            ∑ tr : P.PrefixTr k.val k.isLt.le, ∑ sB : P.StateB k.castSucc,
              (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
              (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr (bestA x sA).1)
                (bestA x sA).2 (P.bobRecv k hpar pub y sB (bestA x sA).1)).map
                (P.output pub)) (f x y)).toReal := by
        intro y
        rw [hrunBit_decomp P' pub x y]
        conv_lhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext tr; rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun sA _ => ?_
        have hstep_y : ∀ tr sB,
            (((P'.runFrom pub x y k.val k.isLt.le tr sA sB).map (P'.output pub)) (f x y)).toReal =
              (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr (bestA x sA).1)
                (bestA x sA).2 (P.bobRecv k hpar pub y sB (bestA x sA).1)).map
                (P.output pub)) (f x y)).toReal := by
          intro tr sB
          rw [runFrom, dite_eq_left k.isLt, dite_eq_left hpar]
          have hst : P'.aliceStep k hpar pub x sA = PMF.pure (bestA x sA) := by simp [P']
          rw [hst, PMF.pure_bind]
          dsimp only
          rw [hfrom_eq x y (r - (k.val + 1)) (k.val + 1) k.isLt rfl (Nat.lt_succ_self _)]
          rfl
        simp_rw [hstep_y, hpref_eq x y k.val le_rfl]
        rfl
      simp_rw [hxy, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sA _ => ?_
      dsimp only [scoreA]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp_rw [Finset.mul_sum]
    refine ⟨P', rfl, rfl, pub, ?_, ?_, ?_⟩
    · intro i hik hdet
      refine ⟨fun hi x sA => ?_, fun hi y sB => hdet.2 hi y sB⟩
      have hne : i ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hik
      simpa [P', hne] using hdet.1 hi x sA
    · refine ⟨fun hi x sA => ⟨bestA x sA, by simp [P']⟩, fun hi => by omega⟩
    · rw [hP_eq, hP'_eq]
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun sA _ => hbest_spec x sA
  · have hpar' : k.val % 2 = 1 := by omega
    let scoreB : Y → P.StateB k.castSucc → (BitString (P.len k) × P.StateB k.succ) → ℝ :=
      fun y sB wb =>
        ∑ x : X, (μ (x, y)).toReal *
          ∑ tr : P.PrefixTr k.val k.isLt.le,
          ∑ sA : P.StateA k.castSucc,
            (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
            (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr wb.1)
              (P.aliceRecv k hpar' pub x sA wb.1) wb.2).map (P.output pub)) (f x y)).toReal
    have hbest : ∀ y sB, ∃ wb,
        ∑ u, (P.bobStep k hpar' pub y sB u).toReal * scoreB y sB u ≤ scoreB y sB wb :=
      fun y sB => exists_argmax_weighted (P.bobStep k hpar' pub y sB) (scoreB y sB)
    let bestB : Y → P.StateB k.castSucc → BitString (P.len k) × P.StateB k.succ :=
      fun y sB => Classical.choose (hbest y sB)
    have hbest_spec : ∀ y sB,
        ∑ u, (P.bobStep k hpar' pub y sB u).toReal * scoreB y sB u ≤ scoreB y sB (bestB y sB) :=
      fun y sB => Classical.choose_spec (hbest y sB)
    let P' : StatefulProtocol X Y r :=
      { P with
        bobStep := fun i hi p y sB =>
          if hik : i = k then
            cast (by subst hik; rfl) (PMF.pure (bestB y (cast (by subst hik; rfl) sB)))
          else P.bobStep i hi p y sB }
    have hpref_eq : ∀ x y (m : ℕ) (hm : m ≤ k.val),
        P'.runPrefix pub x y m (le_trans hm k.isLt.le) =
          P.runPrefix pub x y m (le_trans hm k.isLt.le) := by
      intro x y m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hne : (⟨m, le_trans hm k.isLt.le⟩ : Fin r) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        change (P'.runPrefix pub x y m _).bind _ = (P.runPrefix pub x y m _).bind _
        rw [ih (Nat.le_of_succ_le hm)]
        ext z; simp only [PMF.bind_apply]
        refine tsum_congr fun s => ?_
        rcases s with ⟨tr, sA, sB⟩
        congr 1
        by_cases hmp : m % 2 = 0
        · rw [dite_eq_left hmp, dite_eq_left hmp]; rfl
        · have hmp' : m % 2 = 1 := by omega
          rw [dite_eq_right hmp, dite_eq_right hmp]
          dsimp only
          have hst : P'.bobStep ⟨m, le_trans hm k.isLt.le⟩ hmp' pub y sB =
              P.bobStep ⟨m, le_trans hm k.isLt.le⟩ hmp' pub y sB := by simp [P', hne]
          rw [hst]; rfl
    have hfrom_eq : ∀ x y (d : ℕ) (m : ℕ) (hm : m ≤ r),
        r - m = d → k.val < m →
        ∀ tr sA sB, P'.runFrom pub x y m hm tr sA sB = P.runFrom pub x y m hm tr sA sB := by
      intro x y d
      induction d with
      | zero =>
        intro m hm hdm _ tr sA sB
        have hmr : m = r := by omega
        subst m
        rw [runFrom, runFrom, dite_eq_right (Nat.lt_irrefl r), dite_eq_right (Nat.lt_irrefl r)]
      | succ d ih =>
        intro m hm hdm hkm tr sA sB
        have hlt : m < r := by omega
        have hne : (⟨m, hlt⟩ : Fin r) ≠ k := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [runFrom, runFrom, dite_eq_left hlt, dite_eq_left hlt]
        by_cases hmp : m % 2 = 0
        · rw [dite_eq_left hmp, dite_eq_left hmp]
          ext z; simp only [PMF.bind_apply]
          refine tsum_congr fun u => ?_
          rcases u with ⟨w, sA'⟩
          congr 1
          exact congrFun (congrArg DFunLike.coe (ih (m + 1) hlt (by omega) (by omega) _ _ _)) z
        · have hmp' : m % 2 = 1 := by omega
          rw [dite_eq_right hmp, dite_eq_right hmp]
          dsimp only
          have hst : P'.bobStep ⟨m, hlt⟩ hmp' pub y sB = P.bobStep ⟨m, hlt⟩ hmp' pub y sB := by
            simp [P', hne]
          rw [hst]
          ext z; simp only [PMF.bind_apply]
          refine tsum_congr fun u => ?_
          rcases u with ⟨w, sB'⟩
          congr 1
          exact congrFun (congrArg DFunLike.coe (ih (m + 1) hlt (by omega) (by omega) _ _ _)) z
    have hP_eq : P.sucProbGivenPub μ f pub =
        ∑ y : Y, ∑ sB : P.StateB k.castSucc,
          ∑ u : BitString (P.len k) × P.StateB k.succ,
            (P.bobStep k hpar' pub y sB u).toReal * scoreB y sB u := by
      unfold sucProbGivenPub
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy : ∀ x : X, (P.runBit pub x y (f x y)).toReal =
          ∑ sB : P.StateB k.castSucc, ∑ u : BitString (P.len k) × P.StateB k.succ,
            (P.bobStep k hpar' pub y sB u).toReal *
              ∑ tr : P.PrefixTr k.val k.isLt.le, ∑ sA : P.StateA k.castSucc,
                (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
                (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1)
                  (P.aliceRecv k hpar' pub x sA u.1) u.2).map (P.output pub)) (f x y)).toReal := by
        intro x
        rw [hrunBit_decomp P pub x y]
        conv_lhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext tr; rw [Fintype.sum_prod_type]
        have hstep_x : ∀ tr sA sB,
            (((P.runFrom pub x y k.val k.isLt.le tr sA sB).map (P.output pub)) (f x y)).toReal =
              ∑ u : BitString (P.len k) × P.StateB k.succ,
                (P.bobStep k hpar' pub y sB u).toReal *
                  (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1)
                    (P.aliceRecv k hpar' pub x sA u.1) u.2).map
                    (P.output pub)) (f x y)).toReal := by
          intro tr sA sB
          rw [runFrom, dite_eq_left k.isLt, dite_eq_right hpar, PMF.map_bind, PMF.bind_apply,
            tsum_fintype, ENNReal.toReal_sum (fun u _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ u)
              (PMF.apply_ne_top _ _))]
          exact Finset.sum_congr rfl fun u _ => ENNReal.toReal_mul
        simp_rw [hstep_x, Finset.mul_sum]
        trans ∑ tr, ∑ sB, ∑ sA, ∑ u : BitString (P.len k) × P.StateB k.succ,
          (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
            ((P.bobStep k hpar' pub y sB u).toReal *
              (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1)
                (P.aliceRecv k hpar' pub x sA u.1) u.2).map (P.output pub)) (f x y)).toReal)
        · refine Finset.sum_congr rfl fun tr _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun sB _ => ?_
          trans ∑ tr, ∑ u, ∑ sA,
            (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
              ((P.bobStep k hpar' pub y sB u).toReal *
                (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr u.1)
                  (P.aliceRecv k hpar' pub x sA u.1) u.2).map (P.output pub)) (f x y)).toReal)
          · refine Finset.sum_congr rfl fun tr _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            refine Finset.sum_congr rfl fun tr _ => ?_
            exact Finset.sum_congr rfl fun sA _ => by ring
      simp_rw [hxy, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sB _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [scoreB]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hP'_eq : P'.sucProbGivenPub μ f pub =
        ∑ y : Y, ∑ sB : P.StateB k.castSucc, scoreB y sB (bestB y sB) := by
      unfold sucProbGivenPub
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy : ∀ x : X, (P'.runBit pub x y (f x y)).toReal =
          ∑ sB : P.StateB k.castSucc,
            ∑ tr : P.PrefixTr k.val k.isLt.le, ∑ sA : P.StateA k.castSucc,
              (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
              (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr (bestB y sB).1)
                (P.aliceRecv k hpar' pub x sA (bestB y sB).1) (bestB y sB).2).map
                (P.output pub)) (f x y)).toReal := by
        intro x
        rw [hrunBit_decomp P' pub x y]
        conv_lhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext tr; rw [Fintype.sum_prod_type]
        have hstep_x : ∀ tr sA sB,
            (((P'.runFrom pub x y k.val k.isLt.le tr sA sB).map (P'.output pub)) (f x y)).toReal =
              (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr (bestB y sB).1)
                (P.aliceRecv k hpar' pub x sA (bestB y sB).1) (bestB y sB).2).map
                (P.output pub)) (f x y)).toReal := by
          intro tr sA sB
          rw [runFrom, dite_eq_left k.isLt, dite_eq_right hpar]
          change ((PMF.map (P'.output pub) ((P'.bobStep k hpar' pub y sB).bind fun u =>
            P'.runFrom pub x y (k.val + 1) k.isLt (P'.snocTr k.isLt tr u.1)
              (P'.aliceRecv k hpar' pub x sA u.1) u.2)) (f x y)).toReal = _
          have hst : P'.bobStep k hpar' pub y sB = PMF.pure (bestB y sB) := by simp [P']
          rw [hst, PMF.pure_bind]
          rw [hfrom_eq x y (r - (k.val + 1)) (k.val + 1) k.isLt rfl (Nat.lt_succ_self _)]
          rfl
        simp_rw [hstep_x, hpref_eq x y k.val le_rfl]
        trans ∑ tr, ∑ sB, ∑ sA,
          (P.runPrefix pub x y k.val k.isLt.le (tr, sA, sB)).toReal *
            (((P.runFrom pub x y (k.val + 1) k.isLt (P.snocTr k.isLt tr (bestB y sB).1)
              (P.aliceRecv k hpar' pub x sA (bestB y sB).1) (bestB y sB).2).map
              (P.output pub)) (f x y)).toReal
        · refine Finset.sum_congr rfl fun tr _ => Finset.sum_comm
        · exact Finset.sum_comm
      simp_rw [hxy, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun sB _ => ?_
      dsimp only [scoreB]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [Finset.mul_sum]
    refine ⟨P', rfl, rfl, pub, ?_, ?_, ?_⟩
    · intro i hik hdet
      refine ⟨fun hi x sA => hdet.1 hi x sA, fun hi y sB => ?_⟩
      have hne : i ≠ k := fun h => by subst h; exact Nat.lt_irrefl _ hik
      simpa [P', hne] using hdet.2 hi y sB
    · refine ⟨fun hi => by omega, fun hi y sB => ⟨bestB y sB, by simp [P']⟩⟩
    · rw [hP_eq, hP'_eq]
      exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun sB _ => hbest_spec y sB

/-- Extract a `DetRoundProtocol` from a `StatefulProtocol` whose steps at `pub` are all point
masses. -/
private theorem toDet_of_all_det [Fintype X] [Fintype Y] (P : StatefulProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) (pub : P.Pub)
    (hdet : ∀ i : Fin r, P.IsDetAt pub i) {C_A C_B : ℝ} (hcost : P.HasRoundCost C_A C_B) :
    ∃ p : DetRoundProtocol X Y r, p.HasRoundCost C_A C_B ∧
      P.sucProbGivenPub μ f pub = p.sucProb μ f := by
  classical
  let detA : ∀ i : Fin r, i.val % 2 = 0 → X → P.StateA i.castSucc →
      BitString (P.len i) × P.StateA i.succ := fun i hi x sA =>
    Classical.choose ((hdet i).1 hi x sA)
  have hdetA : ∀ i hi x sA, P.aliceStep i hi pub x sA = PMF.pure (detA i hi x sA) :=
    fun i hi x sA => Classical.choose_spec ((hdet i).1 hi x sA)
  let detB : ∀ i : Fin r, i.val % 2 = 1 → Y → P.StateB i.castSucc →
      BitString (P.len i) × P.StateB i.succ := fun i hi y sB =>
    Classical.choose ((hdet i).2 hi y sB)
  have hdetB : ∀ i hi y sB, P.bobStep i hi pub y sB = PMF.pure (detB i hi y sB) :=
    fun i hi y sB => Classical.choose_spec ((hdet i).2 hi y sB)
  let replayA : ∀ (k : ℕ) (hk : k ≤ r), X → (Fin k → List Bool) →
      P.StateA ⟨k, Nat.lt_succ_of_le hk⟩ := fun k =>
    Nat.recOn (motive := fun m => ∀ (hm : m ≤ r), X → (Fin m → List Bool) →
      P.StateA ⟨m, Nat.lt_succ_of_le hm⟩) k
      (fun _ x _ => P.initA pub x)
      (fun m ih hm x h =>
        let prev := ih (Nat.le_of_succ_le hm) x (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        if hpar : m % 2 = 0 then (detA ⟨m, hm⟩ hpar x prev).2
        else
          have hpar' : m % 2 = 1 := by omega
          P.aliceRecv ⟨m, hm⟩ hpar' pub x prev
            (listToBitString (P.len ⟨m, hm⟩) (h ⟨m, Nat.lt_succ_self m⟩)))
  let replayB : ∀ (k : ℕ) (hk : k ≤ r), Y → (Fin k → List Bool) →
      P.StateB ⟨k, Nat.lt_succ_of_le hk⟩ := fun k =>
    Nat.recOn (motive := fun m => ∀ (hm : m ≤ r), Y → (Fin m → List Bool) →
      P.StateB ⟨m, Nat.lt_succ_of_le hm⟩) k
      (fun _ y _ => P.initB pub y)
      (fun m ih hm y h =>
        let prev := ih (Nat.le_of_succ_le hm) y (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
        if hpar : m % 2 = 0 then
          P.bobRecv ⟨m, hm⟩ hpar pub y prev
            (listToBitString (P.len ⟨m, hm⟩) (h ⟨m, Nat.lt_succ_self m⟩))
        else
          have hpar' : m % 2 = 1 := by omega
          (detB ⟨m, hm⟩ hpar' y prev).2)
  let p : DetRoundProtocol X Y r :=
    { aliceSend := fun i x h =>
        if hi : i.val % 2 = 0 then
          bitStringToList (detA i hi x (replayA i.val i.isLt.le x h)).1
        else List.replicate (P.len i) false
      bobSend := fun i y h =>
        if hi : i.val % 2 = 1 then
          bitStringToList (detB i hi y (replayB i.val i.isLt.le y h)).1
        else List.replicate (P.len i) false
      alphabet := fun i _ => {w : List Bool | w.length = P.len i}
      alphabet_isPrefixFree := fun i _ =>
        Cslib.BitString.isPrefixFree_of_length_eq fun _ hw => hw
      aliceSend_mem := fun i _ x hi => by simp [hi]
      bobSend_mem := fun i _ y hi => by simp [hi]
      output := fun h => P.output pub (fun i => listToBitString (P.len i) (h i)) }
  have hp_cost : p.HasRoundCost C_A C_B :=
    ⟨fun i hi h x => by simp [p, hi, hcost.1 i hi],
     fun i hi h y => by simp [p, hi, hcost.2 i hi]⟩
  have hsim : ∀ (x : X) (y : Y) (k : ℕ) (hk : k ≤ r),
      P.runPrefix pub x y k hk =
        PMF.pure (fun j : Fin k =>
            listToBitString (P.len ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩)
              (p.transcriptPrefix x y k hk j),
          replayA k hk x (p.transcriptPrefix x y k hk),
          replayB k hk y (p.transcriptPrefix x y k hk)) := by
    intro x y k hk
    induction k with
    | zero =>
      change PMF.pure _ = PMF.pure _
      congr 1; refine Prod.ext ?_ rfl
      funext j; exact j.elim0
    | succ k ih =>
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      change (P.runPrefix pub x y k hk').bind _ = _
      rw [ih hk', PMF.pure_bind]
      dsimp only
      have hres : (fun j : Fin k => p.transcriptPrefix x y (k + 1) hk
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = p.transcriptPrefix x y k hk' := by
        funext j; exact p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk j
      by_cases hpar : k % 2 = 0
      · rw [dite_eq_left hpar, hdetA ⟨k, hk⟩ hpar, pmf_map_pure]
        congr 1
        have hlast : p.transcriptPrefix x y (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ =
            bitStringToList
              (detA ⟨k, hk⟩ hpar x (replayA k hk' x (p.transcriptPrefix x y k hk'))).1 := by
          rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl,
            DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hpar, ↓reduceIte, ↓reduceDIte, p]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext j
          dsimp only [snocTr]
          by_cases hj : j.val < k
          · rw [dite_eq_left hj]
            have := p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk ⟨j.val, hj⟩
            exact congrArg (listToBitString _) this.symm
          · rw [dite_eq_right hj]
            have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            subst hjeq
            simp [hlast]
        · change (detA ⟨k, hk⟩ hpar x (replayA k hk' x (p.transcriptPrefix x y k hk'))).2 =
            (if h : k % 2 = 0 then (detA ⟨k, hk⟩ h x (replayA k hk' x _)).2 else _)
          rw [dite_eq_left hpar, hres]
        · change P.bobRecv ⟨k, hk⟩ hpar pub y (replayB k hk' y (p.transcriptPrefix x y k hk')) _ =
            (if h : k % 2 = 0 then P.bobRecv ⟨k, hk⟩ h pub y (replayB k hk' y _)
              (listToBitString _ (p.transcriptPrefix x y (k + 1) hk ⟨k, Nat.lt_succ_self k⟩))
            else _)
          rw [dite_eq_left hpar, hres, hlast, listToBitString_bitStringToList]
      · have hpar' : k % 2 = 1 := by omega
        rw [dite_eq_right hpar, hdetB ⟨k, hk⟩ hpar', pmf_map_pure]
        congr 1
        have hlast : p.transcriptPrefix x y (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ =
            bitStringToList
              (detB ⟨k, hk⟩ hpar' y (replayB k hk' y (p.transcriptPrefix x y k hk'))).1 := by
          rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from rfl,
            DetRoundProtocol.transcriptPrefix_succ_last]
          simp only [hpar', one_ne_zero, ↓reduceIte, ↓reduceDIte, p]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext j
          dsimp only [snocTr]
          by_cases hj : j.val < k
          · rw [dite_eq_left hj]
            have := p.transcriptPrefix_eq_restrict x y (Nat.le_succ k) hk ⟨j.val, hj⟩
            exact congrArg (listToBitString _) this.symm
          · rw [dite_eq_right hj]
            have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
            subst hjeq
            simp [hlast]
        · change P.aliceRecv ⟨k, hk⟩ hpar' pub x
              (replayA k hk' x (p.transcriptPrefix x y k hk')) _ =
            (if h : k % 2 = 0 then _ else P.aliceRecv ⟨k, hk⟩ _ pub x (replayA k hk' x _)
              (listToBitString _ (p.transcriptPrefix x y (k + 1) hk ⟨k, Nat.lt_succ_self k⟩)))
          rw [dite_eq_right hpar, hres, hlast, listToBitString_bitStringToList]
        · change (detB ⟨k, hk⟩ hpar' y (replayB k hk' y (p.transcriptPrefix x y k hk'))).2 =
            (if h : k % 2 = 0 then _ else (detB ⟨k, hk⟩ _ y (replayB k hk' y _)).2)
          rw [dite_eq_right hpar, hres]
  refine ⟨p, hp_cost, ?_⟩
  unfold sucProbGivenPub
  rw [DetRoundProtocol.sucProb_eq_evProb, evProb_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hbit : P.runBit pub x y = PMF.pure (p.run x y) := by
    unfold runBit runTranscript
    rw [hsim x y r le_rfl, pmf_map_pure, pmf_map_pure]
    rfl
  rw [hbit]
  by_cases hrun : p.run x y = f x y
  · simp [hrun, PMF.pure_apply]
  · simp [hrun, PMF.pure_apply, Ne.symm hrun]

/-- Coin-fixing reduction: every `StatefulProtocol` with per-round cost `(C_A, C_B)` yields a
`DetRoundProtocol` with the same per-round cost and at least the same success probability on
`(μ, f)`. -/
theorem exists_det_of_statefulProtocol [Fintype X] [Fintype Y] (P : StatefulProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) {C_A C_B : ℝ} (hcost : P.HasRoundCost C_A C_B) :
    ∃ p : DetRoundProtocol X Y r, p.HasRoundCost C_A C_B ∧ P.sucProb μ f ≤ p.sucProb μ f := by
  obtain ⟨pub₀, hpub₀⟩ := exists_argmax_weighted P.pubDist (P.sucProbGivenPub μ f)
  have hstep : ∀ (k : ℕ) (hk : k ≤ r),
      ∃ Q : StatefulProtocol X Y r, Q.HasRoundCost C_A C_B ∧
        ∃ pubQ : Q.Pub,
          (∀ i : Fin r, i.val < k → Q.IsDetAt pubQ i) ∧
          P.sucProbGivenPub μ f pub₀ ≤ Q.sucProbGivenPub μ f pubQ := by
    intro k hk
    induction k with
    | zero => exact ⟨P, hcost, pub₀, fun i hi => by omega, le_rfl⟩
    | succ k ih =>
      obtain ⟨Q, hQcost, pubQ, hQdet, hQsuc⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨Q', _, hlen', pubQ', hdet_prev, hdet_k, hle⟩ :=
        Q.derandomize_one_step μ f pubQ ⟨k, hk⟩
      have hQ'cost : Q'.HasRoundCost C_A C_B := by
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · simpa [hlen'] using hQcost.1 i hi
        · simpa [hlen'] using hQcost.2 i hi
      refine ⟨Q', hQ'cost, pubQ', fun i hi => ?_, hQsuc.trans hle⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hdet_prev i hlt (hQdet i hlt)
      · exact (Fin.ext heq : i = ⟨k, hk⟩) ▸ hdet_k
  obtain ⟨Q, hQcost, pubQ, hQdet, hQsuc⟩ := hstep r le_rfl
  obtain ⟨p, hpcost, hpsuc⟩ :=
    Q.toDet_of_all_det μ f pubQ (fun i => hQdet i i.isLt) hQcost
  exact ⟨p, hpcost, (hpub₀.trans hQsuc).trans hpsuc.le⟩

/-- Every `StatefulProtocol` yields a `StandardProtocol` with the same per-round communication
budget and at least the same success probability on `(μ, f)`. -/
theorem exists_standardProtocol_of_statefulProtocol [Fintype X] [Fintype Y]
    (P : StatefulProtocol X Y r) (μ : PMF (X × Y)) (f : X → Y → Bool)
    {C_A C_B : ℝ} (hcost : P.HasRoundCost C_A C_B) :
    ∃ τ : StandardProtocol X Y r μ, τ.HasRoundCost C_A C_B ∧ P.sucProb μ f ≤ τ.sucProb f := by
  obtain ⟨p, hpcost, hpsuc⟩ := P.exists_det_of_statefulProtocol μ f hcost
  exact ⟨StandardProtocol.ofDet p μ, StandardProtocol.hasRoundCost_ofDet hpcost,
    by rwa [StandardProtocol.sucProb_ofDet]⟩

end StatefulProtocol

/-! ### Finite Integer Hash-Window Lemmas (`compression.tex:467-492`) -/

section HashWindow

/-- Probability that a uniformly random hash `h : S → Fin R` collides at two distinct points
`a ≠ b` in `S` equals `1 / R`. -/
theorem uniform_hash_collision_prob {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ} [NeZero R]
    {a b : α} (hab : a ≠ b) :
    evProb (PMF.uniformOfFintype (α → Fin R)) {h | h a = h b} = 1 / (R : ℝ) := by
  classical
  have hR : 0 < R := NeZero.pos R
  rw [evProb_eq_sum]
  have hunif : ∀ h : α → Fin R, (PMF.uniformOfFintype (α → Fin R) h).toReal =
      ((R : ℝ) ^ Fintype.card α)⁻¹ := fun h => by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow]
  simp_rw [hunif, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S_eq := (Finset.univ : Finset (α → Fin R)).filter (fun h => h a = h b)
  let e : {h : α → Fin R // h a = h b} ≃ ({x : α // x ≠ b} → Fin R) :=
    { toFun := fun ⟨h, _⟩ x => h x.val
      invFun := fun g =>
        ⟨fun x => if hx : x = b then g ⟨a, hab⟩ else g ⟨x, hx⟩, by simp [hab]⟩
      left_inv := fun ⟨h, hh⟩ => Subtype.ext <| funext fun x => by
        by_cases hx : x = b
        · simp [hx, hh]
        · simp [hx]
      right_inv := fun g => funext fun ⟨x, hx⟩ => by simp [hx] }
  have hcard_ne : Fintype.card {x : α // x ≠ b} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hcard : S_eq.card = R ^ (Fintype.card α - 1) := by
    rw [show S_eq.card = Fintype.card {h : α → Fin R // h a = h b} by
      rw [Fintype.card_subtype], Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      hcard_ne]
  have hpos_card : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
  have hpow : (R : ℝ) ^ Fintype.card α = (R : ℝ) ^ (Fintype.card α - 1) * (R : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hpos_card]
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  change (S_eq.card : ℝ) * ((R : ℝ) ^ Fintype.card α)⁻¹ = 1 / (R : ℝ)
  rw [hcard, Nat.cast_pow, hpow]
  field_simp [hR_ne]

/-- Exact uniqueness probability inside the hash window (`compression.tex:467-471`): if `a ∈ W`
(with `W : Finset α`), then a uniformly random `h : α → Fin R` satisfies
`∀ x ∈ W, x ≠ a → h x ≠ h a` with probability `(1 - 1 / R) ^ (W.card - 1)`. -/
theorem part2_hash_unique_prob {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ} [NeZero R]
    (W : Finset α) {a : α} (ha : a ∈ W) :
    evProb (PMF.uniformOfFintype (α → Fin R)) {h | ∀ x ∈ W, x ≠ a → h x ≠ h a} =
      (1 - 1 / (R : ℝ)) ^ (W.card - 1) := by
  classical
  have hR : 0 < R := NeZero.pos R
  rw [evProb_eq_sum]
  have hunif : ∀ h : α → Fin R, (PMF.uniformOfFintype (α → Fin R) h).toReal =
      ((R : ℝ) ^ Fintype.card α)⁻¹ := fun h => by
    rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow]
  simp_rw [hunif, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let S_uniq := (Finset.univ : Finset (α → Fin R)).filter (fun h => ∀ x ∈ W, x ≠ a → h x ≠ h a)
  let W' : Finset α := W.erase a
  have hW'_card : W'.card = W.card - 1 := Finset.card_erase_of_mem ha
  -- Split `S_uniq` by the value `v = h a : Fin R`.
  have hcard_fiber : ∀ v : Fin R,
      (S_uniq.filter fun h => h a = v).card =
        (R - 1) ^ (W.card - 1) * R ^ (Fintype.card α - W.card) := by
    intro v
    let e : {h : α → Fin R // (∀ x ∈ W, x ≠ a → h x ≠ h a) ∧ h a = v} ≃
        ({x : α // x ∈ W'} → {u : Fin R // u ≠ v}) × ({x : α // x ∉ W} → Fin R) :=
      { toFun := fun ⟨h, hh, hva⟩ =>
          (fun ⟨x, hx⟩ => ⟨h x, hva ▸ hh x (Finset.mem_of_mem_erase hx)
            (Finset.ne_of_mem_erase hx)⟩,
           fun ⟨x, _⟩ => h x)
        invFun := fun ⟨fW', fOut⟩ =>
          ⟨fun x =>
            if hx : x = a then v
            else if hxW : x ∈ W then (fW' ⟨x, Finset.mem_erase.mpr ⟨hx, hxW⟩⟩).val
            else fOut ⟨x, hxW⟩,
          ⟨fun x hxW hxa => by
            simp only [hxa, ↓reduceDIte, hxW]
            exact (fW' ⟨x, Finset.mem_erase.mpr ⟨hxa, hxW⟩⟩).property,
           by simp⟩⟩
        left_inv := fun ⟨h, _, hva⟩ => Subtype.ext <| funext fun x => by
          by_cases hx : x = a
          · simp [hx, hva]
          · by_cases hxW : x ∈ W <;> simp [hx, hxW]
        right_inv := fun ⟨fW', fOut⟩ => Prod.ext
          (funext fun ⟨x, hx⟩ => Subtype.ext (by
            have hx1 : x ≠ a := Finset.ne_of_mem_erase hx
            have hx2 : x ∈ W := Finset.mem_of_mem_erase hx
            simp [hx1, hx2]))
          (funext fun ⟨x, hx⟩ => by
            have hxa : x ≠ a := fun h => hx (h ▸ ha)
            simp [hxa, hx]) }
    have hcard_ne : Fintype.card {u : Fin R // u ≠ v} = R - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hcard_out : Fintype.card {x : α // x ∉ W} = Fintype.card α - W.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hfilt : (S_uniq.filter fun h => h a = v).card =
        Fintype.card {h : α → Fin R // (∀ x ∈ W, x ≠ a → h x ≠ h a) ∧ h a = v} := by
      rw [Fintype.card_subtype]
      congr 1; ext h; simp [S_uniq]
    rw [hfilt, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      hcard_ne, hcard_out, Fintype.card_coe, hW'_card, Fintype.card_fin]
  have hcard : S_uniq.card = R * (R - 1) ^ (W.card - 1) * R ^ (Fintype.card α - W.card) := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun h : α → Fin R => h a)
      (s := S_uniq) (t := (Finset.univ : Finset (Fin R))) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    simp_rw [hcard_fiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_assoc]
  have hW_pos : 1 ≤ W.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hW_le : W.card ≤ Fintype.card α := Finset.card_le_univ W
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  have hsub_cast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR, Nat.cast_one]
  change (S_uniq.card : ℝ) * ((R : ℝ) ^ Fintype.card α)⁻¹ = (1 - 1 / (R : ℝ)) ^ (W.card - 1)
  have hden : (R : ℝ) ^ Fintype.card α =
      (R : ℝ) ^ (W.card - 1) * (R : ℝ) * (R : ℝ) ^ (Fintype.card α - W.card) := by
    rw [← pow_succ, ← pow_add, show (W.card - 1) + 1 + (Fintype.card α - W.card) = Fintype.card α
      by omega]
  rw [hcard, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub_cast, hden,
    show 1 - 1 / (R : ℝ) = ((R : ℝ) - 1) / (R : ℝ) by field_simp [hR_ne], div_pow]
  field_simp [hR_ne]

/-- Outside-window collision upper bound (`compression.tex:486-491`): if `a ∉ W`, then the
probability that a uniformly random `h : α → Fin R` maps some `x ∈ W` to `h a` is at most
`W.card / R`. -/
theorem part2_hash_outside_prob {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ} [NeZero R]
    (W : Finset α) {a : α} (ha : a ∉ W) :
    evProb (PMF.uniformOfFintype (α → Fin R)) {h | ∃ x ∈ W, h x = h a} ≤
      (W.card : ℝ) / (R : ℝ) := by
  classical
  have hsub : {h : α → Fin R | ∃ x ∈ W, h x = h a} ⊆ ⋃ x ∈ W, {h : α → Fin R | h x = h a} := by
    intro h ⟨x, hxW, hxa⟩
    exact Set.mem_biUnion hxW hxa
  have hbiUnion : ∀ S : Finset α,
      evProb (PMF.uniformOfFintype (α → Fin R)) (⋃ x ∈ S, {h : α → Fin R | h x = h a}) ≤
        ∑ x ∈ S, evProb (PMF.uniformOfFintype (α → Fin R)) {h : α → Fin R | h x = h a} := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [evProb_empty]
    | insert x s hxs ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hxs]
      exact (evProb_union_le _ _ _).trans (add_le_add le_rfl ih)
  calc
    evProb (PMF.uniformOfFintype (α → Fin R)) {h | ∃ x ∈ W, h x = h a}
      ≤ evProb (PMF.uniformOfFintype (α → Fin R)) (⋃ x ∈ W, {h : α → Fin R | h x = h a}) :=
        evProb_mono _ hsub
    _ ≤ ∑ x ∈ W, evProb (PMF.uniformOfFintype (α → Fin R)) {h : α → Fin R | h x = h a} :=
        hbiUnion W
    _ = ∑ _x ∈ W, (1 / (R : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        exact uniform_hash_collision_prob hne
    _ = (W.card : ℝ) / (R : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

end HashWindow

end Papers.arxiv_2208_11152
