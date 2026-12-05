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

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.RandomizedCost
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Papers.arxiv_2208_11152.Defs
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Bounded-Round Communication Protocols

This module formalizes deterministic $r$-round alternating communication protocols with
prefix-free round alphabets (`notations.tex:73-96`):

* Kraft cardinality bounds (`card_le_two_pow_of_isPrefixFree`, `card_le_rpow_two_of_isPrefixFree`).
* `DetRoundProtocol X Y r`: per-round cost `HasRoundCost`, total worst-case cost `totalBits`,
  parallel repetition `runAllParallel`, and `Cslib.RandomizedCost` instance `randomizedCost`.
* Embedding `DetRoundProtocol.toGenProtocolBoolLast` into `GenProtocol` with the rectangle
  property (`toGenProtocolBoolLast_hasRectProp`), matching the remark at `notations.tex:92-96`.
* Discrepancy upper bound `abs_two_mul_sucProb_sub_one_le_discrepancy` (`proof_disc.tex:14-18`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability InformationTheory
open scoped BigOperators ENNReal

/-! ### Kraft cardinality bound for prefix-free binary strings -/

/-- Any finite prefix-free set of binary strings of length at most `L` has cardinality at most
`2 ^ L`. -/
theorem card_le_two_pow_of_isPrefixFree (S : Finset (List Bool)) {L : ℕ}
    (hpf : IsPrefixFree (S : Set (List Bool))) (hlen : ∀ w ∈ S, w.length ≤ L) :
    S.card ≤ 2 ^ L := by
  have hkraft := hpf.finsetSum_one_div_card_pow_length_le_one
  rw [Fintype.card_bool, Nat.cast_ofNat] at hkraft
  have hlower : (S.card : ℝ) * (1 / 2 : ℝ) ^ L ≤ ∑ w ∈ S, (1 / 2 : ℝ) ^ w.length := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun w hw =>
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (hlen w hw)
  have hprod : (S.card : ℝ) * (1 / 2 : ℝ) ^ L ≤ 1 := hlower.trans hkraft
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hreal : (S.card : ℝ) ≤ (2 : ℝ) ^ L := by
    have hmul : (S.card : ℝ) * ((1 / 2 : ℝ) ^ L * (2 : ℝ) ^ L) ≤ 1 * (2 : ℝ) ^ L := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hprod h2L.le
    rw [← mul_pow] at hmul
    norm_num at hmul
    exact hmul
  exact_mod_cast hreal

/-- Real-valued version of the Kraft cardinality bound for real length bound `T ≥ 0`. -/
theorem card_le_rpow_two_of_isPrefixFree (S : Finset (List Bool)) {T : ℝ} (hT : 0 ≤ T)
    (hpf : IsPrefixFree (S : Set (List Bool))) (hlen : ∀ w ∈ S, (w.length : ℝ) ≤ T) :
    (S.card : ℝ) ≤ (2 : ℝ) ^ T := by
  have hlenNat : ∀ w ∈ S, w.length ≤ Nat.floor T := fun w hw =>
    Nat.le_floor (hlen w hw)
  have hcard : S.card ≤ 2 ^ Nat.floor T := card_le_two_pow_of_isPrefixFree S hpf hlenNat
  calc
    (S.card : ℝ) ≤ ((2 ^ Nat.floor T : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = (2 : ℝ) ^ (Nat.floor T : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ T := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hT)

/-! ### Deterministic $r$-round protocols -/

/-- Deterministic $r$-round alternating communication protocol with prefix-free round alphabets
(`notations.tex:73-91`). Index `i : Fin r` corresponds to 1-based round `i.val + 1`:
Alice speaks when `i.val % 2 = 0` (odd 1-based rounds) and Bob speaks when `i.val % 2 = 1`
(even 1-based rounds). -/
structure DetRoundProtocol (X Y : Type*) (r : ℕ) where
  /-- Alice's message function at round `i`. -/
  aliceSend : ∀ i : Fin r, X → (Fin i.val → List Bool) → List Bool
  /-- Bob's message function at round `i`. -/
  bobSend : ∀ i : Fin r, Y → (Fin i.val → List Bool) → List Bool
  /-- Prefix-free message alphabet allowed at round `i` given prior transcript. -/
  alphabet : ∀ i : Fin r, (Fin i.val → List Bool) → Set (List Bool)
  /-- Each round's alphabet is prefix-free. -/
  alphabet_isPrefixFree : ∀ i h, IsPrefixFree (alphabet i h)
  /-- Alice's messages lie in the prefix-free alphabet on odd 1-based rounds. -/
  aliceSend_mem : ∀ i h x, i.val % 2 = 0 → aliceSend i x h ∈ alphabet i h
  /-- Bob's messages lie in the prefix-free alphabet on even 1-based rounds. -/
  bobSend_mem : ∀ i h y, i.val % 2 = 1 → bobSend i y h ∈ alphabet i h
  /-- Output bit determined by the transcript. -/
  output : (Fin r → List Bool) → Bool

namespace DetRoundProtocol

variable {X Y : Type*} {r : ℕ}

/-- Compute the first `k` messages of `p` on inputs `(x, y)`. -/
@[expose] def transcriptPrefix (p : DetRoundProtocol X Y r) (x : X) (y : Y) :
    ∀ k : ℕ, k ≤ r → (Fin k → List Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := transcriptPrefix p x y k (Nat.le_of_succ_le hk)
    let i : Fin r := ⟨k, hk⟩
    let next := if i.val % 2 = 0 then p.aliceSend i x prev else p.bobSend i y prev
    Fin.snoc prev next

/-- Full $r$-round transcript of `p` on inputs `(x, y)`. -/
@[expose] def transcript (p : DetRoundProtocol X Y r) (x : X) (y : Y) : Fin r → List Bool :=
  p.transcriptPrefix x y r le_rfl

/-- Output bit of `p` on inputs `(x, y)`. -/
@[expose] def run (p : DetRoundProtocol X Y r) (x : X) (y : Y) : Bool :=
  p.output (p.transcript x y)

/-- Evaluation of `run` in terms of `output` and `transcript`. -/
theorem run_eq (p : DetRoundProtocol X Y r) (x : X) (y : Y) :
    p.run x y = p.output (p.transcript x y) := by rfl

/-- Last entry of `transcriptPrefix` at step `k + 1`. -/
theorem transcriptPrefix_succ_last (p : DetRoundProtocol X Y r) (x : X) (y : Y)
    (k : ℕ) (hk : k < r) :
    p.transcriptPrefix x y (k + 1) hk (Fin.last k) =
      if k % 2 = 0 then
        p.aliceSend ⟨k, hk⟩ x (p.transcriptPrefix x y k (Nat.le_of_succ_le hk))
      else
        p.bobSend ⟨k, hk⟩ y (p.transcriptPrefix x y k (Nat.le_of_succ_le hk)) := by
  simp only [transcriptPrefix, Fin.snoc_last]

/-- Restriction consistency of `transcriptPrefix`. -/
theorem transcriptPrefix_eq_restrict (p : DetRoundProtocol X Y r) (x : X) (y : Y) :
    ∀ {k m : ℕ} (hk : k ≤ m) (hm : m ≤ r) (j : Fin k),
      p.transcriptPrefix x y m hm ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ =
        p.transcriptPrefix x y k (le_trans hk hm) j := by
  intro k m hk hm j
  induction m with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; exact j.elim0
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rfl
    · have hkm : k ≤ m := Nat.le_of_lt_succ hlt
      have hjlt : j.val < m := Nat.lt_of_lt_of_le j.isLt hkm
      simp only [transcriptPrefix, Fin.snoc, hjlt, ↓reduceDIte]
      exact ih hkm (Nat.le_of_succ_le hm)

/-- Round-by-round evaluation formula for `transcript`. -/
theorem transcript_apply (p : DetRoundProtocol X Y r) (x : X) (y : Y) (i : Fin r) :
    p.transcript x y i =
      if i.val % 2 = 0 then
        p.aliceSend i x (fun j : Fin i.val =>
          p.transcript x y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
      else
        p.bobSend i y (fun j : Fin i.val =>
          p.transcript x y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
  have h1 := p.transcriptPrefix_eq_restrict x y (Nat.succ_le_of_lt i.isLt) le_rfl (Fin.last i.val)
  change p.transcript x y i =
    p.transcriptPrefix x y (i.val + 1) (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) at h1
  rw [h1]
  simp only [transcriptPrefix, Fin.snoc_last]
  have hprev : p.transcriptPrefix x y i.val (Nat.le_of_lt i.isLt) =
      fun j : Fin i.val => p.transcript x y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
    funext j
    exact (p.transcriptPrefix_eq_restrict x y (Nat.le_of_lt i.isLt) le_rfl j).symm
  rw [hprev]

/-- Every message in `p.transcript x y` lies in the round's prefix-free alphabet. -/
theorem transcript_mem_alphabet (p : DetRoundProtocol X Y r) (x : X) (y : Y) (i : Fin r) :
    p.transcript x y i ∈
      p.alphabet i (fun j : Fin i.val => p.transcript x y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
  rw [transcript_apply]
  by_cases h : i.val % 2 = 0
  · rw [ite_eq_left h]
    exact p.aliceSend_mem i _ x h
  · rw [ite_eq_right h]
    exact p.bobSend_mem i _ y (by omega)

/-- Per-round communication budget: Alice sends at most `C_A` bits in every odd 1-based round,
and Bob sends at most `C_B` bits in every even 1-based round. -/
@[expose] def HasRoundCost (p : DetRoundProtocol X Y r) (C_A C_B : ℝ) : Prop :=
  (∀ i : Fin r, i.val % 2 = 0 → ∀ h x, ((p.aliceSend i x h).length : ℝ) ≤ C_A) ∧
  (∀ i : Fin r, i.val % 2 = 1 → ∀ h y, ((p.bobSend i y h).length : ℝ) ≤ C_B)

/-- Worst-case total number of bits sent by `p` over all inputs `(x, y)`. -/
def totalBits [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r) : ℕ :=
  Finset.univ.sup fun q : X × Y => ∑ i : Fin r, (p.transcript q.1 q.2 i).length

/-- Pointwise transcript length is bounded by `totalBits`. -/
theorem sum_length_transcript_le_totalBits [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (x : X) (y : Y) :
    ∑ i : Fin r, (p.transcript x y i).length ≤ p.totalBits :=
  Finset.le_sup (f := fun q : X × Y => ∑ i : Fin r, (p.transcript q.1 q.2 i).length)
    (Finset.mem_univ (x, y))

/-- Characterization of `totalBits ≤ T`. -/
theorem totalBits_le_iff [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r) (T : ℕ) :
    p.totalBits ≤ T ↔ ∀ x y, ∑ i : Fin r, (p.transcript x y i).length ≤ T := by
  simp only [totalBits, Finset.sup_le_iff, Finset.mem_univ, Prod.forall, true_implies]

/-- Constant-output deterministic $r$-round protocol sending empty strings (cost `0`). -/
@[expose] def const (b : Bool) : DetRoundProtocol X Y r where
  aliceSend _ _ _ := []
  bobSend _ _ _ := []
  alphabet _ _ := {[]}
  alphabet_isPrefixFree _ _ _ hx _ hy _ := by simp_all
  aliceSend_mem _ _ _ _ := rfl
  bobSend_mem _ _ _ _ := rfl
  output _ := b

/-- Output of the constant protocol is `b`. -/
@[simp] theorem run_const (b : Bool) (x : X) (y : Y) :
    (const (X := X) (Y := Y) (r := r) b).run x y = b := by
  unfold run const; rfl

/-- Total communication of the constant protocol is `0`. -/
@[simp] theorem totalBits_const [Fintype X] [Fintype Y] (b : Bool) :
    (const (X := X) (Y := Y) (r := r) b).totalBits = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [totalBits_le_iff]
  intro x y
  have htr : ∀ i : Fin r, (const (X := X) (Y := Y) (r := r) b).transcript x y i = [] := by
    intro i
    rw [transcript_apply]
    split_ifs <;> rfl
  simp [htr]

/-- Constant protocol satisfies any nonnegative per-round budgets. -/
theorem const_hasRoundCost {C_A C_B : ℝ} (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (b : Bool) :
    (const (X := X) (Y := Y) (r := r) b).HasRoundCost C_A C_B :=
  ⟨fun _ _ _ _ => by simp [const, hCA], fun _ _ _ _ => by simp [const, hCB]⟩

/-- Success probability of a deterministic $r$-round protocol on `f` under distribution `μ`. -/
@[expose] noncomputable def sucProb [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) : ℝ :=
  evProb μ {q | p.run q.1 q.2 = f q.1 q.2}

/-- Event-probability characterization of `DetRoundProtocol.sucProb`. -/
theorem sucProb_eq_evProb [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) :
    p.sucProb μ f = evProb μ {q | p.run q.1 q.2 = f q.1 q.2} := by rfl

/-- `DetRoundProtocol` as a `Cslib.RandomizedCost` model on `X × Y` with worst-case cost
`totalBits`. -/
@[expose] def randomizedCost (X Y : Type*) [Fintype X] [Fintype Y] (r : ℕ) :
    Cslib.RandomizedCost (DetRoundProtocol X Y r) (X × Y) Bool where
  eval p q := p.run q.1 q.2
  cost := totalBits

/-- Cost projection of `DetRoundProtocol.randomizedCost`. -/
theorem randomizedCost_cost [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r) :
    (randomizedCost X Y r).cost p = p.totalBits := by rfl

/-- Distributional error in `randomizedCost` equals `1 - sucProb`. -/
theorem distributionalError_eq_one_sub_sucProb [Fintype X] [Fintype Y]
    (p : DetRoundProtocol X Y r) (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (randomizedCost X Y r).distributionalError p μ (fun q b => f q.1 q.2 = b) =
      1 - p.sucProb μ f := by
  classical
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ
    {q : X × Y | f q.1 q.2 = p.run q.1 q.2}
  have hset : {q : X × Y | p.run q.1 q.2 = f q.1 q.2} =
      {q : X × Y | f q.1 q.2 = p.run q.1 q.2} := by
    ext q; exact eq_comm
  have herr : (randomizedCost X Y r).distributionalError p μ (fun q b => f q.1 q.2 = b) =
      (μ.toOuterMeasure {q : X × Y | f q.1 q.2 = p.run q.1 q.2}ᶜ).toReal := rfl
  rw [herr, sucProb, evProb_eq_toOuterMeasure, hset]
  linarith

/-! ### Parallel $r$-round repetition (`runAllParallel`) -/

/-- Concatenate a `Fin k`-indexed tuple of bitstrings. -/
def concatBits : ∀ {k : ℕ}, (Fin k → List Bool) → List Bool
  | 0, _ => []
  | _ + 1, ws => ws 0 ++ concatBits (fun j => ws j.succ)

/-- Length of concatenated bitstrings equals the sum of component lengths. -/
theorem length_concatBits : ∀ {k : ℕ} (ws : Fin k → List Bool),
    (concatBits ws).length = ∑ j : Fin k, (ws j).length
  | 0, _ => by simp [concatBits]
  | _ + 1, ws => by
    simp [concatBits, List.length_append, Fin.sum_univ_succ, length_concatBits]

/-- Prefix-freeness and injectivity of concatenating independent prefix-free alphabets. -/
theorem concatBits_prefixFree_and_inj : ∀ {k : ℕ} {A : Fin k → Set (List Bool)},
    (∀ j, IsPrefixFree (A j)) →
    IsPrefixFree (concatBits '' {ws : Fin k → List Bool | ∀ j, ws j ∈ A j}) ∧
      Set.InjOn concatBits {ws : Fin k → List Bool | ∀ j, ws j ∈ A j}
  | 0, _, _ => by
    constructor
    · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ _; rfl
    · intro u _ v _ _; exact funext fun j => j.elim0
  | k + 1, A, hA => by
    have ih := concatBits_prefixFree_and_inj (A := fun j : Fin k => A j.succ) (fun j => hA j.succ)
    have hhead : ∀ {u v : Fin (k + 1) → List Bool},
        (∀ j, u j ∈ A j) → (∀ j, v j ∈ A j) → concatBits u <+: concatBits v → u = v := by
      intro u v hu hv hpref
      simp only [concatBits] at hpref
      obtain ⟨s, hs⟩ := hpref
      have hs' : u 0 ++ (concatBits (fun j : Fin k => u j.succ) ++ s) =
          v 0 ++ concatBits (fun j : Fin k => v j.succ) := by
        simpa [List.append_assoc] using hs
      rcases List.append_eq_append_iff.mp hs' with ⟨t, ht, _⟩ | ⟨t, ht, _⟩
      · have heq0 : u 0 = v 0 := (hA 0) (u 0) (hu 0) (v 0) (hv 0) ⟨t, ht.symm⟩
        have htail_pref : concatBits (fun j : Fin k => u j.succ) <+:
            concatBits (fun j : Fin k => v j.succ) := by
          refine ⟨s, ?_⟩
          rw [heq0, List.append_assoc] at hs
          exact List.append_cancel_left hs
        have htail_eq : concatBits (fun j : Fin k => u j.succ) =
            concatBits (fun j : Fin k => v j.succ) :=
          ih.1 _ ⟨_, fun j => hu j.succ, rfl⟩ _ ⟨_, fun j => hv j.succ, rfl⟩ htail_pref
        have htail : (fun j : Fin k => u j.succ) = (fun j : Fin k => v j.succ) :=
          ih.2 (fun j => hu j.succ) (fun j => hv j.succ) htail_eq
        funext j
        exact Fin.cases heq0 (fun j' => congrFun htail j') j
      · have heq0 : v 0 = u 0 := (hA 0) (v 0) (hv 0) (u 0) (hu 0) ⟨t, ht.symm⟩
        have htail_pref : concatBits (fun j : Fin k => u j.succ) <+:
            concatBits (fun j : Fin k => v j.succ) := by
          refine ⟨s, ?_⟩
          rw [← heq0, List.append_assoc] at hs
          exact List.append_cancel_left hs
        have htail_eq : concatBits (fun j : Fin k => u j.succ) =
            concatBits (fun j : Fin k => v j.succ) :=
          ih.1 _ ⟨_, fun j => hu j.succ, rfl⟩ _ ⟨_, fun j => hv j.succ, rfl⟩ htail_pref
        have htail : (fun j : Fin k => u j.succ) = (fun j : Fin k => v j.succ) :=
          ih.2 (fun j => hu j.succ) (fun j => hv j.succ) htail_eq
        funext j
        exact Fin.cases heq0.symm (fun j' => congrFun htail j') j
    refine ⟨?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hpref
      exact congrArg concatBits (hhead hu hv hpref)
    · intro u hu v hv heq
      exact hhead hu hv (heq ▸ List.prefix_refl _)

/-- Recursively decode a parallel concatenated prefix `Fin m → List Bool` into `k` individual
prefixes `Fin k → Fin m → List Bool`. -/
noncomputable def decodeParallelPrefix {k : ℕ} (ps : Fin k → DetRoundProtocol X Y r) :
    ∀ m : ℕ, m ≤ r → (Fin m → List Bool) → (Fin k → Fin m → List Bool)
  | 0, _, _ => fun _ => Fin.elim0
  | m + 1, hm, h =>
    let prev := decodeParallelPrefix ps m (Nat.le_of_succ_le hm)
      (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    let i : Fin r := ⟨m, hm⟩
    let lastWord := h (Fin.last m)
    let S : Set (Fin k → List Bool) :=
      {ws | ∀ c, ws c ∈ (ps c).alphabet i (prev c)}
    let _ : Decidable (∃ ws ∈ S, concatBits ws = lastWord) := Classical.dec _
    let lastTuple : Fin k → List Bool :=
      if hex : ∃ ws ∈ S, concatBits ws = lastWord then Classical.choose hex
      else fun _ => []
    fun c => Fin.snoc (prev c) (lastTuple c)

/-- Decoding recovers each component transcript from the roundwise concatenation. -/
theorem decodeParallelPrefix_concat {k : ℕ} (ps : Fin k → DetRoundProtocol X Y r) :
    ∀ (m : ℕ) (hm : m ≤ r) (hs : Fin k → Fin m → List Bool),
      (∀ (c : Fin k) (j : Fin m),
        hs c j ∈ (ps c).alphabet ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
          (fun t : Fin j.val => hs c ⟨t.val, Nat.lt_trans t.isLt j.isLt⟩)) →
      decodeParallelPrefix ps m hm (fun j => concatBits (fun c => hs c j)) = hs := by
  intro m
  induction m with
  | zero =>
    intro _ hs _
    funext c j
    exact j.elim0
  | succ m ih =>
    intro hm hs hmem
    have hprev_mem : ∀ (c : Fin k) (j : Fin m),
        hs c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ ∈
          (ps c).alphabet ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩
            (fun t : Fin j.val => hs c ⟨t.val, Nat.lt_succ_of_lt (Nat.lt_trans t.isLt j.isLt)⟩) :=
      fun c j => hmem c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    have hprev_eq := ih (Nat.le_of_succ_le hm)
      (fun c j => hs c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) hprev_mem
    unfold decodeParallelPrefix
    dsimp only
    rw [hprev_eq]
    have hlast_mem : ∀ c : Fin k,
        hs c (Fin.last m) ∈ (ps c).alphabet ⟨m, hm⟩
          (fun j : Fin m => hs c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) :=
      fun c => hmem c (Fin.last m)
    have hex : ∃ ws ∈ {ws : Fin k → List Bool | ∀ c, ws c ∈ (ps c).alphabet ⟨m, hm⟩
        (fun j : Fin m => hs c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)},
        concatBits ws = concatBits (fun c => hs c (Fin.last m)) :=
      ⟨fun c => hs c (Fin.last m), hlast_mem, rfl⟩
    rw [dite_eq_left hex]
    have hchoose := Classical.choose_spec hex
    have hinj := (concatBits_prefixFree_and_inj (A := fun c => (ps c).alphabet ⟨m, hm⟩
      (fun j : Fin m => hs c ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (fun c => (ps c).alphabet_isPrefixFree _ _)).2
    have hEq : Classical.choose hex = fun c => hs c (Fin.last m) :=
      hinj hchoose.1 hlast_mem hchoose.2
    rw [hEq]
    funext c j
    refine Fin.lastCases (by simp) (fun t => by rw [Fin.snoc_castSucc]; rfl) j

/-- Run `k` deterministic $r$-round protocols in parallel within the same `r` rounds,
combining their `k` outputs with `g`. -/
noncomputable def runAllParallel {k : ℕ} (ps : Fin k → DetRoundProtocol X Y r)
    (g : (Fin k → Bool) → Bool) : DetRoundProtocol X Y r where
  aliceSend i x h :=
    let hs := decodeParallelPrefix ps i.val (Nat.le_of_lt i.isLt) h
    concatBits fun c => (ps c).aliceSend i x (hs c)
  bobSend i y h :=
    let hs := decodeParallelPrefix ps i.val (Nat.le_of_lt i.isLt) h
    concatBits fun c => (ps c).bobSend i y (hs c)
  alphabet i h :=
    let hs := decodeParallelPrefix ps i.val (Nat.le_of_lt i.isLt) h
    concatBits '' {ws : Fin k → List Bool | ∀ c, ws c ∈ (ps c).alphabet i (hs c)}
  alphabet_isPrefixFree i _ :=
    (concatBits_prefixFree_and_inj fun c => (ps c).alphabet_isPrefixFree i _).1
  aliceSend_mem i _ x hi :=
    ⟨_, fun c => (ps c).aliceSend_mem i _ x hi, rfl⟩
  bobSend_mem i _ y hi :=
    ⟨_, fun c => (ps c).bobSend_mem i _ y hi, rfl⟩
  output h :=
    let hs := decodeParallelPrefix ps r le_rfl h
    g fun c => (ps c).output (hs c)

/-- Round-by-round transcript of `runAllParallel`. -/
theorem transcript_runAllParallel {k : ℕ} (ps : Fin k → DetRoundProtocol X Y r)
    (g : (Fin k → Bool) → Bool) (x : X) (y : Y) :
    ∀ (m : ℕ) (hm : m ≤ r) (j : Fin m),
      (runAllParallel ps g).transcript x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ =
        concatBits fun c => (ps c).transcript x y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ := by
  intro m
  induction m with
  | zero => intro _ j; exact j.elim0
  | succ m ih =>
    intro hm j
    refine Fin.lastCases ?_ (fun t => ih (Nat.le_of_succ_le hm) t) j
    have hprev : (fun t : Fin m =>
        (runAllParallel ps g).transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩) =
        fun t : Fin m =>
          concatBits fun c => (ps c).transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩ := by
      funext t
      exact ih (Nat.le_of_succ_le hm) t
    have hdec : decodeParallelPrefix ps m (Nat.le_of_lt hm)
        (fun t : Fin m =>
          (runAllParallel ps g).transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩) =
        fun c t => (ps c).transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩ := by
      rw [hprev]
      exact decodeParallelPrefix_concat ps m (Nat.le_of_lt hm)
        (fun c t => (ps c).transcript x y ⟨t.val, Nat.lt_trans t.isLt hm⟩)
        (fun c t => (ps c).transcript_mem_alphabet x y ⟨t.val, Nat.lt_trans t.isLt hm⟩)
    change (runAllParallel ps g).transcript x y ⟨m, hm⟩ =
      concatBits fun c => (ps c).transcript x y ⟨m, hm⟩
    rw [transcript_apply]
    by_cases hodd : (⟨m, hm⟩ : Fin r).val % 2 = 0
    · rw [ite_eq_left hodd]
      change concatBits (fun c => (ps c).aliceSend ⟨m, hm⟩ x (decodeParallelPrefix ps m _ _ c)) = _
      rw [hdec]
      congr 1; funext c
      rw [transcript_apply, ite_eq_left hodd]
    · rw [ite_eq_right hodd]
      change concatBits (fun c => (ps c).bobSend ⟨m, hm⟩ y (decodeParallelPrefix ps m _ _ c)) = _
      rw [hdec]
      congr 1; funext c
      rw [transcript_apply, ite_eq_right hodd]

/-- Output of `runAllParallel` applies `g` to the individual outputs. -/
theorem run_runAllParallel {k : ℕ} (ps : Fin k → DetRoundProtocol X Y r)
    (g : (Fin k → Bool) → Bool) (x : X) (y : Y) :
    (runAllParallel ps g).run x y = g fun c => (ps c).run x y := by
  have htr : (runAllParallel ps g).transcript x y =
      fun i => concatBits fun c => (ps c).transcript x y i := by
    funext i
    exact transcript_runAllParallel ps g x y r le_rfl i
  unfold run
  change g (fun c => (ps c).output (decodeParallelPrefix ps r le_rfl
    ((runAllParallel ps g).transcript x y) c)) = _
  rw [htr, decodeParallelPrefix_concat ps r le_rfl (fun c i => (ps c).transcript x y i)
    (fun c i => (ps c).transcript_mem_alphabet x y i)]

/-- Worst-case communication cost of `runAllParallel` is at most `k * d`. -/
theorem totalBits_runAllParallel_le [Fintype X] [Fintype Y] {k d : ℕ}
    {ps : Fin k → DetRoundProtocol X Y r} {g : (Fin k → Bool) → Bool}
    (h : ∀ c, (ps c).totalBits ≤ d) :
    (runAllParallel ps g).totalBits ≤ k * d := by
  rw [totalBits_le_iff]
  intro x y
  have htr : ∀ i : Fin r,
      ((runAllParallel ps g).transcript x y i).length =
        ∑ c : Fin k, ((ps c).transcript x y i).length := by
    intro i
    rw [transcript_runAllParallel ps g x y r le_rfl i, length_concatBits]
  simp_rw [htr]
  rw [Finset.sum_comm]
  calc
    ∑ c : Fin k, ∑ i : Fin r, ((ps c).transcript x y i).length
      ≤ ∑ _c : Fin k, d :=
        Finset.sum_le_sum fun c _ => (sum_length_transcript_le_totalBits (ps c) x y).trans (h c)
    _ = k * d := by simp

/-! ### Embedding deterministic protocols into `GenProtocol` -/

/-- Reachable messages at round `i` for `p` over finite `X, Y`. -/
@[expose] def reachableMsg [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r) (i : Fin r) :
    Finset (List Bool) :=
  Finset.univ.image fun q : X × Y => p.transcript q.1 q.2 i

/-- Every realized round-`i` transcript message lies in `reachableMsg i`. -/
theorem transcript_mem_reachableMsg [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (x : X) (y : Y) (i : Fin r) : p.transcript x y i ∈ p.reachableMsg i :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩

/-- Message type family of `p` with the last round replaced by `Bool` (Remark at
`notations.tex:92-96`, for `r ≥ 1`): `M_0 = Unit`, `M_i = reachableMsg` for `1 ≤ i < r`,
and `M_r = Bool`. -/
@[expose] def msgTypeBoolLast [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r) :
    Fin (r + 1) → Type
  | ⟨0, _⟩ => Unit
  | ⟨i + 1, hi⟩ =>
    if i + 1 = r then Bool
    else {w : List Bool // w ∈ p.reachableMsg ⟨i, Nat.lt_of_succ_lt_succ hi⟩}

/-- Finiteness of each message space in `msgTypeBoolLast`. -/
instance instFintypeMsgTypeBoolLast [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (i : Fin (r + 1)) : Fintype (p.msgTypeBoolLast i) := by
  cases i with
  | mk n hn =>
    cases n with
    | zero => exact show Fintype Unit by infer_instance
    | succ m =>
      dsimp [msgTypeBoolLast]
      split_ifs <;> infer_instance

/-- Deterministic transcript in `Transcript r p.msgTypeBoolLast`, with the last message equal to
`p.run x y` (for `r ≥ 1`). -/
@[expose] def detTranscriptBoolLast [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (x : X) (y : Y) : Transcript r p.msgTypeBoolLast
  | ⟨0, _⟩ => ()
  | ⟨m + 1, hm⟩ =>
    if h : m + 1 = r then
      cast (by simp [msgTypeBoolLast, h]) (p.run x y)
    else
      cast (by simp [msgTypeBoolLast, h])
        (⟨p.transcript x y ⟨m, Nat.lt_of_succ_lt_succ hm⟩,
          Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩⟩ :
          {w : List Bool // w ∈ p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩})

/-- Generalized protocol induced by a deterministic $r$-round protocol `p` on input distribution
`μ`, with `M_r = p.run x y ∈ Bool`. -/
@[expose] noncomputable def toGenProtocolBoolLast [Fintype X] [Fintype Y]
    (p : DetRoundProtocol X Y r) (μ : PMF (X × Y)) :
    GenProtocol X Y r p.msgTypeBoolLast :=
  μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2)

/-- Pushforward characterization of `toGenProtocolBoolLast`. -/
theorem toGenProtocolBoolLast_eq_map [Fintype X] [Fintype Y]
    (p : DetRoundProtocol X Y r) (μ : PMF (X × Y)) :
    p.toGenProtocolBoolLast μ = μ.map fun q => (q.1, q.2, p.detTranscriptBoolLast q.1 q.2) := by
  rfl

/-- At the final round `m + 1 = r`, `msgTypeBoolLast` is `Bool`. -/
theorem msgTypeBoolLast_succ_eq [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    {m : ℕ} (hm : m + 1 < r + 1) (h : m + 1 = r) :
    p.msgTypeBoolLast ⟨m + 1, hm⟩ = Bool := by
  simp [msgTypeBoolLast, h]

/-- At an intermediate round `m + 1 ≠ r`, `msgTypeBoolLast` is the reachable-message subtype. -/
theorem msgTypeBoolLast_succ_ne [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    {m : ℕ} (hm : m + 1 < r + 1) (h : m + 1 ≠ r) :
    p.msgTypeBoolLast ⟨m + 1, hm⟩ =
      {w : List Bool // w ∈ p.reachableMsg ⟨m, Nat.lt_of_succ_lt_succ hm⟩} := by
  simp [msgTypeBoolLast, h]

/-- At `m + 1 = r`, `detTranscriptBoolLast` records `p.run x y`. -/
theorem detTranscriptBoolLast_succ_eq [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (x : X) (y : Y) {m : ℕ} (hm : m + 1 < r + 1) (h : m + 1 = r) :
    p.detTranscriptBoolLast x y ⟨m + 1, hm⟩ =
      cast (p.msgTypeBoolLast_succ_eq hm h).symm (p.run x y) := by
  simp [detTranscriptBoolLast, h]

/-- At `m + 1 ≠ r`, `detTranscriptBoolLast` records `p.transcript x y ⟨m, _⟩`. -/
theorem detTranscriptBoolLast_succ_ne [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (x : X) (y : Y) {m : ℕ} (hm : m + 1 < r + 1) (h : m + 1 ≠ r) :
    p.detTranscriptBoolLast x y ⟨m + 1, hm⟩ =
      cast (p.msgTypeBoolLast_succ_ne hm h).symm
        ⟨p.transcript x y ⟨m, Nat.lt_of_succ_lt_succ hm⟩,
          p.transcript_mem_reachableMsg x y ⟨m, Nat.lt_of_succ_lt_succ hm⟩⟩ := by
  simp [detTranscriptBoolLast, h]

/-- Equality of `msgLt` prefixes of `detTranscriptBoolLast` implies equality of all earlier
round transcripts. -/
theorem transcript_eq_of_msgLt_detTranscriptBoolLast [Fintype X] [Fintype Y]
    (p : DetRoundProtocol X Y r) {n : ℕ} (ht : n + 1 < r + 1) {a x' : X} {b y' : Y}
    (hlt : msgLt (p.detTranscriptBoolLast a b) ⟨n + 1, ht⟩ =
      msgLt (p.detTranscriptBoolLast x' y') ⟨n + 1, ht⟩) :
    ∀ j : Fin n,
      p.transcript a b ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_of_succ_lt_succ ht)⟩ =
        p.transcript x' y' ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_of_succ_lt_succ ht)⟩ := by
  intro j
  have hn : n < r := Nat.lt_of_succ_lt_succ ht
  have hne : j.val + 1 ≠ r := by omega
  have hj_lt : (⟨j.val + 1, by omega⟩ : Fin (r + 1)) < ⟨n + 1, ht⟩ := by
    simp [Fin.lt_def, j.isLt]
  have hcon := congrFun hlt ⟨⟨j.val + 1, by omega⟩, hj_lt⟩
  rw [msgLt_apply, msgLt_apply] at hcon
  have h1 := congrArg (fun v =>
    (cast (by simp [msgTypeBoolLast, hne]) v :
      {w : List Bool // w ∈ p.reachableMsg ⟨j.val, Nat.lt_trans j.isLt hn⟩}).1) hcon
  simpa [detTranscriptBoolLast, hne] using h1

/-- The last message type of `msgTypeBoolLast` is `Bool` whenever `r ≥ 1`. -/
theorem msgTypeBoolLast_last [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r) (hr : 1 ≤ r) :
    p.msgTypeBoolLast (Fin.last r) = Bool := by
  cases r with
  | zero => omega
  | succ r' => simp [msgTypeBoolLast, Fin.last]

/-- The last coordinate of `detTranscriptBoolLast` equals `p.run x y` whenever `r ≥ 1`. -/
theorem detTranscriptBoolLast_last [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (hr : 1 ≤ r) (x : X) (y : Y) :
    cast (p.msgTypeBoolLast_last hr) (p.detTranscriptBoolLast x y (Fin.last r)) = p.run x y := by
  cases r with
  | zero => omega
  | succ r' => simp [detTranscriptBoolLast, Fin.last]

/-- Extract the underlying bitstring from an intermediate (`j + 1 < r`) transcript entry. -/
private def extractMid [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (m : Transcript r p.msgTypeBoolLast) (j : Fin r) (hne : j.val + 1 ≠ r) : List Bool :=
  (cast (by simp [msgTypeBoolLast, hne]) (m ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :
    {w : List Bool // w ∈ p.reachableMsg j}).1

private theorem extractMid_detTranscriptBoolLast [Fintype X] [Fintype Y]
    (p : DetRoundProtocol X Y r) (x : X) (y : Y) (j : Fin r) (hne : j.val + 1 ≠ r) :
    extractMid p (p.detTranscriptBoolLast x y) j hne = p.transcript x y j := by
  simp [extractMid, detTranscriptBoolLast, hne]

/-- Every deterministic $r$-round protocol induces a generalized protocol with the rectangle
property with respect to `μ`. -/
theorem toGenProtocolBoolLast_hasRectProp [Fintype X] [Fintype Y] (p : DetRoundProtocol X Y r)
    (μ : PMF (X × Y)) :
    HasRectProp (p.toGenProtocolBoolLast μ) μ := by
  classical
  let prevOf (m : Transcript r p.msgTypeBoolLast) (i : Fin r) : Fin i.val → List Bool :=
    fun j => extractMid p m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
      (by dsimp only; have := j.isLt; have := i.isLt; omega)
  let aliceConsistent (x : X) (m : Transcript r p.msgTypeBoolLast) : Prop :=
    ∀ i : Fin r, i.val % 2 = 0 →
      if h : i.val + 1 = r then
        let full : Fin r → List Bool := fun t =>
          if ht : t.val < i.val then prevOf m i ⟨t.val, ht⟩ else p.aliceSend i x (prevOf m i)
        p.output full = cast (by unfold msgTypeBoolLast; exact ite_eq_left h) (m i.succ)
      else
        p.aliceSend i x (prevOf m i) = extractMid p m i h
  let bobConsistent (y : Y) (m : Transcript r p.msgTypeBoolLast) : Prop :=
    ∀ i : Fin r, i.val % 2 = 1 →
      if h : i.val + 1 = r then
        let full : Fin r → List Bool := fun t =>
          if ht : t.val < i.val then prevOf m i ⟨t.val, ht⟩ else p.bobSend i y (prevOf m i)
        p.output full = cast (by unfold msgTypeBoolLast; exact ite_eq_left h) (m i.succ)
      else
        p.bobSend i y (prevOf m i) = extractMid p m i h
  have hiff : ∀ x y m, p.detTranscriptBoolLast x y = m ↔
      aliceConsistent x m ∧ bobConsistent y m := by
    intro x y m
    constructor
    · rintro rfl
      have hprev_eq : ∀ i : Fin r, prevOf (p.detTranscriptBoolLast x y) i =
          fun j : Fin i.val => p.transcript x y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := fun i => by
        funext j; exact extractMid_detTranscriptBoolLast p x y _ _
      constructor
      · intro i hi
        dsimp only [aliceConsistent]
        split_ifs with hlast
        · have hfull : (fun t : Fin r =>
              if ht : t.val < i.val then prevOf (p.detTranscriptBoolLast x y) i ⟨t.val, ht⟩
              else p.aliceSend i x (prevOf (p.detTranscriptBoolLast x y) i)) =
              p.transcript x y := by
            funext t
            rw [hprev_eq i]
            by_cases ht : t.val < i.val
            · simp [ht]
            · have hti : t = i := Fin.ext (by omega)
              subst hti
              simp only [ht, ↓reduceDIte]
              rw [transcript_apply, ite_eq_left hi]
          simp only [hfull, detTranscriptBoolLast, Fin.succ, hlast, cast_cast, cast_eq, run,
            ↓reduceDIte]
        · rw [hprev_eq i, extractMid_detTranscriptBoolLast, transcript_apply, ite_eq_left hi]
      · intro i hi
        dsimp only [bobConsistent]
        split_ifs with hlast
        · have hfull : (fun t : Fin r =>
              if ht : t.val < i.val then prevOf (p.detTranscriptBoolLast x y) i ⟨t.val, ht⟩
              else p.bobSend i y (prevOf (p.detTranscriptBoolLast x y) i)) =
              p.transcript x y := by
            funext t
            rw [hprev_eq i]
            by_cases ht : t.val < i.val
            · simp [ht]
            · have hti : t = i := Fin.ext (by omega)
              subst hti
              simp only [ht, ↓reduceDIte]
              rw [transcript_apply, ite_eq_right (by omega)]
          simp only [hfull, detTranscriptBoolLast, Fin.succ, hlast, cast_cast, cast_eq, run,
            ↓reduceDIte]
        · rw [hprev_eq i, extractMid_detTranscriptBoolLast, transcript_apply,
            ite_eq_right (by omega)]
    · rintro ⟨hA, hB⟩
      have hlt : ∀ (n : ℕ) (hn : n < r) (hnot : n + 1 ≠ r),
          p.transcript x y ⟨n, hn⟩ = extractMid p m ⟨n, hn⟩ hnot := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn hnot
          have hprev : (fun j : Fin n => p.transcript x y ⟨j.val, Nat.lt_trans j.isLt hn⟩) =
              prevOf m ⟨n, hn⟩ := by
            funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn) (by omega)
          rw [transcript_apply]
          by_cases hodd : n % 2 = 0
          · rw [ite_eq_left hodd, hprev]
            have := hA ⟨n, hn⟩ hodd
            simpa [aliceConsistent, hnot] using this
          · rw [ite_eq_right hodd, hprev]
            have := hB ⟨n, hn⟩ (show (⟨n, hn⟩ : Fin r).val % 2 = 1 by dsimp only; omega)
            simpa [bobConsistent, hnot] using this
      funext idx
      cases idx with
      | mk t ht =>
        cases t with
        | zero => exact Subsingleton.elim (α := Unit) _ _
        | succ n =>
          have hn : n < r := Nat.lt_of_succ_lt_succ ht
          by_cases hlast : n + 1 = r
          · have hprev : (fun j : Fin n => p.transcript x y ⟨j.val, Nat.lt_trans j.isLt hn⟩) =
                prevOf m ⟨n, hn⟩ := by
              funext j; exact hlt j.val (Nat.lt_trans j.isLt hn) (by omega)
            have hrun : p.run x y = cast (by simp [msgTypeBoolLast, hlast]) (m ⟨n + 1, ht⟩) := by
              by_cases hodd : n % 2 = 0
              · have := hA ⟨n, hn⟩ hodd
                simp only [hlast, ↓reduceDIte, Fin.succ] at this
                rw [← this, run]
                congr 1; funext u
                by_cases hu : u.val < n
                · simp [hu, ← hprev]
                · have hun : u = ⟨n, hn⟩ :=
                    Fin.ext (show u.val = (⟨n, hn⟩ : Fin r).val by
                      dsimp only; have := u.isLt; omega)
                  subst hun
                  simp only [hu, ↓reduceDIte]
                  rw [transcript_apply, ite_eq_left hodd, hprev]
              · have := hB ⟨n, hn⟩ (show n % 2 = 1 by omega)
                simp only [hlast, ↓reduceDIte, Fin.succ] at this
                rw [← this, run]
                congr 1; funext u
                by_cases hu : u.val < n
                · simp [hu, ← hprev]
                · have hun : u = ⟨n, hn⟩ :=
                    Fin.ext (show u.val = (⟨n, hn⟩ : Fin r).val by
                      dsimp only; have := u.isLt; omega)
                  subst hun
                  simp only [hu, ↓reduceDIte]
                  rw [transcript_apply, ite_eq_right hodd, hprev]
            simp only [detTranscriptBoolLast, hlast, ↓reduceDIte]
            rw [hrun, cast_cast, cast_eq]
          · simp only [detTranscriptBoolLast, hlast, ↓reduceDIte]
            have hval := hlt n hn hlast
            apply eq_of_heq
            refine (cast_heq _ _).trans ?_
            have hsub : (⟨p.transcript x y ⟨n, hn⟩,
                Finset.mem_image.mpr ⟨(x, y), Finset.mem_univ _, rfl⟩⟩ :
                {w : List Bool // w ∈ p.reachableMsg ⟨n, hn⟩}) =
                cast (by simp [msgTypeBoolLast, hlast]) (m ⟨n + 1, ht⟩) :=
              Subtype.ext hval
            rw [hsub]
            exact cast_heq _ _
  refine ⟨fun x m => if aliceConsistent x m then 1 else 0,
    fun y m => if bobConsistent y m then 1 else 0,
    fun x m => by dsimp only; split_ifs <;> norm_num,
    fun y m => by dsimp only; split_ifs <;> norm_num,
    fun x y m => ?_⟩
  dsimp only
  have hmap : ((p.toGenProtocolBoolLast μ) (x, y, m)).toReal =
      if p.detTranscriptBoolLast x y = m then (μ (x, y)).toReal else 0 := by
    unfold toGenProtocolBoolLast
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
    · by_cases h : p.detTranscriptBoolLast x y = m
      · simp [h]
      · simp [h, Ne.symm h]
    · intro q _ hq
      have : (x, y, m) ≠ (q.1, q.2, p.detTranscriptBoolLast q.1 q.2) := fun heq =>
        hq (Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun z => z.2.1) heq).symm)
      simp [this]
    · simp
  rw [hmap]
  by_cases h : p.detTranscriptBoolLast x y = m
  · obtain ⟨ha, hb⟩ := (hiff x y m).mp h
    simp [h, ha, hb]
  · have hnot : ¬ (aliceConsistent x m ∧ bobConsistent y m) :=
      fun hab => h ((hiff x y m).mpr hab)
    by_cases ha : aliceConsistent x m
    · have hb : ¬ bobConsistent y m := fun hb => hnot ⟨ha, hb⟩
      simp [h, ha, hb]
    · simp [h, ha]

end DetRoundProtocol

/-! ### Discrepancy upper bound for deterministic $r$-round protocols (`proof_disc.tex:14-18`) -/

section DiscrepancyUpper

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Every deterministic $r$-round protocol `p` with `HasRoundCost C_A C_B` induces a rectangle
partition of `X × Y` of size at most `2 ^ (⌈r/2⌉ C_A + ⌊r/2⌋ C_B)` and therefore has correlation
with `f` bounded by `2 ^ (⌈r/2⌉ C_A + ⌊r/2⌋ C_B) * discrepancy μ f` (`proof_disc.tex:14-18`). -/
theorem abs_two_mul_sucProb_sub_one_le_discrepancy {r : ℕ} (p : DetRoundProtocol X Y r)
    (μ : PMF (X × Y)) (f : X → Y → Bool) {C_A C_B : ℝ} (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B)
    (hcost : p.HasRoundCost C_A C_B) :
    |2 * p.sucProb μ f - 1| ≤
      (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * C_A + (r / 2 : ℕ) * C_B) *
        Cslib.Communication.discrepancy μ f := by
  classical
  let TSet (k : ℕ) (hk : k ≤ r) : Finset (Fin k → List Bool) :=
    Finset.univ.image fun q : X × Y => p.transcriptPrefix q.1 q.2 k hk
  have hcard_le : ∀ (k : ℕ) (hk : k ≤ r),
      ((TSet k hk).card : ℝ) ≤ (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * C_A + (k / 2 : ℕ) * C_B) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hle : (TSet 0 (Nat.zero_le r)).card ≤ 1 := by
        have : (TSet 0 (Nat.zero_le r)).card ≤ Fintype.card (Fin 0 → List Bool) :=
          Finset.card_le_univ _
        simpa using this
      simpa using (show ((TSet 0 (Nat.zero_le r)).card : ℝ) ≤ 1 by exact_mod_cast hle)
    | succ k ih =>
      intro hk
      let proj : (Fin (k + 1) → List Bool) → Fin k → List Bool :=
        fun t j => t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      have hmaps : ∀ t ∈ TSet (k + 1) hk, proj t ∈ TSet k (Nat.le_of_succ_le hk) := by
        intro t ht
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ht
        refine Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩
        funext j
        exact (p.transcriptPrefix_eq_restrict q.1 q.2 (Nat.le_succ k) hk j).symm
      rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
      let B : ℝ := if k % 2 = 0 then C_A else C_B
      have hB : 0 ≤ B := by dsimp only [B]; split_ifs <;> assumption
      have hfib : ∀ h ∈ TSet k (Nat.le_of_succ_le hk),
          (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ) ≤ (2 : ℝ) ^ B := by
        intro h _
        let S : Finset (List Bool) :=
          ((TSet (k + 1) hk).filter fun t => proj t = h).image fun t => t (Fin.last k)
        have hcardEq : ((TSet (k + 1) hk).filter fun t => proj t = h).card = S.card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro t₁ ht₁ t₂ ht₂ hlast
          have h1 : proj t₁ = h := (Finset.mem_filter.mp ht₁).2
          have h2 : proj t₂ = h := (Finset.mem_filter.mp ht₂).2
          funext j
          refine Fin.lastCases hlast (fun j' => ?_) j
          exact (congrFun h1 j').trans (congrFun h2 j').symm
        rw [hcardEq]
        refine card_le_rpow_two_of_isPrefixFree S hB ?_ ?_
        · refine (p.alphabet_isPrefixFree ⟨k, hk⟩ h).anti ?_
          intro w hw
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨htT, htproj⟩ := Finset.mem_filter.mp ht
          obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp htT
          have hqpref : p.transcriptPrefix q.1 q.2 k (Nat.le_of_succ_le hk) = h := by
            rw [← htproj]; funext j
            exact (p.transcriptPrefix_eq_restrict q.1 q.2 (Nat.le_succ k) hk j).symm
          simp only [DetRoundProtocol.transcriptPrefix, Fin.snoc_last, hqpref]
          by_cases hk0 : k % 2 = 0
          · rw [ite_eq_left hk0]; exact p.aliceSend_mem ⟨k, hk⟩ h q.1 hk0
          · rw [ite_eq_right hk0]
            exact p.bobSend_mem ⟨k, hk⟩ h q.2 (show k % 2 = 1 by omega)
        · intro w hw
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨htT, htproj⟩ := Finset.mem_filter.mp ht
          obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp htT
          have hqpref : p.transcriptPrefix q.1 q.2 k (Nat.le_of_succ_le hk) = h := by
            rw [← htproj]; funext j
            exact (p.transcriptPrefix_eq_restrict q.1 q.2 (Nat.le_succ k) hk j).symm
          simp only [DetRoundProtocol.transcriptPrefix, Fin.snoc_last, hqpref, B]
          by_cases hk0 : k % 2 = 0
          · rw [ite_eq_left hk0, ite_eq_left hk0]; exact hcost.1 ⟨k, hk⟩ hk0 h q.1
          · rw [ite_eq_right hk0, ite_eq_right hk0]
            exact hcost.2 ⟨k, hk⟩ (show k % 2 = 1 by omega) h q.2
      calc
        ∑ h ∈ TSet k (Nat.le_of_succ_le hk),
            (((TSet (k + 1) hk).filter fun t => proj t = h).card : ℝ)
          ≤ ∑ _h ∈ TSet k (Nat.le_of_succ_le hk), (2 : ℝ) ^ B := Finset.sum_le_sum hfib
        _ = ((TSet k (Nat.le_of_succ_le hk)).card : ℝ) * (2 : ℝ) ^ B := by simp
        _ ≤ (2 : ℝ) ^ (((k + 1) / 2 : ℕ) * C_A + (k / 2 : ℕ) * C_B) * (2 : ℝ) ^ B :=
            mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (by positivity)
        _ = (2 : ℝ) ^ ((((k + 1) / 2 : ℕ) * C_A + (k / 2 : ℕ) * C_B) + B) :=
            (Real.rpow_add two_pos _ _).symm
        _ = (2 : ℝ) ^ ((((k + 1 + 1) / 2 : ℕ) * C_A + ((k + 1) / 2 : ℕ) * C_B)) := by
            congr 1
            dsimp only [B]
            by_cases hk0 : k % 2 = 0
            · rw [ite_eq_left hk0]
              have h1 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
              have h2 : (k + 1) / 2 = k / 2 := by omega
              rw [h1, h2]; push_cast; ring
            · rw [ite_eq_right hk0]
              have h1 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
              have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
              rw [h1, h2]; push_cast; ring
  have hrect : ∀ t : Fin r → List Bool,
      ∃ (A : Finset X) (B : Finset Y),
        ∀ x y, p.transcript x y = t ↔ x ∈ A ∧ y ∈ B := by
    intro t
    refine ⟨Finset.univ.filter fun x => ∀ i : Fin r, i.val % 2 = 0 →
        p.aliceSend i x (fun j => t ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) = t i,
      Finset.univ.filter fun y => ∀ i : Fin r, i.val % 2 = 1 →
        p.bobSend i y (fun j => t ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) = t i,
      fun x y => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro rfl
      constructor
      · intro i hi; rw [DetRoundProtocol.transcript_apply, ite_eq_left hi]
      · intro i hi; rw [DetRoundProtocol.transcript_apply, ite_eq_right (by omega)]
    · rintro ⟨hA, hB⟩
      funext i
      obtain ⟨n, hn⟩ := i
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rw [DetRoundProtocol.transcript_apply]
        have hprev : (fun j : Fin n => p.transcript x y ⟨j.val, Nat.lt_trans j.isLt hn⟩) =
            fun j : Fin n => t ⟨j.val, Nat.lt_trans j.isLt hn⟩ := by
          funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)
        rw [hprev]
        by_cases hodd : n % 2 = 0
        · rw [ite_eq_left hodd]; exact hA ⟨n, hn⟩ hodd
        · rw [ite_eq_right hodd]
          exact hB ⟨n, hn⟩ (show (⟨n, hn⟩ : Fin r).val % 2 = 1 by dsimp only; omega)
  have hcorr : 2 * p.sucProb μ f - 1 =
      ∑ x : X, ∑ y : Y,
        (μ (x, y)).toReal * Cslib.BitString.signVal (f x y) *
          Cslib.BitString.signVal (p.run x y) := by
    unfold DetRoundProtocol.sucProb
    rw [evProb_eq_sum, ← Cslib.Probability.PMF.sum_toReal μ, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [Set.mem_ofPred_eq, mul_assoc, Cslib.BitString.signVal_mul_signVal]
    by_cases h : p.run x y = f x y
    · simp [h, eq_comm]; ring
    · have h' : f x y ≠ p.run x y := Ne.symm h
      simp [h, h']
  rw [hcorr]
  have hpart : ∑ x : X, ∑ y : Y,
      (μ (x, y)).toReal * Cslib.BitString.signVal (f x y) *
        Cslib.BitString.signVal (p.run x y) =
      ∑ t ∈ TSet r le_rfl,
        Cslib.BitString.signVal (p.output t) *
          ∑ q ∈ (Finset.univ : Finset (X × Y)).filter (fun q => p.transcript q.1 q.2 = t),
            (μ q).toReal * Cslib.BitString.signVal (f q.1 q.2) := by
    rw [← Fintype.sum_prod_type (fun q : X × Y =>
        (μ q).toReal * Cslib.BitString.signVal (f q.1 q.2) *
          Cslib.BitString.signVal (p.run q.1 q.2)),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := TSet r le_rfl)
        (g := fun q : X × Y => p.transcript q.1 q.2)
        (fun q _ => Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqt : p.transcript q.1 q.2 = t := (Finset.mem_filter.mp hq).2
    rw [DetRoundProtocol.run, hqt]
    ring
  rw [hpart]
  calc
    |∑ t ∈ TSet r le_rfl,
        Cslib.BitString.signVal (p.output t) *
          ∑ q ∈ (Finset.univ : Finset (X × Y)).filter (fun q => p.transcript q.1 q.2 = t),
            (μ q).toReal * Cslib.BitString.signVal (f q.1 q.2)|
      ≤ ∑ t ∈ TSet r le_rfl,
          |Cslib.BitString.signVal (p.output t) *
            ∑ q ∈ (Finset.univ : Finset (X × Y)).filter (fun q => p.transcript q.1 q.2 = t),
              (μ q).toReal * Cslib.BitString.signVal (f q.1 q.2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ TSet r le_rfl, Cslib.Communication.discrepancy μ f := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, Cslib.BitString.abs_signVal, one_mul]
        obtain ⟨A, B, hAB⟩ := hrect t
        have hsum_eq : ∑ q ∈ (Finset.univ : Finset (X × Y)).filter
            (fun q => p.transcript q.1 q.2 = t),
              (μ q).toReal * Cslib.BitString.signVal (f q.1 q.2) =
            ∑ x ∈ A, ∑ y ∈ B, (μ (x, y)).toReal * Cslib.BitString.signVal (f x y) := by
          rw [← Finset.sum_product']
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext ⟨x, y⟩
          simp [hAB x y]
        rw [hsum_eq]
        exact Cslib.Communication.abs_sum_le_discrepancy μ f A B
    _ = ((TSet r le_rfl).card : ℝ) * Cslib.Communication.discrepancy μ f := by simp
    _ ≤ (2 : ℝ) ^ (((r + 1) / 2 : ℕ) * C_A + (r / 2 : ℕ) * C_B) *
          Cslib.Communication.discrepancy μ f :=
        mul_le_mul_of_nonneg_right (hcard_le r le_rfl) Cslib.Communication.discrepancy_nonneg

end DiscrepancyUpper

end Papers.arxiv_2208_11152
