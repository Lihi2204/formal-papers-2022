/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Doyen, Marie van den Bogaard,
   "Bounds for Synchronizing Markov Decision Processes", arXiv:2204.12814,
   https://arxiv.org/abs/2204.12814. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12814.AdversarialSync
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.NP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.UnaryCode

/-!
# Complexity Instances, Encodings, and Decision Problems for Adversarial Synchronizing MDPs

This module defines the finite-input instances, standard binary-weight encodings, and decision
problems for Section 6.2 (Theorem 4 and Table 2) of Doyen and van den Bogaard (`arXiv:2204.12814`):

* `MDPInstance`: a finite MDP on `Fin n` with `Fin m` actions, binary `bitWidth`-bit integer
  weights normalizing to rational initial and transition distributions, and a target set `T`.
* `encMDP : MDPInstance ↪ List Bool`: flat unary-header plus bit-array encoding
  `1^n 0 1^m 0 1^b 0 ++ targetWord ++ initWord ++ transWord`, supporting both logarithmic-space
  counter programs and polynomial-time `fun_prop` certificates.
* `MCInstance` and `encMC : MCInstance ↪ List Bool`: the specialization to Markov chains (`|A| = 1`,
  action type `Unit`) together with `MCInstance.toMDPInstance`.
* The eight MDP synchronizing membership problems (`PosEventSync`, `BoundEventSync`,
  `PosWeaklySync`, `BoundWeaklySync`, `PosAlwaysSync`, `BoundAlwaysSync`, `PosStronglySync`,
  `BoundStronglySync`) and the Markov-chain restriction `BoundWeaklySyncMC`, with exact
  combinatorial bridges to `AdversarialSync.lean`.

## Main definitions

* `MDPInstance`, `encMDP`, `MDPInstance.toMDP`, `MDPInstance.initDist`, `MDPInstance.targetSet`.
* `MCInstance`, `encMC`, `MCInstance.toMDP`, `MCInstance.toMDPInstance`.
* `PosEventSync`, `BoundEventSync`, `PosWeaklySync`, `BoundWeaklySync`, `PosAlwaysSync`,
  `BoundAlwaysSync`, `PosStronglySync`, `BoundStronglySync`, `BoundWeaklySyncMC`.

## Main results

* `MDPInstance.mem_initDist_support_iff`, `MDPInstance.mem_delta_support_iff`,
  `MDPInstance.uniformEdge_iff`: exact bit-level support characterizations.
* `MDPInstance.computableInLogSpace_n`, `MDPInstance.computableInLogSpace_m`,
  `MDPInstance.computableInLogSpace_bitWidth`, `MDPInstance.computableInLogSpace_targetWord`,
  `MDPInstance.computableInLogSpace_initWord`, `MDPInstance.computableInLogSpace_transWord`:
  logspace (and hence polytime) field extractors.
* `MCInstance.mem_winRegion_iff_toMDPInstance`: exact winning equivalence between `MCInstance`
  (over `Unit`) and its embedding `toMDPInstance` (over `Fin 1`).
* `MCInstance.mem_endComponentUnion_iff_bottom_scc`: in a Markov chain, `q ∈ ℰ` iff every state
  reachable from `q` can reach `q` back.
-/

open scoped ENNReal
open Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2204_12814

section WeightDistributions

/-- Binary integer value of a `b`-bit vector `bits : Fin b → Bool` (least-significant bit first). -/
def bitsVal {b : ℕ} (bits : Fin b → Bool) : ℕ :=
  ∑ k : Fin b, if bits k then 2 ^ (k : ℕ) else 0

/-- `bitsVal bits` is positive iff at least one bit is `true`. -/
theorem bitsVal_pos_iff {b : ℕ} (bits : Fin b → Bool) :
    0 < bitsVal bits ↔ ∃ k : Fin b, bits k = true := by
  unfold bitsVal
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k, ?_⟩
    by_contra h
    simp [Bool.eq_false_iff.mpr h] at hk
  · rintro ⟨k, hk⟩
    exact ⟨k, Finset.mem_univ k, by simp [hk, pow_pos (by norm_num : (0 : ℕ) < 2)]⟩

/-- Probability distribution on `Fin n` obtained by normalizing nonnegative integer weights with
positive total sum. -/
noncomputable def pmfOfWeights {n : ℕ} (w : Fin n → ℕ) (hw : 0 < ∑ q : Fin n, w q) :
    PMF (Fin n) :=
  PMF.ofFintype (fun q => (w q : ℝ≥0∞) / ((∑ q' : Fin n, w q' : ℕ) : ℝ≥0∞)) (by
    have hne0 : ((∑ q' : Fin n, w q' : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hw.ne'
    have hnetop : ((∑ q' : Fin n, w q' : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← Nat.cast_sum, ENNReal.inv_mul_cancel hne0 hnetop])

/-- Support characterization of `pmfOfWeights`: `q` has positive probability iff `0 < w q`. -/
theorem mem_support_pmfOfWeights_iff {n : ℕ} (w : Fin n → ℕ) (hw : 0 < ∑ q : Fin n, w q)
    (q : Fin n) : q ∈ (pmfOfWeights w hw).support ↔ 0 < w q := by
  rw [PMF.mem_support_iff]
  change (w q : ℝ≥0∞) / ((∑ q' : Fin n, w q' : ℕ) : ℝ≥0∞) ≠ 0 ↔ 0 < w q
  rw [ne_eq, ENNReal.div_eq_zero_iff]
  simp only [ENNReal.natCast_ne_top, or_false, Nat.cast_eq_zero]
  omega

end WeightDistributions

section UnarySplitting

/-- Finite-state transducer copying the leading run of `true` bits before the first `false`. -/
private def takeUnaryT : Transducer Bool Bool where
  q₀ := true
  step
    | true, true => (true, [true])
    | _, _ => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem takeUnaryT_step_true_true : takeUnaryT.step true true = (true, [true]) := rfl
private theorem takeUnaryT_step_true_false : takeUnaryT.step true false = (false, []) := rfl
private theorem takeUnaryT_step_false (b : Bool) : takeUnaryT.step false b = (false, []) := by
  cases b <;> rfl

private theorem takeUnaryT_run_false : ∀ l : List Bool, takeUnaryT.run false l = []
  | [] => rfl
  | b :: l => by
    rw [Transducer.run_cons, takeUnaryT_step_false, List.nil_append, takeUnaryT_run_false l]

private theorem takeUnaryT_eq_replicate (s : Bool) (l : List Bool) :
    List.replicate (takeUnaryT.run s l).length true = takeUnaryT.run s l := by
  induction l generalizing s with
  | nil => cases s <;> rfl
  | cons b l ih =>
    cases s
    · simp [takeUnaryT_step_false, takeUnaryT_run_false]
    · cases b
      · simp [Transducer.run_cons, takeUnaryT_step_true_false, takeUnaryT_run_false]
      · rw [Transducer.run_cons, takeUnaryT_step_true_true, List.singleton_append,
          List.length_cons, List.replicate_succ]
        exact congrArg (true :: ·) (ih true)

private theorem takeUnaryT_run_replicate :
    ∀ (m : ℕ) (l : List Bool),
      takeUnaryT.run true (List.replicate m true ++ false :: l) = List.replicate m true
  | 0, l => by
    rw [List.replicate_zero, List.nil_append, Transducer.run_cons, takeUnaryT_step_true_false,
      List.nil_append, takeUnaryT_run_false]
  | m + 1, l => by
    rw [List.replicate_succ, List.cons_append, Transducer.run_cons, takeUnaryT_step_true_true,
      List.singleton_append]
    exact congrArg (true :: ·) (takeUnaryT_run_replicate m l)

private def countUnary (w : List Bool) : ℕ :=
  (takeUnaryT.run true w).length

private theorem computableInLogSpace_countUnary :
    ComputableInLogSpace countUnary encBits encUnary :=
  takeUnaryT.computableInLogSpace fun w => takeUnaryT_eq_replicate true w

/-- Split a leading unary-delimited block `1^(f a) 0 ++ rest a` in logarithmic space. -/
theorem computableInLogSpace_splitUnary {γ : Type} {encIn : γ ↪ List Bool}
    {w rest : γ → List Bool} {f : γ → ℕ}
    (hw : ComputableInLogSpace w encIn encBits)
    (hsplit : ∀ a, w a = List.replicate (f a) true ++ false :: rest a) :
    ComputableInLogSpace f encIn encUnary ∧ ComputableInLogSpace rest encIn encBits := by
  have hf : ComputableInLogSpace f encIn encUnary :=
    (computableInLogSpace_countUnary.comp hw).congr_fun fun a => by
      rw [Function.comp_apply, hsplit a, countUnary, takeUnaryT_run_replicate,
        List.length_replicate]
  have hdrop : ComputableInLogSpace (fun a => (w a).drop (f a + 1)) encIn encBits := by fun_prop
  refine ⟨hf, hdrop.congr_fun fun a => ?_⟩
  rw [hsplit a]
  simpa [List.append_assoc] using
    (List.drop_left (l₁ := List.replicate (f a) true ++ [false]) (l₂ := rest a)).symm

private theorem replicate_true_cons_false_inj {a₁ a₂ : ℕ} {l₁ l₂ : List Bool}
    (h : List.replicate a₁ true ++ false :: l₁ = List.replicate a₂ true ++ false :: l₂) :
    a₁ = a₂ ∧ l₁ = l₂ := by
  have ha : a₁ = a₂ := by
    have h1 := congrArg (takeUnaryT.run true) h
    rw [takeUnaryT_run_replicate, takeUnaryT_run_replicate] at h1
    simpa using congrArg List.length h1
  subst ha
  exact ⟨rfl, by simpa using List.append_cancel_left h⟩

private theorem getD_flatMap_ofFn_fin {a b : ℕ} (f : Fin a → Fin b → Bool) (i : Fin a) (j : Fin b) :
    ((List.finRange a).flatMap fun x => List.ofFn (f x)).getD (i.1 * b + j.1) false = f i j := by
  have hsplit : List.finRange a =
      (List.finRange a).take i.1 ++ i :: (List.finRange a).drop (i.1 + 1) := by
    have hi : i.1 < (List.finRange a).length := by simp
    have heq : (List.finRange a)[i.1] = i := by simp
    conv_lhs => rw [← List.take_append_drop i.1 (List.finRange a)]
    rw [List.drop_eq_getElem_cons hi, heq]
  have htake_len : (((List.finRange a).take i.1).flatMap fun x => List.ofFn (f x)).length =
      i.1 * b := by
    rw [List.length_flatMap]
    have hmap : (((List.finRange a).take i.1).map fun x => (List.ofFn (f x)).length) =
        List.replicate i.1 b := by
      refine List.ext_getElem (by simp [Nat.le_of_lt i.isLt]) fun k hk1 hk2 => by simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), htake_len, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [j.isLt]), List.getElem?_ofFn]
  simp [j.isLt]

private theorem flatMap_ofFn_fin_inj {a b : ℕ} {f g : Fin a → Fin b → Bool}
    (h : ((List.finRange a).flatMap fun x => List.ofFn (f x)) =
      ((List.finRange a).flatMap fun x => List.ofFn (g x))) : f = g := by
  funext i j
  rw [← getD_flatMap_ofFn_fin f i j, ← getD_flatMap_ofFn_fin g i j, h]

end UnarySplitting

section MDPInstances

/-- Finite input instance for the synchronizing MDP membership problem: `n ≥ 1` states, `m ≥ 1`
actions, binary `bitWidth`-bit nonnegative integer weights normalizing to rational initial and
transition distributions, and a target subset `target`. -/
@[ext]
structure MDPInstance where
  /-- Number of states. -/
  n : ℕ
  /-- Number of actions. -/
  m : ℕ
  /-- Bit-width of binary integer weights. -/
  bitWidth : ℕ
  /-- Nonempty state space. -/
  hn : 0 < n
  /-- Nonempty action space. -/
  hm : 0 < m
  /-- Positive weight bit-width. -/
  hb : 0 < bitWidth
  /-- Target state indicator `T ⊆ Fin n`. -/
  target : Fin n → Bool
  /-- Binary weights for the initial distribution `d₀`. -/
  initBits : Fin n → Fin bitWidth → Bool
  /-- Binary weights for transition probabilities `δ(q, a)(q')`. -/
  transBits : Fin n → Fin m → Fin n → Fin bitWidth → Bool
  /-- Positive total initial weight. -/
  hinit : ∃ q : Fin n, ∃ k : Fin bitWidth, initBits q k = true
  /-- Positive total outgoing weight from every state-action pair. -/
  htrans : ∀ (q : Fin n) (a : Fin m), ∃ q' : Fin n, ∃ k : Fin bitWidth, transBits q a q' k = true

namespace MDPInstance

variable (I : MDPInstance)

/-- Nonemptiness of the state space `Fin I.n`. -/
theorem nonemptyState : Nonempty (Fin I.n) := ⟨⟨0, I.hn⟩⟩

/-- Nonemptiness of the action space `Fin I.m`. -/
theorem nonemptyAction : Nonempty (Fin I.m) := ⟨⟨0, I.hm⟩⟩

/-- Unnormalized initial weight of state `q`. -/
def initWeight (q : Fin I.n) : ℕ := bitsVal (I.initBits q)

/-- Unnormalized transition weight from `q` via action `a` to `q'`. -/
def transWeight (q : Fin I.n) (a : Fin I.m) (q' : Fin I.n) : ℕ := bitsVal (I.transBits q a q')

/-- Total initial weight is positive. -/
theorem initWeight_sum_pos : 0 < ∑ q : Fin I.n, I.initWeight q := by
  obtain ⟨q, k, hqk⟩ := I.hinit
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨q, Finset.mem_univ q, (bitsVal_pos_iff _).mpr ⟨k, hqk⟩⟩

/-- Total outgoing transition weight from `(q, a)` is positive. -/
theorem transWeight_sum_pos (q : Fin I.n) (a : Fin I.m) :
    0 < ∑ q' : Fin I.n, I.transWeight q a q' := by
  obtain ⟨q', k, hqk⟩ := I.htrans q a
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨q', Finset.mem_univ q', (bitsVal_pos_iff _).mpr ⟨k, hqk⟩⟩

/-- Initial probability distribution `d₀` of `I`. -/
noncomputable def initDist : PMF (Fin I.n) :=
  pmfOfWeights I.initWeight I.initWeight_sum_pos

/-- Underlying Markov decision process `M` of `I`. -/
noncomputable def toMDP : MDP (Fin I.n) (Fin I.m) where
  delta q a := pmfOfWeights (I.transWeight q a) (I.transWeight_sum_pos q a)

/-- Target state set `T ⊆ Fin I.n` of `I`. -/
def targetSet : Set (Fin I.n) := {q | I.target q = true}

/-- Membership in `I.targetSet`. -/
theorem mem_targetSet_iff (q : Fin I.n) : q ∈ I.targetSet ↔ I.target q = true := Iff.rfl

/-- Support characterization of `I.initDist`. -/
theorem mem_initDist_support_iff (q : Fin I.n) :
    q ∈ I.initDist.support ↔ ∃ k : Fin I.bitWidth, I.initBits q k = true := by
  rw [initDist, mem_support_pmfOfWeights_iff, initWeight, bitsVal_pos_iff]

/-- Support characterization of `I.toMDP.delta q a`. -/
theorem mem_delta_support_iff (q : Fin I.n) (a : Fin I.m) (q' : Fin I.n) :
    q' ∈ (I.toMDP.delta q a).support ↔ ∃ k : Fin I.bitWidth, I.transBits q a q' k = true := by
  rw [toMDP, mem_support_pmfOfWeights_iff, transWeight, bitsVal_pos_iff]

/-- Graph-edge characterization of `I.toMDP.uniformEdge`. -/
theorem uniformEdge_iff (q q' : Fin I.n) :
    I.toMDP.uniformEdge q q' ↔
      ∃ (a : Fin I.m) (k : Fin I.bitWidth), I.transBits q a q' k = true := by
  simp only [MDP.uniformEdge_iff, mem_delta_support_iff]

/-- Flat target bit-vector of length `I.n`. -/
def targetWord : List Bool := List.ofFn I.target

/-- Flat initial-weight bit-array of length `I.n * I.bitWidth`. -/
def initWord : List Bool := (List.finRange I.n).flatMap fun q => List.ofFn (I.initBits q)

/-- Flat transition-weight bit-array of length `I.n * I.m * I.n * I.bitWidth`. -/
def transWord : List Bool :=
  (List.finRange I.n).flatMap fun q =>
    (List.finRange I.m).flatMap fun a =>
      (List.finRange I.n).flatMap fun q' => List.ofFn (I.transBits q a q')

/-- Length of `I.targetWord`. -/
@[simp] theorem length_targetWord : I.targetWord.length = I.n := by simp [targetWord]

/-- Length of `I.initWord`. -/
@[simp] theorem length_initWord : I.initWord.length = I.n * I.bitWidth := by
  simp [initWord, List.length_flatMap, List.map_const']

/-- Length of `I.transWord`. -/
@[simp] theorem length_transWord : I.transWord.length = I.n * I.m * I.n * I.bitWidth := by
  simp [transWord, List.length_flatMap, List.map_const', Nat.mul_assoc]

/-- Indexing into `I.targetWord`. -/
theorem getD_targetWord (q : Fin I.n) : I.targetWord.getD q.1 false = I.target q := by
  simp [targetWord, List.getD_eq_getElem?_getD, q.isLt]

/-- Indexing into `I.initWord`. -/
theorem getD_initWord (q : Fin I.n) (k : Fin I.bitWidth) :
    I.initWord.getD (q.1 * I.bitWidth + k.1) false = I.initBits q k :=
  getD_flatMap_ofFn_fin I.initBits q k

/-- Indexing into `I.transWord`. -/
theorem getD_transWord (q : Fin I.n) (a : Fin I.m) (q' : Fin I.n) (k : Fin I.bitWidth) :
    I.transWord.getD (((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1) false =
      I.transBits q a q' k := by
  have hrowLen : ∀ (x : Fin I.n),
      ((List.finRange I.m).flatMap fun y =>
        (List.finRange I.n).flatMap fun z => List.ofFn (I.transBits x y z)).length =
      I.m * (I.n * I.bitWidth) := fun x => by
    simp [List.length_flatMap, List.map_const']
  have hactLen : ∀ (x : Fin I.n) (y : Fin I.m),
      ((List.finRange I.n).flatMap fun z => List.ofFn (I.transBits x y z)).length =
      I.n * I.bitWidth := fun x y => by
    simp [List.length_flatMap, List.map_const']
  have hstep : ∀ {α : Type} (L : List α) (f : α → List Bool) (d : ℕ)
      (hf : ∀ x ∈ L, (f x).length = d) (i : ℕ) (hi : i < L.length) (r : ℕ) (hr : r < d),
      (L.flatMap f).getD (i * d + r) false = (f L[i]).getD r false := by
    intro α L f d hf i hi r hr
    have hsp : L = L.take i ++ L[i] :: L.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i L]
      rw [List.drop_eq_getElem_cons hi]
    have htl : ((L.take i).flatMap f).length = i * d := by
      rw [List.length_flatMap]
      have hm : ((L.take i).map fun x => (f x).length) = List.replicate i d :=
        List.ext_getElem (by simp [Nat.le_of_lt hi]) fun t ht1 _ => by
          simp only [List.getElem_map, List.getElem_take, List.getElem_replicate]
          exact hf _ (List.getElem_mem _)
      rw [hm, List.sum_replicate, smul_eq_mul]
    conv_lhs => rw [hsp]
    rw [List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), htl, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hf _ (List.getElem_mem hi)]; exact hr),
      ← List.getD_eq_getElem?_getD]
  have hnb : 0 < I.n * I.bitWidth := Nat.mul_pos I.hn I.hb
  have hr2 : q'.1 * I.bitWidth + k.1 < I.n * I.bitWidth := by
    have := q'.isLt; have := k.isLt; nlinarith
  have hr1 : a.1 * (I.n * I.bitWidth) + (q'.1 * I.bitWidth + k.1) < I.m * (I.n * I.bitWidth) := by
    have ha : a.1 + 1 ≤ I.m := a.isLt
    have hmul : (a.1 + 1) * (I.n * I.bitWidth) ≤ I.m * (I.n * I.bitWidth) :=
      Nat.mul_le_mul_right _ ha
    nlinarith
  have hidx : ((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1 =
      q.1 * (I.m * (I.n * I.bitWidth)) +
        (a.1 * (I.n * I.bitWidth) + (q'.1 * I.bitWidth + k.1)) := by ring
  rw [hidx, transWord]
  have hs1 := hstep (α := Fin I.n) (List.finRange I.n)
    (fun x : Fin I.n => (List.finRange I.m).flatMap fun y =>
      (List.finRange I.n).flatMap fun z => List.ofFn (I.transBits x y z))
    (I.m * (I.n * I.bitWidth)) (fun x _ => hrowLen x) q.1 (by simp) _ hr1
  rw [hs1]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hs2 := hstep (α := Fin I.m) (List.finRange I.m)
    (fun y : Fin I.m => (List.finRange I.n).flatMap fun z => List.ofFn (I.transBits q y z))
    (I.n * I.bitWidth) (fun y _ => hactLen q y) a.1 (by simp) _ hr2
  rw [hs2]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  exact getD_flatMap_ofFn_fin (I.transBits q a) q' k

/-- Flat binary encoding of `I`: unary header `1^n 0 1^m 0 1^b 0` followed by `targetWord`,
`initWord`, and `transWord`. -/
def encode : List Bool :=
  List.replicate I.n true ++ false ::
    (List.replicate I.m true ++ false ::
      (List.replicate I.bitWidth true ++ false ::
        (I.targetWord ++ I.initWord ++ I.transWord)))

/-- Unfolding `I.encode` into its unary headers and bit-arrays. -/
theorem encode_eq :
    I.encode =
      List.replicate I.n true ++ false ::
        (List.replicate I.m true ++ false ::
          (List.replicate I.bitWidth true ++ false ::
            (List.ofFn I.target ++
              ((List.finRange I.n).flatMap fun q => List.ofFn (I.initBits q)) ++
              ((List.finRange I.n).flatMap fun q =>
                (List.finRange I.m).flatMap fun a =>
                  (List.finRange I.n).flatMap fun q' => List.ofFn (I.transBits q a q'))))) := by
  rfl

/-- Length of `I.encode`. -/
theorem length_encode :
    I.encode.length =
      I.n + I.m + I.bitWidth + 3 + I.n + I.n * I.bitWidth + I.n * I.m * I.n * I.bitWidth := by
  simp only [encode, List.length_append, List.length_replicate, List.length_cons,
    length_targetWord, length_initWord, length_transWord]
  omega

/-- Injectivity of `MDPInstance.encode`. -/
theorem encode_injective : Function.Injective MDPInstance.encode := by
  rintro ⟨n₁, m₁, b₁, hn₁, hm₁, hb₁, t₁, i₁, tr₁, hi₁, htr₁⟩
    ⟨n₂, m₂, b₂, hn₂, hm₂, hb₂, t₂, i₂, tr₂, hi₂, htr₂⟩ h
  obtain ⟨hn, h1⟩ := replicate_true_cons_false_inj h
  obtain ⟨hm, h2⟩ := replicate_true_cons_false_inj h1
  obtain ⟨hb, h3⟩ := replicate_true_cons_false_inj h2
  subst hn; subst hm; subst hb
  have htarget_eq : List.ofFn t₁ = List.ofFn t₂ := by
    have htake := congrArg (List.take n₁) h3
    simpa [targetWord, List.append_assoc] using htake
  have ht : t₁ = t₂ := List.ofFn_injective htarget_eq
  subst ht
  have hrest1 :
      initWord ⟨n₁, m₁, b₁, hn₁, hm₁, hb₁, t₁, i₁, tr₁, hi₁, htr₁⟩ ++
        transWord ⟨n₁, m₁, b₁, hn₁, hm₁, hb₁, t₁, i₁, tr₁, hi₁, htr₁⟩ =
      initWord ⟨n₁, m₁, b₁, hn₂, hm₂, hb₂, t₁, i₂, tr₂, hi₂, htr₂⟩ ++
        transWord ⟨n₁, m₁, b₁, hn₂, hm₂, hb₂, t₁, i₂, tr₂, hi₂, htr₂⟩ := by
    rw [List.append_assoc, List.append_assoc] at h3
    exact List.append_cancel_left h3
  have hinit_eq : ((List.finRange n₁).flatMap fun q => List.ofFn (i₁ q)) =
      ((List.finRange n₁).flatMap fun q => List.ofFn (i₂ q)) := by
    have htake := congrArg (List.take (n₁ * b₁)) hrest1
    have hl1 : ((List.finRange n₁).flatMap fun q => List.ofFn (i₁ q)).length = n₁ * b₁ := by
      simp [List.length_flatMap, List.map_const']
    have hl2 : ((List.finRange n₁).flatMap fun q => List.ofFn (i₂ q)).length = n₁ * b₁ := by
      simp [List.length_flatMap, List.map_const']
    simpa [initWord, List.take_left' hl1, List.take_left' hl2] using htake
  have hi : i₁ = i₂ := flatMap_ofFn_fin_inj hinit_eq
  subst hi
  let J₁ : MDPInstance := ⟨n₁, m₁, b₁, hn₁, hm₁, hb₁, t₁, i₁, tr₁, hi₁, htr₁⟩
  let J₂ : MDPInstance := ⟨n₁, m₁, b₁, hn₂, hm₂, hb₂, t₁, i₁, tr₂, hi₂, htr₂⟩
  have htrans_eq : J₁.transWord = J₂.transWord := List.append_cancel_left hrest1
  have htr : tr₁ = tr₂ := by
    funext q a q' k
    have hg := congrArg (fun l => l.getD (((q.1 * m₁ + a.1) * n₁ + q'.1) * b₁ + k.1) false)
      htrans_eq
    have h1 := J₁.getD_transWord q a q' k
    have h2 := J₂.getD_transWord q a q' k
    exact h1.symm.trans (hg.trans h2)
  subst htr
  rfl

/-- Bit lookup in the header (`1^n 0`). -/
theorem getElem?_encode_n {i : ℕ} (hi : i ≤ I.n) :
    I.encode[i]? = some (decide (i < I.n)) := by
  rcases lt_or_eq_of_le hi with hlt | rfl
  · rw [encode, List.getElem?_append_left (by simp [hlt])]; simp [hlt]
  · rw [encode, List.getElem?_append_right (by simp)]; simp

/-- Bit lookup in the header (`1^m 0`). -/
theorem getElem?_encode_m {i : ℕ} (hi : i ≤ I.m) :
    I.encode[I.n + 1 + i]? = some (decide (i < I.m)) := by
  have h1 : I.encode = (List.replicate I.n true ++ [false]) ++
      (List.replicate I.m true ++ false ::
        (List.replicate I.bitWidth true ++ false ::
          (I.targetWord ++ I.initWord ++ I.transWord))) := by
    simp [encode, List.append_assoc]
  rw [h1, List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    Nat.add_sub_cancel_left]
  rcases lt_or_eq_of_le hi with hlt | rfl
  · rw [List.getElem?_append_left (by simp [hlt])]; simp [hlt]
  · rw [List.getElem?_append_right (by simp)]; simp

/-- Bit lookup in the header (`1^b 0`). -/
theorem getElem?_encode_bitWidth {i : ℕ} (hi : i ≤ I.bitWidth) :
    I.encode[I.n + I.m + 2 + i]? = some (decide (i < I.bitWidth)) := by
  have h1 : I.encode = (List.replicate I.n true ++ [false] ++
      List.replicate I.m true ++ [false]) ++
      (List.replicate I.bitWidth true ++ false ::
        (I.targetWord ++ I.initWord ++ I.transWord)) := by
    simp [encode, List.append_assoc]
  rw [h1, List.getElem?_append_right (by simp; omega)]
  have hlen : (List.replicate I.n true ++ [false] ++ List.replicate I.m true ++ [false]).length =
      I.n + I.m + 2 := by simp; omega
  rw [hlen, Nat.add_sub_cancel_left]
  rcases lt_or_eq_of_le hi with hlt | rfl
  · rw [List.getElem?_append_left (by simp [hlt])]; simp [hlt]
  · rw [List.getElem?_append_right (by simp)]; simp

/-- Bit lookup in the body `targetWord ++ initWord ++ transWord`. -/
theorem getElem?_encode_body (i : ℕ) :
    I.encode[I.n + I.m + I.bitWidth + 3 + i]? =
      (I.targetWord ++ I.initWord ++ I.transWord)[i]? := by
  have h1 : I.encode = (List.replicate I.n true ++ [false] ++ List.replicate I.m true ++ [false] ++
      List.replicate I.bitWidth true ++ [false]) ++
      (I.targetWord ++ I.initWord ++ I.transWord) := by
    simp [encode, List.append_assoc]
  rw [h1, List.getElem?_append_right (by simp; omega)]
  have hlen : (List.replicate I.n true ++ [false] ++ List.replicate I.m true ++ [false] ++
      List.replicate I.bitWidth true ++ [false]).length = I.n + I.m + I.bitWidth + 3 := by
    simp; omega
  rw [hlen, Nat.add_sub_cancel_left]

/-- Bit lookup of `I.target q` inside `I.encode`. -/
theorem getElem?_encode_target (q : Fin I.n) :
    I.encode[I.n + I.m + I.bitWidth + 3 + q.1]? = some (I.target q) := by
  rw [getElem?_encode_body, List.append_assoc, List.getElem?_append_left (by simp [q.isLt])]
  simp [targetWord, q.isLt]

/-- Bit lookup of `I.initBits q k` inside `I.encode`. -/
theorem getElem?_encode_init (q : Fin I.n) (k : Fin I.bitWidth) :
    I.encode[I.n + I.m + I.bitWidth + 3 + I.n + (q.1 * I.bitWidth + k.1)]? =
      some (I.initBits q k) := by
  have hlt : q.1 * I.bitWidth + k.1 < I.n * I.bitWidth := by
    have := q.isLt; have := k.isLt; nlinarith
  rw [show I.n + I.m + I.bitWidth + 3 + I.n + (q.1 * I.bitWidth + k.1) =
      I.n + I.m + I.bitWidth + 3 + (I.n + (q.1 * I.bitWidth + k.1)) by omega,
    getElem?_encode_body, List.append_assoc,
    List.getElem?_append_right (by simp), length_targetWord, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [hlt])]
  have hget := I.getD_initWord q k
  rw [List.getD_eq_getElem?_getD] at hget
  have hsome : I.initWord[q.1 * I.bitWidth + k.1]? = some (I.initWord[q.1 * I.bitWidth + k.1]'(by
      simp [hlt])) := List.getElem?_eq_getElem (by simp [hlt])
  rw [hsome] at hget ⊢
  simpa using hget

/-- Bit lookup of `I.transBits q a q' k` inside `I.encode`. -/
theorem getElem?_encode_trans (q : Fin I.n) (a : Fin I.m) (q' : Fin I.n) (k : Fin I.bitWidth) :
    I.encode[I.n + I.m + I.bitWidth + 3 + I.n + I.n * I.bitWidth +
      (((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1)]? =
      some (I.transBits q a q' k) := by
  have hlt : ((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1 <
      I.n * I.m * I.n * I.bitWidth := by
    have hq := q.isLt; have ha := a.isLt; have hq' := q'.isLt; have hk := k.isLt
    have h1 : q.1 * I.m + a.1 < I.n * I.m := by nlinarith
    have h2 : (q.1 * I.m + a.1) * I.n + q'.1 < I.n * I.m * I.n := by nlinarith
    nlinarith
  rw [show I.n + I.m + I.bitWidth + 3 + I.n + I.n * I.bitWidth +
      (((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1) =
      I.n + I.m + I.bitWidth + 3 +
        (I.n + I.n * I.bitWidth + (((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1)) by omega,
    getElem?_encode_body,
    List.getElem?_append_right (by simp)]
  simp only [List.length_append, length_targetWord, length_initWord, Nat.add_sub_cancel_left]
  have hget := I.getD_transWord q a q' k
  rw [List.getD_eq_getElem?_getD] at hget
  have hsome : I.transWord[((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1]? =
      some (I.transWord[((q.1 * I.m + a.1) * I.n + q'.1) * I.bitWidth + k.1]'(by simp [hlt])) :=
    List.getElem?_eq_getElem (by simp [hlt])
  rw [hsome] at hget ⊢
  simpa using hget

end MDPInstance

/-- Canonical binary encoding of MDP instances. -/
def encMDP : MDPInstance ↪ List Bool :=
  ⟨MDPInstance.encode, MDPInstance.encode_injective⟩

/-- Unfolding `encMDP`. -/
@[simp] theorem encMDP_apply (I : MDPInstance) : encMDP I = I.encode := by rfl

namespace MDPInstance

private theorem logSpace_fields :
    ComputableInLogSpace MDPInstance.n encMDP encUnary ∧
    ComputableInLogSpace MDPInstance.m encMDP encUnary ∧
    ComputableInLogSpace MDPInstance.bitWidth encMDP encUnary ∧
    ComputableInLogSpace (fun I => I.targetWord ++ I.initWord ++ I.transWord) encMDP encBits := by
  have hraw : ComputableInLogSpace MDPInstance.encode encMDP encBits :=
    ComputableInLogSpace.of_eq fun _ => rfl
  obtain ⟨hn, h1⟩ := computableInLogSpace_splitUnary hraw fun _ => rfl
  obtain ⟨hm, h2⟩ := computableInLogSpace_splitUnary h1 fun _ => rfl
  obtain ⟨hb, hbody⟩ := computableInLogSpace_splitUnary h2 fun _ => rfl
  exact ⟨hn, hm, hb, hbody⟩

/-- Extracting `I.n` (in unary) is computable in logarithmic space. -/
@[fun_prop] theorem computableInLogSpace_n :
    ComputableInLogSpace MDPInstance.n encMDP encUnary := logSpace_fields.1

/-- Extracting `I.m` (in unary) is computable in logarithmic space. -/
@[fun_prop] theorem computableInLogSpace_m :
    ComputableInLogSpace MDPInstance.m encMDP encUnary := logSpace_fields.2.1

/-- Extracting `I.bitWidth` (in unary) is computable in logarithmic space. -/
@[fun_prop] theorem computableInLogSpace_bitWidth :
    ComputableInLogSpace MDPInstance.bitWidth encMDP encUnary := logSpace_fields.2.2.1

/-- Extracting `I.targetWord` is computable in logarithmic space. -/
@[fun_prop] theorem computableInLogSpace_targetWord :
    ComputableInLogSpace MDPInstance.targetWord encMDP encBits := by
  have hbody := logSpace_fields.2.2.2
  have htake : ComputableInLogSpace
      (fun I : MDPInstance => (I.targetWord ++ I.initWord ++ I.transWord).take I.n)
      encMDP encBits := by fun_prop
  exact htake.congr_fun fun I => by
    rw [List.append_assoc, List.take_left' I.length_targetWord]

/-- Extracting `I.initWord` is computable in logarithmic space. -/
@[fun_prop] theorem computableInLogSpace_initWord :
    ComputableInLogSpace MDPInstance.initWord encMDP encBits := by
  have hbody := logSpace_fields.2.2.2
  have hslice : ComputableInLogSpace
      (fun I : MDPInstance =>
        ((I.targetWord ++ I.initWord ++ I.transWord).drop I.n).take (I.n * I.bitWidth))
      encMDP encBits := by fun_prop
  exact hslice.congr_fun fun I => by
    rw [List.append_assoc, List.drop_left' I.length_targetWord, List.take_left' I.length_initWord]

/-- Extracting `I.transWord` is computable in logarithmic space. -/
@[fun_prop] theorem computableInLogSpace_transWord :
    ComputableInLogSpace MDPInstance.transWord encMDP encBits := by
  have hbody := logSpace_fields.2.2.2
  have hdrop : ComputableInLogSpace
      (fun I : MDPInstance =>
        (I.targetWord ++ I.initWord ++ I.transWord).drop (I.n + I.n * I.bitWidth))
      encMDP encBits := by fun_prop
  exact hdrop.congr_fun fun I => by
    have hl : (I.targetWord ++ I.initWord).length = I.n + I.n * I.bitWidth := by simp
    rw [List.drop_left' hl]

/-- Extracting `I.n` (in unary) is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_n :
    ComputableInPolyTime MDPInstance.n encMDP encUnary :=
  computableInLogSpace_n.computableInPolyTime

/-- Extracting `I.m` (in unary) is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_m :
    ComputableInPolyTime MDPInstance.m encMDP encUnary :=
  computableInLogSpace_m.computableInPolyTime

/-- Extracting `I.bitWidth` (in unary) is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_bitWidth :
    ComputableInPolyTime MDPInstance.bitWidth encMDP encUnary :=
  computableInLogSpace_bitWidth.computableInPolyTime

/-- Extracting `I.targetWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_targetWord :
    ComputableInPolyTime MDPInstance.targetWord encMDP encBits :=
  computableInLogSpace_targetWord.computableInPolyTime

/-- Extracting `I.initWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_initWord :
    ComputableInPolyTime MDPInstance.initWord encMDP encBits :=
  computableInLogSpace_initWord.computableInPolyTime

/-- Extracting `I.transWord` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_transWord :
    ComputableInPolyTime MDPInstance.transWord encMDP encBits :=
  computableInLogSpace_transWord.computableInPolyTime

end MDPInstance

end MDPInstances

section MCInstances

/-- Finite input instance for a Markov chain (singleton action set `Unit`): `n ≥ 1` states,
`bitWidth`-bit binary integer weights for the initial distribution and transitions, and a target
set `target`. -/
@[ext]
structure MCInstance where
  /-- Number of states. -/
  n : ℕ
  /-- Bit-width of binary integer weights. -/
  bitWidth : ℕ
  /-- Nonempty state space. -/
  hn : 0 < n
  /-- Positive weight bit-width. -/
  hb : 0 < bitWidth
  /-- Target state indicator `T ⊆ Fin n`. -/
  target : Fin n → Bool
  /-- Binary weights for the initial distribution `d₀`. -/
  initBits : Fin n → Fin bitWidth → Bool
  /-- Binary weights for transition probabilities `δ(q)(q')`. -/
  transBits : Fin n → Fin n → Fin bitWidth → Bool
  /-- Positive total initial weight. -/
  hinit : ∃ q : Fin n, ∃ k : Fin bitWidth, initBits q k = true
  /-- Positive total outgoing weight from every state. -/
  htrans : ∀ q : Fin n, ∃ q' : Fin n, ∃ k : Fin bitWidth, transBits q q' k = true

namespace MCInstance

variable (I : MCInstance)

/-- Nonemptiness of the state space `Fin I.n`. -/
theorem nonemptyState : Nonempty (Fin I.n) := ⟨⟨0, I.hn⟩⟩

/-- Unnormalized initial weight of state `q`. -/
def initWeight (q : Fin I.n) : ℕ := bitsVal (I.initBits q)

/-- Unnormalized transition weight from `q` to `q'`. -/
def transWeight (q q' : Fin I.n) : ℕ := bitsVal (I.transBits q q')

/-- Total initial weight is positive. -/
theorem initWeight_sum_pos : 0 < ∑ q : Fin I.n, I.initWeight q := by
  obtain ⟨q, k, hqk⟩ := I.hinit
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨q, Finset.mem_univ q, (bitsVal_pos_iff _).mpr ⟨k, hqk⟩⟩

/-- Total outgoing transition weight from `q` is positive. -/
theorem transWeight_sum_pos (q : Fin I.n) : 0 < ∑ q' : Fin I.n, I.transWeight q q' := by
  obtain ⟨q', k, hqk⟩ := I.htrans q
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨q', Finset.mem_univ q', (bitsVal_pos_iff _).mpr ⟨k, hqk⟩⟩

/-- Initial distribution `d₀` of the Markov chain `I`. -/
noncomputable def initDist : PMF (Fin I.n) :=
  pmfOfWeights I.initWeight I.initWeight_sum_pos

/-- Underlying Markov chain (MDP with singleton action type `Unit`). -/
noncomputable def toMDP : MDP (Fin I.n) Unit where
  delta q _ := pmfOfWeights (I.transWeight q) (I.transWeight_sum_pos q)

/-- Target state set `T ⊆ Fin I.n` of `I`. -/
def targetSet : Set (Fin I.n) := {q | I.target q = true}

/-- View a Markov chain instance as a `1`-action `MDPInstance`. -/
@[expose] def toMDPInstance : MDPInstance where
  n := I.n
  m := 1
  bitWidth := I.bitWidth
  hn := I.hn
  hm := Nat.one_pos
  hb := I.hb
  target := I.target
  initBits := I.initBits
  transBits q _ q' k := I.transBits q q' k
  hinit := I.hinit
  htrans q _ := I.htrans q

/-- Flat target bit-vector of length `I.n`. -/
def targetWord : List Bool := List.ofFn I.target

/-- Flat initial-weight bit-array of length `I.n * I.bitWidth`. -/
def initWord : List Bool := (List.finRange I.n).flatMap fun q => List.ofFn (I.initBits q)

/-- Flat transition-weight bit-array of length `I.n * I.n * I.bitWidth`. -/
def transWord : List Bool :=
  (List.finRange I.n).flatMap fun q =>
    (List.finRange I.n).flatMap fun q' => List.ofFn (I.transBits q q')

/-- Flat encoding of `I`: `1^n 0 1^b 0 ++ targetWord ++ initWord ++ transWord`. -/
def encode : List Bool :=
  List.replicate I.n true ++ false ::
    (List.replicate I.bitWidth true ++ false ::
      (I.targetWord ++ I.initWord ++ I.transWord))

/-- Unfolding `I.encode` into its unary headers and bit-arrays. -/
theorem encode_eq :
    I.encode =
      List.replicate I.n true ++ false ::
        (List.replicate I.bitWidth true ++ false ::
          (List.ofFn I.target ++
            ((List.finRange I.n).flatMap fun q => List.ofFn (I.initBits q)) ++
            ((List.finRange I.n).flatMap fun q =>
              (List.finRange I.n).flatMap fun q' => List.ofFn (I.transBits q q')))) := by rfl

/-- `toMDPInstance.transWord` equals `I.transWord`. -/
theorem toMDPInstance_transWord : I.toMDPInstance.transWord = I.transWord := by
  simp [toMDPInstance, MDPInstance.transWord, transWord, List.finRange_succ]

/-- `toMDPInstance.encode` simply inserts `1 0` (i.e. `m = 1`) after `1^n 0` in `I.encode`. -/
theorem toMDPInstance_encode :
    I.toMDPInstance.encode =
      List.replicate I.n true ++ false ::
        (true :: false ::
          (List.replicate I.bitWidth true ++ false ::
            (I.targetWord ++ I.initWord ++ I.transWord))) := by
  rw [MDPInstance.encode, toMDPInstance_transWord]
  simp [toMDPInstance, MDPInstance.targetWord, MDPInstance.initWord, targetWord, initWord]

/-- Injectivity of `MCInstance.encode`. -/
theorem encode_injective : Function.Injective MCInstance.encode := by
  rintro ⟨n₁, b₁, hn₁, hb₁, t₁, i₁, tr₁, hi₁, htr₁⟩
    ⟨n₂, b₂, hn₂, hb₂, t₂, i₂, tr₂, hi₂, htr₂⟩ h
  obtain ⟨hn, h1⟩ := replicate_true_cons_false_inj h
  obtain ⟨hb, h2⟩ := replicate_true_cons_false_inj h1
  subst hn; subst hb
  have hmdp : (⟨n₁, b₁, hn₁, hb₁, t₁, i₁, tr₁, hi₁, htr₁⟩ : MCInstance).toMDPInstance.encode =
      (⟨n₁, b₁, hn₂, hb₂, t₂, i₂, tr₂, hi₂, htr₂⟩ : MCInstance).toMDPInstance.encode := by
    rw [toMDPInstance_encode, toMDPInstance_encode, h2]
  have heq := MDPInstance.encode_injective hmdp
  simp only [toMDPInstance, MDPInstance.mk.injEq, heq_eq_eq, true_and] at heq
  obtain ⟨rfl, rfl, htr⟩ := heq
  have htr' : tr₁ = tr₂ := by
    funext q q' k
    exact congrFun (congrFun (congrFun (congrFun htr q) 0) q') k
  subst htr'
  rfl

end MCInstance

/-- Canonical binary encoding of Markov chain instances. -/
def encMC : MCInstance ↪ List Bool :=
  ⟨MCInstance.encode, MCInstance.encode_injective⟩

/-- Unfolding `encMC`. -/
@[simp] theorem encMC_apply (I : MCInstance) : encMC I = I.encode := by rfl

namespace MCInstance

variable (I : MCInstance)

/-- Embedding `MCInstance → MDPInstance` is computable in logarithmic space. -/
theorem computableInLogSpace_toMDPInstance :
    ComputableInLogSpace MCInstance.toMDPInstance encMC encMDP := by
  have hraw : ComputableInLogSpace MCInstance.encode encMC encBits :=
    ComputableInLogSpace.of_eq fun _ => rfl
  obtain ⟨hn, hrest⟩ := computableInLogSpace_splitUnary hraw fun _ => rfl
  have hout : ComputableInLogSpace
      (fun I : MCInstance =>
        List.replicate I.n true ++ ([false, true, false] ++
          (List.replicate I.bitWidth true ++ false ::
            (I.targetWord ++ I.initWord ++ I.transWord)))) encMC encBits := by
    have hconst : ComputableInLogSpace (fun _ : MCInstance => [false, true, false]) encMC encBits :=
      ComputableInLogSpace.const _
    have hrep : ComputableInLogSpace (fun I : MCInstance => List.replicate I.n true)
        encMC encBits := by fun_prop
    exact ComputableInLogSpace.bitsAppend hrep (ComputableInLogSpace.bitsAppend hconst hrest)
  exact hout.congr fun I => by
    rw [encMDP_apply, toMDPInstance_encode]; simp [List.append_assoc]

/-- Membership in `I.targetSet`. -/
theorem mem_targetSet_iff (q : Fin I.n) : q ∈ I.targetSet ↔ I.target q = true := Iff.rfl

/-- Support characterization of `I.initDist`. -/
theorem mem_initDist_support_iff (q : Fin I.n) :
    q ∈ I.initDist.support ↔ ∃ k : Fin I.bitWidth, I.initBits q k = true := by
  rw [initDist, mem_support_pmfOfWeights_iff, initWeight, bitsVal_pos_iff]

/-- Initial support coincides between `I` and `I.toMDPInstance`. -/
theorem mem_initDist_support_iff_toMDPInstance (q : Fin I.n) :
    q ∈ I.initDist.support ↔ q ∈ I.toMDPInstance.initDist.support :=
  (I.mem_initDist_support_iff q).trans (I.toMDPInstance.mem_initDist_support_iff q).symm

/-- Target membership coincides between `I` and `I.toMDPInstance`. -/
theorem mem_targetSet_iff_toMDPInstance (q : Fin I.n) :
    q ∈ I.targetSet ↔ q ∈ I.toMDPInstance.targetSet := Iff.rfl

/-- Support characterization of `I.toMDP.uniformEdge`. -/
theorem uniformEdge_iff (q q' : Fin I.n) :
    I.toMDP.uniformEdge q q' ↔ ∃ k : Fin I.bitWidth, I.transBits q q' k = true := by
  simp only [MDP.uniformEdge_iff, toMDP, mem_support_pmfOfWeights_iff, transWeight,
    bitsVal_pos_iff, exists_const]

/-- `I.toMDP.uniformEdge` coincides with `I.toMDPInstance.toMDP.uniformEdge`. -/
theorem uniformEdge_iff_toMDPInstance (q q' : Fin I.n) :
    I.toMDP.uniformEdge q q' ↔ I.toMDPInstance.toMDP.uniformEdge q q' := by
  have h1 := I.uniformEdge_iff q q'
  have h2 := I.toMDPInstance.uniformEdge_iff q q'
  rw [h1, h2]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨⟨0, I.toMDPInstance.hm⟩, k, hk⟩
  · rintro ⟨_, k, hk⟩; exact ⟨k, hk⟩

/-- In any Markov chain (singleton action set `Unit`), a state `q` belongs to `ℰ` iff every state
reachable from `q` can reach `q` back (i.e., `q` lies in a bottom strongly connected component). -/
theorem mem_endComponentUnion_iff_bottom_scc (q : Fin I.n) :
    q ∈ I.toMDP.endComponentUnion ↔
      ∀ u : Fin I.n,
        Relation.ReflTransGen I.toMDP.uniformEdge q u →
        Relation.ReflTransGen I.toMDP.uniformEdge u q := by
  constructor
  · intro hqE u hqu
    obtain ⟨C, hEC, hqC⟩ := I.toMDP.mem_endComponentUnion_iff.mp hqE
    obtain ⟨_, hclosed, hconn⟩ := I.toMDP.isEndComponent_iff.mp hEC
    have hstep_C : ∀ x y, x ∈ C → I.toMDP.uniformEdge x y → y ∈ C := by
      intro x y hxC hxy
      obtain ⟨_, hy⟩ := (I.toMDP.uniformEdge_iff).mp hxy
      obtain ⟨_, ha⟩ := (I.toMDP.isClosed_iff.mp hclosed) x hxC
      exact (I.toMDP.mem_stayActions_iff.mp ha) hy
    have huC : u ∈ C := by
      induction hqu with
      | refl => exact hqC
      | tail _ hstep ih => exact hstep_C _ _ ih hstep
    exact Relation.ReflTransGen.mono
      (fun x y hxy =>
        let ⟨_, _, a, _, hs⟩ := I.toMDP.ecEdge_iff.mp hxy
        (I.toMDP.uniformEdge_iff).mpr ⟨a, hs⟩)
      u q (hconn u huC q hqC)
  · intro hbot
    let C : Set (Fin I.n) := {u | Relation.ReflTransGen I.toMDP.uniformEdge q u}
    rw [I.toMDP.mem_endComponentUnion_iff]
    refine ⟨C, (I.toMDP.isEndComponent_iff).mpr ⟨⟨q, .refl⟩, ?_, ?_⟩, .refl⟩
    · rw [I.toMDP.isClosed_iff]
      intro u hu
      refine ⟨(), (I.toMDP.mem_stayActions_iff).mpr fun v hv => ?_⟩
      exact Relation.ReflTransGen.tail hu ((I.toMDP.uniformEdge_iff).mpr ⟨(), hv⟩)
    · intro u hu v hv
      have hsub : ∀ x y, x ∈ C → I.toMDP.uniformEdge x y → I.toMDP.ecEdge C x y := by
        intro x y hx hxy
        obtain ⟨_, hy⟩ := (I.toMDP.uniformEdge_iff).mp hxy
        have hyC : y ∈ C := Relation.ReflTransGen.tail hx hxy
        exact (I.toMDP.ecEdge_iff).mpr ⟨hx, hyC, (),
          (I.toMDP.mem_stayActions_iff).mpr fun z hz =>
            Relation.ReflTransGen.tail hx ((I.toMDP.uniformEdge_iff).mpr ⟨(), hz⟩), hy⟩
      have hlift : ∀ x y, x ∈ C → Relation.ReflTransGen I.toMDP.uniformEdge x y →
          Relation.ReflTransGen (I.toMDP.ecEdge C) x y := by
        intro x y hx hxy
        induction hxy with
        | refl => exact .refl
        | tail hxw hwy ih =>
          have hwC : _ ∈ C := Relation.ReflTransGen.trans hx hxw
          exact Relation.ReflTransGen.tail ih (hsub _ _ hwC hwy)
      exact Relation.ReflTransGen.trans (hlift u q hu (hbot u hu)) (hlift q v .refl hv)

/-- Winning equivalence between `I.toMDP` (over `Unit`) and `I.toMDPInstance.toMDP` (over
`Fin 1`): distributions are identical under every strategy because both have a unique action. -/
theorem mem_winRegion_iff_toMDPInstance (mode : SyncMode) (win : WinMode) :
    I.initDist ∈ I.toMDP.winRegion mode win I.targetSet ↔
      I.toMDPInstance.initDist ∈
        I.toMDPInstance.toMDP.winRegion mode win I.toMDPInstance.targetSet := by
  let a0 : Fin I.toMDPInstance.m := ⟨0, I.toMDPInstance.hm⟩
  have hdist_eq : ∀ (σ₁ : Strategy (Fin I.n) Unit)
      (σ₂ : Strategy (Fin I.toMDPInstance.n) (Fin I.toMDPInstance.m)) (i : ℕ),
      I.toMDP.dist I.initDist σ₁ i = I.toMDPInstance.toMDP.dist I.toMDPInstance.initDist σ₂ i := by
    intro σ₁ σ₂ i
    have huniv1 : ∀ ρ, σ₁ ρ = PMF.pure () := fun ρ => by
      ext ⟨⟩
      have hsum := (σ₁ ρ).tsum_coe
      simpa using hsum
    have huniv2 : ∀ ρ, σ₂ ρ = PMF.pure a0 := fun ρ => by
      have hm1 : I.toMDPInstance.m = 1 := rfl
      ext a
      have ha : a = a0 := Fin.ext (by have := a.isLt; simp only [a0]; omega)
      subst ha
      have hsum := (σ₂ ρ).tsum_coe
      rw [tsum_fintype, Finset.sum_eq_single a0] at hsum
      · simpa using hsum
      · intro b _ hb
        exact absurd (Fin.ext (by have := b.isLt; simp only [a0]; omega)) hb
      · intro h; exact absurd (Finset.mem_univ a0) h
    have hmk1 : σ₁ = Strategy.ofMemoryless (fun _ => PMF.pure ()) :=
      funext fun ρ => by rw [Strategy.ofMemoryless_apply]; exact huniv1 ρ
    have hmk2 : σ₂ = Strategy.ofMemoryless (fun _ => PMF.pure a0) :=
      funext fun ρ => by rw [Strategy.ofMemoryless_apply]; exact huniv2 ρ
    rw [hmk1, hmk2]
    induction i with
    | zero =>
      rw [I.toMDP.dist_zero, I.toMDPInstance.toMDP.dist_zero]
      rfl
    | succ i ih =>
      have hsucc1 := dist_ofMemoryless_succ I.toMDP I.initDist (fun _ => PMF.pure ()) i
      have hsucc2 := dist_ofMemoryless_succ I.toMDPInstance.toMDP I.toMDPInstance.initDist
        (fun _ => PMF.pure a0) i
      rw [hsucc1, hsucc2, ih]
      congr 1; funext q
      rw [PMF.pure_bind, PMF.pure_bind]
      rfl
  have htgt_eq : I.targetSet = I.toMDPInstance.targetSet := rfl
  let σ₁0 : Strategy (Fin I.n) Unit := Strategy.ofMemoryless fun _ => PMF.pure ()
  let σ₂0 : Strategy (Fin I.toMDPInstance.n) (Fin I.toMDPInstance.m) :=
    Strategy.ofMemoryless fun _ => PMF.pure a0
  have hseq : ∀ σ₁ σ₂, I.toMDP.dist I.initDist σ₁ =
      I.toMDPInstance.toMDP.dist I.toMDPInstance.initDist σ₂ :=
    fun σ₁ σ₂ => funext (hdist_eq σ₁ σ₂)
  cases win with
  | sure =>
    rw [MDP.mem_winRegion_sure_iff, MDP.mem_winRegion_sure_iff, htgt_eq]
    exact ⟨fun ⟨σ, h⟩ => ⟨σ₂0, hseq σ σ₂0 ▸ h⟩, fun ⟨σ, h⟩ => ⟨σ₁0, (hseq σ₁0 σ).symm ▸ h⟩⟩
  | almost =>
    rw [MDP.mem_winRegion_almost_iff, MDP.mem_winRegion_almost_iff, htgt_eq]
    exact ⟨fun ⟨σ, h⟩ => ⟨σ₂0, fun ε hε => hseq σ σ₂0 ▸ h ε hε⟩,
      fun ⟨σ, h⟩ => ⟨σ₁0, fun ε hε => (hseq σ₁0 σ).symm ▸ h ε hε⟩⟩
  | limit =>
    rw [MDP.mem_winRegion_limit_iff, MDP.mem_winRegion_limit_iff, htgt_eq]
    exact ⟨fun h ε hε => let ⟨σ, hσ⟩ := h ε hε; ⟨σ₂0, hseq σ σ₂0 ▸ hσ⟩,
      fun h ε hε => let ⟨σ, hσ⟩ := h ε hε; ⟨σ₁0, (hseq σ₁0 σ).symm ▸ hσ⟩⟩
  | positive =>
    rw [MDP.mem_winRegion_positive_iff, MDP.mem_winRegion_positive_iff, htgt_eq]
    exact ⟨fun ⟨σ, h⟩ => ⟨σ₂0, hseq σ σ₂0 ▸ h⟩, fun ⟨σ, h⟩ => ⟨σ₁0, (hseq σ₁0 σ).symm ▸ h⟩⟩
  | bounded =>
    rw [MDP.mem_winRegion_bounded_iff, MDP.mem_winRegion_bounded_iff, htgt_eq]
    exact ⟨fun ⟨σ, ε, hε, h⟩ => ⟨σ₂0, ε, hε, hseq σ σ₂0 ▸ h⟩,
      fun ⟨σ, ε, hε, h⟩ => ⟨σ₁0, ε, hε, (hseq σ₁0 σ).symm ▸ h⟩⟩

end MCInstance

end MCInstances

section DecisionProblems

/-- Membership problem for **positively eventually synchronizing** MDPs. -/
def PosEventSync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .event .positive I.targetSet}

/-- Membership problem for **boundedly eventually synchronizing** MDPs. -/
def BoundEventSync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .event .bounded I.targetSet}

/-- Membership problem for **positively weakly synchronizing** MDPs. -/
def PosWeaklySync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .weakly .positive I.targetSet}

/-- Membership problem for **boundedly weakly synchronizing** MDPs. -/
def BoundWeaklySync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .weakly .bounded I.targetSet}

/-- Membership problem for **positively always synchronizing** MDPs. -/
def PosAlwaysSync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .always .positive I.targetSet}

/-- Membership problem for **boundedly always synchronizing** MDPs. -/
def BoundAlwaysSync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .always .bounded I.targetSet}

/-- Membership problem for **positively strongly synchronizing** MDPs. -/
def PosStronglySync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .strongly .positive I.targetSet}

/-- Membership problem for **boundedly strongly synchronizing** MDPs. -/
def BoundStronglySync : Set MDPInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .strongly .bounded I.targetSet}

/-- Membership problem for **boundedly weakly synchronizing** Markov chains (`|A| = 1`). -/
def BoundWeaklySyncMC : Set MCInstance :=
  {I | I.initDist ∈ I.toMDP.winRegion .weakly .bounded I.targetSet}

/-- Positive and bounded eventually synchronizing coincide as decision problems. -/
theorem posEventSync_eq_boundEventSync : PosEventSync = BoundEventSync := by
  ext I
  change I.initDist ∈ I.toMDP.winRegion .event .positive I.targetSet ↔
    I.initDist ∈ I.toMDP.winRegion .event .bounded I.targetSet
  rw [I.toMDP.winRegion_event_positive_eq_bounded]

/-- Combinatorial characterization of `PosEventSync`. -/
theorem mem_posEventSync_iff (I : MDPInstance) :
    I ∈ PosEventSync ↔
      ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.targetSet,
        Relation.ReflTransGen I.toMDP.uniformEdge q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  exact I.toMDP.mem_winRegion_event_positive_iff_reach I.initDist I.targetSet

/-- Combinatorial characterization of `BoundEventSync`. -/
theorem mem_boundEventSync_iff (I : MDPInstance) :
    I ∈ BoundEventSync ↔
      ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.targetSet,
        Relation.ReflTransGen I.toMDP.uniformEdge q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  exact I.toMDP.mem_winRegion_event_bounded_iff_reach I.initDist I.targetSet

/-- Combinatorial characterization of `PosWeaklySync`. -/
theorem mem_posWeaklySync_iff (I : MDPInstance) :
    I ∈ PosWeaklySync ↔
      ∃ q₀ ∈ I.initDist.support, ∃ v : Fin I.n, ∃ q ∈ I.targetSet,
        Relation.ReflTransGen I.toMDP.uniformEdge q₀ v ∧
        Relation.TransGen I.toMDP.uniformEdge v v ∧
        Relation.ReflTransGen I.toMDP.uniformEdge v q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  exact I.toMDP.mem_winRegion_weakly_positive_iff_reach_cycle I.initDist I.targetSet

/-- Combinatorial characterization of `BoundWeaklySync`. -/
theorem mem_boundWeaklySync_iff (I : MDPInstance) :
    I ∈ BoundWeaklySync ↔
      ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.toMDP.endComponentUnion ∩ I.targetSet,
        Relation.ReflTransGen I.toMDP.uniformEdge q₀ q := by
  let _ : Nonempty (Fin I.n) := I.nonemptyState
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  exact I.toMDP.mem_winRegion_weakly_bounded_iff_reach_ec I.initDist I.targetSet

/-- Combinatorial characterization of `BoundWeaklySyncMC` via bottom SCCs. -/
theorem mem_boundWeaklySyncMC_iff (I : MCInstance) :
    I ∈ BoundWeaklySyncMC ↔
      ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.targetSet,
        Relation.ReflTransGen I.toMDP.uniformEdge q₀ q ∧
        ∀ u : Fin I.n,
          Relation.ReflTransGen I.toMDP.uniformEdge q u →
          Relation.ReflTransGen I.toMDP.uniformEdge u q := by
  let _ : Nonempty (Fin I.n) := I.nonemptyState
  change I.initDist ∈ I.toMDP.winRegion .weakly .bounded I.targetSet ↔ _
  rw [I.toMDP.mem_winRegion_weakly_bounded_iff_reach_ec]
  constructor
  · rintro ⟨q₀, hq₀, q, ⟨hqE, hqT⟩, hrt⟩
    exact ⟨q₀, hq₀, q, hqT, hrt, (I.mem_endComponentUnion_iff_bottom_scc q).mp hqE⟩
  · rintro ⟨q₀, hq₀, q, hqT, hrt, hbot⟩
    exact ⟨q₀, hq₀, q, ⟨(I.mem_endComponentUnion_iff_bottom_scc q).mpr hbot, hqT⟩, hrt⟩

/-- Combinatorial characterization of `PosAlwaysSync` via exact-length walks. -/
theorem mem_posAlwaysSync_iff (I : MDPInstance) :
    I ∈ PosAlwaysSync ↔
      ∀ i : ℕ, ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.targetSet,
        WalkRel I.toMDP.uniformEdge i q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  change I.initDist ∈ I.toMDP.winRegion .always .positive I.targetSet ↔ _
  rw [I.toMDP.mem_winRegion_always_positive_iff_uniform]
  refine forall_congr' fun i => ?_
  rw [probMass_pos_iff_support_inter_nonempty]
  constructor
  · rintro ⟨q, hqs, hqT⟩
    obtain ⟨q₀, hq₀, hw⟩ := (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist i q).mp hqs
    exact ⟨q₀, hq₀, q, hqT, hw⟩
  · rintro ⟨q₀, hq₀, q, hqT, hw⟩
    exact ⟨q, (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist i q).mpr ⟨q₀, hq₀, hw⟩, hqT⟩

/-- Combinatorial characterization of `PosStronglySync` via exact-length walks for `i ≥ 2^n`. -/
theorem mem_posStronglySync_iff (I : MDPInstance) :
    I ∈ PosStronglySync ↔
      ∀ i ≥ 2 ^ I.n, ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.targetSet,
        WalkRel I.toMDP.uniformEdge i q₀ q := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  change I.initDist ∈ I.toMDP.winRegion .strongly .positive I.targetSet ↔ _
  rw [I.toMDP.mem_winRegion_strongly_positive_iff_uniform, Fintype.card_fin]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [probMass_pos_iff_support_inter_nonempty]
  constructor
  · rintro ⟨q, hqs, hqT⟩
    obtain ⟨q₀, hq₀, hw⟩ := (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist i q).mp hqs
    exact ⟨q₀, hq₀, q, hqT, hw⟩
  · rintro ⟨q₀, hq₀, q, hqT, hw⟩
    exact ⟨q, (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist i q).mpr ⟨q₀, hq₀, hw⟩, hqT⟩

/-- Combinatorial characterization of `BoundStronglySync` via exact-length walks into `ℰ ∩ T`. -/
theorem mem_boundStronglySync_iff (I : MDPInstance) :
    I ∈ BoundStronglySync ↔
      ∀ i ≥ 2 ^ I.n, ∃ q₀ ∈ I.initDist.support, ∃ q ∈ I.toMDP.endComponentUnion ∩ I.targetSet,
        WalkRel I.toMDP.uniformEdge i q₀ q := by
  let _ : Nonempty (Fin I.n) := I.nonemptyState
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  change I.initDist ∈ I.toMDP.winRegion .strongly .bounded I.targetSet ↔ _
  rw [I.toMDP.mem_winRegion_strongly_bounded_iff_uniform, Fintype.card_fin]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [probMass_pos_iff_support_inter_nonempty]
  constructor
  · rintro ⟨q, hqs, hqET⟩
    obtain ⟨q₀, hq₀, hw⟩ := (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist i q).mp hqs
    exact ⟨q₀, hq₀, q, hqET, hw⟩
  · rintro ⟨q₀, hq₀, q, hqET, hw⟩
    exact ⟨q, (I.toMDP.mem_dist_uniform_support_iff_walk I.initDist i q).mpr ⟨q₀, hq₀, hw⟩, hqET⟩

/-- Combinatorial characterization of `BoundAlwaysSync`. -/
theorem mem_boundAlwaysSync_iff (I : MDPInstance) :
    I ∈ BoundAlwaysSync ↔ I ∈ PosAlwaysSync ∧ I ∈ BoundStronglySync := by
  let _ : Nonempty (Fin I.m) := I.nonemptyAction
  change I.initDist ∈ I.toMDP.winRegion .always .bounded I.targetSet ↔ _
  rw [I.toMDP.winRegion_always_bounded_eq_inter]
  rfl

end DecisionProblems

end Papers.arxiv_2204_12814
