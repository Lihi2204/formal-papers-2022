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

public import Papers.arxiv_2204_12814.ComplexityCoNPMem
public import Papers.arxiv_2204_12814.ComplexityNL
public import Papers.arxiv_2204_12814.ComplexityP
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Logics.Propositional.CNF
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# coNP-Completeness of Always and Strongly Synchronizing MDPs (Theorem 4 / Table 2)

This module proves `coNP`-hardness and `coNP`-completeness for `PosAlwaysSync`, `BoundAlwaysSync`,
`PosStronglySync`, and `BoundStronglySync` via a single Stockmeyer–Meyer Chinese Remainder Theorem
reduction from `ThreeSATᶜ` to deterministic disjoint-cycle MDPs, and bundles the full Theorem 4 /
Table 2 complexity classification.

## Main results

* `posAlwaysSync_coNPHard`, `boundAlwaysSync_coNPHard`, `posStronglySync_coNPHard`,
  `boundStronglySync_coNPHard`: `coNP`-hardness via the Stockmeyer–Meyer CRT reduction.
* `posAlwaysSync_coNPComplete`, `boundAlwaysSync_coNPComplete`, `posStronglySync_coNPComplete`,
  `boundStronglySync_coNPComplete`: `coNP`-completeness of all four always/strongly problems.
* `theo_pos_bound_complexity`: consolidated Table 2 / Theorem 4 complexity classification across
  all nine synchronizing decision problems (`NL`-complete, `P`-complete, and `coNP`-complete).
-/

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2204_12814

section CoNPHardness

private theorem computableInPolyTime_of_eq {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encIn encOut)
    (hfg : ∀ x, f x = g x) : ComputableInPolyTime g encIn encOut := by
  have heq : f = g := funext hfg
  rwa [← heq]

/-- Elementary trial-division primality test. -/
private def isPrimeBool (m : ℕ) : Bool :=
  decide (2 ≤ m) && (List.range m).all fun d => decide (d < 2 ∨ m % d ≠ 0)

private theorem isPrimeBool_eq_true_iff (m : ℕ) : isPrimeBool m = true ↔ Nat.Prime m := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨hm2, hall⟩
    rw [Nat.prime_def_lt]
    refine ⟨hm2, fun d hd hdiv => ?_⟩
    rcases hall d hd with hd2 | hne
    · have hd0 : d ≠ 0 := by rintro rfl; simp at hdiv; omega
      omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdiv) hne
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · refine Or.inr fun hmod => ?_
      have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private theorem two_mul_le_two_pow (m : ℕ) (hm : 2 ≤ m) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm2 : 2 ≤ m
    · have h1 := ih hm2
      rw [Nat.pow_succ]; omega
    · have hm1 : m = 1 := by omega
      subst hm1; decide

/-- Elementary Chebyshev lower bound: there are strictly more than `k` primes `≤ 2 * (k + 4)^2`. -/
private theorem lt_length_filter_isPrimeBool (k : ℕ) :
    k < ((List.range (2 * (k + 4) ^ 2 + 1)).filter isPrimeBool).length := by
  let N := (k + 4) ^ 2
  have hN4 : 4 ≤ N := by
    dsimp [N]
    calc 4 ≤ 4 ^ 2 := by decide
      _ ≤ (k + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hcb_pos : 0 < Nat.centralBinom N := Nat.centralBinom_pos N
  have h4pow : 4 ^ N < N * Nat.centralBinom N := Nat.four_pow_lt_mul_centralBinom N hN4
  let L := (List.range (2 * N + 1)).filter isPrimeBool
  have hpf_sub : (Nat.centralBinom N).primeFactors ⊆ L.toFinset := by
    intro p hp
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hfac_pos : 1 ≤ (Nat.centralBinom N).factorization p := by
      have hne : (Nat.centralBinom N).factorization p ≠ 0 := by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
      omega
    have hple : p ≤ 2 * N := by
      have h1 : p ^ 1 ≤ p ^ (Nat.centralBinom N).factorization p :=
        Nat.pow_le_pow_right hpPrime.pos hfac_pos
      have h2 : p ^ (Nat.centralBinom N).factorization p ≤ 2 * N := by
        simpa only [Nat.centralBinom_eq_two_mul_choose] using
          Nat.pow_factorization_choose_le (k := N) (p := p) (by omega : 0 < 2 * N)
      simpa using h1.trans h2
    rw [List.mem_toFinset, List.mem_filter, List.mem_range, isPrimeBool_eq_true_iff]
    exact ⟨by omega, hpPrime⟩
  have hcb_le : Nat.centralBinom N ≤ (2 * N) ^ (Nat.centralBinom N).primeFactors.card := by
    conv_lhs =>
      rw [← Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hcb_pos),
        Finsupp.prod, Nat.support_factorization]
    calc ∏ p ∈ (Nat.centralBinom N).primeFactors, p ^ (Nat.centralBinom N).factorization p
        ≤ ∏ _p ∈ (Nat.centralBinom N).primeFactors, (2 * N) := by
          refine Finset.prod_le_prod fun p _ => ?_
          simpa only [Nat.centralBinom_eq_two_mul_choose] using
            Nat.pow_factorization_choose_le (k := N) (p := p) (by omega : 0 < 2 * N)
      _ = (2 * N) ^ (Nat.centralBinom N).primeFactors.card := by simp
  have hcard_le : (Nat.centralBinom N).primeFactors.card ≤ L.length :=
    (Finset.card_le_card hpf_sub).trans (List.toFinset_card_le L)
  by_contra hle
  have hLk : L.length ≤ k := Nat.le_of_not_lt hle
  have hcard_k : (Nat.centralBinom N).primeFactors.card ≤ k := hcard_le.trans hLk
  have hcb_le_k : Nat.centralBinom N ≤ (2 * N) ^ k :=
    hcb_le.trans (Nat.pow_le_pow_right (by omega) hcard_k)
  have h2N_le : 2 * N ≤ 2 ^ (2 * (k + 4)) := by
    have h1 : 2 * (k + 4) ≤ 2 ^ (k + 4) := two_mul_le_two_pow (k + 4) (by omega)
    calc 2 * N = 2 * (k + 4) ^ 2 := rfl
      _ ≤ (2 * (k + 4)) ^ 2 := by nlinarith
      _ ≤ (2 ^ (k + 4)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 2 ^ (2 * (k + 4)) := by rw [← pow_mul, Nat.mul_comm]
  have hbound : N * Nat.centralBinom N ≤ 4 ^ N := by
    calc N * Nat.centralBinom N ≤ (2 * N) * (2 * N) ^ k :=
          Nat.mul_le_mul (by omega) hcb_le_k
      _ = (2 * N) ^ (k + 1) := by rw [pow_succ']
      _ ≤ (2 ^ (2 * (k + 4))) ^ (k + 1) := Nat.pow_le_pow_left h2N_le (k + 1)
      _ = 2 ^ (2 * (k + 4) * (k + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * N) := Nat.pow_le_pow_right (by omega) (by dsimp [N]; nlinarith)
      _ = 4 ^ N := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  omega

/-- The first `k` primes, computed in polynomial time in unary `k`. -/
private def primesList (k : ℕ) : List ℕ :=
  ((List.range (2 * (k + 4) ^ 2 + 1)).filter isPrimeBool).take k

private theorem length_primesList (k : ℕ) : (primesList k).length = k := by
  rw [primesList, List.length_take, Nat.min_eq_left (Nat.le_of_lt (lt_length_filter_isPrimeBool k))]

private theorem prime_of_mem_primesList {k p : ℕ} (hp : p ∈ primesList k) : Nat.Prime p := by
  have hmem := List.mem_of_mem_take hp
  rw [List.mem_filter, isPrimeBool_eq_true_iff] at hmem
  exact hmem.2

private theorem nodup_primesList (k : ℕ) : (primesList k).Nodup :=
  ((List.nodup_range).filter isPrimeBool).take

private theorem pairwise_coprime_primesList (k : ℕ) : (primesList k).Pairwise Nat.Coprime := by
  have hnd := nodup_primesList k
  rw [List.Nodup, List.pairwise_iff_getElem] at hnd
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hpi := prime_of_mem_primesList (List.getElem_mem hi)
  have hpj := prime_of_mem_primesList (List.getElem_mem hj)
  exact (Nat.coprime_primes hpi hpj).mpr (hnd i j hi hj hij)

@[fun_prop]
private theorem computableInPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  unfold isPrimeBool
  have h1 : ComputableInPolyTime (fun m : ℕ => decide (2 ≤ m)) encUnary encBool := by fun_prop
  have h2 : ComputableInPolyTime
      (fun m : ℕ => (List.range m).all fun d => decide (d < 2 ∨ m % d ≠ 0)) encUnary encBool := by
    have hbody : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2 ∨ p.1 % p.2 ≠ 0))
        (encPair encUnary encUnary) encBool := by
      have ha : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2))
          (encPair encUnary encUnary) encBool := by fun_prop
      have hb : ComputableInPolyTime (fun p : ℕ × ℕ => !(decide (p.1 % p.2 = 0)))
          (encPair encUnary encUnary) encBool := by fun_prop
      have hor : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < 2) || !decide (p.1 % p.2 = 0))
          (encPair encUnary encUnary) encBool := by fun_prop
      exact computableInPolyTime_of_eq hor fun p => by
        by_cases h1 : p.2 < 2 <;> by_cases h2 : p.1 % p.2 = 0 <;> simp [h1, h2]
    exact ComputableInPolyTime.allWithInput (by fun_prop) hbody
  exact ComputableInPolyTime.bool_and' h1 h2

@[fun_prop]
private theorem computableInPolyTime_primesList :
    ComputableInPolyTime primesList encUnary (encList encUnary) := by
  have hbound : ComputableInPolyTime (fun k : ℕ => 2 * (k + 4) ^ 2 + 1) encUnary encUnary := by
    have hsq : ComputableInPolyTime (fun k : ℕ => (k + 4) ^ 2) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow 2).comp (by fun_prop)
    fun_prop
  have hrange : ComputableInPolyTime (fun k : ℕ => List.range (2 * (k + 4) ^ 2 + 1))
      encUnary (encList encUnary) := ComputableInPolyTime.range.comp hbound
  have hfilt : ComputableInPolyTime
      (fun k : ℕ => (List.range (2 * (k + 4) ^ 2 + 1)).filter isPrimeBool)
      encUnary (encList encUnary) :=
    ComputableInPolyTime.filterWithInput hrange
      (computableInPolyTime_isPrimeBool.comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.listTakeWithInput hfilt ComputableInPolyTime.id'

/-- Unary summation of a framed list of unary naturals in polynomial time. -/
private theorem sum_le_length_encList_unary (l : List ℕ) :
    l.sum ≤ (encList encUnary l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [encList_cons, List.length_append, length_frame, encUnary_apply,
      List.length_replicate, List.sum_cons]
    omega

@[fun_prop]
private theorem computableInPolyTime_unarySum :
    ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl (· + ·) 0)
      (encList encUnary) encUnary := by
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encP := encUnary) (encB := encUnary)
      (par := fun _ : List ℕ => 0) (list := id) (init := fun _ => 0)
      (step := fun _ acc v => acc + v)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (B := fun l => (encList encUnary l).length)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp) fun l i _ => ?_
    have hsum : (l.take i).foldl (· + ·) 0 = (l.take i).sum := by
      have aux : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· + ·) a = a + xs.sum := by
        intro xs; induction xs with
        | nil => intro a; simp
        | cons x xs ih => intro a; simp [ih, Nat.add_assoc]
      simpa using aux (l.take i) 0
    simp only [id_eq, encUnary_apply, List.length_replicate, hsum]
    have hle : (l.take i).sum ≤ l.sum := by
      conv_rhs => rw [← List.take_append_drop i l]
      rw [List.sum_append]; omega
    exact hle.trans (sum_le_length_encList_unary l)
  exact computableInPolyTime_of_eq hfold fun l => by
    have aux : ∀ (xs : List ℕ) (a : ℕ), xs.foldl (· + ·) a = a + xs.sum := by
      intro xs; induction xs with
      | nil => intro a; simp
      | cons x xs ih => intro a; simp [ih, Nat.add_assoc]
    simpa using aux l 0

private theorem computableInPolyTime_of_encBits {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β}
    (hf : ComputableInPolyTime (fun x => encOut (f x)) encIn encBits) :
    ComputableInPolyTime f encIn encOut := by
  obtain ⟨t, s, ht, hs, k, State, hfin, tm, htm⟩ := hf
  exact ⟨t, s, ht, hs, k, State, hfin, tm, fun a => by simpa only [encBits_apply] using htm a⟩

/-- Fixed 1-state YES-instance of `BoundAlwaysSync`. -/
private def yesMDP : MDPInstance where
  n := 1
  m := 1
  bitWidth := 1
  hn := Nat.one_pos
  hm := Nat.one_pos
  hb := Nat.one_pos
  target := fun _ => true
  initBits := fun _ _ => true
  transBits := fun _ _ _ _ => true
  hinit := ⟨0, 0, rfl⟩
  htrans := fun _ _ => ⟨0, 0, rfl⟩

/-- Fixed 1-state NO-instance of `PosStronglySync`. -/
private def noMDP : MDPInstance where
  n := 1
  m := 1
  bitWidth := 1
  hn := Nat.one_pos
  hm := Nat.one_pos
  hb := Nat.one_pos
  target := fun _ => false
  initBits := fun _ _ => true
  transBits := fun _ _ _ _ => true
  hinit := ⟨0, 0, rfl⟩
  htrans := fun _ _ => ⟨0, 0, rfl⟩

private theorem yesMDP_mem_boundAlwaysSync : yesMDP ∈ BoundAlwaysSync := by
  rw [mem_boundAlwaysSync_iff, mem_posAlwaysSync_iff, mem_boundStronglySync_iff]
  let q0 : Fin yesMDP.n := ⟨0, Nat.one_pos⟩
  let a0 : Fin yesMDP.m := ⟨0, Nat.one_pos⟩
  let b0 : Fin yesMDP.bitWidth := ⟨0, Nat.one_pos⟩
  have hedge : yesMDP.toMDP.uniformEdge q0 q0 :=
    (yesMDP.toMDP.uniformEdge_iff).mpr ⟨a0, (yesMDP.mem_delta_support_iff q0 a0 q0).mpr ⟨b0, rfl⟩⟩
  have hwalk : ∀ t : ℕ, WalkRel yesMDP.toMDP.uniformEdge t q0 q0 := by
    intro t
    induction t with
    | zero => rw [walkRel_zero]
    | succ t ih => rw [walkRel_succ]; exact ⟨q0, ih, hedge⟩
  have hinit0 : q0 ∈ yesMDP.initDist.support :=
    (yesMDP.mem_initDist_support_iff q0).mpr ⟨b0, rfl⟩
  have htgt0 : q0 ∈ yesMDP.targetSet :=
    (yesMDP.mem_targetSet_iff q0).mpr rfl
  have hec0 : q0 ∈ yesMDP.toMDP.endComponentUnion := by
    rw [yesMDP.toMDP.mem_endComponentUnion_iff]
    refine ⟨{q0}, ?_, rfl⟩
    rw [yesMDP.toMDP.isEndComponent_iff]
    refine ⟨⟨q0, rfl⟩, (yesMDP.toMDP.isClosed_iff).mpr fun q hq => ?_, fun u hu v hv => ?_⟩
    · have hq0 : q = q0 := hq
      subst hq0
      refine ⟨a0, (yesMDP.toMDP.mem_stayActions_iff).mpr fun v _ => ?_⟩
      exact Fin.ext (by have hv := v.isLt; change v.1 < 1 at hv; change v.1 = 0; omega)
    · have hu0 : u = q0 := hu; have hv0 : v = q0 := hv; subst hu0; subst hv0; exact .refl
  exact ⟨fun i => ⟨q0, hinit0, q0, htgt0, hwalk i⟩,
    fun i _ => ⟨q0, hinit0, q0, ⟨hec0, htgt0⟩, hwalk i⟩⟩

private theorem noMDP_not_mem_posStronglySync : noMDP ∉ PosStronglySync := by
  rw [mem_posStronglySync_iff]
  intro h
  obtain ⟨_, _, q, hqT, _⟩ := h (2 ^ noMDP.n) le_rfl
  exact Bool.false_ne_true ((noMDP.mem_targetSet_iff q).mp hqT)

/-- Prime modulus contribution of the `j`-th literal in clause `c` (`1` if absent). -/
private def litMod (ps V : List ℕ) (c : Clause ℕ) (j : ℕ) : ℕ :=
  if j < c.length then ps.getD (V.idxOf (c.getD j (0, false)).1) 1 else 1

/-- Cycle length `P_c` of clause `c` (product of the primes of its first at most 3 literals). -/
private def clauseMod (ps V : List ℕ) (c : Clause ℕ) : ℕ :=
  litMod ps V c 0 * litMod ps V c 1 * litMod ps V c 2

/-- `true` iff residue `r` falsifies clause `c` under `v ↦ decide (r % p_v = 0)`. -/
private def clauseFalsified (ps V : List ℕ) (c : Clause ℕ) (r : ℕ) : Bool :=
  !(c.any fun l => decide (r % ps.getD (V.idxOf l.1) 1 = 0) == l.2)

private theorem litMod_pos {k : ℕ} (V : List ℕ) (c : Clause ℕ) (j : ℕ) :
    0 < litMod (primesList k) V c j := by
  unfold litMod
  split_ifs with hj
  · rw [List.getD_eq_getElem?_getD]
    cases h : (primesList k)[V.idxOf (c.getD j (0, false)).1]? with
    | none => simp
    | some p =>
      have hp : p ∈ primesList k := List.mem_of_getElem? h
      exact (prime_of_mem_primesList hp).pos
  · exact Nat.one_pos

private theorem clauseMod_pos {k : ℕ} (V : List ℕ) (c : Clause ℕ) :
    0 < clauseMod (primesList k) V c := by
  unfold clauseMod
  exact Nat.mul_pos (Nat.mul_pos (litMod_pos V c 0) (litMod_pos V c 1)) (litMod_pos V c 2)

private theorem varPrime_dvd_clauseMod {ps V : List ℕ} {c : Clause ℕ} (hc : c.length ≤ 3)
    {l : Literal ℕ} (hl : l ∈ c) :
    ps.getD (V.idxOf l.1) 1 ∣ clauseMod ps V c := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
  have hget : c.getD j (0, false) = c[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hj3 : j < 3 := lt_of_lt_of_le hj hc
  unfold clauseMod
  have hdj : litMod ps V c j = ps.getD (V.idxOf c[j].1) 1 := by
    simp [litMod, hj]
  interval_cases j
  · rw [← hdj]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [← hdj]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [← hdj]; exact dvd_mul_left _ _

/-- State specification list `(nextState, isInit, isTarget)` for the disjoint-cycle CRT MDP. -/
private def crtSpecs (φ : CNF ℕ) : List (ℕ × Bool × Bool) :=
  let V := φ.distinctVars
  let ps := primesList V.length
  (List.range φ.length).flatMap fun j =>
    let c := φ.getD j []
    let P := clauseMod ps V c
    let base := ((φ.take j).map (clauseMod ps V)).sum
    (List.range P).map fun r =>
      (base + (r + 1) % P, decide (r = 0), clauseFalsified ps V c r)

private theorem length_crtSpecs (φ : CNF ℕ) :
    (crtSpecs φ).length =
      (φ.map (clauseMod (primesList φ.distinctVars.length) φ.distinctVars)).sum := by
  let V := φ.distinctVars
  let ps := primesList V.length
  simp only [crtSpecs, List.length_flatMap, List.length_map, List.length_range]
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < φ.length := by simpa using h2
  simp [List.getD_eq_getElem?_getD, hj]

private theorem crtSpecs_getD_base_add (φ : CNF ℕ) {j r : ℕ} (hj : j < φ.length)
    (hr : r < clauseMod (primesList φ.distinctVars.length) φ.distinctVars φ[j]) :
    let V := φ.distinctVars
    let ps := primesList V.length
    let P := clauseMod ps V φ[j]
    let base := ((φ.take j).map (clauseMod ps V)).sum
    base + r < (crtSpecs φ).length ∧
    (crtSpecs φ).getD (base + r) (0, false, false) =
      (base + (r + 1) % P, decide (r = 0), clauseFalsified ps V φ[j] r) := by
  let V := φ.distinctVars
  let ps := primesList V.length
  let row (k : ℕ) : List (ℕ × Bool × Bool) :=
    let c := φ.getD k []
    let P := clauseMod ps V c
    let base := ((φ.take k).map (clauseMod ps V)).sum
    (List.range P).map fun s =>
      (base + (s + 1) % P, decide (s = 0), clauseFalsified ps V c s)
  have hrow_len : ∀ (k : ℕ) (hk : k < φ.length), (row k).length = clauseMod ps V φ[k] :=
    fun k hk => by simp [row, List.getD_eq_getElem?_getD, hk]
  have hsp : List.range φ.length =
      (List.range φ.length).take j ++ j :: (List.range φ.length).drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j (List.range φ.length)]
    rw [List.drop_eq_getElem_cons (by simp [hj])]; simp
  have hpre_len : (((List.range φ.length).take j).flatMap row).length =
      ((φ.take j).map (clauseMod ps V)).sum := by
    rw [List.length_flatMap]
    congr 1
    refine List.ext_getElem (by simp [hj.le]) fun k hk1 hk2 => ?_
    have hk : k < j := by simpa [hj.le] using hk1
    simp [hrow_len k (hk.trans hj)]
  have hr' : r < clauseMod ps V φ[j] := hr
  have hlt : ((φ.take j).map (clauseMod ps V)).sum + r < (crtSpecs φ).length := by
    change ((φ.take j).map (clauseMod ps V)).sum + r < ((List.range φ.length).flatMap row).length
    rw [hsp, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append,
      hpre_len, hrow_len j hj]
    omega
  refine ⟨hlt, ?_⟩
  change ((List.range φ.length).flatMap row).getD
    (((φ.take j).map (clauseMod ps V)).sum + r) (0, false, false) = _
  rw [hsp, List.flatMap_append, List.flatMap_cons, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), hpre_len, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [hrow_len j hj]; exact hr')]
  simp only [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    List.getElem?_map, List.getElem?_range hr', Option.map_some]
  rfl

private theorem exists_crtSpecs_decomp (φ : CNF ℕ) {q : ℕ} (hq : q < (crtSpecs φ).length) :
    ∃ (j : ℕ) (hj : j < φ.length)
      (r : ℕ), r < clauseMod (primesList φ.distinctVars.length) φ.distinctVars φ[j] ∧
      q = ((φ.take j).map
        (clauseMod (primesList φ.distinctVars.length) φ.distinctVars)).sum + r := by
  let V := φ.distinctVars
  let ps := primesList V.length
  let f := clauseMod ps V
  rw [length_crtSpecs] at hq
  have aux : ∀ (l : List (Clause ℕ)) (q : ℕ), q < (l.map f).sum →
      ∃ (j : ℕ) (hj : j < l.length) (r : ℕ), r < f l[j] ∧ q = ((l.take j).map f).sum + r := by
    intro l
    induction l with
    | nil => intro q hq; simp at hq
    | cons c cs ih =>
      intro q hq
      simp only [List.map_cons, List.sum_cons] at hq
      by_cases hqc : q < f c
      · exact ⟨0, Nat.succ_pos _, q, hqc, by simp⟩
      · obtain ⟨j, hj, r, hr, hq'⟩ := ih (q - f c) (by omega)
        refine ⟨j + 1, Nat.succ_lt_succ hj, r, hr, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
  exact aux φ q hq

private theorem crtSpecs_next_lt (φ : CNF ℕ) {q : ℕ} (hq : q < (crtSpecs φ).length) :
    ((crtSpecs φ).getD q (0, false, false)).1 < (crtSpecs φ).length := by
  obtain ⟨j, hj, r, hr, rfl⟩ := exists_crtSpecs_decomp φ hq
  have hspec := (crtSpecs_getD_base_add φ hj hr).2
  rw [hspec]
  have hPpos := clauseMod_pos (k := φ.distinctVars.length) φ.distinctVars φ[j]
  have hmod : (r + 1) % clauseMod (primesList φ.distinctVars.length) φ.distinctVars φ[j] <
      clauseMod (primesList φ.distinctVars.length) φ.distinctVars φ[j] := Nat.mod_lt _ hPpos
  exact (crtSpecs_getD_base_add φ hj hmod).1

private theorem length_crtSpecs_pos {φ : CNF ℕ} (hne : φ ≠ []) : 0 < (crtSpecs φ).length := by
  have h0 : 0 < φ.length := List.length_pos_iff.mpr hne
  have hPpos := clauseMod_pos (k := φ.distinctVars.length) φ.distinctVars φ[0]
  have hlt := (crtSpecs_getD_base_add φ h0 hPpos).1
  omega

/-- The disjoint-cycle CRT MDP for a valid nonempty 3CNF formula `φ`. -/
private def crtBodyMDP (φ : CNF ℕ) (hne : φ ≠ []) : MDPInstance where
  n := (crtSpecs φ).length
  m := 1
  bitWidth := 1
  hn := length_crtSpecs_pos hne
  hm := Nat.one_pos
  hb := Nat.one_pos
  target := fun q => ((crtSpecs φ).getD q.1 (0, false, false)).2.2
  initBits := fun q _ => ((crtSpecs φ).getD q.1 (0, false, false)).2.1
  transBits := fun u _ v _ => decide (v.1 = ((crtSpecs φ).getD u.1 (0, false, false)).1)
  hinit := by
    have h0 : 0 < φ.length := List.length_pos_iff.mpr hne
    have hPpos := clauseMod_pos (k := φ.distinctVars.length) φ.distinctVars φ[0]
    have hspec := crtSpecs_getD_base_add φ h0 hPpos
    dsimp only at hspec
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] at hspec
    refine ⟨⟨0, hspec.1⟩, ⟨0, Nat.one_pos⟩, ?_⟩
    dsimp only
    rw [hspec.2]
    exact decide_eq_true trivial
  htrans := fun u _ =>
    ⟨⟨((crtSpecs φ).getD u.1 (0, false, false)).1, crtSpecs_next_lt φ u.isLt⟩, 0, by simp⟩

/-- Complete Stockmeyer–Meyer CRT reduction `CNF ℕ → MDPInstance`. -/
private def crtMDP (φ : CNF ℕ) : MDPInstance :=
  if h3 : φ.all (fun c => decide (c.length ≤ 3)) then
    if hne : φ.isEmpty then noMDP else crtBodyMDP φ (by simpa using hne)
  else yesMDP

private theorem crtMDP_yes_of_not_mem_ThreeSAT {φ : CNF ℕ} (h : φ ∉ ThreeSAT) :
    crtMDP φ ∈ BoundAlwaysSync := by
  unfold crtMDP
  by_cases h3 : φ.all (fun c => decide (c.length ≤ 3)) = true
  · simp only [h3, ↓reduceDIte]
    have h3' : ∀ c ∈ φ, c.length ≤ 3 := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using h3
    by_cases hemp : φ.isEmpty = true
    · exfalso
      have hnil : φ = [] := List.isEmpty_iff.mp hemp
      subst hnil
      exact h ⟨fun _ hc => absurd hc List.not_mem_nil, ⟨fun _ => false, rfl⟩⟩
    · simp only [hemp]
      have hne : φ ≠ [] := by simpa using hemp
      have hunsat : ¬ φ.Satisfiable := fun hsat => h ⟨h3', hsat⟩
      let M := crtBodyMDP φ hne
      let a0 : Fin M.m := ⟨0, Nat.one_pos⟩
      let b0 : Fin M.bitWidth := ⟨0, Nat.one_pos⟩
      let V := φ.distinctVars
      let ps := primesList V.length
      have hdelta : ∀ (u v : Fin M.n),
          M.toMDP.uniformEdge u v ↔ v.1 = ((crtSpecs φ).getD u.1 (0, false, false)).1 :=
        fun u v => by
          rw [M.toMDP.uniformEdge_iff]
          constructor
          · rintro ⟨a, hmem⟩
            obtain ⟨k, hbit⟩ := (M.mem_delta_support_iff u a v).mp hmem
            exact of_decide_eq_true hbit
          · intro hv
            exact ⟨a0, (M.mem_delta_support_iff u a0 v).mpr ⟨b0, decide_eq_true hv⟩⟩
      have hwalk_cycle : ∀ (j : ℕ) (hj : j < φ.length) (r t : ℕ)
          (hr : r < clauseMod ps V φ[j]),
          let P := clauseMod ps V φ[j]
          let base := ((φ.take j).map (clauseMod ps V)).sum
          let hlt1 := (crtSpecs_getD_base_add φ hj hr).1
          let hlt2 := (crtSpecs_getD_base_add φ hj (Nat.mod_lt (r + t) (clauseMod_pos V φ[j]))).1
          WalkRel M.toMDP.uniformEdge t ⟨base + r, hlt1⟩ ⟨base + (r + t) % P, hlt2⟩ := by
        intro j hj r t hr
        induction t with
        | zero =>
          rw [walkRel_zero]
          exact Fin.ext (by simp [Nat.mod_eq_of_lt hr])
        | succ t ih =>
          rw [walkRel_succ]
          let P := clauseMod ps V φ[j]
          let base := ((φ.take j).map (clauseMod ps V)).sum
          have hPpos : 0 < P := clauseMod_pos V φ[j]
          have hrm : (r + t) % P < P := Nat.mod_lt _ hPpos
          refine ⟨⟨base + (r + t) % P, (crtSpecs_getD_base_add φ hj hrm).1⟩, ih, ?_⟩
          rw [hdelta]
          have hspec := (crtSpecs_getD_base_add φ hj hrm).2
          rw [hspec]
          dsimp only [base, P]
          congr 1
          rw [← Nat.add_assoc]
          exact (Nat.mod_add_mod (r + t) (clauseMod ps V φ[j]) 1).symm
      have hall_ec : ∀ q : Fin M.n, q ∈ M.toMDP.endComponentUnion := by
        intro q
        obtain ⟨j, hj, r, hr, hqeq⟩ := exists_crtSpecs_decomp φ q.isLt
        let P := clauseMod ps V φ[j]
        let base := ((φ.take j).map (clauseMod ps V)).sum
        let C : Set (Fin M.n) := {u | ∃ s < P, u.1 = base + s}
        have hqC : q ∈ C := ⟨r, hr, hqeq⟩
        rw [M.toMDP.mem_endComponentUnion_iff]
        refine ⟨C, ?_, hqC⟩
        rw [M.toMDP.isEndComponent_iff]
        have hstay : ∀ u ∈ C, a0 ∈ M.toMDP.stayActions C u := by
          rintro u ⟨s, hs, hueq⟩
          rw [M.toMDP.mem_stayActions_iff]
          intro v hv
          have hveq : v.1 = ((crtSpecs φ).getD u.1 (0, false, false)).1 :=
            (hdelta u v).mp ((M.toMDP.uniformEdge_iff).mpr ⟨a0, hv⟩)
          have hspec := (crtSpecs_getD_base_add φ hj hs).2
          rw [hueq, hspec] at hveq
          exact ⟨(s + 1) % P, Nat.mod_lt _ (clauseMod_pos V φ[j]), hveq⟩
        refine ⟨⟨q, hqC⟩, (M.toMDP.isClosed_iff).mpr fun u hu => ⟨a0, hstay u hu⟩, ?_⟩
        rintro u ⟨s₁, hs₁, hu⟩ v ⟨s₂, hs₂, hv⟩
        have hstep_ec : ∀ (s : ℕ) (hs : s < P),
            M.toMDP.ecEdge C ⟨base + s, (crtSpecs_getD_base_add φ hj hs).1⟩
              ⟨base + (s + 1) % P,
                (crtSpecs_getD_base_add φ hj (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ := by
          intro s hs
          have h1 : (⟨base + s, (crtSpecs_getD_base_add φ hj hs).1⟩ : Fin M.n) ∈ C :=
            ⟨s, hs, rfl⟩
          have h2 : (⟨base + (s + 1) % P,
              (crtSpecs_getD_base_add φ hj
                (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ : Fin M.n) ∈ C :=
            ⟨(s + 1) % P, Nat.mod_lt _ (clauseMod_pos V φ[j]), rfl⟩
          rw [M.toMDP.ecEdge_iff]
          refine ⟨h1, h2, a0, hstay _ h1, (M.mem_delta_support_iff _ a0 _).mpr ⟨b0, ?_⟩⟩
          have hspec := (crtSpecs_getD_base_add φ hj hs).2
          dsimp only [M, crtBodyMDP, base, P, ps, V]
          rw [hspec]
          exact decide_eq_true rfl
        have hreach_steps : ∀ (t : ℕ),
            Relation.ReflTransGen (M.toMDP.ecEdge C)
              ⟨base + s₁, (crtSpecs_getD_base_add φ hj hs₁).1⟩
              ⟨base + (s₁ + t) % P,
                (crtSpecs_getD_base_add φ hj (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ := by
          intro t
          induction t with
          | zero =>
            have heq : (⟨base + (s₁ + 0) % P,
                (crtSpecs_getD_base_add φ hj (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ : Fin M.n) =
                ⟨base + s₁, (crtSpecs_getD_base_add φ hj hs₁).1⟩ :=
              Fin.ext (by simp [Nat.mod_eq_of_lt hs₁])
            rw [heq]
          | succ t ih =>
            have hrm : (s₁ + t) % P < P := Nat.mod_lt _ (clauseMod_pos V φ[j])
            have hnext := hstep_ec ((s₁ + t) % P) hrm
            have heq : (⟨base + ((s₁ + t) % P + 1) % P,
                (crtSpecs_getD_base_add φ hj (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ : Fin M.n) =
                ⟨base + (s₁ + (t + 1)) % P,
                  (crtSpecs_getD_base_add φ hj (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ := by
              refine Fin.ext ?_
              dsimp only; congr 1
              rw [← Nat.add_assoc]
              exact Nat.mod_add_mod (s₁ + t) P 1
            exact .tail ih (heq ▸ hnext)
        let t := P - s₁ + s₂
        have hmod_eq : (s₁ + t) % P = s₂ := by
          have : s₁ + t = s₂ + P := by dsimp [t]; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs₂]
        have hu_eq : u = ⟨base + s₁, (crtSpecs_getD_base_add φ hj hs₁).1⟩ := Fin.ext hu
        have hv_eq : v = ⟨base + (s₁ + t) % P,
            (crtSpecs_getD_base_add φ hj (Nat.mod_lt _ (clauseMod_pos V φ[j]))).1⟩ :=
          Fin.ext (by change v.1 = base + (s₁ + t) % P; rw [hv, hmod_eq])
        rw [hu_eq, hv_eq]
        exact hreach_steps t
      have hhit : ∀ t : ℕ, ∃ q₀ ∈ M.initDist.support, ∃ q ∈ M.targetSet,
          WalkRel M.toMDP.uniformEdge t q₀ q := by
        intro t
        let σ : ℕ → Bool := fun v => decide (t % ps.getD (V.idxOf v) 1 = 0)
        have hnot_eval : φ.eval σ ≠ true := fun hev => hunsat ⟨σ, hev⟩
        rw [ne_eq, CNF.eval_eq_true_iff] at hnot_eval
        push Not at hnot_eval
        obtain ⟨c, hc, hceval⟩ := hnot_eval
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
        let P := clauseMod ps V φ[j]
        let base := ((φ.take j).map (clauseMod ps V)).sum
        have hPpos : 0 < P := clauseMod_pos V φ[j]
        let q₀ : Fin M.n := ⟨base + 0, (crtSpecs_getD_base_add φ hj hPpos).1⟩
        let q : Fin M.n := ⟨base + t % P, (crtSpecs_getD_base_add φ hj (Nat.mod_lt t hPpos)).1⟩
        refine ⟨q₀, ?_, q, ?_, ?_⟩
        · rw [M.mem_initDist_support_iff]
          refine ⟨b0, ?_⟩
          have hspec := (crtSpecs_getD_base_add φ hj hPpos).2
          dsimp only [M, crtBodyMDP, q₀, base, P, ps, V]
          rw [hspec]
          exact decide_eq_true rfl
        · rw [M.mem_targetSet_iff]
          have hspec := (crtSpecs_getD_base_add φ hj (Nat.mod_lt t hPpos)).2
          dsimp only [M, crtBodyMDP, q, base, P, ps, V]
          rw [hspec]
          simp only [clauseFalsified, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            List.any_eq_true]
          rintro ⟨l, hl, hlval⟩
          apply hceval
          rw [Clause.eval_eq_true_iff]
          refine ⟨l, hl, ?_⟩
          have hdvd : ps.getD (V.idxOf l.1) 1 ∣ P :=
            varPrime_dvd_clauseMod (h3' φ[j] (List.getElem_mem hj)) hl
          have hmod_eq : (t % P) % ps.getD (V.idxOf l.1) 1 = t % ps.getD (V.idxOf l.1) 1 :=
            Nat.mod_mod_of_dvd t hdvd
          dsimp only [P, ps, V] at hmod_eq
          simp only [hmod_eq, beq_iff_eq] at hlval
          exact hlval
        · simpa only [Nat.zero_add] using hwalk_cycle j hj 0 t hPpos
      rw [mem_boundAlwaysSync_iff, mem_posAlwaysSync_iff, mem_boundStronglySync_iff]
      refine ⟨hhit, fun i _ => ?_⟩
      obtain ⟨q₀, hq₀, q, hqT, hwalk⟩ := hhit i
      exact ⟨q₀, hq₀, q, ⟨hall_ec q, hqT⟩, hwalk⟩
  · simp only [h3]
    exact yesMDP_mem_boundAlwaysSync

private theorem crtMDP_no_of_mem_ThreeSAT {φ : CNF ℕ} (h : φ ∈ ThreeSAT) :
    crtMDP φ ∉ PosStronglySync := by
  obtain ⟨h3', σ, hσ⟩ := h
  have h3 : φ.all (fun c => decide (c.length ≤ 3)) = true :=
    List.all_eq_true.mpr fun c hc => decide_eq_true (h3' c hc)
  unfold crtMDP
  simp only [h3, ↓reduceDIte]
  by_cases hemp : φ.isEmpty = true
  · simp only [hemp, ↓reduceDIte]
    exact noMDP_not_mem_posStronglySync
  · simp only [hemp]
    have hne : φ ≠ [] := by simpa using hemp
    let M := crtBodyMDP φ hne
    let a0 : Fin M.m := ⟨0, Nat.one_pos⟩
    let b0 : Fin M.bitWidth := ⟨0, Nat.one_pos⟩
    let V := φ.distinctVars
    let ps := primesList V.length
    have hps_len : ps.length = V.length := length_primesList V.length
    let s : Fin V.length → ℕ := fun i => ps[i.1]'(by omega)
    let a : Fin V.length → ℕ := fun i => if σ (V[i.1]) then 0 else 1
    have hpw : (List.finRange V.length).Pairwise (Function.onFun Nat.Coprime s) := by
      have hcop := pairwise_coprime_primesList V.length
      rw [List.pairwise_iff_getElem] at hcop ⊢
      intro i j hi hj hij
      simp only [List.getElem_finRange]
      exact hcop i j (by rw [length_primesList]; simpa using hi)
        (by rw [length_primesList]; simpa using hj) hij
    obtain ⟨t₀, ht₀⟩ := Nat.chineseRemainderOfList a s (List.finRange V.length) hpw
    let prodP := ((List.finRange V.length).map s).prod
    have hprod_pos : 0 < prodP := by
      refine List.prod_pos fun p hp => ?_
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact (prime_of_mem_primesList (List.getElem_mem _)).pos
    let t := t₀ + 2 ^ M.n * prodP
    have ht_ge : 2 ^ M.n ≤ t := by
      have : 2 ^ M.n ≤ 2 ^ M.n * prodP := Nat.le_mul_of_pos_right _ hprod_pos
      dsimp [t]; omega
    have hdelta : ∀ (u v : Fin M.n),
        M.toMDP.uniformEdge u v ↔ v.1 = ((crtSpecs φ).getD u.1 (0, false, false)).1 :=
      fun u v => by
        rw [M.toMDP.uniformEdge_iff]
        constructor
        · rintro ⟨act, hmem⟩
          obtain ⟨k, hbit⟩ := (M.mem_delta_support_iff u act v).mp hmem
          exact of_decide_eq_true hbit
        · intro hv
          exact ⟨a0, (M.mem_delta_support_iff u a0 v).mpr ⟨b0, decide_eq_true hv⟩⟩
    have hwalk_det : ∀ (j : ℕ) (hj : j < φ.length) (r k : ℕ) (hr : r < clauseMod ps V φ[j])
        (q' : Fin M.n),
        WalkRel M.toMDP.uniformEdge k ⟨((φ.take j).map (clauseMod ps V)).sum + r,
          (crtSpecs_getD_base_add φ hj hr).1⟩ q' →
        q'.1 = ((φ.take j).map (clauseMod ps V)).sum + (r + k) % clauseMod ps V φ[j] := by
      intro j hj r k hr
      induction k with
      | zero =>
        intro q' hw
        rw [walkRel_zero] at hw
        subst hw
        simp [Nat.mod_eq_of_lt hr]
      | succ k ih =>
        intro q' hw
        rw [walkRel_succ] at hw
        obtain ⟨z, hwk, hzq'⟩ := hw
        have hzeq := ih z hwk
        have hrm : (r + k) % clauseMod ps V φ[j] < clauseMod ps V φ[j] :=
          Nat.mod_lt _ (clauseMod_pos V φ[j])
        have hspec := (crtSpecs_getD_base_add φ hj hrm).2
        have hq' := (hdelta z q').mp hzq'
        rw [hzeq, hspec] at hq'
        rw [hq']
        dsimp only [ps, V]
        congr 1
        rw [← Nat.add_assoc]
        exact Nat.mod_add_mod (r + k)
          (clauseMod (primesList φ.distinctVars.length) φ.distinctVars φ[j]) 1
    rw [mem_posStronglySync_iff]
    intro hall
    obtain ⟨q₀, hq₀, q, hqT, hwalk⟩ := hall t ht_ge
    obtain ⟨j, hj, r, hr, hq₀eq⟩ := exists_crtSpecs_decomp φ q₀.isLt
    have hr0 : r = 0 := by
      obtain ⟨k, hbit⟩ := (M.mem_initDist_support_iff q₀).mp hq₀
      have hspec := (crtSpecs_getD_base_add φ hj hr).2
      simp only [M, crtBodyMDP, hq₀eq, hspec, decide_eq_true_eq] at hbit
      exact hbit
    subst hr0
    have hq₀' : q₀ = ⟨((φ.take j).map (clauseMod ps V)).sum + 0,
        (crtSpecs_getD_base_add φ hj hr).1⟩ := Fin.ext hq₀eq
    rw [hq₀'] at hwalk
    have hqeq : q.1 = ((φ.take j).map (clauseMod ps V)).sum + t % clauseMod ps V φ[j] := by
      simpa only [Nat.zero_add] using hwalk_det j hj 0 t hr q hwalk
    have hspec := (crtSpecs_getD_base_add φ hj (Nat.mod_lt t (clauseMod_pos V φ[j]))).2
    have hfal : clauseFalsified ps V φ[j] (t % clauseMod ps V φ[j]) = true := by
      have hbit := (M.mem_targetSet_iff q).mp hqT
      dsimp only [M, crtBodyMDP] at hbit
      rw [hqeq] at hbit
      dsimp only [ps, V] at hbit
      rw [hspec] at hbit
      exact hbit
    have hceval : φ[j].eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ φ[j] (List.getElem_mem hj)
    obtain ⟨l, hl, hlsat⟩ := (Clause.eval_eq_true_iff σ φ[j]).mp hceval
    have hl_mem_V : l.1 ∈ V := by
      rw [CNF.mem_distinctVars, CNF.mem_vars]
      exact ⟨φ[j], List.getElem_mem hj, l.2, hl⟩
    have hidx_lt : V.idxOf l.1 < V.length := List.idxOf_lt_length_iff.mpr hl_mem_V
    let idxFin : Fin V.length := ⟨V.idxOf l.1, hidx_lt⟩
    have hVidx : V[idxFin.1] = l.1 := List.getElem_idxOf hidx_lt
    have hprime_eq : ps.getD (V.idxOf l.1) 1 = s idxFin := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have hprime_ge2 : 2 ≤ s idxFin :=
      (prime_of_mem_primesList (List.getElem_mem _)).two_le
    have hs_dvd_prod : s idxFin ∣ prodP :=
      List.dvd_prod (List.mem_map.mpr ⟨idxFin, List.mem_finRange idxFin, rfl⟩)
    have ht_mod : t % s idxFin = a idxFin % s idxFin := by
      have hmod0 := ht₀ idxFin (List.mem_finRange idxFin)
      have hmul_dvd : s idxFin ∣ 2 ^ M.n * prodP := dvd_mul_of_dvd_right hs_dvd_prod _
      rw [show t = t₀ + 2 ^ M.n * prodP from rfl, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hmul_dvd, Nat.add_zero, Nat.mod_mod]
      exact hmod0
    have hdec_eq : decide (t % s idxFin = 0) = l.2 := by
      simp only [ht_mod, a, hVidx, hlsat]
      cases l.2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt (by omega : 1 < s idxFin),
          Nat.one_ne_zero, decide_false]
      | true =>
        simp only [↓reduceIte, Nat.zero_mod, decide_true]
    have hdvd : ps.getD (V.idxOf l.1) 1 ∣ clauseMod ps V φ[j] :=
      varPrime_dvd_clauseMod (h3' φ[j] (List.getElem_mem hj)) hl
    have hmod_mod : (t % clauseMod ps V φ[j]) % ps.getD (V.idxOf l.1) 1 = t % s idxFin := by
      rw [Nat.mod_mod_of_dvd t hdvd, hprime_eq]
    simp only [clauseFalsified, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.any_eq_true] at hfal
    exact hfal ⟨l, hl, by rw [hmod_mod, hdec_eq]; simp⟩

@[fun_prop]
private theorem computableInPolyTime_litMod (j : ℕ) :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × Clause ℕ => litMod p.1.1 p.1.2 p.2 j)
      (encPair (encPair (encList encUnary) (encList encNat)) (encList (encPair encNat encBool)))
      encUnary := by
  have hcond : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × Clause ℕ => decide (j < p.2.length))
      (encPair (encPair (encList encUnary) (encList encNat)) (encList (encPair encNat encBool)))
      encBool := by
    have hlen := SAT.computableInPolyTime_clause_length
      (ComputableInPolyTime.snd (encPair (encList encUnary) (encList encNat))
        (encList (encPair encNat encBool)))
    exact ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const j) hlen
  have hthen : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × Clause ℕ =>
        p.1.1.getD (p.1.2.idxOf (p.2.getD j (0, false)).1) 1)
      (encPair (encPair (encList encUnary) (encList encNat)) (encList (encPair encNat encBool)))
      encUnary := by
    have hlit : ComputableInPolyTime
        (fun p : (List ℕ × List ℕ) × Clause ℕ => p.2.getD j (0, false))
        (encPair (encPair (encList encUnary) (encList encNat)) (encList (encPair encNat encBool)))
        (encPair encNat encBool) :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const j) (0, false)
    have hidx : ComputableInPolyTime
        (fun p : (List ℕ × List ℕ) × Clause ℕ => p.1.2.idxOf (p.2.getD j (0, false)).1)
        (encPair (encPair (encList encUnary) (encList encNat)) (encList (encPair encNat encBool)))
        encUnary :=
      ComputableInPolyTime.idxOfWithInput (by fun_prop)
        ((ComputableInPolyTime.fst encNat encBool).comp hlit)
    exact ComputableInPolyTime.listGetDWithInput (by fun_prop) hidx 1
  exact computableInPolyTime_of_eq (hcond.ite' hthen (ComputableInPolyTime.const 1)) fun p => by
    unfold litMod
    by_cases h : j < p.2.length <;> simp [h]

@[fun_prop]
private theorem computableInPolyTime_clauseMod :
    ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × Clause ℕ => clauseMod p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) (encList encNat)) (encList (encPair encNat encBool)))
      encUnary := by
  unfold clauseMod
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (computableInPolyTime_litMod 0)
      (computableInPolyTime_litMod 1))
    (computableInPolyTime_litMod 2)

@[fun_prop]
private theorem computableInPolyTime_clauseFalsified :
    ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × Clause ℕ) × ℕ => clauseFalsified p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encUnary) (encList encNat))
        (encList (encPair encNat encBool))) encUnary) encBool := by
  unfold clauseFalsified
  have hlit : ComputableInPolyTime
      (fun q : (((List ℕ × List ℕ) × Clause ℕ) × ℕ) × Literal ℕ =>
        decide (q.1.2 % q.1.1.1.1.getD (q.1.1.1.2.idxOf q.2.1) 1 = 0) == q.2.2)
      (encPair (encPair (encPair (encPair (encList encUnary) (encList encNat))
        (encList (encPair encNat encBool))) encUnary) (encPair encNat encBool)) encBool := by
    have hidx : ComputableInPolyTime
        (fun q : (((List ℕ × List ℕ) × Clause ℕ) × ℕ) × Literal ℕ =>
          q.1.1.1.2.idxOf q.2.1)
        (encPair (encPair (encPair (encPair (encList encUnary) (encList encNat))
          (encList (encPair encNat encBool))) encUnary) (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.idxOfWithInput (by fun_prop) (by fun_prop)
    have hp : ComputableInPolyTime
        (fun q : (((List ℕ × List ℕ) × Clause ℕ) × ℕ) × Literal ℕ =>
          q.1.1.1.1.getD (q.1.1.1.2.idxOf q.2.1) 1)
        (encPair (encPair (encPair (encPair (encList encUnary) (encList encNat))
          (encList (encPair encNat encBool))) encUnary) (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.listGetDWithInput (by fun_prop) hidx 1
    have hmod : ComputableInPolyTime
        (fun q : (((List ℕ × List ℕ) × Clause ℕ) × ℕ) × Literal ℕ =>
          q.1.2 % q.1.1.1.1.getD (q.1.1.1.2.idxOf q.2.1) 1)
        (encPair (encPair (encPair (encPair (encList encUnary) (encList encNat))
          (encList (encPair encNat encBool))) encUnary) (encPair encNat encBool)) encUnary :=
      ComputableInPolyTime.unary_mod' (by fun_prop) hp
    have hdec : ComputableInPolyTime
        (fun q : (((List ℕ × List ℕ) × Clause ℕ) × ℕ) × Literal ℕ =>
          decide (q.1.2 % q.1.1.1.1.getD (q.1.1.1.2.idxOf q.2.1) 1 = 0))
        (encPair (encPair (encPair (encPair (encList encUnary) (encList encNat))
          (encList (encPair encNat encBool))) encUnary) (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.beq hdec (by fun_prop)
  have hlist : ComputableInPolyTime
      (fun p : ((List ℕ × List ℕ) × Clause ℕ) × ℕ => p.1.2)
      (encPair (encPair (encPair (encList encUnary) (encList encNat))
        (encList (encPair encNat encBool))) encUnary)
      (encList (encPair encNat encBool)) := by fun_prop
  have hany := ComputableInPolyTime.anyWithInput
    (test := fun (p : ((List ℕ × List ℕ) × Clause ℕ) × ℕ) (l : Literal ℕ) =>
      decide (p.2 % p.1.1.1.getD (p.1.1.2.idxOf l.1) 1 = 0) == l.2) hlist hlit
  exact ComputableInPolyTime.bool_not.comp hany

@[fun_prop]
private theorem computableInPolyTime_crtSpecs :
    ComputableInPolyTime crtSpecs encCNF
      (encList (encPair encUnary (encPair encBool encBool))) := by
  have hV : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  have hps : ComputableInPolyTime (fun φ : CNF ℕ => primesList φ.distinctVars.length)
      encCNF (encList encUnary) :=
    computableInPolyTime_primesList.comp
      ((ComputableInPolyTime.length encNat).comp hV)
  have hrange : ComputableInPolyTime (fun φ : CNF ℕ => List.range φ.length)
      encCNF (encList encUnary) :=
    ComputableInPolyTime.range.comp (SAT.computableInPolyTime_length ComputableInPolyTime.id')
  have hrow : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ =>
        let V := p.1.distinctVars
        let ps := primesList V.length
        let c := p.1.getD p.2 []
        let P := clauseMod ps V c
        let base := ((p.1.take p.2).map (clauseMod ps V)).sum
        (List.range P).map fun r =>
          (base + (r + 1) % P, decide (r = 0), clauseFalsified ps V c r))
      (encPair encCNF encUnary)
      (encList (encPair encUnary (encPair encBool encBool))) := by
    have hpV : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.distinctVars)
        (encPair encCNF encUnary) (encList encNat) :=
      hV.comp (ComputableInPolyTime.fst _ _)
    have hpps : ComputableInPolyTime (fun p : CNF ℕ × ℕ => primesList p.1.distinctVars.length)
        (encPair encCNF encUnary) (encList encUnary) :=
      hps.comp (ComputableInPolyTime.fst _ _)
    have hpc : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.getD p.2 [])
        (encPair encCNF encUnary) (encList (encPair encNat encBool)) :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _) []
    have hpP : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          clauseMod (primesList p.1.distinctVars.length) p.1.distinctVars (p.1.getD p.2 []))
        (encPair encCNF encUnary) encUnary :=
      computableInPolyTime_clauseMod.comp ((hpps.prod hpV).prod hpc)
    have hptake : ComputableInPolyTime (fun p : CNF ℕ × ℕ => p.1.take p.2)
        (encPair encCNF encUnary) encCNF :=
      ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.snd _ _)
    have hpmap : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          (p.1.take p.2).map (clauseMod (primesList p.1.distinctVars.length) p.1.distinctVars))
        (encPair encCNF encUnary) (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hptake
        (computableInPolyTime_clauseMod.comp
          (((hpps.comp (ComputableInPolyTime.fst _ _)).prod
            (hpV.comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.snd _ _)))
    have hpbase : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          ((p.1.take p.2).map
            (clauseMod (primesList p.1.distinctVars.length) p.1.distinctVars)).sum)
        (encPair encCNF encUnary) encUnary :=
      computableInPolyTime_unarySum.comp hpmap
    have hprange : ComputableInPolyTime
        (fun p : CNF ℕ × ℕ =>
          List.range
            (clauseMod (primesList p.1.distinctVars.length) p.1.distinctVars (p.1.getD p.2 [])))
        (encPair encCNF encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp hpP
    have hbody : ComputableInPolyTime
        (fun q : (CNF ℕ × ℕ) × ℕ =>
          let V := q.1.1.distinctVars
          let ps := primesList V.length
          let c := q.1.1.getD q.1.2 []
          let P := clauseMod ps V c
          let base := ((q.1.1.take q.1.2).map (clauseMod ps V)).sum
          (base + (q.2 + 1) % P, decide (q.2 = 0), clauseFalsified ps V c q.2))
        (encPair (encPair encCNF encUnary) encUnary)
        (encPair encUnary (encPair encBool encBool)) := by
      have h1 : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ =>
            ((q.1.1.take q.1.2).map
              (clauseMod (primesList q.1.1.distinctVars.length) q.1.1.distinctVars)).sum +
              (q.2 + 1) %
                clauseMod (primesList q.1.1.distinctVars.length) q.1.1.distinctVars
                  (q.1.1.getD q.1.2 []))
          (encPair (encPair encCNF encUnary) encUnary) encUnary :=
        ComputableInPolyTime.unary_add' (hpbase.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.unary_mod' (by fun_prop) (hpP.comp (ComputableInPolyTime.fst _ _)))
      have h2 : ComputableInPolyTime (fun q : (CNF ℕ × ℕ) × ℕ => decide (q.2 = 0))
          (encPair (encPair encCNF encUnary) encUnary) encBool := by fun_prop
      have h3 : ComputableInPolyTime
          (fun q : (CNF ℕ × ℕ) × ℕ =>
            clauseFalsified (primesList q.1.1.distinctVars.length) q.1.1.distinctVars
              (q.1.1.getD q.1.2 []) q.2)
          (encPair (encPair encCNF encUnary) encUnary) encBool :=
        computableInPolyTime_clauseFalsified.comp
          ((((hpps.comp (ComputableInPolyTime.fst _ _)).prod
            (hpV.comp (ComputableInPolyTime.fst _ _))).prod
            (hpc.comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.snd _ _))
      exact h1.prod (h2.prod h3)
    exact ComputableInPolyTime.mapWithInput hprange hbody
  exact ComputableInPolyTime.flatMapWithInput hrange hrow

private theorem encode_crtBodyMDP (φ : CNF ℕ) (hne : φ ≠ []) :
    encMDP (crtBodyMDP φ hne) =
      let specs := crtSpecs φ
      List.replicate specs.length true ++ [false, true, false, true, false] ++
        specs.map (fun s => s.2.2) ++
        specs.map (fun s => s.2.1) ++
        specs.flatMap (fun s => (List.range specs.length).map fun v => decide (v = s.1)) := by
  let specs := crtSpecs φ
  have hofFn1 : ∀ {α : Type} (f : Fin 1 → α), List.ofFn f = [f 0] := fun f => by
    simp [List.ofFn_succ]
  have hflat1 : ∀ {α β : Type} (l : List α) (g : α → β),
      (l.flatMap fun x => [g x]) = l.map g := by
    intro α β l g; induction l with | nil => rfl | cons x xs ih => simp [ih]
  have hfin1 : List.finRange 1 = [0] := by decide
  have htgt : List.ofFn (fun q : Fin specs.length => (specs.getD q.1 (0, false, false)).2.2) =
      specs.map (fun s => s.2.2) :=
    List.ext_getElem (by simp) fun i _ _ => by simp [List.getD_eq_getElem?_getD]
  have hini : ((List.finRange specs.length).flatMap fun q =>
      List.ofFn (fun _ : Fin 1 => (specs.getD q.1 (0, false, false)).2.1)) =
      specs.map (fun s => s.2.1) := by
    simp_rw [hofFn1, hflat1]
    exact List.ext_getElem (by simp) fun i _ _ => by simp [List.getD_eq_getElem?_getD]
  have htr : ((List.finRange specs.length).flatMap fun u =>
      (List.finRange 1).flatMap fun _ =>
        (List.finRange specs.length).flatMap fun v =>
          List.ofFn (fun _ : Fin 1 => decide (v.1 = (specs.getD u.1 (0, false, false)).1))) =
      specs.flatMap (fun s => (List.range specs.length).map fun v => decide (v = s.1)) := by
    simp_rw [hofFn1, hflat1, hfin1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hinner : ∀ u : Fin specs.length,
        ((List.finRange specs.length).map fun v =>
          decide (v.1 = (specs.getD u.1 (0, false, false)).1)) =
        (List.range specs.length).map fun v =>
          decide (v = (specs.getD u.1 (0, false, false)).1) := fun u =>
      List.ext_getElem (by simp) fun i _ _ => by simp
    simp_rw [hinner]
    have hfinR : List.finRange specs.length =
        (List.range specs.length).attach.map fun x => ⟨x.1, List.mem_range.mp x.2⟩ :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    have hspEq : specs = (List.range specs.length).attach.map
        fun x => specs[x.1]'(List.mem_range.mp x.2) :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    conv_rhs => rw [hspEq]
    rw [hfinR, List.flatMap_map, List.flatMap_map]
    congr 1; funext ⟨i, hi⟩
    have hi' : i < specs.length := List.mem_range.mp hi
    simp [List.getD_eq_getElem?_getD, hi']
  rw [encMDP_apply, MDPInstance.encode_eq]
  simp only [crtBodyMDP, List.replicate_succ, List.replicate_zero, List.cons_append,
    List.nil_append, List.append_assoc]
  rw [htgt, hini, htr]

private theorem computableInPolyTime_crtMDP : ComputableInPolyTime crtMDP encCNF encMDP := by
  refine computableInPolyTime_of_encBits ?_
  let encSpec := encPair encUnary (encPair encBool encBool)
  have hspecs : ComputableInPolyTime crtSpecs encCNF (encList encSpec) :=
    computableInPolyTime_crtSpecs
  have hN : ComputableInPolyTime (fun φ : CNF ℕ => (crtSpecs φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length encSpec).comp hspecs
  have hhdr : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        List.replicate (crtSpecs φ).length true ++ [false, true, false, true, false])
      encCNF encBits :=
    ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.bitsReplicate true).comp hN)
      (ComputableInPolyTime.const [false, true, false, true, false])
  have htgt : ComputableInPolyTime (fun φ : CNF ℕ => (crtSpecs φ).map fun s => s.2.2)
      encCNF encBits :=
    ComputableInPolyTime.mapToBitsWithInput hspecs (by fun_prop)
  have hini : ComputableInPolyTime (fun φ : CNF ℕ => (crtSpecs φ).map fun s => s.2.1)
      encCNF encBits :=
    ComputableInPolyTime.mapToBitsWithInput hspecs (by fun_prop)
  have htr : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        (crtSpecs φ).flatMap fun s =>
          (List.range (crtSpecs φ).length).map fun v => decide (v = s.1))
      encCNF encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput hspecs
      (ComputableInPolyTime.mapToBitsWithInput
        (ComputableInPolyTime.range.comp (hN.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) (by fun_prop)))
  have hbody : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        List.replicate (crtSpecs φ).length true ++ [false, true, false, true, false] ++
          (crtSpecs φ).map (fun s => s.2.2) ++
          (crtSpecs φ).map (fun s => s.2.1) ++
          (crtSpecs φ).flatMap (fun s =>
            (List.range (crtSpecs φ).length).map fun v => decide (v = s.1)))
      encCNF encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend
        (ComputableInPolyTime.bitsAppend hhdr htgt) hini) htr
  have h3 : ComputableInPolyTime
      (fun φ : CNF ℕ => φ.all fun c => decide (c.length ≤ 3)) encCNF encBool := by
    have hle : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => decide (p.2.length ≤ 3))
        (encPair encCNF (encList (encPair encNat encBool))) encBool :=
      ComputableInPolyTime.unary_le'
        (SAT.computableInPolyTime_clause_length (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const 3)
    exact ComputableInPolyTime.allWithInput ComputableInPolyTime.id' hle
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ => φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encList (encPair encNat encBool))
  have hall : ComputableInPolyTime
      (fun φ : CNF ℕ =>
        if φ.all (fun c => decide (c.length ≤ 3)) then
          if φ.isEmpty then encMDP noMDP
          else
            List.replicate (crtSpecs φ).length true ++ [false, true, false, true, false] ++
              (crtSpecs φ).map (fun s => s.2.2) ++
              (crtSpecs φ).map (fun s => s.2.1) ++
              (crtSpecs φ).flatMap (fun s =>
                (List.range (crtSpecs φ).length).map fun v => decide (v = s.1))
        else encMDP yesMDP) encCNF encBits :=
    h3.ite' (hemp.ite' (ComputableInPolyTime.const (encMDP noMDP)) hbody)
      (ComputableInPolyTime.const (encMDP yesMDP))
  exact computableInPolyTime_of_eq hall fun φ => by
    unfold crtMDP
    by_cases h3' : φ.all (fun c => decide (c.length ≤ 3)) = true
    · simp only [h3', ↓reduceIte, ↓reduceDIte]
      by_cases hemp' : φ.isEmpty = true
      · simp only [hemp', ↓reduceIte, ↓reduceDIte]
      · simp only [hemp', Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        exact (encode_crtBodyMDP φ (by simpa using hemp')).symm
    · simp only [h3', Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]

private theorem polyTimeReducible_threeSAT_compl_of_sandwich {B : Set MDPInstance}
    (hlo : BoundAlwaysSync ⊆ B) (hhi : B ⊆ PosStronglySync) :
    PolyTimeReducible encCNF encMDP ThreeSATᶜ B := by
  refine ⟨crtMDP, computableInPolyTime_crtMDP, fun φ => ?_⟩
  constructor
  · intro hnot; exact hlo (crtMDP_yes_of_not_mem_ThreeSAT hnot)
  · intro hB hsat; exact crtMDP_no_of_mem_ThreeSAT hsat (hhi hB)

private theorem boundAlwaysSync_subset_posAlwaysSync : BoundAlwaysSync ⊆ PosAlwaysSync :=
  fun I hI => ((mem_boundAlwaysSync_iff I).mp hI).1

private theorem boundAlwaysSync_subset_boundStronglySync : BoundAlwaysSync ⊆ BoundStronglySync :=
  fun I hI => ((mem_boundAlwaysSync_iff I).mp hI).2

private theorem posAlwaysSync_subset_posStronglySync : PosAlwaysSync ⊆ PosStronglySync := by
  intro I hI
  rw [mem_posAlwaysSync_iff] at hI
  rw [mem_posStronglySync_iff]
  exact fun i _ => hI i

private theorem boundStronglySync_subset_posStronglySync : BoundStronglySync ⊆ PosStronglySync := by
  intro I hI
  rw [mem_boundStronglySync_iff] at hI
  rw [mem_posStronglySync_iff]
  intro i hi
  obtain ⟨q₀, hq₀, q, ⟨_, hqT⟩, hw⟩ := hI i hi
  exact ⟨q₀, hq₀, q, hqT, hw⟩

/-- `PosAlwaysSync` is `coNP`-hard under polynomial-time many-one reductions. -/
theorem posAlwaysSync_coNPHard : coNPHard encMDP PosAlwaysSync :=
  (NPHard.compl ThreeSAT_npComplete.2).trans
    (polyTimeReducible_threeSAT_compl_of_sandwich
      boundAlwaysSync_subset_posAlwaysSync posAlwaysSync_subset_posStronglySync)

/-- `BoundAlwaysSync` is `coNP`-hard under polynomial-time many-one reductions. -/
theorem boundAlwaysSync_coNPHard : coNPHard encMDP BoundAlwaysSync :=
  (NPHard.compl ThreeSAT_npComplete.2).trans
    (polyTimeReducible_threeSAT_compl_of_sandwich Set.Subset.rfl
      (boundAlwaysSync_subset_posAlwaysSync.trans posAlwaysSync_subset_posStronglySync))

/-- `PosStronglySync` is `coNP`-hard under polynomial-time many-one reductions. -/
theorem posStronglySync_coNPHard : coNPHard encMDP PosStronglySync :=
  (NPHard.compl ThreeSAT_npComplete.2).trans
    (polyTimeReducible_threeSAT_compl_of_sandwich
      (boundAlwaysSync_subset_posAlwaysSync.trans posAlwaysSync_subset_posStronglySync)
      Set.Subset.rfl)

/-- `BoundStronglySync` is `coNP`-hard under polynomial-time many-one reductions. -/
theorem boundStronglySync_coNPHard : coNPHard encMDP BoundStronglySync :=
  (NPHard.compl ThreeSAT_npComplete.2).trans
    (polyTimeReducible_threeSAT_compl_of_sandwich
      boundAlwaysSync_subset_boundStronglySync boundStronglySync_subset_posStronglySync)

/-- **coNP-Completeness of Positively Always Synchronizing MDPs**:
`PosAlwaysSync` is `coNP`-complete. -/
theorem posAlwaysSync_coNPComplete : coNPComplete encMDP PosAlwaysSync :=
  ⟨posAlwaysSync_mem_coNP, posAlwaysSync_coNPHard⟩

/-- **coNP-Completeness of Boundedly Always Synchronizing MDPs**:
`BoundAlwaysSync` is `coNP`-complete. -/
theorem boundAlwaysSync_coNPComplete : coNPComplete encMDP BoundAlwaysSync :=
  ⟨boundAlwaysSync_mem_coNP, boundAlwaysSync_coNPHard⟩

/-- **coNP-Completeness of Positively Strongly Synchronizing MDPs**:
`PosStronglySync` is `coNP`-complete. -/
theorem posStronglySync_coNPComplete : coNPComplete encMDP PosStronglySync :=
  ⟨posStronglySync_mem_coNP, posStronglySync_coNPHard⟩

/-- **coNP-Completeness of Boundedly Strongly Synchronizing MDPs**:
`BoundStronglySync` is `coNP`-complete. -/
theorem boundStronglySync_coNPComplete : coNPComplete encMDP BoundStronglySync :=
  ⟨boundStronglySync_mem_coNP, boundStronglySync_coNPHard⟩

end CoNPHardness

section Theorem4Summary

/-- **Theorem 4 (`theo:pos-bound-complexity`) & Table 2**: complete complexity classification of
positive and bounded synchronizing membership problems:
- Eventually synchronizing (positive and bounded) and positively weakly synchronizing are
  `NL`-complete on general MDPs;
- Boundedly weakly synchronizing is `P`-complete on general MDPs (`NL`-complete when restricted to
  Markov chains `|A| = 1`);
- Always synchronizing and strongly synchronizing (both positive and bounded) are
  `coNP`-complete on general MDPs. -/
theorem theo_pos_bound_complexity :
    LogSpaceComplete @NL encMDP PosEventSync ∧
    LogSpaceComplete @NL encMDP BoundEventSync ∧
    LogSpaceComplete @NL encMDP PosWeaklySync ∧
    LogSpaceComplete @P encMDP BoundWeaklySync ∧
    LogSpaceComplete @NL encMC BoundWeaklySyncMC ∧
    coNPComplete encMDP PosAlwaysSync ∧
    coNPComplete encMDP BoundAlwaysSync ∧
    coNPComplete encMDP PosStronglySync ∧
    coNPComplete encMDP BoundStronglySync :=
  ⟨posEventSync_logSpaceComplete_NL,
   boundEventSync_logSpaceComplete_NL,
   posWeaklySync_logSpaceComplete_NL,
   boundWeaklySync_logSpaceComplete_P,
   boundWeaklySyncMC_logSpaceComplete_NL,
   posAlwaysSync_coNPComplete,
   boundAlwaysSync_coNPComplete,
   posStronglySync_coNPComplete,
   boundStronglySync_coNPComplete⟩

end Theorem4Summary

end Papers.arxiv_2204_12814
