module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
public import «Papers».arxiv_2211_17199.GeneralUtilitarian
public import «Papers».arxiv_2211_17199.HungarianBridge
public import «Papers».arxiv_2211_17199.MRMPolyTime
public import «Papers».arxiv_2211_17199.MaxTotalBenefit
public import «Papers».arxiv_2211_17199.Rawlsian
public import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Rawlsian Social Welfare Solver (Theorem `thm:rawlsian`, Part 2)

Completes Theorem `thm:rawlsian` (`main.tex:1260-1269`) by showing that a `k`-round matching
maximizing the Rawlsian minimum satisfaction ratio (and simultaneously maximizing utilitarian
social welfare) can be computed in polynomial time on a multi-tape Turing machine
(`Turing.MultiTapeTM.ComputableInPolyTime`).

Using executable lowest-terms Farey enumeration (`fareyPairs`), we construct the binary-encoded
input matrix `rawlsianHungarianEncode x` of the Word-RAM Hungarian program
`Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram` in polynomial time, prove a polynomial
unary word-width schedule `rawlsianWidth x`, and transport the Word-RAM execution to a multi-tape
Turing machine via `Program.ComputesListInTime.turingComputableInPolyTime_of_width`.

## Main definitions

* `Papers.«arxiv-2211.17199».fareyPairs`: executable duplicate-free enumeration of
  `F = {k₁ / k₂ | 1 ≤ k₁ ≤ k₂ ≤ k} ∪ {0}` in lowest terms.
* `Papers.«arxiv-2211.17199».rawlsianHungarianInst` and
  `Papers.«arxiv-2211.17199».rawlsianOptimalAssignment`: balanced Hungarian instance and optimal
  assignment list for Rawlsian `MRM`.
* `Papers.«arxiv-2211.17199».decodeAssignmentToMRM`: decodes a Hungarian assignment list into a
  `KRoundMatching`.

## Main results

* `Papers.«arxiv-2211.17199».fareyPairs_length_eq_card_fareySet` and
  `Papers.«arxiv-2211.17199».fareyPairs_filter_length_eq_descRank`: exact agreement with
  `fareySet` and `descRank`.
* `Papers.«arxiv-2211.17199».rawlsianOptimalAssignment_correct`: `decodeAssignmentToMRM` of
  `rawlsianOptimalAssignment x` maximizes Rawlsian minimum satisfaction ratio (and utilitarian
  welfare).
* `Papers.«arxiv-2211.17199».computableInPolyTime_rawlsianOptimalAssignment`
  (Theorem `thm:rawlsian`, polynomial-time part): `rawlsianOptimalAssignment` is computable in
  multi-tape Turing-machine polynomial time.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.Hungarian
open Cslib.WordRAM
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local fun_prop] encRawMRMInstance_numResources_polyTime
  encRawMRMInstance_numRounds_polyTime encRawMRMInstance_edges_polyTime
  encRawMRMInstance_agents_polyTime encRawMRMInstance_mk_polyTime

private theorem mul_add_lt_mul'' {a b n k : ℕ} (ha : a < n) (hb : b < k) : a * k + b < n * k := by
  have h1 : a * k + b < (a + 1) * k := by
    have := Nat.add_lt_add_left hb (a * k); nlinarith
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k (Nat.succ_le_of_lt ha))

/-! ### Executable Farey enumeration and descending rank -/

/-- Executable coprimality check on integers `1 ≤ a ≤ b ≤ k`: returns `true` iff no `d ∈ {2, …, k}`
divides both `a` and `b`. -/
@[expose] def isCoprimeSmall (k a b : ℕ) : Bool :=
  !(List.range (k + 1)).any fun d =>
    decide (2 ≤ d) && decide (a % d = 0) && decide (b % d = 0)

/-- Executable duplicate-free list of lowest-terms pairs `(a, b)` representing all elements of
`fareySet k = {k₁ / k₂ | 1 ≤ k₁ ≤ k₂ ≤ k} ∪ {0}` (`main.tex:1275`). -/
@[expose] def fareyPairs (k : ℕ) : List (ℕ × ℕ) :=
  (0, 1) :: (List.range (k + 1)).flatMap fun b =>
    ((List.range (b + 1)).filter fun a =>
      decide (1 ≤ a) && isCoprimeSmall k a b).map fun a => (a, b)

private theorem isCoprimeSmall_eq_true_iff {k a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbk : b ≤ k) :
    isCoprimeSmall k a b = true ↔ Nat.Coprime a b := by
  simp only [isCoprimeSmall, Bool.not_eq_true', List.any_eq_false, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    by_contra hnc
    have hg_ne1 : Nat.gcd a b ≠ 1 := hnc
    have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hg2 : 2 ≤ Nat.gcd a b := by omega
    have hgle : Nat.gcd a b ≤ b := Nat.gcd_le_right a (by omega)
    exact h (Nat.gcd a b) (by omega) ⟨⟨hg2, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b)⟩,
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩
  · intro hcop d _ ⟨⟨hd2, hda⟩, hdb⟩
    have hd_gcd : d ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb)
    rw [hcop] at hd_gcd
    have hd1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_gcd
    omega

private theorem mem_fareyPairs_iff {k : ℕ} {p : ℕ × ℕ} :
    p ∈ fareyPairs k ↔
      p = (0, 1) ∨ (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ k ∧ Nat.Coprime p.1 p.2) := by
  simp only [fareyPairs, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨b, hb, a, ⟨hab, ha1, hcop⟩, rfl⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨ha1, by omega, by omega,
        (isCoprimeSmall_eq_true_iff ha1 (by omega) (by omega)).1 hcop⟩
  · rintro (rfl | ⟨ha1, hab, hbk, hcop⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨p.2, by omega, p.1,
        ⟨by omega, ha1, (isCoprimeSmall_eq_true_iff ha1 hab hbk).2 hcop⟩, rfl⟩

private theorem fareyPairs_nodup (k : ℕ) : (fareyPairs k).Nodup := by
  rw [fareyPairs, List.nodup_cons]
  refine ⟨?_, ?_⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Prod.mk.injEq, not_exists, not_and]
    intro b _ a ⟨_, ha1, _⟩ h0 _
    omega
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ => ?_, ?_⟩
    · exact ((List.nodup_range).filter _).map fun _ _ h => (Prod.mk.inj h).1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      simp only [List.getElem_range] at h2
      have := (Prod.mk.inj h2).2
      omega

private theorem fareyPairs_rat_injOn (k : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => (p.1 : ℚ) / (p.2 : ℚ)) {p | p ∈ fareyPairs k} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := mem_fareyPairs_iff.1 hp₁
  have h2 := mem_fareyPairs_iff.1 hp₂
  have hb1 : 0 < p₁.2 := by rcases h1 with rfl | ⟨_, _, _, _⟩ <;> omega
  have hb2 : 0 < p₂.2 := by rcases h2 with rfl | ⟨_, _, _, _⟩ <;> omega
  have hcop1 : Nat.Coprime p₁.1 p₁.2 := by
    rcases h1 with rfl | ⟨_, _, _, hc⟩
    · exact (Nat.coprime_zero_left 1).2 rfl
    · exact hc
  have hcop2 : Nat.Coprime p₂.1 p₂.2 := by
    rcases h2 with rfl | ⟨_, _, _, hc⟩
    · exact (Nat.coprime_zero_left 1).2 rfl
    · exact hc
  have hcross : p₁.1 * p₂.2 = p₂.1 * p₁.2 := by
    have hb1Q : (p₁.2 : ℚ) ≠ 0 := by exact_mod_cast hb1.ne'
    have hb2Q : (p₂.2 : ℚ) ≠ 0 := by exact_mod_cast hb2.ne'
    have hq : (p₁.1 : ℚ) * (p₂.2 : ℚ) = (p₂.1 : ℚ) * (p₁.2 : ℚ) := by
      field_simp [hb1Q, hb2Q] at heq; linarith
    exact_mod_cast hq
  have hdvd1 : p₁.2 ∣ p₂.2 := by
    have : p₁.2 ∣ p₁.1 * p₂.2 := ⟨p₂.1, by linarith⟩
    exact hcop1.symm.dvd_of_dvd_mul_left this
  have hdvd2 : p₂.2 ∣ p₁.2 := by
    have : p₂.2 ∣ p₂.1 * p₁.2 := ⟨p₁.1, by linarith⟩
    exact hcop2.symm.dvd_of_dvd_mul_left this
  have hb_eq : p₁.2 = p₂.2 := Nat.dvd_antisymm hdvd1 hdvd2
  have ha_eq : p₁.1 = p₂.1 :=
    Nat.eq_of_mul_eq_mul_right hb2 (by rw [hb_eq] at hcross; exact hcross)
  exact Prod.ext ha_eq hb_eq

/-- `(fareyPairs k).length` equals `(fareySet k).card`. -/
theorem fareyPairs_length_eq_card_fareySet (k : ℕ) :
    (fareyPairs k).length = (fareySet k).card := by
  rw [← List.toFinset_card_of_nodup (fareyPairs_nodup k)]
  refine Finset.card_bij (fun p _ => (p.1 : ℚ) / (p.2 : ℚ)) ?_ ?_ ?_
  · intro p hp
    rcases mem_fareyPairs_iff.1 (List.mem_toFinset.1 hp) with rfl | ⟨ha1, hab, hbk, _⟩
    · simp [zero_mem_fareySet]
    · exact div_mem_fareySet (by omega) hbk hab
  · intro p₁ hp₁ p₂ hp₂ heq
    exact fareyPairs_rat_injOn k (List.mem_toFinset.1 hp₁) (List.mem_toFinset.1 hp₂) heq
  · intro q hq
    rcases mem_fareySet_iff.1 hq with rfl | ⟨a, b, ha1, hab, hbk, rfl⟩
    · exact ⟨(0, 1), List.mem_toFinset.2 (mem_fareyPairs_iff.2 (Or.inl rfl)), by simp⟩
    · set g := Nat.gcd a b
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b ha1
      have ha' : 1 ≤ a / g := Nat.div_pos (Nat.gcd_le_left b ha1) hgpos
      have hab' : a / g ≤ b / g := Nat.div_le_div_right hab
      have hbk' : b / g ≤ k := (Nat.div_le_self b g).trans hbk
      have hcop : Nat.Coprime (a / g) (b / g) := Nat.coprime_div_gcd_div_gcd hgpos
      refine ⟨(a / g, b / g),
        List.mem_toFinset.2 (mem_fareyPairs_iff.2 (Or.inr ⟨ha', hab', hbk', hcop⟩)), ?_⟩
      have hga : (a / g) * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      have hgb : (b / g) * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
      have hgb_pos : (0 : ℚ) < ((b / g : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b / g)
      have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
      have hcross : (a / g : ℕ) * b = a * (b / g) := by
        have h1 : (a / g) * ((b / g) * g) = ((a / g) * g) * (b / g) := by ring
        rw [hgb, hga] at h1; exact h1
      rw [div_eq_div_iff hgb_pos.ne' hb_pos.ne']
      exact_mod_cast hcross

/-- Filtered length of `fareyPairs k` computes `descRank k (a / b)` exactly for `1 ≤ b`. -/
theorem fareyPairs_filter_length_eq_descRank (k a b : ℕ) (hb : 1 ≤ b) :
    ((fareyPairs k).filter fun p => decide (a * p.2 ≤ p.1 * b)).length =
      descRank k ((a : ℚ) / (b : ℚ)) := by
  rw [descRank_eq_card_filter]
  have hnd : ((fareyPairs k).filter fun p => decide (a * p.2 ≤ p.1 * b)).Nodup :=
    (fareyPairs_nodup k).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hle_iff : ∀ p : ℕ × ℕ, 0 < p.2 →
      (a * p.2 ≤ p.1 * b ↔ (a : ℚ) / (b : ℚ) ≤ (p.1 : ℚ) / (p.2 : ℚ)) := by
    intro p hp2
    have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
    have hpQ : (0 : ℚ) < (p.2 : ℚ) := by exact_mod_cast hp2
    rw [div_le_div_iff₀ hbQ hpQ]
    exact_mod_cast Iff.rfl
  refine Finset.card_bij (fun p _ => (p.1 : ℚ) / (p.2 : ℚ)) ?_ ?_ ?_
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
    have hp2 : 0 < p.2 := by
      rcases mem_fareyPairs_iff.1 hp.1 with rfl | ⟨_, _, _, _⟩ <;> omega
    refine mem_filter.2 ⟨?_, (hle_iff p hp2).1 hp.2⟩
    rcases mem_fareyPairs_iff.1 hp.1 with rfl | ⟨ha1, hab, hbk, _⟩
    · simp [zero_mem_fareySet]
    · exact div_mem_fareySet (by omega) hbk hab
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [List.mem_toFinset, List.mem_filter] at hp₁ hp₂
    exact fareyPairs_rat_injOn k hp₁.1 hp₂.1 heq
  · intro q hq
    rw [mem_filter] at hq
    obtain ⟨hqF, hle⟩ := hq
    rcases mem_fareySet_iff.1 hqF with rfl | ⟨c, d, hc1, hcd, hdk, rfl⟩
    · refine ⟨(0, 1), List.mem_toFinset.2 (List.mem_filter.2
        ⟨mem_fareyPairs_iff.2 (Or.inl rfl), decide_eq_true ((hle_iff (0, 1) (by omega)).2 (by
          simpa using hle))⟩), by simp⟩
    · set g := Nat.gcd c d
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d hc1
      have hc' : 1 ≤ c / g := Nat.div_pos (Nat.gcd_le_left d hc1) hgpos
      have hcd' : c / g ≤ d / g := Nat.div_le_div_right hcd
      have hdk' : d / g ≤ k := (Nat.div_le_self d g).trans hdk
      have hcop : Nat.Coprime (c / g) (d / g) := Nat.coprime_div_gcd_div_gcd hgpos
      have hqeq : ((c / g : ℕ) : ℚ) / ((d / g : ℕ) : ℚ) = (c : ℚ) / (d : ℚ) := by
        have hgc : (c / g) * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c d)
        have hgd : (d / g) * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right c d)
        have hd'pos : (0 : ℚ) < ((d / g : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d / g)
        have hdpos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 0 < d)
        have hcross : (c / g : ℕ) * d = c * (d / g) := by
          have h1 : (c / g) * ((d / g) * g) = ((c / g) * g) * (d / g) := by ring
          rw [hgd, hgc] at h1; exact h1
        rw [div_eq_div_iff hd'pos.ne' hdpos.ne']
        exact_mod_cast hcross
      refine ⟨(c / g, d / g), List.mem_toFinset.2 (List.mem_filter.2
        ⟨mem_fareyPairs_iff.2 (Or.inr ⟨hc', hcd', hdk', hcop⟩),
          decide_eq_true ((hle_iff (c / g, d / g) (by omega)).2 (hqeq.symm ▸ hle))⟩), hqeq⟩

/-! ### Executable Rawlsian Hungarian instance and decoding -/

/-- Unsigned weight magnitude for entry `(u, v)` in the Rawlsian Hungarian matrix of `x`. -/
@[expose] def rawlsianWeightEntry (x : RawMRMInstance) (u v : ℕ) : ℕ :=
  let n := x.agents.length
  let m := x.numResources
  let k := x.numRounds
  if !x.isWellFormedBool || decide (n = 0) || decide (k = 0) then 0
  else if decide (n * k ≤ u) then 0
  else
    let i := u / k
    let r := u % k
    let ag := x.agents.getD i ([], 0)
    if !decide (r ∈ ag.1) then 0
    else
      let F := fareyPairs k
      let D := (n * k) ^ F.length
      if decide (v < m * k) then
        let j := v / k
        let r' := v % k
        if decide (r = r') && decide ((i, j) ∈ x.edges) then D else 0
      else
        let v' := v - m * k
        let i' := v' / k
        let p := v' % k
        if decide (i = i') then
          if decide (p < ag.2) then
            let rk := (F.filter fun q => decide (p * q.2 ≤ q.1 * ag.2)).length
            D - (n * k) ^ rk
          else if decide (p < RawMRMInstance.validRoundCount k ag.1) then
            (k + 1) * D
          else 0
        else 0

/-- Signed Word-RAM encoding of `-(w : ℤ)`: `0` when `w = 0`, else `2 * w + 1`. -/
@[expose] def encodeNegNat (w : ℕ) : ℕ :=
  if decide (w = 0) then 0 else 2 * w + 1

private theorem encodeNegNat_eq_signed (w : ℕ) :
    encodeNegNat w = Signed.encode (-(w : ℤ)) := by
  simp only [encodeNegNat, Signed.encode, Int.natAbs_neg, Int.natAbs_natCast]
  by_cases hw : w = 0
  · subst hw; simp
  · simp [hw]

/-- Balanced Hungarian instance for the Rawlsian `MRM` objective on any `RawMRMInstance`. -/
@[expose] def rawlsianHungarianInst (x : RawMRMInstance) : Instance where
  n := mrmSideLen x
  cost := fun p => -((rawlsianWeightEntry x p.1.val p.2.val : ℕ) : ℤ)

/-- Encoded signed Word-RAM entry `(u, v)` of the Rawlsian Hungarian matrix. -/
@[expose] def rawlsianEncodedEntry (x : RawMRMInstance) (u v : ℕ) : ℕ :=
  encodeNegNat (rawlsianWeightEntry x u v)

/-- Row `u` of the Rawlsian Hungarian encoding matrix. -/
@[expose] def rawlsianHungarianRow (x : RawMRMInstance) (u : ℕ) : List ℕ :=
  (List.range (mrmSideLen x)).map (rawlsianEncodedEntry x u)

/-- Executable word list matching `(rawlsianHungarianInst x).encode` for Word-RAM simulation. -/
@[expose] def rawlsianHungarianEncode (x : RawMRMInstance) : List ℕ :=
  mrmSideLen x :: (List.range (mrmSideLen x)).flatMap (rawlsianHungarianRow x)

private theorem rawlsianHungarianEncode_eq (x : RawMRMInstance) :
    rawlsianHungarianEncode x = (rawlsianHungarianInst x).encode := by
  simp only [rawlsianHungarianEncode, rawlsianHungarianInst, Instance.encode]
  congr 1
  set N := mrmSideLen x
  have hrow_eq : rawlsianHungarianRow x = fun u =>
      (List.range N).map fun v => encodeNegNat (rawlsianWeightEntry x u v) := rfl
  rw [hrow_eq]
  have hmap : ∀ u : Fin N,
      (List.range N).map (fun v => encodeNegNat (rawlsianWeightEntry x u.val v)) =
      (List.finRange N).map (fun v =>
        Signed.encode (-((rawlsianWeightEntry x u.val v.val : ℕ) : ℤ))) := by
    intro u
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
    exact encodeNegNat_eq_signed _
  have hflat : ∀ L : List (Fin N),
      (L.map Fin.val).flatMap (fun u =>
        (List.range N).map fun v => encodeNegNat (rawlsianWeightEntry x u v)) =
      L.flatMap fun u =>
        (List.finRange N).map fun v =>
          Signed.encode (-((rawlsianWeightEntry x u.val v.val : ℕ) : ℤ)) := by
    intro L
    induction L with
    | nil => rfl
    | cons u tl ih =>
      simp only [List.map_cons, List.flatMap_cons, hmap u, ih]
  have hrg : (List.finRange N).map Fin.val = List.range N :=
    List.ext_getElem (by simp) (by simp)
  simpa only [hrg] using hflat (List.finRange N)

private theorem rawlsianCost_eq_maxTB_entry (x : RawMRMInstance) (hwf : x.IsWellFormed)
    (hn : 1 ≤ x.agents.length) (hk : 1 ≤ x.numRounds)
    (hreq : ∀ i : Fin x.agents.length, 1 ≤ (x.agents[i]).2)
    (u v : Fin (maxTBHungarianSize x.toMRMInstance)) :
    -((rawlsianWeightEntry x u.val v.val : ℕ) : ℤ) =
      (maxTBHungarianInst x.toMRMInstance (rawlsianDenom x.agents.length x.numRounds)
        (fun i ℓ =>
          rawlsianNum x.agents.length x.numRounds
            (((ℓ - 1 : ℕ) : ℚ) / (x.toMRMInstance.req i : ℚ)))).cost (u, v) := by
  have hwfB : x.isWellFormedBool = true := (x.isWellFormedBool_eq_true_iff).2 hwf
  have hn0 : x.agents.length ≠ 0 := by omega
  have hk0 : x.numRounds ≠ 0 := by omega
  have hk0' : x.toMRMInstance.k ≠ 0 := hk0
  have hD : (x.agents.length * x.numRounds) ^ (fareyPairs x.numRounds).length =
      rawlsianDenom x.agents.length x.numRounds := by
    rw [rawlsianDenom_eq_pow, fareyPairs_length_eq_card_fareySet]
  dsimp only [maxTBHungarianInst]
  simp only [hk0', ↓reduceDIte]
  by_cases hu : u.val < x.toMRMInstance.n * x.toMRMInstance.k
  · simp only [hu, ↓reduceDIte]
    set i : Fin x.toMRMInstance.n :=
      ⟨u.val / x.toMRMInstance.k,
        Nat.div_lt_of_lt_mul (Nat.mul_comm x.toMRMInstance.n x.toMRMInstance.k ▸ hu)⟩
    set r : Fin x.toMRMInstance.k := ⟨u.val % x.toMRMInstance.k, Nat.mod_lt _ hk⟩
    have hnotle : ¬ x.agents.length * x.numRounds ≤ u.val := not_le.2 hu
    have hgetD : x.agents.getD (u.val / x.numRounds) ([], 0) = x.agents[i.val]'i.isLt :=
      List.getD_eq_getElem _ _ i.isLt
    by_cases hmem' : r ∈ x.toMRMInstance.permRounds i
    · rw [ite_eq_left_iff.2 fun h => absurd hmem' h]
      have hmem : u.val % x.numRounds ∈ (x.agents[i.val]'i.isLt).1 := (mem_filter.1 hmem').2
      by_cases hv : v.val < x.toMRMInstance.m * x.toMRMInstance.k
      · simp only [hv, ↓reduceDIte]
        set j : Fin x.toMRMInstance.m :=
          ⟨v.val / x.toMRMInstance.k,
            Nat.div_lt_of_lt_mul (Nat.mul_comm x.toMRMInstance.m x.toMRMInstance.k ▸ hv)⟩
        set r' : Fin x.toMRMInstance.k := ⟨v.val % x.toMRMInstance.k, Nat.mod_lt _ hk⟩
        have hhv : v.val < x.numResources * x.numRounds := hv
        by_cases hcond : r = r' ∧ x.toMRMInstance.compat (i, j) = true
        · rw [ite_eq_left_iff.2 fun h => absurd hcond h]
          have hrr' : decide (u.val % x.numRounds = v.val % x.numRounds) = true :=
            decide_eq_true (congrArg Fin.val hcond.1)
          have hedge : (u.val / x.numRounds, v.val / x.numRounds) ∈ x.edges :=
            of_decide_eq_true hcond.2
          unfold rawlsianWeightEntry
          simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, hnotle, hgetD, hmem, decide_true, hD, hhv, hrr', hedge, Bool.and_self]
        · rw [ite_eq_right_iff.2 fun h => absurd h hcond]
          have hfalse : (decide (u.val % x.numRounds = v.val % x.numRounds) &&
              decide ((u.val / x.numRounds, v.val / x.numRounds) ∈ x.edges)) = false :=
            Bool.eq_false_iff.2 fun hc => by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              exact hcond ⟨Fin.ext hc.1, decide_eq_true hc.2⟩
          unfold rawlsianWeightEntry
          simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, hnotle, hgetD, hmem, decide_true, hhv, hfalse, Nat.cast_zero, neg_zero]
      · simp only [hv, ↓reduceDIte]
        have hnotv : ¬ v.val < x.numResources * x.numRounds := hv
        by_cases hi_eq : i.val = (v.val - x.toMRMInstance.m * x.toMRMInstance.k) / x.toMRMInstance.k
        · rw [ite_eq_left_iff.2 fun h => absurd hi_eq h]
          have hi_eqB : decide (u.val / x.numRounds =
              (v.val - x.numResources * x.numRounds) / x.numRounds) = true :=
            decide_eq_true hi_eq
          have hreq_eq : x.toMRMInstance.req i = (x.agents[i.val]'i.isLt).2 :=
            x.toMRMInstance_req_of_isWellFormed hwf i
          by_cases hpρ :
              (v.val - x.toMRMInstance.m * x.toMRMInstance.k) % x.toMRMInstance.k <
                x.toMRMInstance.req i
          · rw [ite_eq_left_iff.2 fun h => absurd hpρ h]
            have hpρ' : (v.val - x.numResources * x.numRounds) % x.numRounds <
                (x.agents[i.val]'i.isLt).2 := hreq_eq ▸ hpρ
            have hnum : (x.agents.length * x.numRounds) ^
                ((fareyPairs x.numRounds).filter fun q =>
                  decide ((v.val - x.numResources * x.numRounds) % x.numRounds * q.2 ≤
                    q.1 * (x.agents[i.val]'i.isLt).2)).length =
                rawlsianNum x.agents.length x.numRounds
                  ((((v.val - x.toMRMInstance.m * x.toMRMInstance.k) % x.toMRMInstance.k + 1 - 1 :
                    ℕ) : ℚ) / (x.toMRMInstance.req i : ℚ)) := by
              rw [rawlsianNum_eq_pow, Nat.add_sub_cancel, hreq_eq]
              congr 1
              exact fareyPairs_filter_length_eq_descRank x.numRounds _
                (x.agents[i.val]'i.isLt).2 (hreq i)
            unfold rawlsianWeightEntry
            simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or,
              Bool.false_eq_true, ↓reduceIte, hnotle, hgetD, hmem, decide_true, hD, hnotv, hi_eqB,
              hpρ', hnum]
            rfl
          · rw [ite_eq_right_iff.2 fun h => absurd h hpρ]
            have hnotρ : ¬ (v.val - x.numResources * x.numRounds) % x.numRounds <
                (x.agents[i.val]'i.isLt).2 := hreq_eq ▸ hpρ
            by_cases hpc :
                (v.val - x.toMRMInstance.m * x.toMRMInstance.k) % x.toMRMInstance.k <
                  (x.toMRMInstance.permRounds i).card
            · rw [ite_eq_left_iff.2 fun h => absurd hpc h]
              have hpc' : (v.val - x.numResources * x.numRounds) % x.numRounds <
                  RawMRMInstance.validRoundCount x.numRounds (x.agents[i.val]'i.isLt).1 := by
                rw [RawMRMInstance.validRoundCount_eq_card]; exact hpc
              unfold rawlsianWeightEntry
              simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte, hnotle, hgetD, hmem, decide_true, hD, hnotv,
                hi_eqB, hnotρ, hpc']
              rfl
            · rw [ite_eq_right_iff.2 fun h => absurd h hpc]
              have hnotc : ¬ (v.val - x.numResources * x.numRounds) % x.numRounds <
                  RawMRMInstance.validRoundCount x.numRounds (x.agents[i.val]'i.isLt).1 := by
                rw [RawMRMInstance.validRoundCount_eq_card]; exact hpc
              unfold rawlsianWeightEntry
              simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or,
                Bool.false_eq_true, ↓reduceIte, hnotle, hgetD, hmem, decide_true, hnotv, hi_eqB,
                hnotρ, hnotc, Nat.cast_zero, neg_zero]
        · rw [ite_eq_right_iff.2 fun h => absurd h hi_eq]
          have hnoti : ¬ u.val / x.numRounds =
              (v.val - x.numResources * x.numRounds) / x.numRounds := hi_eq
          unfold rawlsianWeightEntry
          simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, hnotle, hgetD, hmem, decide_true, hnotv, hnoti, Nat.cast_zero, neg_zero]
    · rw [ite_eq_right_iff.2 fun h => absurd h hmem']
      have hnotmem : u.val % x.numRounds ∉ (x.agents[i.val]'i.isLt).1 := fun hm =>
        hmem' (mem_filter.2 ⟨mem_univ _, hm⟩)
      unfold rawlsianWeightEntry
      simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or, Bool.false_eq_true,
        ↓reduceIte, hnotle, hgetD, hnotmem, Bool.not_false, Nat.cast_zero, neg_zero]
  · simp only [hu, ↓reduceDIte]
    have hle : x.agents.length * x.numRounds ≤ u.val := not_lt.1 hu
    unfold rawlsianWeightEntry
    simp only [hwfB, Bool.not_true, hn0, hk0, decide_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, hle, decide_true, Nat.cast_zero, neg_zero]

/-- On every well-formed `RawMRMInstance` with `1 ≤ n, 1 ≤ k`, and `∀ i, 1 ≤ ρ_i`,
`rawlsianHungarianInst x` coincides entrywise with `maxTBHungarianInst` for the Rawlsian weights. -/
theorem rawlsianHungarianInst_eq_maxTB (x : RawMRMInstance) (hwf : x.IsWellFormed)
    (hn : 1 ≤ x.agents.length) (hk : 1 ≤ x.numRounds)
    (hreq : ∀ i : Fin x.agents.length, 1 ≤ (x.agents[i]).2) :
    rawlsianHungarianInst x =
      maxTBHungarianInst x.toMRMInstance (rawlsianDenom x.agents.length x.numRounds)
        (fun i ℓ =>
          rawlsianNum x.agents.length x.numRounds
            (((ℓ - 1 : ℕ) : ℚ) / (x.toMRMInstance.req i : ℚ))) := by
  change Instance.mk (maxTBHungarianSize x.toMRMInstance)
      (fun p => -((rawlsianWeightEntry x p.1.val p.2.val : ℕ) : ℤ)) = _
  dsimp only [maxTBHungarianInst]
  congr 1
  funext ⟨u, v⟩
  exact rawlsianCost_eq_maxTB_entry x hwf hn hk hreq u v

/-- Optimal Hungarian assignment list for Rawlsian social welfare on a `RawMRMInstance`. -/
@[expose] def rawlsianOptimalAssignment (x : RawMRMInstance) : List ℕ :=
  (rawlsianHungarianInst x).assignment

/-- Decode a balanced Hungarian assignment list `assign` (mapping row `u` to column `assign[u]`)
into a `KRoundMatching x.toMRMInstance` by retaining all valid type-1 resource assignments. -/
def decodeAssignmentToMRM (x : RawMRMInstance) (assign : List ℕ) :
    KRoundMatching x.toMRMInstance where
  round := fun r =>
    univ.filter fun e : Fin x.toMRMInstance.n × Fin x.toMRMInstance.m =>
      r ∈ x.toMRMInstance.permRounds e.1 ∧
      x.toMRMInstance.compat e = true ∧
      assign.getD (e.1.val * x.numRounds + r.val) (mrmSideLen x) =
        e.2.val * x.numRounds + r.val ∧
      ∀ e' : Fin x.toMRMInstance.n,
        assign.getD (e'.val * x.numRounds + r.val) (mrmSideLen x) =
          e.2.val * x.numRounds + r.val →
        e' = e.1
  isMatching := fun r => by
    have hkpos : 0 < x.numRounds := Nat.zero_lt_of_lt r.isLt
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact (mem_filter.1 he).2.2.1
    · intro i j₁ j₂ h₁ h₂
      have eq1 := (mem_filter.1 h₁).2.2.2.1
      have eq2 := (mem_filter.1 h₂).2.2.2.1
      have hval : j₁.val * x.numRounds + r.val = j₂.val * x.numRounds + r.val := eq1.symm.trans eq2
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
    · intro i₁ i₂ j h₁ h₂
      exact ((mem_filter.1 h₁).2.2.2.2 i₂ (mem_filter.1 h₂).2.2.2.1).symm
  mem_permRounds := fun r e he => (mem_filter.1 he).2.1

private theorem decodeAssignmentToMRM_eq_extract (x : RawMRMInstance)
    (cost : Fin (maxTBHungarianSize x.toMRMInstance) ×
      Fin (maxTBHungarianSize x.toMRMInstance) → ℤ) :
    decodeAssignmentToMRM x (Instance.mk (maxTBHungarianSize x.toMRMInstance) cost).assignment =
      extractMatching
        (hungarianToAuxMatching x.toMRMInstance (hungarian cost).matching)
        (hungarianToAuxMatching_isMatching x.toMRMInstance (hungarian_correct cost).1.1.1) := by
  let H : Instance := ⟨maxTBHungarianSize x.toMRMInstance, cost⟩
  change decodeAssignmentToMRM x H.assignment = _
  ext r ⟨i, j⟩
  have hkpos : 0 < x.numRounds := Nat.zero_lt_of_lt r.isLt
  rw [mem_extractMatching_round_iff]
  simp only [decodeAssignmentToMRM, mem_filter, mem_univ, true_and, mem_hungarianToAuxMatching_iff,
    auxEdge, Bool.and_eq_true, decide_eq_true_eq]
  have hP := (hungarian_correct H.cost).1.1.1
  constructor
  · rintro ⟨hperm, hcompat, hget, _⟩
    refine ⟨hperm, hcompat, ?_⟩
    let u : Fin H.n := embAuxLeft x.toMRMInstance ⟨i, r, hperm⟩
    have hget' : H.assignment.getD u.val (mrmSideLen x) = (H.assignedCol u).val := by
      rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), H.getElem_assignment u]
    have hcol : H.assignedCol u = embAuxRight x.toMRMInstance (.type1 j r) :=
      Fin.ext (hget'.symm.trans hget)
    rw [← hcol]
    exact H.mem_matching_assignedCol u
  · rintro ⟨hperm, hcompat, hmem⟩
    let u : Fin H.n := embAuxLeft x.toMRMInstance ⟨i, r, hperm⟩
    let v : Fin H.n := embAuxRight x.toMRMInstance (.type1 j r)
    have hcol : H.assignedCol u = v := H.assignedCol_eq_of_mem hmem
    have hget : H.assignment.getD u.val (mrmSideLen x) = v.val := by
      rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), H.getElem_assignment u, hcol]
    refine ⟨hperm, hcompat, hget, fun i' hi' => ?_⟩
    have hu'_lt : i'.val * x.numRounds + r.val < H.n := by
      have h1 : i'.val * x.numRounds + r.val < x.agents.length * x.numRounds :=
        mul_add_lt_mul'' i'.isLt r.isLt
      have h2 : H.n = x.agents.length * x.numRounds + x.numResources * x.numRounds := by
        simp only [H, maxTBHungarianSize, RawMRMInstance.toMRMInstance, Nat.add_mul]
      omega
    let u' : Fin H.n := ⟨i'.val * x.numRounds + r.val, hu'_lt⟩
    have hcol' : H.assignedCol u' = v := by
      apply Fin.ext
      rw [← H.getElem_assignment u', ← List.getD_eq_getElem _ _ (by simp [u'.isLt])]
      exact hi'
    have hmem' : (u', v) ∈ (hungarian H.cost).matching := hcol' ▸ H.mem_matching_assignedCol u'
    have hu_eq : u' = u := hP.2.2 u' u v hmem' hmem
    have hval : i'.val * x.numRounds + r.val = i.val * x.numRounds + r.val := congrArg Fin.val hu_eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))

/-- **Theorem `thm:rawlsian` (optimality of executable solver, `main.tex:1260-1269`)**:
On every well-formed `RawMRMInstance` with `1 ≤ n`, `1 ≤ k`, and `∀ i, 1 ≤ ρ_i`, decoding
`rawlsianOptimalAssignment x` produces a `k`-round matching that simultaneously:
1. is optimal for `MaxTB-MRM` under `rawlsianBenefit`;
2. maximizes the Rawlsian minimum satisfaction ratio `minSatRatio`; and
3. maximizes utilitarian social welfare (`totalBenefit` under `utilitarianBenefit`). -/
theorem rawlsianOptimalAssignment_correct (x : RawMRMInstance) (hwf : x.IsWellFormed)
    (hn : 1 ≤ x.agents.length) (hk : 1 ≤ x.numRounds)
    (hreq : ∀ i : Fin x.agents.length, 1 ≤ (x.agents[i]).2) :
    let M := decodeAssignmentToMRM x (rawlsianOptimalAssignment x)
    IsOptimalMaxTB (rawlsianBenefit x.toMRMInstance) M ∧
      (∀ M' : KRoundMatching x.toMRMInstance, M'.IsBounded →
        minSatRatio x.toMRMInstance hn M' ≤ minSatRatio x.toMRMInstance hn M) ∧
      (∀ M' : KRoundMatching x.toMRMInstance, M'.IsBounded →
        totalBenefit (utilitarianBenefit x.toMRMInstance) M' ≤
          totalBenefit (utilitarianBenefit x.toMRMInstance) M) := by
  have hreq' : ∀ i : Fin x.toMRMInstance.n, 1 ≤ x.toMRMInstance.req i := fun i => by
    rw [x.toMRMInstance_req_of_isWellFormed hwf i]; exact hreq i
  have hS : IsIntegerScaled x.toMRMInstance (rawlsianBenefit x.toMRMInstance)
      (rawlsianDenom x.agents.length x.numRounds)
      (fun i ℓ => rawlsianNum x.agents.length x.numRounds
        (((ℓ - 1 : ℕ) : ℚ) / (x.toMRMInstance.req i : ℚ))) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [rawlsianDenom_eq_pow]; exact Nat.pow_pos (Nat.mul_pos hn hk)
    · intro i ℓ _ _
      rw [rawlsianNum_eq_pow, rawlsianDenom_eq_pow]
      exact Nat.pow_le_pow_right (Nat.mul_pos hn hk) (descRank_le_card _ _)
    · intro i ℓ h1 _
      obtain ⟨t, rfl⟩ : ∃ t, ℓ = t + 1 := ⟨ℓ - 1, by omega⟩
      rw [incrementalBenefit_rawlsianBenefit, rawlsianDelta_eq_xi, rawlsianXi_eq_div]
      rfl
  have hopt_extract := hungarianMaxTB_extract_optimal x.toMRMInstance
    (rawlsianBenefit x.toMRMInstance)
    (isValidBenefit_rawlsian x.toMRMInstance hn hk hreq')
    _ _ hS
  have heq : decodeAssignmentToMRM x (rawlsianOptimalAssignment x) =
      extractMatching
        (hungarianToAuxMatching x.toMRMInstance
          (hungarian (maxTBHungarianInst x.toMRMInstance
            (rawlsianDenom x.agents.length x.numRounds)
            (fun i ℓ => rawlsianNum x.agents.length x.numRounds
              (((ℓ - 1 : ℕ) : ℚ) / (x.toMRMInstance.req i : ℚ)))).cost).matching)
        (hungarianToAuxMatching_isMatching x.toMRMInstance
          (hungarian_correct _).1.1.1) := by
    rw [rawlsianOptimalAssignment, rawlsianHungarianInst_eq_maxTB x hwf hn hk hreq]
    exact decodeAssignmentToMRM_eq_extract x _
  have hopt : IsOptimalMaxTB (rawlsianBenefit x.toMRMInstance)
      (decodeAssignmentToMRM x (rawlsianOptimalAssignment x)) := heq ▸ hopt_extract
  refine ⟨hopt,
    rawlsian_opt_maximizes_minSatRatio x.toMRMInstance hn hk hreq' hopt,
    fun M' hB' => ?_⟩
  rw [utilitarian_totalBenefit_eq, utilitarian_totalBenefit_eq]
  exact_mod_cast strictlyIncreasing_opt_maximizes_utilitarian
    (isValidBenefit_rawlsian x.toMRMInstance hn hk hreq')
    (isStrictlyIncreasingBenefit_rawlsian x.toMRMInstance hn hk) hopt M' hB'

/-! ### Multi-tape Turing-machine polynomial time for `rawlsianOptimalAssignment` -/

/-- Unary word width schedule sufficient for `rawlsianHungarianInst x`:
`2 * N + n * k * (k² + 1) + k + 12`, polynomial in `|encRawMRMInstance x|`. -/
@[expose] def rawlsianWidth (x : RawMRMInstance) : ℕ :=
  2 * mrmSideLen x + x.agents.length * x.numRounds * (x.numRounds * x.numRounds + 1) +
    x.numRounds + 12

private theorem rawlsianWeightEntry_le (x : RawMRMInstance) (u v : ℕ) :
    rawlsianWeightEntry x u v ≤
      (x.numRounds + 1) * (x.agents.length * x.numRounds) ^ (fareyPairs x.numRounds).length := by
  dsimp only [rawlsianWeightEntry]
  set D := (x.agents.length * x.numRounds) ^ (fareyPairs x.numRounds).length
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact Nat.le_mul_of_pos_left D (Nat.succ_pos _)
  · exact Nat.zero_le _
  · exact (Nat.sub_le D _).trans (Nat.le_mul_of_pos_left D (Nat.succ_pos _))
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private theorem nat_pow_le_two_pow_mul (a b : ℕ) : a ^ b ≤ 2 ^ (a * b) :=
  (Nat.pow_le_pow_left Nat.lt_two_pow_self.le b).trans_eq (pow_mul 2 a b).symm

private theorem rawlsianHungarianInst_fits_wordBound (x : RawMRMInstance) :
    Fits (rawlsianWidth x) (rawlsianHungarianInst x).wordBound := by
  let n := x.agents.length
  let k := x.numRounds
  let N := mrmSideLen x
  let D := (n * k) ^ (fareyPairs k).length
  have hF : (fareyPairs k).length ≤ k * k + 1 := by
    rw [fareyPairs_length_eq_card_fareySet]; exact card_fareySet_le k
  have hD : D ≤ 2 ^ (n * k * (k * k + 1)) :=
    (nat_pow_le_two_pow_mul (n * k) (fareyPairs k).length).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left (n * k) hF))
  have hmax : (rawlsianHungarianInst x).maxMag ≤ (k + 1) * D := by
    unfold Instance.maxMag
    refine Finset.sup_le fun p _ => ?_
    simpa [rawlsianHungarianInst] using rawlsianWeightEntry_le x p.1.val p.2.val
  have hNpow : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hN1pow : N + 1 ≤ 2 ^ (N + 1) := Nat.lt_two_pow_self.le
  have hk1pow : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
  have h1 : 2 * N * N + 8 * N + 4 ≤ 2 ^ (2 * N + 5) := by
    have hsq : N * N ≤ 2 ^ (2 * N) := by
      calc N * N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul hNpow hNpow
        _ = 2 ^ (2 * N) := by rw [← pow_add, two_mul]
    have hN2 : N ≤ 2 ^ (2 * N) := hNpow.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h12 : 1 ≤ 2 ^ (2 * N) := Nat.one_le_two_pow
    have hpow : 2 ^ (2 * N + 5) = 32 * 2 ^ (2 * N) := by rw [pow_add]; ring
    nlinarith
  have h2 : 4 * (N + 1) * (rawlsianHungarianInst x).maxMag ≤
      2 ^ (N + n * k * (k * k + 1) + k + 4) := by
    calc 4 * (N + 1) * (rawlsianHungarianInst x).maxMag
        ≤ 4 * 2 ^ (N + 1) * ((k + 1) * D) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 hN1pow) hmax
      _ ≤ 4 * 2 ^ (N + 1) * (2 ^ (k + 1) * 2 ^ (n * k * (k * k + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hk1pow hD)
      _ = 2 ^ (N + n * k * (k * k + 1) + k + 4) := by
          have h4 : (4 : ℕ) = 2 ^ 2 := rfl
          rw [h4, ← pow_add, ← pow_add, ← pow_add]
          congr 1; ring
  have hlt1 : 2 * N + 5 < rawlsianWidth x - 1 := by
    dsimp only [rawlsianWidth, N, n, k]; omega
  have hle2 : N + n * k * (k * k + 1) + k + 4 ≤ rawlsianWidth x - 1 := by
    dsimp only [rawlsianWidth, N, n, k]; omega
  have hwpos : 1 ≤ rawlsianWidth x := by dsimp only [rawlsianWidth]; omega
  have hpow_split : 2 ^ rawlsianWidth x =
      2 ^ (rawlsianWidth x - 1) + 2 ^ (rawlsianWidth x - 1) := by
    have : rawlsianWidth x = (rawlsianWidth x - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    omega
  have hstrict : 2 * N * N + 8 * N + 4 < 2 ^ (rawlsianWidth x - 1) :=
    lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by decide) hlt1)
  have hb : 4 * (N + 1) * (rawlsianHungarianInst x).maxMag ≤ 2 ^ (rawlsianWidth x - 1) :=
    h2.trans (Nat.pow_le_pow_right (by decide) hle2)
  unfold Fits Instance.wordBound
  change 2 * N * N + 8 * N + 4 * (N + 1) * (rawlsianHungarianInst x).maxMag + 4 <
    2 ^ rawlsianWidth x
  omega

private theorem rawlsianHungarianInst_inputFits (x : RawMRMInstance) :
    InputFits (rawlsianWidth x) (rawlsianHungarianInst x).encode := by
  have hwb := rawlsianHungarianInst_fits_wordBound x
  set instH := rawlsianHungarianInst x
  refine ⟨hwb.of_le ?_, ?_⟩
  · simp only [Instance.encode, List.length_cons, List.length_flatMap, List.map_const',
      List.length_map, List.length_finRange, List.sum_replicate, smul_eq_mul, Instance.wordBound]
    nlinarith
  · intro y hy
    simp only [Instance.encode, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and] at hy
    rcases hy with rfl | ⟨u, v, rfl⟩
    · exact hwb.of_le (by unfold Instance.wordBound; nlinarith)
    · have hmag := instH.natAbs_cost_le_maxMag u v
      have henc := Signed.encode_le_two_mul_add_one hmag
      exact hwb.of_le (by unfold Instance.wordBound; nlinarith)

private theorem computableInPolyTime_isCoprimeSmall :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => isCoprimeSmall p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encBool := by
  unfold isCoprimeSmall
  fun_prop

private theorem computableInPolyTime_fareyPairs :
    ComputableInPolyTime fareyPairs encUnary (encList (encPair encUnary encUnary)) := by
  have hcop := computableInPolyTime_isCoprimeSmall
  have hinner : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range (p.2 + 1)).filter fun a =>
          decide (1 ≤ a) && isCoprimeSmall p.1 a p.2).map fun a => (a, p.2))
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
    fun_prop
  unfold fareyPairs
  fun_prop

private theorem computableInPolyTime_rawlsianWeightEntry :
    ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => rawlsianWeightEntry p.1 p.2.1 p.2.2)
      (encPair encRawMRMInstance (encPair encUnary encUnary)) encNat := by
  let encIn := encPair encRawMRMInstance (encPair encUnary encUnary)
  have hfp := computableInPolyTime_fareyPairs
  have hwf := computableInPolyTime_isWellFormedBool
  have hkU : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.1.numRounds)
      encIn encUnary := by dsimp only [encIn]; fun_prop
  have hbad : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        !p.1.isWellFormedBool || decide (p.1.agents.length = 0) || decide (p.1.numRounds = 0))
      encIn encBool := by dsimp only [encIn]; fun_prop
  have hgeU : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => decide (p.1.agents.length * p.1.numRounds ≤ p.2.1))
      encIn encBool := by dsimp only [encIn]; fun_prop
  have hiU : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.1 / p.1.numRounds)
      encIn encUnary := by dsimp only [encIn]; fun_prop
  have hrU : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.1 % p.1.numRounds)
      encIn encUnary := by dsimp only [encIn]; fun_prop
  have hag : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0))
      encIn (encPair (encList encUnary) encUnary) :=
    listGetDWithInput (by dsimp only [encIn]; fun_prop) hiU ([], 0)
  have hnotMem : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        !decide (p.2.1 % p.1.numRounds ∈ (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).1))
      encIn encBool :=
    bool_not.comp (decide_mem hag.fst' hrU)
  have hF : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => fareyPairs p.1.numRounds)
      encIn (encList (encPair encUnary encUnary)) := hfp.comp hkU
  have hFlen : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => (fareyPairs p.1.numRounds).length)
      encIn encUnary :=
    (by fun_prop : ComputableInPolyTime (List.length : List (ℕ × ℕ) → ℕ)
      (encList (encPair encUnary encUnary)) encUnary).comp hF
  have hnkB : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => p.1.agents.length * p.1.numRounds)
      encIn encNat := unary_to_binary.comp (by dsimp only [encIn]; fun_prop)
  have hD : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        (p.1.agents.length * p.1.numRounds) ^ (fareyPairs p.1.numRounds).length)
      encIn encNat := binary_pow' hnkB hFlen
  have hvlt : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) => decide (p.2.2 < p.1.numResources * p.1.numRounds))
      encIn encBool := by dsimp only [encIn]; fun_prop
  have ht1Cond : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        decide (p.2.1 % p.1.numRounds = p.2.2 % p.1.numRounds) &&
        decide ((p.2.1 / p.1.numRounds, p.2.2 / p.1.numRounds) ∈ p.1.edges))
      encIn encBool := by
    have hjU : ComputableInPolyTime (fun p : RawMRMInstance × (ℕ × ℕ) => p.2.2 / p.1.numRounds)
        encIn encUnary := by dsimp only [encIn]; fun_prop
    have h1 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide (p.2.1 % p.1.numRounds = p.2.2 % p.1.numRounds))
        encIn encBool := by dsimp only [encIn]; fun_prop
    have h2 : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          decide ((p.2.1 / p.1.numRounds, p.2.2 / p.1.numRounds) ∈ p.1.edges))
        encIn encBool := decide_mem (by dsimp only [encIn]; fun_prop) (hiU.prod hjU)
    dsimp only [encIn]; fun_prop
  have ht1 : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        if decide (p.2.1 % p.1.numRounds = p.2.2 % p.1.numRounds) &&
            decide ((p.2.1 / p.1.numRounds, p.2.2 / p.1.numRounds) ∈ p.1.edges)
        then (p.1.agents.length * p.1.numRounds) ^ (fareyPairs p.1.numRounds).length else 0)
      encIn encNat := ite' ht1Cond hD (const 0)
  have hpU : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        (p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds)
      encIn encUnary := by dsimp only [encIn]; fun_prop
  have hrk : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        ((fareyPairs p.1.numRounds).filter fun q =>
          decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds * q.2 ≤
            q.1 * (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).2)).length)
      encIn encUnary := by
    have hρU := hag.snd'
    have hfilt : ComputableInPolyTime
        (fun p : RawMRMInstance × (ℕ × ℕ) =>
          (fareyPairs p.1.numRounds).filter fun q =>
            decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds * q.2 ≤
              q.1 * (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).2))
        encIn (encList (encPair encUnary encUnary)) :=
      filterWithInput hF (by
        have h1 : ComputableInPolyTime
            (fun r : (RawMRMInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
              (r.1.2.2 - r.1.1.numResources * r.1.1.numRounds) % r.1.1.numRounds * r.2.2)
            (encPair encIn (encPair encUnary encUnary)) encUnary :=
          unary_mul.comp ((hpU.comp (fst encIn _)).prod ((snd encIn _).snd'))
        have h2 : ComputableInPolyTime
            (fun r : (RawMRMInstance × (ℕ × ℕ)) × (ℕ × ℕ) =>
              r.2.1 * (r.1.1.agents.getD (r.1.2.1 / r.1.1.numRounds) ([], 0)).2)
            (encPair encIn (encPair encUnary encUnary)) encUnary :=
          unary_mul.comp (((snd encIn _).fst').prod (hρU.comp (fst encIn _)))
        exact unary_le.comp (h1.prod h2))
    exact (by fun_prop : ComputableInPolyTime (List.length : List (ℕ × ℕ) → ℕ)
      (encList (encPair encUnary encUnary)) encUnary).comp hfilt
  have ht2Val : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        (p.1.agents.length * p.1.numRounds) ^ (fareyPairs p.1.numRounds).length -
        (p.1.agents.length * p.1.numRounds) ^
          ((fareyPairs p.1.numRounds).filter fun q =>
            decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds * q.2 ≤
              q.1 * (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).2)).length)
      encIn encNat := binary_sub' hD (binary_pow' hnkB hrk)
  have ht3Val : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        (p.1.numRounds + 1) *
          (p.1.agents.length * p.1.numRounds) ^ (fareyPairs p.1.numRounds).length)
      encIn encNat :=
    binary_mul.comp ((unary_to_binary.comp (by dsimp only [encIn]; fun_prop)).prod hD)
  have hvalidCnt : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        RawMRMInstance.validRoundCount p.1.numRounds
          (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).1)
      encIn encUnary := by
    have hvc : ComputableInPolyTime
        (fun q : ℕ × List ℕ => RawMRMInstance.validRoundCount q.1 q.2)
        (encPair encUnary (encList encUnary)) encUnary := by
      unfold RawMRMInstance.validRoundCount; fun_prop
    exact hvc.comp (hkU.prod hag.fst')
  have hpLtRho : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds <
          (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).2))
      encIn encBool := unary_lt.comp (hpU.prod hag.snd')
  have hpLtCard : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        decide ((p.2.2 - p.1.numResources * p.1.numRounds) % p.1.numRounds <
          RawMRMInstance.validRoundCount p.1.numRounds
            (p.1.agents.getD (p.2.1 / p.1.numRounds) ([], 0)).1))
      encIn encBool := unary_lt.comp (hpU.prod hvalidCnt)
  have hiEq : ComputableInPolyTime
      (fun p : RawMRMInstance × (ℕ × ℕ) =>
        decide (p.2.1 / p.1.numRounds =
          (p.2.2 - p.1.numResources * p.1.numRounds) / p.1.numRounds))
      encIn encBool := by dsimp only [encIn]; fun_prop
  have ht23 := ite' hiEq (ite' hpLtRho ht2Val (ite' hpLtCard ht3Val (const 0))) (const 0)
  have hbranch := ite' hvlt ht1 ht23
  have hfull := ite' hbad (const 0) (ite' hgeU (const 0) (ite' hnotMem (const 0) hbranch))
  simpa only [rawlsianWeightEntry] using hfull

private theorem computableInPolyTime_encodeNegNat :
    ComputableInPolyTime encodeNegNat encNat encNat := by
  have h0 : ComputableInPolyTime (fun w : ℕ => decide (w = 0)) encNat encBool :=
    decide_eq' id' (const 0)
  have h2 : ComputableInPolyTime (fun w : ℕ => 2 * w + 1) encNat encNat :=
    binary_add.comp ((binary_mul.comp ((const 2).prod id')).prod (const 1))
  unfold encodeNegNat
  exact ite' h0 (const 0) h2

private theorem computableInPolyTime_rawlsianEncodedEntry :
    ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × ℕ => rawlsianEncodedEntry q.1.1 q.1.2 q.2)
      (encPair (encPair encRawMRMInstance encUnary) encUnary) encNat := by
  have hreassoc : ComputableInPolyTime
      (fun q : (RawMRMInstance × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)))
      (encPair (encPair encRawMRMInstance encUnary) encUnary)
      (encPair encRawMRMInstance (encPair encUnary encUnary)) :=
    ((fst encRawMRMInstance encUnary).comp (fst _ _)).prod
      (((snd encRawMRMInstance encUnary).comp (fst _ _)).prod (snd _ _))
  have hcomp :=
    (computableInPolyTime_encodeNegNat.comp computableInPolyTime_rawlsianWeightEntry).comp hreassoc
  have heq : (fun q : (RawMRMInstance × ℕ) × ℕ => rawlsianEncodedEntry q.1.1 q.1.2 q.2) =
      (encodeNegNat ∘ fun p : RawMRMInstance × (ℕ × ℕ) =>
        rawlsianWeightEntry p.1 p.2.1 p.2.2) ∘
      fun q : (RawMRMInstance × ℕ) × ℕ => (q.1.1, (q.1.2, q.2)) := by
    funext q; simp only [Function.comp_apply, rawlsianEncodedEntry]
  rw [heq]
  exact hcomp

private theorem computableInPolyTime_rawlsianHungarianRow :
    ComputableInPolyTime (fun p : RawMRMInstance × ℕ => rawlsianHungarianRow p.1 p.2)
      (encPair encRawMRMInstance encUnary) (encList encNat) := by
  have hside : ComputableInPolyTime mrmSideLen encRawMRMInstance encUnary := by
    unfold mrmSideLen; fun_prop
  exact mapWithInput (range.comp (hside.comp (fst encRawMRMInstance encUnary)))
    computableInPolyTime_rawlsianEncodedEntry

private theorem computableInPolyTime_rawlsianHungarianEncode :
    ComputableInPolyTime rawlsianHungarianEncode encRawMRMInstance (encList encNat) := by
  have hside : ComputableInPolyTime mrmSideLen encRawMRMInstance encUnary := by
    unfold mrmSideLen; fun_prop
  have hrow := computableInPolyTime_rawlsianHungarianRow
  have hhead : ComputableInPolyTime mrmSideLen encRawMRMInstance encNat :=
    unary_to_binary.comp hside
  have hflat : ComputableInPolyTime
      (fun x : RawMRMInstance =>
        (List.range (mrmSideLen x)).flatMap (rawlsianHungarianRow x))
      encRawMRMInstance (encList encNat) :=
    flatMapWithInput (range.comp hside) hrow
  unfold rawlsianHungarianEncode
  fun_prop

private theorem computableInPolyTime_rawlsianWidth :
    ComputableInPolyTime rawlsianWidth encRawMRMInstance encUnary := by
  unfold rawlsianWidth mrmSideLen
  fun_prop

/-- **Theorem `thm:rawlsian` (multi-tape Turing-machine polynomial time, `main.tex:1260-1269`)**:
`rawlsianOptimalAssignment` is computable in multi-tape Turing-machine polynomial time
(`Turing.MultiTapeTM.ComputableInPolyTime`) via CslibFrontier's Word-RAM Hungarian program and
polynomial-time Word-RAM simulation. -/
theorem computableInPolyTime_rawlsianOptimalAssignment :
    ComputableInPolyTime rawlsianOptimalAssignment encRawMRMInstance (encList encNat) := by
  have hcomp : assignmentProgram.ComputesListInTime
      (fun _ x => (rawlsianHungarianInst x).encode)
      (fun x _ => hungarianTime (mrmSideLen x))
      (fun x w => Fits w (rawlsianHungarianInst x).wordBound)
      rawlsianOptimalAssignment :=
    fun x w hw _ => executesList_assignment (rawlsianHungarianInst x) hw
  have htimeU : ComputableInPolyTime (fun x => hungarianTime (mrmSideLen x))
      encRawMRMInstance encUnary := by
    unfold hungarianTime mrmSideLen
    fun_prop
  have hlenU : ComputableInPolyTime (fun x => (rawlsianOptimalAssignment x).length)
      encRawMRMInstance encUnary := by
    have heq : (fun x => (rawlsianOptimalAssignment x).length) = mrmSideLen := by
      funext x; simp [rawlsianOptimalAssignment, rawlsianHungarianInst]
    rw [heq]; unfold mrmSideLen; fun_prop
  have henc : ComputableInPolyTime (fun x => (rawlsianHungarianInst x).encode)
      encRawMRMInstance (encList encNat) := by
    have heq : (fun x => (rawlsianHungarianInst x).encode) = rawlsianHungarianEncode :=
      funext fun x => (rawlsianHungarianEncode_eq x).symm
    rw [heq]
    exact computableInPolyTime_rawlsianHungarianEncode
  exact hcomp.turingComputableInPolyTime_of_width checkedOp_polyTime
    computableInPolyTime_rawlsianWidth
    rawlsianHungarianInst_fits_wordBound
    rawlsianHungarianInst_inputFits
    henc
    htimeU.polyBounded
    hlenU.polyBounded

end Papers.arxiv_2211_17199
