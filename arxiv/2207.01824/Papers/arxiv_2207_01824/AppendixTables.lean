module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "Large $p$-core
   $p'$-partitions and walks on the additive residue graph", arXiv:2207.01824,
   https://arxiv.org/abs/2207.01824. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01824.ExplicitFamily
public import Papers.arxiv_2207_01824.MainResults
public import Papers.arxiv_2207_01824.UpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix Tables 1 and 2: Largest $p$-Core $p'$-Partitions and Sizes for $p \le 43$

This module verifies the computational tables of Appendix A (`\label{appendix}`,
`\label{tab:partitions}`, `\label{tab:sizes}`) of Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824v2`).

## Main declarations

- `Papers.«arxiv-2207.01824».cardOfRowMultNat`, `Papers.«arxiv-2207.01824».cardOfRowMultList`:
  computable natural-number size formulas for `(ofRowMult p m).1` from a row-multiplicity
  function or list.
- `Papers.«arxiv-2207.01824».optimalRowMultList`: the list `[m_1, ..., m_{p-1}]` of row
  multiplicities of the unique largest $p$-core $p'$-partition.
- `Papers.«arxiv-2207.01824».appendix_table_one_small_primes`: verification of Appendix Table 1
  (`\label{tab:partitions}`) for all 13 odd primes $3 \le p \le 43$.
- `Papers.«arxiv-2207.01824».appendix_table_two_small_primes`: verification of Appendix Table 2
  (`\label{tab:sizes}`) for all 13 odd primes $3 \le p \le 43$ (explicit partition sizes from
  Proposition 3.1, largest partition sizes from Theorem 4.8, and upper bounds from
  Proposition 2.6).

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Appendix A, `\label{tab:partitions}`: `optimalRowMultList`, `appendix_table_one_small_primes`.
- Appendix A, `\label{tab:sizes}`: `cardOfRowMultNat`, `cardOfRowMultList`,
  `appendix_table_two_small_primes`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### Computable natural-number size formulas for `ofRowMult p m` -/

/-- Computable natural-number formula for the partition size `(ofRowMult p m).1`. -/
def cardOfRowMultNat (p : ℕ) (m : ℕ → ℕ) : ℕ :=
  let b := beadMultOfRowMult m
  let L := ∑ i ∈ Finset.Ico 1 p, b i
  let S2 := ∑ i ∈ Finset.Ico 1 p, b i ^ 2
  let S1 := ∑ i ∈ Finset.Ico 1 p, i * b i
  (p * S2 + 2 * S1 + L - L ^ 2 - p * L) / 2

/-- For `1 ≤ p`, `(ofRowMult p m).1` equals `cardOfRowMultNat p m`. -/
theorem ofRowMult_fst_eq_cardOfRowMultNat {p : ℕ} (hp : 1 ≤ p) (m : ℕ → ℕ) :
    (ofRowMult p m).1 = cardOfRowMultNat p m := by
  have h2 := two_mul_card_ofBeadMult_int hp (beadMultOfRowMult m)
  rw [← ofRowMult_def] at h2
  set b := beadMultOfRowMult m
  set L := ∑ i ∈ Finset.Ico 1 p, b i
  set S2 := ∑ i ∈ Finset.Ico 1 p, b i ^ 2
  set S1 := ∑ i ∈ Finset.Ico 1 p, i * b i
  have hL_z : ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) = (L : ℤ) := by
    simp only [L, Nat.cast_sum]
  have hS2_z : ∑ i ∈ Finset.Ico 1 p, (b i : ℤ) ^ 2 = (S2 : ℤ) := by
    simp only [S2, Nat.cast_sum, Nat.cast_pow]
  have hS1_z : ∑ i ∈ Finset.Ico 1 p, (i : ℤ) * (b i : ℤ) = (S1 : ℤ) := by
    simp only [S1, Nat.cast_sum, Nat.cast_mul]
  rw [hL_z, hS2_z, hS1_z] at h2
  have hquad : (L : ℤ) * (1 - (L : ℤ) - (p : ℤ)) = (L : ℤ) - (L : ℤ) ^ 2 - (p : ℤ) * (L : ℤ) := by
    ring
  rw [hquad] at h2
  have hnonneg : (0 : ℤ) ≤ 2 * ((ofRowMult p m).1 : ℤ) := by positivity
  have hle_z : (L : ℤ) ^ 2 + (p : ℤ) * (L : ℤ) ≤
      (p : ℤ) * (S2 : ℤ) + 2 * (S1 : ℤ) + (L : ℤ) := by linarith
  have hle_nat : L ^ 2 + p * L ≤ p * S2 + 2 * S1 + L := by exact_mod_cast hle_z
  have h2_nat : 2 * (ofRowMult p m).1 = p * S2 + 2 * S1 + L - L ^ 2 - p * L := by
    zify [show L ^ 2 ≤ p * S2 + 2 * S1 + L by omega,
      show p * L ≤ p * S2 + 2 * S1 + L - L ^ 2 by omega]
    linarith
  change (ofRowMult p m).1 = (p * S2 + 2 * S1 + L - L ^ 2 - p * L) / 2
  omega

/-- Prefix-sum helper computing `[acc + m_1, acc + m_1 + m_2, ...]` from a list of row
multiplicities. -/
def beadMultListAux (acc : ℕ) : List ℕ → List ℕ
  | [] => []
  | m :: ms => (acc + m) :: beadMultListAux (acc + m) ms

/-- Linear-time size formula from the materialized list `[m_1, ..., m_{p-1}]` of row
multiplicities. -/
def cardOfRowMultList (p : ℕ) (ms : List ℕ) : ℕ :=
  let bs := beadMultListAux 0 ms
  let L := bs.sum
  let S2 := (bs.map fun x ↦ x ^ 2).sum
  let S1 := ((List.range' 1 bs.length).zipWith (· * ·) bs).sum
  (p * S2 + 2 * S1 + L - L ^ 2 - p * L) / 2

private theorem beadMultListAux_eq_range' (m : ℕ → ℕ) :
    ∀ (n s : ℕ), 1 ≤ s →
      beadMultListAux (beadMultOfRowMult m (s - 1)) ((List.range' s n).map m) =
        (List.range' s n).map (beadMultOfRowMult m)
  | 0, _, _ => by simp [beadMultListAux]
  | n + 1, s, hs => by
    simp only [List.range'_succ, List.map_cons, beadMultListAux]
    have hstep : beadMultOfRowMult m (s - 1) + m s = beadMultOfRowMult m s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      have hsub : 1 + k - 1 = k := by omega
      have hsucc : 1 + k = k + 1 := by omega
      rw [hsub, hsucc]
      exact (beadMultOfRowMult_succ m k).symm
    rw [hstep]
    congr 1
    simpa only [Nat.add_sub_cancel] using beadMultListAux_eq_range' m n (s + 1) (by omega)

private theorem sum_range'_map_eq_Ico_aux (f : ℕ → ℕ) :
    ∀ (n s : ℕ), ((List.range' s n).map f).sum = ∑ i ∈ Finset.Ico s (s + n), f i
  | 0, s => by simp
  | n + 1, s => by
    rw [List.range'_succ, List.map_cons, List.sum_cons,
      Finset.sum_eq_sum_Ico_succ_bot (by omega), sum_range'_map_eq_Ico_aux f n (s + 1),
      show s + 1 + n = s + (n + 1) by omega]

private theorem sum_range'_map_eq_Ico (f : ℕ → ℕ) {p : ℕ} (hp : 1 ≤ p) :
    ((List.range' 1 (p - 1)).map f).sum = ∑ i ∈ Finset.Ico 1 p, f i := by
  simpa [Nat.add_sub_cancel' hp] using sum_range'_map_eq_Ico_aux f (p - 1) 1

private theorem zipWith_mul_range'_map_aux (f : ℕ → ℕ) :
    ∀ (n s c : ℕ),
      ((List.range' c n).zipWith (· * ·) ((List.range' s n).map f)).sum =
        ((List.range' s n).map fun i ↦ (c + (i - s)) * f i).sum
  | 0, _, _ => by simp
  | n + 1, s, c => by
    simp only [List.range'_succ, List.zipWith_cons_cons, List.map_cons, List.sum_cons,
      Nat.sub_self, Nat.add_zero]
    congr 1
    rw [zipWith_mul_range'_map_aux f n (s + 1) (c + 1)]
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
    congr 1; omega

/-- For `1 ≤ p`, `cardOfRowMultNat p m` equals
`cardOfRowMultList p ((List.range' 1 (p - 1)).map m)`. -/
theorem cardOfRowMultNat_eq_cardOfRowMultList {p : ℕ} (hp : 1 ≤ p) (m : ℕ → ℕ) :
    cardOfRowMultNat p m = cardOfRowMultList p ((List.range' 1 (p - 1)).map m) := by
  have hbs : beadMultListAux 0 ((List.range' 1 (p - 1)).map m) =
      (List.range' 1 (p - 1)).map (beadMultOfRowMult m) := by
    have h0 : beadMultOfRowMult m 0 = 0 := by simp [beadMultOfRowMult_def]
    simpa only [Nat.sub_self, h0] using beadMultListAux_eq_range' m (p - 1) 1 le_rfl
  simp only [cardOfRowMultNat, cardOfRowMultList, hbs, List.map_map, Function.comp_def]
  have hL : ((List.range' 1 (p - 1)).map (beadMultOfRowMult m)).sum =
      ∑ i ∈ Finset.Ico 1 p, beadMultOfRowMult m i :=
    sum_range'_map_eq_Ico (beadMultOfRowMult m) hp
  have hS2 : ((List.range' 1 (p - 1)).map (fun i ↦ beadMultOfRowMult m i ^ 2)).sum =
      ∑ i ∈ Finset.Ico 1 p, beadMultOfRowMult m i ^ 2 :=
    sum_range'_map_eq_Ico (fun i ↦ beadMultOfRowMult m i ^ 2) hp
  have hS1 : ((List.range' 1 ((List.range' 1 (p - 1)).map (beadMultOfRowMult m)).length).zipWith
        (· * ·) ((List.range' 1 (p - 1)).map (beadMultOfRowMult m))).sum =
      ∑ i ∈ Finset.Ico 1 p, i * beadMultOfRowMult m i := by
    rw [List.length_map, List.length_range', zipWith_mul_range'_map_aux]
    have hcongr : (List.range' 1 (p - 1)).map (fun i ↦ (1 + (i - 1)) * beadMultOfRowMult m i) =
        (List.range' 1 (p - 1)).map (fun i ↦ i * beadMultOfRowMult m i) := by
      refine List.map_congr_left fun i hi ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
      congr 1; omega
    rw [hcongr]
    exact sum_range'_map_eq_Ico (fun i ↦ i * beadMultOfRowMult m i) hp
  rw [hL, hS2, hS1]

/-- The tuple `(m_1, ..., m_{p-1})` of row multiplicities of the unique largest $p$-core
$p'$-partition for an odd prime `p`. -/
def optimalRowMultList (p : ℕ) (hp : Nat.Prime p) : List ℕ :=
  (List.range' 1 (p - 1)).map (optimalRowMult p hp)

/-- `optimalRowMultList p hp` coincides with `(List.range' 1 (p - 1)).map (rowMult p μ.2)` where
`μ = largestPCorePPrime p hp hp_odd`. -/
theorem optimalRowMultList_eq_rowMult {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    (List.range' 1 (p - 1)).map (rowMult p (largestPCorePPrime p hp hp_odd).2) =
      optimalRowMultList p hp := by
  refine List.map_congr_left fun i hi ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
  rw [largestPCorePPrime_def, rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]

/-- Reconstruct the full `(p - 1)`-tuple of optimal row multiplicities from its first half
`[m_1, ..., m_{(p-1)/2}]` via Corollary 4.9 symmetry. -/
def mirrorOptimalHalf (half : List ℕ) : List ℕ :=
  half ++ (half.tail.reverse ++ [half.headD 0 - 1])

private theorem range'_succ_right' (n s : ℕ) :
    List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, ih (s + 1), List.range'_succ, List.cons_append]
    congr 3; omega

private theorem map_range'_reverse_symm {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (n : ℕ) (hn : n + 1 ≤ p - 2) :
    ((List.range' 2 n).map (optimalRowMult p hp)).reverse =
      (List.range' (p - 1 - n) n).map (optimalRowMult p hp) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range'_succ_right', List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append, ih (by omega)]
    have hsplit : List.range' (p - 1 - (n + 1)) (n + 1) =
        (p - 1 - (n + 1)) :: List.range' (p - 1 - n) n := by
      rw [List.range'_succ, show p - 1 - (n + 1) + 1 = p - 1 - n by omega]
    rw [hsplit, List.map_cons]
    congr 1
    have hsym :=
      rowMult_largestPCorePPrime_symm hp hp_odd (i := 2 + n) (by omega) (by omega)
    have hlhs : rowMult p (largestPCorePPrime p hp hp_odd).2 (2 + n) =
        optimalRowMult p hp (2 + n) := by
      rw [largestPCorePPrime_def,
        rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    have hrhs : rowMult p (largestPCorePPrime p hp hp_odd).2 (p - (2 + n)) =
        optimalRowMult p hp (p - (2 + n)) := by
      rw [largestPCorePPrime_def,
        rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    rw [hlhs, hrhs] at hsym
    have hidx : p - (2 + n) = p - 1 - (n + 1) := by omega
    rw [← hidx, hsym]

/-- By Corollary 4.9, `optimalRowMultList p hp` is determined by its first `(p - 1) / 2`
entries via `mirrorOptimalHalf`. -/
theorem optimalRowMultList_eq_mirror {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    optimalRowMultList p hp =
      mirrorOptimalHalf ((List.range' 1 ((p - 1) / 2)).map (optimalRowMult p hp)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨h, hp_eq⟩ := hp.odd_of_ne_two hp_odd
  have hh1 : 1 ≤ h := by omega
  have hhalf_eq : (p - 1) / 2 = h := by omega
  have hp1_eq : p - 1 = h + h := by omega
  simp only [optimalRowMultList, mirrorOptimalHalf, hhalf_eq]
  rw [hp1_eq, ← List.range'_append, List.map_append]
  simp only [one_mul]
  congr 1
  have hsplit1 : List.range' 1 h = 1 :: List.range' 2 (h - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh1
    rw [show 1 + k = k + 1 by omega, List.range'_succ]
    simp
  have hsplit2 : List.range' (1 + h) h = List.range' (1 + h) (h - 1) ++ [2 * h] := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh1
    rw [show 1 + k - 1 = k by omega, show 1 + (1 + k) = (1 + k) + 1 by omega,
      show 1 + k = k + 1 by omega, range'_succ_right']
    congr 2; omega
  rw [hsplit1, hsplit2, List.map_cons, List.tail_cons, List.headD_cons,
    List.map_append, List.map_singleton]
  congr 1
  · have hsym := map_range'_reverse_symm hp hp_odd (h - 1) (by omega)
    have hidx : p - 1 - (h - 1) = 1 + h := by omega
    rw [hidx] at hsym
    exact hsym.symm
  · have h1 := rowMult_largestPCorePPrime_one_eq_succ hp hp_odd
    have hlhs : rowMult p (largestPCorePPrime p hp hp_odd).2 1 = optimalRowMult p hp 1 := by
      rw [largestPCorePPrime_def,
        rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    have hrhs : rowMult p (largestPCorePPrime p hp hp_odd).2 (p - 1) =
        optimalRowMult p hp (p - 1) := by
      rw [largestPCorePPrime_def,
        rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    rw [hlhs, hrhs] at h1
    have hlast : 2 * h = p - 1 := by omega
    rw [hlast, h1, Nat.add_sub_cancel]

/-! ### Half-tuple evaluations for odd primes $3 \le p \le 43$ -/

private def allNatRange (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | len + 1, f => f lo && allNatRange (lo + 1) len f

private theorem allNatRange_eq_true_iff (lo len : ℕ) (f : ℕ → Bool) :
    allNatRange lo len f = true ↔ ∀ k, lo ≤ k → k < lo + len → f k = true := by
  induction len generalizing lo with
  | zero =>
    simp only [allNatRange, true_iff]
    intro k hk1 hk2
    omega
  | succ len ih =>
    simp only [allNatRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hr⟩ k hk1 hk2
      rcases eq_or_lt_of_le hk1 with rfl | hlt
      · exact h0
      · exact hr k hlt (by omega)
    · intro hall
      exact ⟨hall lo le_rfl (by omega), fun k hk1 hk2 ↦ hall k (by omega) (by omega)⟩

private def isClosedSegmentFast (p i x y : ℕ) : Bool :=
  decide (x < p) && decide (y < p) &&
    decide ((p - 1 + x * i + y * (i + 1)) % p = p - 1) &&
    allNatRange 1 x (fun t ↦ decide ((p - 1 + t * i) % p ≠ 0)) &&
    allNatRange 1 y (fun u ↦ decide ((p - 1 + x * i + u * (i + 1)) % p ≠ 0))

private def segmentOfFast {p i x y : ℕ} (hp : 1 ≤ p)
    (h : isClosedSegmentFast p i x y = true) : RecurrentSegment p i :=
  have h' : (((x < p ∧ y < p) ∧ (p - 1 + x * i + y * (i + 1)) % p = p - 1) ∧
      ∀ k, 1 ≤ k → k < 1 + x → (p - 1 + k * i) % p ≠ 0) ∧
      ∀ k, 1 ≤ k → k < 1 + y → (p - 1 + x * i + k * (i + 1)) % p ≠ 0 := by
    simpa only [isClosedSegmentFast, Bool.and_eq_true, decide_eq_true_eq,
      allNatRange_eq_true_iff] using h
  { fstSteps := x
    sndSteps := y
    fstSteps_lt := h'.1.1.1.1
    sndSteps_lt := h'.1.1.1.2
    closed_eq := by
      have hp_nz : NeZero p := ⟨by omega⟩
      have hcast : ((p - 1 + x * i + y * (i + 1) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr
          (by rw [Nat.mod_eq_of_lt (by omega : p - 1 < p)]; exact h'.1.1.2)
      push_cast at hcast
      rw [zmod_natCast_sub_one hp] at hcast
      simpa only [Nat.cast_add, Nat.cast_one] using hcast
    fst_avoids_zero := fun t ht hz ↦ by
      obtain ⟨ht1, htx⟩ := Finset.mem_Icc.mp ht
      have hcast : ((p - 1 + t * i : ℕ) : ZMod p) = 0 := by
        push_cast; rw [zmod_natCast_sub_one hp]; exact hz
      have hdvd : p ∣ p - 1 + t * i := (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact h'.1.2 t ht1 (by omega) (Nat.mod_eq_zero_of_dvd hdvd)
    snd_avoids_zero := fun u hu hz ↦ by
      obtain ⟨hu1, huy⟩ := Finset.mem_Icc.mp hu
      have hcast : ((p - 1 + x * i + u * (i + 1) : ℕ) : ZMod p) = 0 := by
        push_cast; rw [zmod_natCast_sub_one hp]
        simpa only [Nat.cast_add, Nat.cast_one] using hz
      have hdvd : p ∣ p - 1 + x * i + u * (i + 1) := (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact h'.2 u hu1 (by omega) (Nat.mod_eq_zero_of_dvd hdvd) }

private theorem isClosedSegmentFast_of_segment {p i : ℕ} (hp : 1 ≤ p)
    (s : RecurrentSegment p i) :
    isClosedSegmentFast p i s.fstSteps s.sndSteps = true := by
  have hp_nz : NeZero p := ⟨by omega⟩
  simp only [isClosedSegmentFast, Bool.and_eq_true, decide_eq_true_eq, allNatRange_eq_true_iff]
  refine ⟨⟨⟨⟨s.fstSteps_lt, s.sndSteps_lt⟩, ?_⟩, fun t ht1 ht2 ↦ ?_⟩, fun u hu1 hu2 ↦ ?_⟩
  · have hcast : ((p - 1 + s.fstSteps * i + s.sndSteps * (i + 1) : ℕ) : ZMod p) =
        ((p - 1 : ℕ) : ZMod p) := by
      push_cast
      rw [zmod_natCast_sub_one hp]
      simpa only [Nat.cast_add, Nat.cast_one] using s.closed_eq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : p - 1 < p)] at hval
    exact hval
  · intro hmod
    apply s.fst_avoids_zero t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)
    have hdvd : p ∣ p - 1 + t * i := Nat.dvd_of_mod_eq_zero hmod
    have hz : ((p - 1 + t * i : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    rw [zmod_natCast_sub_one hp] at hz
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hz
  · intro hmod
    apply s.snd_avoids_zero u (Finset.mem_Icc.mpr ⟨hu1, by omega⟩)
    have hdvd : p ∣ p - 1 + s.fstSteps * i + u * (i + 1) := Nat.dvd_of_mod_eq_zero hmod
    have hz : ((p - 1 + s.fstSteps * i + u * (i + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    rw [zmod_natCast_sub_one hp] at hz
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hz

private def fastOptimalSegmentCheck (p i x y : ℕ) : Bool :=
  isClosedSegmentFast p i x y &&
    allNatRange (x + y + 1) (2 * p - 1 - (x + y + 1)) fun s ↦
      let x' := (s * (i + 1)) % p
      if decide (x' ≤ s) && decide (s - x' < p) then !isClosedSegmentFast p i x' (s - x')
      else true

private theorem optimalSegment_eq_of_fastCheck {p i x y : ℕ} (hp : Nat.Prime p)
    (hfast : fastOptimalSegmentCheck p i x y = true) :
    (optimalSegment p i hp.pos).fstSteps = x ∧ (optimalSegment p i hp.pos).sndSteps = y := by
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  simp only [fastOptimalSegmentCheck, Bool.and_eq_true, allNatRange_eq_true_iff] at hfast
  let s₀ : RecurrentSegment p i := segmentOfFast hp.pos hfast.1
  have hs₀_fst : s₀.fstSteps = x := rfl
  have hs₀_snd : s₀.sndSteps = y := rfl
  have hs₀_len : s₀.length = x + y := rfl
  let s₁ := optimalSegment p i hp.pos
  have hle : s₁.length ≤ x + y := by
    by_contra hlt
    have hgt : x + y + 1 ≤ s₁.length := by omega
    have hlt_2p : s₁.length < 2 * p - 1 := by
      have := s₁.fstSteps_lt; have := s₁.sndSteps_lt
      rw [RecurrentSegment.length_def]; omega
    have hfor := hfast.2 s₁.length hgt (by omega)
    have hfst_mod : s₁.fstSteps = (s₁.length * (i + 1)) % p := by
      have hcl := s₁.closed_eq
      have hcast : (s₁.fstSteps : ZMod p) = ((s₁.length * (i + 1) : ℕ) : ZMod p) := by
        rw [RecurrentSegment.length_def]
        have hsub : (s₁.fstSteps : ZMod p) =
            (s₁.fstSteps : ZMod p) +
              ((-1 : ZMod p) + (s₁.fstSteps : ZMod p) * (i : ZMod p) +
                (s₁.sndSteps : ZMod p) * ((i + 1 : ℕ) : ZMod p) - (-1 : ZMod p)) := by
          rw [hcl]; ring
        rw [hsub]
        push_cast
        ring
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt s₁.fstSteps_lt, ZMod.val_natCast] at hval
      exact hval
    have hle_len : (s₁.length * (i + 1)) % p ≤ s₁.length := by
      rw [← hfst_mod, RecurrentSegment.length_def]; omega
    have hsnd_lt : s₁.length - (s₁.length * (i + 1)) % p < p := by
      rw [← hfst_mod, RecurrentSegment.length_def]
      have := s₁.sndSteps_lt; omega
    have hsub_eq : s₁.length - s₁.fstSteps = s₁.sndSteps := by
      rw [RecurrentSegment.length_def]; omega
    simp only [decide_eq_true_eq, hle_len, hsnd_lt, and_self, ↓reduceIte, Bool.not_eq_true'] at hfor
    rw [← hfst_mod, hsub_eq] at hfor
    have htrue := isClosedSegmentFast_of_segment hp.pos s₁
    rw [htrue] at hfor
    cases hfor
  have heq : s₁ = s₀ := (eq_optimalSegment_of_length_ge hp hle).symm
  exact ⟨congrArg RecurrentSegment.fstSteps heq, congrArg RecurrentSegment.sndSteps heq⟩

private def halfAux (prevY : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (x, y) :: rest => (prevY + x) :: halfAux y rest

private theorem halfAux_length (prevY : ℕ) (l : List (ℕ × ℕ)) :
    (halfAux prevY l).length = l.length := by
  induction l generalizing prevY with
  | nil => rfl
  | cons a t ih => simp [halfAux, ih]

private theorem halfAux_getElem (prevY : ℕ) (l : List (ℕ × ℕ)) (k : ℕ) (hk : k < l.length) :
    (halfAux prevY l)[k]'(by rw [halfAux_length]; exact hk) =
      (if k = 0 then prevY else (l[k - 1]'(by omega)).2) + l[k].1 := by
  induction l generalizing prevY k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp [halfAux]
    | succ k' =>
      simp only [halfAux, List.getElem_cons_succ, Nat.add_sub_cancel, show k' + 1 ≠ 0 by omega,
        ↓reduceIte]
      rw [ih a.2 k' (by simpa using Nat.lt_of_succ_lt_succ hk)]
      cases k' with
      | zero => simp
      | succ k'' => simp

private theorem map_optimalRowMult_eq_halfAux {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (pairs : List (ℕ × ℕ)) (hlen : pairs.length = (p - 1) / 2 - 1)
    (hcheck : ((List.range' 2 ((p - 1) / 2 - 1)).zip pairs).all
      (fun p_xy ↦ fastOptimalSegmentCheck p p_xy.1 p_xy.2.1 p_xy.2.2) = true) :
    (List.range' 1 ((p - 1) / 2)).map (optimalRowMult p hp) = (p - 1) :: halfAux 0 pairs := by
  have hseg : ∀ (k : ℕ) (hk : k < pairs.length),
      (optimalSegment p (2 + k) hp.pos).fstSteps = pairs[k].1 ∧
      (optimalSegment p (2 + k) hp.pos).sndSteps = pairs[k].2 := by
    intro k hk
    rw [List.all_eq_true] at hcheck
    have hmem : (2 + k, pairs[k]) ∈ (List.range' 2 ((p - 1) / 2 - 1)).zip pairs := by
      rw [List.mem_iff_getElem]
      refine ⟨k, ?_, ?_⟩
      · rw [List.length_zip, List.length_range', hlen, min_self]; omega
      · rw [List.getElem_zip, List.getElem_range']; simp
    exact optimalSegment_eq_of_fastCheck hp (hcheck _ hmem)
  refine List.ext_getElem ?_ fun idx h1 h2 ↦ ?_
  · simp [List.length_map, List.length_range', halfAux_length, hlen]
    omega
  · cases idx with
    | zero =>
      simp only [List.getElem_map, List.getElem_range', mul_zero, add_zero, List.getElem_cons_zero]
      rw [optimalRowMult_def, rowMultOfSegments_def]
      simp
    | succ k =>
      have hk : k < pairs.length := by
        simp only [List.length_cons, halfAux_length] at h2; omega
      simp only [List.getElem_map, List.getElem_range', List.getElem_cons_succ]
      rw [halfAux_getElem 0 pairs k hk]
      have hidx_eq : 1 + 1 * (k + 1) = 2 + k := by omega
      rw [hidx_eq]
      have hmem_mid : 2 + k ∈ Finset.Icc 2 (p - 2) := by
        simp only [Finset.mem_Icc]; omega
      rw [optimalRowMult_def, rowMultOfSegments_def]
      simp only [show 2 + k ≠ 1 by omega, ↓reduceIte, hmem_mid, ↓reduceDIte]
      have hfst := (hseg k hk).1
      by_cases hk0 : k = 0
      · subst hk0
        have hnot_mem : 2 + 0 - 1 ∉ Finset.Icc 2 (p - 2) := by simp [Finset.mem_Icc]
        simp only [hnot_mem, ↓reduceDIte, ↓reduceIte, zero_add]
        exact hfst
      · have hprev_mem : 2 + k - 1 ∈ Finset.Icc 2 (p - 2) := by
          simp only [Finset.mem_Icc]; omega
        have hprev_eq : 2 + k - 1 = 2 + (k - 1) := by omega
        have hsnd : (optimalSegment p (2 + k - 1) hp.pos).sndSteps = pairs[k - 1].2 :=
          (congrArg (fun j ↦ (optimalSegment p j hp.pos).sndSteps) hprev_eq).trans
            (hseg (k - 1) (by omega)).2
        simp only [hprev_mem, ↓reduceDIte, hk0, ↓reduceIte, hsnd, hfst]

private theorem half_3 :
    (List.range' 1 1).map (optimalRowMult 3 (by decide)) = [2] := by
  decide +kernel

private theorem half_5 :
    (List.range' 1 2).map (optimalRowMult 5 (by decide)) = [4, 2] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega) [(2, 2)] rfl (by decide +kernel)

private theorem half_7 :
    (List.range' 1 3).map (optimalRowMult 7 (by decide)) = [6, 2, 5] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega) [(2, 1), (4, 4)] rfl (by decide +kernel)

private theorem half_11 :
    (List.range' 1 5).map (optimalRowMult 11 (by decide)) = [10, 5, 7, 6, 8] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(5, 4), (3, 6), (0, 0), (8, 8)] rfl (by decide +kernel)

private theorem half_13 :
    (List.range' 1 6).map (optimalRowMult 13 (by decide)) = [12, 5, 7, 10, 8, 11] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(5, 1), (6, 2), (8, 4), (4, 1), (10, 10)] rfl (by decide +kernel)

private theorem half_17 :
    (List.range' 1 8).map (optimalRowMult 17 (by decide)) =
      [16, 8, 9, 12, 15, 14, 8, 14] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(8, 6), (3, 2), (10, 9), (6, 12), (2, 8), (0, 0), (14, 14)] rfl (by decide +kernel)

private theorem half_19 :
    (List.range' 1 9).map (optimalRowMult 19 (by decide)) =
      [18, 8, 13, 14, 12, 14, 16, 10, 17] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(8, 1), (12, 10), (4, 12), (0, 0), (14, 7), (9, 4), (6, 1), (16, 16)]
    rfl (by decide +kernel)

private theorem half_23 :
    (List.range' 1 11).map (optimalRowMult 23 (by decide)) =
      [22, 11, 15, 16, 19, 17, 18, 18, 14, 15, 20] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(11, 8), (7, 12), (4, 6), (13, 16), (1, 9), (9, 18), (0, 0), (14, 15), (0, 0), (20, 20)]
    rfl (by decide +kernel)

private theorem half_29 :
    (List.range' 1 14).map (optimalRowMult 29 (by decide)) =
      [28, 14, 17, 23, 23, 20, 22, 23, 26, 26, 20, 22, 17, 26] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(14, 10), (7, 2), (21, 18), (5, 20), (0, 0), (22, 17), (6, 14),
      (12, 24), (2, 14), (6, 9), (13, 17), (0, 0), (26, 26)]
    rfl (by decide +kernel)

private theorem half_31 :
    (List.range' 1 15).map (optimalRowMult 31 (by decide)) =
      [30, 14, 21, 20, 23, 26, 29, 27, 18, 26, 27, 23, 24, 19, 29] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(14, 1), (20, 16), (4, 3), (20, 4), (22, 21), (8, 24), (3, 18),
      (0, 0), (26, 13), (14, 13), (10, 17), (7, 9), (10, 1), (28, 28)]
    rfl (by decide +kernel)

private theorem half_37 :
    (List.range' 1 18).map (optimalRowMult 37 (by decide)) =
      [36, 17, 23, 27, 27, 30, 33, 28, 32, 33, 24, 34, 35, 29, 32, 26, 21, 35] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(17, 1), (22, 2), (25, 17), (10, 4), (26, 20), (13, 21), (7, 2),
      (30, 10), (23, 6), (18, 2), (32, 16), (19, 22), (7, 28), (4, 24),
      (2, 9), (12, 1), (34, 34)]
    rfl (by decide +kernel)

private theorem half_41 :
    (List.range' 1 20).map (optimalRowMult 41 (by decide)) =
      [40, 20, 25, 29, 35, 34, 30, 32, 32, 37, 38, 29, 37, 38, 26, 35, 36, 30, 26, 38] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(20, 14), (11, 2), (27, 3), (32, 28), (6, 30), (0, 0), (32, 8),
      (24, 3), (34, 25), (13, 12), (17, 19), (18, 36), (2, 20), (6, 20),
      (15, 10), (26, 21), (9, 26), (0, 0), (38, 38)]
    rfl (by decide +kernel)

private theorem half_43 :
    (List.range' 1 21).map (optimalRowMult 43 (by decide)) =
      [42, 20, 29, 31, 31, 34, 37, 40, 36, 37, 37, 30, 31, 38, 38, 29, 38, 38, 32, 28, 41] :=
  map_optimalRowMult_eq_halfAux (by decide) (by omega)
    [(20, 1), (28, 22), (9, 10), (21, 4), (30, 5), (32, 15), (25, 16),
      (20, 25), (12, 36), (1, 17), (13, 31), (0, 0), (38, 19), (19, 1),
      (28, 4), (34, 30), (8, 6), (26, 14), (14, 1), (40, 40)]
    rfl (by decide +kernel)

private theorem full_3 : optimalRowMultList 3 (by decide) = [2, 1] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_3]; decide

private theorem full_5 : optimalRowMultList 5 (by decide) = [4, 2, 2, 3] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_5]; decide

private theorem full_7 : optimalRowMultList 7 (by decide) = [6, 2, 5, 5, 2, 5] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_7]; decide

private theorem full_11 :
    optimalRowMultList 11 (by decide) = [10, 5, 7, 6, 8, 8, 6, 7, 5, 9] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_11]; decide

private theorem full_13 :
    optimalRowMultList 13 (by decide) = [12, 5, 7, 10, 8, 11, 11, 8, 10, 7, 5, 11] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_13]; decide

private theorem full_17 :
    optimalRowMultList 17 (by decide) =
      [16, 8, 9, 12, 15, 14, 8, 14, 14, 8, 14, 15, 12, 9, 8, 15] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_17]; decide

private theorem full_19 :
    optimalRowMultList 19 (by decide) =
      [18, 8, 13, 14, 12, 14, 16, 10, 17, 17, 10, 16, 14, 12, 14, 13, 8, 17] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_19]; decide

private theorem full_23 :
    optimalRowMultList 23 (by decide) =
      [22, 11, 15, 16, 19, 17, 18, 18, 14, 15, 20, 20, 15, 14, 18, 18, 17, 19, 16, 15, 11, 21] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_23]; decide

private theorem full_29 :
    optimalRowMultList 29 (by decide) =
      mirrorOptimalHalf [28, 14, 17, 23, 23, 20, 22, 23, 26, 26, 20, 22, 17, 26] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_29]

private theorem full_31 :
    optimalRowMultList 31 (by decide) =
      mirrorOptimalHalf [30, 14, 21, 20, 23, 26, 29, 27, 18, 26, 27, 23, 24, 19, 29] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_31]

private theorem full_37 :
    optimalRowMultList 37 (by decide) =
      mirrorOptimalHalf
        [36, 17, 23, 27, 27, 30, 33, 28, 32, 33, 24, 34, 35, 29, 32, 26, 21, 35] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_37]

private theorem full_41 :
    optimalRowMultList 41 (by decide) =
      mirrorOptimalHalf
        [40, 20, 25, 29, 35, 34, 30, 32, 32, 37, 38, 29, 37, 38, 26, 35, 36, 30, 26, 38] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_41]

private theorem full_43 :
    optimalRowMultList 43 (by decide) =
      mirrorOptimalHalf
        [42, 20, 29, 31, 31, 34, 37, 40, 36, 37, 37, 30, 31, 38, 38, 29, 38, 38, 32, 28, 41] := by
  rw [optimalRowMultList_eq_mirror _ (by decide), half_43]

/-! ### Verification of Appendix Table 1 (`\label{tab:partitions}`) -/

/-- **Appendix Table 1** (`\label{tab:partitions}`): Exact verification of the row-multiplicity
tuples of the unique largest $p$-core $p'$-partitions for all 13 odd primes $3 \le p \le 43$. -/
theorem appendix_table_one_small_primes :
    (List.range' 1 2).map (rowMult 3 (largestPCorePPrime 3 (by decide) (by decide)).2) = [2, 1] ∧
    (List.range' 1 4).map (rowMult 5 (largestPCorePPrime 5 (by decide) (by decide)).2) =
      [4, 2, 2, 3] ∧
    (List.range' 1 6).map (rowMult 7 (largestPCorePPrime 7 (by decide) (by decide)).2) =
      [6, 2, 5, 5, 2, 5] ∧
    (List.range' 1 10).map (rowMult 11 (largestPCorePPrime 11 (by decide) (by decide)).2) =
      [10, 5, 7, 6, 8, 8, 6, 7, 5, 9] ∧
    (List.range' 1 12).map (rowMult 13 (largestPCorePPrime 13 (by decide) (by decide)).2) =
      [12, 5, 7, 10, 8, 11, 11, 8, 10, 7, 5, 11] ∧
    (List.range' 1 16).map (rowMult 17 (largestPCorePPrime 17 (by decide) (by decide)).2) =
      [16, 8, 9, 12, 15, 14, 8, 14, 14, 8, 14, 15, 12, 9, 8, 15] ∧
    (List.range' 1 18).map (rowMult 19 (largestPCorePPrime 19 (by decide) (by decide)).2) =
      [18, 8, 13, 14, 12, 14, 16, 10, 17, 17, 10, 16, 14, 12, 14, 13, 8, 17] ∧
    (List.range' 1 22).map (rowMult 23 (largestPCorePPrime 23 (by decide) (by decide)).2) =
      [22, 11, 15, 16, 19, 17, 18, 18, 14, 15, 20, 20, 15, 14, 18, 18, 17, 19, 16, 15, 11, 21] ∧
    ((List.range' 1 28).map
        (rowMult 29 (largestPCorePPrime 29 (by decide) (by decide)).2)).take 14 =
      [28, 14, 17, 23, 23, 20, 22, 23, 26, 26, 20, 22, 17, 26] ∧
    ((List.range' 1 30).map
        (rowMult 31 (largestPCorePPrime 31 (by decide) (by decide)).2)).take 15 =
      [30, 14, 21, 20, 23, 26, 29, 27, 18, 26, 27, 23, 24, 19, 29] ∧
    ((List.range' 1 36).map
        (rowMult 37 (largestPCorePPrime 37 (by decide) (by decide)).2)).take 18 =
      [36, 17, 23, 27, 27, 30, 33, 28, 32, 33, 24, 34, 35, 29, 32, 26, 21, 35] ∧
    ((List.range' 1 40).map
        (rowMult 41 (largestPCorePPrime 41 (by decide) (by decide)).2)).take 20 =
      [40, 20, 25, 29, 35, 34, 30, 32, 32, 37, 38, 29, 37, 38, 26, 35, 36, 30, 26, 38] ∧
    ((List.range' 1 42).map
        (rowMult 43 (largestPCorePPrime 43 (by decide) (by decide)).2)).take 21 =
      [42, 20, 29, 31, 31, 34, 37, 40, 36, 37, 37, 30, 31, 38, 38, 29, 38, 38, 32, 28, 41] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [optimalRowMultList_eq_rowMult]; exact full_3
  · rw [optimalRowMultList_eq_rowMult]; exact full_5
  · rw [optimalRowMultList_eq_rowMult]; exact full_7
  · rw [optimalRowMultList_eq_rowMult]; exact full_11
  · rw [optimalRowMultList_eq_rowMult]; exact full_13
  · rw [optimalRowMultList_eq_rowMult]; exact full_17
  · rw [optimalRowMultList_eq_rowMult]; exact full_19
  · rw [optimalRowMultList_eq_rowMult]; exact full_23
  · rw [optimalRowMultList_eq_rowMult, full_29]; decide
  · rw [optimalRowMultList_eq_rowMult, full_31]; decide
  · rw [optimalRowMultList_eq_rowMult, full_37]; decide
  · rw [optimalRowMultList_eq_rowMult, full_41]; decide
  · rw [optimalRowMultList_eq_rowMult, full_43]; decide

/-! ### Verification of Appendix Table 2 (`\label{tab:sizes}`) -/

/-- Closed-form natural-number size formula for the explicit $p$-core $p'$-partition of
Proposition 3.1. -/
def explicitFormulaNat (p : ℕ) : ℕ :=
  (p ^ 6 + 6 * p ^ 4 + 89 * p ^ 2 - 24 * p ^ 3 - 120 * p - 48) / 96

/-- Closed-form natural-number upper bound from Proposition 2.6. -/
def upperBoundFormulaNat (p : ℕ) : ℕ :=
  (p ^ 6 + 5 * p ^ 4 + 12 * p ^ 3 + 52 * p - 4 * p ^ 5 - 42 * p ^ 2 - 24) / 24

private theorem explicitPartition_fst_eq_formula {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    (explicitPartition p).1 = explicitFormulaNat p := by
  have h96 := ninetySix_mul_card_explicitPartition hp hp_odd
  set N := (explicitPartition p).1
  have hp3 : 3 ≤ p := by obtain ⟨m, hm⟩ := hp_odd; have := hp.two_le; omega
  have hp_z : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp3
  have hsub1_z : (24 : ℤ) * (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 + 89 * (p : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℤ) ^ 2)]
  have hsub2_z : (120 : ℤ) * (p : ℤ) + 48 ≤
      (p : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 + 89 * (p : ℤ) ^ 2 - 24 * (p : ℤ) ^ 3 := by
    nlinarith [sq_nonneg ((p : ℤ) ^ 2)]
  have h1 : 24 * p ^ 3 ≤ p ^ 6 + 6 * p ^ 4 + 89 * p ^ 2 := by exact_mod_cast hsub1_z
  have h2 : 120 * p ≤ p ^ 6 + 6 * p ^ 4 + 89 * p ^ 2 - 24 * p ^ 3 := by
    have : (120 : ℤ) * (p : ℤ) ≤
        (p : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 + 89 * (p : ℤ) ^ 2 - 24 * (p : ℤ) ^ 3 := by linarith
    exact_mod_cast this
  have h3 : 48 ≤ p ^ 6 + 6 * p ^ 4 + 89 * p ^ 2 - 24 * p ^ 3 - 120 * p := by
    have : (48 : ℤ) ≤
        (p : ℤ) ^ 6 + 6 * (p : ℤ) ^ 4 + 89 * (p : ℤ) ^ 2 - 24 * (p : ℤ) ^ 3 - 120 * (p : ℤ) := by
      linarith
    exact_mod_cast this
  have hnat : 96 * N = p ^ 6 + 6 * p ^ 4 + 89 * p ^ 2 - 24 * p ^ 3 - 120 * p - 48 := by
    zify [h1, h2, h3]
    linarith
  change N = (p ^ 6 + 6 * p ^ 4 + 89 * p ^ 2 - 24 * p ^ 3 - 120 * p - 48) / 96
  omega

private theorem table_two_row_eq {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    ((explicitPartition p).1, (largestPCorePPrime p hp hp_odd).1, upperBoundFormulaNat p) =
      (explicitFormulaNat p, cardOfRowMultList p (optimalRowMultList p hp),
        upperBoundFormulaNat p) := by
  rw [explicitPartition_fst_eq_formula hp (hp.odd_of_ne_two hp_odd),
    largestPCorePPrime_def, ofRowMult_fst_eq_cardOfRowMultNat hp.pos,
    cardOfRowMultNat_eq_cardOfRowMultList hp.pos]
  rfl

/-- **Appendix Table 2** (`\label{tab:sizes}`): Exact sizes of the explicit $p$-core
$p'$-partition of Proposition 3.1, the unique largest $p$-core $p'$-partition of Theorem 4.8,
and the upper bound of Proposition 2.6 for all 13 odd primes $3 \le p \le 43$. -/
theorem appendix_table_two_small_primes :
    ((explicitPartition 3).1, (largestPCorePPrime 3 (by decide) (by decide)).1,
        upperBoundFormulaNat 3) = (10, 10, 10) ∧
    ((explicitPartition 5).1, (largestPCorePPrime 5 (by decide) (by decide)).1,
        upperBoundFormulaNat 5) = (187, 198, 289) ∧
    ((explicitPartition 7).1, (largestPCorePPrime 7 (by decide) (by decide)).1,
        upperBoundFormulaNat 7) = (1326, 1726, 2701) ∧
    ((explicitPartition 11).1, (largestPCorePPrime 11 (by decide) (by decide)).1,
        upperBoundFormulaNat 11) = (19134, 29773, 50500) ∧
    ((explicitPartition 13).1, (largestPCorePPrime 13 (by decide) (by decide)).1,
        upperBoundFormulaNat 13) = (51655, 93334, 146015) ∧
    ((explicitPartition 17).1, (largestPCorePPrime 17 (by decide) (by decide)).1,
        upperBoundFormulaNat 17) = (255671, 502140, 788476) ∧
    ((explicitPartition 19).1, (largestPCorePPrime 19 (by decide) (by decide)).1,
        upperBoundFormulaNat 19) = (496802, 1006386, 1577550) ∧
    ((explicitPartition 23).1, (largestPCorePPrime 23 (by decide) (by decide)).1,
        upperBoundFormulaNat 23) = (1556950, 3312177, 5158945) ∧
    ((explicitPartition 29).1, (largestPCorePPrime 29 (by decide) (by decide)).1,
        upperBoundFormulaNat 29) = (6234927, 14508172, 21523915) ∧
    ((explicitPartition 31).1, (largestPCorePPrime 31 (by decide) (by decide)).1,
        upperBoundFormulaNat 31) = (9295954, 22313239, 32413475) ∧
    ((explicitPartition 37).1, (largestPCorePPrime 37 (by decide) (by decide)).1,
        upperBoundFormulaNat 37) = (26832011, 68032781, 95761401) ∧
    ((explicitPartition 41).1, (largestPCorePPrime 41 (by decide) (by decide)).1,
        upperBoundFormulaNat 41) = (49641139, 127172362, 179231950) ∧
    ((explicitPartition 43).1, (largestPCorePPrime 43 (by decide) (by decide)).1,
        upperBoundFormulaNat 43) = (66042990, 171105947, 239637580) := by
  simp only [table_two_row_eq, full_3, full_5, full_7, full_11, full_13, full_17, full_19,
    full_23, full_29, full_31, full_37, full_41, full_43]
  decide +kernel

end Papers.arxiv_2207_01824
