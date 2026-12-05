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

public import Papers.arxiv_2207_01824.Recurrence
public import Papers.arxiv_2207_01824.RightmostBound
public import Papers.arxiv_2207_01824.RowReplacement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unique Longest Walks, Unique Largest $p$-Core $p'$-Partitions, and Row Symmetry

This module formalizes the main theorems of Section 4.3 of Eoghan McDowell,
*Large $p$-core $p'$-partitions and walks on the additive residue graph* (`arXiv:2207.01824v2`):

## Main declarations

- `Papers.«arxiv-2207.01824».optimalSegment`: the unique longest closed $(p - 1)$-to-$(p - 1)$
  segment on `i`- and `(i + 1)`-edges avoiding `0 : ZMod p`.
- `Papers.«arxiv-2207.01824».optimalRowMult`: the row-multiplicity sequence assembled from
  `optimalSegment p i` for `2 ≤ i ≤ p - 2` and tail `p - 2` at `p - 1`.
- `Papers.«arxiv-2207.01824».longestWalk`, `Papers.«arxiv-2207.01824».existsUnique_longest_walk`:
  **Theorem 4.6** (`\label{thm:longest_walk}`), existence and uniqueness of the longest walk on
  $\mathcal{G}_p$ for an odd prime `p`.
- `Papers.«arxiv-2207.01824».largestPCorePPrime`,
  `Papers.«arxiv-2207.01824».existsUnique_largest_pCorePPrime`,
  `Papers.«arxiv-2207.01824».additiveResidueWalkEquivRightmostPartition_longestWalk`:
  **Theorem 4.8** (`\label{thm:largest_partition}`), existence and uniqueness of the largest
  $p$-core $p'$-partition for an odd prime `p`, and its bijection with `longestWalk`.
- `Papers.«arxiv-2207.01824».rowMult_largestPCorePPrime_symm`,
  `Papers.«arxiv-2207.01824».rowMult_largestPCorePPrime_one_eq_succ`:
  **Corollary 4.9** (`\label{cor:row_multiplicity_symmetry}`), symmetry of the row multiplicities
  $m_i = m_{p - i}$ ($2 \le i \le p - 2$) and $m_1 = m_{p - 1} + 1$.

## Source correspondence

Source file: `p-core_pprime-partitions_arxiv2.tex`
(`arXiv:2207.01824v2`):

- Section 4.3, `\label{thm:longest_walk}`: `longestWalk`, `length_le_longestWalk`,
  `eq_longestWalk_of_length_ge`, `existsUnique_longest_walk`.
- Section 4.3, `\label{thm:largest_partition}`: `largestPCorePPrime`, `card_le_largestPCorePPrime`,
  `eq_largestPCorePPrime_of_card_ge`, `existsUnique_largest_pCorePPrime`,
  `additiveResidueWalkEquivRightmostPartition_longestWalk`.
- Section 4.3, `\label{cor:row_multiplicity_symmetry}`: `rowMult_largestPCorePPrime_symm`,
  `rowMult_largestPCorePPrime_one_eq_succ`.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2207_01824

/-! ### Computable optimal closed segments on $\mathcal{G}_p$ -/

/-- Decidable check that `(x, y)` defines a closed $(p - 1)$-to-$(p - 1)$ segment using `x`
steps of `i` followed by `y` steps of `i + 1` while avoiding `0` modulo `p`. -/
def isClosedSegmentBool (p i x y : ℕ) : Bool :=
  decide (x < p) && decide (y < p) &&
    decide ((p - 1 + x * i + y * (i + 1)) % p = p - 1) &&
    (List.range' 1 x).all (fun t ↦ decide ((p - 1 + t * i) % p ≠ 0)) &&
    (List.range' 1 y).all (fun u ↦ decide ((p - 1 + x * i + u * (i + 1)) % p ≠ 0))

private theorem isClosedSegmentBool_of_segment {p i : ℕ} (hp : 1 ≤ p)
    (s : RecurrentSegment p i) :
    isClosedSegmentBool p i s.fstSteps s.sndSteps = true := by
  have hp_nz : NeZero p := ⟨by omega⟩
  simp only [isClosedSegmentBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨s.fstSteps_lt, s.sndSteps_lt⟩, ?_⟩, fun t ht ↦ ?_⟩, fun u hu ↦ ?_⟩
  · have hcast : ((p - 1 + s.fstSteps * i + s.sndSteps * (i + 1) : ℕ) : ZMod p) =
        ((p - 1 : ℕ) : ZMod p) := by
      push_cast
      rw [zmod_natCast_sub_one hp]
      simpa only [Nat.cast_add, Nat.cast_one] using s.closed_eq
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : p - 1 < p)] at hval
    exact hval
  · obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp ht
    have hne := s.fst_avoids_zero (1 + 1 * k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    intro hmod
    apply hne
    have hdvd : p ∣ p - 1 + (1 + 1 * k) * i := Nat.dvd_of_mod_eq_zero hmod
    have hz : ((p - 1 + (1 + 1 * k) * i : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    rw [zmod_natCast_sub_one hp] at hz
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hz
  · obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hu
    have hne := s.snd_avoids_zero (1 + 1 * k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    intro hmod
    apply hne
    have hdvd : p ∣ p - 1 + s.fstSteps * i + (1 + 1 * k) * (i + 1) :=
      Nat.dvd_of_mod_eq_zero hmod
    have hz : ((p - 1 + s.fstSteps * i + (1 + 1 * k) * (i + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    push_cast at hz
    rw [zmod_natCast_sub_one hp] at hz
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using hz

/-- Construct a `RecurrentSegment p i` from a pair `(x, y)` satisfying `isClosedSegmentBool`. -/
def segmentOfBool {p i x y : ℕ} (hp : 1 ≤ p)
    (h : isClosedSegmentBool p i x y = true) : RecurrentSegment p i :=
  have h' : (((x < p ∧ y < p) ∧ (p - 1 + x * i + y * (i + 1)) % p = p - 1) ∧
      ∀ t ∈ List.range' 1 x, (p - 1 + t * i) % p ≠ 0) ∧
      ∀ u ∈ List.range' 1 y, (p - 1 + x * i + u * (i + 1)) % p ≠ 0 := by
    simpa only [isClosedSegmentBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using h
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
      have ht_mem : t ∈ List.range' 1 x :=
        List.mem_range'.mpr ⟨t - 1, by omega, by simp; omega⟩
      have hcast : ((p - 1 + t * i : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [zmod_natCast_sub_one hp]
        exact hz
      have hdvd : p ∣ p - 1 + t * i := (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact h'.1.2 t ht_mem (Nat.mod_eq_zero_of_dvd hdvd)
    snd_avoids_zero := fun u hu hz ↦ by
      obtain ⟨hu1, huy⟩ := Finset.mem_Icc.mp hu
      have hu_mem : u ∈ List.range' 1 y :=
        List.mem_range'.mpr ⟨u - 1, by omega, by simp; omega⟩
      have hcast : ((p - 1 + x * i + u * (i + 1) : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [zmod_natCast_sub_one hp]
        simpa only [Nat.cast_add, Nat.cast_one] using hz
      have hdvd : p ∣ p - 1 + x * i + u * (i + 1) := (ZMod.natCast_eq_zero_iff _ p).mp hcast
      exact h'.2 u hu_mem (Nat.mod_eq_zero_of_dvd hdvd) }

/-- Exhaustive list of candidate step-count pairs `(x, y)` in `{0, ..., p - 1}^2`. -/
def candidatePairs (p : ℕ) : List (ℕ × ℕ) :=
  (List.range p).flatMap fun x ↦ (List.range p).map fun y ↦ (x, y)

/-- Select a closed segment pair `(x, y)` at `i` maximizing `x + y` over `candidatePairs p`. -/
def bestSegmentPair (p i : ℕ) : ℕ × ℕ :=
  ((candidatePairs p).filter fun q ↦ isClosedSegmentBool p i q.1 q.2).foldl
    (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) (0, 0)

private theorem foldl_best_inv {p i : ℕ} :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ),
      (∀ q ∈ l, isClosedSegmentBool p i q.1 q.2 = true) →
      isClosedSegmentBool p i acc.1 acc.2 = true →
      isClosedSegmentBool p i
        (l.foldl (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) acc).1
        (l.foldl (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) acc).2 =
        true := by
  intro l; induction l with
  | nil => intro acc _ hacc; exact hacc
  | cons q qs ih =>
    intro acc hl hacc
    simp only [List.foldl_cons]
    split_ifs with hlt
    · exact ih q (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)) (hl q List.mem_cons_self)
    · exact ih acc (fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)) hacc

private theorem foldl_best_le :
    ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ) (q : ℕ × ℕ),
      q ∈ l →
      q.1 + q.2 ≤
        (l.foldl (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) acc).1 +
          (l.foldl
            (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) acc).2 := by
  have hmono : ∀ (l : List (ℕ × ℕ)) (acc : ℕ × ℕ),
      acc.1 + acc.2 ≤
        (l.foldl (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) acc).1 +
          (l.foldl
            (fun best cur ↦ if best.1 + best.2 < cur.1 + cur.2 then cur else best) acc).2 := by
    intro l; induction l with
    | nil => intro acc; exact le_rfl
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons]
      split_ifs with hlt
      · exact (Nat.le_of_lt hlt).trans (ih r)
      · exact ih acc
  intro l; induction l with
  | nil => intro _ _ hmem; cases hmem
  | cons r rs ih =>
    intro acc q hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · split_ifs with hlt
      · exact hmono rs q
      · exact (Nat.not_lt.mp hlt).trans (hmono rs acc)
    · split_ifs
      · exact ih r q hmem'
      · exact ih acc q hmem'

theorem bestSegmentPair_valid (p i : ℕ) (hp : 1 ≤ p) :
    isClosedSegmentBool p i (bestSegmentPair p i).1 (bestSegmentPair p i).2 = true :=
  foldl_best_inv _ (0, 0)
    (fun _ hq ↦ (List.mem_filter.mp hq).2)
    (isClosedSegmentBool_of_segment hp (RecurrentSegment.zero p i hp))

/-- The unique longest closed $(p - 1)$-to-$(p - 1)$ segment on `i`- and `(i + 1)`-edges
avoiding `0 : ZMod p`. -/
def optimalSegment (p i : ℕ) (hp : 1 ≤ p) : RecurrentSegment p i :=
  segmentOfBool hp (bestSegmentPair_valid p i hp)

private theorem optimalSegment_length_eq (p i : ℕ) (hp : 1 ≤ p) :
    (optimalSegment p i hp).length = (bestSegmentPair p i).1 + (bestSegmentPair p i).2 :=
  rfl

/-- Every closed segment `s : RecurrentSegment p i` has length at most
`(optimalSegment p i hp).length`. -/
theorem length_le_optimalSegment_length {p i : ℕ} (hp : 1 ≤ p) (s : RecurrentSegment p i) :
    s.length ≤ (optimalSegment p i hp).length := by
  have hmem : (s.fstSteps, s.sndSteps) ∈
      (candidatePairs p).filter fun q ↦ isClosedSegmentBool p i q.1 q.2 := by
    rw [List.mem_filter]
    refine ⟨?_, isClosedSegmentBool_of_segment hp s⟩
    rw [candidatePairs, List.mem_flatMap]
    refine ⟨s.fstSteps, List.mem_range.mpr s.fstSteps_lt, ?_⟩
    rw [List.mem_map]
    exact ⟨s.sndSteps, List.mem_range.mpr s.sndSteps_lt, rfl⟩
  rw [RecurrentSegment.length_def, optimalSegment_length_eq]
  exact foldl_best_le _ (0, 0) (s.fstSteps, s.sndSteps) hmem

/-- For prime `p`, any closed segment `s : RecurrentSegment p i` of length at least
`(optimalSegment p i hp.pos).length` equals `optimalSegment p i hp.pos`. -/
theorem eq_optimalSegment_of_length_ge {p i : ℕ} (hp : Nat.Prime p)
    {s : RecurrentSegment p i} (hge : (optimalSegment p i hp.pos).length ≤ s.length) :
    s = optimalSegment p i hp.pos :=
  RecurrentSegment.eq_of_length_eq hp (le_antisymm (length_le_optimalSegment_length hp.pos s) hge)

/-- Reversal duality on optimal segments: `(optimalSegment p i hp.pos).dual` equals
`optimalSegment p (p - 1 - i) hp.pos`. -/
theorem optimalSegment_dual {p i : ℕ} (hp : Nat.Prime p) (_hp_odd : p ≠ 2)
    (hi2 : 2 ≤ i) (hip3 : i ≤ p - 3) :
    (optimalSegment p i hp.pos).dual (by omega) hi2 hip3 =
      optimalSegment p (p - 1 - i) hp.pos := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have heq_idx : p - 1 - (p - 1 - i) = i := by omega
  have hdual_back :=
    length_le_optimalSegment_length hp.pos
      ((optimalSegment p (p - 1 - i) hp.pos).dual hp3 (by omega) (by omega))
  rw [RecurrentSegment.dual_length, heq_idx] at hdual_back
  refine eq_optimalSegment_of_length_ge hp ?_
  rw [RecurrentSegment.dual_length]
  exact hdual_back

/-- For an odd prime `p`, every closed segment at `i = p - 2` has zero steps. -/
theorem recurrentSegment_pred_two_eq_zero {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (s : RecurrentSegment p (p - 2)) :
    s = RecurrentSegment.zero p (p - 2) hp.pos := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_nz : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
    have h : ((p - 2 + 2 : ℕ) : ZMod p) = 0 := by
      rw [show p - 2 + 2 = p by omega, ZMod.natCast_self]
    push_cast at h; linear_combination h
  have hp1 : ((p - 2 + 1 : ℕ) : ZMod p) = -1 := by
    rw [show p - 2 + 1 = p - 1 by omega]; exact zmod_natCast_sub_one hp.pos
  have hfst0 : s.fstSteps = 0 := by
    by_contra hne
    have hpos : 1 ≤ s.fstSteps := by omega
    set v : ZMod p := (-1 : ZMod p) + (s.fstSteps : ZMod p) * ((p - 2 : ℕ) : ZMod p)
    have hv_ne0 : v ≠ 0 := s.fst_avoids_zero s.fstSteps (Finset.mem_Icc.mpr ⟨hpos, le_rfl⟩)
    have hsnd_eq : (s.sndSteps : ZMod p) = v + 1 := by
      have hc := s.closed_eq
      rw [hp1] at hc
      dsimp only [v]
      linear_combination -hc
    have hv_ne_m1 : v ≠ -1 := by
      intro hvm1
      have hmul0 : ((2 * s.fstSteps : ℕ) : ZMod p) = 0 := by
        dsimp only [v] at hvm1
        rw [hp2] at hvm1
        push_cast
        linear_combination -hvm1
      rw [ZMod.natCast_eq_zero_iff, hp.dvd_mul] at hmul0
      rcases hmul0 with hd2 | hdx
      · have := Nat.le_of_dvd (by omega) hd2; omega
      · have := Nat.le_of_dvd (by omega) hdx; have := s.fstSteps_lt; omega
    set r := v.val
    have hr_lt : r < p := ZMod.val_lt v
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      exact hv_ne0 ((ZMod.val_eq_zero v).mp hr0)
    have hr_le : r ≤ p - 2 := by
      by_contra hgt
      have hr_pred : r = p - 1 := by omega
      apply hv_ne_m1
      calc v = (r : ZMod p) := (ZMod.natCast_zmod_val v).symm
        _ = ((p - 1 : ℕ) : ZMod p) := by rw [hr_pred]
        _ = -1 := zmod_natCast_sub_one hp.pos
    have hsnd_val : s.sndSteps = r + 1 := by
      have hcast : (s.sndSteps : ZMod p) = ((r + 1 : ℕ) : ZMod p) := by
        rw [hsnd_eq, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt s.sndSteps_lt, ZMod.val_natCast_of_lt (by omega : r + 1 < p)]
        at hval
      exact hval
    apply s.snd_avoids_zero r (Finset.mem_Icc.mpr ⟨hr_pos, by omega⟩)
    change v + (r : ZMod p) * ((p - 2 + 1 : ℕ) : ZMod p) = 0
    rw [hp1, ZMod.natCast_zmod_val]
    ring
  have hsnd0 : s.sndSteps = 0 := by
    have hc := s.closed_eq
    rw [hfst0, hp1] at hc
    simp only [Nat.cast_zero, zero_mul, add_zero] at hc
    have hcast : (s.sndSteps : ZMod p) = 0 := by linear_combination -hc
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt s.sndSteps_lt, ZMod.val_zero] at hval
    exact hval
  ext
  · exact hfst0
  · exact hsnd0

/-- For an odd prime `p`, `optimalSegment p (p - 2) hp.pos` is the empty segment `(0, 0)`. -/
@[simp]
theorem optimalSegment_pred_two_eq_zero {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    optimalSegment p (p - 2) hp.pos = RecurrentSegment.zero p (p - 2) hp.pos :=
  recurrentSegment_pred_two_eq_zero hp hp_odd (optimalSegment p (p - 2) hp.pos)

/-! ### Theorem 4.6: Unique longest walk on $\mathcal{G}_p$ -/

/-- The row-multiplicity sequence assembled from the optimal closed segments on `2 ≤ i ≤ p - 2`
and the maximal `(p - 1)`-edge tail of length `p - 2`. -/
def optimalRowMult (p : ℕ) (hp : Nat.Prime p) : ℕ → ℕ :=
  rowMultOfSegments p (fun i _ ↦ optimalSegment p i hp.pos) (p - 2)

/-- Definitional formula for `optimalRowMult`. -/
theorem optimalRowMult_def (p : ℕ) (hp : Nat.Prime p) :
    optimalRowMult p hp = rowMultOfSegments p (fun i _ ↦ optimalSegment p i hp.pos) (p - 2) :=
  rfl

/-- `optimalRowMult p hp` is a valid row-multiplicity sequence for every odd prime `p`. -/
theorem isValidRowMult_optimalRowMult {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    IsValidRowMult p (optimalRowMult p hp) :=
  isValidRowMult_rowMultOfSegments hp hp_odd (fun i _ ↦ optimalSegment p i hp.pos) le_rfl

/-- The canonical longest walk on $\mathcal{G}_p$ for an odd prime `p`. -/
def longestWalk (p : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) : AdditiveResidueWalk p :=
  walkOfRowMult p (optimalRowMult p hp) (isValidRowMult_optimalRowMult hp hp_odd)

/-- Every valid walk `w : AdditiveResidueWalk p` has length at most
`(longestWalk p hp hp_odd).length`. -/
theorem length_le_longestWalk {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (w : AdditiveResidueWalk p) :
    w.length ≤ (longestWalk p hp hp_odd).length := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hex : ∃ w_max : AdditiveResidueWalk p,
      w.length ≤ w_max.length ∧ ∀ w' : AdditiveResidueWalk p, w'.length ≤ w_max.length := by
    let F := (Finset.Ico 1 p).pi (fun _ ↦ Finset.range p)
    let G := F.filter fun f ↦
      IsValidRowMult p (fun j ↦ if hj : j ∈ Finset.Ico 1 p then f j hj else 0)
    have hw_mem : (fun j (hj : j ∈ Finset.Ico 1 p) ↦ w.rowMult j) ∈ G := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_pi.mpr fun j hj ↦ Finset.mem_range.mpr ?_, ?_⟩
      · have := rowMult_le_pred_of_isValidRowMult hp w.isValidRowMult_rowMult hj
        have := hp.pos
        omega
      · convert w.isValidRowMult_rowMult using 1
        ext j
        split_ifs with hj
        · rfl
        · exact (w.isValidRowMult_rowMult.1 j hj).symm
    obtain ⟨f_max, hf_mem, hf_max⟩ :=
      Finset.exists_max_image G
        (fun f ↦ ∑ j ∈ Finset.Ico 1 p, if hj : j ∈ Finset.Ico 1 p then f j hj else 0)
        ⟨_, hw_mem⟩
    have hf_valid : IsValidRowMult p (fun j ↦ if hj : j ∈ Finset.Ico 1 p then f_max j hj else 0) :=
      (Finset.mem_filter.mp hf_mem).2
    refine ⟨walkOfRowMult p _ hf_valid, ?_, fun w' ↦ ?_⟩
    · rw [walkLength_eq_sum_rowMult]
      have hlen_w : w.length =
          ∑ j ∈ Finset.Ico 1 p,
            if hj : j ∈ Finset.Ico 1 p then w.rowMult j else 0 := by
        rw [← walkOfRowMult_rowMult w, walkLength_eq_sum_rowMult]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rw [hlen_w]
      exact hf_max _ hw_mem
    · rw [walkLength_eq_sum_rowMult]
      have hw'_mem : (fun j (hj : j ∈ Finset.Ico 1 p) ↦ w'.rowMult j) ∈ G := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_pi.mpr fun j hj ↦ Finset.mem_range.mpr ?_, ?_⟩
        · have := rowMult_le_pred_of_isValidRowMult hp w'.isValidRowMult_rowMult hj
          have := hp.pos
          omega
        · convert w'.isValidRowMult_rowMult using 1
          ext j
          split_ifs with hj
          · rfl
          · exact (w'.isValidRowMult_rowMult.1 j hj).symm
      have hlen_w' : w'.length =
          ∑ j ∈ Finset.Ico 1 p,
            if hj : j ∈ Finset.Ico 1 p then w'.rowMult j else 0 := by
        rw [← walkOfRowMult_rowMult w', walkLength_eq_sum_rowMult]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      rw [hlen_w']
      exact hf_max _ hw'_mem
  obtain ⟨w_max, hw_le, hw_max⟩ := hex
  have hrec := isPSubOneRecurrent_of_isLongest hp hp_odd hw_max
  obtain ⟨seg, tail, htail_le, hrow⟩ :=
    exists_segments_of_isPSubOneRecurrent hp hp_odd w_max.isValidRowMult_rowMult hrec
  have hlen_max : w_max.length =
      (p - 1) + (∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length) + tail := by
    rw [← walkOfRowMult_rowMult w_max, walkLength_eq_sum_rowMult, hrow, sum_rowMultOfSegments hp3]
  have hlen_opt : (longestWalk p hp hp_odd).length =
      (p - 1) +
        (∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (optimalSegment p i.1 hp.pos).length) +
        (p - 2) := by
    rw [longestWalk, walkLength_eq_sum_rowMult, optimalRowMult, sum_rowMultOfSegments hp3]
  have hsum_le : ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length ≤
      ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (optimalSegment p i.1 hp.pos).length :=
    Finset.sum_le_sum fun i _ ↦ length_le_optimalSegment_length hp.pos (seg i.1 i.2)
  omega

private theorem rowMultOfSegments_one (p : ℕ)
    (seg : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k) (tail : ℕ) :
    rowMultOfSegments p seg tail 1 = p - 1 := by
  simp [rowMultOfSegments_def]

private theorem rowMultOfSegments_mid {p j : ℕ}
    (seg : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k) (tail : ℕ)
    (hj : j ∈ Finset.Icc 2 (p - 2)) :
    rowMultOfSegments p seg tail j =
      (if hj1 : j - 1 ∈ Finset.Icc 2 (p - 2) then (seg (j - 1) hj1).sndSteps else 0) +
        (seg j hj).fstSteps := by
  have hj1 : j ≠ 1 := by simp only [Finset.mem_Icc] at hj; omega
  simp [rowMultOfSegments_def, hj1, hj]

private theorem rowMultOfSegments_pred {p : ℕ} (hp : 3 ≤ p)
    (seg : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k) (tail : ℕ) :
    rowMultOfSegments p seg tail (p - 1) =
      (if hjp2 : p - 2 ∈ Finset.Icc 2 (p - 2) then (seg (p - 2) hjp2).sndSteps else 0) + tail := by
  have hp1 : p - 1 ≠ 1 := by omega
  have hmid : p - 1 ∉ Finset.Icc 2 (p - 2) := by simp only [Finset.mem_Icc]; omega
  simp [rowMultOfSegments_def, hp1, hmid]

private theorem rowMultOfSegments_other {p j : ℕ}
    (seg : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k) (tail : ℕ)
    (hj1 : j ≠ 1) (hj_mid : j ∉ Finset.Icc 2 (p - 2)) (hj_pred : j ≠ p - 1) :
    rowMultOfSegments p seg tail j = 0 := by
  simp [rowMultOfSegments_def, hj1, hj_mid, hj_pred]

private theorem rowMultOfSegments_eq_optimalRowMult {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (seg : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k)
    (hseg : ∀ k (hk : k ∈ Finset.Icc 2 (p - 2)), seg k hk = optimalSegment p k hp.pos) :
    rowMultOfSegments p seg (p - 2) = optimalRowMult p hp := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [optimalRowMult]
  ext j
  by_cases hj1 : j = 1
  · subst hj1
    rw [rowMultOfSegments_one, rowMultOfSegments_one]
  · by_cases hj_mid : j ∈ Finset.Icc 2 (p - 2)
    · rw [rowMultOfSegments_mid _ _ hj_mid, rowMultOfSegments_mid _ _ hj_mid]
      congr 1
      · split_ifs with hj1_mid
        · exact congrArg RecurrentSegment.sndSteps (hseg (j - 1) hj1_mid)
        · rfl
      · exact congrArg RecurrentSegment.fstSteps (hseg j hj_mid)
    · by_cases hj_pred : j = p - 1
      · subst hj_pred
        rw [rowMultOfSegments_pred hp3, rowMultOfSegments_pred hp3]
        congr 1
        split_ifs with hjp2
        · exact congrArg RecurrentSegment.sndSteps (hseg (p - 2) hjp2)
        · rfl
      · rw [rowMultOfSegments_other _ _ hj1 hj_mid hj_pred,
          rowMultOfSegments_other _ _ hj1 hj_mid hj_pred]

/-- Any walk `w : AdditiveResidueWalk p` of length at least `(longestWalk p hp hp_odd).length`
equals `longestWalk p hp hp_odd`. -/
theorem eq_longestWalk_of_length_ge {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {w : AdditiveResidueWalk p} (hge : (longestWalk p hp hp_odd).length ≤ w.length) :
    w = longestWalk p hp hp_odd := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlongest : ∀ w' : AdditiveResidueWalk p, w'.length ≤ w.length := fun w' ↦
    (length_le_longestWalk hp hp_odd w').trans hge
  have hrec := isPSubOneRecurrent_of_isLongest hp hp_odd hlongest
  obtain ⟨seg, tail, htail_le, hrow⟩ :=
    exists_segments_of_isPSubOneRecurrent hp hp_odd w.isValidRowMult_rowMult hrec
  have hlen_w : w.length =
      (p - 1) + (∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length) + tail := by
    rw [← walkOfRowMult_rowMult w, walkLength_eq_sum_rowMult, hrow, sum_rowMultOfSegments hp3]
  have hlen_opt : (longestWalk p hp hp_odd).length =
      (p - 1) +
        (∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (optimalSegment p i.1 hp.pos).length) +
        (p - 2) := by
    rw [longestWalk, walkLength_eq_sum_rowMult, optimalRowMult, sum_rowMultOfSegments hp3]
  have hsum_le : ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length ≤
      ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (optimalSegment p i.1 hp.pos).length :=
    Finset.sum_le_sum fun i _ ↦ length_le_optimalSegment_length hp.pos (seg i.1 i.2)
  have htail_eq : tail = p - 2 := by omega
  have hsum_eq : ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (seg i.1 i.2).length =
      ∑ i ∈ (Finset.Icc 2 (p - 2)).attach, (optimalSegment p i.1 hp.pos).length := by omega
  have hseg_eq : ∀ i (hi : i ∈ Finset.Icc 2 (p - 2)), seg i hi = optimalSegment p i hp.pos := by
    rw [Finset.sum_eq_sum_iff_of_le
      (fun i _ ↦ length_le_optimalSegment_length hp.pos (seg i.1 i.2))] at hsum_eq
    intro i hi
    exact RecurrentSegment.eq_of_length_eq hp (hsum_eq ⟨i, hi⟩ (Finset.mem_attach _ _))
  have hrow_eq : w.rowMult = optimalRowMult p hp := by
    rw [hrow, htail_eq]
    exact rowMultOfSegments_eq_optimalRowMult hp hp_odd seg hseg_eq
  rw [← walkOfRowMult_rowMult w, longestWalk]
  ext1
  rw [walkOfRowMult_edges, walkOfRowMult_edges, hrow_eq]

/-- **Theorem 4.6** (`\label{thm:longest_walk}`): For an odd prime `p`, there exists a unique
longest walk on $\mathcal{G}_p$, given by `longestWalk p hp hp_odd`. -/
theorem existsUnique_longest_walk {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    ∃! w : AdditiveResidueWalk p, ∀ w' : AdditiveResidueWalk p, w'.length ≤ w.length :=
  ⟨longestWalk p hp hp_odd, length_le_longestWalk hp hp_odd,
    fun _ hw ↦ eq_longestWalk_of_length_ge hp hp_odd (hw _)⟩

/-! ### Theorem 4.8: Unique largest $p$-core $p'$-partition -/

/-- The canonical largest $p$-core $p'$-partition for an odd prime `p`, constructed from
`optimalRowMult p hp`. -/
def largestPCorePPrime (p : ℕ) (hp : Nat.Prime p) (_hp_odd : p ≠ 2) : Σ n : ℕ, Nat.Partition n :=
  ofRowMult p (optimalRowMult p hp)

/-- Definitional formula for `largestPCorePPrime`. -/
theorem largestPCorePPrime_def (p : ℕ) (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    largestPCorePPrime p hp hp_odd = ofRowMult p (optimalRowMult p hp) :=
  rfl

/-- `largestPCorePPrime p hp hp_odd` is a $p$-core $p'$-partition. -/
theorem isPCorePPrime_largestPCorePPrime {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    IsPCorePPrime p (largestPCorePPrime p hp hp_odd).2 :=
  ⟨isCore_ofRowMult hp.pos _,
   (isPPrimePartition_ofRowMult_iff hp.two_le _).mpr (isValidRowMult_optimalRowMult hp hp_odd).2⟩

/-- `largestPCorePPrime p hp hp_odd` has all beads rightmost in their rows. -/
theorem isRightmostAbacus_largestPCorePPrime {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    IsRightmostAbacus p (largestPCorePPrime p hp hp_odd).2 :=
  isRightmost_ofRowMult p (optimalRowMult p hp)

private theorem rowMultOfSegments_replace {p i : ℕ} (hp : 3 ≤ p)
    (seg : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k)
    (hi : i ∈ Finset.Icc 2 (p - 2)) (s' : RecurrentSegment p i) :
    rowMultOfSegments p
        (fun k hk ↦ if hki : k = i then hki ▸ s' else seg k hk) (p - 2) =
      fun j ↦
        if j = i then
          rowMultOfSegments p seg (p - 2) i - (seg i hi).fstSteps + s'.fstSteps
        else if j = i + 1 then
          rowMultOfSegments p seg (p - 2) (i + 1) - (seg i hi).sndSteps + s'.sndSteps
        else rowMultOfSegments p seg (p - 2) j := by
  obtain ⟨hi2, hip2⟩ := Finset.mem_Icc.mp hi
  ext j
  by_cases hji : j = i
  · subst hji
    rw [rowMultOfSegments_mid _ _ hi, rowMultOfSegments_mid seg _ hi]
    simp only [↓reduceIte, ↓reduceDIte, show j - 1 ≠ j by omega, Nat.add_sub_cancel]
  · by_cases hji1 : j = i + 1
    · subst hji1
      simp only [hji, ↓reduceIte]
      by_cases hmid : i + 1 ∈ Finset.Icc 2 (p - 2)
      · rw [rowMultOfSegments_mid _ _ hmid, rowMultOfSegments_mid seg _ hmid]
        have hsub_mem : i + 1 - 1 ∈ Finset.Icc 2 (p - 2) := by
          simpa only [show i + 1 - 1 = i by omega] using hi
        simp only [show i + 1 ≠ i by omega, hsub_mem, ↓reduceDIte]
        have hsub : i + 1 - 1 = i := by omega
        have hseg_eq :
            (if hki : i + 1 - 1 = i then hki ▸ s' else seg (i + 1 - 1) hsub_mem) = s' := by
          rw [dite_eq_left_of_eq_true (eq_true hsub)]
        have hseg_sub : (seg (i + 1 - 1) hsub_mem).sndSteps = (seg i hi).sndSteps := by
          cases hsub; rfl
        rw [hseg_eq, hseg_sub, Nat.add_comm _ (seg (i + 1) hmid).fstSteps,
          Nat.add_sub_cancel_left, Nat.add_comm]
      · have hi_pred : i = p - 2 := by simp only [Finset.mem_Icc] at hmid; omega
        subst hi_pred
        rw [show p - 2 + 1 = p - 1 by omega, rowMultOfSegments_pred hp,
          rowMultOfSegments_pred hp]
        simp only [hi, ↓reduceDIte]
        rw [Nat.add_comm _ (p - 2), Nat.add_sub_cancel_left]
    · by_cases hj1 : j = 1
      · subst hj1
        rw [rowMultOfSegments_one, rowMultOfSegments_one]
        simp [show (1 : ℕ) ≠ i by omega, show i ≠ 0 by omega]
      · by_cases hj_mid : j ∈ Finset.Icc 2 (p - 2)
        · rw [rowMultOfSegments_mid _ _ hj_mid, rowMultOfSegments_mid seg _ hj_mid]
          simp only [hji, hji1, ↓reduceIte, ↓reduceDIte, show j - 1 ≠ i by omega]
        · by_cases hj_pred : j = p - 1
          · subst hj_pred
            rw [rowMultOfSegments_pred hp, rowMultOfSegments_pred hp]
            simp only [hji, hji1, ↓reduceIte, show p - 2 ≠ i by omega, ↓reduceDIte]
          · rw [rowMultOfSegments_other _ _ hj1 hj_mid hj_pred,
              rowMultOfSegments_other seg _ hj1 hj_mid hj_pred]
            simp [hji, hji1]

private theorem isValidRowMult_eq_optimalRowMult_of_maximal {p : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) {m : ℕ → ℕ} (hm : IsValidRowMult p m)
    (hmax : ∀ {m' : ℕ → ℕ}, IsValidRowMult p m' → (ofRowMult p m').1 ≤ (ofRowMult p m).1) :
    m = optimalRowMult p hp := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hlargest_m : ∀ (n' : ℕ) (μ' : Nat.Partition n'),
      IsPCorePPrime p μ' → n' ≤ (ofRowMult p m).1 := by
    intro n' μ' ⟨hcore', hpprime'⟩
    by_cases hrm' : IsRightmostAbacus p μ'
    · have hrec : (ofRowMult p (rowMult p μ')).1 = n' :=
        congrArg Sigma.fst (ofRowMult_rowMult hp.pos hcore' hrm')
      rw [← hrec]
      exact hmax (isValidRowMult_rowMult hp.two_le hcore' hpprime' hrm')
    · obtain ⟨n'', μ'', ⟨hcore'', hpprime''⟩, hrm'', hlt''⟩ :=
        exists_rightmost_gt_of_not_isRightmost hp.two_le hcore' hpprime' hrm'
      have hrec : (ofRowMult p (rowMult p μ'')).1 = n'' :=
        congrArg Sigma.fst (ofRowMult_rowMult hp.pos hcore'' hrm'')
      have hle'' : n'' ≤ (ofRowMult p m).1 := by
        rw [← hrec]
        exact hmax (isValidRowMult_rowMult hp.two_le hcore'' hpprime'' hrm'')
      omega
  have hrm_m : IsRightmostAbacus p (ofRowMult p m).2 := isRightmost_ofRowMult p m
  have hrow_m : rowMult p (ofRowMult p m).2 = m := by
    ext j; by_cases hj : j ∈ Finset.Ico 1 p
    · exact rowMult_ofRowMult hp.pos hj m
    · have h1 := (isValidRowMult_rowMult hp.two_le (isCore_ofRowMult hp.pos m)
        ((isPPrimePartition_ofRowMult_iff hp.two_le m).mpr hm.2) hrm_m).1 j hj
      have h2 := hm.1 j hj
      omega
  have hrec_m : IsPSubOneRecurrent p m := by
    rw [← hrow_m]
    exact isPSubOneRecurrent_of_isLargest hp hp_odd (isCore_ofRowMult hp.pos m)
      ((isPPrimePartition_ofRowMult_iff hp.two_le m).mpr hm.2) hrm_m hlargest_m
  obtain ⟨seg, tail, htail_le, hseg_eq⟩ :=
    exists_segments_of_isPSubOneRecurrent hp hp_odd hm hrec_m
  have htail_eq : tail = p - 2 := by
    by_contra hne
    have hlt_tail : tail < p - 2 := by omega
    have hvalid_new := isValidRowMult_rowMultOfSegments hp hp_odd seg (le_rfl : p - 2 ≤ p - 2)
    have hlt_card : (ofRowMult p m).1 <
        (ofRowMult p (rowMultOfSegments p seg (p - 2))).1 := by
      rw [hseg_eq]
      refine card_ofRowMult_lt_of_le_of_lt hp.two_le _ _ (fun j _ ↦ ?_)
        (Finset.mem_Ico.mpr ⟨Nat.sub_pos_of_lt hp.one_lt, Nat.sub_lt hp.pos zero_lt_one⟩) ?_
      · by_cases hj1 : j = 1
        · subst hj1; rw [rowMultOfSegments_one, rowMultOfSegments_one]
        · by_cases hj_mid : j ∈ Finset.Icc 2 (p - 2)
          · rw [rowMultOfSegments_mid _ _ hj_mid, rowMultOfSegments_mid _ _ hj_mid]
          · by_cases hj_pred : j = p - 1
            · subst hj_pred; rw [rowMultOfSegments_pred hp3, rowMultOfSegments_pred hp3]; omega
            · rw [rowMultOfSegments_other _ _ hj1 hj_mid hj_pred,
                rowMultOfSegments_other _ _ hj1 hj_mid hj_pred]
      · rw [rowMultOfSegments_pred hp3, rowMultOfSegments_pred hp3]; omega
    have := hmax hvalid_new
    omega
  have hseg_opt : ∀ i (hi : i ∈ Finset.Icc 2 (p - 2)), seg i hi = optimalSegment p i hp.pos := by
    intro i hi
    by_contra hne
    have hlen_lt : (seg i hi).length < (optimalSegment p i hp.pos).length := by
      by_contra hge
      exact hne (eq_optimalSegment_of_length_ge hp (not_lt.mp hge))
    obtain ⟨hi2, hip2⟩ := Finset.mem_Icc.mp hi
    let seg' : ∀ k ∈ Finset.Icc 2 (p - 2), RecurrentSegment p k := fun k hk ↦
      if hki : k = i then hki ▸ optimalSegment p i hp.pos else seg k hk
    have hvalid' := isValidRowMult_rowMultOfSegments hp hp_odd seg' (le_rfl : p - 2 ≤ p - 2)
    have hlt_card : (ofRowMult p m).1 < (ofRowMult p (rowMultOfSegments p seg' (p - 2))).1 := by
      rw [hseg_eq, htail_eq]
      have hmi : (seg i hi).fstSteps ≤ rowMultOfSegments p seg (p - 2) i := by
        rw [rowMultOfSegments_mid seg (p - 2) hi]
        omega
      have hmi1 : (seg i hi).sndSteps ≤ rowMultOfSegments p seg (p - 2) (i + 1) := by
        by_cases hmid : i + 1 ∈ Finset.Icc 2 (p - 2)
        · rw [rowMultOfSegments_mid seg (p - 2) hmid]
          have hsub_mem : i + 1 - 1 ∈ Finset.Icc 2 (p - 2) := by
            simpa only [show i + 1 - 1 = i by omega] using hi
          simp only [hsub_mem, ↓reduceDIte]
          have hsub : i + 1 - 1 = i := by omega
          have hseg_sub : (seg (i + 1 - 1) hsub_mem).sndSteps = (seg i hi).sndSteps := by
            cases hsub; rfl
          omega
        · have hi_pred : i = p - 2 := by simp only [Finset.mem_Icc] at hmid; omega
          subst hi_pred
          rw [show p - 2 + 1 = p - 1 by omega, rowMultOfSegments_pred hp3]
          simp only [hi, ↓reduceDIte]
          omega
      rw [rowMultOfSegments_replace hp3 seg hi (optimalSegment p i hp.pos)]
      exact card_ofRowMult_lt_of_segment_replace (by omega : 1 ≤ i) (by omega : i + 1 < p)
        (seg i hi).fstSteps_lt (seg i hi).sndSteps_lt
        (optimalSegment p i hp.pos).fstSteps_lt (optimalSegment p i hp.pos).sndSteps_lt
        (seg i hi).dvd_closed (optimalSegment p i hp.pos).dvd_closed
        hlen_lt (rowMultOfSegments p seg (p - 2)) hmi hmi1
    have := hmax hvalid'
    omega
  rw [hseg_eq, htail_eq]
  exact rowMultOfSegments_eq_optimalRowMult hp hp_odd seg hseg_opt

private theorem card_ofRowMult_le_largest_of_isValid {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {m : ℕ → ℕ} (hm : IsValidRowMult p m) :
    (ofRowMult p m).1 ≤ (largestPCorePPrime p hp hp_odd).1 ∧
      ((largestPCorePPrime p hp hp_odd).1 ≤ (ofRowMult p m).1 → m = optimalRowMult p hp) := by
  classical
  let F := (Finset.Ico 1 p).pi (fun _ ↦ Finset.range p)
  let G := F.filter fun f ↦
    IsValidRowMult p (fun j ↦ if hj : j ∈ Finset.Ico 1 p then f j hj else 0)
  have hm_mem : (fun j (hj : j ∈ Finset.Ico 1 p) ↦ m j) ∈ G := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_pi.mpr fun j hj ↦ Finset.mem_range.mpr ?_, ?_⟩
    · have := rowMult_le_pred_of_isValidRowMult hp hm hj
      have := hp.pos
      omega
    · convert hm using 1
      ext j
      split_ifs with hj
      · rfl
      · exact (hm.1 j hj).symm
  obtain ⟨f_max, hf_mem, hf_max⟩ :=
    Finset.exists_max_image G
      (fun f ↦ (ofRowMult p (fun j ↦ if hj : j ∈ Finset.Ico 1 p then f j hj else 0)).1)
      ⟨_, hm_mem⟩
  let m_max : ℕ → ℕ := fun j ↦ if hj : j ∈ Finset.Ico 1 p then f_max j hj else 0
  have hm_max_valid : IsValidRowMult p m_max := (Finset.mem_filter.mp hf_mem).2
  have hm_eq_canon : m = fun j ↦ if hj : j ∈ Finset.Ico 1 p then m j else 0 := by
    ext j; split_ifs with hj
    · rfl
    · exact hm.1 j hj
  have hm_le_max : (ofRowMult p m).1 ≤ (ofRowMult p m_max).1 := by
    rw [hm_eq_canon]
    exact hf_max _ hm_mem
  have hmax_all : ∀ {m' : ℕ → ℕ}, IsValidRowMult p m' →
      (ofRowMult p m').1 ≤ (ofRowMult p m_max).1 := by
    intro m' hm'
    have hm'_mem : (fun j (hj : j ∈ Finset.Ico 1 p) ↦ m' j) ∈ G := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_pi.mpr fun j hj ↦ Finset.mem_range.mpr ?_, ?_⟩
      · have := rowMult_le_pred_of_isValidRowMult hp hm' hj
        have := hp.pos
        omega
      · convert hm' using 1
        ext j
        split_ifs with hj
        · rfl
        · exact (hm'.1 j hj).symm
    have hm'_eq : m' = fun j ↦ if hj : j ∈ Finset.Ico 1 p then m' j else 0 := by
      ext j; split_ifs with hj
      · rfl
      · exact hm'.1 j hj
    rw [hm'_eq]
    exact hf_max _ hm'_mem
  have hm_max_eq_opt : m_max = optimalRowMult p hp :=
    isValidRowMult_eq_optimalRowMult_of_maximal hp hp_odd hm_max_valid hmax_all
  refine ⟨by rw [largestPCorePPrime, ← hm_max_eq_opt]; exact hm_le_max, fun hge ↦ ?_⟩
  have hge' : (ofRowMult p m_max).1 ≤ (ofRowMult p m).1 := by
    rw [hm_max_eq_opt]; exact hge
  exact isValidRowMult_eq_optimalRowMult_of_maximal hp hp_odd hm fun hm' ↦ (hmax_all hm').trans hge'

/-- Every $p$-core $p'$-partition `μ : Nat.Partition n` has size
`n ≤ (largestPCorePPrime p hp hp_odd).1`. -/
theorem card_le_largestPCorePPrime {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (n : ℕ) (μ : Nat.Partition n) (hpcore : IsPCorePPrime p μ) :
    n ≤ (largestPCorePPrime p hp hp_odd).1 := by
  by_cases hrm : IsRightmostAbacus p μ
  · have hrec : (ofRowMult p (rowMult p μ)).1 = n :=
      congrArg Sigma.fst (ofRowMult_rowMult hp.pos hpcore.1 hrm)
    rw [← hrec]
    exact (card_ofRowMult_le_largest_of_isValid hp hp_odd
      (isValidRowMult_rowMult hp.two_le hpcore.1 hpcore.2 hrm)).1
  · obtain ⟨n', μ', hpcore', hrm', hlt⟩ :=
      exists_rightmost_gt_of_not_isRightmost hp.two_le hpcore.1 hpcore.2 hrm
    have hrec : (ofRowMult p (rowMult p μ')).1 = n' :=
      congrArg Sigma.fst (ofRowMult_rowMult hp.pos hpcore'.1 hrm')
    have hle := (card_ofRowMult_le_largest_of_isValid hp hp_odd
      (isValidRowMult_rowMult hp.two_le hpcore'.1 hpcore'.2 hrm')).1
    rw [hrec] at hle
    omega

/-- Any $p$-core $p'$-partition `μ : Nat.Partition n` of size at least
`(largestPCorePPrime p hp hp_odd).1` equals `largestPCorePPrime p hp hp_odd`. -/
theorem eq_largestPCorePPrime_of_card_ge {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    {n : ℕ} {μ : Nat.Partition n} (hpcore : IsPCorePPrime p μ)
    (hge : (largestPCorePPrime p hp hp_odd).1 ≤ n) :
    (⟨n, μ⟩ : Σ m : ℕ, Nat.Partition m) = largestPCorePPrime p hp hp_odd := by
  have hrm : IsRightmostAbacus p μ := by
    by_contra hnot
    obtain ⟨n', μ', hpcore', _, hlt⟩ :=
      exists_rightmost_gt_of_not_isRightmost hp.two_le hpcore.1 hpcore.2 hnot
    have hle := card_le_largestPCorePPrime hp hp_odd n' μ' hpcore'
    omega
  have hrec := ofRowMult_rowMult hp.pos hpcore.1 hrm
  have hge' : (largestPCorePPrime p hp hp_odd).1 ≤ (ofRowMult p (rowMult p μ)).1 := by
    rw [hrec]; exact hge
  have hm_eq := (card_ofRowMult_le_largest_of_isValid hp hp_odd
    (isValidRowMult_rowMult hp.two_le hpcore.1 hpcore.2 hrm)).2 hge'
  rw [← hrec, hm_eq, largestPCorePPrime]

/-- **Theorem 4.8** (`\label{thm:largest_partition}`): For an odd prime `p`, there exists a unique
largest $p$-core $p'$-partition, namely `largestPCorePPrime p hp hp_odd`. -/
theorem existsUnique_largest_pCorePPrime {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    ∃! μ : Σ n : ℕ, Nat.Partition n,
      IsPCorePPrime p μ.2 ∧ ∀ (n' : ℕ) (μ' : Nat.Partition n'), IsPCorePPrime p μ' → n' ≤ μ.1 :=
  ⟨largestPCorePPrime p hp hp_odd,
    ⟨isPCorePPrime_largestPCorePPrime hp hp_odd, card_le_largestPCorePPrime hp hp_odd⟩,
    fun _ ⟨hpcore, hmax⟩ ↦
      eq_largestPCorePPrime_of_card_ge hp hp_odd hpcore
        (hmax _ _ (isPCorePPrime_largestPCorePPrime hp hp_odd))⟩

/-- Under the bijection `additiveResidueWalkEquivRightmostPartition` of Section 4.1, the unique
longest walk `longestWalk` corresponds to the unique largest $p$-core $p'$-partition
`largestPCorePPrime`. -/
@[simp]
theorem additiveResidueWalkEquivRightmostPartition_longestWalk {p : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    (additiveResidueWalkEquivRightmostPartition hp.two_le (longestWalk p hp hp_odd)).1 =
      largestPCorePPrime p hp hp_odd := by
  simp [additiveResidueWalkEquivRightmostPartition_apply, longestWalk, largestPCorePPrime_def,
    rowMult_walkOfRowMult]

/-! ### Corollary 4.9: Row-multiplicity symmetry of the unique largest $p$-core $p'$-partition -/

/-- **Corollary 4.9 (part 1)** (`\label{cor:row_multiplicity_symmetry}`): For an odd prime `p` and
`2 ≤ i ≤ p - 2`, the row multiplicities of `largestPCorePPrime p hp hp_odd` satisfy
`m_i = m_{p - i}`. -/
theorem rowMult_largestPCorePPrime_symm {p i : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hi2 : 2 ≤ i) (hip2 : i ≤ p - 2) :
    rowMult p (largestPCorePPrime p hp hp_odd).2 i =
      rowMult p (largestPCorePPrime p hp hp_odd).2 (p - i) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [largestPCorePPrime_def, rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩),
    rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
  rcases eq_or_lt_of_le (show 3 ≤ p by omega) with rfl | hp4
  · omega
  · have hi_mem : i ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨hi2, hip2⟩
    have hpi_mem : p - i ∈ Finset.Icc 2 (p - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [optimalRowMult, rowMultOfSegments_def, show i ≠ 1 by omega, show p - i ≠ 1 by omega,
      hi_mem, hpi_mem, ↓reduceDIte, ↓reduceIte]
    have hfirst :
        (if hi1 : i - 1 ∈ Finset.Icc 2 (p - 2) then (optimalSegment p (i - 1) hp.pos).sndSteps
          else 0) =
        (optimalSegment p (p - i) hp.pos).fstSteps := by
      split_ifs with hi1
      · obtain ⟨hi1_lo, hi1_hi⟩ := Finset.mem_Icc.mp hi1
        have hdual := optimalSegment_dual hp hp_odd hi1_lo (by omega : i - 1 ≤ p - 3)
        have hidx : p - 1 - (i - 1) = p - i := by omega
        calc (optimalSegment p (i - 1) hp.pos).sndSteps
          _ = ((optimalSegment p (i - 1) hp.pos).dual (by omega) hi1_lo (by omega)).fstSteps := rfl
          _ = (optimalSegment p (p - 1 - (i - 1)) hp.pos).fstSteps :=
            congrArg RecurrentSegment.fstSteps hdual
          _ = (optimalSegment p (p - i) hp.pos).fstSteps := by
            exact congrArg (fun k ↦ (optimalSegment p k hp.pos).fstSteps) hidx
      · have hi_eq2 : i = 2 := by simp only [Finset.mem_Icc] at hi1; omega
        subst hi_eq2
        exact (congrArg RecurrentSegment.fstSteps (optimalSegment_pred_two_eq_zero hp hp_odd)).symm
    have hsecond :
        (optimalSegment p i hp.pos).fstSteps =
        (if hpi1 : p - i - 1 ∈ Finset.Icc 2 (p - 2) then
          (optimalSegment p (p - i - 1) hp.pos).sndSteps else 0) := by
      split_ifs with hpi1
      · obtain ⟨hpi1_lo, hpi1_hi⟩ := Finset.mem_Icc.mp hpi1
        have hdual := optimalSegment_dual hp hp_odd hpi1_lo (by omega : p - i - 1 ≤ p - 3)
        have hidx : p - 1 - (p - i - 1) = i := by omega
        calc (optimalSegment p i hp.pos).fstSteps
          _ = (optimalSegment p (p - 1 - (p - i - 1)) hp.pos).fstSteps := by
            exact (congrArg (fun k ↦ (optimalSegment p k hp.pos).fstSteps) hidx).symm
          _ = ((optimalSegment p (p - i - 1) hp.pos).dual (by omega) hpi1_lo (by omega)).fstSteps :=
            (congrArg RecurrentSegment.fstSteps hdual).symm
          _ = (optimalSegment p (p - i - 1) hp.pos).sndSteps := rfl
      · have hi_pred : i = p - 2 := by simp only [Finset.mem_Icc] at hpi1; omega
        subst hi_pred
        exact congrArg RecurrentSegment.fstSteps (optimalSegment_pred_two_eq_zero hp hp_odd)
    omega

/-- **Corollary 4.9 (part 2)** (`\label{cor:row_multiplicity_symmetry}`): For an odd prime `p`,
the row multiplicities of `largestPCorePPrime p hp hp_odd` satisfy `m_1 = m_{p - 1} + 1`. -/
theorem rowMult_largestPCorePPrime_one_eq_succ {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    rowMult p (largestPCorePPrime p hp hp_odd).2 1 =
      rowMult p (largestPCorePPrime p hp hp_odd).2 (p - 1) + 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [largestPCorePPrime_def, rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩),
    rowMult_ofRowMult hp.pos (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
  have hnotmem : ¬(p - 1 ∈ Finset.Icc 2 (p - 2)) := by simp only [Finset.mem_Icc]; omega
  simp only [optimalRowMult, rowMultOfSegments_def, show p - 1 ≠ 1 by omega, hnotmem, ↓reduceIte,
    ↓reduceDIte]
  split_ifs with hjp2
  · rw [optimalSegment_pred_two_eq_zero hp hp_odd]
    simp only [RecurrentSegment.zero_sndSteps]
    omega
  · omega

end Papers.arxiv_2207_01824
