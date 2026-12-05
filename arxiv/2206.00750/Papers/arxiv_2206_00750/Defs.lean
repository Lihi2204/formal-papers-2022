module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.NumberTheory.Equidistribution.WeylCriterion
import Mathlib.Data.Nat.Find

/-!
# Core Definitions for Hofstadter Sequences, Mild-Signature Bases, and Circle Weyl Sums

This module defines the basic objects used throughout the formalization of Rodrigo Angelo's
*"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.hofstadterSeq`, `Papers.arxiv_2206_00750.hofstadterH`: the $d$-th
  generalized Hofstadter sequence $H_d(0) = 0$, $H_d(1) = 1$, $H_d(n) = n - H_d^{[d]}(n - 1)$,
  and Hofstadter's $H$ sequence ($d = 3$).
- `Papers.arxiv_2206_00750.genNarayana`, `Papers.arxiv_2206_00750.narayana`,
  `Papers.arxiv_2206_00750.genNarayanaShift`: the $d$-th generalized Narayana sequence
  ($a_{d, k} = k + 1$ for $k < d$, $a_{d, k + d} = a_{d, k + d - 1} + a_{d, k}$), Narayana's
  sequence ($d = 3$), and its right-shifted counterpart ($b_{d, 0} = 1$, $b_{d, k + 1} = a_{d, k}$).
- `Papers.arxiv_2206_00750.greatestBaseIdx`, `Papers.arxiv_2206_00750.greedyBase`,
  `Papers.arxiv_2206_00750.replacementSeq`, `Papers.arxiv_2206_00750.replacementSeqNat`,
  `Papers.arxiv_2206_00750.IsMildSignature`: greedy base-$a$ representations, integer and
  natural base-replacement sequences, and sequences of mild signature.
- `Papers.arxiv_2206_00750.empiricalCircleMeasure`, `Papers.arxiv_2206_00750.weylSum`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_iff_empiricalMeasure`,
  `Papers.arxiv_2206_00750.tendsto_haarAddCircle_iff_isEquidistributedModOne`: empirical
  probability measures on `UnitAddCircle` built from `TauCeti.Probability.empiricalMeasure`,
  bridges to `Real.IsEquidistributedModOne`, and normalized Weyl exponential sums (using
  `Real.distInt` throughout).

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`:

- Section 1: `hofstadterH`, `hofstadterSeq`.
- Section 3: `narayana`, `empiricalCircleMeasure`.
- Section 4: `IsMildSignature`, `greedyBase`, `replacementSeq`, `weylSum`.
- Section 8: `genNarayana`, `genNarayanaShift`, `isMildSignature_genNarayana`.

## Formalization Notes

None in this module (in Section 3 of `arXiv:2206.00750v1`, the inline prose list of Narayana
numbers skips $h_5 = 6$; `narayana` implements the exact defining recurrence $h_1 = 1, h_2 = 2,
h_3 = 3, h_k = h_{k-1} + h_{k-3}$).
-/

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2206_00750

/-! ### Generalized Hofstadter Sequences -/

/-- Bounded step helper iterating a bounded function `k` times starting from `n + 1`. -/
def boundedIter {B : ℕ} (step : ∀ m ≤ B, { y : ℕ // y ≤ m }) (n : ℕ) (hn : n ≤ B) :
    ℕ → { m : ℕ // m ≤ n }
  | 0 => ⟨n, le_rfl⟩
  | k + 1 =>
    let prev := boundedIter step n hn k
    let next := step prev.1 (le_trans prev.2 hn)
    ⟨next.1, le_trans next.2 prev.2⟩

/-- Auxiliary bounded recursion computing `hofstadterSeq d n` together with the bound
`hofstadterSeq d n ≤ n`. -/
def hofstadterSeqAux (d : ℕ) : (n : ℕ) → { m : ℕ // m ≤ n }
  | 0 => ⟨0, le_rfl⟩
  | 1 => ⟨1, le_rfl⟩
  | n + 2 =>
    let v := (boundedIter (fun m (_ : m ≤ n + 1) ↦ hofstadterSeqAux d m) (n + 1) le_rfl d).1
    ⟨n + 2 - v, Nat.sub_le (n + 2) v⟩

/-- The $d$-th generalized Hofstadter sequence $H_d : \mathbb{N} \to \mathbb{N}$, defined by
$H_d(0) = 0$, $H_d(1) = 1$, and $H_d(n) = n - H_d^{[d]}(n - 1)$ for $n \ge 2$. -/
def hofstadterSeq (d n : ℕ) : ℕ :=
  (hofstadterSeqAux d n).1

/-- Hofstadter's $H$ sequence ($d = 3$): $H(0) = 0$, $H(1) = 1$, and $H(n) = n - H(H(H(n - 1)))$
for $n \ge 2$. -/
def hofstadterH (n : ℕ) : ℕ :=
  hofstadterSeq 3 n

/-- Definitional formula for `hofstadterH`. -/
lemma hofstadterH_def (n : ℕ) : hofstadterH n = hofstadterSeq 3 n := rfl

@[simp]
lemma hofstadterSeq_zero (d : ℕ) : hofstadterSeq d 0 = 0 := by
  simp [hofstadterSeq, hofstadterSeqAux]

@[simp]
lemma hofstadterSeq_one (d : ℕ) : hofstadterSeq d 1 = 1 := by
  simp [hofstadterSeq, hofstadterSeqAux]

@[simp]
lemma hofstadterH_zero : hofstadterH 0 = 0 := hofstadterSeq_zero 3

@[simp]
lemma hofstadterH_one : hofstadterH 1 = 1 := hofstadterSeq_one 3

/-- Every term of `hofstadterSeq d` satisfies $H_d(n) \le n$. -/
theorem hofstadterSeq_le (d n : ℕ) : hofstadterSeq d n ≤ n :=
  (hofstadterSeqAux d n).2

/-- Every iterate of `hofstadterSeq d` satisfies $H_d^{[k]}(n) \le n$. -/
theorem hofstadterSeq_iterate_le (d k n : ℕ) : (hofstadterSeq d)^[k] n ≤ n := by
  induction k generalizing n with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (ih _) (hofstadterSeq_le d n)

private lemma boundedIter_hofstadterSeqAux (d n k : ℕ) :
    (boundedIter (fun m (_ : m ≤ n + 1) ↦ hofstadterSeqAux d m) (n + 1) le_rfl k).1 =
    (hofstadterSeq d)^[k] (n + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [boundedIter, Function.iterate_succ_apply', hofstadterSeq]
    exact congrArg (fun x ↦ (hofstadterSeqAux d x).1) ih

/-- Unfolding recurrence for `hofstadterSeq d` at arguments $n + 2 \ge 2$. -/
theorem hofstadterSeq_succ_succ (d n : ℕ) :
    hofstadterSeq d (n + 2) = n + 2 - (hofstadterSeq d)^[d] (n + 1) := by
  simp only [hofstadterSeq, hofstadterSeqAux, boundedIter_hofstadterSeqAux]

/-- Unfolding recurrence for Hofstadter's $H$ sequence at arguments $n + 2 \ge 2$. -/
theorem hofstadterH_succ_succ (n : ℕ) :
    hofstadterH (n + 2) = n + 2 - hofstadterH (hofstadterH (hofstadterH (n + 1))) := by
  rw [hofstadterH_def, hofstadterSeq_succ_succ]
  rfl

/-! ### Generalized Narayana Sequences -/

/-- The $d$-th generalized Narayana sequence ($0$-indexed), defined for $d \ge 1$ by
$a_{d, k} = k + 1$ for $k < d$ and $a_{d, k + d} = a_{d, k + d - 1} + a_{d, k}$.
For $d = 0$, defaults to $a_{0, k} = 1$. -/
def genNarayana : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | d' + 1, n + 1 =>
    if n + 1 < d' + 1 then n + 2
    else
      have : n + 1 - (d' + 1) < n + 1 := by omega
      genNarayana (d' + 1) n + genNarayana (d' + 1) (n + 1 - (d' + 1))

/-- The classical Narayana sequence ($d = 3$): $1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, \dots$. -/
def narayana (k : ℕ) : ℕ :=
  genNarayana 3 k

/-- Definitional formula for `narayana`. -/
lemma narayana_def (k : ℕ) : narayana k = genNarayana 3 k := rfl

/-- The right-shifted sequence $b_{d, 0} = 1$, $b_{d, k + 1} = a_{d, k}$ associated with
`genNarayana d`. -/
def genNarayanaShift (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => genNarayana d k

@[simp]
lemma genNarayanaShift_zero (d : ℕ) : genNarayanaShift d 0 = 1 := rfl

@[simp]
lemma genNarayanaShift_succ (d k : ℕ) : genNarayanaShift d (k + 1) = genNarayana d k := rfl

@[simp]
lemma genNarayana_zero (d : ℕ) : genNarayana d 0 = 1 := by
  cases d <;> rw [genNarayana]

lemma genNarayana_of_lt {d k : ℕ} (hk : k < d) : genNarayana d k = k + 1 := by
  cases d with
  | zero => omega
  | succ d' =>
    cases k with
    | zero => rw [genNarayana]
    | succ k' =>
      rw [genNarayana]
      simp [hk]

lemma genNarayana_add_self {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    genNarayana d (k + d) = genNarayana d (k + d - 1) + genNarayana d k := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k + (d' + 1) ≠ 0 by omega)
  have hnotlt : ¬ m + 1 < d' + 1 := by omega
  conv_lhs => rw [hm, genNarayana]
  simp only [hnotlt, ↓reduceIte]
  have hm1 : m = k + (d' + 1) - 1 := by omega
  have hm2 : m + 1 - (d' + 1) = k := by omega
  congr 1
  · rw [hm1]
  · rw [hm2]

@[simp] lemma narayana_zero : narayana 0 = 1 := by rw [narayana_def, genNarayana_zero]
@[simp] lemma narayana_one : narayana 1 = 2 := by rw [narayana_def, genNarayana_of_lt (by omega)]
@[simp] lemma narayana_two : narayana 2 = 3 := by rw [narayana_def, genNarayana_of_lt (by omega)]

lemma narayana_add_three (k : ℕ) :
    narayana (k + 3) = narayana (k + 2) + narayana k := by
  simpa [narayana_def] using genNarayana_add_self (d := 3) (by omega) k

/-- Every term of `genNarayana d` is strictly positive. -/
theorem genNarayana_pos (d k : ℕ) : 0 < genNarayana d k := by
  cases d with
  | zero => rw [genNarayana]; exact Nat.one_pos
  | succ d' =>
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => rw [genNarayana]; exact Nat.one_pos
      | succ m =>
        rw [genNarayana]
        split_ifs with hlt
        · exact Nat.succ_pos _
        · exact Nat.add_pos_left (ih m (Nat.lt_succ_self m)) _

/-- For $d \ge 1$, `genNarayana d` is strictly increasing. -/
theorem strictMono_genNarayana {d : ℕ} (hd : 1 ≤ d) : StrictMono (genNarayana d) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  by_cases hlt : k + 1 < d
  · rw [genNarayana_of_lt hlt, genNarayana_of_lt (by omega)]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, k + 1 = m + d := ⟨k + 1 - d, by omega⟩
    have hm1 : m + d - 1 = k := by omega
    rw [hm, genNarayana_add_self hd m, hm1]
    have hpos := genNarayana_pos d m
    omega

/-- Consecutive terms of `genNarayana d` satisfy $a_{d, k + 1} \le 2 a_{d, k}$ for $d \ge 1$. -/
theorem genNarayana_succ_le_two_mul {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    genNarayana d (k + 1) ≤ 2 * genNarayana d k := by
  by_cases hlt : k + 1 < d
  · rw [genNarayana_of_lt hlt, genNarayana_of_lt (by omega)]
    omega
  · obtain ⟨m, hm⟩ : ∃ m, k + 1 = m + d := ⟨k + 1 - d, by omega⟩
    have hm1 : m + d - 1 = k := by omega
    rw [hm, genNarayana_add_self hd m, hm1]
    have hmono := (strictMono_genNarayana hd).monotone (show m ≤ k by omega)
    omega

/-! ### Greedy Base-$a$ Representations and Mild Signatures -/

/-- The least index $k \in \mathbb{N}$ such that $n < a(k + 1)$ (defaulting to `0` if none exists).
When `StrictMono a`, `a 0 = 1`, and $1 \le n$, this is the unique index $k$ with
$a(k) \le n < a(k + 1)$. -/
noncomputable def greatestBaseIdx (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, n < a (k + 1) then Nat.find h else 0

/-- When `StrictMono a`, `greatestBaseIdx a n` satisfies `n < a (greatestBaseIdx a n + 1)`. -/
lemma lt_apply_greatestBaseIdx_succ {a : ℕ → ℕ} (ha : StrictMono a) (n : ℕ) :
    n < a (greatestBaseIdx a n + 1) := by
  classical
  have hex : ∃ k, n < a (k + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (ha.id_le (n + 1))⟩
  unfold greatestBaseIdx
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- When `StrictMono a`, `a 0 = 1`, and `1 ≤ n`, `a (greatestBaseIdx a n) ≤ n`. -/
lemma apply_greatestBaseIdx_le {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {n : ℕ} (hn : 1 ≤ n) : a (greatestBaseIdx a n) ≤ n := by
  classical
  have hex : ∃ k, n < a (k + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (ha.id_le (n + 1))⟩
  unfold greatestBaseIdx
  simp only [hex, ↓reduceDIte]
  by_cases h0 : Nat.find hex = 0
  · rw [h0, ha0]; exact hn
  · have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero h0
    have hnot : ¬ (n < a (Nat.find hex - 1 + 1)) :=
      Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)
    rw [Nat.sub_add_cancel hpos] at hnot
    exact Nat.not_lt.mp hnot

/-- Characterization of `greatestBaseIdx a n = k` for `1 ≤ n`. -/
lemma greatestBaseIdx_eq_iff {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {n k : ℕ} (hn : 1 ≤ n) :
    greatestBaseIdx a n = k ↔ a k ≤ n ∧ n < a (k + 1) := by
  constructor
  · rintro rfl
    exact ⟨apply_greatestBaseIdx_le ha ha0 hn, lt_apply_greatestBaseIdx_succ ha n⟩
  · rintro ⟨hle, hlt⟩
    refine le_antisymm ?_ ?_
    · by_contra hgt
      have h1 : k + 1 ≤ greatestBaseIdx a n := by omega
      have := le_trans (ha.monotone h1) (apply_greatestBaseIdx_le ha ha0 hn)
      omega
    · by_contra hlt'
      have h1 : greatestBaseIdx a n + 1 ≤ k := by omega
      have := lt_of_lt_of_le (lt_apply_greatestBaseIdx_succ ha n) (ha.monotone h1)
      omega

/-- Greedy representation of `n : ℕ` as a list of indices in base `a : ℕ → ℕ`, obtained by
repeatedly subtracting `a (greatestBaseIdx a m)` until reaching `0`. -/
noncomputable def greedyBase (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let k := greatestBaseIdx a (n + 1)
    if h : 0 < a k then
      have hlt_sub : n + 1 - a k < n + 1 := Nat.sub_lt (Nat.succ_pos n) h
      k :: greedyBase a (n + 1 - a k)
    else [k]

@[simp]
lemma greedyBase_zero (a : ℕ → ℕ) : greedyBase a 0 = [] := by
  rw [greedyBase]

/-- Unfolding formula for `greedyBase a n` when `StrictMono a`, `a 0 = 1`, and `1 ≤ n`. -/
lemma greedyBase_of_pos {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    {n : ℕ} (hn : 1 ≤ n) :
    greedyBase a n =
      greatestBaseIdx a n :: greedyBase a (n - a (greatestBaseIdx a n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hpos : 0 < a (greatestBaseIdx a (m + 1)) := by
    calc 0 < 1 := Nat.one_pos
      _ = a 0 := ha0.symm
      _ ≤ a (greatestBaseIdx a (m + 1)) := ha.monotone (Nat.zero_le _)
  rw [greedyBase]
  simp [hpos]

/-! ### Greedy Base Replacement Sequences -/

/-- Replacing each index `k` in `greedyBase a n` by `b k : ℤ` and summing produces the
base-replacement sequence $A(n)$ of Section 4 for arbitrary integer sequences $b : \mathbb{N} \to
\mathbb{Z}$. -/
noncomputable def replacementSeq (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((greedyBase a n).map b).sum

/-- Definitional formula for `replacementSeq`. -/
lemma replacementSeq_def (a : ℕ → ℕ) (b : ℕ → ℤ) (n : ℕ) :
    replacementSeq a b n = ((greedyBase a n).map b).sum := rfl

@[simp]
lemma replacementSeq_zero (a : ℕ → ℕ) (b : ℕ → ℤ) : replacementSeq a b 0 = 0 := by
  simp [replacementSeq_def]

/-- When `StrictMono a`, `a 0 = 1`, and `1 ≤ n`, `replacementSeq a b` decomposes at the top base
term `a k` (`k = greatestBaseIdx a n`). -/
lemma replacementSeq_of_pos {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (b : ℕ → ℤ) {n : ℕ} (hn : 1 ≤ n) :
    replacementSeq a b n =
      b (greatestBaseIdx a n) + replacementSeq a b (n - a (greatestBaseIdx a n)) := by
  rw [replacementSeq_def, greedyBase_of_pos ha ha0 hn]
  simp [replacementSeq_def]

/-- Natural-valued base-replacement sequence `((greedyBase a n).map b).sum` for `b : ℕ → ℕ`. -/
noncomputable def replacementSeqNat (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((greedyBase a n).map b).sum

/-- Definitional formula for `replacementSeqNat`. -/
lemma replacementSeqNat_def (a b : ℕ → ℕ) (n : ℕ) :
    replacementSeqNat a b n = ((greedyBase a n).map b).sum := rfl

@[simp]
lemma replacementSeqNat_zero (a b : ℕ → ℕ) : replacementSeqNat a b 0 = 0 := by
  simp [replacementSeqNat_def]

/-- Decomposition of `replacementSeqNat` at the top base term for `1 ≤ n`. -/
lemma replacementSeqNat_of_pos {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1)
    (b : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    replacementSeqNat a b n =
      b (greatestBaseIdx a n) + replacementSeqNat a b (n - a (greatestBaseIdx a n)) := by
  rw [replacementSeqNat_def, greedyBase_of_pos ha ha0 hn]
  simp [replacementSeqNat_def]

@[simp]
lemma intCast_replacementSeqNat (a b : ℕ → ℕ) (n : ℕ) :
    (replacementSeqNat a b n : ℤ) = replacementSeq a (fun k ↦ (b k : ℤ)) n := by
  simp [replacementSeqNat_def, replacementSeq_def, Function.comp_def]

@[simp]
lemma realCast_replacementSeqNat (a b : ℕ → ℕ) (n : ℕ) :
    (replacementSeqNat a b n : ℝ) = (replacementSeq a (fun k ↦ (b k : ℤ)) n : ℝ) := by
  rw [← Int.cast_natCast, intCast_replacementSeqNat]

/-- Every nonnegative integer equals the sum of `a k` over `k ∈ greedyBase a n`. -/
theorem sum_map_greedyBase {a : ℕ → ℕ} (ha : StrictMono a) (ha0 : a 0 = 1) (n : ℕ) :
    ((greedyBase a n).map a).sum = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      change replacementSeqNat a a (m + 1) = m + 1
      rw [replacementSeqNat_of_pos ha ha0 a (Nat.succ_pos m)]
      have hle := apply_greatestBaseIdx_le ha ha0 (Nat.succ_pos m)
      have hpos : 0 < a (greatestBaseIdx a (m + 1)) := by
        calc 0 < 1 := Nat.one_pos
          _ = a 0 := ha0.symm
          _ ≤ a (greatestBaseIdx a (m + 1)) := ha.monotone (Nat.zero_le _)
      change a (greatestBaseIdx a (m + 1)) +
        ((greedyBase a (m + 1 - a (greatestBaseIdx a (m + 1)))).map a).sum = m + 1
      rw [ih _ (Nat.sub_lt (Nat.succ_pos m) hpos), Nat.add_sub_of_le hle]

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ has *mild signature* (Section 4) if $a_0 = 1$,
$a$ is strictly increasing, there exist $r, s > 1$ with $r a_n < a_{n+1} < s a_n$ for all $n$,
and there exists $L \in \mathbb{N}$ such that for every $n$ the greedy representation of
$a_{n+1} - a_n$ (using earlier terms $a_0, \dots, a_n$) involves only indices $i$ with
$n + 1 \le i + L$. -/
structure IsMildSignature (a : ℕ → ℕ) : Prop where
  /-- Initial value $a_0 = 1$. -/
  zero_eq_one : a 0 = 1
  /-- Strict monotonicity $a_n < a_{n+1}$. -/
  strictMono : StrictMono a
  /-- Existence of geometric growth rates $1 < r, s$ with $r a_n < a_{n+1} < s a_n$. -/
  exists_growth_rates :
    ∃ r s : ℝ, 1 < r ∧ 1 < s ∧
      ∀ n : ℕ, r * (a n : ℝ) < (a (n + 1) : ℝ) ∧ (a (n + 1) : ℝ) < s * (a n : ℝ)
  /-- Existence of a uniform greedy signature lookback window $L$ for decomposing
  $a_{n+1} - a_n$ into earlier terms $a_i$ ($n + 1 \le i + L$). -/
  exists_sig_window :
    ∃ L : ℕ, ∀ n i : ℕ, i ∈ greedyBase a (a (n + 1) - a n) → n + 1 ≤ i + L

/-- Exponential base sequences $a_k = b^k$ ($b \ge 2$) have mild signature. -/
theorem isMildSignature_pow {b : ℕ} (hb : 2 ≤ b) : IsMildSignature (fun k ↦ b ^ k) := by
  have ha : StrictMono (fun k ↦ b ^ k) :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)
  refine
    { zero_eq_one := pow_zero b
      strictMono := ha
      exists_growth_rates := ?_
      exists_sig_window := ?_ }
  · refine ⟨(b : ℝ) - 1 / 2, (b : ℝ) + 1, ?_, ?_, fun n ↦ ⟨?_, ?_⟩⟩
    · have : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
      linarith
    · have : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
      linarith
    · have hpos : (0 : ℝ) < (b ^ n : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) n)
      have hbR : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
      have hcast : ((b ^ (n + 1) : ℕ) : ℝ) = ((b ^ n : ℕ) : ℝ) * (b : ℝ) := by
        rw [pow_succ, Nat.cast_mul]
      rw [hcast]
      nlinarith
    · have hpos : (0 : ℝ) < (b ^ n : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) n)
      have hbR : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb
      have hcast : ((b ^ (n + 1) : ℕ) : ℝ) = ((b ^ n : ℕ) : ℝ) * (b : ℝ) := by
        rw [pow_succ, Nat.cast_mul]
      rw [hcast]
      nlinarith
  · refine ⟨1, fun n i hi ↦ ?_⟩
    have hpos_n : 0 < b ^ n := pow_pos (by omega) n
    have hmul : ∀ c : ℕ, c < b → i ∈ greedyBase (fun k ↦ b ^ k) (c * b ^ n) → i = n := by
      intro c
      induction c with
      | zero =>
        intro _ hc
        rw [zero_mul, greedyBase_zero] at hc
        cases hc
      | succ c ih =>
        intro hcb hc
        have hpos_m : 1 ≤ (c + 1) * b ^ n := Nat.mul_pos (Nat.succ_pos c) hpos_n
        have hidx : greatestBaseIdx (fun k ↦ b ^ k) ((c + 1) * b ^ n) = n :=
          (greatestBaseIdx_eq_iff ha (pow_zero b) hpos_m).mpr
            ⟨Nat.le_mul_of_pos_left _ (Nat.succ_pos c),
              by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right hcb hpos_n⟩
        rw [greedyBase_of_pos ha (pow_zero b) hpos_m, hidx,
          show (c + 1) * b ^ n - b ^ n = c * b ^ n by rw [Nat.succ_mul, Nat.add_sub_cancel]] at hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · rfl
        · exact ih (by omega) hc'
    have hdiff_eq : b ^ (n + 1) - b ^ n = (b - 1) * b ^ n := by rw [pow_succ', Nat.sub_mul, one_mul]
    rw [hdiff_eq] at hi
    have := hmul (b - 1) (by omega) hi
    omega

/-- For every $d \ge 1$, the generalized Narayana sequence `genNarayana d` has mild signature. -/
theorem isMildSignature_genNarayana {d : ℕ} (hd : 1 ≤ d) :
    IsMildSignature (genNarayana d) := by
  have hmono : StrictMono (genNarayana d) := strictMono_genNarayana hd
  have h2 : ∀ k, genNarayana d (k + 1) ≤ 2 * genNarayana d k :=
    genNarayana_succ_le_two_mul hd
  have hpow : ∀ m k, genNarayana d (k + m) ≤ 2 ^ m * genNarayana d k := by
    intro m k
    induction m with
    | zero => simp
    | succ m ih =>
      calc genNarayana d (k + (m + 1)) = genNarayana d (k + m + 1) := by ring_nf
        _ ≤ 2 * genNarayana d (k + m) := h2 (k + m)
        _ ≤ 2 * (2 ^ m * genNarayana d k) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) * genNarayana d k := by ring
  refine
    { zero_eq_one := genNarayana_zero d
      strictMono := hmono
      exists_growth_rates := ?_
      exists_sig_window := ?_ }
  · refine ⟨1 + (1 : ℝ) / (2 : ℝ) ^ (d + 1), 3, ?_, by norm_num, fun n ↦ ⟨?_, ?_⟩⟩
    · linarith [show (0 : ℝ) < (1 : ℝ) / (2 : ℝ) ^ (d + 1) by positivity]
    · by_cases hlt : n + 1 < d
      · rw [genNarayana_of_lt (by omega), genNarayana_of_lt hlt]
        have hnd : (n : ℝ) + 1 < (2 : ℝ) ^ (d + 1) := by
          have h1 : n + 1 ≤ d + 1 := by omega
          have h2d : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
          have : ((n + 1 : ℕ) : ℝ) < ((2 ^ (d + 1) : ℕ) : ℝ) :=
            Nat.cast_lt.mpr (lt_of_le_of_lt h1 h2d)
          simpa using this
        have hdiv : (1 : ℝ) / (2 : ℝ) ^ (d + 1) * ((n : ℝ) + 1) < 1 := by
          rw [one_div_mul_eq_div, div_lt_one (by positivity)]
          exact hnd
        push_cast
        rw [add_mul, one_mul]
        linarith
      · obtain ⟨m, hm⟩ : ∃ m, n + 1 = m + d := ⟨n + 1 - d, by omega⟩
        have hm1 : m + d - 1 = n := by omega
        have hrec : genNarayana d (n + 1) = genNarayana d n + genNarayana d m := by
          rw [hm, genNarayana_add_self hd m, hm1]
        have hbound : genNarayana d n ≤ 2 ^ d * genNarayana d m := by
          have hnd : n = m + (d - 1) := by omega
          calc genNarayana d n = genNarayana d (m + (d - 1)) := by rw [hnd]
            _ ≤ 2 ^ (d - 1) * genNarayana d m := hpow (d - 1) m
            _ ≤ 2 ^ d * genNarayana d m :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le d 1))
        have hpos_m : (0 : ℝ) < (genNarayana d m : ℝ) := Nat.cast_pos.mpr (genNarayana_pos d m)
        have hboundR : (genNarayana d n : ℝ) ≤ (2 : ℝ) ^ d * (genNarayana d m : ℝ) := by
          exact_mod_cast hbound
        have hrecR :
            (genNarayana d (n + 1) : ℝ) = (genNarayana d n : ℝ) + (genNarayana d m : ℝ) := by
          exact_mod_cast hrec
        have hdiv : (1 : ℝ) / (2 : ℝ) ^ (d + 1) * (genNarayana d n : ℝ) ≤
            (1 / 2 : ℝ) * (genNarayana d m : ℝ) := by
          rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ (d + 1) = 2 * (2 : ℝ) ^ d := by ring
          nlinarith
        rw [hrecR, add_mul, one_mul]
        linarith
    · have hpos : (0 : ℝ) < (genNarayana d n : ℕ) := Nat.cast_pos.mpr (genNarayana_pos d n)
      have hle : (genNarayana d (n + 1) : ℝ) ≤ 2 * (genNarayana d n : ℝ) := by
        exact_mod_cast h2 n
      linarith
  · refine ⟨d, fun n i hi ↦ ?_⟩
    have ha0 : genNarayana d 0 = 1 := genNarayana_zero d
    by_cases hlt : n + 1 < d
    · rw [genNarayana_of_lt (d := d) hlt, genNarayana_of_lt (d := d) (by omega : n < d),
        show n + 1 + 1 - (n + 1) = 1 by omega] at hi
      have hidx1 : greatestBaseIdx (genNarayana d) 1 = 0 :=
        (greatestBaseIdx_eq_iff hmono ha0 le_rfl).mpr ⟨by rw [ha0],
          calc 1 = genNarayana d 0 := ha0.symm
            _ < genNarayana d (0 + 1) := hmono (Nat.lt_succ_self 0)⟩
      rw [greedyBase_of_pos hmono ha0 le_rfl, hidx1, ha0, Nat.sub_self, greedyBase_zero] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      omega
    · obtain ⟨m, hm⟩ : ∃ m, n + 1 = m + d := ⟨n + 1 - d, by omega⟩
      have hrec : genNarayana d (n + 1) = genNarayana d n + genNarayana d m := by
        rw [hm, genNarayana_add_self hd m, show m + d - 1 = n by omega]
      rw [show genNarayana d (n + 1) - genNarayana d n = genNarayana d m by omega] at hi
      have hpos_m : 1 ≤ genNarayana d m := genNarayana_pos d m
      have hidx_m : greatestBaseIdx (genNarayana d) (genNarayana d m) = m :=
        (greatestBaseIdx_eq_iff hmono ha0 hpos_m).mpr ⟨le_rfl, hmono (Nat.lt_succ_self m)⟩
      rw [greedyBase_of_pos hmono ha0 hpos_m, hidx_m, Nat.sub_self, greedyBase_zero] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      omega

/-! ### Empirical Circle Measures and Weyl Sums -/

/-- The empirical probability measure $\mu_n = \frac{1}{n} \sum_{j=0}^{n-1} \delta(\mathrm{seq}(j)
\bmod 1)$ on `UnitAddCircle`, defined directly from `TauCeti.Probability.empiricalMeasure` for
$n \ge 1$ (and $\delta_0$ at $n = 0$). -/
noncomputable def empiricalCircleMeasure (seq : ℕ → ℝ) : ℕ → ProbabilityMeasure UnitAddCircle
  | 0 => (Measure.dirac (0 : UnitAddCircle)).toProbabilityMeasure
  | n + 1 => TauCeti.Probability.empiricalMeasure (fun j ↦ (seq j : UnitAddCircle)) n

@[simp]
lemma empiricalCircleMeasure_zero (seq : ℕ → ℝ) :
    empiricalCircleMeasure seq 0 = (Measure.dirac (0 : UnitAddCircle)).toProbabilityMeasure := rfl

@[simp]
lemma empiricalCircleMeasure_succ (seq : ℕ → ℝ) (n : ℕ) :
    empiricalCircleMeasure seq (n + 1) =
      TauCeti.Probability.empiricalMeasure (fun j ↦ (seq j : UnitAddCircle)) n := rfl

/-- Convergence of `empiricalCircleMeasure seq` is equivalent to convergence of
`TauCeti.Probability.empiricalMeasure (fun j ↦ (seq j : UnitAddCircle))`. -/
theorem tendsto_empiricalCircleMeasure_iff_empiricalMeasure (seq : ℕ → ℝ)
    (μ : ProbabilityMeasure UnitAddCircle) :
    Tendsto (empiricalCircleMeasure seq) atTop (𝓝 μ) ↔
      Tendsto (TauCeti.Probability.empiricalMeasure (fun j ↦ (seq j : UnitAddCircle)))
        atTop (𝓝 μ) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [empiricalCircleMeasure_succ]

/-- Normalized $n$-th Weyl exponential sum $\frac{1}{n} \sum_{j=0}^{n-1} e(\mathrm{seq}(j))$
(returning `0` at `n = 0`). -/
noncomputable def weylSum (seq : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0
  else (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, fourier 1 ((seq j : ℝ) : UnitAddCircle)

@[simp]
lemma weylSum_zero (seq : ℕ → ℝ) : weylSum seq 0 = 0 := by
  simp [weylSum]

lemma weylSum_of_ne_zero (seq : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    weylSum seq n =
      (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, fourier 1 ((seq j : ℝ) : UnitAddCircle) := by
  simp [weylSum, hn]

lemma norm_weylSum_le_one (seq : ℕ → ℝ) (n : ℕ) : ‖weylSum seq n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weylSum_of_ne_zero seq hn, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ j ∈ Finset.range n, fourier 1 ((seq j : ℝ) : UnitAddCircle)‖ ≤ n := by
      calc ‖∑ j ∈ Finset.range n, fourier 1 ((seq j : ℝ) : UnitAddCircle)‖
        _ ≤ ∑ j ∈ Finset.range n, ‖fourier 1 ((seq j : ℝ) : UnitAddCircle)‖ :=
          norm_sum_le _ _
        _ = ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [fourier_apply, Circle.norm_coe]
        _ = n := by simp
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [inv_mul_le_iff₀ hpos]
    linarith

/-- For $n \ge 1$, the $d$-th Fourier moment of `empiricalCircleMeasure seq n` equals
`weylSum (fun j ↦ (d : ℝ) * seq j) n`. -/
theorem integral_fourier_empiricalCircleMeasure (seq : ℕ → ℝ) (d : ℤ) {n : ℕ} (hn : n ≠ 0) :
    ∫ x, fourier d x ∂(empiricalCircleMeasure seq n : Measure UnitAddCircle) =
      weylSum (fun j ↦ (d : ℝ) * seq j) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [empiricalCircleMeasure_succ,
    TauCeti.Probability.integral_empiricalMeasure
      ((map_continuous (fourier d)).stronglyMeasurable),
    weylSum_of_ne_zero _ (Nat.succ_ne_zero m), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, one_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  congr 1
  push_cast
  ring

/-- For $n \ge 1$, integrating any continuous real function `f : C(UnitAddCircle, ℝ)` against
`empiricalCircleMeasure seq n` averages `f (seq j)` over `j < n`. -/
theorem integral_empiricalCircleMeasure_continuous (seq : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0)
    (f : C(UnitAddCircle, ℝ)) :
    ∫ x, f x ∂(empiricalCircleMeasure seq n : Measure UnitAddCircle) =
      ((1 : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.range n, f ((seq j : ℝ) : UnitAddCircle) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [empiricalCircleMeasure_succ,
    TauCeti.Probability.integral_empiricalMeasure f.continuous.stronglyMeasurable,
    smul_eq_mul, one_div]

private lemma stdExp_eq_fourier_one (x : ℝ) :
    CircleMethod.stdExp x = fourier 1 (x : UnitAddCircle) := by
  rw [CircleMethod.stdExp_def, fourier_coe_apply]
  simp

/-- Weak convergence of `empiricalCircleMeasure seq` to Haar probability on `UnitAddCircle` is
equivalent to `Real.IsEquidistributedModOne seq`. -/
theorem tendsto_haarAddCircle_iff_isEquidistributedModOne (seq : ℕ → ℝ) :
    Tendsto (empiricalCircleMeasure seq) atTop (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) ↔
      Real.IsEquidistributedModOne seq := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_haarAddCircle_iff]
  simp_rw [Real.isEquidistributedModOne_iff_tendsto_stdExp_int]
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  have hshift : ∀ n : ℕ, 1 ≤ n →
      ‖((n + 1 : ℕ) : ℂ)⁻¹ *
          ∑ j ∈ Finset.range (n + 1), CircleMethod.stdExp ((d : ℝ) * seq j) -
        (n : ℂ)⁻¹ *
          ∑ j ∈ Finset.Icc 1 n, CircleMethod.stdExp ((d : ℝ) * seq j)‖ ≤
      2 / ((n : ℝ) + 1) := by
    intro n hn
    set u : ℕ → ℂ := fun j ↦ CircleMethod.stdExp ((d : ℝ) * seq j)
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), u j = u 0 + ∑ j ∈ Finset.Icc 1 n, u j := by
      rw [hsplit, Finset.sum_insert (by simp)]
    have hrewrite :
        ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (n + 1), u j -
          (n : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, u j =
        ((n + 1 : ℕ) : ℂ)⁻¹ * u 0 +
          (((n + 1 : ℕ) : ℂ)⁻¹ - (n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n, u j := by
      rw [hsum_eq]
      ring
    rw [hrewrite]
    have hu0 : ‖((n + 1 : ℕ) : ℂ)⁻¹ * u 0‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, CircleMethod.norm_stdExp, mul_one, one_div]
      push_cast
      rfl
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hcoeff : ‖((n + 1 : ℕ) : ℂ)⁻¹ - (n : ℂ)⁻¹‖ = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      have hsub : ((n + 1 : ℕ) : ℂ)⁻¹ - (n : ℂ)⁻¹ =
          -(((n : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ)⁻¹ := by
        have h1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have h2 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [h1, h2]
        ring
      rw [hsub, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    have hsum_le : ‖∑ j ∈ Finset.Icc 1 n, u j‖ ≤ (n : ℝ) := by
      calc ‖∑ j ∈ Finset.Icc 1 n, u j‖
        _ ≤ ∑ j ∈ Finset.Icc 1 n, ‖u j‖ := norm_sum_le _ _
        _ = ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by simp [u]
        _ = (n : ℝ) := by simp
    have hbound2 : ‖(((n + 1 : ℕ) : ℂ)⁻¹ - (n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n, u j‖ ≤
        1 / ((n : ℝ) + 1) := by
      rw [norm_mul, hcoeff]
      calc (1 / ((n : ℝ) * ((n : ℝ) + 1))) * ‖∑ j ∈ Finset.Icc 1 n, u j‖
        _ ≤ (1 / ((n : ℝ) * ((n : ℝ) + 1))) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 / ((n : ℝ) + 1) := by field_simp [hn_pos.ne']
    have htri := norm_add_le (((n + 1 : ℕ) : ℂ)⁻¹ * u 0)
      ((((n + 1 : ℕ) : ℂ)⁻¹ - (n : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 1 n, u j)
    linarith [show 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) by ring]
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (n + 1), CircleMethod.stdExp ((d : ℝ) * seq j) -
      (n : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 1 n, CircleMethod.stdExp ((d : ℝ) * seq j))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htwo : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      htwo (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, hshift⟩)
  have heq : (fun n : ℕ ↦
      ∫ x, fourier d x ∂(empiricalCircleMeasure seq (n + 1) : Measure UnitAddCircle)) =
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), CircleMethod.stdExp ((d : ℝ) * seq j)) := by
    ext n
    rw [integral_fourier_empiricalCircleMeasure _ d (Nat.succ_ne_zero n),
      weylSum_of_ne_zero _ (Nat.succ_ne_zero n), one_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stdExp_eq_fourier_one]
  rw [heq]
  constructor
  · intro h
    have h' := h.sub hdiff_zero
    simpa only [sub_zero, sub_sub_cancel] using h'
  · intro h
    have h' := h.add hdiff_zero
    simpa only [add_zero, add_sub_cancel] using h'

end Papers.arxiv_2206_00750
