/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Regular Partitions, Glaisher's Theorem, and the Little Glaisher Theorem

Formalization of Section 1 (Introduction and main theorem statements) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`
(`main.tex`).

For positive integers $k$ and $l$, a $(k, l)$-regular partition of $n$ is a partition whose parts
are not divisible by $k$ and each occur strictly fewer than $l$ times. We establish the core
API on `Nat.Partition n`, convergence of `QAnalogue.qPochhammer` products to Euler's pentagonal
series in `PowerSeries.WithPiTopology`, Glaisher's equinumerosity theorem together with its
denominator-free and ratio generating-series identities, and the Little Glaisher theorem showing
equinumerosity of $(k, l)$-regular and $(l, k)$-regular partitions.

## Main declarations

* **Regular partitions**:
  `Papers.arxiv_2207_12366.IsRegularPartition`,
  `Papers.arxiv_2207_12366.isRegularPartition_def`,
  `Papers.arxiv_2207_12366.isRegularPartition_iff`,
  `Papers.arxiv_2207_12366.instDecidableIsRegularPartition`,
  `Papers.arxiv_2207_12366.regularPartitions`,
  `Papers.arxiv_2207_12366.regularPartitions_def`,
  `Papers.arxiv_2207_12366.mem_regularPartitions`,
  `Papers.arxiv_2207_12366.mem_regularPartitions_iff_count`,
  `Papers.arxiv_2207_12366.regularPartitions_zero`,
  `Papers.arxiv_2207_12366.regularPartitions_zero_left`,
  `Papers.arxiv_2207_12366.regularPartitions_zero_right`,
  `Papers.arxiv_2207_12366.regularPartitions_one_left`,
  `Papers.arxiv_2207_12366.regularPartitions_one_right`,
  `Papers.arxiv_2207_12366.restricted_not_two_dvd_eq_odds`,
  `Papers.arxiv_2207_12366.regularPartitions_two_two`,
  `Papers.arxiv_2207_12366.regularPartitions_subset_distincts`,
  `Papers.arxiv_2207_12366.mem_regularPartitions_two_right_iff`.
* **$q$-Pochhammer and generating series**:
  `Papers.arxiv_2207_12366.hasProd_one_sub_X_pow_mul`,
  `Papers.arxiv_2207_12366.tendsto_qPochhammer_pentagonalSeries`,
  `Papers.arxiv_2207_12366.tendsto_qPochhammer_expand_pentagonalSeries`,
  `Papers.arxiv_2207_12366.restrictedSeries`,
  `Papers.arxiv_2207_12366.countRestrictedSeries`,
  `Papers.arxiv_2207_12366.regularPartitionsSeries` (with `_def`, `coeff_*`, `constantCoeff_*`,
  `map_*`).
* **Glaisher's theorem**:
  `Papers.arxiv_2207_12366.glaisher_partition_card_eq`,
  `Papers.arxiv_2207_12366.restrictedSeries_eq_countRestrictedSeries`,
  `Papers.arxiv_2207_12366.hasProd_restrictedSeries`,
  `Papers.arxiv_2207_12366.hasProd_countRestrictedSeries`,
  `Papers.arxiv_2207_12366.countRestrictedSeries_mul_pentagonalSeries`,
  `Papers.arxiv_2207_12366.restrictedSeries_mul_pentagonalSeries`,
  `Papers.arxiv_2207_12366.restrictedSeries_eq_expand_mul_ringInverse`,
  `Papers.arxiv_2207_12366.restrictedSeries_eq_tprod_div`,
  `Papers.arxiv_2207_12366.countRestrictedSeries_eq_tprod_div`.
* **Little Glaisher theorem and witnesses**:
  `Papers.arxiv_2207_12366.hasProd_regularPartitionsSeries`,
  `Papers.arxiv_2207_12366.regularPartitionsSeries_mul_pentagonalSeries_mul_expand`,
  `Papers.arxiv_2207_12366.little_glaisher_series`,
  `Papers.arxiv_2207_12366.little_glaisher`,
  `Papers.arxiv_2207_12366.regularPartitionsSeries_eq_tprod_div`,
  `Papers.arxiv_2207_12366.regularPartitions_four_two_three`,
  `Papers.arxiv_2207_12366.regularPartitions_four_three_two`,
  `Papers.arxiv_2207_12366.card_regularPartitions_four_two_three`,
  `Papers.arxiv_2207_12366.card_regularPartitions_four_three_two`,
  `Papers.arxiv_2207_12366.little_glaisher_witness_four`,
  `Papers.arxiv_2207_12366.card_regularPartitions_five_two_three`,
  `Papers.arxiv_2207_12366.card_regularPartitions_five_three_two`,
  `Papers.arxiv_2207_12366.little_glaisher_not_hold_zero`.

## Source correspondence

Corresponds to Section 1 (`lines 97-136`) of `main.tex`:

* Lines 111-112 (Glaisher's $k$-regular and $k$-strict partitions):
  `Papers.arxiv_2207_12366.IsRegularPartition`,
  `Papers.arxiv_2207_12366.regularPartitions`,
  `Papers.arxiv_2207_12366.restricted_not_two_dvd_eq_odds`,
  `Papers.arxiv_2207_12366.regularPartitions_two_two`.
* `\label{theo:glaisher}` (lines 114-120):
  `Papers.arxiv_2207_12366.glaisher_partition_card_eq`,
  `Papers.arxiv_2207_12366.restrictedSeries_eq_countRestrictedSeries`,
  `Papers.arxiv_2207_12366.hasProd_restrictedSeries`,
  `Papers.arxiv_2207_12366.hasProd_countRestrictedSeries`,
  `Papers.arxiv_2207_12366.countRestrictedSeries_mul_pentagonalSeries`,
  `Papers.arxiv_2207_12366.restrictedSeries_mul_pentagonalSeries`,
  `Papers.arxiv_2207_12366.restrictedSeries_eq_expand_mul_ringInverse`,
  `Papers.arxiv_2207_12366.restrictedSeries_eq_tprod_div`,
  `Papers.arxiv_2207_12366.countRestrictedSeries_eq_tprod_div`.
* Line 124 ($(k, l)$-regular partitions):
  `Papers.arxiv_2207_12366.IsRegularPartition`,
  `Papers.arxiv_2207_12366.regularPartitions`,
  `Papers.arxiv_2207_12366.mem_regularPartitions_iff_count`.
* `\label{theo:main}` (lines 126-132, Little Glaisher theorem):
  `Papers.arxiv_2207_12366.hasProd_regularPartitionsSeries`,
  `Papers.arxiv_2207_12366.regularPartitionsSeries_mul_pentagonalSeries_mul_expand`,
  `Papers.arxiv_2207_12366.little_glaisher_series`,
  `Papers.arxiv_2207_12366.little_glaisher`,
  `Papers.arxiv_2207_12366.regularPartitionsSeries_eq_tprod_div`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open PowerSeries (X)
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Private Helpers -/

private theorem card_eq_one_zero (s : Finset (Partition 0)) (h : default ∈ s) : s.card = 1 := by
  have hs : s = {default} := by
    ext q
    simp [Subsingleton.elim q default, h]
  rw [hs, Finset.card_singleton]

private theorem exists_mem_parts_of_pos {n : ℕ} (hn : 0 < n) (p : Partition n) :
    ∃ i, i ∈ p.parts := by
  apply Multiset.exists_mem_of_ne_zero
  intro hzero
  have hsum := p.parts_sum
  rw [hzero, Multiset.sum_zero] at hsum
  omega

private theorem continuous_expand {R : Type*} [CommRing R] [TopologicalSpace R]
    (p : ℕ) (hp : p ≠ 0) :
    Continuous (PowerSeries.expand p hp : R⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]
  intro f
  rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  simp_rw [PowerSeries.coeff_expand]
  split_ifs
  · exact (PowerSeries.WithPiTopology.continuous_coeff R (d / p)).continuousAt.tendsto
  · exact tendsto_const_nhds

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem ringInverse_eq_inv_of_isUnit {K : Type*} [Field K] {u : K⟦X⟧} (hu : IsUnit u) :
    Ring.inverse u = u⁻¹ := by
  have hu0 : PowerSeries.constantCoeff u ≠ 0 :=
    (PowerSeries.isUnit_constantCoeff u hu).ne_zero
  exact eq_ringInverse_of_mul_eq_one (PowerSeries.inv_mul_cancel u hu0)

private theorem constantCoeff_pentagonalSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (PowerSeries.pentagonalSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    show (0 : ℕ) = pentagonal 0 by simp [pentagonal_def],
    PowerSeries.coeff_pentagonalSeries_pentagonal]
  simp

private theorem isUnit_pentagonalSeries (R : Type*) [CommRing R] :
    IsUnit (PowerSeries.pentagonalSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_pentagonalSeries]; exact isUnit_one)

private theorem mul_succ_sub_one_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (fun m : ℕ ↦ k * (m + 1) - 1) := by
  intro x y hxy
  dsimp only at hxy
  have h1 : 1 ≤ k * (x + 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (Nat.succ_pos x))
  have h2 : 1 ≤ k * (y + 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (Nat.succ_pos y))
  have hmul : k * (x + 1) = k * (y + 1) := by omega
  exact Nat.succ.inj (Nat.mul_left_cancel hk hmul)

private theorem mem_range_mul_succ_sub_one_iff {k i : ℕ} (hk : 0 < k) :
    i ∈ Set.range (fun m : ℕ ↦ k * (m + 1) - 1) ↔ k ∣ (i + 1) := by
  constructor
  · rintro ⟨m, rfl⟩
    have h1 : 1 ≤ k * (m + 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (Nat.succ_pos m))
    rw [Nat.sub_add_cancel h1]
    exact ⟨m + 1, rfl⟩
  · rintro ⟨q, hq⟩
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    refine ⟨q - 1, ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hqpos, ← hq]
    omega

private theorem ofSums_parts_eq {n : ℕ} {l : Multiset ℕ} (hl : l.sum = n)
    (hpos : ∀ i ∈ l, i ≠ 0) : (Partition.ofSums n l hl).parts = l := by
  simp [Partition.ofSums_parts, Multiset.filter_eq_self.mpr hpos]

/-! ### Regular Partitions and Core API -/

/-- A partition `p` of `n` is `(k, l)`-regular if no part of `p` is divisible by `k` and every
part occurs strictly fewer than `l` times in `p`. -/
@[expose]
def IsRegularPartition (k l : ℕ) {n : ℕ} (p : Partition n) : Prop :=
  ∀ i ∈ p.parts, ¬ k ∣ i ∧ p.parts.count i < l

/-- Definitional unfolding for `Papers.arxiv_2207_12366.IsRegularPartition`. -/
theorem isRegularPartition_def (k l : ℕ) {n : ℕ} (p : Partition n) :
    IsRegularPartition k l p ↔ ∀ i ∈ p.parts, ¬ k ∣ i ∧ p.parts.count i < l :=
  Iff.rfl

@[simp, grind =]
theorem isRegularPartition_iff {k l n : ℕ} {p : Partition n} :
    IsRegularPartition k l p ↔ ∀ i ∈ p.parts, ¬ k ∣ i ∧ p.parts.count i < l :=
  Iff.rfl

/-- Computable decidability of `(k, l)`-regularity on any partition `p : Nat.Partition n`. -/
instance instDecidableIsRegularPartition (k l : ℕ) {n : ℕ} (p : Partition n) :
    Decidable (IsRegularPartition k l p) :=
  inferInstanceAs <| Decidable (∀ i ∈ p.parts, ¬ k ∣ i ∧ p.parts.count i < l)

/-- The `Finset` of `(k, l)`-regular partitions of `n`, formed by intersecting partitions with no
part divisible by `k` and partitions in which every part has multiplicity less than `l`. -/
@[expose]
def regularPartitions (n k l : ℕ) : Finset (Partition n) :=
  restricted n (¬ k ∣ ·) ∩ countRestricted n l

/-- Definitional unfolding for `Papers.arxiv_2207_12366.regularPartitions`. -/
theorem regularPartitions_def (n k l : ℕ) :
    regularPartitions n k l = restricted n (¬ k ∣ ·) ∩ countRestricted n l :=
  rfl

@[simp, grind =]
theorem mem_regularPartitions {n k l : ℕ} {p : Partition n} :
    p ∈ regularPartitions n k l ↔ IsRegularPartition k l p := by
  simp only [regularPartitions_def, Finset.mem_inter, restricted, countRestricted,
    Finset.mem_filter, Finset.mem_univ, true_and, isRegularPartition_iff]
  exact ⟨fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩, fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩

/-- Multiplicity characterization of `(k, l)`-regular partitions when `0 < l`: all multiples of `k`
have count `0`, and every integer has count strictly less than `l`. -/
theorem mem_regularPartitions_iff_count {n k l : ℕ} (hl : 0 < l) {p : Partition n} :
    p ∈ regularPartitions n k l ↔
      (∀ i, k ∣ i → p.parts.count i = 0) ∧ (∀ i, p.parts.count i < l) := by
  rw [mem_regularPartitions, isRegularPartition_iff]
  constructor
  · intro h
    refine ⟨fun i hi ↦ Multiset.count_eq_zero.mpr fun hmem ↦ (h i hmem).1 hi, fun i ↦ ?_⟩
    by_cases hmem : i ∈ p.parts
    · exact (h i hmem).2
    · simpa [Multiset.count_eq_zero.mpr hmem] using hl
  · rintro ⟨hdvd, hcnt⟩ i hi
    refine ⟨fun hk ↦ ?_, hcnt i⟩
    have hpos : 0 < p.parts.count i := Multiset.count_pos.mpr hi
    exact hpos.ne' (hdvd i hk)

/-- For `n = 0`, the unique partition `default` is `(k, l)`-regular for all `k, l : ℕ`. -/
theorem regularPartitions_zero (k l : ℕ) : regularPartitions 0 k l = {default} := by
  ext p
  simp [Subsingleton.elim p default]

/-- When `k = 0`, no positive part is divisible by `0`, so `regularPartitions n 0 l` coincides with
`countRestricted n l`. -/
theorem regularPartitions_zero_left (n l : ℕ) :
    regularPartitions n 0 l = countRestricted n l := by
  ext p
  simp only [mem_regularPartitions, isRegularPartition_iff, countRestricted, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h i hi ↦ (h i hi).2, fun h i hi ↦ ⟨?_, h i hi⟩⟩
  rw [zero_dvd_iff]
  exact (p.parts_pos hi).ne'

/-- For `n > 0` and `l = 0`, no partition of `n` is `(k, 0)`-regular. -/
theorem regularPartitions_zero_right {n : ℕ} (hn : 0 < n) (k : ℕ) :
    regularPartitions n k 0 = ∅ := by
  ext p
  simp only [mem_regularPartitions, isRegularPartition_iff, Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨i, hi⟩ := exists_mem_parts_of_pos hn p
  exact Nat.not_lt_zero _ (h i hi).2

/-- For `n > 0` and `k = 1`, no partition of `n` is `(1, l)`-regular since `1` divides every
part. -/
theorem regularPartitions_one_left {n : ℕ} (hn : 0 < n) (l : ℕ) :
    regularPartitions n 1 l = ∅ := by
  ext p
  simp only [mem_regularPartitions, isRegularPartition_iff, Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨i, hi⟩ := exists_mem_parts_of_pos hn p
  exact (h i hi).1 (one_dvd i)

/-- For `n > 0` and `l = 1`, no partition of `n` is `(k, 1)`-regular since every present part has
count at least `1`. -/
theorem regularPartitions_one_right {n : ℕ} (hn : 0 < n) (k : ℕ) :
    regularPartitions n k 1 = ∅ := by
  ext p
  simp only [mem_regularPartitions, isRegularPartition_iff, Finset.notMem_empty, iff_false]
  intro h
  obtain ⟨i, hi⟩ := exists_mem_parts_of_pos hn p
  have hpos : 1 ≤ p.parts.count i := Multiset.one_le_count_iff_mem.mpr hi
  have hlt := (h i hi).2
  omega

/-- Partitions into parts not divisible by `2` are precisely odd-part partitions. -/
theorem restricted_not_two_dvd_eq_odds (n : ℕ) : restricted n (¬ 2 ∣ ·) = odds n := by
  ext p
  simp [restricted, odds, even_iff_two_dvd]

/-- `(2, 2)`-regular partitions are precisely odd-distinct partitions `oddDistincts n`. -/
theorem regularPartitions_two_two (n : ℕ) : regularPartitions n 2 2 = oddDistincts n := by
  rw [regularPartitions_def, restricted_not_two_dvd_eq_odds, countRestricted_two, oddDistincts]

/-- Every `(k, 2)`-regular partition has distinct parts. -/
theorem regularPartitions_subset_distincts (n k : ℕ) :
    regularPartitions n k 2 ⊆ distincts n :=
  Finset.inter_subset_right.trans_eq (countRestricted_two n)

/-- A partition is `(k, 2)`-regular if and only if its parts are distinct and none is divisible by
`k`. -/
theorem mem_regularPartitions_two_right_iff {n k : ℕ} {p : Partition n} :
    p ∈ regularPartitions n k 2 ↔ p ∈ distincts n ∧ ∀ i ∈ p.parts, ¬ k ∣ i := by
  rw [regularPartitions_def, Finset.mem_inter, countRestricted_two, restricted, Finset.mem_filter]
  simp [and_comm]

/-! ### Finite $q$-Pochhammer Products and Generating Series -/

/-- Infinite product `∏_{i ≥ 0} (1 - X^{k(i+1)}) = PowerSeries.expand k _ (pentagonalSeries R)`
in `PowerSeries.WithPiTopology` for `0 < k`. -/
theorem hasProd_one_sub_X_pow_mul (R : Type*) [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 0 < k) :
    HasProd (fun i : ℕ ↦ (1 - (X : R⟦X⟧) ^ (k * (i + 1))))
      (PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R)) := by
  have h := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).map
    (PowerSeries.expand k hk.ne') (continuous_expand k hk.ne')
  refine h.congr_fun fun i ↦ ?_
  simp [← pow_mul]

/-- The finite $q$-Pochhammer products `(X; X)_N` converge to Euler's `pentagonalSeries R` in
`PowerSeries.WithPiTopology`. -/
theorem tendsto_qPochhammer_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    Filter.Tendsto (fun N ↦ QAnalogue.qPochhammer (X : R⟦X⟧) X N) Filter.atTop
      (nhds (PowerSeries.pentagonalSeries R)) := by
  simp_rw [QAnalogue.qPochhammer_def]
  have h := (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).tendsto_prod_nat
  refine h.congr fun N ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  ring

/-- For `0 < k`, the finite $q$-Pochhammer products `(X^k; X^k)_N` converge to
`PowerSeries.expand k _ (pentagonalSeries R)` in `PowerSeries.WithPiTopology`. -/
theorem tendsto_qPochhammer_expand_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 0 < k) :
    Filter.Tendsto (fun N ↦ QAnalogue.qPochhammer ((X : R⟦X⟧) ^ k) ((X : R⟦X⟧) ^ k) N)
      Filter.atTop
      (nhds (PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R))) := by
  simp_rw [QAnalogue.qPochhammer_def]
  have h := (hasProd_one_sub_X_pow_mul R hk).tendsto_prod_nat
  refine h.congr fun N ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pow_mul]
  ring

/-- Ordinary generating series `∑_{n ≥ 0} #(restricted n p) X^n` over a semiring `R`. -/
@[expose]
noncomputable def restrictedSeries (R : Type*) [Semiring R] (p : ℕ → Prop)
    [DecidablePred p] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((restricted n p).card : R)

/-- Definitional unfolding for `Papers.arxiv_2207_12366.restrictedSeries`. -/
theorem restrictedSeries_def (R : Type*) [Semiring R] (p : ℕ → Prop) [DecidablePred p] :
    restrictedSeries R p = PowerSeries.mk fun n ↦ ((restricted n p).card : R) :=
  rfl

@[simp, grind =]
theorem coeff_restrictedSeries (R : Type*) [Semiring R] (p : ℕ → Prop) [DecidablePred p]
    (n : ℕ) :
    PowerSeries.coeff n (restrictedSeries R p) = ((restricted n p).card : R) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_restrictedSeries (R : Type*) [Semiring R] (p : ℕ → Prop)
    [DecidablePred p] :
    PowerSeries.constantCoeff (restrictedSeries R p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_restrictedSeries]
  have hmem : (default : Partition 0) ∈ restricted 0 p := by
    simp [restricted, partition_zero_parts]
  rw [card_eq_one_zero _ hmem, Nat.cast_one]

@[simp]
theorem map_restrictedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (p : ℕ → Prop) [DecidablePred p] :
    PowerSeries.map f (restrictedSeries R p) = restrictedSeries S p := by
  ext n
  simp

/-- Ordinary generating series `∑_{n ≥ 0} #(countRestricted n m) X^n` over a semiring `R`. -/
@[expose]
noncomputable def countRestrictedSeries (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((countRestricted n m).card : R)

/-- Definitional unfolding for `Papers.arxiv_2207_12366.countRestrictedSeries`. -/
theorem countRestrictedSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    countRestrictedSeries R m = PowerSeries.mk fun n ↦ ((countRestricted n m).card : R) :=
  rfl

@[simp, grind =]
theorem coeff_countRestrictedSeries (R : Type*) [Semiring R] (m n : ℕ) :
    PowerSeries.coeff n (countRestrictedSeries R m) = ((countRestricted n m).card : R) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_countRestrictedSeries (R : Type*) [Semiring R] (m : ℕ) :
    PowerSeries.constantCoeff (countRestrictedSeries R m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_countRestrictedSeries]
  have hmem : (default : Partition 0) ∈ countRestricted 0 m := by
    simp [countRestricted, partition_zero_parts]
  rw [card_eq_one_zero _ hmem, Nat.cast_one]

@[simp]
theorem map_countRestrictedSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (m : ℕ) :
    PowerSeries.map f (countRestrictedSeries R m) = countRestrictedSeries S m := by
  ext n
  simp

/-- Ordinary generating series `∑_{n ≥ 0} #(regularPartitions n k l) X^n` over a semiring `R`. -/
@[expose]
noncomputable def regularPartitionsSeries (R : Type*) [Semiring R] (k l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((regularPartitions n k l).card : R)

/-- Definitional unfolding for `Papers.arxiv_2207_12366.regularPartitionsSeries`. -/
theorem regularPartitionsSeries_def (R : Type*) [Semiring R] (k l : ℕ) :
    regularPartitionsSeries R k l = PowerSeries.mk fun n ↦ ((regularPartitions n k l).card : R) :=
  rfl

@[simp, grind =]
theorem coeff_regularPartitionsSeries (R : Type*) [Semiring R] (k l n : ℕ) :
    PowerSeries.coeff n (regularPartitionsSeries R k l) =
      ((regularPartitions n k l).card : R) :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_regularPartitionsSeries (R : Type*) [Semiring R] (k l : ℕ) :
    PowerSeries.constantCoeff (regularPartitionsSeries R k l) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_regularPartitionsSeries,
    regularPartitions_zero, Finset.card_singleton, Nat.cast_one]

@[simp]
theorem map_regularPartitionsSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (k l : ℕ) :
    PowerSeries.map f (regularPartitionsSeries R k l) = regularPartitionsSeries S k l := by
  ext n
  simp

/-! ### Glaisher's Theorem -/

/-- **Glaisher's partition theorem**: for every `k > 0` and `n : ℕ`, partitions of `n` into parts
not divisible by `k` are equinumerous with partitions of `n` in which every part occurs fewer than
`k` times. -/
theorem glaisher_partition_card_eq {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (restricted n (¬ k ∣ ·)).card = (countRestricted n k).card :=
  card_restricted_eq_card_countRestricted n hk

/-- Generating-series equality for Glaisher's theorem over any commutative ring `R` when
`0 < k`. -/
theorem restrictedSeries_eq_countRestrictedSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    restrictedSeries R (¬ k ∣ ·) = countRestrictedSeries R k := by
  ext n
  simp [glaisher_partition_card_eq hk n]

private theorem hasProd_restrictedSeries_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] [IsTopologicalRing R] (k : ℕ) :
    HasProd (fun i : ℕ ↦ if ¬ k ∣ (i + 1) then Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)
      (restrictedSeries R (¬ k ∣ ·)) := by
  have h := hasProd_powerSeriesMk_card_restricted (R := R) (¬ k ∣ ·)
  refine h.congr_fun fun i ↦ ?_
  by_cases hi : ¬ k ∣ (i + 1)
  · simp only [hi, not_false_eq_true, ↓reduceIte]
    refine eq_ringInverse_of_mul_eq_one (R := R) ?_
    have hgeom := PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
      (R := R) (f := (X : R⟦X⟧) ^ (i + 1)) (by simp)
    simpa only [← pow_mul] using hgeom
  · simp [hi]

/-- Infinite product representation of `restrictedSeries R (¬ k ∣ ·)` in
`PowerSeries.WithPiTopology` over any commutative ring `R`. -/
theorem hasProd_restrictedSeries (R : Type*) [CommRing R] [TopologicalSpace R] (k : ℕ) :
    HasProd (fun i : ℕ ↦ if ¬ k ∣ (i + 1) then Ring.inverse (1 - (X : R⟦X⟧) ^ (i + 1)) else 1)
      (restrictedSeries R (¬ k ∣ ·)) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _instTop : TopologicalSpace R := ⊥
  have _instDisc : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_restrictedSeries_discrete R k) d

/-- Infinite product representation of `countRestrictedSeries R k` in `PowerSeries.WithPiTopology`
over any commutative ring `R` when `0 < k`. -/
theorem hasProd_countRestrictedSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {k : ℕ} (hk : 0 < k) :
    HasProd (fun i : ℕ ↦ ∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j))
      (countRestrictedSeries R k) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _instTop : TopologicalSpace R := ⊥
  have _instDisc : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_powerSeriesMk_card_countRestricted R hk) d

/-- Denominator-free Glaisher identity
`countRestrictedSeries R k * pentagonalSeries R = expand k _ (pentagonalSeries R)` over any
commutative ring `R` when `0 < k`. -/
theorem countRestrictedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    countRestrictedSeries R k * PowerSeries.pentagonalSeries R =
      PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) := by
  let _instTop : TopologicalSpace R := ⊥
  have _instDisc : DiscreteTopology R := ⟨rfl⟩
  have hmul := (hasProd_countRestrictedSeries R hk).mul
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hgeom : (fun i : ℕ ↦ (∑ j ∈ Finset.range k, (X : R⟦X⟧) ^ ((i + 1) * j)) *
      (1 - (X : R⟦X⟧) ^ (i + 1))) = fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (k * (i + 1)) := by
    ext1 i
    simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) k]
  rw [hgeom] at hmul
  exact hmul.unique (hasProd_one_sub_X_pow_mul R hk)

/-- Denominator-free Glaisher identity
`restrictedSeries R (¬ k ∣ ·) * pentagonalSeries R = expand k _ (pentagonalSeries R)` over any
commutative ring `R` when `0 < k`. -/
theorem restrictedSeries_mul_pentagonalSeries (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    restrictedSeries R (¬ k ∣ ·) * PowerSeries.pentagonalSeries R =
      PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) := by
  rw [restrictedSeries_eq_countRestrictedSeries R hk,
    countRestrictedSeries_mul_pentagonalSeries R hk]

/-- Inverse-factorized Glaisher identity over any commutative ring `R` when `0 < k`. -/
theorem restrictedSeries_eq_expand_mul_ringInverse (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    restrictedSeries R (¬ k ∣ ·) =
      PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) *
        Ring.inverse (PowerSeries.pentagonalSeries R) := by
  rw [← restrictedSeries_mul_pentagonalSeries R hk,
    Ring.mul_inverse_cancel_right _ _ (isUnit_pentagonalSeries R)]

/-- Ratio infinite-product identity for `restrictedSeries K (¬ k ∣ ·)` over a Hausdorff field
`K` when `0 < k`. -/
theorem restrictedSeries_eq_tprod_div (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]
    {k : ℕ} (hk : 0 < k) :
    restrictedSeries K (¬ k ∣ ·) =
      (∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (k * (i + 1)))) *
        (∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (i + 1)))⁻¹ := by
  rw [restrictedSeries_eq_expand_mul_ringInverse K hk,
    (hasProd_one_sub_X_pow_mul K hk).tprod_eq, PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    ringInverse_eq_inv_of_isUnit (isUnit_pentagonalSeries K)]

/-- Ratio infinite-product identity for `countRestrictedSeries K k` over a Hausdorff field `K`
when `0 < k`. -/
theorem countRestrictedSeries_eq_tprod_div (K : Type*) [Field K] [TopologicalSpace K] [T2Space K]
    {k : ℕ} (hk : 0 < k) :
    countRestrictedSeries K k =
      (∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (k * (i + 1)))) *
        (∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (i + 1)))⁻¹ := by
  rw [← restrictedSeries_eq_countRestrictedSeries K hk, restrictedSeries_eq_tprod_div K hk]

/-! ### The Little Glaisher Theorem -/

private theorem hasProd_regularPartitionsSeries_discrete (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {k l : ℕ} (hl : 0 < l) :
    HasProd (fun i : ℕ ↦ if ¬ k ∣ (i + 1) then
        ∑ j ∈ Finset.range l, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (regularPartitionsSeries R k l) := by
  let f : ℕ → ℕ → R := fun i c ↦ if ¬ k ∣ i ∧ c < l then 1 else 0
  have hgen : genFun f = regularPartitionsSeries R k l := by
    ext n
    rw [coeff_genFun, coeff_regularPartitionsSeries]
    have hprod (p : Partition n) :
        p.parts.toFinsupp.prod f = if p ∈ regularPartitions n k l then (1 : R) else 0 := by
      rw [Finsupp.prod]
      simp only [Multiset.toFinsupp_support, Multiset.toFinsupp_apply, mem_regularPartitions,
        isRegularPartition_iff]
      split_ifs with hp
      · refine Finset.prod_eq_one fun i hi ↦ ?_
        have hok := hp i (Multiset.mem_toFinset.mp hi)
        simp [f, hok]
      · push Not at hp
        obtain ⟨i, hi, hbad⟩ := hp
        refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hi) ?_
        have hnot : ¬ (¬ k ∣ i ∧ p.parts.count i < l) := fun h ↦ Nat.not_le_of_lt h.2 (hbad h.1)
        simp [f, hnot]
    have hfilter : Finset.univ.filter (fun p : Partition n ↦ p ∈ regularPartitions n k l) =
        regularPartitions n k l := by
      ext p
      simp
    simp_rw [hprod, ← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hgen]
  refine (hasProd_genFun f).congr_fun fun i ↦ ?_
  by_cases hkdvd : ¬ k ∣ (i + 1)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hl.ne'
    have htsum : (∑' j : ℕ, f (i + 1) (j + 1) • (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        ∑ j ∈ Finset.range m, (X : R⟦X⟧) ^ ((i + 1) * (j + 1)) := by
      rw [tsum_eq_sum (s := Finset.range m)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        simp [f, hkdvd, hjm]
      · intro j hj
        have hjm : ¬ j < m := by simpa [Finset.mem_range] using hj
        simp [f, hkdvd, hjm]
    simp only [hkdvd, not_false_eq_true, ↓reduceIte, htsum, Finset.sum_range_succ', add_comm,
      mul_zero, pow_zero]
  · simp [f, hkdvd]

/-- Infinite product representation of `regularPartitionsSeries R k l` in
`PowerSeries.WithPiTopology` over any commutative ring `R` when `0 < l`. -/
theorem hasProd_regularPartitionsSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    (k : ℕ) {l : ℕ} (hl : 0 < l) :
    HasProd (fun i : ℕ ↦ if ¬ k ∣ (i + 1) then
        ∑ j ∈ Finset.range l, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (regularPartitionsSeries R k l) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _instTop : TopologicalSpace R := ⊥
  have _instDisc : DiscreteTopology R := ⟨rfl⟩
  exact eventually_coeff_of_hasProd_discrete (hasProd_regularPartitionsSeries_discrete R hl) d

private theorem hasProd_ite_dvd_one_sub_X_pow_mul (R : Type*) [CommRing R] [TopologicalSpace R]
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    HasProd (fun i : ℕ ↦ if k ∣ (i + 1) then 1 - (X : R⟦X⟧) ^ (m * (i + 1)) else 1)
      (PowerSeries.expand (k * m) (Nat.mul_ne_zero hk.ne' hm.ne')
        (PowerSeries.pentagonalSeries R)) := by
  let f : ℕ → R⟦X⟧ := fun i ↦ if k ∣ (i + 1) then 1 - (X : R⟦X⟧) ^ (m * (i + 1)) else 1
  refine (mul_succ_sub_one_injective hk).hasProd_iff (f := f) ?_ |>.mp ?_
  · intro i hi
    have hnot : ¬ k ∣ (i + 1) := (mem_range_mul_succ_sub_one_iff hk).not.mp hi
    simp [f, hnot]
  · refine (hasProd_one_sub_X_pow_mul R (Nat.mul_pos hk hm)).congr_fun fun n ↦ ?_
    have h1 : 1 ≤ k * (n + 1) := Nat.succ_le_of_lt (Nat.mul_pos hk (Nat.succ_pos n))
    have hdvd : k ∣ k * (n + 1) := ⟨n + 1, rfl⟩
    dsimp only [Function.comp_def, f]
    rw [Nat.sub_add_cancel h1]
    simp only [hdvd, ↓reduceIte]
    rw [mul_left_comm, mul_assoc]

/-- Denominator-free generating-series identity for the Little Glaisher theorem over any
commutative ring `R` when `0 < k` and `0 < l`. -/
theorem regularPartitionsSeries_mul_pentagonalSeries_mul_expand (R : Type*) [CommRing R]
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    regularPartitionsSeries R k l * PowerSeries.pentagonalSeries R *
        PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
          (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand l hl.ne' (PowerSeries.pentagonalSeries R) := by
  nontriviality R
  let _instTop : TopologicalSpace R := ⊥
  have _instDisc : DiscreteTopology R := ⟨rfl⟩
  let C1 : ℕ → R⟦X⟧ := fun i ↦ if ¬ k ∣ (i + 1) then 1 - (X : R⟦X⟧) ^ (l * (i + 1)) else 1
  let C2 : ℕ → R⟦X⟧ := fun i ↦ if k ∣ (i + 1) then 1 - (X : R⟦X⟧) ^ (i + 1) else 1
  let C3 : ℕ → R⟦X⟧ := fun i ↦ if k ∣ (i + 1) then 1 - (X : R⟦X⟧) ^ (l * (i + 1)) else 1
  have hC1_mult : Multipliable C1 := by
    have hrew : C1 = fun i : ℕ ↦
        1 + (if ¬ k ∣ (i + 1) then -((X : R⟦X⟧) ^ (l * (i + 1))) else 0) := by
      ext1 i
      dsimp [C1]
      split_ifs <;> simp [sub_eq_add_neg]
    rw [hrew]
    refine PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top R ?_
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦ Filter.eventually_atTop.mpr ⟨n, ?_⟩
    intro i hi
    by_cases hkdvd : ¬ k ∣ (i + 1)
    · simp only [hkdvd, not_false_eq_true, ↓reduceIte, PowerSeries.order_neg,
        PowerSeries.order_X_pow]
      norm_cast
      calc n < i + 1 := Nat.lt_succ_of_le hi
        _ = 1 * (i + 1) := (one_mul _).symm
        _ ≤ l * (i + 1) := Nat.mul_le_mul_right _ hl
    · simp [hkdvd]
  obtain ⟨p1, hp1⟩ := hC1_mult
  have hC2 : HasProd C2 (PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R)) := by
    simpa [C2] using hasProd_ite_dvd_one_sub_X_pow_mul R hk one_pos
  have hC3 : HasProd C3 (PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
      (PowerSeries.pentagonalSeries R)) :=
    hasProd_ite_dvd_one_sub_X_pow_mul R hk hl
  have hmul_reg := (hasProd_regularPartitionsSeries R k hl).mul
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hprod_C12 : (fun i : ℕ ↦ (if ¬ k ∣ (i + 1) then
      ∑ j ∈ Finset.range l, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) * (1 - (X : R⟦X⟧) ^ (i + 1))) =
      fun i : ℕ ↦ C1 i * C2 i := by
    ext1 i
    dsimp [C1, C2]
    by_cases hkdvd : k ∣ (i + 1)
    · simp [hkdvd]
    · simp only [hkdvd, not_false_eq_true, ↓reduceIte, mul_one]
      simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) l]
  rw [hprod_C12] at hmul_reg
  have hreg_eq : regularPartitionsSeries R k l * PowerSeries.pentagonalSeries R =
      p1 * PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) :=
    hmul_reg.unique (hp1.mul hC2)
  have hprod_C13 : (fun i : ℕ ↦ C1 i * C3 i) = fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (l * (i + 1)) := by
    ext1 i
    dsimp [C1, C3]
    by_cases hkdvd : k ∣ (i + 1) <;> simp [hkdvd]
  have hp1_mul : p1 * PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
      (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand l hl.ne' (PowerSeries.pentagonalSeries R) := by
    have hmul13 := hp1.mul hC3
    rw [hprod_C13] at hmul13
    exact hmul13.unique (hasProd_one_sub_X_pow_mul R hl)
  calc regularPartitionsSeries R k l * PowerSeries.pentagonalSeries R *
        PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
          (PowerSeries.pentagonalSeries R)
      = (p1 * PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R)) *
          PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
            (PowerSeries.pentagonalSeries R) := by rw [hreg_eq]
    _ = PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) *
          (p1 * PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
            (PowerSeries.pentagonalSeries R)) := by ring
    _ = PowerSeries.expand k hk.ne' (PowerSeries.pentagonalSeries R) *
          PowerSeries.expand l hl.ne' (PowerSeries.pentagonalSeries R) := by rw [hp1_mul]

/-- Generating-series equality `regularPartitionsSeries R k l = regularPartitionsSeries R l k`
for the Little Glaisher theorem over any commutative ring `R` when `0 < k` and `0 < l`. -/
theorem little_glaisher_series (R : Type*) [CommRing R] {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    regularPartitionsSeries R k l = regularPartitionsSeries R l k := by
  have h1 := regularPartitionsSeries_mul_pentagonalSeries_mul_expand R hk hl
  have h2 := regularPartitionsSeries_mul_pentagonalSeries_mul_expand R hl hk
  have hkl : PowerSeries.expand (l * k) (Nat.mul_ne_zero hl.ne' hk.ne')
      (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
        (PowerSeries.pentagonalSeries R) := by
    simp_rw [Nat.mul_comm l k]
  rw [hkl, mul_comm (PowerSeries.expand l hl.ne' _)] at h2
  have heq : regularPartitionsSeries R k l * PowerSeries.pentagonalSeries R *
      PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
        (PowerSeries.pentagonalSeries R) =
      regularPartitionsSeries R l k * PowerSeries.pentagonalSeries R *
        PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
          (PowerSeries.pentagonalSeries R) := h1.trans h2.symm
  have hu_exp : IsUnit (PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
      (PowerSeries.pentagonalSeries R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_expand,
      constantCoeff_pentagonalSeries]
    exact isUnit_one
  have heq1 := hu_exp.mul_left_inj.mp heq
  exact (isUnit_pentagonalSeries R).mul_left_inj.mp heq1

/-- **Little Glaisher theorem**: for positive integers `k, l` and any `n : ℕ`, the number of
`(k, l)`-regular partitions of `n` equals the number of `(l, k)`-regular partitions of `n`. -/
theorem little_glaisher (n : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (regularPartitions n k l).card = (regularPartitions n l k).card := by
  have hc := congrArg (PowerSeries.coeff n) (little_glaisher_series ℤ hk hl)
  simpa only [coeff_regularPartitionsSeries, Nat.cast_inj] using hc

/-- Ratio infinite-product identity for `regularPartitionsSeries K k l` over a Hausdorff field
`K` when `0 < k` and `0 < l`. -/
theorem regularPartitionsSeries_eq_tprod_div (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    regularPartitionsSeries K k l =
      ((∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (k * (i + 1)))) *
          (∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (l * (i + 1))))) *
        ((∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (i + 1))) *
          (∏' i : ℕ, (1 - (X : K⟦X⟧) ^ (k * l * (i + 1)))))⁻¹ := by
  rw [(hasProd_one_sub_X_pow_mul K hk).tprod_eq,
    (hasProd_one_sub_X_pow_mul K hl).tprod_eq,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    (hasProd_one_sub_X_pow_mul K (Nat.mul_pos hk hl)).tprod_eq]
  have hc : PowerSeries.constantCoeff (PowerSeries.pentagonalSeries K *
      PowerSeries.expand (k * l) (Nat.mul_ne_zero hk.ne' hl.ne')
        (PowerSeries.pentagonalSeries K)) ≠ 0 := by
    simp [constantCoeff_pentagonalSeries]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc, ← mul_assoc]
  exact regularPartitionsSeries_mul_pentagonalSeries_mul_expand K hk hl

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Exact enumeration of `(2, 3)`-regular partitions of `4`: only `(3, 1)`. -/
theorem regularPartitions_four_two_three :
    regularPartitions 4 2 3 = {Partition.ofSums 4 {3, 1} (by simp)} := by
  ext p
  simp only [mem_regularPartitions, isRegularPartition_iff, Finset.mem_singleton]
  constructor
  · intro hp
    have hmem : ∀ x ∈ p.parts.sort (· ≥ ·), x ∈ p.parts := fun x hx ↦ by simpa using hx
    rcases sort_parts_four p with h | h | h | h | h
    · have h4 : 4 ∈ p.parts := hmem 4 (by simp [h])
      exact absurd (by decide : 2 ∣ 4) (hp 4 h4).1
    · refine Partition.ext ?_
      rw [← Multiset.sort_eq p.parts (· ≥ ·), h, ofSums_parts_eq _ (by decide)]
      rfl
    · have h2 : 2 ∈ p.parts := hmem 2 (by simp [h])
      exact absurd (by decide : 2 ∣ 2) (hp 2 h2).1
    · have h2 : 2 ∈ p.parts := hmem 2 (by simp [h])
      exact absurd (by decide : 2 ∣ 2) (hp 2 h2).1
    · have h1 : 1 ∈ p.parts := hmem 1 (by simp [h])
      have hcnt : p.parts.count 1 = 4 := by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
        decide
      have hlt := (hp 1 h1).2
      omega
  · rintro rfl
    rw [ofSums_parts_eq _ (by decide)]
    decide

/-- Exact enumeration of `(3, 2)`-regular partitions of `4`: only `(4)`. -/
theorem regularPartitions_four_three_two :
    regularPartitions 4 3 2 = {Partition.indiscrete 4} := by
  ext p
  simp only [mem_regularPartitions, isRegularPartition_iff, Finset.mem_singleton]
  constructor
  · intro hp
    have hmem : ∀ x ∈ p.parts.sort (· ≥ ·), x ∈ p.parts := fun x hx ↦ by simpa using hx
    rcases sort_parts_four p with h | h | h | h | h
    · refine Partition.ext ?_
      rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
      simp [Partition.indiscrete_parts]
    · have h3 : 3 ∈ p.parts := hmem 3 (by simp [h])
      exact absurd (by decide : 3 ∣ 3) (hp 3 h3).1
    · have h2 : 2 ∈ p.parts := hmem 2 (by simp [h])
      have hcnt : p.parts.count 2 = 2 := by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
        decide
      have hlt := (hp 2 h2).2
      omega
    · have h1 : 1 ∈ p.parts := hmem 1 (by simp [h])
      have hcnt : p.parts.count 1 = 2 := by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
        decide
      have hlt := (hp 1 h1).2
      omega
    · have h1 : 1 ∈ p.parts := hmem 1 (by simp [h])
      have hcnt : p.parts.count 1 = 4 := by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
        decide
      have hlt := (hp 1 h1).2
      omega
  · rintro rfl
    simp [Partition.indiscrete_parts]

/-- Concrete count `(regularPartitions 4 2 3).card = 1`. -/
theorem card_regularPartitions_four_two_three : (regularPartitions 4 2 3).card = 1 := by
  rw [regularPartitions_four_two_three, Finset.card_singleton]

/-- Concrete count `(regularPartitions 4 3 2).card = 1`. -/
theorem card_regularPartitions_four_three_two : (regularPartitions 4 3 2).card = 1 := by
  rw [regularPartitions_four_three_two, Finset.card_singleton]

/-- Non-vacuity witness for the Little Glaisher theorem at `(n, k, l) = (4, 2, 3)`. -/
theorem little_glaisher_witness_four :
    (regularPartitions 4 2 3).card = (regularPartitions 4 3 2).card ∧
      0 < (regularPartitions 4 2 3).card := by
  rw [card_regularPartitions_four_two_three, card_regularPartitions_four_three_two]
  exact ⟨rfl, Nat.zero_lt_one⟩

/-- Concrete count `(regularPartitions 5 2 3).card = 2`, realized by `(5)` and `(3, 1, 1)`. -/
theorem card_regularPartitions_five_two_three : (regularPartitions 5 2 3).card = 2 := by
  let p5 : Partition 5 := Partition.indiscrete 5
  let p311 : Partition 5 := Partition.ofSums 5 {3, 1, 1} (by simp)
  have hne : p5 ≠ p311 := by
    intro heq
    have hparts := congrArg Partition.parts heq
    rw [show p5.parts = {5} from Partition.indiscrete_parts (by decide),
      ofSums_parts_eq _ (by decide)] at hparts
    have hcard := congrArg Multiset.card hparts
    simp at hcard
  have hset : regularPartitions 5 2 3 = {p5, p311} := by
    ext p
    simp only [mem_regularPartitions, isRegularPartition_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hp
      have hmem : ∀ x ∈ p.parts.sort (· ≥ ·), x ∈ p.parts := fun x hx ↦ by simpa using hx
      rcases sort_parts_five p with h | h | h | h | h | h | h
      · left
        refine Partition.ext ?_
        rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
        simp [p5, Partition.indiscrete_parts]
      · exact absurd (by decide : 2 ∣ 4) (hp 4 (hmem 4 (by simp [h]))).1
      · exact absurd (by decide : 2 ∣ 2) (hp 2 (hmem 2 (by simp [h]))).1
      · right
        refine Partition.ext ?_
        rw [← Multiset.sort_eq p.parts (· ≥ ·), h, ofSums_parts_eq _ (by decide)]
        rfl
      · exact absurd (by decide : 2 ∣ 2) (hp 2 (hmem 2 (by simp [h]))).1
      · exact absurd (by decide : 2 ∣ 2) (hp 2 (hmem 2 (by simp [h]))).1
      · have h1 : 1 ∈ p.parts := hmem 1 (by simp [h])
        have hcnt : p.parts.count 1 = 5 := by
          rw [← Multiset.sort_eq p.parts (· ≥ ·), h]
          decide
        have hlt := (hp 1 h1).2
        omega
    · rintro (rfl | rfl)
      · simp [p5, Partition.indiscrete_parts]
      · rw [ofSums_parts_eq _ (by decide)]
        decide
  rw [hset, Finset.card_pair hne]

/-- Concrete count `(regularPartitions 5 3 2).card = 2`, illustrating the Little Glaisher theorem
with two distinct partitions. -/
theorem card_regularPartitions_five_three_two : (regularPartitions 5 3 2).card = 2 := by
  rw [← little_glaisher 5 (by decide) (by decide), card_regularPartitions_five_two_three]

/-- Sharpness witness for the positivity hypotheses in `little_glaisher`: at `(1, 0, 2)`,
`(regularPartitions 1 0 2).card = 1 ≠ 0 = (regularPartitions 1 2 0).card`. -/
theorem little_glaisher_not_hold_zero :
    (regularPartitions 1 0 2).card ≠ (regularPartitions 1 2 0).card := by
  have h1 : (regularPartitions 1 0 2).card = 1 := by
    have hmem : Partition.indiscrete 1 ∈ regularPartitions 1 0 2 := by
      simp
    have hset : regularPartitions 1 0 2 = {Partition.indiscrete 1} := by
      ext p
      simp [Subsingleton.elim p (Partition.indiscrete 1), hmem]
    rw [hset, Finset.card_singleton]
  have h2 : (regularPartitions 1 2 0).card = 0 := by
    rw [regularPartitions_zero_right Nat.one_pos 2, Finset.card_empty]
  omega

end Papers.arxiv_2207_12366
