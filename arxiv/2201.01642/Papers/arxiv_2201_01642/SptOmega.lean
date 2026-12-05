module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import PaperLib.NumberTheory.QSeries.RamanujanTheta
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Restricted Overpartitions and the Smallest Parts Function $\overline{\mathrm{spt}}_\omega(n)$

Combinatorial definitions, small-value evaluations, and formal $q$-series generating function of
$\overline{\mathrm{spt}}_\omega(n)$ (Andrews--Dixit--Schultz--Yee), following Section 1 of Dazhao
Tang, *A conjecture of Baruah and Begum on the smallest parts function of restricted
overpartitions* (`arXiv:2201.01642v1`):

1. **Partition generating series and Andrews' $\mathrm{spt}(n)$**: connects
   $\sum_{n=0}^{\infty} p(n) X^n$ to `Ring.inverse (PowerSeries.pentagonalSeries R)` and Euler's
   infinite product, and defines `spt` with evaluations at $n = 0, 1, 2$.
2. **Restricted $\omega$-overpartitions and $\overline{\mathrm{spt}}_\omega(n)$**: defines
   `IsOmegaOverpartition`, `omegaOverpartitions`, and `sptOmega`, proves
   `sptOmega_eq_sum_filter`, and evaluates $\overline{\mathrm{spt}}_\omega(n)$ for $0 \le n \le 5$
   ($0, 1, 3, 6, 11, 18$).
3. **ADSY generating series and finite-product reduction**: defines `sptOmegaSeries` and
   `adsyTerm`, proves $\sum_{m=1}^{\infty} \mathrm{adsyTerm}(m) = \mathrm{sptOmegaSeries}(R)$ in
   `PowerSeries.WithPiTopology`, and derives the rational finite-product reduction factoring out
   $(X^4; X^4)_\infty / (X^2; X^2)_\infty^2$.

## Main declarations

- `partitionSeries_eq_ringInverse_pentagonalSeries`,
  `mk_card_partition_eq_ringInverse_pentagonalSeries`, `partitionSeries_eq_ringInverse_tprod`,
  `mk_card_partition_eq_ringInverse_tprod`, `spt`.
- `IsOmegaOverpartition`, `omegaOverpartitions`, `sptOmega`, `sptOmega_eq_sum_filter`,
  `exists_isOmegaOverpartition_and_not_four`.
- `sptOmegaSeries`, `adsyTerm`, `X_pow_dvd_adsyTerm`, `adsyTerm_eq_qPochhammer_tprod`,
  `adsyTerm_eq_mul_ringInverse_tprod`, `adsyTerm_eq_pentagonalSeries_mul`,
  `hasSum_adsyTerm_sptOmegaSeries`, `sptOmegaSeries_eq_tsum_adsyTerm`,
  `sptOmegaSeries_eq_tsum_qPochhammer_tprod`.

## Source correspondence

- `main.tex`, Section 1 (lines 94--116):
  `partitionSeries_eq_ringInverse_pentagonalSeries`,
  `mk_card_partition_eq_ringInverse_pentagonalSeries`, `partitionSeries_eq_ringInverse_tprod`,
  `mk_card_partition_eq_ringInverse_tprod`, `spt`, `spt_zero`, `spt_one`, `spt_two`.
- `main.tex`, Section 1 (lines 118--124):
  `IsOmegaOverpartition`, `omegaOverpartitions`, `sptOmega`, `sptOmega_eq_sum_filter`,
  `sptOmegaSeries`, `adsyTerm`, `hasSum_adsyTerm_sptOmegaSeries`,
  `sptOmegaSeries_eq_tsum_adsyTerm`, `sptOmegaSeries_eq_tsum_qPochhammer_tprod`,
  `adsyTerm_eq_pentagonalSeries_mul`.

## Formalization Notes

None in the scope of this module (lines 94--124).
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open Nat.Partition
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Partition Generating Series Reciprocity and Andrews' `spt` Function -/

private lemma eq_ringInverse_of_mul_eq_one {A : Type*} [CommRing A] {a b : A} (h : a * b = 1) :
    a = Ring.inverse b := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc a = a * (b * Ring.inverse b) := by rw [Ring.mul_inverse_cancel b hb, mul_one]
    _ = (a * b) * Ring.inverse b := (mul_assoc a b _).symm
    _ = Ring.inverse b := by rw [h, one_mul]

/-- Over any commutative ring `R`, `partitionSeries R` equals
`Ring.inverse (PowerSeries.pentagonalSeries R)`. -/
theorem partitionSeries_eq_ringInverse_pentagonalSeries (R : Type*) [CommRing R] :
    partitionSeries R = Ring.inverse (PowerSeries.pentagonalSeries R) :=
  eq_ringInverse_of_mul_eq_one (partitionSeries_mul_pentagonalSeries R)

/-- Over any commutative ring `R`, $\sum_{n=0}^{\infty} p(n) X^n$ equals
`Ring.inverse (PowerSeries.pentagonalSeries R)`. -/
theorem mk_card_partition_eq_ringInverse_pentagonalSeries (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦ ((Fintype.card n.Partition : ℕ) : R)) =
      Ring.inverse (PowerSeries.pentagonalSeries R) := by
  rw [← partitionSeries_def, partitionSeries_eq_ringInverse_pentagonalSeries]

/-- Over any Hausdorff topological commutative ring `R`, `partitionSeries R` equals
`Ring.inverse (∏' j : ℕ, (1 - X ^ (j + 1)))` in `PowerSeries.WithPiTopology`. -/
theorem partitionSeries_eq_ringInverse_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    partitionSeries R = Ring.inverse (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) := by
  rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R,
    partitionSeries_eq_ringInverse_pentagonalSeries]

/-- Over any Hausdorff topological commutative ring `R`, $\sum_{n=0}^{\infty} p(n) X^n$ equals
`Ring.inverse (∏' j : ℕ, (1 - X ^ (j + 1)))`. -/
theorem mk_card_partition_eq_ringInverse_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (PowerSeries.mk fun n ↦ ((Fintype.card n.Partition : ℕ) : R)) =
      Ring.inverse (∏' j : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (j + 1))) := by
  rw [← partitionSeries_def, partitionSeries_eq_ringInverse_tprod]

/-- Andrews' smallest parts function $\mathrm{spt}(n)$, counting the total number of appearances
of the smallest part across all integer partitions of `n`. -/
def spt (n : ℕ) : ℕ := ∑ p : n.Partition, p.parts.count p.smallestPart
theorem spt_def (n : ℕ) : spt n = ∑ p : n.Partition, p.parts.count p.smallestPart := rfl

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) : n.Partition :=
  ⟨l, fun ha ↦ hl _ (Multiset.mem_coe.mp ha), (Multiset.sum_coe l).trans hs⟩

private lemma sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private lemma parts_toFinset_eq_sort_toFinset {n : ℕ} (p : n.Partition) :
    p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by ext a; simp [Multiset.mem_sort]

private lemma smallestPart_eq_sort_min {n : ℕ} (p : n.Partition) :
    p.smallestPart = (p.parts.sort (· ≥ ·)).toFinset.min.getD 0 := by
  rw [smallestPart_def, parts_toFinset_eq_sort_toFinset]

private lemma count_coe_list (a : ℕ) (l : List ℕ) : (l : Multiset ℕ).count a = l.count a := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [← Multiset.cons_coe, Multiset.count_cons, ih, List.count_cons]
    by_cases h : a = b <;> [simp [h]; simp [h, Ne.symm h]]

private lemma count_parts_eq_count_sort {n : ℕ} (p : n.Partition) (a : ℕ) :
    p.parts.count a = (p.parts.sort (· ≥ ·)).count a := by
  conv_lhs => rw [← Multiset.sort_eq p.parts (· ≥ ·)]
  exact count_coe_list a _

private lemma spt_eq_sum_image_sort (n : ℕ) :
    spt n = ∑ w ∈ (Finset.univ : Finset n.Partition).image (fun p ↦ p.parts.sort (· ≥ ·)),
      w.count (w.toFinset.min.getD 0) := by
  rw [spt_def, Finset.sum_image fun _ _ _ _ h ↦ sort_parts_injective h]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [smallestPart_eq_sort_min, count_parts_eq_count_sort]

private lemma sort_parts_spec {n : ℕ} (p : n.Partition) :
    (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) ∧
      (∀ x ∈ p.parts.sort (· ≥ ·), 0 < x) ∧ (p.parts.sort (· ≥ ·)).sum = n :=
  ⟨Multiset.pairwise_sort _ _, fun _ hx ↦ p.parts_pos (by simpa using hx), sum_sort_parts p⟩

private lemma image_sort_parts_eq {n : ℕ} (s : Finset (List ℕ))
    (hsub : ∀ p : n.Partition, p.parts.sort (· ≥ ·) ∈ s)
    (hsup : ∀ w ∈ s, w.Pairwise (· ≥ ·) ∧ (∀ a ∈ w, 0 < a) ∧ w.sum = n) :
    (Finset.univ : Finset n.Partition).image (fun p ↦ p.parts.sort (· ≥ ·)) = s := by
  ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ hsub p, fun hw ↦
    ⟨ofList n w (hsup w hw).2.1 (hsup w hw).2.2, sort_coe_of_pairwise (hsup w hw).1⟩⟩

private lemma image_sort_parts_one :
    (Finset.univ : Finset (Nat.Partition 1)).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[1]} :=
  image_sort_parts_eq _ (fun p ↦ by
    obtain ⟨hs, hp, hsum⟩ := sort_parts_spec p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    (rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp_all); omega) (by decide)

private lemma image_sort_parts_two :
    (Finset.univ : Finset (Nat.Partition 2)).image (fun p ↦ p.parts.sort (· ≥ ·)) = {[2], [1, 1]} :=
  image_sort_parts_eq _ (fun p ↦ by
    obtain ⟨hs, hp, hsum⟩ := sort_parts_spec p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega) (by decide)

private lemma image_sort_parts_three :
    (Finset.univ : Finset (Nat.Partition 3)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3], [2, 1], [1, 1, 1]} :=
  image_sort_parts_eq _ (fun p ↦ by
    obtain ⟨hs, hp, hsum⟩ := sort_parts_spec p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega) (by decide)

private lemma image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} :=
  image_sort_parts_eq _ (fun μ ↦ by simpa using sort_parts_four μ) (by decide)

private lemma image_sort_parts_five :
    (Finset.univ : Finset (Nat.Partition 5)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]} :=
  image_sort_parts_eq _ (fun μ ↦ by simpa using sort_parts_five μ) (by decide)

/-- At `n = 0`, the empty partition has no parts, so `spt 0 = 0`. -/
@[simp] theorem spt_zero : spt 0 = 0 := by simp [spt_def]

/-- Exact evaluation $\mathrm{spt}(1) = 1$. -/
theorem spt_one : spt 1 = 1 := by rw [spt_eq_sum_image_sort, image_sort_parts_one]; decide

/-- Exact evaluation $\mathrm{spt}(2) = 3$. -/
theorem spt_two : spt 2 = 3 := by rw [spt_eq_sum_image_sort, image_sort_parts_two]; decide

/-! ### Section 2: Restricted $\omega$-Overpartitions and $\overline{\mathrm{spt}}_\omega(n)$ -/

/-- A pair `(p, S)` is an $\omega$-restricted overpartition of `n` if `(p, S)` is an overpartition
of `n`, `p.smallestPart ∈ S`, and every odd part of `p` is strictly less than `2 * p.smallestPart`.
-/
def IsOmegaOverpartition {n : ℕ} (p : n.Partition) (S : Finset ℕ) : Prop :=
  IsOverpartition p S ∧ p.smallestPart ∈ S ∧ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart

theorem isOmegaOverpartition_def {n : ℕ} (p : n.Partition) (S : Finset ℕ) :
    IsOmegaOverpartition p S = (IsOverpartition p S ∧ p.smallestPart ∈ S ∧
      ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart) := rfl

@[simp, grind =]
theorem isOmegaOverpartition_iff {n : ℕ} {p : n.Partition} {S : Finset ℕ} :
    IsOmegaOverpartition p S ↔ IsOverpartition p S ∧ p.smallestPart ∈ S ∧
      ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart := Iff.rfl

/-- Decidability of `IsOmegaOverpartition`. -/
instance instDecidableIsOmegaOverpartition {n : ℕ} (p : n.Partition) (S : Finset ℕ) :
    Decidable (IsOmegaOverpartition p S) :=
  inferInstanceAs (Decidable (IsOverpartition p S ∧ p.smallestPart ∈ S ∧
    ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart))

/-- The finite set of $\omega$-restricted overpartitions of `n`. -/
def omegaOverpartitions (n : ℕ) : Finset (n.Partition × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ IsOmegaOverpartition x.1 x.2

theorem omegaOverpartitions_def (n : ℕ) :
    omegaOverpartitions n = (overpartitions n).filter fun x ↦ IsOmegaOverpartition x.1 x.2 := rfl

@[simp, grind =]
theorem mem_omegaOverpartitions {n : ℕ} {x : n.Partition × Finset ℕ} :
    x ∈ omegaOverpartitions n ↔ IsOmegaOverpartition x.1 x.2 := by
  rw [omegaOverpartitions_def, Finset.mem_filter, mem_overpartitions, isOmegaOverpartition_iff]
  tauto

/-- There are no $\omega$-restricted overpartitions of `0` (`0 ∉ ∅`). -/
@[simp]
theorem omegaOverpartitions_zero : omegaOverpartitions 0 = ∅ := by
  ext ⟨p, S⟩
  simp only [mem_omegaOverpartitions, isOmegaOverpartition_iff, isOverpartition_iff,
    partition_zero_parts, Multiset.toFinset_zero, Finset.subset_empty, smallestPart_zero,
    Finset.notMem_empty, iff_false, not_and]
  rintro rfl h; exact False.elim (Finset.notMem_empty 0 h)

/-- The restricted overpartition smallest parts function $\overline{\mathrm{spt}}_\omega(n)$ of
Andrews, Dixit, Schultz, and Yee. -/
def sptOmega (n : ℕ) : ℕ := ∑ x ∈ omegaOverpartitions n, x.1.parts.count x.1.smallestPart

theorem sptOmega_def (n : ℕ) :
    sptOmega n = ∑ x ∈ omegaOverpartitions n, x.1.parts.count x.1.smallestPart := rfl

/-- At `n = 0`, `omegaOverpartitions 0` is empty, so $\overline{\mathrm{spt}}_\omega(0) = 0$. -/
@[simp] theorem sptOmega_zero : sptOmega 0 = 0 := by simp [sptOmega_def]

private lemma card_overlining_sets_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) :
    ((p.parts.toFinset.powerset).filter fun S ↦ p.smallestPart ∈ S).card =
      2 ^ (p.parts.toFinset.card - 1) := by
  have hmem : p.smallestPart ∈ p.parts.toFinset :=
    Multiset.mem_toFinset.mpr (smallestPart_mem_parts hn p)
  rw [show ((p.parts.toFinset.powerset).filter fun S ↦ p.smallestPart ∈ S).card =
      (p.parts.toFinset.erase p.smallestPart).powerset.card from
    Finset.card_bij (fun S _ ↦ S.erase p.smallestPart)
      (fun S hS ↦ Finset.mem_powerset.mpr
        (Finset.erase_subset_erase _ (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)))
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq])
      (fun T hT ↦ ⟨insert p.smallestPart T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset hmem ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset _ _))),
          Finset.mem_insert_self _ _⟩,
        Finset.erase_insert fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl⟩),
    Finset.card_powerset, Finset.card_erase_of_mem hmem]

/-- Fiberwise formula for $\overline{\mathrm{spt}}_\omega(n)$: grouping `(p, S)` by `p` expresses
`sptOmega n` as the sum of `2 ^ (p.parts.toFinset.card - 1) * p.parts.count p.smallestPart` over
partitions `p` of `n` whose odd parts satisfy `a < 2 * p.smallestPart`. -/
theorem sptOmega_eq_sum_filter (n : ℕ) :
    sptOmega n =
      ∑ p ∈ Finset.univ.filter
          (fun p : n.Partition ↦ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart),
        2 ^ (p.parts.toFinset.card - 1) * p.parts.count p.smallestPart := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sptOmega_def]
    let validP : Finset n.Partition :=
      Finset.univ.filter fun p ↦ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart
    have hmaps : ∀ x ∈ omegaOverpartitions n, x.1 ∈ validP := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_omegaOverpartitions.mp hx).2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_odd := (Finset.mem_filter.mp hp).2
    let emb : Finset ℕ ↪ n.Partition × Finset ℕ := ⟨(p, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hfib : ((omegaOverpartitions n).filter fun x ↦ x.1 = p) =
        ((p.parts.toFinset.powerset).filter fun S ↦ p.smallestPart ∈ S).map emb := by
      ext ⟨q, S⟩
      simp only [Finset.mem_filter, mem_omegaOverpartitions, isOmegaOverpartition_iff,
        isOverpartition_iff, Finset.mem_map, Finset.mem_powerset]
      exact ⟨by rintro ⟨⟨hS, hsm, _⟩, rfl⟩; exact ⟨S, ⟨hS, hsm⟩, rfl⟩,
        by rintro ⟨S', ⟨hS', hsm'⟩, hpair⟩
           obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨⟨hS', hsm', hp_odd⟩, rfl⟩⟩
    rw [hfib, Finset.sum_map]
    have hval : ∀ S : Finset ℕ, (emb S).1.parts.count (emb S).1.smallestPart =
        p.parts.count p.smallestPart := fun _ ↦ rfl
    simp_rw [hval, Finset.sum_const, smul_eq_mul, card_overlining_sets_of_pos hn p]

private lemma sptOmega_eq_sum_image_sort (n : ℕ) :
    sptOmega n =
      ∑ w ∈ ((Finset.univ : Finset n.Partition).image (fun p ↦ p.parts.sort (· ≥ ·))).filter
          (fun w ↦ ∀ a ∈ w, Odd a → a < 2 * w.toFinset.min.getD 0),
        2 ^ (w.toFinset.card - 1) * w.count (w.toFinset.min.getD 0) := by
  rw [sptOmega_eq_sum_filter, Finset.filter_image,
    Finset.sum_image fun _ _ _ _ h ↦ sort_parts_injective h]
  have hflt :
      (Finset.univ.filter fun p : n.Partition ↦
        ∀ a ∈ p.parts.sort (· ≥ ·), Odd a → a < 2 * (p.parts.sort (· ≥ ·)).toFinset.min.getD 0) =
      Finset.univ.filter (fun p : n.Partition ↦ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart) := by
    ext p; simp [← smallestPart_eq_sort_min, Multiset.mem_sort]
  rw [hflt]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [parts_toFinset_eq_sort_toFinset, smallestPart_eq_sort_min, count_parts_eq_count_sort]

/-- Exact evaluation $\overline{\mathrm{spt}}_\omega(1) = 1$. -/
theorem sptOmega_one : sptOmega 1 = 1 := by
  rw [sptOmega_eq_sum_image_sort, image_sort_parts_one]; decide
/-- Exact evaluation $\overline{\mathrm{spt}}_\omega(2) = 3$. -/
theorem sptOmega_two : sptOmega 2 = 3 := by
  rw [sptOmega_eq_sum_image_sort, image_sort_parts_two]; decide
/-- Exact evaluation $\overline{\mathrm{spt}}_\omega(3) = 6$. -/
theorem sptOmega_three : sptOmega 3 = 6 := by
  rw [sptOmega_eq_sum_image_sort, image_sort_parts_three]; decide
/-- Exact evaluation $\overline{\mathrm{spt}}_\omega(4) = 11$. -/
theorem sptOmega_four : sptOmega 4 = 11 := by
  rw [sptOmega_eq_sum_image_sort, image_sort_parts_four]; decide
/-- Exact evaluation $\overline{\mathrm{spt}}_\omega(5) = 18$. -/
theorem sptOmega_five : sptOmega 5 = 18 := by
  rw [sptOmega_eq_sum_image_sort, image_sort_parts_five]; decide

/-- Positive and negative benchmark checks for `IsOmegaOverpartition` at `n = 4`,
separating both the smallest-part overlining requirement and the odd-part upper bound. -/
theorem exists_isOmegaOverpartition_and_not_four :
    (∃ p : Nat.Partition 4, ∃ S : Finset ℕ, IsOmegaOverpartition p S) ∧
    (∃ p : Nat.Partition 4, ∃ S : Finset ℕ,
      IsOverpartition p S ∧ (∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart) ∧
        ¬ IsOmegaOverpartition p S) ∧
    (∃ p : Nat.Partition 4, ∃ S : Finset ℕ,
      IsOverpartition p S ∧ p.smallestPart ∈ S ∧ ¬ IsOmegaOverpartition p S) := by
  let p211 : Nat.Partition 4 := ofList 4 [2, 1, 1] (by decide) rfl
  let p31 : Nat.Partition 4 := ofList 4 [3, 1] (by decide) rfl
  have hsm211 : p211.smallestPart = 1 := by
    rw [smallestPart_eq_iff Nat.one_pos]; simp [p211, ofList]
  have hsm31 : p31.smallestPart = 1 := by
    rw [smallestPart_eq_iff Nat.one_pos]; simp [p31, ofList]
  refine ⟨⟨p211, {1, 2}, ?_⟩, ⟨p211, {2}, ?_⟩, ⟨p31, {1, 3}, ?_⟩⟩
  · rw [isOmegaOverpartition_iff, isOverpartition_iff, hsm211]
    exact ⟨by simp only [p211, ofList]; decide, by simp, by simp [p211, ofList]⟩
  · rw [isOmegaOverpartition_iff, isOverpartition_iff, hsm211]; simp [p211, ofList]
  · rw [isOmegaOverpartition_iff, isOverpartition_iff, hsm31]
    refine ⟨by simp only [p31, ofList]; decide, by simp, fun h ↦ ?_⟩
    have hlt := h.2.2 3 (by simp [p31, ofList]) (by decide); omega

/-! ### Section 3: Andrews--Dixit--Schultz--Yee Generating Series and Product Simplification -/

open PowerSeries QAnalogue

/-- Ordinary formal power series $\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(n) X^n$ in
`R⟦X⟧`. -/
noncomputable def sptOmegaSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (sptOmega n : R)
theorem sptOmegaSeries_def (R : Type*) [Semiring R] :
    sptOmegaSeries R = PowerSeries.mk fun n ↦ (sptOmega n : R) := rfl
@[simp, grind =] theorem coeff_sptOmegaSeries (R : Type*) [Semiring R] (n : ℕ) :
    (sptOmegaSeries R).coeff n = (sptOmega n : R) := PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_sptOmegaSeries (R : Type*) [Semiring R] :
    (sptOmegaSeries R).constantCoeff = 0 := by simp [← PowerSeries.coeff_zero_eq_constantCoeff]
@[simp] theorem map_sptOmegaSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (sptOmegaSeries R) = sptOmegaSeries S := by ext n; simp

/-- The `m`-th summand of the Andrews--Dixit--Schultz--Yee generating series (`0` at `m = 0`, and
$X^m (-X^{m+1}; X)_m (-X^{2m+2}; X^2)_\infty / ((1 - X^m)^2 (X^{m+1}; X)_m (X^{2m+2}; X^2)_\infty)$
for `m ≥ 1`). -/
noncomputable def adsyTerm (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  if m = 0 then 0 else
    let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    X ^ m * qPochhammer (-X ^ (m + 1)) X m * (∏' j : ℕ, (1 + X ^ (2 * m + 2) * (X ^ 2) ^ j)) *
      Ring.inverse ((1 - X ^ m) ^ 2 * qPochhammer (X ^ (m + 1)) X m *
        (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j)))
theorem adsyTerm_def (R : Type*) [CommRing R] (m : ℕ) :
    adsyTerm R m = if m = 0 then 0 else
      let : TopologicalSpace R := ⊥
      have : DiscreteTopology R := ⟨rfl⟩
      X ^ m * qPochhammer (-X ^ (m + 1)) X m * (∏' j : ℕ, (1 + X ^ (2 * m + 2) * (X ^ 2) ^ j)) *
        Ring.inverse ((1 - X ^ m) ^ 2 * qPochhammer (X ^ (m + 1)) X m *
          (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j))) := rfl
@[simp, grind =] theorem adsyTerm_zero (R : Type*) [CommRing R] : adsyTerm R 0 = 0 := by
  simp [adsyTerm_def]

/-- For every `m : ℕ`, `X ^ m` divides `adsyTerm R m` in `R⟦X⟧`. -/
theorem X_pow_dvd_adsyTerm (R : Type*) [CommRing R] (m : ℕ) :
    (X : R⟦X⟧) ^ m ∣ adsyTerm R m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [adsyTerm_def, ite_eq_right hm]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right (X ^ m) _) _) _

@[simp] theorem constantCoeff_adsyTerm (R : Type*) [CommRing R] (m : ℕ) :
    (adsyTerm R m).constantCoeff = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · exact X_dvd_iff.mp <|
      (pow_one (X : R⟦X⟧) ▸ pow_dvd_pow (X : R⟦X⟧) (Nat.one_le_iff_ne_zero.mpr hm)).trans
        (X_pow_dvd_adsyTerm R m)

private lemma ringInverse_mul {A : Type*} [CommRing A] {a b : A} (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse (a * b) = Ring.inverse a * Ring.inverse b := by
  symm; refine eq_ringInverse_of_mul_eq_one ?_
  calc Ring.inverse a * Ring.inverse b * (a * b)
      = (a * Ring.inverse a) * (b * Ring.inverse b) := by ring
    _ = 1 := by rw [Ring.mul_inverse_cancel a ha, Ring.mul_inverse_cancel b hb, mul_one]

private lemma ringInverse_sq {A : Type*} [CommRing A] {a : A} (ha : IsUnit a) :
    Ring.inverse (a ^ 2) = Ring.inverse a ^ 2 := by rw [sq, ringInverse_mul ha ha, ← sq]

private lemma mul_ringInverse_eq_of_mul_eq {A : Type*} [CommRing A] {a b u v : A}
    (hb : IsUnit b) (hv : IsUnit v) (h : a * v = u * b) :
    a * Ring.inverse b = u * Ring.inverse v := by
  calc a * Ring.inverse b
      = a * v * (Ring.inverse b * Ring.inverse v) := by
          rw [mul_assoc a v, mul_left_comm v, Ring.mul_inverse_cancel v hv, mul_one]
    _ = u * (b * Ring.inverse b) * Ring.inverse v := by rw [h]; ring
    _ = u * Ring.inverse v := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private lemma isUnit_of_cc_one {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    IsUnit f := isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)

private lemma isUnit_qPochhammer_cc_zero {R : Type*} [CommRing R] {a : R⟦X⟧}
    (ha : constantCoeff a = 0) (q : R⟦X⟧) (n : ℕ) : IsUnit (qPochhammer a q n) :=
  isUnit_of_cc_one <| by
    rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp [ha]

private lemma prod_range_mul_tprod_add {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    [IsTopologicalRing R] {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1)
    (N : ℕ) : (∏ i ∈ Finset.range N, g i) * (∏' j : ℕ, g (N + j)) = ∏' i : ℕ, g i := by
  choose B hB using hg
  have hm : Multipliable (fun j : ℕ ↦ g (j + N)) :=
    (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun d ↦ Finset.range (B d)) fun d j hj ↦
      hB d (j + N) (by have := Nat.le_of_not_lt (Finset.mem_range.not.mp hj); omega)).multipliable
  simpa only [add_comm N] using hm.prod_mul_tprod_nat_mul'

/-- In any Hausdorff topology on a commutative ring `R`, `adsyTerm R m` (`1 ≤ m`) agrees with the
literal $q$-Pochhammer infinite-product quotient in `PowerSeries.WithPiTopology`. -/
theorem adsyTerm_eq_qPochhammer_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {m : ℕ} (hm : 1 ≤ m) :
    adsyTerm R m =
      X ^ m * qPochhammer (-X ^ (m + 1)) X m *
        (∏' j : ℕ, (1 - (-X ^ (2 * m + 2)) * (X ^ 2) ^ j)) *
        Ring.inverse ((1 - X ^ m) ^ 2 * qPochhammer (X ^ (m + 1)) X m *
          (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j))) := by
  have hm0 : m ≠ 0 := by omega
  have hq : constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
  rw [adsyTerm_def, ite_eq_right hm0]; dsimp only; simp only [neg_mul, sub_neg_eq_add]
  rw [(hasProd_one_add_mul_pow ((X : R⟦X⟧) ^ (2 * m + 2)) hq).tprod_eq,
    (hasProd_one_sub_mul_pow ((X : R⟦X⟧) ^ (2 * m + 2)) hq).tprod_eq]
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [(hasProd_one_add_mul_pow ((X : R⟦X⟧) ^ (2 * m + 2)) hq).tprod_eq,
    (hasProd_one_sub_mul_pow ((X : R⟦X⟧) ^ (2 * m + 2)) hq).tprod_eq]

/-- Factored three-quotient form of `adsyTerm` over any Hausdorff commutative ring `R`
and `1 ≤ m`. -/
theorem adsyTerm_eq_mul_ringInverse_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {m : ℕ} (hm : 1 ≤ m) :
    adsyTerm R m =
      (X ^ m * Ring.inverse ((1 - X ^ m) ^ 2)) *
        (qPochhammer (-X ^ (m + 1)) X m * Ring.inverse (qPochhammer (X ^ (m + 1)) X m)) *
        ((∏' j : ℕ, (1 + X ^ (2 * m + 2) * (X ^ 2) ^ j)) *
          Ring.inverse (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j))) := by
  have hm0 : m ≠ 0 := by omega
  have hu1 : IsUnit ((1 - (X : R⟦X⟧) ^ m) ^ 2) := (isUnit_of_cc_one (by simp [hm0])).pow 2
  have hu2 : IsUnit (qPochhammer ((X : R⟦X⟧) ^ (m + 1)) X m) :=
    isUnit_qPochhammer_cc_zero (by simp) X m
  have hu3 : IsUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j)) :=
    isUnit_tprod_one_sub_mul_pow (by simp) (by simp)
  rw [adsyTerm_eq_qPochhammer_tprod R hm, ringInverse_mul (hu1.mul hu2) hu3,
    ringInverse_mul hu1 hu2]
  simp only [neg_mul, sub_neg_eq_add]; ring

private lemma map_tprod_one_add_mul_pow {R S : Type*} [CommRing R] [CommRing S]
    [TopologicalSpace R] [T2Space R] [TopologicalSpace S] [T2Space S]
    (f : R →+* S) (c : R⟦X⟧) {q : R⟦X⟧} (hq : constantCoeff q = 0) :
    PowerSeries.map f (∏' j : ℕ, (1 + c * q ^ j)) =
      ∏' j : ℕ, (1 + PowerSeries.map f c * (PowerSeries.map f q) ^ j) := by
  have hqf : constantCoeff (PowerSeries.map f q) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq,
      map_zero]
  rw [(hasProd_one_add_mul_pow c hq).tprod_eq,
    (hasProd_one_add_mul_pow (PowerSeries.map f c) hqf).tprod_eq]
  ext d; rw [coeff_map, coeff_mk, coeff_mk, ← coeff_map]; simp

@[simp]
theorem map_adsyTerm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) :
    PowerSeries.map f (adsyTerm R m) = adsyTerm S m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · let : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    let : TopologicalSpace S := ⊥
    have : DiscreteTopology S := ⟨rfl⟩
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hqR : constantCoeff ((X : R⟦X⟧) ^ 2) = 0 := by simp
    rw [adsyTerm_eq_qPochhammer_tprod R hm1, adsyTerm_eq_qPochhammer_tprod S hm1]
    set denR : R⟦X⟧ := (1 - X ^ m) ^ 2 * qPochhammer (X ^ (m + 1)) X m *
      (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j))
    set denS : S⟦X⟧ := (1 - X ^ m) ^ 2 * qPochhammer (X ^ (m + 1)) X m *
      (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j))
    have hden_unit : IsUnit denR := (((isUnit_of_cc_one (by simp [hm0])).pow 2).mul
      (isUnit_qPochhammer_cc_zero (by simp) X m)).mul
      (isUnit_tprod_one_sub_mul_pow (by simp) hqR)
    have hmap_sub : PowerSeries.map f (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j)) =
        ∏' j : ℕ, (1 - (X : S⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j) := by
      simpa [sub_eq_add_neg] using map_tprod_one_add_mul_pow f (-(X : R⟦X⟧) ^ (2 * m + 2)) hqR
    have hmap_add :
        PowerSeries.map f (∏' j : ℕ, (1 - (-(X : R⟦X⟧) ^ (2 * m + 2)) * (X ^ 2) ^ j)) =
          ∏' j : ℕ, (1 - (-(X : S⟦X⟧) ^ (2 * m + 2)) * (X ^ 2) ^ j) := by
      simpa using map_tprod_one_add_mul_pow f ((X : R⟦X⟧) ^ (2 * m + 2)) hqR
    have hinv_map : PowerSeries.map f (Ring.inverse denR) = Ring.inverse denS := by
      refine eq_ringInverse_of_mul_eq_one ?_
      have hden_map : PowerSeries.map f denR = denS := by
        simp only [denR, denS, map_mul, map_pow, map_sub, map_one, map_X,
          QAnalogue.map_qPochhammer (PowerSeries.map f), hmap_sub]
      rw [← hden_map, ← map_mul, Ring.inverse_mul_cancel denR hden_unit, map_one]
    simp only [map_mul, map_pow, map_X, QAnalogue.map_qPochhammer (PowerSeries.map f),
      map_neg, hmap_add, hinv_map]

private lemma prod_one_add_X_pow_two_mul {R : Type*} [CommRing R] (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), (1 + (X : R⟦X⟧) ^ (i + 1)) =
      (∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (2 * i + 1))) *
        (∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (2 * (i + 1)))) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; ring

private lemma prod_one_sub_mul_one_add_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    (∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))) *
        (∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (i + 1))) =
      ∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show 2 * (i + 1) = (i + 1) + (i + 1) by omega, pow_add]; ring

private lemma prod_one_sub_X_pow_two_mul {R : Type*} [CommRing R] (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), (1 - (X : R⟦X⟧) ^ (i + 1)) =
      (∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))) * qPochhammer (X ^ (m + 1)) X m := by
  rw [show 2 * m = m + m by omega, Finset.prod_range_add, qPochhammer_def]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add, show m + j + 1 = m + 1 + j by omega]

private lemma prod_one_add_X_pow_two_mul_eq_qPochhammer {R : Type*} [CommRing R] (m : ℕ) :
    ∏ i ∈ Finset.range (2 * m), (1 + (X : R⟦X⟧) ^ (i + 1)) =
      (∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (i + 1))) * qPochhammer (-X ^ (m + 1)) X m := by
  rw [show 2 * m = m + m by omega, Finset.prod_range_add, qPochhammer_def]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add, ← pow_add, show m + j + 1 = m + 1 + j by omega]

/-- Algebraic simplification of `adsyTerm`: for every commutative ring `R` and `1 ≤ m`,
`adsyTerm R m` factors as $(E(X^4) / E(X^2)^2)$ times the rational finite product
$X^m (X; X)_{m-1}^2 (-X; X^2)_m / (X; X)_{2m}$. -/
theorem adsyTerm_eq_pentagonalSeries_mul (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    adsyTerm R m =
      (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2) *
        (X ^ m * (∏ i ∈ Finset.range (m - 1), (1 - X ^ (i + 1))) ^ 2 *
          (∏ i ∈ Finset.range m, (1 + X ^ (2 * i + 1))) *
          Ring.inverse (∏ i ∈ Finset.range (2 * m), (1 - X ^ (i + 1)))) := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have hm0 : m ≠ 0 := by omega
  set E2 : R⟦X⟧ := expand 2 (NeZero.ne 2) (pentagonalSeries R)
  set E4 : R⟦X⟧ := expand 4 (NeZero.ne 4) (pentagonalSeries R)
  set PinfPlus : R⟦X⟧ := ∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j)
  set PinfMinus : R⟦X⟧ := ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j)
  set Qplus : R⟦X⟧ := qPochhammer (-(X : R⟦X⟧) ^ (m + 1)) X m
  set Qminus : R⟦X⟧ := qPochhammer ((X : R⟦X⟧) ^ (m + 1)) X m
  set Am1 : R⟦X⟧ := ∏ i ∈ Finset.range (m - 1), (1 - (X : R⟦X⟧) ^ (i + 1))
  set Am : R⟦X⟧ := ∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))
  set A2m : R⟦X⟧ := ∏ i ∈ Finset.range (2 * m), (1 - (X : R⟦X⟧) ^ (i + 1))
  set Bm : R⟦X⟧ := ∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (i + 1))
  set OddPlus : R⟦X⟧ := ∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (2 * i + 1))
  set EvenPlus : R⟦X⟧ := ∏ i ∈ Finset.range m, (1 + (X : R⟦X⟧) ^ (2 * (i + 1)))
  set EvenMinus : R⟦X⟧ := ∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (2 * (i + 1)))
  have hAm_split : Am = Am1 * (1 - X ^ m) := by
    dsimp only [Am, Am1]; conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.prod_range_succ]
    rw [show m - 1 + 1 = m by omega]
  have hEvenMinus_mul : EvenMinus * PinfMinus = E2 := by
    have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : R⟦X⟧) ^ (d + 1) ∣ (1 - (X : R⟦X⟧) ^ (2 * (i + 1))) - 1 := fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))⟩
    have hsh := prod_range_mul_tprod_add hdvd m
    rw [← expand_pentagonalSeries_eq_tprod (NeZero.ne 2)] at hsh
    refine Eq.trans (congrArg (EvenMinus * ·) (tprod_congr fun j ↦ ?_)) hsh
    rw [← pow_mul, ← pow_add, show 2 * (m + j + 1) = 2 * m + 2 + 2 * j by omega]
  have hEvenPlus_mul : EvenPlus * PinfPlus * E2 = E4 := by
    have hdvd : ∀ d, ∃ B, ∀ i, B ≤ i →
        (X : R⟦X⟧) ^ (d + 1) ∣ (1 + (X : R⟦X⟧) ^ (2 * (i + 1))) - 1 := fun d ↦ ⟨d + 1, fun i hi ↦ by
      rw [add_sub_cancel_left]; exact pow_dvd_pow (X : R⟦X⟧) (by omega)⟩
    have hmul : Multipliable (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1))) := by
      convert multipliable_one_add_mul_pow (X : R⟦X⟧) (constantCoeff_X (R := R)) using 2 with n
      rw [pow_succ']
    have hexp := congrArg (expand 2 (NeZero.ne 2))
      (tprod_one_add_succ_mul_pentagonalSeries (R := R))
    rw [map_mul, expand_tprod hmul 2 (NeZero.ne 2),
      ← expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)] at hexp
    have hexp' : (∏' i : ℕ, expand 2 (NeZero.ne 2) (1 + (X : R⟦X⟧) ^ (i + 1))) * E2 = E4 := hexp
    have hPinf : PinfPlus = ∏' j : ℕ, (1 + (X : R⟦X⟧) ^ (2 * (m + j + 1))) := tprod_congr fun j ↦ by
      rw [← pow_mul, ← pow_add, show 2 * (m + j + 1) = 2 * m + 2 + 2 * j by omega]
    rw [hPinf, prod_range_mul_tprod_add hdvd m, ← hexp']
    congr 1; refine tprod_congr fun i ↦ ?_; rw [map_add, map_one, map_pow, expand_X, ← pow_mul]
  have hub : IsUnit ((1 - (X : R⟦X⟧) ^ m) ^ 2 * Qminus * PinfMinus) :=
    (((isUnit_of_cc_one (by simp [hm0])).pow 2).mul (isUnit_qPochhammer_cc_zero (by simp) X m)).mul
      (isUnit_tprod_one_sub_mul_pow (by simp) (by simp))
  have huE2 : IsUnit E2 := isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have huA2m : IsUnit A2m :=
    isUnit_of_cc_one (by rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp)
  have hclear : (X ^ m * Qplus * PinfPlus) * (E2 ^ 2 * A2m) =
      (E4 * X ^ m * Am1 ^ 2 * OddPlus) * ((1 - X ^ m) ^ 2 * Qminus * PinfMinus) := by
    refine (isUnit_of_cc_one (f := Bm)
      (by rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp)).mul_right_cancel ?_
    calc (X ^ m * Qplus * PinfPlus) * (E2 ^ 2 * A2m) * Bm
        = X ^ m * OddPlus * (EvenPlus * PinfPlus * E2) * E2 * A2m := by
            rw [show (X ^ m * Qplus * PinfPlus) * (E2 ^ 2 * A2m) * Bm =
              X ^ m * (Bm * Qplus) * PinfPlus * E2 * E2 * A2m by ring,
              (prod_one_add_X_pow_two_mul_eq_qPochhammer m).symm.trans
                (prod_one_add_X_pow_two_mul m)]; ring
      _ = X ^ m * OddPlus * E4 * (Am ^ 2 * Bm * Qminus * PinfMinus) := by
            rw [hEvenPlus_mul, ← hEvenMinus_mul, show A2m = Am * Qminus from
              prod_one_sub_X_pow_two_mul m, show EvenMinus = Am * Bm from
              (prod_one_sub_mul_one_add_X_pow m).symm]; ring
      _ = (E4 * X ^ m * Am1 ^ 2 * OddPlus) * ((1 - X ^ m) ^ 2 * Qminus * PinfMinus) * Bm := by
            rw [hAm_split]; ring
  have hmain := mul_ringInverse_eq_of_mul_eq hub ((huE2.pow 2).mul huA2m) hclear
  rw [adsyTerm_def, ite_eq_right hm0]; dsimp only
  change X ^ m * Qplus * PinfPlus * Ring.inverse ((1 - X ^ m) ^ 2 * Qminus * PinfMinus) =
    (E4 * Ring.inverse E2 ^ 2) * (X ^ m * Am1 ^ 2 * OddPlus * Ring.inverse A2m)
  rw [hmain, ringInverse_mul (huE2.pow 2) huA2m, ringInverse_sq huE2]; ring

/-! ### Section 4: Proof of the Andrews--Dixit--Schultz--Yee Generating Function Identity -/

section ADSYGeneratingSeries

private def adsyWeightZero (m a _c : ℕ) : ℤ := if m < a ∧ (Odd a → a < 2 * m) then 2 else 0
private def adsyWeightOne (m a c : ℕ) : ℤ := if a = m then (c : ℤ) else adsyWeightZero m a c

private lemma prod_adsyWeight_sub_eq {d m : ℕ} (hm : 0 < m) (p : d.Partition) :
    p.parts.toFinsupp.prod (adsyWeightOne m) - p.parts.toFinsupp.prod (adsyWeightZero m) =
      if p.smallestPart = m ∧ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart then
        ((2 ^ (p.parts.toFinset.card - 1) * p.parts.count p.smallestPart : ℕ) : ℤ) else 0 := by
  simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply]
  by_cases hm_mem : m ∈ p.parts.toFinset
  · have hm_parts : m ∈ p.parts := Multiset.mem_toFinset.mp hm_mem
    have hzero : ∏ a ∈ p.parts.toFinset, adsyWeightZero m a (p.parts.count a) = 0 :=
      Finset.prod_eq_zero (f := fun x ↦ adsyWeightZero m x (p.parts.count x)) hm_mem
        (ite_eq_right fun h ↦ lt_irrefl m h.1)
    rw [hzero, sub_zero, ← Finset.mul_prod_erase p.parts.toFinset _ hm_mem,
      show adsyWeightOne m m (p.parts.count m) = (p.parts.count m : ℤ) by simp [adsyWeightOne],
      Finset.prod_congr rfl fun a ha ↦ (by
        simp [adsyWeightOne, (Finset.mem_erase.mp ha).1] :
          adsyWeightOne m a (p.parts.count a) = adsyWeightZero m a (p.parts.count a))]
    by_cases hcond : p.smallestPart = m ∧ ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart
    · rw [ite_eq_left hcond, hcond.1]
      have hall : ∀ a ∈ p.parts.toFinset.erase m,
          adsyWeightZero m a (p.parts.count a) = 2 := fun a ha ↦ by
        obtain ⟨hne, ha_fin⟩ := Finset.mem_erase.mp ha
        have ha_mem := Multiset.mem_toFinset.mp ha_fin
        exact ite_eq_left ⟨lt_of_le_of_ne (hcond.1 ▸ p.smallestPart_le_of_mem ha_mem)
          hne.symm, fun ho ↦ hcond.1 ▸ hcond.2 a ha_mem ho⟩
      rw [Finset.prod_congr rfl hall, Finset.prod_const, Finset.card_erase_of_mem hm_mem]
      push_cast; ring
    · rw [ite_eq_right hcond]
      have hexists : ∃ a ∈ p.parts.toFinset.erase m, ¬ (m < a ∧ (Odd a → a < 2 * m)) := by
        by_contra! hall; apply hcond
        have hsm : p.smallestPart = m := (Nat.Partition.smallestPart_eq_iff hm).mpr
          ⟨hm_parts, fun a ha ↦ by
            rcases eq_or_ne a m with rfl | hne
            · exact le_rfl
            · exact (hall a (Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr ha⟩)).1.le⟩
        refine ⟨hsm, fun a ha ho ↦ ?_⟩
        rw [hsm]; rcases eq_or_ne a m with rfl | hne
        · omega
        · exact (hall a (Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr ha⟩)).2 ho
      obtain ⟨a, ha_mem, ha_not⟩ := hexists
      rw [Finset.prod_eq_zero (f := fun x ↦ adsyWeightZero m x (p.parts.count x))
        ha_mem (ite_eq_right ha_not), mul_zero]
  · have hsm_ne : p.smallestPart ≠ m := fun h ↦
      hm_mem (Multiset.mem_toFinset.mpr ((Nat.Partition.smallestPart_eq_iff hm).mp h).1)
    rw [ite_eq_right (fun h ↦ hsm_ne h.1), sub_eq_zero]
    exact Finset.prod_congr rfl fun a ha ↦ by
      simp [adsyWeightOne, show a ≠ m from fun h ↦ hm_mem (h ▸ ha)]

private lemma coeff_genFun_adsyWeight_sub (m d : ℕ) (hm : 0 < m) :
    coeff d (Nat.Partition.genFun (adsyWeightOne m) - Nat.Partition.genFun (adsyWeightZero m)) =
      ∑ p ∈ Finset.univ.filter (fun p : d.Partition ↦ p.smallestPart = m ∧
          ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart),
        ((2 ^ (p.parts.toFinset.card - 1) * p.parts.count p.smallestPart : ℕ) : ℤ) := by
  rw [map_sub, Nat.Partition.coeff_genFun, Nat.Partition.coeff_genFun, ← Finset.sum_sub_distrib,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ prod_adsyWeight_sub_eq hm p

private lemma tsum_smul_X_pow_eq_mul_expand (a : ℕ → ℤ) {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, a (j + 1) • (X : ℤ⟦X⟧) ^ (m * (j + 1))) =
      X ^ m * expand m hm (PowerSeries.mk fun q ↦ a (q + 1)) := by
  have hsumm : Summable (fun j : ℕ ↦ a (j + 1) • (X : ℤ⟦X⟧) ^ (m * (j + 1))) :=
    Nat.Partition.summable_genFun_term' (fun _ c ↦ a c) hm
  ext n; rw [hsumm.map_tsum _ (WithPiTopology.continuous_coeff ℤ n), coeff_X_pow_mul']
  by_cases hex : ∃ q : ℕ, n = m * (q + 1)
  · obtain ⟨q, rfl⟩ := hex
    have hmn : m ≤ m * (q + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos q)
    have hsub : m * (q + 1) - m = m * q := by rw [mul_add, mul_one]; omega
    rw [ite_eq_left hmn, hsub, coeff_expand_mul, coeff_mk, tsum_eq_single q]
    · rw [map_smul, coeff_X_pow, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j hj
      have hne : m * (q + 1) ≠ m * (j + 1) := fun heq ↦
        hj (Nat.succ.inj (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) heq)).symm
      rw [map_smul, coeff_X_pow, ite_eq_right hne, smul_zero]
  · have hnot : ∀ j : ℕ, (coeff n) (a (j + 1) • (X : ℤ⟦X⟧) ^ (m * (j + 1))) = 0 := fun j ↦ by
      rw [map_smul, coeff_X_pow, ite_eq_right (fun heq ↦ hex ⟨j, heq⟩), smul_zero]
    simp_rw [hnot, tsum_zero]; split_ifs with hmn
    · symm; refine coeff_expand_of_not_dvd m hm _ fun ⟨q, hq⟩ ↦ hex ⟨q, ?_⟩
      rw [mul_add, mul_one]; omega
    · rfl

private lemma tsum_linear_X_pow_mul_sq {m : ℕ} (hm : m ≠ 0) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ (m * (j + 1))) * (1 - X ^ m) ^ 2 = X ^ m := by
  rw [tsum_smul_X_pow_eq_mul_expand (fun c ↦ (c : ℤ)) hm]
  have hmk : (PowerSeries.mk fun q : ℕ ↦ ((q + 1 : ℕ) : ℤ)) = (PowerSeries.mk 1) ^ 2 := by
    ext q; rw [coeff_mk, sq, coeff_mul]; simp [Finset.Nat.card_antidiagonal]
  rw [hmk, map_pow, ← PaperLib.PowerSeries.invOneSubXPow_eq_expand_mk_one hm]
  calc X ^ m * PaperLib.PowerSeries.invOneSubXPow ℤ m ^ 2 * (1 - X ^ m) ^ 2
      = X ^ m * (PaperLib.PowerSeries.invOneSubXPow ℤ m * (1 - X ^ m)) ^ 2 := by ring
    _ = X ^ m := by
      rw [PaperLib.PowerSeries.mul_one_sub_X_pow_invOneSubXPow hm, one_pow, mul_one]

private lemma one_add_tsum_two_X_pow_mul {k : ℕ} (hk : k ≠ 0) :
    (1 + ∑' j : ℕ, (2 : ℤ) • (X : ℤ⟦X⟧) ^ (k * (j + 1))) * (1 - X ^ k) = 1 + X ^ k := by
  rw [tsum_smul_X_pow_eq_mul_expand (fun _ ↦ (2 : ℤ)) hk]
  have hmk : (PowerSeries.mk fun _ : ℕ ↦ (2 : ℤ)) = C 2 * PowerSeries.mk 1 := by ext q; simp
  rw [hmk, map_mul, expand_C,
    ← PaperLib.PowerSeries.invOneSubXPow_eq_expand_mk_one hk, map_ofNat]
  calc (1 + X ^ k * (2 * PaperLib.PowerSeries.invOneSubXPow ℤ k)) * (1 - X ^ k)
      = (1 - X ^ k) +
          2 * X ^ k * (PaperLib.PowerSeries.invOneSubXPow ℤ k * (1 - X ^ k)) := by ring
    _ = 1 + X ^ k := by
      rw [PaperLib.PowerSeries.mul_one_sub_X_pow_invOneSubXPow hk, mul_one]; ring

private lemma X_pow_dvd_genFun_factor_sub_one (f : ℕ → ℕ → ℤ) (d : ℕ) :
    ∃ B : ℕ, ∀ i : ℕ, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣
      (1 + ∑' j : ℕ, f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) - 1 := by
  refine ⟨d + 1, fun i hi ↦ ?_⟩
  have hsumm : Summable (fun j : ℕ ↦ f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) :=
    Nat.Partition.summable_genFun_term f i
  rw [add_sub_cancel_left, X_pow_dvd_iff]; intro k hk
  rw [hsumm.map_tsum _ (WithPiTopology.continuous_coeff ℤ k)]
  have hzero : ∀ j : ℕ, (coeff k) (f (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 :=
    fun j ↦ by
      have hle : i + 1 ≤ (i + 1) * (j + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos j)
      rw [map_smul, coeff_X_pow, ite_eq_right (by omega), smul_zero]
  simp_rw [hzero, tsum_zero]

private noncomputable abbrev adsyFactorZero (m i : ℕ) : ℤ⟦X⟧ :=
  1 + ∑' j : ℕ, adsyWeightZero m (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))

private lemma adsyFactorZero_eq_one {m i : ℕ}
    (h : ¬ (m < i + 1 ∧ (Odd (i + 1) → i + 1 < 2 * m))) : adsyFactorZero m i = 1 := by
  dsimp only [adsyFactorZero]; simp_rw [show ∀ c, adsyWeightZero m (i + 1) c = 0 from
    fun _ ↦ ite_eq_right h, zero_smul, tsum_zero, add_zero]

private lemma adsyFactorZero_mul_one_sub {m i : ℕ}
    (h : m < i + 1 ∧ (Odd (i + 1) → i + 1 < 2 * m)) :
    adsyFactorZero m i * (1 - (X : ℤ⟦X⟧) ^ (i + 1)) = 1 + (X : ℤ⟦X⟧) ^ (i + 1) := by
  dsimp only [adsyFactorZero]
  simp_rw [show ∀ c, adsyWeightZero m (i + 1) c = 2 from fun _ ↦ ite_eq_left h]
  exact one_add_tsum_two_X_pow_mul (Nat.succ_ne_zero i)

private lemma genFun_adsyWeight_sub_eq_adsyTerm {m : ℕ} (hm : 1 ≤ m) :
    Nat.Partition.genFun (adsyWeightOne m) - Nat.Partition.genFun (adsyWeightZero m) =
      adsyTerm ℤ m := by
  have hm0 : m ≠ 0 := by omega
  set F1 : ℕ → ℤ⟦X⟧ := fun i ↦
    1 + ∑' j : ℕ, adsyWeightOne m (i + 1) (j + 1) • (X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))
  set G : ℤ⟦X⟧ := ∑' j : ℕ, ((j + 1 : ℕ) : ℤ) • (X : ℤ⟦X⟧) ^ (m * (j + 1))
  have hF0_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ adsyFactorZero m i - 1 :=
    X_pow_dvd_genFun_factor_sub_one (adsyWeightZero m)
  have hF1_dvd : ∀ d, ∃ B, ∀ i, B ≤ i → (X : ℤ⟦X⟧) ^ (d + 1) ∣ F1 i - 1 :=
    X_pow_dvd_genFun_factor_sub_one (adsyWeightOne m)
  have hF1_range : ∏ i ∈ Finset.range m, F1 i = 1 + G := by
    rw [show m = (m - 1) + 1 by omega, Finset.prod_range_succ,
      Finset.prod_eq_one fun i hi ↦ by
        have hlt := Finset.mem_range.mp hi
        have hnot : ¬ (m < i + 1 ∧ (Odd (i + 1) → i + 1 < 2 * m)) := fun h ↦ by omega
        dsimp only [F1]
        simp_rw [adsyWeightOne, ite_eq_right (show i + 1 ≠ m by omega),
          show ∀ c, adsyWeightZero m (i + 1) c = 0 from fun _ ↦ ite_eq_right hnot,
          zero_smul, tsum_zero, add_zero], one_mul]
    simp [F1, G, adsyWeightOne, show m - 1 + 1 = m by omega]
  have htail_eq : (∏' s : ℕ, F1 (m + s)) = ∏' s : ℕ, adsyFactorZero m (m + s) :=
    tprod_congr fun s ↦ by
      dsimp only [F1, adsyFactorZero]
      simp_rw [adsyWeightOne, ite_eq_right (show m + s + 1 ≠ m by omega)]
  have hgf0 : Nat.Partition.genFun (adsyWeightZero m) = ∏' s : ℕ, adsyFactorZero m (m + s) := by
    rw [Nat.Partition.genFun_eq_tprod]
    change ∏' i : ℕ, adsyFactorZero m i = ∏' s : ℕ, adsyFactorZero m (m + s)
    rw [← prod_range_mul_tprod_add hF0_dvd m, Finset.prod_eq_one fun i hi ↦
      adsyFactorZero_eq_one (by have := Finset.mem_range.mp hi; omega), one_mul]
  have hdiff : Nat.Partition.genFun (adsyWeightOne m) - Nat.Partition.genFun (adsyWeightZero m) =
      G * Nat.Partition.genFun (adsyWeightZero m) := by
    have hgf1 : Nat.Partition.genFun (adsyWeightOne m) =
        (1 + G) * Nat.Partition.genFun (adsyWeightZero m) := by
      rw [Nat.Partition.genFun_eq_tprod]
      change ∏' i : ℕ, F1 i = (1 + G) * Nat.Partition.genFun (adsyWeightZero m)
      rw [← prod_range_mul_tprod_add hF1_dvd m, hF1_range, htail_eq, ← hgf0]
    rw [hgf1]; ring
  have hF0_mid_split : Nat.Partition.genFun (adsyWeightZero m) =
      (∏ r ∈ Finset.range m, adsyFactorZero m (m + r)) *
        (∏' s : ℕ, adsyFactorZero m (2 * m + s)) := by
    rw [hgf0, ← prod_range_mul_tprod_add (g := fun s ↦ adsyFactorZero m (m + s))
      (fun d ↦ let ⟨B, hB⟩ := hF0_dvd d; ⟨B, fun s hs ↦ hB (m + s) (by omega)⟩) m]
    exact congrArg _ (tprod_congr fun s ↦ congrArg (adsyFactorZero m) (by omega))
  have hmid_mul :
      (∏ r ∈ Finset.range m, adsyFactorZero m (m + r)) * qPochhammer ((X : ℤ⟦X⟧) ^ (m + 1)) X m =
        qPochhammer (-(X : ℤ⟦X⟧) ^ (m + 1)) X m := by
    rw [qPochhammer_def, qPochhammer_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrm := Finset.mem_range.mp hr
    rw [← pow_add, neg_mul, sub_neg_eq_add, ← pow_add, show m + 1 + r = m + r + 1 by omega]
    exact adsyFactorZero_mul_one_sub ⟨by omega, fun ho ↦ by
      have hne : m + r + 1 ≠ 2 * m := fun heq ↦ (Nat.not_even_iff_odd.mpr ho) ⟨m, by omega⟩
      omega⟩
  have htail_split : (∏' s : ℕ, adsyFactorZero m (2 * m + s)) =
      ∏' j : ℕ, adsyFactorZero m (2 * m + (2 * j + 1)) := by
    have hmod2 := tprod_eq_prod_range_tprod_mul_add (NeZero.ne 2)
      (g := fun s ↦ adsyFactorZero m (2 * m + s))
      (fun d ↦ let ⟨B, hB⟩ := hF0_dvd d; ⟨B, fun s hs ↦ hB (2 * m + s) (by omega)⟩)
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hmod2
    have h1 : ∀ j : ℕ, adsyFactorZero m (2 * m + (2 * j + 0)) = 1 := fun j ↦
      adsyFactorZero_eq_one fun h ↦ by have := h.2 ⟨m + j, by omega⟩; omega
    rw [hmod2]; simp_rw [h1, tprod_one, one_mul]
  have htail_mul : (∏' j : ℕ, adsyFactorZero m (2 * m + (2 * j + 1))) *
      (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j)) =
        ∏' j : ℕ, (1 + (X : ℤ⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j) := by
    rw [tprod_mul_tprod (f := fun j ↦ adsyFactorZero m (2 * m + (2 * j + 1)))
      (g := fun j ↦ 1 - (X : ℤ⟦X⟧) ^ (2 * m + 2) * (X ^ 2) ^ j)
      (fun d ↦ let ⟨B, hB⟩ := hF0_dvd d; ⟨B, fun j hj ↦ hB (2 * m + (2 * j + 1)) (by omega)⟩)
      (fun d ↦ ⟨d + 1, fun j hj ↦ by
        rw [sub_sub_cancel_left, ← pow_mul, ← pow_add]
        exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)]
    refine tprod_congr fun j ↦ ?_
    rw [← pow_mul, ← pow_add, show 2 * m + 2 + 2 * j = 2 * m + (2 * j + 1) + 1 by omega]
    exact adsyFactorZero_mul_one_sub ⟨by omega, fun ho ↦
      absurd (⟨m + j + 1, by omega⟩ : Even (2 * m + (2 * j + 1) + 1))
        (Nat.not_even_iff_odd.mpr ho)⟩
  set den : ℤ⟦X⟧ := (1 - X ^ m) ^ 2 * qPochhammer (X ^ (m + 1)) X m *
    (∏' j : ℕ, (1 - X ^ (2 * m + 2) * (X ^ 2) ^ j))
  have hden_unit : IsUnit den := (((isUnit_of_cc_one (by simp [hm0])).pow 2).mul
    (isUnit_qPochhammer_cc_zero (by simp) X m)).mul
    (isUnit_tprod_one_sub_mul_pow (by simp) (by simp))
  have hclear :
      (Nat.Partition.genFun (adsyWeightOne m) - Nat.Partition.genFun (adsyWeightZero m)) * den =
        X ^ m * qPochhammer (-X ^ (m + 1)) X m *
          (∏' j : ℕ, (1 + X ^ (2 * m + 2) * (X ^ 2) ^ j)) := by
    rw [hdiff, hF0_mid_split, htail_split, ← tsum_linear_X_pow_mul_sq hm0, ← hmid_mul, ← htail_mul]
    simp only [den]; ring
  rw [adsyTerm_eq_qPochhammer_tprod ℤ hm]; simp only [neg_mul, sub_neg_eq_add]
  change _ = X ^ m * qPochhammer (-X ^ (m + 1)) X m *
    (∏' j : ℕ, (1 + X ^ (2 * m + 2) * (X ^ 2) ^ j)) * Ring.inverse den
  rw [← hclear, mul_assoc, Ring.mul_inverse_cancel den hden_unit, mul_one]

private lemma sum_coeff_adsyTerm_int (d : ℕ) :
    ∑ m ∈ Finset.range d, coeff d (adsyTerm ℤ (m + 1)) = (sptOmega d : ℤ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hcongr : ∑ m ∈ Finset.range d, coeff d (adsyTerm ℤ (m + 1)) =
        ∑ k ∈ Finset.Icc 1 d, ∑ p ∈ Finset.univ.filter (fun p : d.Partition ↦ p.smallestPart = k ∧
            ∀ a ∈ p.parts, Odd a → a < 2 * p.smallestPart),
          ((2 ^ (p.parts.toFinset.card - 1) * p.parts.count p.smallestPart : ℕ) : ℤ) :=
      Finset.sum_nbij' (· + 1) (· - 1)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun _ _ ↦ by omega) (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
        (fun m _ ↦ by rw [← genFun_adsyWeight_sub_eq_adsyTerm (Nat.succ_pos m),
          coeff_genFun_adsyWeight_sub (m + 1) d (Nat.succ_pos m)])
    rw [hcongr, sptOmega_eq_sum_filter, Nat.cast_sum,
      ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 d) (g := Nat.Partition.smallestPart)
        (fun p _ ↦ Finset.mem_Icc.mpr ⟨p.smallestPart_pos hd, p.smallestPart_le⟩)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

/-- **Andrews--Dixit--Schultz--Yee generating series theorem (`HasSum` form)**: over any
topological commutative ring `R`, `m ↦ adsyTerm R (m + 1)` converges in `PowerSeries.WithPiTopology`
to `sptOmegaSeries R`. -/
theorem hasSum_adsyTerm_sptOmegaSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ adsyTerm R (m + 1)) (sptOmegaSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  have hvanish : ∀ m ∉ Finset.range d, coeff d (adsyTerm R (m + 1)) = 0 := fun m hm ↦
    X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) (by rw [Finset.mem_range, not_lt] at hm; omega)).trans
      (X_pow_dvd_adsyTerm R (m + 1))) d (Nat.lt_succ_self d)
  have hfin : ∑ m ∈ Finset.range d, coeff d (adsyTerm R (m + 1)) = coeff d (sptOmegaSeries R) := by
    simp_rw [show ∀ m : ℕ, coeff d (adsyTerm R (m + 1)) =
      Int.castRingHom R (coeff d (adsyTerm ℤ (m + 1))) from fun _ ↦ by
        rw [← coeff_map, map_adsyTerm]]
    rw [← map_sum, sum_coeff_adsyTerm_int, coeff_sptOmegaSeries R d, map_natCast]
  exact hfin ▸ hasSum_sum_of_ne_finset_zero hvanish

/-- **Andrews--Dixit--Schultz--Yee generating series theorem (`tsum` form)**: over any Hausdorff
topological commutative ring `R`, `(∑' m : ℕ, adsyTerm R (m + 1)) = sptOmegaSeries R`. -/
theorem sptOmegaSeries_eq_tsum_adsyTerm (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' m : ℕ, adsyTerm R (m + 1)) = sptOmegaSeries R :=
  (hasSum_adsyTerm_sptOmegaSeries R).tsum_eq

/-- Explicit $q$-Pochhammer infinite-product form of the Andrews--Dixit--Schultz--Yee generating
series over any Hausdorff topological commutative ring `R`. -/
theorem sptOmegaSeries_eq_tsum_qPochhammer_tprod (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    sptOmegaSeries R = ∑' m : ℕ,
      X ^ (m + 1) * qPochhammer (-X ^ (m + 2)) X (m + 1) *
        (∏' j : ℕ, (1 - (-X ^ (2 * m + 4)) * (X ^ 2) ^ j)) *
        Ring.inverse ((1 - X ^ (m + 1)) ^ 2 * qPochhammer (X ^ (m + 2)) X (m + 1) *
          (∏' j : ℕ, (1 - X ^ (2 * m + 4) * (X ^ 2) ^ j))) := by
  rw [← sptOmegaSeries_eq_tsum_adsyTerm R]; refine tsum_congr fun m ↦ ?_
  simpa only [show 2 * (m + 1) + 2 = 2 * m + 4 by omega] using
    adsyTerm_eq_qPochhammer_tprod R (Nat.succ_pos m)
end ADSYGeneratingSeries
end Papers.arxiv_2201_01642
