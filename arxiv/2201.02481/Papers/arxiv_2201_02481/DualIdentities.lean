module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zahraa Mohsen and Hussein Mourtada,
"Neighborly partitions and the numerators of Rogers-Ramanujan identities",
arXiv:2201.02481v1 (2022-01-07), https://arxiv.org/abs/2201.02481.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.NumberTheory.QSeries.RogersRamanujanPartitions
public import Papers.arxiv_2201_02481.NeighborlyPartitions

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Rogers-Ramanujan Numerator Products, Combinatorial Bridges, and Dual Generating Series

This module establishes the $q$-series product identities, partition-family bridges, signed
distinct-part generating series, Rogers-Ramanujan-free Euler-product cancellation, and
constant-term discrepancy witnesses for Section 1 of Zahraa Mohsen and Hussein Mourtada,
*Neighborly partitions and the numerators of Rogers-Ramanujan identities* (`arXiv:2201.02481v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02481.isNumeratorResidue`,
  `Papers.arxiv_2201_02481.isRogersRamanujanR_iff_isNumeratorResidue`: unified lower-bound and
  modulo-$5$ residue predicate $j \ge 3 - i$ and $j \equiv 0, \pm i \pmod 5$ for $\mathcal{R}_i(n)$.
* `Papers.arxiv_2201_02481.rogersRamanujanT_one_eq_filter_isGapTwo`,
  `Papers.arxiv_2201_02481.rogersRamanujanT_two_eq_filter_isGapTwo`,
  `Papers.arxiv_2201_02481.card_rogersRamanujanT_eq_card_rogersRamanujanE`: combinatorial
  Rogers-Ramanujan identities $|\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$ for $i \in \{1, 2\}$.
* `Papers.arxiv_2201_02481.hasProd_ite_isNumeratorResidue`,
  `Papers.arxiv_2201_02481.mk_sum_rogersRamanujanR_eq_tprod`,
  `Papers.arxiv_2201_02481.isUnit_tprod_ite_isNumeratorResidue`,
  `Papers.arxiv_2201_02481.isUnit_tprod_one_sub_X_pow_add_three_sub`: convergence, unit
  invertibility, and signed distinct-part generating series of the numerator/denominator products.
* `Papers.arxiv_2201_02481.tsum_rogersRamanujan_rr1_eq_mk_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.tsum_rogersRamanujan_rr2_eq_mk_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.rogersRamanujan_rr1`, `Papers.arxiv_2201_02481.rogersRamanujan_rr2`,
  `Papers.arxiv_2201_02481.mk_card_rogersRamanujanT_eq_tprod_mul_invOfUnit`: generating-series
  identifications and exact numerator-quotient forms of the Rogers-Ramanujan $q$-series.
* `Papers.arxiv_2201_02481.mk_card_rogersRamanujanE_mul_tprod`,
  `Papers.arxiv_2201_02481.mk_card_rogersRamanujanE_eq_tprod_mul_invOfUnit`,
  `Papers.arxiv_2201_02481.forall_card_rogersRamanujanT_eq_iff_mk_mul_tprod`,
  `Papers.arxiv_2201_02481.forall_card_rogersRamanujanT_eq_iff_mk_mul_eq_rogersRamanujanR`:
  direct Rogers-Ramanujan-free Euler-product cancellation and bidirectional equivalence.
* `Papers.arxiv_2201_02481.posNeighborlySeries_ne_numeratorProd`,
  `Papers.arxiv_2201_02481.tsum_pos_neighborlySignature_ne_numeratorProd`,
  `Papers.arxiv_2201_02481.one_add_tsum_pos_rogersRamanujanR_eq_numeratorProd`: constant-term
  discrepancy witnesses over $\mathbb{Z}\llbracket X \rrbracket$.

## Source correspondence

* Section 1, Equations (1)–(2) and lines 69–70
  (`arXiv:2201.02481v1`, `main.tex` lines 53–56, 69–70):
  `Papers.arxiv_2201_02481.isNumeratorResidue`,
  `Papers.arxiv_2201_02481.tsum_rogersRamanujan_rr1_eq_mk_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.tsum_rogersRamanujan_rr2_eq_mk_card_rogersRamanujanT`,
  `Papers.arxiv_2201_02481.rogersRamanujan_rr1`, `Papers.arxiv_2201_02481.rogersRamanujan_rr2`,
  `Papers.arxiv_2201_02481.mk_card_rogersRamanujanT_eq_tprod_mul_invOfUnit`,
  `Papers.arxiv_2201_02481.mk_card_rogersRamanujanE_eq_tprod_mul_invOfUnit`,
  `Papers.arxiv_2201_02481.rogersRamanujan_rr1_rhs_eq_mk_card_rogersRamanujanE`,
  `Papers.arxiv_2201_02481.rogersRamanujan_rr2_rhs_eq_mk_card_rogersRamanujanE`.
* Section 1, Theorem 1 (, `arXiv:2201.02481v1`, `main.tex` lines 61–67):
  `Papers.arxiv_2201_02481.card_rogersRamanujanT_eq_card_rogersRamanujanE`.
* Section 1, Theorem 4, Corollary 6, and lines 208–210
  (`arXiv:2201.02481v1`, `main.tex` lines 132–136, 200–210):
  `Papers.arxiv_2201_02481.mk_sum_rogersRamanujanR_eq_tprod`,
  `Papers.arxiv_2201_02481.mk_card_rogersRamanujanE_mul_tprod`,
  `Papers.arxiv_2201_02481.forall_card_rogersRamanujanT_eq_iff_mk_mul_tprod`,
  `Papers.arxiv_2201_02481.forall_card_rogersRamanujanT_eq_iff_mk_mul_eq_rogersRamanujanR`.

## Formalization Notes

* In Section 1 (`main.tex` line 200, preceding Corollary 6 ), $\mathcal{N}_i$ is
  written as $\bigcup_{n \in \mathbf{N}_{>0}} \mathcal{N}_i(n)$, whereas the infinite product
  $\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - q^j)$ on the right-hand side of Corollary 6
  has constant term $1$ (`Papers.arxiv_2201_02481.constantCoeff_tprod_ite_isNumeratorResidue`).
  Omitting $n = 0$ yields constant term $0 \ne 1$ in $\mathbb{Z}\llbracket X \rrbracket$
  (`Papers.arxiv_2201_02481.posNeighborlySeries_ne_numeratorProd`,
  `Papers.arxiv_2201_02481.tsum_pos_neighborlySignature_ne_numeratorProd`), whereas including
  $n = 0$ (equivalently adding $1$ to the positive-$n$ series) restores exact agreement.
-/

public section

namespace Papers.arxiv_2201_02481

open Finset PowerSeries
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Unified Rogers-Ramanujan numerator residue predicate -/

/-- Unified lower-bound and modulo-`5` residue predicate `3 - i ≤ j` and `j ≡ 0, ±i (mod 5)`
indexing the numerator factors `(1 - q^j)` of the Rogers-Ramanujan identities and the parts of
$\mathcal{R}_i(n)$. -/
@[expose]
def isNumeratorResidue (i j : ℕ) : Prop :=
  3 - i ≤ j ∧ (j % 5 = 0 ∨ j % 5 = i % 5 ∨ j % 5 = (5 - i % 5) % 5)

theorem isNumeratorResidue_def (i j : ℕ) :
    isNumeratorResidue i j ↔
      3 - i ≤ j ∧ (j % 5 = 0 ∨ j % 5 = i % 5 ∨ j % 5 = (5 - i % 5) % 5) := by rfl

/-- Decidability of `isNumeratorResidue`. -/
instance instDecidableIsNumeratorResidue (i j : ℕ) : Decidable (isNumeratorResidue i j) :=
  decidable_of_iff' _ (isNumeratorResidue_def i j)

@[simp, grind =]
theorem isNumeratorResidue_one_iff {j : ℕ} :
    isNumeratorResidue 1 j ↔ 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) := by rfl

@[simp, grind =]
theorem isNumeratorResidue_two_iff {j : ℕ} :
    isNumeratorResidue 2 j ↔ 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3) := by rfl

/-- For `i ≤ 2`, `0` does not satisfy `isNumeratorResidue i`. -/
theorem not_isNumeratorResidue_zero {i : ℕ} (hi : i ≤ 2) : ¬ isNumeratorResidue i 0 := by
  rw [isNumeratorResidue_def]; omega

/-- For `i ≤ 2`, every index `j` satisfying `isNumeratorResidue i j` is strictly positive. -/
theorem pos_of_isNumeratorResidue {i j : ℕ} (hi : i ≤ 2) (hj : isNumeratorResidue i j) : 0 < j := by
  have hle := hj.1; omega

/-! ### Combinatorial bridges for $\mathcal{T}_i(n)$, $\mathcal{E}_i(n)$, and $\mathcal{R}_i(n)$ -/

/-- A partition `p` satisfies `IsRogersRamanujanR i` if and only if its parts are distinct and
every part satisfies `isNumeratorResidue i`. -/
theorem isRogersRamanujanR_iff_isNumeratorResidue {i n : ℕ} {p : n.Partition} :
    IsRogersRamanujanR i p ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, isNumeratorResidue i a := by
  rw [isRogersRamanujanR_def]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, fun a ha ↦ ⟨h1 a ha, h3 a ha⟩⟩,
    fun ⟨h2, hall⟩ ↦ ⟨fun a ha ↦ (hall a ha).1, h2, fun a ha ↦ (hall a ha).2⟩⟩

/-- Membership in `rogersRamanujanR i n` is equivalent to distinct parts all satisfying
`isNumeratorResidue i`. -/
theorem mem_rogersRamanujanR_iff_isNumeratorResidue {i n : ℕ} {p : n.Partition} :
    p ∈ rogersRamanujanR i n ↔ p.parts.Nodup ∧ ∀ a ∈ p.parts, isNumeratorResidue i a := by
  rw [mem_rogersRamanujanR, isRogersRamanujanR_iff_isNumeratorResidue]

/-- Specialization of `IsRogersRamanujanT 1` as gap-two partitions with all parts `≥ 2`. -/
theorem isRogersRamanujanT_one_iff_isGapTwo {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanT 1 p ↔ p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a := by
  rw [isRogersRamanujanT_one_iff_two_le, Nat.Partition.isGapTwo_iff, and_assoc]

/-- Specialization of `IsRogersRamanujanT 2` as gap-two partitions. -/
theorem isRogersRamanujanT_two_iff_isGapTwo {n : ℕ} {p : n.Partition} :
    IsRogersRamanujanT 2 p ↔ p.IsGapTwo := by
  rw [isRogersRamanujanT_two_iff, Nat.Partition.isGapTwo_iff]

/-- Identification of $\mathcal{T}_1(n)$ with gap-two partitions of `n` into parts `≥ 2`. -/
theorem rogersRamanujanT_one_eq_filter_isGapTwo (n : ℕ) :
    rogersRamanujanT 1 n =
      ({p : n.Partition | p.IsGapTwo ∧ ∀ a ∈ p.parts, 2 ≤ a} : Finset n.Partition) := by
  ext p; rw [mem_rogersRamanujanT, Finset.mem_filter, isRogersRamanujanT_one_iff_isGapTwo]; simp

/-- Identification of $\mathcal{T}_2(n)$ with the set of gap-two partitions of `n`. -/
theorem rogersRamanujanT_two_eq_filter_isGapTwo (n : ℕ) :
    rogersRamanujanT 2 n = ({p : n.Partition | p.IsGapTwo} : Finset n.Partition) := by
  ext p; rw [mem_rogersRamanujanT, Finset.mem_filter, isRogersRamanujanT_two_iff_isGapTwo]; simp

/-- Identification of $\mathcal{E}_i(n)$ with `Nat.Partition.restricted` for parts congruent to
$\pm(2 + i) \pmod 5$. -/
theorem rogersRamanujanE_eq_restricted (i n : ℕ) :
    rogersRamanujanE i n =
      Nat.Partition.restricted n (fun a ↦ a % 5 = (2 + i) % 5 ∨ a % 5 = (5 - (2 + i) % 5) % 5) := by
  ext p; rw [mem_rogersRamanujanE, isRogersRamanujanE_def]; simp [Nat.Partition.restricted]

/-- Identification of $\mathcal{E}_1(n)$ with partitions of `n` into parts congruent to `2` or `3`
modulo `5`. -/
theorem rogersRamanujanE_one_eq_filter_mod_five (n : ℕ) :
    rogersRamanujanE 1 n =
      ({p : n.Partition | ∀ a ∈ p.parts, a % 5 = 2 ∨ a % 5 = 3} : Finset n.Partition) := by
  ext p; rw [mem_rogersRamanujanE, isRogersRamanujanE_one_iff, Finset.mem_filter]; simp [or_comm]

/-- Identification of $\mathcal{E}_2(n)$ with partitions of `n` into parts congruent to `1` or `4`
modulo `5`. -/
theorem rogersRamanujanE_two_eq_filter_mod_five (n : ℕ) :
    rogersRamanujanE 2 n =
      ({p : n.Partition | ∀ a ∈ p.parts, a % 5 = 1 ∨ a % 5 = 4} : Finset n.Partition) := by
  ext p; rw [mem_rogersRamanujanE, isRogersRamanujanE_two_iff, Finset.mem_filter]; simp [or_comm]

/-- Combinatorial Rogers-Ramanujan identity: for $i \in \{1, 2\}$ and every $n \in \mathbb{N}$,
the number of partitions in $\mathcal{T}_i(n)$ equals the number of partitions in
$\mathcal{E}_i(n)$. -/
theorem card_rogersRamanujanT_eq_card_rogersRamanujanE {i : ℕ} (hi : i = 1 ∨ i = 2) (n : ℕ) :
    #(rogersRamanujanT i n) = #(rogersRamanujanE i n) := by
  rcases hi with rfl | rfl
  · rw [rogersRamanujanT_one_eq_filter_isGapTwo, rogersRamanujanE_one_eq_filter_mod_five]
    exact Nat.Partition.card_rogersRamanujan_second n
  · rw [rogersRamanujanT_two_eq_filter_isGapTwo, rogersRamanujanE_two_eq_filter_mod_five]
    exact Nat.Partition.card_rogersRamanujan_first n

/-! ### Signed distinct-part generating series and infinite-product convergence -/

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) (d N : ℕ)
    (hN : ∀ i, N ≤ i → X ^ (d + 1) ∣ g i - 1) :
    X ^ (d + 1) ∣ (∏' i : ℕ, g i) - ∏ i ∈ Finset.range N, g i := by
  choose B hB using hg
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (B n)) fun n i hi ↦
    hB n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, hp.tprod_eq, coeff_mk, sub_eq_zero]
  refine (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_left (B k) N))
    fun i hi ↦ hB k i (Nat.le_of_not_lt
      (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))).symm.trans
    (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono (le_max_right (B k) N))
      fun i hi ↦ (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.le_of_lt_succ hk))).trans
        (hN i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))))

private lemma mul_tprod_succ {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {g : ℕ → R⟦X⟧} (hg : ∀ d, ∃ B, ∀ i, B ≤ i → X ^ (d + 1) ∣ g i - 1) :
    g 0 * (∏' n : ℕ, g (n + 1)) = ∏' n : ℕ, g n := by
  choose B hB using hg; ext d
  have h1 := X_pow_dvd_tprod_sub_prod_range
    (fun e ↦ ⟨B e, fun n hn ↦ hB e (n + 1) (by omega)⟩) d (B d) fun n hn ↦ hB d (n + 1) (by omega)
  have h2 := X_pow_dvd_tprod_sub_prod_range (fun e ↦ ⟨B e, hB e⟩) d (B d + 1)
    fun n hn ↦ hB d n (by omega)
  rw [coeff_eq_of_X_pow_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right h1 _),
    coeff_eq_of_X_pow_dvd_sub h2, Finset.prod_range_succ' g (B d), mul_comm]

private lemma coeff_prod_range_ite_isNumeratorResidue {R : Type*} [CommRing R] {i : ℕ}
    (hi : i ≤ 2) (n : ℕ) :
    coeff n (∏ j ∈ Finset.range (n + 1),
        if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) =
      ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p := by
  let S := (Finset.range (n + 1)).filter (isNumeratorResidue i)
  have hexp : ∏ j ∈ S, (1 - (X : R⟦X⟧) ^ j) =
      ∑ s ∈ S.powerset, C ((-1 : R) ^ s.card) * (X : R⟦X⟧) ^ (∑ j ∈ s, j) := by
    rw [show ∏ j ∈ S, (1 - (X : R⟦X⟧) ^ j) = ∏ j ∈ S, ((1 : R⟦X⟧) + (-(X : R⟦X⟧) ^ j)) from
      Finset.prod_congr rfl fun _ _ ↦ sub_eq_add_neg _ _, Finset.prod_one_add S]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.prod_neg, Finset.prod_pow_eq_pow_sum, map_pow, map_neg, map_one]
  rw [← Finset.prod_filter, hexp, map_sum]
  have hsum_filt : (∑ s ∈ S.powerset, coeff n (C ((-1 : R) ^ s.card) * (X : R⟦X⟧) ^ (∑ j ∈ s, j))) =
      ∑ s ∈ S.powerset.filter (fun s ↦ n = ∑ j ∈ s, j), (-1 : R) ^ s.card := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [hsum_filt]; symm
  refine Finset.sum_bij (fun p _ ↦ p.parts.toFinset) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun s hs ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨hnodup, hall⟩ := mem_rogersRamanujanR_iff_isNumeratorResidue.mp hp
    rw [Finset.mem_filter, Finset.mem_powerset]; refine ⟨fun a ha ↦ ?_, ?_⟩
    · have hap : a ∈ p.parts := Multiset.mem_toFinset.mp ha
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (p.parts_sum ▸ Multiset.le_sum_of_mem hap)),
          hall a hap⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.map_id', Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup, p.parts_sum]
  · apply Nat.Partition.ext
    rw [← Multiset.dedup_eq_self.mpr (mem_rogersRamanujanR_iff_isNumeratorResidue.mp hp₁).1,
      ← Multiset.dedup_eq_self.mpr (mem_rogersRamanujanR_iff_isNumeratorResidue.mp hp₂).1,
      ← Multiset.toFinset_val, ← Multiset.toFinset_val, heq]
  · rw [Finset.mem_filter, Finset.mem_powerset] at hs
    let p : n.Partition :=
      { parts := s.val
        parts_pos := fun ha ↦ pos_of_isNumeratorResidue hi (Finset.mem_filter.mp (hs.1 ha)).2
        parts_sum := by simpa using hs.2.symm }
    exact ⟨p, mem_rogersRamanujanR_iff_isNumeratorResidue.mpr
      ⟨s.nodup, fun a ha ↦ (Finset.mem_filter.mp (hs.1 ha)).2⟩, by ext a; simp [p]⟩
  · rw [partSize_def, Multiset.card_toFinset,
      Multiset.dedup_eq_self.mpr (mem_rogersRamanujanR_iff_isNumeratorResidue.mp hp).1]

/-- Coefficientwise convergence (`HasProd`) of the numerator product for `i ≤ 2` to the signed
distinct-part generating series of $\mathcal{R}_i(n)$ in `R⟦X⟧`. -/
theorem hasProd_ite_isNumeratorResidue_of_le_two {R : Type*} [CommRing R] [TopologicalSpace R]
    {i : ℕ} (hi : i ≤ 2) :
    HasProd (fun j : ℕ ↦ if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1)
      (PowerSeries.mk fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p) := by
  have hp := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun j : ℕ ↦ if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1)
    (fun n ↦ Finset.range (n + 1)) fun n j hj ↦ by
      have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
      split_ifs; · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)
      · simp
  convert hp using 1; ext n; rw [coeff_mk, coeff_mk, coeff_prod_range_ite_isNumeratorResidue hi n]

/-- Coefficientwise convergence (`HasProd`) of the Rogers-Ramanujan numerator product for
$i \in \{1, 2\}$ to the signed distinct-part generating series of $\mathcal{R}_i(n)$ in `R⟦X⟧`. -/
theorem hasProd_ite_isNumeratorResidue {R : Type*} [CommRing R] [TopologicalSpace R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    HasProd (fun j : ℕ ↦ if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1)
      (PowerSeries.mk fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p) :=
  hasProd_ite_isNumeratorResidue_of_le_two (by omega)

/-- Multipliability of `j ↦ if isNumeratorResidue i j then 1 - X ^ j else 1` in `R⟦X⟧`. -/
theorem multipliable_ite_isNumeratorResidue {R : Type*} [CommRing R] [TopologicalSpace R] (i : ℕ) :
    Multipliable fun j : ℕ ↦ if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1 :=
  (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1)) fun n j hj ↦ by
    have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hj)
    split_ifs; · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hle)
    · simp).multipliable

/-- Signed distinct-part generating-series identity for $\mathcal{R}_i(n)$: for $i \in \{1, 2\}$,
$\sum_{n \ge 0} \left(\sum_{\lambda \in \mathcal{R}_i(n)} (-1)^{\mathrm{size}(\lambda)}\right) X^n$
equals $\prod_{j \ge 3-i,\, j \equiv 0, \pm i \pmod 5} (1 - X^j)$ in `R⟦X⟧`. -/
theorem mk_sum_rogersRamanujanR_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1 :=
  (hasProd_ite_isNumeratorResidue (R := R) hi).tprod_eq.symm

/-- Constant coefficient of the Rogers-Ramanujan numerator product is `1` for `i ≤ 2`. -/
theorem constantCoeff_tprod_ite_isNumeratorResidue_of_le_two {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i ≤ 2) :
    constantCoeff (∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) = 1 := by
  rw [(hasProd_ite_isNumeratorResidue_of_le_two (R := R) hi).tprod_eq,
    ← coeff_zero_eq_constantCoeff_apply, coeff_mk, rogersRamanujanR_zero,
    Finset.sum_singleton, partSize_zero, pow_zero]

/-- Constant coefficient of the Rogers-Ramanujan numerator product is `1` for $i \in \{1, 2\}$. -/
theorem constantCoeff_tprod_ite_isNumeratorResidue {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    constantCoeff (∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) = 1 :=
  constantCoeff_tprod_ite_isNumeratorResidue_of_le_two (by omega)

/-- The Rogers-Ramanujan numerator product is a unit in `R⟦X⟧` for $i \in \{1, 2\}$. -/
theorem isUnit_tprod_ite_isNumeratorResidue {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    IsUnit (∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) :=
  isUnit_iff_constantCoeff.mpr (constantCoeff_tprod_ite_isNumeratorResidue (R := R) hi ▸ isUnit_one)

/-- Residue-class factorization of the `i = 1` numerator product in `R⟦X⟧`. -/
theorem tprod_ite_isNumeratorResidue_one {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, if isNumeratorResidue 1 j then 1 - (X : R⟦X⟧) ^ j else 1) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 6))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 4))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  simpa only [isNumeratorResidue_one_iff] using tprod_ite_mod_five_second (R := R)

/-- Residue-class factorization of the `i = 2` numerator product in `R⟦X⟧`. -/
theorem tprod_ite_isNumeratorResidue_two {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ, if isNumeratorResidue 2 j then 1 - (X : R⟦X⟧) ^ j else 1) =
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 2))) * (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 3))) *
      (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (5 * n + 5))) := by
  simpa only [isNumeratorResidue_two_iff] using tprod_ite_mod_five_first (R := R)

/-- Multipliability of the shifted Euler product `j ↦ 1 - X ^ (j + b)` in `R⟦X⟧`. -/
theorem multipliable_one_sub_X_pow_add {R : Type*} [CommRing R] [TopologicalSpace R] (b : ℕ) :
    Multipliable fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (j + b)) :=
  (WithPiTopology.hasProd_of_X_pow_dvd_sub_one (fun n ↦ Finset.range (n + 1)) fun n j hj ↦ by
    have hle := Nat.le_of_not_lt (Finset.mem_range.not.mp hj); rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (by omega))).multipliable

/-- Unified `HasProd` convergence for the denominator product `∏' j : ℕ, (1 - X ^ (j + (3 - i)))`
for $i \in \{1, 2\}$. -/
theorem hasProd_one_sub_X_pow_add_three_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    {i : ℕ} (hi : i = 1 ∨ i = 2) :
    HasProd (fun j : ℕ ↦ (1 - (X : R⟦X⟧) ^ (j + (3 - i))))
      (if i = 1 then invOfUnit (1 - (X : R⟦X⟧)) 1 * pentagonalSeries R
        else pentagonalSeries R) := by
  rcases hi with rfl | rfl; · simpa using hasProd_one_sub_X_pow_add_two (R := R)
  · simpa using WithPiTopology.hasProd_one_sub_X_pow R

/-- Constant coefficient of `∏' j : ℕ, (1 - X ^ (j + 1))` is `1`. -/
theorem constantCoeff_tprod_one_sub_X_pow_succ {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] : constantCoeff (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1))) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  have hd := X_pow_dvd_tprod_sub_prod_range (R := R) (g := fun j : ℕ ↦ 1 - (X : R⟦X⟧) ^ (j + 1))
    (fun d ↦ ⟨d, fun j hj ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ hj))⟩)
    0 0 (fun j _ ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) (Nat.succ_le_succ (Nat.zero_le j))))
  rw [coeff_eq_of_X_pow_dvd_sub hd, Finset.prod_range_zero, coeff_one, ite_eq_left rfl]

/-- The Euler product `∏' j : ℕ, (1 - X ^ (j + 1))` is a unit in `R⟦X⟧`. -/
theorem isUnit_tprod_one_sub_X_pow_succ {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    IsUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1))) :=
  isUnit_iff_constantCoeff.mpr (constantCoeff_tprod_one_sub_X_pow_succ (R := R) ▸ isUnit_one)

/-- Constant coefficient of `∏' j : ℕ, (1 - X ^ (j + 2))` is `1`. -/
theorem constantCoeff_tprod_one_sub_X_pow_add_two {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] : constantCoeff (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 2))) = 1 := by
  have h := congrArg constantCoeff (one_sub_X_mul_tprod_one_sub_X_pow_add_two (R := R))
  rw [map_mul, constantCoeff_tprod_one_sub_X_pow_succ (R := R)] at h
  rwa [show constantCoeff (1 - (X : R⟦X⟧)) = 1 by simp, one_mul] at h

/-- The shifted Euler product `∏' j : ℕ, (1 - X ^ (j + 2))` is a unit in `R⟦X⟧`. -/
theorem isUnit_tprod_one_sub_X_pow_add_two {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] : IsUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 2))) :=
  isUnit_iff_constantCoeff.mpr (constantCoeff_tprod_one_sub_X_pow_add_two (R := R) ▸ isUnit_one)

/-- Constant coefficient of `∏' j : ℕ, (1 - X ^ (j + (3 - i)))` is `1` for $i \in \{1, 2\}$. -/
theorem constantCoeff_tprod_one_sub_X_pow_add_three_sub {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    constantCoeff (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) = 1 := by
  rcases hi with rfl | rfl; · exact constantCoeff_tprod_one_sub_X_pow_add_two (R := R)
  · exact constantCoeff_tprod_one_sub_X_pow_succ (R := R)

/-- The denominator product `∏' j : ℕ, (1 - X ^ (j + (3 - i)))` is a unit in `R⟦X⟧` for
$i \in \{1, 2\}$. -/
theorem isUnit_tprod_one_sub_X_pow_add_three_sub {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    IsUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) :=
  isUnit_iff_constantCoeff.mpr
    (constantCoeff_tprod_one_sub_X_pow_add_three_sub (R := R) hi ▸ isUnit_one)

/-! ### Exact numerator-quotient forms and generating-series identifications -/

/-- Generating-series identification for the sum side of the first Rogers-Ramanujan $q$-series with
$\sum_{n \ge 0} |\mathcal{T}_2(n)| X^n$. -/
theorem tsum_rogersRamanujan_rr1_eq_mk_card_rogersRamanujanT {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      PowerSeries.mk fun n ↦ (#(rogersRamanujanT 2 n) : R) := by
  rw [Nat.Partition.tsum_rogersRamanujan_first_eq_mk_card (R := R)]
  ext n; rw [coeff_mk, coeff_mk, rogersRamanujanT_two_eq_filter_isGapTwo]

/-- Generating-series identification for the sum side of the second Rogers-Ramanujan $q$-series with
$\sum_{n \ge 0} |\mathcal{T}_1(n)| X^n$. -/
theorem tsum_rogersRamanujan_rr2_eq_mk_card_rogersRamanujanT {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      PowerSeries.mk fun n ↦ (#(rogersRamanujanT 1 n) : R) := by
  rw [Nat.Partition.tsum_rogersRamanujan_second_eq_mk_card (R := R)]
  ext n; rw [coeff_mk, coeff_mk, rogersRamanujanT_one_eq_filter_isGapTwo]

/-- First Rogers-Ramanujan identity in exact numerator-quotient form in `R⟦X⟧`. -/
theorem rogersRamanujan_rr1 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      (∏' j : ℕ,
        if 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3) then 1 - (X : R⟦X⟧) ^ j else 1) *
        invOfUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 := by
  refine (isUnit_tprod_one_sub_X_pow_succ (R := R)).mul_right_cancel ?_
  rw [mul_assoc, invOfUnit_mul _ 1 constantCoeff_tprod_one_sub_X_pow_succ, mul_one,
    rogersRamanujan_first_mul_tprod, tprod_ite_mod_five_first]

/-- Second Rogers-Ramanujan identity in exact numerator-quotient form in `R⟦X⟧`. -/
theorem rogersRamanujan_rr2 {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' k : ℕ, (X : R⟦X⟧) ^ (k ^ 2 + k) *
        invOfUnit (∏ j ∈ Finset.range k, (1 - (X : R⟦X⟧) ^ (j + 1))) 1) =
      (∏' j : ℕ,
        if 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) then 1 - (X : R⟦X⟧) ^ j else 1) *
        invOfUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 2))) 1 := by
  refine (isUnit_tprod_one_sub_X_pow_add_two (R := R)).mul_right_cancel ?_
  rw [mul_assoc, invOfUnit_mul _ 1 constantCoeff_tprod_one_sub_X_pow_add_two, mul_one,
    rogersRamanujan_second_mul_tprod_add_two, tprod_ite_mod_five_second]

/-- Unified numerator-product identity for the generating series of $\mathcal{T}_i(h)$ for
$i \in \{1, 2\}$. -/
theorem mk_card_rogersRamanujanT_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : R)) *
        (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1 := by
  rcases hi with rfl | rfl
  · rw [← tsum_rogersRamanujan_rr2_eq_mk_card_rogersRamanujanT (R := R), show 3 - 1 = 2 from rfl,
      rogersRamanujan_second_mul_tprod_add_two, tprod_ite_isNumeratorResidue_one]
  · rw [← tsum_rogersRamanujan_rr1_eq_mk_card_rogersRamanujanT (R := R), show 3 - 2 = 1 from rfl,
      rogersRamanujan_first_mul_tprod, tprod_ite_isNumeratorResidue_two]

/-- Unified numerator-quotient identity for the generating series of $\mathcal{T}_i(h)$ in `R⟦X⟧`
for $i \in \{1, 2\}$. -/
theorem mk_card_rogersRamanujanT_eq_tprod_mul_invOfUnit {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : R)) =
      (∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) *
        invOfUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) 1 := by
  refine (isUnit_tprod_one_sub_X_pow_add_three_sub (R := R) hi).mul_right_cancel ?_
  rw [mul_assoc, invOfUnit_mul _ 1 (constantCoeff_tprod_one_sub_X_pow_add_three_sub hi), mul_one,
    mk_card_rogersRamanujanT_mul_tprod hi]

/-- Unified generating-series identity equating $\sum_{h \ge 0} |\mathcal{T}_i(h)| X^h \cdot
\prod_{j \ge 3 - i} (1 - X^j)$ with the signed distinct-part generating series of
$\mathcal{R}_i(n)$ for $i \in \{1, 2\}$. -/
theorem mk_card_rogersRamanujanT_mul_tprod_eq_mk_sum_rogersRamanujanR {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : R)) *
        (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) =
      PowerSeries.mk (fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p) :=
  (mk_card_rogersRamanujanT_mul_tprod hi).trans (mk_sum_rogersRamanujanR_eq_tprod hi).symm

/-! ### Rogers-Ramanujan-free Euler-product cancellation -/

private def isDenominatorOnlyResidue (i j : ℕ) : Prop :=
  j % 5 = (2 + i) % 5 ∨ j % 5 = (5 - (2 + i) % 5) % 5

private lemma isDenominatorOnlyResidue_def (i j : ℕ) :
    isDenominatorOnlyResidue i j ↔ j % 5 = (2 + i) % 5 ∨ j % 5 = (5 - (2 + i) % 5) % 5 := Iff.rfl

private instance instDecidableIsDenominatorOnlyResidue (i j : ℕ) :
    Decidable (isDenominatorOnlyResidue i j) :=
  decidable_of_iff' _ (isDenominatorOnlyResidue_def i j)

private lemma dvd_ite_sub_one {R : Type*} [CommRing R] (P : ℕ → Prop) [DecidablePred P] :
    ∀ d, ∃ B, ∀ j, B ≤ j → X ^ (d + 1) ∣ (if P j then 1 - (X : R⟦X⟧) ^ j else 1) - 1 :=
  fun d ↦ ⟨d + 1, fun j hj ↦ by
    split_ifs; · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : R⟦X⟧) hj)
    · simp⟩

private lemma ite_mul_ite_of_disjoint_iff {α : Type*} [MulOneClass α] {P Q S : Prop}
    [Decidable P] [Decidable Q] [Decidable S] (hdisj : ¬ (P ∧ Q)) (hiff : (P ∨ Q) ↔ S) (x : α) :
    (if P then x else 1) * (if Q then x else 1) = if S then x else 1 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hS : S
  · exact False.elim (hdisj ⟨hP, hQ⟩)
  · exact False.elim (hdisj ⟨hP, hQ⟩)
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_left hS, mul_one]
  · exact False.elim (hS (hiff.mp (.inl hP)))
  · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_left hS, one_mul]
  · exact False.elim (hS (hiff.mp (.inr hQ)))
  · exact False.elim ((hiff.mpr hS).elim hP hQ)
  · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hS, mul_one]

private lemma ite_denominatorOnly_mul_ite_numeratorResidue {R : Type*} [CommRing R] {i : ℕ}
    (hi : i = 1 ∨ i = 2) (j : ℕ) :
    (if 1 ≤ j ∧ isDenominatorOnlyResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) *
        (if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) =
      if 3 - i ≤ j then 1 - (X : R⟦X⟧) ^ j else 1 := by
  rcases hi with rfl | rfl
  · exact ite_mul_ite_of_disjoint_iff
      (by rw [isDenominatorOnlyResidue_def, isNumeratorResidue_one_iff]; omega)
      (by rw [isDenominatorOnlyResidue_def, isNumeratorResidue_one_iff]; omega) _
  · exact ite_mul_ite_of_disjoint_iff
      (by rw [isDenominatorOnlyResidue_def, isNumeratorResidue_two_iff]; omega)
      (by rw [isDenominatorOnlyResidue_def, isNumeratorResidue_two_iff]; omega) _

private lemma tprod_ite_three_sub_le_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∏' j : ℕ, if 3 - i ≤ j then 1 - (X : R⟦X⟧) ^ j else 1) =
      ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i))) := by
  let g : ℕ → R⟦X⟧ := fun j ↦ if 3 - i ≤ j then 1 - (X : R⟦X⟧) ^ j else 1
  have hg := dvd_ite_sub_one (R := R) (fun j ↦ 3 - i ≤ j)
  rcases hi with rfl | rfl
  · have h0 := mul_tprod_succ (R := R) (g := g) hg
    rw [← h0, show g 0 = 1 by simp [g], one_mul]
    have h1 := mul_tprod_succ (R := R) (g := fun n ↦ g (n + 1))
      (fun d ↦ by obtain ⟨B, hB⟩ := hg d; exact ⟨B, fun n hn ↦ hB (n + 1) (by omega)⟩)
    rw [← h1, show g (0 + 1) = 1 by simp [g], one_mul]
    exact tprod_congr fun j ↦ by simp [g, show 3 - 1 ≤ j + 1 + 1 by omega, add_assoc]
  · rw [← mul_tprod_succ (R := R) (g := g) hg, show g 0 = 1 by simp [g], one_mul]
    exact tprod_congr fun j ↦ by simp [g]

private lemma tprod_ite_denominatorOnly_mul_numeratorResidue {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∏' k : ℕ, if isDenominatorOnlyResidue i (k + 1) then 1 - (X : R⟦X⟧) ^ (k + 1) else 1) *
        (∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) =
      ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i))) := by
  let f : ℕ → R⟦X⟧ :=
    fun j ↦ if 1 ≤ j ∧ isDenominatorOnlyResidue i j then 1 - (X : R⟦X⟧) ^ j else 1
  have hf := dvd_ite_sub_one (R := R) (fun j ↦ 1 ≤ j ∧ isDenominatorOnlyResidue i j)
  have hsh : (∏' k : ℕ,
        if isDenominatorOnlyResidue i (k + 1) then 1 - (X : R⟦X⟧) ^ (k + 1) else 1) =
      ∏' j : ℕ, f j := by
    rw [← mul_tprod_succ (R := R) (g := f) hf, show f 0 = 1 by simp [f], one_mul]
    exact tprod_congr fun k ↦ by simp [f]
  rw [hsh, tprod_mul_tprod hf (dvd_ite_sub_one (isNumeratorResidue i)),
    tprod_congr (ite_denominatorOnly_mul_ite_numeratorResidue hi), tprod_ite_three_sub_le_eq hi]

private lemma mk_card_restricted_mul_tprod_int (P : ℕ → Prop) [DecidablePred P] :
    (PowerSeries.mk fun n ↦ (#(Nat.Partition.restricted n P) : ℤ)) *
      (∏' k : ℕ, if P (k + 1) then 1 - (X : ℤ⟦X⟧) ^ (k + 1) else 1) = 1 := by
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ P]
  have hf_dvd : ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣
        (if P (k + 1) then ∑' m : ℕ, (X : ℤ⟦X⟧) ^ ((k + 1) * m) else 1) - 1 := fun d ↦
    ⟨d, fun k hk ↦ by
      split_ifs
      · rw [show (fun m : ℕ ↦ (X : ℤ⟦X⟧) ^ ((k + 1) * m)) =
            fun m : ℕ ↦ ((X : ℤ⟦X⟧) ^ (k + 1)) ^ m from funext fun m ↦ pow_mul X (k + 1) m]
        have hmul := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
          (f := (X : ℤ⟦X⟧) ^ (k + 1))
          (by rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero k)])
        obtain ⟨u, hu_eq⟩ : IsUnit (1 - (X : ℤ⟦X⟧) ^ (k + 1)) :=
          isUnit_iff_constantCoeff.mpr (by
            rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero k)]; simp)
        have hdvd_mul : (X : ℤ⟦X⟧) ^ (d + 1) ∣
            ((∑' m : ℕ, ((X : ℤ⟦X⟧) ^ (k + 1)) ^ m) - 1) * (1 - (X : ℤ⟦X⟧) ^ (k + 1)) := by
          rw [sub_one_mul, hmul, show (1 : ℤ⟦X⟧) - (1 - X ^ (k + 1)) = X ^ (k + 1) by ring]
          exact pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hk)
        rw [← hu_eq] at hdvd_mul
        simpa only [mul_assoc, Units.mul_inv, mul_one] using
          dvd_mul_of_dvd_left hdvd_mul (u⁻¹ : (ℤ⟦X⟧)ˣ).val
      · simp⟩
  have hg_dvd : ∀ d, ∃ B, ∀ k, B ≤ k →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (if P (k + 1) then 1 - (X : ℤ⟦X⟧) ^ (k + 1) else 1) - 1 :=
    fun d ↦ ⟨d, fun k hk ↦ by
      split_ifs
      · rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (Nat.succ_le_succ hk))
      · simp⟩
  rw [tprod_mul_tprod hf_dvd hg_dvd]
  have h1 : (fun k : ℕ ↦ (if P (k + 1) then ∑' m : ℕ, (X : ℤ⟦X⟧) ^ ((k + 1) * m) else 1) *
      (if P (k + 1) then 1 - (X : ℤ⟦X⟧) ^ (k + 1) else 1)) = fun _ : ℕ ↦ (1 : ℤ⟦X⟧) := by
    funext k; split_ifs
    · rw [show (fun m : ℕ ↦ (X : ℤ⟦X⟧) ^ ((k + 1) * m)) =
          fun m : ℕ ↦ ((X : ℤ⟦X⟧) ^ (k + 1)) ^ m from funext fun m ↦ pow_mul X (k + 1) m]
      exact WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
        (by rw [map_pow, constantCoeff_X, zero_pow (Nat.succ_ne_zero k)])
    · exact mul_one 1
  rw [h1, tprod_one]

private lemma map_intCast_continuous {R : Type*} [Ring R] [TopologicalSpace R] :
    Continuous (map (Int.castRingHom R) : ℤ⟦X⟧ → R⟦X⟧) := by
  rw [continuous_iff_continuousAt]; intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  have hc : Continuous fun g : ℤ⟦X⟧ ↦ (Int.castRingHom R) (coeff d g) :=
    continuous_of_discreteTopology.comp (WithPiTopology.continuous_coeff ℤ d)
  simpa only [coeff_map] using hc.tendsto f

/-- Direct Euler-product cancellation for $\mathcal{E}_i(h)$ and $\mathcal{R}_i(n)$ (proved purely
from Euler's restricted-partition generating function and modulo-`5` factor splitting, without
invoking the Rogers-Ramanujan identities). -/
theorem mk_card_rogersRamanujanE_mul_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun h ↦ (#(rogersRamanujanE i h) : R)) *
        (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) =
      PowerSeries.mk (fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p) := by
  have hint : PowerSeries.mk (fun h ↦ (#(rogersRamanujanE i h) : ℤ)) *
        (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + (3 - i)))) =
      PowerSeries.mk (fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p) := by
    have hE : (PowerSeries.mk fun h ↦ (#(rogersRamanujanE i h) : ℤ)) = PowerSeries.mk fun h ↦
        (#(Nat.Partition.restricted h (isDenominatorOnlyResidue i)) : ℤ) := by
      ext h; rw [coeff_mk, coeff_mk, rogersRamanujanE_eq_restricted]; rfl
    rw [hE, ← tprod_ite_denominatorOnly_mul_numeratorResidue (R := ℤ) hi, ← mul_assoc,
      mk_card_restricted_mul_tprod_int (isDenominatorOnlyResidue i), one_mul,
      mk_sum_rogersRamanujanR_eq_tprod (R := ℤ) hi]
  have hmap := congrArg (map (Int.castRingHom R)) hint
  have hden : map (Int.castRingHom R) (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + (3 - i)))) =
      ∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i))) := by
    have hp := (multipliable_one_sub_X_pow_add (R := ℤ) (3 - i)).hasProd.map
      (map (Int.castRingHom R)).toMonoidHom map_intCast_continuous
    refine hp.tprod_eq.symm.trans (tprod_congr fun j ↦ ?_)
    change map (Int.castRingHom R) (1 - (X : ℤ⟦X⟧) ^ (j + (3 - i))) = _; simp
  have hmkE : map (Int.castRingHom R) (PowerSeries.mk fun h ↦ (#(rogersRamanujanE i h) : ℤ)) =
      PowerSeries.mk fun h ↦ (#(rogersRamanujanE i h) : R) := by ext h; simp
  have hmkR : map (Int.castRingHom R)
      (PowerSeries.mk fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p) =
      PowerSeries.mk fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p := by ext n; simp
  rwa [map_mul, hmkE, hden, hmkR] at hmap

/-- Direct Euler-product cancellation for $\mathcal{E}_i(h)$ in infinite-product form (proved
without invoking the Rogers-Ramanujan identities). -/
theorem mk_card_rogersRamanujanE_mul_tprod_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun h ↦ (#(rogersRamanujanE i h) : R)) *
        (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1 :=
  (mk_card_rogersRamanujanE_mul_tprod hi).trans (mk_sum_rogersRamanujanR_eq_tprod hi)

/-- Direct numerator-quotient representation for $\sum_{h \ge 0} |\mathcal{E}_i(h)| X^h$ in `R⟦X⟧`
for $i \in \{1, 2\}$ (proved without invoking the Rogers-Ramanujan identities). -/
theorem mk_card_rogersRamanujanE_eq_tprod_mul_invOfUnit {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    PowerSeries.mk (fun h ↦ (#(rogersRamanujanE i h) : R)) =
      (∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1) *
        invOfUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + (3 - i)))) 1 := by
  refine (isUnit_tprod_one_sub_X_pow_add_three_sub (R := R) hi).mul_right_cancel ?_
  rw [mul_assoc, invOfUnit_mul _ 1 (constantCoeff_tprod_one_sub_X_pow_add_three_sub hi), mul_one,
    mk_card_rogersRamanujanE_mul_tprod_eq_tprod hi]

/-- Generating-series identification for the product-quotient side of the first Rogers-Ramanujan
$q$-series with $\sum_{n \ge 0} |\mathcal{E}_2(n)| X^n$. -/
theorem rogersRamanujan_rr1_rhs_eq_mk_card_rogersRamanujanE {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ,
        if 1 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 2 ∨ j % 5 = 3) then 1 - (X : R⟦X⟧) ^ j else 1) *
        invOfUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 1))) 1 =
      PowerSeries.mk fun n ↦ (#(rogersRamanujanE 2 n) : R) :=
  (mk_card_rogersRamanujanE_eq_tprod_mul_invOfUnit (R := R) (.inr rfl)).symm

/-- Generating-series identification for the product-quotient side of the second Rogers-Ramanujan
$q$-series with $\sum_{n \ge 0} |\mathcal{E}_1(n)| X^n$. -/
theorem rogersRamanujan_rr2_rhs_eq_mk_card_rogersRamanujanE {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' j : ℕ,
        if 2 ≤ j ∧ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) then 1 - (X : R⟦X⟧) ^ j else 1) *
        invOfUnit (∏' j : ℕ, (1 - (X : R⟦X⟧) ^ (j + 2))) 1 =
      PowerSeries.mk fun n ↦ (#(rogersRamanujanE 1 n) : R) :=
  (mk_card_rogersRamanujanE_eq_tprod_mul_invOfUnit (R := R) (.inl rfl)).symm

/-- Bidirectional equivalence (infinite-product form): for $i \in \{1, 2\}$, the combinatorial
Rogers-Ramanujan identity $\forall n,\, |\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$ holds if and only
if $\left(\sum_{h \ge 0} |\mathcal{T}_i(h)| X^h\right) \prod_{j \ge 3 - i} (1 - X^j)$ equals the
numerator product in `ℤ⟦X⟧`. -/
theorem forall_card_rogersRamanujanT_eq_iff_mk_mul_tprod {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∀ n : ℕ, #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) ↔
      PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : ℤ)) *
          (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + (3 - i)))) =
        ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : ℤ⟦X⟧) ^ j else 1 := by
  rw [← mk_card_rogersRamanujanE_mul_tprod_eq_tprod (R := ℤ) hi,
    (isUnit_tprod_one_sub_X_pow_add_three_sub (R := ℤ) hi).mul_left_inj]
  refine ⟨fun h ↦ by ext n; simp [h n], fun h n ↦ ?_⟩
  simpa only [coeff_mk, Nat.cast_inj] using congrArg (coeff n) h

/-- Bidirectional equivalence (partition-series form): for $i \in \{1, 2\}$, the combinatorial
Rogers-Ramanujan identity $\forall n,\, |\mathcal{T}_i(n)| = |\mathcal{E}_i(n)|$ holds if and only
if $\left(\sum_{h \ge 0} |\mathcal{T}_i(h)| X^h\right) \prod_{j \ge 3 - i} (1 - X^j)$ equals the
signed distinct-part generating series of $\mathcal{R}_i(n)$ in `ℤ⟦X⟧`. -/
theorem forall_card_rogersRamanujanT_eq_iff_mk_mul_eq_rogersRamanujanR {i : ℕ}
    (hi : i = 1 ∨ i = 2) :
    (∀ n : ℕ, #(rogersRamanujanT i n) = #(rogersRamanujanE i n)) ↔
      PowerSeries.mk (fun h ↦ (#(rogersRamanujanT i h) : ℤ)) *
          (∏' j : ℕ, (1 - (X : ℤ⟦X⟧) ^ (j + (3 - i)))) =
        PowerSeries.mk (fun n ↦ ∑ p ∈ rogersRamanujanR i n, (-1 : ℤ) ^ partSize p) := by
  rw [forall_card_rogersRamanujanT_eq_iff_mk_mul_tprod hi,
    mk_sum_rogersRamanujanR_eq_tprod (R := ℤ) hi]

/-! ### Constant-term discrepancy witnesses and positive-`n` series expansions -/

/-- Counterexample on the literal positive-integer union $\bigcup_{n > 0} \mathcal{N}_i(n)$: for
$i \in \{1, 2\}$, the positive-degree neighborly series in `ℤ⟦X⟧` has constant term `0`, whereas
the Rogers-Ramanujan numerator product has constant term `1`, so they are unequal. -/
theorem posNeighborlySeries_ne_numeratorProd {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) ≠
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : ℤ⟦X⟧) ^ j else 1 := by
  intro heq; have hc := congrArg constantCoeff heq
  have hc0 : constantCoeff (PowerSeries.mk fun n ↦
      if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p) = 0 := by
    simpa only [Int.cast_id] using constantCoeff_posNeighborlySeries ℤ i
  rw [hc0, constantCoeff_tprod_ite_isNumeratorResidue (R := ℤ) hi] at hc; exact zero_ne_one hc

/-- Positive-`n` `tsum` form of the constant-term discrepancy witness in `ℤ⟦X⟧`. -/
theorem tsum_pos_neighborlySignature_ne_numeratorProd {i : ℕ} (hi : i = 1 ∨ i = 2) :
    (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        C (neighborlySignature q.2.1) * (X : ℤ⟦X⟧) ^ (q.1 : ℕ)) ≠
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : ℤ⟦X⟧) ^ j else 1 := by
  have htsum : (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ neighborlyPartitions i n},
        C (neighborlySignature q.2.1) * (X : ℤ⟦X⟧) ^ (q.1 : ℕ)) =
      PowerSeries.mk fun n ↦
        if n = 0 then (0 : ℤ) else ∑ p ∈ neighborlyPartitions i n, neighborlySignature p := by
    simpa only [Int.cast_id] using (hasSum_pos_neighborlySignature ℤ i).tsum_eq
  rw [htsum]; exact posNeighborlySeries_ne_numeratorProd hi

private lemma hasSum_pos_rogersRamanujanR_at (R : Type*) [CommRing R] [TopologicalSpace R]
    (i : ℕ) (m : ℕ+) :
    HasSum (fun q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ rogersRamanujanR i n} ↦
      coeff (m : ℕ) (C ((-1 : R) ^ partSize q.2.1) * (X : R⟦X⟧) ^ (q.1 : ℕ)))
      (∑ p ∈ rogersRamanujanR i m, (-1 : R) ^ partSize p) := by
  let emb : {p : (m : ℕ).Partition // p ∈ rogersRamanujanR i m} →
      (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ rogersRamanujanR i n} := fun p ↦ ⟨m, p⟩
  have hinj : Function.Injective emb := fun _ _ h ↦
    @sigma_mk_injective ℕ+ (fun n : ℕ+ ↦ {p // p ∈ rogersRamanujanR i n}) m _ _ h
  have hout : ∀ q, q ∉ Set.range emb →
      coeff (m : ℕ) (C ((-1 : R) ^ partSize q.2.1) * (X : R⟦X⟧) ^ (q.1 : ℕ)) = 0 := by
    rintro ⟨n, p⟩ hnot
    have hmn : (m : ℕ) ≠ (n : ℕ) := fun heq ↦ by
      have hn : n = m := PNat.eq heq.symm; subst hn; exact hnot ⟨p, rfl⟩
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hmn, mul_zero]
  rw [← hinj.hasSum_iff hout]
  have hcomp : ((fun q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ rogersRamanujanR i n} ↦
      coeff (m : ℕ) (C ((-1 : R) ^ partSize q.2.1) * (X : R⟦X⟧) ^ (q.1 : ℕ))) ∘ emb) =
    fun p ↦ (-1 : R) ^ partSize p.1 := by
    ext p; dsimp only [Function.comp_apply, emb]
    rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  rw [hcomp, ← Finset.sum_coe_sort (rogersRamanujanR i m)]; exact hasSum_fintype _

/-- Positive-`n` `HasSum` expansion for $\mathcal{R}_i$: the sum of $(-1)^{\mathrm{size}(\lambda)}
X^n$ over `(n : ℕ+) × {p // p ∈ rogersRamanujanR i n}` converges in `PowerSeries.WithPiTopology` to
the positive-degree part of the $\mathcal{R}_i$ generating series. -/
theorem hasSum_pos_rogersRamanujanR (R : Type*) [CommRing R] [TopologicalSpace R] (i : ℕ) :
    HasSum (fun q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ rogersRamanujanR i n} ↦
      C ((-1 : R) ^ partSize q.2.1) * (X : R⟦X⟧) ^ (q.1 : ℕ))
      (PowerSeries.mk fun n ↦
        if n = 0 then 0 else ∑ p ∈ rogersRamanujanR i n, (-1 : R) ^ partSize p) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [coeff_mk]
  by_cases hm : m = 0
  · subst hm; rw [ite_eq_left rfl]
    have hzero : (fun q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ rogersRamanujanR i n} ↦
        coeff 0 (C ((-1 : R) ^ partSize q.2.1) * (X : R⟦X⟧) ^ (q.1 : ℕ))) = 0 := by
      ext q; rw [Pi.zero_apply, coeff_C_mul, coeff_X_pow, ite_eq_right q.1.ne_zero.symm, mul_zero]
    rw [hzero]; exact hasSum_zero
  · rw [ite_eq_right hm]; exact hasSum_pos_rogersRamanujanR_at R i ⟨m, Nat.pos_of_ne_zero hm⟩

/-- Adding `1` (the empty-partition `n = 0` term) to the positive-`n` `tsum` over
$\mathcal{R}_i(n)$ yields the Rogers-Ramanujan numerator product in `R⟦X⟧` for $i \in \{1, 2\}$. -/
theorem one_add_tsum_pos_rogersRamanujanR_eq_numeratorProd (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {i : ℕ} (hi : i = 1 ∨ i = 2) :
    1 + (∑' q : (n : ℕ+) × {p : (n : ℕ).Partition // p ∈ rogersRamanujanR i n},
        C ((-1 : R) ^ partSize q.2.1) * (X : R⟦X⟧) ^ (q.1 : ℕ)) =
      ∏' j : ℕ, if isNumeratorResidue i j then 1 - (X : R⟦X⟧) ^ j else 1 := by
  rw [(hasSum_pos_rogersRamanujanR R i).tsum_eq, ← mk_sum_rogersRamanujanR_eq_tprod hi]
  ext n; rw [map_add, coeff_one, coeff_mk, coeff_mk]
  by_cases hn : n = 0; · subst hn; simp
  · simp [hn]

end Papers.arxiv_2201_02481

end
