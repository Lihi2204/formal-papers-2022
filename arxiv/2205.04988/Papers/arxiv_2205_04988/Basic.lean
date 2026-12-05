module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Computation of P(n,m),
   the Number of Integer Partitions of n into Exactly m Parts", arXiv:2205.04988 (v4),
   https://arxiv.org/abs/2205.04988v4. Original paper copyright (c) 2022 M. J. Kronenburg, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, algorithms, and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Definitions and Basic Identities for $P(n, m)$ (`arXiv:2205.04988v4`, Section 1)

Formalization of Section 1 (*Definitions and Basic Identities*) of M. J. Kronenburg,
*"Computation of $P(n,m)$, the Number of Integer Partitions of $n$ into Exactly $m$ Parts"*
(`arXiv:2205.04988v4`, 2022-06-06), under standard Lean axioms.

## Main declarations

- **Finsets, integer extensions, and series (`Papers.arxiv_2205_04988`)**: `exactParts`,
  `atMostParts`, `exactMaxPart`, `distinctExactParts`, `partitionCountInt`, `exactPartsInt`,
  `distinctExactPartsInt`, `exactPartsSeries`, `atMostPartsSeries`, `distinctExactPartsSeries`,
  plus `_def`, `mem_*`, `coeff_*`, `constantCoeff_*`, `map_*` APIs.
- **Boundary & decomposition lemmas**: `exactParts_zero_left`, `exactParts_zero_right`,
  `card_exactParts_zero_right`, `exactParts_eq_empty_of_lt`, `card_exactParts_eq_zero_of_lt`,
  `exactParts_self`, `card_exactParts_self`, `exactParts_one`, `card_exactParts_one`,
  `card_exactParts_le_card_partition`, `sum_card_exactParts_eq_card_partition`,
  `sum_card_distinctExactParts_eq_card_distincts`.
- **Bijections**: `exactPartsEquivExactMaxPart`, `atMostPartsEquivRestricted`,
  `exactPartsAddEquivAtMostParts`, and their cardinality equalities.
- **Generating series (Theorems 1.1–1.2)**: `atMostPartsSeries_eq_invOfUnit_prod`,
  `card_partition_eq_coeff_invOfUnit_prod`, `coeff_partitionSeries_eq_coeff_invOfUnit_prod`,
  `card_partition_eq_coeff_prod_inv`, `card_partition_eq_coeff_prod_expand`,
  `card_partition_eq_coeff_prod_tsum`, `card_partition_eq_natCard_sum`,
  `exactPartsSeries_eq_X_pow_mul_invOfUnit_prod`, `card_exactParts_eq_coeff_invOfUnit_prod`,
  `exactPartsSeries_eq_X_pow_mul_prod_inv`, `card_exactParts_eq_coeff_prod_inv`,
  `exactPartsSeries_eq_X_pow_mul_prod_expand`, `exactPartsSeries_eq_X_pow_mul_prod_tsum`,
  `card_exactParts_eq_natCard_sum`.
- **Recurrence, Lemma 1.4, Theorem 1.5 & witnesses**: `card_exactParts_eq_add`,
  `card_exactParts_add_eq`, `exactPartsInt_eq_add`, `exactPartsSeries_eq_X_pow_mul_add_X_mul`,
  `sum_pow_mul_prod_one_sub_pow_eq_one`, `card_atMostParts_eq_sum_card_exactParts`,
  `sum_exactPartsSeries_eq_atMostPartsSeries`, `sum_card_exactParts_eq_card_exactParts_add`,
  `card_atMostParts_eq_card_exactParts_add`, `sum_card_exactParts_sub_eq_card_exactParts`,
  `card_atMostParts_sub_eq_card_exactParts`, `card_partition_eq_card_exactParts_two_mul`,
  `card_partition_eq_card_exactParts_add_of_le`, `card_exactParts_witnesses`.

## Source correspondence

Section 1 (`mjk34paper.ltx`, lines 59–145):
- Definitions (Eq. (1.1), lines 61–66): `PowerSeries.coeff`, `exactParts`, `atMostParts`,
  `exactMaxPart`, `distinctExactParts`, integer extensions, and generating series.
- `\label{pnq}` (Eqs. (1.2)–(1.3)): `card_partition_eq_coeff_invOfUnit_prod`,
  `card_partition_eq_coeff_prod_inv`, `card_partition_eq_coeff_prod_expand`,
  `card_partition_eq_coeff_prod_tsum`, `card_partition_eq_natCard_sum`.
- `\label{pnmq}` (Eqs. (1.4)–(1.5)): `exactPartsEquivExactMaxPart`,
  `exactPartsSeries_eq_X_pow_mul_invOfUnit_prod`, `card_exactParts_eq_coeff_invOfUnit_prod`,
  `exactPartsSeries_eq_X_pow_mul_prod_inv`, `card_exactParts_eq_coeff_prod_inv`,
  `exactPartsSeries_eq_X_pow_mul_prod_expand`, `exactPartsSeries_eq_X_pow_mul_prod_tsum`,
  `card_exactParts_eq_natCard_sum`.
- `\label{recur}` (Eqs. (1.6)–(1.7)): `exactPartsInt_eq_add`, `card_exactParts_eq_add`,
  `card_exactParts_add_eq`, `exactPartsSeries_eq_X_pow_mul_add_X_mul`.
- `\label{mylemma}` (Eqs. (1.8)–(1.9)): `sum_pow_mul_prod_one_sub_pow_eq_one`.
- Eq. (1.10) & line 144: generalized unconditionally (`card_atMostParts_eq_sum_card_exactParts`,
  `sum_card_exactParts_eq_card_exactParts_add`, `card_atMostParts_eq_card_exactParts_add`), with
  sharp shifted `m ≤ n` form (`sum_card_exactParts_sub_eq_card_exactParts`) and
  `card_partition_eq_card_exactParts_two_mul`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2205_04988

open Nat.Partition

/-! ### Partition Finsets, Integer Extensions, and Formal Power Series -/

/-- The finset of partitions of `n` having exactly `m` parts. -/
def exactParts (n m : ℕ) : Finset n.Partition := Finset.univ.filter fun p ↦ p.parts.card = m
theorem exactParts_def (n m : ℕ) :
    exactParts n m = Finset.univ.filter fun p ↦ p.parts.card = m := rfl
@[simp, grind =] theorem mem_exactParts {n m : ℕ} {p : n.Partition} :
    p ∈ exactParts n m ↔ p.parts.card = m := by simp [exactParts_def]
/-- The finset of partitions of `n` having at most `m` parts. -/
def atMostParts (n m : ℕ) : Finset n.Partition := Finset.univ.filter fun p ↦ p.parts.card ≤ m
theorem atMostParts_def (n m : ℕ) :
    atMostParts n m = Finset.univ.filter fun p ↦ p.parts.card ≤ m := rfl
@[simp, grind =] theorem mem_atMostParts {n m : ℕ} {p : n.Partition} :
    p ∈ atMostParts n m ↔ p.parts.card ≤ m := by simp [atMostParts_def]
/-- The finset of partitions of `n` whose largest part is `m`. -/
def exactMaxPart (n m : ℕ) : Finset n.Partition := Finset.univ.filter fun p ↦ p.largestPart = m
theorem exactMaxPart_def (n m : ℕ) :
    exactMaxPart n m = Finset.univ.filter fun p ↦ p.largestPart = m := rfl
@[simp, grind =] theorem mem_exactMaxPart {n m : ℕ} {p : n.Partition} :
    p ∈ exactMaxPart n m ↔ p.largestPart = m := by simp [exactMaxPart_def]
/-- The finset of partitions of `n` into exactly `m` distinct parts. -/
def distinctExactParts (n m : ℕ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p ↦ p.parts.card = m
theorem distinctExactParts_def (n m : ℕ) :
    distinctExactParts n m = (Nat.Partition.distincts n).filter fun p ↦ p.parts.card = m := rfl
@[simp, grind =] theorem mem_distinctExactParts {n m : ℕ} {p : n.Partition} :
    p ∈ distinctExactParts n m ↔ p ∈ distincts n ∧ p.parts.card = m := by
  simp [distinctExactParts_def]
theorem mem_distinctExactParts_iff_nodup {n m : ℕ} {p : n.Partition} :
    p ∈ distinctExactParts n m ↔ p.parts.Nodup ∧ p.parts.card = m := by
  simp [distinctExactParts_def, distincts]
/-- Zero-extension of the partition count `n ↦ Fintype.card n.Partition` to `ℤ`. -/
def partitionCountInt (n : ℤ) : ℕ := Int.extendZero (fun k ↦ Fintype.card k.Partition) n
theorem partitionCountInt_def (n : ℤ) :
    partitionCountInt n = Int.extendZero (fun k ↦ Fintype.card k.Partition) n := rfl
@[simp, grind =] theorem partitionCountInt_natCast (n : ℕ) :
    partitionCountInt n = Fintype.card n.Partition := Int.extendZero_natCast _ n
@[simp, grind =] theorem partitionCountInt_of_neg {n : ℤ} (hn : n < 0) :
    partitionCountInt n = 0 := Int.extendZero_of_neg _ hn
theorem partitionCountInt_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    partitionCountInt n = Fintype.card n.toNat.Partition := Int.extendZero_of_nonneg _ hn
/-- Zero-extension of `(n, m) ↦ #(exactParts n m)` to `ℤ × ℤ`. -/
def exactPartsInt (n m : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ m then #(exactParts n.toNat m.toNat) else 0
theorem exactPartsInt_def (n m : ℤ) :
    exactPartsInt n m = if 0 ≤ n ∧ 0 ≤ m then #(exactParts n.toNat m.toNat) else 0 := rfl
@[simp, grind =] theorem exactPartsInt_natCast (n m : ℕ) :
    exactPartsInt n m = #(exactParts n m) := by simp [exactPartsInt_def]
@[simp, grind =] theorem exactPartsInt_of_neg_left {n m : ℤ} (hn : n < 0) :
    exactPartsInt n m = 0 := by simp [exactPartsInt_def, not_le.mpr hn]
@[simp, grind =] theorem exactPartsInt_of_neg_right {n m : ℤ} (hm : m < 0) :
    exactPartsInt n m = 0 := by simp [exactPartsInt_def, not_le.mpr hm]
theorem exactPartsInt_of_nonneg {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    exactPartsInt n m = #(exactParts n.toNat m.toNat) := by simp [exactPartsInt_def, hn, hm]
/-- Zero-extension of `(n, m) ↦ #(distinctExactParts n m)` to `ℤ × ℤ`. -/
def distinctExactPartsInt (n m : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ m then #(distinctExactParts n.toNat m.toNat) else 0
theorem distinctExactPartsInt_def (n m : ℤ) :
    distinctExactPartsInt n m =
      if 0 ≤ n ∧ 0 ≤ m then #(distinctExactParts n.toNat m.toNat) else 0 := rfl
@[simp, grind =] theorem distinctExactPartsInt_natCast (n m : ℕ) :
    distinctExactPartsInt n m = #(distinctExactParts n m) := by simp [distinctExactPartsInt_def]
@[simp, grind =] theorem distinctExactPartsInt_of_neg_left {n m : ℤ} (hn : n < 0) :
    distinctExactPartsInt n m = 0 := by simp [distinctExactPartsInt_def, not_le.mpr hn]
@[simp, grind =] theorem distinctExactPartsInt_of_neg_right {n m : ℤ} (hm : m < 0) :
    distinctExactPartsInt n m = 0 := by simp [distinctExactPartsInt_def, not_le.mpr hm]
theorem distinctExactPartsInt_of_nonneg {n m : ℤ} (hn : 0 ≤ n) (hm : 0 ≤ m) :
    distinctExactPartsInt n m = #(distinctExactParts n.toNat m.toNat) := by
  simp [distinctExactPartsInt_def, hn, hm]
/-- Ordinary generating series `∑_{n ≥ 0} #(exactParts n m) X^n`. -/
noncomputable def exactPartsSeries (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(exactParts n m) : R)
theorem exactPartsSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    exactPartsSeries R m = PowerSeries.mk fun n ↦ (#(exactParts n m) : R) := rfl
@[simp, grind =] theorem coeff_exactPartsSeries (R : Type*) [Semiring R] (m n : ℕ) :
    PowerSeries.coeff n (exactPartsSeries R m) = (#(exactParts n m) : R) := PowerSeries.coeff_mk n _
@[simp] theorem map_exactPartsSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (m : ℕ) :
    PowerSeries.map f (exactPartsSeries R m) = exactPartsSeries S m := by ext n; simp
/-- Ordinary generating series `∑_{n ≥ 0} #(atMostParts n m) X^n`. -/
noncomputable def atMostPartsSeries (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(atMostParts n m) : R)
theorem atMostPartsSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    atMostPartsSeries R m = PowerSeries.mk fun n ↦ (#(atMostParts n m) : R) := rfl
@[simp, grind =] theorem coeff_atMostPartsSeries (R : Type*) [Semiring R] (m n : ℕ) :
    PowerSeries.coeff n (atMostPartsSeries R m) = (#(atMostParts n m) : R) :=
  PowerSeries.coeff_mk n _
@[simp] theorem map_atMostPartsSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (m : ℕ) :
    PowerSeries.map f (atMostPartsSeries R m) = atMostPartsSeries S m := by ext n; simp
/-- Ordinary generating series `∑_{n ≥ 0} #(distinctExactParts n m) X^n`. -/
noncomputable def distinctExactPartsSeries (R : Type*) [Semiring R] (m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(distinctExactParts n m) : R)
theorem distinctExactPartsSeries_def (R : Type*) [Semiring R] (m : ℕ) :
    distinctExactPartsSeries R m = PowerSeries.mk fun n ↦ (#(distinctExactParts n m) : R) := rfl
@[simp, grind =] theorem coeff_distinctExactPartsSeries (R : Type*) [Semiring R] (m n : ℕ) :
    PowerSeries.coeff n (distinctExactPartsSeries R m) = (#(distinctExactParts n m) : R) :=
  PowerSeries.coeff_mk n _
@[simp] theorem map_distinctExactPartsSeries {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (m : ℕ) :
    PowerSeries.map f (distinctExactPartsSeries R m) = distinctExactPartsSeries S m := by
  ext n; simp

/-! ### Boundary Evaluations and Decompositions -/

theorem exactParts_zero_left (m : ℕ) :
    exactParts 0 m = if m = 0 then Finset.univ else ∅ := by
  ext p; simp only [mem_exactParts, partition_zero_parts, Multiset.card_zero]
  split_ifs with hm
  · simp [hm, Subsingleton.elim p default]
  · simp [Ne.symm hm]

@[simp] theorem card_exactParts_zero_left (m : ℕ) :
    #(exactParts 0 m) = if m = 0 then 1 else 0 := by
  rw [exactParts_zero_left]; split_ifs <;> simp

theorem exactParts_zero_right (n : ℕ) :
    exactParts n 0 = if n = 0 then Finset.univ else ∅ := by
  ext p; simp only [mem_exactParts, Multiset.card_eq_zero]
  split_ifs with hn
  · subst hn; simp [Subsingleton.elim p default]
  · simp only [Finset.notMem_empty, iff_false]
    intro hp; have hsum := p.parts_sum; rw [hp, Multiset.sum_zero] at hsum; exact hn hsum.symm

@[simp] theorem card_exactParts_zero_right (n : ℕ) :
    #(exactParts n 0) = if n = 0 then 1 else 0 := by
  rw [exactParts_zero_right]; split_ifs with hn
  · subst hn; simp
  · simp

@[simp] theorem constantCoeff_exactPartsSeries (R : Type*) [Semiring R] (m : ℕ) :
    PowerSeries.constantCoeff (exactPartsSeries R m) = if m = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_exactPartsSeries, card_exactParts_zero_left]
  split_ifs <;> simp

/-- When `n < m`, there are no partitions of `n` into `m` parts. -/
theorem exactParts_eq_empty_of_lt {n m : ℕ} (hnm : n < m) : exactParts n m = ∅ := by
  ext p; simp only [mem_exactParts, Finset.notMem_empty, iff_false]
  have hle := p.card_parts_le; omega

@[simp, grind =] theorem card_exactParts_eq_zero_of_lt {n m : ℕ} (hnm : n < m) :
    #(exactParts n m) = 0 := by rw [exactParts_eq_empty_of_lt hnm, Finset.card_empty]

/-- The unique partition of `n` into `n` parts is the all-ones partition `ones n`. -/
theorem exactParts_self (n : ℕ) : exactParts n n = {TauCeti.Nat.Partition.ones n} := by
  ext p; simp only [mem_exactParts, Finset.mem_singleton]
  constructor
  · intro hcard; ext : 1; rw [TauCeti.Nat.Partition.ones_parts]
    refine Multiset.eq_replicate.mpr ⟨hcard, fun a ha ↦ ?_⟩
    by_contra hne
    have hgt : 2 ≤ a := by have hpos := p.parts_pos ha; omega
    have herase_sum : (p.parts.erase a).card ≤ (p.parts.erase a).sum := by
      simpa using (p.parts.erase a).card_nsmul_le_sum (a := 1) fun x hx ↦
        p.parts_pos (Multiset.erase_subset a p.parts hx)
    have herase_card : (p.parts.erase a).card = n - 1 := by
      rw [Multiset.card_erase_of_mem ha, hcard, Nat.pred_eq_sub_one]
    have hsum : a + (p.parts.erase a).sum = n := by
      simpa [p.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase ha)
    have hnpos : 1 ≤ n := (p.parts_pos ha).trans_le (p.le_of_mem_parts ha); omega
  · rintro rfl; simp [TauCeti.Nat.Partition.ones_parts]

@[simp] theorem card_exactParts_self (n : ℕ) : #(exactParts n n) = 1 := by
  rw [exactParts_self, Finset.card_singleton]

/-- Exact single-part partitions of `n`: empty for `n = 0` and `{indiscrete n}` for `n ≠ 0`. -/
theorem exactParts_one (n : ℕ) :
    exactParts n 1 = if n = 0 then ∅ else {Nat.Partition.indiscrete n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [exactParts_zero_left]
  · simp only [hn.ne', ↓reduceIte]; ext p; simp only [mem_exactParts, Finset.mem_singleton]
    constructor
    · intro hcard; obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
      have ha_eq : a = n := by have := p.parts_sum; simpa [ha] using this
      ext : 1; rw [ha, ha_eq, Nat.Partition.indiscrete_parts hn.ne']
    · rintro rfl; simp [Nat.Partition.indiscrete_parts hn.ne']

@[simp] theorem card_exactParts_one (n : ℕ) :
    #(exactParts n 1) = if n = 0 then 0 else 1 := by rw [exactParts_one]; split_ifs <;> simp

/-- For every `n m : ℕ`, `#(exactParts n m) ≤ Fintype.card n.Partition`. -/
theorem card_exactParts_le_card_partition (n m : ℕ) :
    #(exactParts n m) ≤ Fintype.card n.Partition := Finset.card_le_univ _

/-- Partition counts decompose over part counts `0 ≤ m ≤ n`: `∑_{m=0}^n P(n, m) = P(n)`. -/
theorem sum_card_exactParts_eq_card_partition (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), #(exactParts n m) = Fintype.card n.Partition := by
  rw [← Finset.card_univ]
  have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition),
      p.parts.card ∈ Finset.range (n + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [exactParts_def]

/-- Distinct-part partition counts decompose over part counts `0 ≤ m ≤ n`:
`∑_{m=0}^n Q(n, m) = Q(n)`. -/
theorem sum_card_distinctExactParts_eq_card_distincts (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), #(distinctExactParts n m) = #(distincts n) := by
  have hmaps : ∀ p ∈ distincts n, p.parts.card ∈ Finset.range (n + 1) :=
    fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le p.card_parts_le)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [distinctExactParts_def]

theorem atMostParts_zero_left (m : ℕ) : atMostParts 0 m = Finset.univ := by
  ext p; simp [Subsingleton.elim p default]

@[simp] theorem card_atMostParts_zero_left (m : ℕ) : #(atMostParts 0 m) = 1 := by
  rw [atMostParts_zero_left, Finset.card_univ, Fintype.card_unique]

@[simp] theorem constantCoeff_atMostPartsSeries (R : Type*) [Semiring R] (m : ℕ) :
    PowerSeries.constantCoeff (atMostPartsSeries R m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_atMostPartsSeries,
    card_atMostParts_zero_left, Nat.cast_one]

@[simp] theorem constantCoeff_distinctExactPartsSeries (R : Type*) [Semiring R] (m : ℕ) :
    PowerSeries.constantCoeff (distinctExactPartsSeries R m) = if m = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_distinctExactPartsSeries]
  have hzero : distinctExactParts 0 m = if m = 0 then Finset.univ else ∅ := by
    ext p; simp only [mem_distinctExactParts, distincts, Finset.mem_filter, Finset.mem_univ,
      partition_zero_parts, Multiset.nodup_zero, Multiset.card_zero, true_and]
    split_ifs with hm
    · simp [hm, Subsingleton.elim p default]
    · simp [Ne.symm hm]
  rw [hzero]; split_ifs <;> simp

/-- When `n ≤ m`, every partition of `n` has at most `m` parts. -/
theorem atMostParts_eq_univ_of_le {n m : ℕ} (hnm : n ≤ m) :
    atMostParts n m = Finset.univ := by ext p; simp [p.card_parts_le.trans hnm]

/-- When `n ≤ m`, `#(atMostParts n m) = Fintype.card n.Partition`. -/
theorem card_atMostParts_eq_card_partition_of_le {n m : ℕ} (hnm : n ≤ m) :
    #(atMostParts n m) = Fintype.card n.Partition := by
  rw [atMostParts_eq_univ_of_le hnm, Finset.card_univ]

/-! ### Conjugation and Shifted-Parts Bijections -/

/-- Conjugation gives an equivalence between partitions of `n` into exactly `m` parts and
partitions of `n` with largest part `m`. -/
def exactPartsEquivExactMaxPart (n m : ℕ) : exactParts n m ≃ exactMaxPart n m where
  toFun p := ⟨p.1.conjugate, mem_exactMaxPart.mpr <| by
    rw [largestPart_conjugate, mem_exactParts.mp p.2]⟩
  invFun q := ⟨q.1.conjugate, mem_exactParts.mpr <| by
    rw [card_conjugate_parts, mem_exactMaxPart.mp q.2]⟩
  left_inv p := Subtype.ext (conjugate_conjugate p.1)
  right_inv q := Subtype.ext (conjugate_conjugate q.1)

@[simp] theorem exactPartsEquivExactMaxPart_apply (n m : ℕ) (p : exactParts n m) :
    (exactPartsEquivExactMaxPart n m p).1 = p.1.conjugate := rfl

@[simp] theorem exactPartsEquivExactMaxPart_symm_apply (n m : ℕ) (q : exactMaxPart n m) :
    ((exactPartsEquivExactMaxPart n m).symm q).1 = q.1.conjugate := rfl

/-- The number of partitions of `n` into exactly `m` parts equals the number of partitions of `n`
with largest part `m`. -/
theorem card_exactParts_eq_card_exactMaxPart (n m : ℕ) :
    #(exactParts n m) = #(exactMaxPart n m) := by
  rw [← Fintype.card_coe (exactParts n m), ← Fintype.card_coe (exactMaxPart n m)]
  exact Fintype.card_congr (exactPartsEquivExactMaxPart n m)

private theorem forall_mem_parts_le_iff_largestPart_le {n m : ℕ} (p : n.Partition) :
    (∀ i ∈ p.parts, i ≤ m) ↔ p.largestPart ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact ⟨fun h ↦ h p.largestPart (largestPart_mem_parts hn p),
      fun h i hi ↦ (le_largestPart_of_mem hi).trans h⟩

/-- Conjugation gives an equivalence between partitions of `n` into at most `m` parts and
partitions of `n` into parts at most `m`. -/
def atMostPartsEquivRestricted (n m : ℕ) :
    atMostParts n m ≃ restricted n (· ≤ m) where
  toFun p := ⟨p.1.conjugate, by
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [forall_mem_parts_le_iff_largestPart_le, largestPart_conjugate]
    exact mem_atMostParts.mp p.2⟩
  invFun q := ⟨q.1.conjugate, mem_atMostParts.mpr <| by
    rw [card_conjugate_parts, ← forall_mem_parts_le_iff_largestPart_le]
    have hq := q.2
    simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hq⟩
  left_inv p := Subtype.ext (conjugate_conjugate p.1)
  right_inv q := Subtype.ext (conjugate_conjugate q.1)

@[simp] theorem atMostPartsEquivRestricted_apply (n m : ℕ) (p : atMostParts n m) :
    (atMostPartsEquivRestricted n m p).1 = p.1.conjugate := rfl

@[simp] theorem atMostPartsEquivRestricted_symm_apply (n m : ℕ) (q : restricted n (· ≤ m)) :
    ((atMostPartsEquivRestricted n m).symm q).1 = q.1.conjugate := rfl

/-- The number of partitions of `n` into at most `m` parts equals the number of partitions of `n`
into parts at most `m`. -/
theorem card_atMostParts_eq_card_restricted (n m : ℕ) :
    #(atMostParts n m) = #(restricted n (· ≤ m)) := by
  rw [← Fintype.card_coe (atMostParts n m), ← Fintype.card_coe (restricted n (· ≤ m))]
  exact Fintype.card_congr (atMostPartsEquivRestricted n m)

private theorem sum_map_add_map {s : Multiset ℕ} (f g : ℕ → ℕ) :
    (s.map fun x ↦ f x + g x).sum = (s.map f).sum + (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]; omega

/-- Subtracting `1` from each part (and dropping zeros) gives an equivalence between partitions of
`n + m` into `m` parts and partitions of `n` into at most `m` parts. -/
def exactPartsAddEquivAtMostParts (n m : ℕ) :
    exactParts (n + m) m ≃ atMostParts n m where
  toFun p :=
    have hp := mem_exactParts.mp p.2
    have hsum : (p.1.parts.map (· - 1)).sum = n := by
      have hadd : (p.1.parts.map (· - 1)).sum + p.1.parts.card = p.1.parts.sum := by
        have hmap : p.1.parts.map (fun x ↦ (x - 1) + 1) = p.1.parts := by
          conv_rhs => rw [← Multiset.map_id p.1.parts]
          refine Multiset.map_congr rfl fun x hx ↦ ?_
          have hxpos := p.1.parts_pos hx; dsimp only [id_eq]; omega
        calc (p.1.parts.map (· - 1)).sum + p.1.parts.card
            = (p.1.parts.map (· - 1)).sum + (p.1.parts.map fun _ ↦ 1).sum := by simp
          _ = (p.1.parts.map fun x ↦ (x - 1) + 1).sum := (sum_map_add_map _ _).symm
          _ = p.1.parts.sum := by rw [hmap]
      rw [hp, p.1.parts_sum] at hadd; omega
    ⟨ofSums n (p.1.parts.map (· - 1)) hsum, mem_atMostParts.mpr <| by
      simpa [ofSums, hp] using
        Multiset.card_le_card (Multiset.filter_le (· ≠ 0) (p.1.parts.map (· - 1)))⟩
  invFun q :=
    have hq := mem_atMostParts.mp q.2
    let parts' := (q.1.parts + Multiset.replicate (m - q.1.parts.card) 0).map (· + 1)
    ⟨⟨parts', fun {a} ha ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; omega,
      by
        have h1 : (q.1.parts.map (· + 1)).sum = n + q.1.parts.card := by
          calc (q.1.parts.map (· + 1)).sum
              = (q.1.parts.map (fun x ↦ x)).sum + (q.1.parts.map fun _ ↦ 1).sum :=
                  sum_map_add_map (fun x ↦ x) (fun _ ↦ 1)
            _ = q.1.parts.sum + q.1.parts.card := by simp
            _ = n + q.1.parts.card := by rw [q.1.parts_sum]
        dsimp only [parts']; rw [Multiset.map_add, Multiset.sum_add, h1, Multiset.map_replicate,
          Multiset.sum_replicate, smul_eq_mul]; omega⟩,
      mem_exactParts.mpr <| by
        dsimp only [parts']
        simp only [Multiset.card_map, Multiset.card_add, Multiset.card_replicate]; omega⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only
    set r := p.1.parts.map (· - 1)
    have hcard : r.card = m := by simp [r, mem_exactParts.mp p.2]
    have hzeros : (r.filter (· = 0)) = Multiset.replicate (m - (r.filter (· ≠ 0)).card) 0 := by
      refine Multiset.eq_replicate.mpr ⟨?_, fun x hx ↦ (Multiset.mem_filter.mp hx).2⟩
      have hsplit := congrArg Multiset.card (Multiset.filter_add_not (· = 0) r)
      have hfeq : r.filter (fun a ↦ ¬ a = 0) = r.filter (· ≠ 0) := rfl
      rw [Multiset.card_add, hfeq, hcard] at hsplit; omega
    have hsplit : (r.filter (· ≠ 0)) + Multiset.replicate (m - (r.filter (· ≠ 0)).card) 0 = r := by
      rw [← hzeros, add_comm]; exact Multiset.filter_add_not (· = 0) r
    change (r.filter (· ≠ 0) +
      Multiset.replicate (m - (r.filter (· ≠ 0)).card) 0).map (· + 1) = p.1.parts
    rw [hsplit]; simp only [r, Multiset.map_map, Function.comp_def]
    conv_rhs => rw [← Multiset.map_id p.1.parts]
    refine Multiset.map_congr rfl fun x hx ↦ ?_
    have hxpos := p.1.parts_pos hx; dsimp only [id_eq]; omega
  right_inv q := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only [ofSums]; rw [Multiset.map_map]
    have hid : ((fun x : ℕ ↦ x - 1) ∘ (· + 1)) = id := funext fun x ↦ by simp
    rw [hid, Multiset.map_id, Multiset.filter_add, Multiset.filter_eq_self.mpr (fun x hx ↦
      (q.1.parts_pos hx).ne')]
    have hrep : (Multiset.replicate (m - q.1.parts.card) 0).filter (· ≠ 0) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx; simp [(Multiset.mem_replicate.mp hx).2]
    rw [hrep, add_zero]

@[simp] theorem exactPartsAddEquivAtMostParts_apply_parts (n m : ℕ) (p : exactParts (n + m) m) :
    (exactPartsAddEquivAtMostParts n m p).1.parts = (p.1.parts.map (· - 1)).filter (· ≠ 0) := rfl

@[simp] theorem exactPartsAddEquivAtMostParts_symm_apply_parts (n m : ℕ) (q : atMostParts n m) :
    ((exactPartsAddEquivAtMostParts n m).symm q).1.parts =
      (q.1.parts + Multiset.replicate (m - q.1.parts.card) 0).map (· + 1) := rfl

/-- `P(n + m, m) = P(n | at most m parts)` for all `n, m : ℕ`. -/
theorem card_exactParts_add_eq_card_atMostParts (n m : ℕ) :
    #(exactParts (n + m) m) = #(atMostParts n m) := by
  rw [← Fintype.card_coe (exactParts (n + m) m), ← Fintype.card_coe (atMostParts n m)]
  exact Fintype.card_congr (exactPartsAddEquivAtMostParts n m)

/-! ### Generating Functions for $P(n)$ and $P(n, m)$ (Theorems 1.1 & 1.2) -/

private lemma prod_Icc_eq_prod_range {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∏ j ∈ Finset.Icc 1 m, f j = ∏ j ∈ Finset.range m, f (j + 1) := by
  refine Finset.prod_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; omega
  · intro _ _; omega
  · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega

private lemma constantCoeff_prod_Icc_one_sub_X_pow {R : Type*} [CommRing R] (m : ℕ) :
    PowerSeries.constantCoeff
      (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
  simp [hj0]

private lemma invOfUnit_eq_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 1) (hab : a * b = 1) :
    PowerSeries.invOfUnit b 1 = a := by
  calc PowerSeries.invOfUnit b 1
      = (a * b) * PowerSeries.invOfUnit b 1 := by rw [hab, one_mul]
    _ = a * (b * PowerSeries.invOfUnit b 1) := mul_assoc _ _ _
    _ = a := by rw [PowerSeries.mul_invOfUnit _ 1 (by rw [hb, Units.val_one]), mul_one]

private noncomputable def restrictedEquivWeight (n m : ℕ) :
    restricted n (· ≤ m) ≃
      {e : Fin m →₀ ℕ // Finsupp.weight (fun j : Fin m ↦ j.1 + 1) e = n} where
  toFun p :=
    ⟨Finsupp.onFinset Finset.univ (fun j : Fin m ↦ p.1.parts.count (j.1 + 1))
        (fun _ _ ↦ Finset.mem_univ _), by
      have hp : ∀ a ∈ p.1.parts, a ≤ m := by
        have hm := p.2; simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hsum1 : ∑ j : Fin m, (Finsupp.onFinset Finset.univ
            (fun j : Fin m ↦ p.1.parts.count (j.1 + 1))
            (fun _ _ ↦ Finset.mem_univ _)) j • (j.1 + 1) =
          ∑ k ∈ Finset.Icc 1 m, p.1.parts.count k * k := by
        simp only [Finsupp.onFinset_apply, smul_eq_mul]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ p.1.parts.count (j + 1) * (j + 1)) m]
        symm; refine Finset.sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; omega
        · intro _ _; omega
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]
      have hsub : p.1.parts.toFinset ⊆ Finset.Icc 1 m := fun a ha ↦ Finset.mem_Icc.mpr
        ⟨p.1.parts_pos (Multiset.mem_toFinset.mp ha), hp a (Multiset.mem_toFinset.mp ha)⟩
      rw [hsum1, ← Finset.sum_subset hsub (fun k _ hk ↦ by
        simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hk)])]
      simp_rw [← smul_eq_mul]; rw [← Finset.sum_multiset_count, p.1.parts_sum]⟩
  invFun e :=
    let l : Multiset ℕ := ∑ j : Fin m, Multiset.replicate (e.1 j) (j.1 + 1)
    ⟨⟨l, fun {a} ha ↦ by
        obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp ha
        rw [(Multiset.mem_replicate.mp hj).2]; exact Nat.succ_pos j.1,
      by
        have he := e.2; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at he
        simpa [l, Multiset.sum_sum, Multiset.sum_replicate, smul_eq_mul] using he⟩,
      by
        simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha; obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp ha
        rw [(Multiset.mem_replicate.mp hj).2]; exact j.isLt⟩
  left_inv p := by
    apply Subtype.ext; apply Nat.Partition.ext; apply Multiset.ext.mpr; intro k
    have hp : ∀ a ∈ p.1.parts, a ≤ m := by
      have hm := p.2; simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm
    dsimp only; rw [Multiset.count_sum']; simp_rw [Multiset.count_replicate, Finsupp.onFinset_apply]
    by_cases hk1 : 1 ≤ k ∧ k ≤ m
    · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin m)]
      · simp [show (⟨k - 1, by omega⟩ : Fin m).1 + 1 = k by simp; omega]
      · intro j _ hne; rw [ite_eq_right]; intro heq; exfalso; apply hne; ext1; dsimp only; omega
      · simp
    · rw [Finset.sum_eq_zero]
      · symm; rw [Multiset.count_eq_zero]; exact fun hmem ↦ hk1 ⟨p.1.parts_pos hmem, hp k hmem⟩
      · intro j _; rw [ite_eq_right]; intro heq; exfalso; apply hk1
        exact ⟨by omega, by have := j.isLt; omega⟩
  right_inv e := by
    apply Subtype.ext; ext j; dsimp only
    rw [Finsupp.onFinset_apply, Multiset.count_sum']; simp_rw [Multiset.count_replicate]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j _ hne; rw [ite_eq_right]; intro heq; exact (hne (Fin.ext (by omega))).elim
    · simp

private lemma natCard_weight_eq_card_atMostParts (n m : ℕ) :
    Nat.card {e : Fin m →₀ ℕ // Finsupp.weight (fun j : Fin m ↦ j.1 + 1) e = n} =
      #(atMostParts n m) := by
  rw [← Fintype.card_coe (atMostParts n m), ← Nat.card_eq_fintype_card,
    Nat.card_congr (atMostPartsEquivRestricted n m), Nat.card_congr (restrictedEquivWeight n m)]

private lemma atMostPartsSeries_mul_prod_one_sub_X_pow (R : Type*) [CommRing R] (m : ℕ) :
    atMostPartsSeries R m * ∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j) = 1 := by
  have hmk : atMostPartsSeries R m = PowerSeries.mk (fun n ↦ (Nat.card {e : Fin m →₀ ℕ //
      Finsupp.weight (fun j : Fin m ↦ j.1 + 1) e = n} : R)) := by
    ext n; simp [natCard_weight_eq_card_atMostParts]
  have hprod : ∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j) =
      ∏ j : Fin m, (1 - (PowerSeries.X : R⟦X⟧) ^ (j.1 + 1)) := by
    rw [prod_Icc_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
  rw [hmk, hprod]
  exact PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow (R := R)
    (fun j : Fin m ↦ Nat.succ_ne_zero j.1)

/-- Over any commutative ring `R`, `atMostPartsSeries R m` equals the product of the expanded
geometric series `∏ j ∈ range m, expand (j + 1) _ (mk 1)`. -/
theorem atMostPartsSeries_eq_prod_expand (R : Type*) [CommRing R] (m : ℕ) :
    atMostPartsSeries R m = ∏ j ∈ Finset.range m,
      PowerSeries.expand (j + 1) (Nat.succ_ne_zero j) (PowerSeries.mk 1 : R⟦X⟧) := by
  have hprod : (∏ j ∈ Finset.range m,
        PowerSeries.expand (j + 1) (Nat.succ_ne_zero j) (PowerSeries.mk 1 : R⟦X⟧)) *
      (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) = 1 := by
    rw [prod_Icc_eq_prod_range, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦
      PowerSeries.expand_mk_one_mul_one_sub_X_pow (j + 1) (Nat.succ_ne_zero j)
  have hb := constantCoeff_prod_Icc_one_sub_X_pow (R := R) m
  rw [← invOfUnit_eq_of_mul_eq_one hb (atMostPartsSeries_mul_prod_one_sub_X_pow R m),
    ← invOfUnit_eq_of_mul_eq_one hb hprod]

/-- Over any commutative ring `R`, `atMostPartsSeries R m` is the inverse of
`∏ j ∈ Icc 1 m, (1 - X ^ j)`. -/
theorem atMostPartsSeries_eq_invOfUnit_prod (R : Type*) [CommRing R] (m : ℕ) :
    atMostPartsSeries R m =
      PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 :=
  (invOfUnit_eq_of_mul_eq_one (constantCoeff_prod_Icc_one_sub_X_pow m)
    (atMostPartsSeries_mul_prod_one_sub_X_pow R m)).symm

/-- Over any field `K`, `atMostPartsSeries K m` equals `(∏ j ∈ Icc 1 m, (1 - X ^ j))⁻¹`. -/
theorem atMostPartsSeries_eq_prod_inv (K : Type*) [Field K] (m : ℕ) :
    atMostPartsSeries K m = (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : K⟦X⟧) ^ j))⁻¹ := by
  rw [atMostPartsSeries_eq_invOfUnit_prod]
  exact PowerSeries.invOfUnit_eq' _ 1 (by rw [constantCoeff_prod_Icc_one_sub_X_pow, Units.val_one])

/-- In the coefficientwise topology on `R⟦X⟧`, `atMostPartsSeries R m` equals the finite product
of geometric series `∏ j ∈ Icc 1 m, ∑' k : ℕ, X ^ (j * k)`. -/
theorem atMostPartsSeries_eq_prod_tsum (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] (m : ℕ) :
    atMostPartsSeries R m =
      ∏ j ∈ Finset.Icc 1 m, ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (j * k) := by
  have hp := hasProd_powerSeriesMk_card_restricted R (· ≤ m)
  have hser : (PowerSeries.mk fun n ↦ (#(restricted n (· ≤ m)) : R)) = atMostPartsSeries R m := by
    ext n; simp [card_atMostParts_eq_card_restricted]
  rw [hser] at hp
  have hp2 : HasProd (fun i : ℕ ↦ if i + 1 ≤ m then
        ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * k) else 1)
      (∏ i ∈ Finset.range m, ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * k)) := by
    rw [HasProd]; refine tendsto_atTop_of_eventually_const (i₀ := Finset.range m) fun s hs ↦ ?_
    have hite : (fun i : ℕ ↦ if i + 1 ≤ m then ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * k)
        else 1) = fun i : ℕ ↦ if i ∈ Finset.range m then
        ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * k) else 1 := by ext i; simp [Finset.mem_range]
    rw [hite, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hs]
  rw [hp.unique hp2, prod_Icc_eq_prod_range]

/-- Commutative-ring generating-series coefficient identity:
`p(n) = [X^n] 1 / ∏_{j=1}^n (1 - X^j)`. -/
theorem card_partition_eq_coeff_invOfUnit_prod (R : Type*) [CommRing R] (n : ℕ) :
    (Fintype.card n.Partition : R) = PowerSeries.coeff n
      (PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1) := by
  rw [← atMostPartsSeries_eq_invOfUnit_prod, coeff_atMostPartsSeries,
    card_atMostParts_eq_card_partition_of_le le_rfl]

/-- Generating-series coefficient identity via `partitionSeries`:
`[X^n] partitionSeries R` matches `1 / ∏_{j=1}^n (1 - X^j)`. -/
theorem coeff_partitionSeries_eq_coeff_invOfUnit_prod (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (partitionSeries R) = PowerSeries.coeff n
      (PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1) := by
  rw [coeff_partitionSeries, card_partition_eq_coeff_invOfUnit_prod]

/-- Field generating-series coefficient identity:
`p(n) = [X^n] (∏_{j=1}^n (1 - X^j))⁻¹`. -/
theorem card_partition_eq_coeff_prod_inv (K : Type*) [Field K] (n : ℕ) :
    (Fintype.card n.Partition : K) =
      PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : K⟦X⟧) ^ j))⁻¹ := by
  rw [← atMostPartsSeries_eq_prod_inv, coeff_atMostPartsSeries,
    card_atMostParts_eq_card_partition_of_le le_rfl]

/-- Algebraic geometric-series form:
`p(n)` equals `[X^n]` of the expanded geometric product. -/
theorem card_partition_eq_coeff_prod_expand (R : Type*) [CommRing R] (n : ℕ) :
    (Fintype.card n.Partition : R) = PowerSeries.coeff n
      (∏ j ∈ Finset.range n,
        PowerSeries.expand (j + 1) (Nat.succ_ne_zero j) (PowerSeries.mk 1 : R⟦X⟧)) := by
  rw [← atMostPartsSeries_eq_prod_expand, coeff_atMostPartsSeries,
    card_atMostParts_eq_card_partition_of_le le_rfl]

/-- Topological geometric-series form:
`p(n) = [X^n] ∏_{j=1}^n ∑_{k=0}^∞ X^{j k}`. -/
theorem card_partition_eq_coeff_prod_tsum (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] (n : ℕ) :
    (Fintype.card n.Partition : R) =
      PowerSeries.coeff n (∏ j ∈ Finset.Icc 1 n, ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (j * k)) := by
  rw [← atMostPartsSeries_eq_prod_tsum, coeff_atMostPartsSeries,
    card_atMostParts_eq_card_partition_of_le le_rfl]

/-- Multiple-sum multiplicity count:
`p(n)` counts `k : Fin n → ℕ` with `∑ j, (j + 1) * k j = n`. -/
theorem card_partition_eq_natCard_sum (n : ℕ) :
    Fintype.card n.Partition = Nat.card {k : Fin n → ℕ // ∑ j : Fin n, (j.1 + 1) * k j = n} := by
  rw [← card_atMostParts_eq_card_partition_of_le le_rfl, ← natCard_weight_eq_card_atMostParts n n]
  refine Nat.card_congr (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun e ↦ ?_)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; simp [smul_eq_mul, mul_comm]

/-- Generating series relation `exactPartsSeries R m = X ^ m * atMostPartsSeries R m`. -/
theorem exactPartsSeries_eq_X_pow_mul_atMostPartsSeries (R : Type*) [Semiring R] (m : ℕ) :
    exactPartsSeries R m = (PowerSeries.X : R⟦X⟧) ^ m * atMostPartsSeries R m := by
  ext n; rw [coeff_exactPartsSeries, PowerSeries.coeff_X_pow_mul']
  split_ifs with hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_tsub_cancel_left, coeff_atMostPartsSeries, add_comm,
      card_exactParts_add_eq_card_atMostParts]
  · rw [card_exactParts_eq_zero_of_lt (not_le.mp hmn), Nat.cast_zero]

/-- Generating-series identity in `R⟦X⟧`:
`exactPartsSeries R m = X ^ m * invOfUnit (∏_{j=1}^m (1 - X^j)) 1`. -/
theorem exactPartsSeries_eq_X_pow_mul_invOfUnit_prod (R : Type*) [CommRing R] (m : ℕ) :
    exactPartsSeries R m = (PowerSeries.X : R⟦X⟧) ^ m *
      PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 := by
  rw [exactPartsSeries_eq_X_pow_mul_atMostPartsSeries, atMostPartsSeries_eq_invOfUnit_prod]

/-- Coefficient identity for `P(n, m)`:
`P(n, m) = [X^n] (X^m / ∏_{j=1}^m (1 - X^j))`. -/
theorem card_exactParts_eq_coeff_invOfUnit_prod (R : Type*) [CommRing R] (n m : ℕ) :
    (#(exactParts n m) : R) = PowerSeries.coeff n ((PowerSeries.X : R⟦X⟧) ^ m *
      PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1) := by
  rw [← exactPartsSeries_eq_X_pow_mul_invOfUnit_prod, coeff_exactPartsSeries]

/-- Field generating-series identity in `K⟦X⟧`:
`exactPartsSeries K m = X ^ m * (∏_{j=1}^m (1 - X^j))⁻¹`. -/
theorem exactPartsSeries_eq_X_pow_mul_prod_inv (K : Type*) [Field K] (m : ℕ) :
    exactPartsSeries K m = (PowerSeries.X : K⟦X⟧) ^ m *
      (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : K⟦X⟧) ^ j))⁻¹ := by
  rw [exactPartsSeries_eq_X_pow_mul_atMostPartsSeries, atMostPartsSeries_eq_prod_inv]

/-- Field coefficient identity for `P(n, m)`:
`P(n, m) = [X^n] (X^m * (∏_{j=1}^m (1 - X^j))⁻¹)`. -/
theorem card_exactParts_eq_coeff_prod_inv (K : Type*) [Field K] (n m : ℕ) :
    (#(exactParts n m) : K) = PowerSeries.coeff n ((PowerSeries.X : K⟦X⟧) ^ m *
      (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : K⟦X⟧) ^ j))⁻¹) := by
  rw [← exactPartsSeries_eq_X_pow_mul_prod_inv, coeff_exactPartsSeries]

/-- Algebraic geometric-series identity for `exactPartsSeries R m` via `PowerSeries.expand`. -/
theorem exactPartsSeries_eq_X_pow_mul_prod_expand (R : Type*) [CommRing R] (m : ℕ) :
    exactPartsSeries R m = (PowerSeries.X : R⟦X⟧) ^ m * ∏ j ∈ Finset.range m,
      PowerSeries.expand (j + 1) (Nat.succ_ne_zero j) (PowerSeries.mk 1 : R⟦X⟧) := by
  rw [exactPartsSeries_eq_X_pow_mul_atMostPartsSeries, atMostPartsSeries_eq_prod_expand]

/-- Topological geometric-series identity:
`exactPartsSeries R m = X^m * ∏_{j=1}^m ∑' k, X^{j k}`. -/
theorem exactPartsSeries_eq_X_pow_mul_prod_tsum (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] (m : ℕ) :
    exactPartsSeries R m = (PowerSeries.X : R⟦X⟧) ^ m *
      ∏ j ∈ Finset.Icc 1 m, ∑' k : ℕ, (PowerSeries.X : R⟦X⟧) ^ (j * k) := by
  rw [exactPartsSeries_eq_X_pow_mul_atMostPartsSeries, atMostPartsSeries_eq_prod_tsum]

/-- Shifted multiplicity count for `P(n, m)`:
`P(n, m)` counts `k : Fin m → ℕ` with `m + ∑ (j+1) * k j = n`. -/
theorem card_exactParts_eq_natCard_sum (n m : ℕ) :
    #(exactParts n m) = Nat.card {k : Fin m → ℕ // m + ∑ j : Fin m, (j.1 + 1) * k j = n} := by
  by_cases hmn : m ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_comm m r, card_exactParts_add_eq_card_atMostParts, ← natCard_weight_eq_card_atMostParts]
    refine Nat.card_congr (Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun e ↦ ?_)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp [smul_eq_mul, mul_comm, add_comm r m]
  · rw [card_exactParts_eq_zero_of_lt (not_le.mp hmn)]; symm; rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun k ↦ ?_⟩
    have hge : m ≤ m + ∑ j : Fin m, (j.1 + 1) * k.1 j := Nat.le_add_right _ _
    have hk := k.2; omega

/-! ### Recurrence Relation (Theorem 1.3) -/

private lemma prod_Icc_sub_mul_one_sub {R : Type*} [CommRing R] (k m : ℕ) (hkm : k ≤ m) :
    (∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
        (∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) =
      ∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j) := by
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) m) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 k ∪ Finset.Icc (k + 1) m = Finset.Icc 1 m := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← Finset.prod_union hdisj, hunion]

private lemma invOfUnit_prod_Icc_eq_prod_mul {R : Type*} [CommRing R] (k m : ℕ) (hkm : k ≤ m) :
    PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 =
      (∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
        PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 := by
  refine invOfUnit_eq_of_mul_eq_one (constantCoeff_prod_Icc_one_sub_X_pow k) ?_
  calc (∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
          PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 *
          (∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ j))
      = ((∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) *
          (∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j))) *
          PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 := by
        ring
    _ = 1 := by
        rw [prod_Icc_sub_mul_one_sub k m hkm]
        exact PowerSeries.mul_invOfUnit _ 1
          (by rw [constantCoeff_prod_Icc_one_sub_X_pow, Units.val_one])

private lemma exactPartsSeries_int_eq_X_pow_mul_add_X_mul {m : ℕ} (hm : 1 ≤ m) :
    exactPartsSeries ℤ m = (PowerSeries.X : ℤ⟦X⟧) ^ m * exactPartsSeries ℤ m +
      PowerSeries.X * exactPartsSeries ℤ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + k - 1 = k by omega, exactPartsSeries_eq_X_pow_mul_invOfUnit_prod ℤ (1 + k),
    exactPartsSeries_eq_X_pow_mul_invOfUnit_prod ℤ k]
  have hinv := invOfUnit_prod_Icc_eq_prod_mul (R := ℤ) k (1 + k) (by omega)
  have hIcc : Finset.Icc (k + 1) (1 + k) = {1 + k} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [hIcc, Finset.prod_singleton] at hinv; rw [hinv]
  set invP := PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 (1 + k), (1 - (PowerSeries.X : ℤ⟦X⟧) ^ j)) 1
  calc (PowerSeries.X : ℤ⟦X⟧) ^ (1 + k) * invP
      = (PowerSeries.X : ℤ⟦X⟧) ^ (1 + k) * ((PowerSeries.X : ℤ⟦X⟧) ^ (1 + k) +
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (1 + k))) * invP := by ring
    _ = (PowerSeries.X : ℤ⟦X⟧) ^ (1 + k) * ((PowerSeries.X : ℤ⟦X⟧) ^ (1 + k) * invP) +
          PowerSeries.X * ((PowerSeries.X : ℤ⟦X⟧) ^ k *
            ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ (1 + k)) * invP)) := by rw [pow_add, pow_one]; ring

/-- Fundamental recurrence on `ℕ`:
`P(n, m) = P(n - m, m) + P(n - 1, m - 1)` for `1 ≤ n, m`. -/
theorem card_exactParts_eq_add {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    #(exactParts n m) = #(exactParts (n - m) m) + #(exactParts (n - 1) (m - 1)) := by
  have hcoeff := congrArg (PowerSeries.coeff n) (exactPartsSeries_int_eq_X_pow_mul_add_X_mul hm)
  rw [coeff_exactPartsSeries, map_add, PowerSeries.coeff_X_pow_mul',
    show (PowerSeries.X : ℤ⟦X⟧) = PowerSeries.X ^ 1 by simp,
    PowerSeries.coeff_X_pow_mul', coeff_exactPartsSeries, coeff_exactPartsSeries] at hcoeff
  have h1 : (if m ≤ n then (#(exactParts (n - m) m) : ℤ) else 0) =
      (#(exactParts (n - m) m) : ℤ) := by
    split_ifs with hmn
    · rfl
    · have hnm : n - m = 0 := Nat.sub_eq_zero_of_le (not_le.mp hmn).le
      rw [hnm, card_exactParts_zero_left]; simp [show m ≠ 0 by omega]
  have h2 : (if 1 ≤ n then (#(exactParts (n - 1) (m - 1)) : ℤ) else 0) =
      (#(exactParts (n - 1) (m - 1)) : ℤ) := by simp [hn]
  rw [h1, h2] at hcoeff; exact_mod_cast hcoeff

/-- Shifted `ℕ` recurrence:
`P(n + m, m) = P(n, m) + P(n + m - 1, m - 1)`. -/
theorem card_exactParts_add_eq (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    #(exactParts (n + m) m) = #(exactParts n m) + #(exactParts (n + m - 1) (m - 1)) := by
  have h := card_exactParts_eq_add (n := n + m) (by omega) hm
  rwa [Nat.add_sub_cancel] at h

/-- Zero-extended `ℤ` recurrence:
`P(n, m) = P(n - m, m) + P(n - 1, m - 1)` for all `n, m : ℤ`. -/
theorem exactPartsInt_eq_add (n m : ℤ) :
    exactPartsInt n m = exactPartsInt (n - m) m + exactPartsInt (n - 1) (m - 1) := by
  by_cases hm0 : m < 0
  · simp [hm0, show m - 1 < 0 by omega]
  · have hm_ge : 0 ≤ m := not_lt.mp hm0
    by_cases hn0 : n < 0
    · simp [hn0, show n - m < 0 by omega, show n - 1 < 0 by omega]
    · have hn_ge : 0 ≤ n := not_lt.mp hn0
      rcases eq_or_lt_of_le hm_ge with rfl | hm_pos
      · simp only [exactPartsInt_of_neg_right (by omega : (0 : ℤ) - 1 < 0), add_zero, sub_zero]
      · rcases eq_or_lt_of_le hn_ge with rfl | hn_pos
        · rw [exactPartsInt_of_neg_left (by omega : (0 : ℤ) - m < 0),
            exactPartsInt_of_neg_left (by omega : (0 : ℤ) - 1 < 0),
            exactPartsInt_of_nonneg le_rfl hm_ge]; simp [show m.toNat ≠ 0 by omega]
        · rw [exactPartsInt_of_nonneg hn_ge hm_ge,
            exactPartsInt_of_nonneg (by omega : 0 ≤ n - 1) (by omega : 0 ≤ m - 1),
            show (n - 1).toNat = n.toNat - 1 by omega,
            show (m - 1).toNat = m.toNat - 1 by omega,
            card_exactParts_eq_add (by omega : 1 ≤ n.toNat) (by omega : 1 ≤ m.toNat)]
          by_cases hmn : m ≤ n
          · rw [exactPartsInt_of_nonneg (by omega) hm_ge,
              show (n - m).toNat = n.toNat - m.toNat by omega]
          · rw [exactPartsInt_of_neg_left (by omega : n - m < 0),
              show n.toNat - m.toNat = 0 by omega, card_exactParts_zero_left, ite_eq_right]
            intro h; omega

/-- Generating-series recurrence: for `1 ≤ m`,
`exactPartsSeries R m = X ^ m * exactPartsSeries R m + X * exactPartsSeries R (m - 1)`. -/
theorem exactPartsSeries_eq_X_pow_mul_add_X_mul (R : Type*) [Semiring R] {m : ℕ} (hm : 1 ≤ m) :
    exactPartsSeries R m = (PowerSeries.X : R⟦X⟧) ^ m * exactPartsSeries R m +
      PowerSeries.X * exactPartsSeries R (m - 1) := by
  ext n; rw [coeff_exactPartsSeries, map_add, PowerSeries.coeff_X_pow_mul',
    show (PowerSeries.X : R⟦X⟧) = PowerSeries.X ^ 1 by simp,
    PowerSeries.coeff_X_pow_mul', coeff_exactPartsSeries, coeff_exactPartsSeries]
  rcases n with _ | n
  · simp [show m ≠ 0 by omega]
  · simp only [Nat.le_add_left, ↓reduceIte, Nat.succ_sub_one]
    have hrec := card_exactParts_eq_add (n := n + 1) (m := m) (by omega) hm
    rw [Nat.add_sub_cancel] at hrec
    split_ifs with hmn
    · rw [hrec, Nat.cast_add]
    · have hnm : n + 1 - m = 0 := Nat.sub_eq_zero_of_le (not_le.mp hmn).le
      rw [hnm, card_exactParts_zero_left] at hrec
      rw [ite_eq_right (fun h ↦ absurd h (by omega)), zero_add] at hrec; rw [hrec, zero_add]

/-! ### Telescoping Identity and At-Most-$m$-Parts Theorem (Lemma 1.4 & Theorem 1.5) -/

/-- Telescoping polynomial identity over commutative rings:
`∑_{k=0}^m q^k ∏_{j=k+1}^m (1 - q^j) = 1`. -/
theorem sum_pow_mul_prod_one_sub_pow_eq_one {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), q ^ k * ∏ j ∈ Finset.Icc (k + 1) m, (1 - q ^ j) = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.Icc_eq_empty (by omega), Finset.prod_empty, mul_one]
    have hsplit : ∑ k ∈ Finset.range (m + 1),
          q ^ k * ∏ j ∈ Finset.Icc (k + 1) (m + 1), (1 - q ^ j) =
        (∑ k ∈ Finset.range (m + 1),
          q ^ k * ∏ j ∈ Finset.Icc (k + 1) m, (1 - q ^ j)) * (1 - q ^ (m + 1)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))),
        mul_assoc]
    rw [hsplit, ih, one_mul]; ring

/-- The number of partitions of `n` into at most `m` parts equals `∑_{k=0}^m P(n, k)`. -/
theorem card_atMostParts_eq_sum_card_exactParts (n m : ℕ) :
    #(atMostParts n m) = ∑ k ∈ Finset.range (m + 1), #(exactParts n k) := by
  have hmaps : ∀ p ∈ atMostParts n m, p.parts.card ∈ Finset.range (m + 1) :=
    fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_atMostParts.mp hp))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  congr 1; ext p; simp only [Finset.mem_filter, mem_atMostParts, mem_exactParts]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hkm, h⟩⟩

/-- Generating-series form of `card_atMostParts_eq_sum_card_exactParts`:
`∑_{k=0}^m exactPartsSeries R k = atMostPartsSeries R m`. -/
theorem sum_exactPartsSeries_eq_atMostPartsSeries (R : Type*) [Semiring R] (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), exactPartsSeries R k = atMostPartsSeries R m := by
  ext n; simp [card_atMostParts_eq_sum_card_exactParts]

/-- Generating-series form of the telescoping identity:
`∑_{k=0}^m exactPartsSeries R k = invOfUnit (∏_{j=1}^m (1 - X^j)) 1`. -/
theorem sum_exactPartsSeries_eq_invOfUnit_prod (R : Type*) [CommRing R] (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), exactPartsSeries R k = PowerSeries.invOfUnit
      (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 := by
  set invP := PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1
  calc ∑ k ∈ Finset.range (m + 1), exactPartsSeries R k
      = ∑ k ∈ Finset.range (m + 1), (PowerSeries.X : R⟦X⟧) ^ k * PowerSeries.invOfUnit
          (∏ j ∈ Finset.Icc 1 k, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) 1 :=
        Finset.sum_congr rfl fun k _ ↦ exactPartsSeries_eq_X_pow_mul_invOfUnit_prod R k
    _ = ∑ k ∈ Finset.range (m + 1), ((PowerSeries.X : R⟦X⟧) ^ k *
          ∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) * invP :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [invOfUnit_prod_Icc_eq_prod_mul k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
            mul_assoc]
    _ = (∑ k ∈ Finset.range (m + 1), (PowerSeries.X : R⟦X⟧) ^ k *
          ∏ j ∈ Finset.Icc (k + 1) m, (1 - (PowerSeries.X : R⟦X⟧) ^ j)) * invP :=
        (Finset.sum_mul _ _ _).symm
    _ = invP := by rw [sum_pow_mul_prod_one_sub_pow_eq_one, one_mul]

/-- Unconditional cumulative parts sum identity: `∑_{k=0}^m P(n, k) = P(n + m, m)`. -/
theorem sum_card_exactParts_eq_card_exactParts_add (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), #(exactParts n k) = #(exactParts (n + m) m) := by
  have hsum := congrArg (PowerSeries.coeff n) (sum_exactPartsSeries_eq_invOfUnit_prod ℤ m)
  rw [map_sum] at hsum; simp only [coeff_exactPartsSeries] at hsum
  have hadd := card_exactParts_eq_coeff_invOfUnit_prod ℤ (n + m) m
  rw [PowerSeries.coeff_X_pow_mul, ← hsum] at hadd; exact_mod_cast hadd.symm

/-- Unconditional at-most-`m`-parts identity: `P(n | at most m parts) = P(n + m, m)`. -/
theorem card_atMostParts_eq_card_exactParts_add (n m : ℕ) :
    #(atMostParts n m) = #(exactParts (n + m) m) := by
  rw [card_atMostParts_eq_sum_card_exactParts, sum_card_exactParts_eq_card_exactParts_add]

/-- Shifted cumulative parts sum identity for `m ≤ n`: `∑_{k=0}^m P(n - m, k) = P(n, m)`. -/
theorem sum_card_exactParts_sub_eq_card_exactParts {n m : ℕ} (hm : m ≤ n) :
    ∑ k ∈ Finset.range (m + 1), #(exactParts (n - m) k) = #(exactParts n m) := by
  rw [sum_card_exactParts_eq_card_exactParts_add, Nat.sub_add_cancel hm]

/-- Shifted at-most-`m`-parts identity for `m ≤ n`:
`P(n - m | at most m parts) = P(n, m)`. -/
theorem card_atMostParts_sub_eq_card_exactParts {n m : ℕ} (hm : m ≤ n) :
    #(atMostParts (n - m) m) = #(exactParts n m) := by
  rw [card_atMostParts_eq_card_exactParts_add, Nat.sub_add_cancel hm]

/-- Total partitions expressed via exact parts: for every `n : ℕ`, `P(n) = P(2n, n)`. -/
theorem card_partition_eq_card_exactParts_two_mul (n : ℕ) :
    Fintype.card n.Partition = #(exactParts (2 * n) n) := by
  rw [← card_atMostParts_eq_card_partition_of_le le_rfl,
    card_atMostParts_eq_card_exactParts_add, two_mul]

/-- When `n ≤ m`, `P(n) = P(n + m, m)`. -/
theorem card_partition_eq_card_exactParts_add_of_le {n m : ℕ} (hnm : n ≤ m) :
    Fintype.card n.Partition = #(exactParts (n + m) m) := by
  rw [← card_atMostParts_eq_card_partition_of_le hnm, card_atMostParts_eq_card_exactParts_add]

/-! ### Non-Vacuity and Concrete Witnesses -/

/-- Concrete witnesses checking `exactParts`, `exactMaxPart`, `atMostParts`,
`distinctExactParts`, `exactPartsInt`, and `partitionCountInt` on small parameters. -/
theorem card_exactParts_witnesses :
    #(exactParts 4 2) = 2 ∧ #(exactMaxPart 4 2) = 2 ∧ #(exactParts 5 2) = 2 ∧
    #(exactParts 6 3) = 3 ∧ #(atMostParts 4 2) = 3 ∧ #(exactParts 6 2) = 3 ∧
    #(exactParts 8 4) = 5 ∧ Fintype.card (Nat.Partition 4) = 5 ∧
    #(distinctExactParts 4 2) < #(exactParts 4 2) ∧
    exactPartsInt (-1) 2 = 0 ∧ partitionCountInt (-1) = 0 := by
  have h42 : #(exactParts 4 2) = 2 := by rw [card_exactParts_eq_add (by omega) (by omega)]; simp
  have hm42 : #(exactMaxPart 4 2) = 2 := by rw [← card_exactParts_eq_card_exactMaxPart, h42]
  have h32 : #(exactParts 3 2) = 1 := by rw [card_exactParts_eq_add (by omega) (by omega)]; simp
  have h52 : #(exactParts 5 2) = 2 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h32]; simp
  have h63 : #(exactParts 6 3) = 3 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h52]; simp
  have h62 : #(exactParts 6 2) = 3 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h42]; simp
  have ha42 : #(atMostParts 4 2) = 3 := by rw [card_atMostParts_eq_card_exactParts_add, h62]
  have h43 : #(exactParts 4 3) = 1 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h32]; simp
  have h73 : #(exactParts 7 3) = 4 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h43, h62]
  have h84 : #(exactParts 8 4) = 5 := by
    rw [card_exactParts_eq_add (by omega) (by omega), h73]; simp
  have hp4 : Fintype.card (Nat.Partition 4) = 5 := by
    rw [card_partition_eq_card_exactParts_two_mul, show 2 * 4 = 8 by rfl, h84]
  have hdist : #(distinctExactParts 4 2) < #(exactParts 4 2) := by
    refine Finset.card_lt_card ⟨fun p hp ↦ mem_exactParts.mpr (mem_distinctExactParts.mp hp).2, ?_⟩
    rw [Finset.not_subset]; let p22 : (4 : ℕ).Partition := ⟨{2, 2}, by decide, by decide⟩
    refine ⟨p22, mem_exactParts.mpr (by decide), ?_⟩
    rw [mem_distinctExactParts_iff_nodup]; simp [p22]
  refine ⟨h42, hm42, h52, h63, ha42, h62, h84, hp4, hdist, by simp, by simp⟩

end Papers.arxiv_2205_04988
