module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filip Gawron and Maciej Ulas,
"Signs behaviour of sums of weighted numbers of partitions", arXiv:2202.05221 (v1),
https://arxiv.org/abs/2202.05221v1. Original paper copyright (c) 2022 Filip Gawron and Maciej Ulas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# $A$-Partitions, Partition Polynomials, Bivariate Generating Series, and Alternating Sums

Core definitions, generating-function identities, finite-cutoff invariance properties, and
combinatorial bridges for the paper *"Signs behaviour of sums of weighted numbers of partitions"*
by Filip Gawron and Maciej Ulas (`arXiv:2202.05221v1`).

Given a subset $A \subseteq \mathbb{N}$ of allowed part sizes and $n \in \mathbb{N}$:
- `Papers.arxiv_2202_05221.restrictedSet A n` is the finite set of $A$-partitions of $n$, with
  cardinality $p_A(n) := \mathrm{partCount}\;A\;n$, bridged to
  `Combinatorics.weightedPartitionCountOn A (fun _ ↦ 1) n`.
- `Papers.arxiv_2202_05221.restrictedPartsSet A i n` is the finite set of $A$-partitions of $n$
  having exactly $i$ parts, with cardinality $c_A(i, n) := \mathrm{partLengthCount}\;A\;i\;n$.
- `Papers.arxiv_2202_05221.partPoly R A n` is the $n$-th $A$-partition polynomial
  $f_{A,n}(t) = \sum_{i=0}^n c_A(i, n)\,t^i \in R[t]$, and
  `Papers.arxiv_2202_05221.partBivariateSeries R A` is the bivariate generating series
  $F_A(t, x) = \sum_{n=0}^\infty f_{A,n}(t)\,x^n \in R[t]\llbracket x \rrbracket$.
- Formal and analytic Euler infinite-product identities for $\sum_{n=0}^\infty p_A(n)\,x^n$ (both
  in $R\llbracket X \rrbracket$ and on the complex unit disc $\lVert z \rVert < 1$) and for
  $F_A(t, x) = \prod_{a \in A} (1 - t x^a)^{-1}$ in $R[t]\llbracket x \rrbracket$, together with
  the finite-set reciprocal identity $F_S(t, x) \prod_{a \in S} (1 - t x^a) = 1$.
- `Papers.arxiv_2202_05221.partSignedMoment A k n` is the weighted alternating sum
  $S_{A,k}(n) = \sum_{i=0}^n (-1)^i i^k c_A(i, n) \in \mathbb{Z}$, with its evaluation bridge
  $S_{A,0}(n) = f_{A,n}(-1)$ and combinatorial interpretation as the difference between the counts
  of $A$-partitions of $n$ into an even and an odd number of parts.

## Main declarations

- $A$-partitions and counts: `Papers.arxiv_2202_05221.restrictedSet`,
  `Papers.arxiv_2202_05221.partCount`,
  `Papers.arxiv_2202_05221.partCount_eq_weightedPartitionCountOn`,
  `Papers.arxiv_2202_05221.restrictedSet_inter_Icc`,
  `Papers.arxiv_2202_05221.partCount_inter_Icc`.
- Part-length refined counts: `Papers.arxiv_2202_05221.restrictedPartsSet`,
  `Papers.arxiv_2202_05221.partLengthCount`,
  `Papers.arxiv_2202_05221.partLengthCount_eq_zero_of_gt`,
  `Papers.arxiv_2202_05221.sum_partLengthCount`,
  `Papers.arxiv_2202_05221.partLengthCount_inter_Icc`.
- $A$-partition polynomials and bivariate series: `Papers.arxiv_2202_05221.partPoly`,
  `Papers.arxiv_2202_05221.eval_one_partPoly`,
  `Papers.arxiv_2202_05221.partPoly_eq_sum_restrictedSet`,
  `Papers.arxiv_2202_05221.partPoly_inter_Icc`,
  `Papers.arxiv_2202_05221.partBivariateSeries`.
- Generating-function identities: `Papers.arxiv_2202_05221.hasProd_partCount_series`,
  `Papers.arxiv_2202_05221.partCount_series_eq_tprod`,
  `Papers.arxiv_2202_05221.real_partCount_series_eq_tprod`,
  `Papers.arxiv_2202_05221.hasSum_complex_partCount_eq_tprod`,
  `Papers.arxiv_2202_05221.tsum_complex_partCount_eq_tprod`,
  `Papers.arxiv_2202_05221.oneSubTXPowUnit`,
  `Papers.arxiv_2202_05221.partBivariateSeries_mul_prod_eq_one`,
  `Papers.arxiv_2202_05221.hasProd_partBivariateSeries`,
  `Papers.arxiv_2202_05221.partBivariateSeries_eq_tprod`,
  `Papers.arxiv_2202_05221.hasProd_real_partBivariateSeries`,
  `Papers.arxiv_2202_05221.real_partBivariateSeries_eq_tprod`.
- Alternating moment sums: `Papers.arxiv_2202_05221.partSignedMoment`,
  `Papers.arxiv_2202_05221.partSignedMoment_zero_left`,
  `Papers.arxiv_2202_05221.cast_partSignedMoment_zero_left`,
  `Papers.arxiv_2202_05221.partSignedMoment_inter_Icc`,
  `Papers.arxiv_2202_05221.partSignedMoment_zero_eq_even_sub_odd`.

## Source correspondence

- Section 1 (`\label{sec1}`, lines 71--106 of `main.tex`):
  - $A$-partitions and $p_A(n)$ (`Papers.arxiv_2202_05221.restrictedSet`,
    `Papers.arxiv_2202_05221.partCount`, `Papers.arxiv_2202_05221.partCount_zero`,
    `Papers.arxiv_2202_05221.partCount_empty`, `Papers.arxiv_2202_05221.partCount_pos_univ`,
    `Papers.arxiv_2202_05221.partCount_eq_weightedPartitionCountOn`).
  - Formal and analytic Euler products for
    $\sum_{n=0}^\infty p_A(n) x^n = \prod_{a \in A} (1 - x^a)^{-1}$
    (`Papers.arxiv_2202_05221.hasProd_partCount_series`,
    `Papers.arxiv_2202_05221.partCount_series_eq_tprod`,
    `Papers.arxiv_2202_05221.hasProd_real_partCount_series`,
    `Papers.arxiv_2202_05221.real_partCount_series_eq_tprod`,
    `Papers.arxiv_2202_05221.hasSum_complex_partCount_eq_tprod`,
    `Papers.arxiv_2202_05221.tsum_complex_partCount_eq_tprod`).
  - Bivariate generating function $F_A(t, x) = \prod_{a \in A} (1 - t x^a)^{-1}$ and $A$-partition
    polynomials $f_{A,n}(t) = \sum_{i=0}^n c_A(i, n) t^i$
    (`Papers.arxiv_2202_05221.restrictedPartsSet`, `Papers.arxiv_2202_05221.partLengthCount`,
    `Papers.arxiv_2202_05221.sum_partLengthCount`, `Papers.arxiv_2202_05221.partPoly`,
    `Papers.arxiv_2202_05221.eval_one_partPoly`,
    `Papers.arxiv_2202_05221.partPoly_eq_sum_restrictedSet`,
    `Papers.arxiv_2202_05221.partBivariateSeries`, `Papers.arxiv_2202_05221.oneSubTXPowUnit`,
    `Papers.arxiv_2202_05221.partBivariateSeries_mul_prod_eq_one`,
    `Papers.arxiv_2202_05221.hasProd_partBivariateSeries`,
    `Papers.arxiv_2202_05221.partBivariateSeries_eq_tprod`,
    `Papers.arxiv_2202_05221.hasProd_real_partBivariateSeries`,
    `Papers.arxiv_2202_05221.real_partBivariateSeries_eq_tprod`).
  - Weighted alternating sums $S_{A,k}(n) = \sum_{i=0}^n (-1)^i i^k c_A(i, n)$ and parity
    interpretation of $S_{A,0}(n)$ (`Papers.arxiv_2202_05221.partSignedMoment`,
    `Papers.arxiv_2202_05221.partSignedMoment_zero_left`,
    `Papers.arxiv_2202_05221.cast_partSignedMoment_zero_left`,
    `Papers.arxiv_2202_05221.partSignedMoment_zero_eq_even_sub_odd`).
- Section 3 (`\label{sec3}`, proof of `\label{alterthm}`, lines 356--365 of `main.tex`):
  - Finite-truncation invariance under $U(N) = A \cap [1, N]$ for $n \le N$:
    $f_{A,n}(t) = f_{U(N),n}(t)$ and $S_{A,k}(n) = S_{U(N),k}(n)$
    (`Papers.arxiv_2202_05221.restrictedSet_congr_Icc`,
    `Papers.arxiv_2202_05221.restrictedSet_inter_Icc`,
    `Papers.arxiv_2202_05221.partCount_congr_Icc`,
    `Papers.arxiv_2202_05221.partCount_inter_Icc`,
    `Papers.arxiv_2202_05221.restrictedPartsSet_congr_Icc`,
    `Papers.arxiv_2202_05221.restrictedPartsSet_inter_Icc`,
    `Papers.arxiv_2202_05221.partLengthCount_congr_Icc`,
    `Papers.arxiv_2202_05221.partLengthCount_inter_Icc`,
    `Papers.arxiv_2202_05221.partPoly_congr_Icc`,
    `Papers.arxiv_2202_05221.partPoly_inter_Icc`,
    `Papers.arxiv_2202_05221.partSignedMoment_congr_Icc`,
    `Papers.arxiv_2202_05221.partSignedMoment_inter_Icc`).
-/

@[expose] public section

open scoped Finset BigOperators PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2202_05221

/-! ### 1. $A$-partitions and $A$-partition counts $p_A(n)$ -/

/-- The finite set of $A$-partitions of $n$: partitions of $n$ whose parts all belong to $A$,
defined classically without requiring a `DecidablePred` instance on `A`. -/
noncomputable def restrictedSet (A : Set ℕ) (n : ℕ) : Finset n.Partition := by
  classical exact Nat.Partition.restricted n (· ∈ A)

/-- Explicit unfolding of `Nat.Partition.restrictedSet` in terms of `Nat.Partition.restricted`. -/
theorem restrictedSet_def (A : Set ℕ) (n : ℕ) :
    restrictedSet A n =
      @Nat.Partition.restricted n (· ∈ A) (Classical.decPred (· ∈ A)) := by
  ext p
  simp [restrictedSet, Nat.Partition.restricted]

/-- Membership in `restrictedSet A n` holds if and only if every part of `p` lies in `A`. -/
@[simp, grind =]
theorem mem_restrictedSet {A : Set ℕ} {n : ℕ} {p : n.Partition} :
    p ∈ restrictedSet A n ↔ ∀ a ∈ p.parts, a ∈ A := by
  simp [restrictedSet_def, Nat.Partition.restricted]

/-- When membership in `A` is decidable, `restrictedSet A n` agrees with
`Nat.Partition.restricted n (· ∈ A)`. -/
theorem restrictedSet_eq_restricted (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    restrictedSet A n = Nat.Partition.restricted n (· ∈ A) := by
  ext p
  simp [Nat.Partition.restricted]

/-- At `n = 0`, the unique empty partition belongs to `restrictedSet A 0` for every set `A`. -/
@[simp]
theorem restrictedSet_zero (A : Set ℕ) :
    restrictedSet A 0 = {default} := by
  ext p
  rw [Finset.mem_singleton, Subsingleton.elim p default]
  simp

/-- For `n + 1 ≥ 1`, there are no partitions of `n + 1` with parts in the empty set. -/
@[simp]
theorem restrictedSet_empty_succ (n : ℕ) :
    restrictedSet ∅ (n + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_restrictedSet] at hp
  have hne : p.parts ≠ 0 := by
    intro h0
    have hsum := p.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    exact Nat.succ_ne_zero n hsum.symm
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  exact hp a ha

/-- Congruence of `restrictedSet A n` on the interval `[1, n]`: since every part of a partition of
`n` lies in `[1, n]`, elements outside `[1, n]` (in particular `0`) do not affect
`restrictedSet`. -/
theorem restrictedSet_congr_Icc {A B : Set ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    restrictedSet A n = restrictedSet B n := by
  ext p
  simp only [mem_restrictedSet]
  exact forall₂_congr fun a ha ↦ h a (p.parts_pos ha) (p.le_of_mem_parts ha)

/-- Finite-cutoff invariance of `restrictedSet`: for `n ≤ N`, intersecting `A` with `[1, N]` leaves
`restrictedSet A n` unchanged. -/
theorem restrictedSet_inter_Icc {A : Set ℕ} {n N : ℕ} (hn : n ≤ N) :
    restrictedSet (A ∩ Set.Icc 1 N) n = restrictedSet A n :=
  restrictedSet_congr_Icc fun _ hm1 hmn ↦
    ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, hm1, hmn.trans hn⟩⟩

/-- The number $p_A(n)$ of $A$-partitions of $n$. -/
noncomputable def partCount (A : Set ℕ) (n : ℕ) : ℕ :=
  #(restrictedSet A n)

/-- Definitional unfolding of `Nat.Partition.partCount`. -/
theorem partCount_def (A : Set ℕ) (n : ℕ) :
    partCount A n = #(restrictedSet A n) :=
  rfl

/-- Standard base convention $p_A(0) = 1$ for every set $A \subseteq \mathbb{N}$. -/
@[simp, grind =]
theorem partCount_zero (A : Set ℕ) :
    partCount A 0 = 1 := by
  rw [partCount_def, restrictedSet_zero, Finset.card_singleton]

/-- For the empty part set `∅`, $p_\emptyset(n)$ equals `1` if `n = 0` and `0` otherwise. -/
theorem partCount_empty (n : ℕ) :
    partCount ∅ n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ k => simp [partCount_def]

/-- For the set of all positive integers $\mathbb{N}_+$, $p_{\mathbb{N}_+}(n)$ equals the ordinary
Euler partition number `Fintype.card n.Partition`. -/
theorem partCount_pos_univ (n : ℕ) :
    partCount {a : ℕ | 0 < a} n = Fintype.card n.Partition := by
  have huniv : restrictedSet {a : ℕ | 0 < a} n = Finset.univ := by
    ext p
    simp only [mem_restrictedSet, Set.mem_ofPred_eq, Finset.mem_univ, iff_true]
    exact fun a ha ↦ p.parts_pos ha
  rw [partCount_def, huniv, Finset.card_univ]

/-- Congruence of `partCount A n` when `A` and `B` agree on `[1, n]`. -/
theorem partCount_congr_Icc {A B : Set ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    partCount A n = partCount B n := by
  rw [partCount_def, partCount_def, restrictedSet_congr_Icc h]

/-- Finite-cutoff invariance of $p_A(n)$: for `n ≤ N`, $p_{A \cap [1, N]}(n) = p_A(n)$. -/
theorem partCount_inter_Icc {A : Set ℕ} {n N : ℕ} (hn : n ≤ N) :
    partCount (A ∩ Set.Icc 1 N) n = partCount A n := by
  rw [partCount_def, partCount_def, restrictedSet_inter_Icc hn]

/-- Bridge between $p_A(n)$ (`Nat.Partition.partCount`) and subset-restricted sequence-weighted
partition counts (`Combinatorics.weightedPartitionCountOn`) at unit multiplicity. -/
theorem partCount_eq_weightedPartitionCountOn (A : Set ℕ) (n : ℕ) :
    partCount A n = Combinatorics.weightedPartitionCountOn A (fun _ ↦ 1) n := by
  classical
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (· ∈ A)
  have h2 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (A.indicator (fun _ ↦ 1))
  have hterm :
      (fun i : ℕ ↦ if i + 1 ∈ A then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) else 1) =
        fun i : ℕ ↦
          (((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero)⁻¹ ^
            (A.indicator (fun _ ↦ 1) (i + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    ext1 i
    by_cases hi : i + 1 ∈ A
    · rw [ite_eq_left hi, Set.indicator_of_mem hi, pow_one]
      have hmul :
          (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)) *
            ((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]
        simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      calc (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j))
          = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)) *
              (((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
                (((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (i + 1) i.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · rw [ite_eq_right hi, Set.indicator_of_notMem hi, pow_zero, Units.val_one]
  rw [hterm] at h1
  have heq := congrArg (PowerSeries.coeff n) (h1.unique h2)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_weightedPartitionSeries,
    ← restrictedSet_eq_restricted A n, ← partCount_def,
    ← Combinatorics.weightedPartitionCountOn_def] at heq
  exact Nat.cast_injective (R := ℤ) heq

/-! ### 2. Part-length refined $A$-partition counts $c_A(i, n)$ -/

/-- The finite set of $A$-partitions of $n$ having exactly $i$ parts. -/
noncomputable def restrictedPartsSet (A : Set ℕ) (i n : ℕ) : Finset n.Partition :=
  (restrictedSet A n).filter (fun p ↦ p.parts.card = i)

/-- Definitional unfolding of `Nat.Partition.restrictedPartsSet`. -/
theorem restrictedPartsSet_def (A : Set ℕ) (i n : ℕ) :
    restrictedPartsSet A i n = (restrictedSet A n).filter (fun p ↦ p.parts.card = i) :=
  rfl

/-- Membership in `restrictedPartsSet A i n` holds iff all parts lie in `A` and there are `i`
parts. -/
@[simp, grind =]
theorem mem_restrictedPartsSet {A : Set ℕ} {i n : ℕ} {p : n.Partition} :
    p ∈ restrictedPartsSet A i n ↔ (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.card = i := by
  simp [restrictedPartsSet_def]

/-- Congruence of `restrictedPartsSet A i n` when `A` and `B` agree on `[1, n]`. -/
theorem restrictedPartsSet_congr_Icc {A B : Set ℕ} {i n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    restrictedPartsSet A i n = restrictedPartsSet B i n := by
  rw [restrictedPartsSet_def, restrictedPartsSet_def, restrictedSet_congr_Icc h]

/-- Finite-cutoff invariance of `restrictedPartsSet`: for `n ≤ N`, intersecting `A` with `[1, N]`
leaves `restrictedPartsSet A i n` unchanged. -/
theorem restrictedPartsSet_inter_Icc {A : Set ℕ} {i n N : ℕ} (hn : n ≤ N) :
    restrictedPartsSet (A ∩ Set.Icc 1 N) i n = restrictedPartsSet A i n := by
  rw [restrictedPartsSet_def, restrictedPartsSet_def, restrictedSet_inter_Icc hn]

/-- The number $c_A(i, n)$ of $A$-partitions of $n$ with exactly $i$ parts. -/
noncomputable def partLengthCount (A : Set ℕ) (i n : ℕ) : ℕ :=
  #(restrictedPartsSet A i n)

/-- Definitional unfolding of `Nat.Partition.partLengthCount`. -/
theorem partLengthCount_def (A : Set ℕ) (i n : ℕ) :
    partLengthCount A i n = #(restrictedPartsSet A i n) :=
  rfl

/-- At `(i, n) = (0, 0)`, the unique empty partition gives $c_A(0, 0) = 1$. -/
@[simp, grind =]
theorem partLengthCount_zero_zero (A : Set ℕ) :
    partLengthCount A 0 0 = 1 := by
  have heq : restrictedPartsSet A 0 0 = {default} := by
    ext p
    rw [Finset.mem_singleton, Subsingleton.elim p default]
    simp
  rw [partLengthCount_def, heq, Finset.card_singleton]

/-- Every partition of $n$ has at most $n$ parts, so $c_A(i, n) = 0$ whenever $n < i$. -/
theorem partLengthCount_eq_zero_of_gt {A : Set ℕ} {i n : ℕ} (h : n < i) :
    partLengthCount A i n = 0 := by
  rw [partLengthCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_restrictedPartsSet] at hp
  have hle := p.card_parts_le
  omega

/-- With $0$ parts, $c_A(0, n)$ equals `1` if `n = 0` and `0` otherwise. -/
theorem partLengthCount_zero_left (A : Set ℕ) (n : ℕ) :
    partLengthCount A 0 n = if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, partLengthCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_restrictedPartsSet, Multiset.card_eq_zero] at hp
    have hsum := p.parts_sum
    rw [hp.2, Multiset.sum_zero] at hsum
    exact hn hsum.symm

/-- Summing $c_A(i, n)$ over $0 \le i \le n$ recovers the total $A$-partition count $p_A(n)$. -/
theorem sum_partLengthCount (A : Set ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), partLengthCount A i n = partCount A n := by
  rw [partCount_def]
  symm
  refine Finset.card_eq_sum_card_fiberwise fun p _ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  exact Nat.lt_succ_of_le p.card_parts_le

/-- Congruence of $c_A(i, n)$ when `A` and `B` agree on `[1, n]`. -/
theorem partLengthCount_congr_Icc {A B : Set ℕ} {i n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    partLengthCount A i n = partLengthCount B i n := by
  rw [partLengthCount_def, partLengthCount_def, restrictedPartsSet_congr_Icc h]

/-- Finite-cutoff invariance of $c_A(i, n)$: for `n ≤ N`, $c_{A \cap [1, N]}(i, n) = c_A(i, n)$. -/
theorem partLengthCount_inter_Icc {A : Set ℕ} {i n N : ℕ} (hn : n ≤ N) :
    partLengthCount (A ∩ Set.Icc 1 N) i n = partLengthCount A i n := by
  rw [partLengthCount_def, partLengthCount_def, restrictedPartsSet_inter_Icc hn]

/-! ### 3. $A$-partition polynomials $f_{A,n}(t)$ and bivariate generating series $F_A(t, x)$ -/

/-- The $n$-th $A$-partition polynomial $f_{A,n}(t) = \sum_{i=0}^n c_A(i, n)\,t^i \in R[t]$. -/
noncomputable def partPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (partLengthCount A i n : R)

/-- Definitional unfolding of `Nat.Partition.partPoly`. -/
theorem partPoly_def (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    partPoly R A n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i (partLengthCount A i n : R) :=
  rfl

/-- For every degree $i \in \mathbb{N}$, the $i$-th coefficient of `partPoly R A n` is
`(partLengthCount A i n : R)`. -/
@[simp, grind =]
theorem coeff_partPoly (R : Type*) [Semiring R] (A : Set ℕ) (n i : ℕ) :
    (partPoly R A n).coeff i = (partLengthCount A i n : R) := by
  rw [partPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : i < n + 1
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) i (fun j ↦ (partLengthCount A j n : R)),
      ite_eq_left (Finset.mem_range.mpr hi)]
  · rw [Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by rw [Finset.mem_range] at hj; omega),
      partLengthCount_eq_zero_of_gt (by omega), Nat.cast_zero]

/-- At `n = 0`, the $0$-th $A$-partition polynomial is $f_{A,0}(t) = 1$. -/
@[simp]
theorem partPoly_zero (R : Type*) [Semiring R] (A : Set ℕ) :
    partPoly R A 0 = 1 := by
  ext i
  rw [coeff_partPoly]
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [partLengthCount_eq_zero_of_gt (Nat.pos_of_ne_zero hi), Nat.cast_zero,
      Polynomial.coeff_one, ite_eq_right hi]

/-- Base change of `partPoly` along any semiring homomorphism `f : R →+* S`. -/
@[simp]
theorem map_partPoly {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (A : Set ℕ) (n : ℕ) :
    (partPoly R A n).map f = partPoly S A n := by
  ext i
  simp

/-- Evaluating $f_{A,n}(t)$ at $t = 1$ recovers $p_A(n)$: $f_{A,n}(1) = p_A(n)$. -/
@[simp]
theorem eval_one_partPoly (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (partPoly R A n).eval 1 = (partCount A n : R) := by
  rw [partPoly_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial, one_pow, mul_one]
  rw [← Nat.cast_sum, sum_partLengthCount]

/-- The degree `natDegree` of $f_{A,n}(t)$ is at most $n$. -/
theorem natDegree_partPoly_le (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    (partPoly R A n).natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
    rw [coeff_partPoly, partLengthCount_eq_zero_of_gt hi, Nat.cast_zero]

/-- Partition-sum representation of $f_{A,n}(t)$: summing $t^{\lvert \lambda \rvert}$ over all
$A$-partitions $\lambda \in \mathrm{restrictedSet}\;A\;n$ yields `partPoly R A n`. -/
theorem partPoly_eq_sum_restrictedSet (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    partPoly R A n = ∑ p ∈ restrictedSet A n, (Polynomial.X : Polynomial R) ^ p.parts.card := by
  ext i
  rw [coeff_partPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, partLengthCount_def, restrictedPartsSet_def]
  congr 2
  ext p
  simp [eq_comm]

/-- Congruence of `partPoly R A n` when `A` and `B` agree on `[1, n]`. -/
theorem partPoly_congr_Icc {R : Type*} [Semiring R] {A B : Set ℕ} {n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    partPoly R A n = partPoly R B n := by
  ext i
  rw [coeff_partPoly, coeff_partPoly, partLengthCount_congr_Icc h]

/-- Finite-cutoff identity $f_{A \cap [1, N], n}(t) = f_{A, n}(t)$ for all $n \le N$. -/
theorem partPoly_inter_Icc {R : Type*} [Semiring R] {A : Set ℕ} {n N : ℕ} (hn : n ≤ N) :
    partPoly R (A ∩ Set.Icc 1 N) n = partPoly R A n :=
  partPoly_congr_Icc fun _ hm1 hmn ↦
    ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, hm1, hmn.trans hn⟩⟩

/-- The formal bivariate generating series
$F_A(t, x) = \sum_{n=0}^\infty f_{A,n}(t)\,x^n \in (R[t])\llbracket x \rrbracket$. -/
noncomputable def partBivariateSeries (R : Type*) [Semiring R] (A : Set ℕ) :
    PowerSeries (Polynomial R) :=
  PowerSeries.mk (partPoly R A)

/-- Definitional unfolding of `Nat.Partition.partBivariateSeries`. -/
theorem partBivariateSeries_def (R : Type*) [Semiring R] (A : Set ℕ) :
    partBivariateSeries R A = PowerSeries.mk (partPoly R A) :=
  rfl

/-- The $n$-th $x$-coefficient of `partBivariateSeries R A` is `partPoly R A n`. -/
@[simp, grind =]
theorem coeff_partBivariateSeries (R : Type*) [Semiring R] (A : Set ℕ) (n : ℕ) :
    PowerSeries.coeff n (partBivariateSeries R A) = partPoly R A n :=
  PowerSeries.coeff_mk n (partPoly R A)

/-- The constant coefficient $F_A(t, 0) = f_{A,0}(t)$ of `partBivariateSeries R A` equals `1`. -/
@[simp]
theorem constantCoeff_partBivariateSeries (R : Type*) [Semiring R] (A : Set ℕ) :
    PowerSeries.constantCoeff (partBivariateSeries R A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_partBivariateSeries, partPoly_zero]

/-! ### 4. Section 1 generating function identities -/

/-- **Formal Euler infinite product (`HasProd`)** for $\sum_{n=0}^\infty p_A(n) X^n$ in `R⟦X⟧`
(`PowerSeries.WithPiTopology`) for $A \subseteq \mathbb{N}_+$. -/
theorem hasProd_partCount_series {R : Type*} [CommRing R] [TopologicalSpace R]
    {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    HasProd
      (fun a : A ↦ (((PowerSeries.oneSubXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (partCount A n : R)) := by
  have hprod := PowerSeries.hasProd_weightedPartitionSeries (R := R) (A.indicator (fun _ ↦ 1))
  have hser : PowerSeries.weightedPartitionSeries R (A.indicator (fun _ ↦ 1)) =
      PowerSeries.mk fun n ↦ (partCount A n : R) := by
    ext n
    rw [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_mk,
      ← Combinatorics.weightedPartitionCountOn_def, partCount_eq_weightedPartitionCountOn]
  rw [hser] at hprod
  let idx : A → ℕ := fun a ↦ a.1 - 1
  have hidx : Function.Injective idx := fun a b hab ↦ by
    have ha := hA a.1 a.2
    have hb := hA b.1 b.2
    exact Subtype.ext (by dsimp only [idx] at hab; omega)
  have hmul : ∀ m : ℕ, m ∉ Set.range idx →
      (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^
        (A.indicator (fun _ ↦ 1) (m + 1)) : R⟦X⟧ˣ) : R⟦X⟧) = 1 := fun m hm ↦ by
    have hmA : m + 1 ∉ A := fun hmem ↦ hm ⟨⟨m + 1, hmem⟩, by simp [idx]⟩
    rw [Set.indicator_of_notMem hmA, pow_zero, Units.val_one]
  rw [← hidx.hasProd_iff hmul] at hprod
  refine hprod.congr_fun fun a ↦ ?_
  dsimp only [Function.comp_apply, idx]
  have ha1 : a.1 - 1 + 1 = a.1 := Nat.sub_add_cancel (hA a.1 a.2)
  have hmem : a.1 - 1 + 1 ∈ A := ha1.symm ▸ a.2
  rw [Set.indicator_of_mem hmem, pow_one]
  have hu : PowerSeries.oneSubXPowUnit R (a.1 - 1 + 1) (a.1 - 1).succ_ne_zero =
      PowerSeries.oneSubXPowUnit R a.1 (hA a.1 a.2).ne' := by
    ext1
    simp [ha1]
  rw [hu]

/-- **Formal Euler infinite product (`tprod`)** for $\sum_{n=0}^\infty p_A(n) X^n$ over any
Hausdorff topological commutative ring `R` and $A \subseteq \mathbb{N}_+$. -/
theorem partCount_series_eq_tprod {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    (PowerSeries.mk fun n ↦ (partCount A n : R)) =
      ∏' a : A, (((PowerSeries.oneSubXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_partCount_series hA).tprod_eq.symm

/-- Real formal power-series specialization (`HasProd`) of the Euler product for $p_A(n)$ in
`ℝ⟦X⟧`. -/
theorem hasProd_real_partCount_series {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    HasProd
      (fun a : A ↦ (((PowerSeries.oneSubXPowUnit ℝ a.1 (hA a.1 a.2).ne')⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧))
      (PowerSeries.mk fun n ↦ (partCount A n : ℝ)) :=
  hasProd_partCount_series hA

/-- Real formal power-series specialization (`tprod`) of the Euler product for $p_A(n)$ in
`ℝ⟦X⟧`. -/
theorem real_partCount_series_eq_tprod {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    (PowerSeries.mk fun n ↦ (partCount A n : ℝ)) =
      ∏' a : A, (((PowerSeries.oneSubXPowUnit ℝ a.1 (hA a.1 a.2).ne')⁻¹ : ℝ⟦X⟧ˣ) : ℝ⟦X⟧) :=
  partCount_series_eq_tprod hA

/-- **Complex analytic Euler infinite product (`tsum` form)** on the open unit disc
$\{z \in \mathbb{C} \mid \lVert z \rVert < 1\}$ for $A \subseteq \mathbb{N}_+$:
$\sum_{n=0}^\infty p_A(n) z^n = \prod_{a \in A} (1 - z^a)^{-1}$. -/
theorem tsum_complex_partCount_eq_tprod {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, (partCount A n : ℂ) * z ^ n) = ∏' a : A, (1 - z ^ (a : ℕ))⁻¹ := by
  have h := Combinatorics.tsum_complex_weightedPartitionCountOn_eq_tprod
    (fun k hk ↦ hA k hk) Combinatorics.hasPolyWeightGrowth_const_one hz
  simpa only [← partCount_eq_weightedPartitionCountOn, pow_one] using h

/-- **Complex analytic Euler infinite product (`HasSum` form)** on the open unit disc
$\{z \in \mathbb{C} \mid \lVert z \rVert < 1\}$ for $A \subseteq \mathbb{N}_+$. -/
theorem hasSum_complex_partCount_eq_tprod {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a)
    {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (partCount A n : ℂ) * z ^ n) (∏' a : A, (1 - z ^ (a : ℕ))⁻¹) := by
  rw [← tsum_complex_partCount_eq_tprod hA hz]
  have hsum := Combinatorics.summable_complex_weightedPartitionCount_mul_pow
    (Combinatorics.hasPolyWeightGrowth_indicator A Combinatorics.hasPolyWeightGrowth_const_one) hz
  exact (hsum.congr fun n ↦ by
    rw [← Combinatorics.weightedPartitionCountOn_def, ← partCount_eq_weightedPartitionCountOn]
  ).hasSum

/-- The principal unit $1 - t X^a \in (R[t])\llbracket X \rrbracket^\times$ for $a \neq 0$, with
explicit inverse $\mathrm{expand}_a(\sum_{k \ge 0} t^k X^k) = \sum_{k \ge 0} t^k X^{a k}$. -/
noncomputable def oneSubTXPowUnit (R : Type*) [CommRing R] (a : ℕ) (ha : a ≠ 0) :
    (Polynomial R)⟦X⟧ˣ where
  val := 1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a
  inv := PowerSeries.expand a ha (PowerSeries.mk fun k ↦ (Polynomial.X : Polynomial R) ^ k)
  val_inv := by
    have h1 := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (Polynomial.X : Polynomial R)
    have hexp := congrArg (PowerSeries.expand a ha) h1
    simp only [map_mul, map_sub, map_one, PowerSeries.expand_C, PowerSeries.expand_X] at hexp
    rwa [mul_comm] at hexp
  inv_val := by
    have h1 := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (Polynomial.X : Polynomial R)
    have hexp := congrArg (PowerSeries.expand a ha) h1
    simp only [map_mul, map_sub, map_one, PowerSeries.expand_C, PowerSeries.expand_X] at hexp
    exact hexp

/-- Definitional unfolding of `oneSubTXPowUnit R a ha`. -/
theorem oneSubTXPowUnit_def (R : Type*) [CommRing R] (a : ℕ) (ha : a ≠ 0) :
    ((oneSubTXPowUnit R a ha : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) =
      1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a :=
  rfl

/-- Coercion of `oneSubTXPowUnit R a ha` to `(Polynomial R)⟦X⟧` equals
`1 - C Polynomial.X * X ^ a`. -/
@[simp, grind =]
theorem val_oneSubTXPowUnit {R : Type*} [CommRing R] (a : ℕ) (ha : a ≠ 0) :
    ((oneSubTXPowUnit R a ha : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) =
      1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a :=
  rfl

/-- Coercion of `(oneSubTXPowUnit R a ha)⁻¹` to `(Polynomial R)⟦X⟧` equals
`expand a ha (mk fun k ↦ Polynomial.X ^ k)`. -/
@[simp, grind =]
theorem val_inv_oneSubTXPowUnit {R : Type*} [CommRing R] (a : ℕ) (ha : a ≠ 0) :
    (((oneSubTXPowUnit R a ha)⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) =
      PowerSeries.expand a ha (PowerSeries.mk fun k ↦ (Polynomial.X : Polynomial R) ^ k) :=
  rfl

private lemma X_pow_dvd_oneSubTXPowUnit_inv_sub_one {R : Type*} [CommRing R]
    (a : ℕ) (ha : a ≠ 0) :
    (PowerSeries.X : (Polynomial R)⟦X⟧) ^ a ∣
      (((oneSubTXPowUnit R a ha)⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) - 1 := by
  rw [val_inv_oneSubTXPowUnit]
  simpa using PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff a ha
    (PowerSeries.mk fun k ↦ (Polynomial.X : Polynomial R) ^ k)

private lemma genFun_partBivariateChar_finset_eq {R : Type*} [CommRing R] (S : Finset ℕ) :
    Nat.Partition.genFun
      (fun i c ↦ if i ∈ S then (Polynomial.X : Polynomial R) ^ c else 0) =
      partBivariateSeries R (↑S : Set ℕ) := by
  let f : ℕ → ℕ → Polynomial R := fun i c ↦ if i ∈ S then Polynomial.X ^ c else 0
  change Nat.Partition.genFun f = partBivariateSeries R (↑S : Set ℕ)
  refine PowerSeries.ext fun n ↦ ?_
  rw [Nat.Partition.coeff_genFun, coeff_partBivariateSeries, partPoly_eq_sum_restrictedSet]
  have hsub :
      (∑ p : n.Partition, p.parts.toFinsupp.prod f) =
        ∑ p ∈ restrictedSet (↑S : Set ℕ) n, p.parts.toFinsupp.prod f := by
    refine (Finset.sum_subset (Finset.subset_univ (restrictedSet (↑S : Set ℕ) n))
      fun p _ hp ↦ ?_).symm
    rw [mem_restrictedSet] at hp
    push Not at hp
    obtain ⟨a, ha, haS⟩ := hp
    rw [Finset.mem_coe] at haS
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr ha) (by simp [f, haS])
  rw [hsub]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_restrictedSet] at hp
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  have hprod :
      (∏ a ∈ p.parts.toFinset, f a (p.parts.toFinsupp a)) =
        ∏ a ∈ p.parts.toFinset, (Polynomial.X : Polynomial R) ^ (p.parts.count a) := by
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Multiset.mem_toFinset] at ha
    have haS : a ∈ S := hp a ha
    simp only [f, Multiset.toFinsupp_apply, ite_eq_left haS]
  rw [hprod, Finset.prod_pow_eq_pow_sum, Multiset.toFinset_sum_count_eq]

private lemma genFun_pow_finset_eq_prod {S : Type*} [CommRing S] (t : S)
    {F : Finset ℕ} (hF : ∀ a ∈ F, 0 < a) :
    Nat.Partition.genFun (fun i c ↦ if i ∈ F then t ^ c else 0) =
      ∏ a ∈ F.attach,
        PowerSeries.expand a.1 (hF a.1 a.2).ne' (PowerSeries.mk fun k ↦ t ^ k) := by
  let _ : TopologicalSpace S := ⊥
  have _ : DiscreteTopology S := ⟨rfl⟩
  let f : ℕ → ℕ → S := fun i c ↦ if i ∈ F then t ^ c else 0
  have hgen := Nat.Partition.hasProd_genFun f
  have hterm : ∀ i : ℕ,
      (if i + 1 ∈ F then
          PowerSeries.expand (i + 1) i.succ_ne_zero (PowerSeries.mk fun k ↦ t ^ k)
        else 1) =
        (1 : S⟦X⟧) +
          ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : S⟦X⟧) ^ ((i + 1) * (j + 1)) := by
    intro i
    symm
    by_cases hi : i + 1 ∈ F
    · rw [ite_eq_left hi]
      ext d
      rw [map_add, (Nat.Partition.summable_genFun_term f i).map_tsum _
        (PowerSeries.WithPiTopology.continuous_coeff S d), PowerSeries.coeff_expand]
      rcases eq_or_ne d 0 with rfl | hd0
      · rw [PowerSeries.coeff_one, ite_eq_left rfl, ite_eq_left (dvd_zero _), Nat.zero_div,
          PowerSeries.coeff_mk, pow_zero]
        have h0 : ∀ j : ℕ, PowerSeries.coeff 0
            (f (i + 1) (j + 1) • (PowerSeries.X : S⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := fun j ↦ by
          rw [map_smul, PowerSeries.coeff_X_pow,
            ite_eq_right (by positivity : 0 ≠ (i + 1) * (j + 1)), smul_zero]
        simp_rw [h0, tsum_zero, add_zero]
      · rw [PowerSeries.coeff_one, ite_eq_right hd0, zero_add]
        by_cases hdvd : i + 1 ∣ d
        · rw [ite_eq_left hdvd, PowerSeries.coeff_mk]
          have hq_pos : 0 < d / (i + 1) :=
            Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd) (Nat.succ_pos i)
          rw [tsum_eq_single (d / (i + 1) - 1)]
          · have hsub : d / (i + 1) - 1 + 1 = d / (i + 1) := Nat.sub_add_cancel hq_pos
            have hmul : (i + 1) * (d / (i + 1)) = d := Nat.mul_div_cancel' hdvd
            simp only [f, ite_eq_left hi, hsub, hmul, map_smul, PowerSeries.coeff_X_pow,
              ite_true, smul_eq_mul, mul_one]
          · intro j hj
            rw [map_smul, PowerSeries.coeff_X_pow, ite_eq_right, smul_zero]
            intro heq
            apply hj
            have hdiv : d / (i + 1) = j + 1 := by
              rw [heq, Nat.mul_div_cancel_left _ (Nat.succ_pos i)]
            omega
        · rw [ite_eq_right hdvd]
          have h0 : ∀ j : ℕ, PowerSeries.coeff d
              (f (i + 1) (j + 1) • (PowerSeries.X : S⟦X⟧) ^ ((i + 1) * (j + 1))) = 0 := fun j ↦ by
            rw [map_smul, PowerSeries.coeff_X_pow,
              ite_eq_right (fun heq ↦ hdvd ⟨j + 1, heq⟩), smul_zero]
          simp_rw [h0, tsum_zero]
    · rw [ite_eq_right hi]
      have h0 : ∀ j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : S⟦X⟧) ^ ((i + 1) * (j + 1)) =
          0 := fun j ↦ by simp [f, hi]
      simp_rw [h0, tsum_zero, add_zero]
  have hgen1 := hgen.congr_fun hterm
  let idx : {a // a ∈ F} → ℕ := fun a ↦ a.1 - 1
  have hidx : Function.Injective idx := fun a b hab ↦ by
    have ha := hF a.1 a.2
    have hb := hF b.1 b.2
    exact Subtype.ext (by dsimp only [idx] at hab; omega)
  have hmul : ∀ i : ℕ, i ∉ Set.range idx →
      (if i + 1 ∈ F then
        PowerSeries.expand (i + 1) i.succ_ne_zero (PowerSeries.mk fun k ↦ t ^ k)
      else 1) = 1 := fun i hi ↦
    ite_eq_right fun hmem ↦ hi ⟨⟨i + 1, hmem⟩, by simp [idx]⟩
  rw [← hidx.hasProd_iff hmul] at hgen1
  have hfin : HasProd
      (fun a : {a // a ∈ F} ↦
        PowerSeries.expand a.1 (hF a.1 a.2).ne' (PowerSeries.mk fun k ↦ t ^ k))
      (∏ a : {a // a ∈ F},
        PowerSeries.expand a.1 (hF a.1 a.2).ne' (PowerSeries.mk fun k ↦ t ^ k)) :=
    hasProd_fintype _
  have hgen' : HasProd
      (fun a : {a // a ∈ F} ↦
        PowerSeries.expand a.1 (hF a.1 a.2).ne' (PowerSeries.mk fun k ↦ t ^ k))
      (Nat.Partition.genFun f) := by
    refine hgen1.congr_fun fun a ↦ ?_
    dsimp only [Function.comp_apply, idx]
    have ha1 : a.1 - 1 + 1 = a.1 := Nat.sub_add_cancel (hF a.1 a.2)
    rw [ite_eq_left (ha1.symm ▸ a.2)]
    ext d
    simp [PowerSeries.coeff_expand, ha1]
  rw [hgen'.unique hfin, Finset.univ_eq_attach]

private lemma partBivariateSeries_coe_finset_eq_prod {R : Type*} [CommRing R]
    {S : Finset ℕ} (hS : ∀ a ∈ S, 0 < a) :
    partBivariateSeries R (↑S : Set ℕ) =
      ∏ a ∈ S.attach,
        (((oneSubTXPowUnit R a.1 (hS a.1 a.2).ne')⁻¹ : (Polynomial R)⟦X⟧ˣ) :
          (Polynomial R)⟦X⟧) :=
  (genFun_partBivariateChar_finset_eq (R := R) S).symm.trans
    (genFun_pow_finset_eq_prod (Polynomial.X : Polynomial R) hS)

/-- **Finite-set bivariate reciprocal identity**: for every finite set $S \subseteq \mathbb{N}_+$
over a commutative ring $R$,
$F_S(t, x) \cdot \prod_{a \in S} (1 - t x^a) = 1$ in $(R[t])\llbracket x \rrbracket$. -/
theorem partBivariateSeries_mul_prod_eq_one {R : Type*} [CommRing R]
    {S : Finset ℕ} (hS : ∀ a ∈ S, 0 < a) :
    partBivariateSeries R (↑S : Set ℕ) *
        ∏ a ∈ S, (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a) = 1 := by
  rw [partBivariateSeries_coe_finset_eq_prod hS,
    ← Finset.prod_attach S (fun a ↦ 1 - PowerSeries.C (Polynomial.X : Polynomial R) *
      PowerSeries.X ^ a),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ ↦ ?_
  have hval : 1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X ^ a.1 =
      ((oneSubTXPowUnit R a.1 (hS a.1 a.2).ne' : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧) :=
    rfl
  rw [hval, Units.inv_mul]

/-- **Formal bivariate Euler infinite product (`HasProd`)** for $F_A(t, x)$ in
`(Polynomial R)⟦X⟧` (`PowerSeries.WithPiTopology`) for $A \subseteq \mathbb{N}_+$. -/
theorem hasProd_partBivariateSeries {R : Type*} [CommRing R]
    [TopologicalSpace (Polynomial R)] {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    HasProd
      (fun a : A ↦
        (((oneSubTXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial R)⟦X⟧ˣ) :
          (Polynomial R)⟦X⟧))
      (partBivariateSeries R A) := by
  let F : ℕ → Finset A := fun n ↦
    ((Set.finite_Iic n).preimage (Subtype.val_injective (p := (· ∈ A))).injOn).toFinset
  have hmemF : ∀ (n : ℕ) (a : A), a ∈ F n ↔ a.1 ≤ n := fun n a ↦ by
    simp [F]
  have hprod := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun a : A ↦
      (((oneSubTXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial R)⟦X⟧ˣ) : (Polynomial R)⟦X⟧))
    F fun n a ha ↦ by
      rw [hmemF, not_le] at ha
      exact (pow_dvd_pow (PowerSeries.X : (Polynomial R)⟦X⟧) ha).trans
        (X_pow_dvd_oneSubTXPowUnit_inv_sub_one a.1 (hA a.1 a.2).ne')
  have hlim :
      (PowerSeries.mk fun n ↦
        PowerSeries.coeff n
          (∏ a ∈ F n,
            (((oneSubTXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial R)⟦X⟧ˣ) :
              (Polynomial R)⟦X⟧))) =
      partBivariateSeries R A := by
    ext n
    rw [PowerSeries.coeff_mk, coeff_partBivariateSeries]
    let S : Finset ℕ := (F n).map ⟨Subtype.val, Subtype.val_injective⟩
    have hSpos : ∀ b ∈ S, 0 < b := fun b hb ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hb
      exact hA a.1 a.2
    have hScoe : (↑S : Set ℕ) = A ∩ Set.Icc 1 n := by
      ext b
      simp only [S, Finset.mem_coe, Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
        hmemF, Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun ⟨a, haA, hle, heq⟩ ↦ ⟨heq ▸ haA, heq ▸ hA a haA, heq ▸ hle⟩,
        fun ⟨hbA, _, hbn⟩ ↦ ⟨b, hbA, hbn, rfl⟩⟩
    have hprod_eq :
        (∏ a ∈ F n,
          (((oneSubTXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial R)⟦X⟧ˣ) :
            (Polynomial R)⟦X⟧)) =
        partBivariateSeries R (↑S : Set ℕ) := by
      rw [partBivariateSeries_coe_finset_eq_prod hSpos]
      refine Finset.prod_bij (fun a ha ↦ ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun a₁ _ a₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : {b // b ∈ S} → ℕ) h))
        (fun b _ ↦ by
          obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp b.2
          exact ⟨a, ha, Subtype.ext heq⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_eq, hScoe, coeff_partBivariateSeries, partPoly_inter_Icc le_rfl]
  rwa [hlim] at hprod

/-- **Formal bivariate Euler infinite product (`tprod`)** for $F_A(t, x)$ when `Polynomial R` is
Hausdorff (`T2Space`), e.g. under the discrete topology. -/
theorem partBivariateSeries_eq_tprod {R : Type*} [CommRing R]
    [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)]
    {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    partBivariateSeries R A =
      ∏' a : A,
        (((oneSubTXPowUnit R a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial R)⟦X⟧ˣ) :
          (Polynomial R)⟦X⟧) :=
  (hasProd_partBivariateSeries hA).tprod_eq.symm

/-- Real polynomial specialization (`HasProd`) of the bivariate Euler infinite product for
$F_A(t, x) \in (\mathbb{R}[t])\llbracket x \rrbracket$, equipping $\mathbb{R}[t]$ with the discrete
topology via `PowerSeries.WithPiTopology`. -/
theorem hasProd_real_partBivariateSeries {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    @HasProd ((Polynomial ℝ)⟦X⟧) A _
      (@PowerSeries.WithPiTopology.instTopologicalSpace (Polynomial ℝ) ⊥)
      (fun a : A ↦
        (((oneSubTXPowUnit ℝ a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial ℝ)⟦X⟧ˣ) :
          (Polynomial ℝ)⟦X⟧))
      (partBivariateSeries ℝ A) (.unconditional A) :=
  let _ : TopologicalSpace (Polynomial ℝ) := ⊥
  hasProd_partBivariateSeries hA

/-- Real polynomial specialization (`tprod`) of the bivariate Euler infinite product for
$F_A(t, x) \in (\mathbb{R}[t])\llbracket x \rrbracket$, equipping $\mathbb{R}[t]$ with the discrete
topology via `PowerSeries.WithPiTopology`. -/
theorem real_partBivariateSeries_eq_tprod {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) :
    partBivariateSeries ℝ A =
      @tprod ((Polynomial ℝ)⟦X⟧) A _
        (@PowerSeries.WithPiTopology.instTopologicalSpace (Polynomial ℝ) ⊥)
        (fun a : A ↦
          (((oneSubTXPowUnit ℝ a.1 (hA a.1 a.2).ne')⁻¹ : (Polynomial ℝ)⟦X⟧ˣ) :
            (Polynomial ℝ)⟦X⟧)) (.unconditional A) := by
  let _ : TopologicalSpace (Polynomial ℝ) := ⊥
  have _ : DiscreteTopology (Polynomial ℝ) := ⟨rfl⟩
  exact partBivariateSeries_eq_tprod hA

/-! ### 5. Weighted alternating partition sums $S_{A,k}(n)$ -/

/-- The weighted alternating partition sum
$S_{A,k}(n) = \sum_{i=0}^n (-1)^i i^k c_A(i, n) \in \mathbb{Z}$. -/
noncomputable def partSignedMoment (A : Set ℕ) (k n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ k * (partLengthCount A i n : ℤ)

/-- Definitional unfolding of `Nat.Partition.partSignedMoment`. -/
theorem partSignedMoment_def (A : Set ℕ) (k n : ℕ) :
    partSignedMoment A k n =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (i : ℤ) ^ k * (partLengthCount A i n : ℤ) :=
  rfl

/-- At `n = 0`, $S_{A,k}(0)$ equals `1` if `k = 0` and `0` if `k ≥ 1`. -/
@[simp]
theorem partSignedMoment_zero_right (A : Set ℕ) (k : ℕ) :
    partSignedMoment A k 0 = if k = 0 then 1 else 0 := by
  rw [partSignedMoment_def, Finset.sum_range_one, pow_zero, one_mul,
    partLengthCount_zero_zero, Nat.cast_one, mul_one, Nat.cast_zero]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [hk, zero_pow hk]

/-- At `k = 0`, $S_{A,0}(n) = f_{A,n}(-1)$ over $\mathbb{Z}$. -/
theorem partSignedMoment_zero_left (A : Set ℕ) (n : ℕ) :
    partSignedMoment A 0 n = (partPoly ℤ A n).eval (-1) := by
  rw [partSignedMoment_def, partPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_monomial, pow_zero, mul_one, mul_comm]

/-- Real-cast evaluation identity $(S_{A,0}(n) : \mathbb{R}) = f_{A,n}(-1) \in \mathbb{R}$. -/
theorem cast_partSignedMoment_zero_left (A : Set ℕ) (n : ℕ) :
    (partSignedMoment A 0 n : ℝ) = (partPoly ℝ A n).eval (-1) := by
  rw [partSignedMoment_zero_left, partPoly_def, partPoly_def,
    Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.eval_monomial]

/-- For the empty part set `∅`, $S_{\emptyset,k}(n)$ equals `1` when `k = 0 ∧ n = 0` and `0`
otherwise. -/
theorem partSignedMoment_empty (k n : ℕ) :
    partSignedMoment ∅ k n = if k = 0 ∧ n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    rw [ite_eq_right (fun h ↦ Nat.succ_ne_zero m h.2), partSignedMoment_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hemp : partLengthCount ∅ i (m + 1) = 0 := by
      rw [partLengthCount_def, restrictedPartsSet_def, restrictedSet_empty_succ,
        Finset.filter_empty, Finset.card_empty]
    rw [hemp, Nat.cast_zero, mul_zero]

/-- Congruence of $S_{A,k}(n)$ when `A` and `B` agree on `[1, n]`. -/
theorem partSignedMoment_congr_Icc {A B : Set ℕ} {k n : ℕ}
    (h : ∀ m, 1 ≤ m → m ≤ n → (m ∈ A ↔ m ∈ B)) :
    partSignedMoment A k n = partSignedMoment B k n := by
  rw [partSignedMoment_def, partSignedMoment_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [partLengthCount_congr_Icc h]

/-- Finite-cutoff identity $S_{A \cap [1, N], k}(n) = S_{A, k}(n)$ for all $n \le N$. -/
theorem partSignedMoment_inter_Icc {A : Set ℕ} {k n N : ℕ} (hn : n ≤ N) :
    partSignedMoment (A ∩ Set.Icc 1 N) k n = partSignedMoment A k n :=
  partSignedMoment_congr_Icc fun _ hm1 hmn ↦
    ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, hm1, hmn.trans hn⟩⟩

/-- Combinatorial parity interpretation of $S_{A,0}(n)$: equals the number of $A$-partitions of $n$
with an even number of parts minus the number of $A$-partitions of $n$ with an odd number of
parts. -/
theorem partSignedMoment_zero_eq_even_sub_odd (A : Set ℕ) (n : ℕ) :
    partSignedMoment A 0 n =
      (#((restrictedSet A n).filter (fun p ↦ Even p.parts.card)) : ℤ) -
        (#((restrictedSet A n).filter (fun p ↦ Odd p.parts.card)) : ℤ) := by
  rw [partSignedMoment_zero_left, partPoly_eq_sum_restrictedSet, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_pow, Polynomial.eval_X]
  rw [← Finset.sum_filter_add_sum_filter_not (restrictedSet A n) (fun p ↦ Even p.parts.card)]
  have heven :
      (∑ p ∈ (restrictedSet A n).filter (fun p ↦ Even p.parts.card), (-1 : ℤ) ^ p.parts.card) =
        (#((restrictedSet A n).filter (fun p ↦ Even p.parts.card)) : ℤ) := by
    calc (∑ p ∈ (restrictedSet A n).filter (fun p ↦ Even p.parts.card), (-1 : ℤ) ^ p.parts.card)
        = ∑ _p ∈ (restrictedSet A n).filter (fun p ↦ Even p.parts.card), (1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = (#((restrictedSet A n).filter (fun p ↦ Even p.parts.card)) : ℤ) := by
          simp
  have hflt :
      (restrictedSet A n).filter (fun p ↦ ¬ Even p.parts.card) =
        (restrictedSet A n).filter (fun p ↦ Odd p.parts.card) :=
    Finset.filter_congr fun p _ ↦ Nat.not_even_iff_odd
  have hodd :
      (∑ p ∈ (restrictedSet A n).filter (fun p ↦ ¬ Even p.parts.card), (-1 : ℤ) ^ p.parts.card) =
        -(#((restrictedSet A n).filter (fun p ↦ Odd p.parts.card)) : ℤ) := by
    rw [hflt]
    calc (∑ p ∈ (restrictedSet A n).filter (fun p ↦ Odd p.parts.card), (-1 : ℤ) ^ p.parts.card)
        = ∑ _p ∈ (restrictedSet A n).filter (fun p ↦ Odd p.parts.card), (-1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = -(#((restrictedSet A n).filter (fun p ↦ Odd p.parts.card)) : ℤ) := by
          simp
  rw [heven, hodd, sub_eq_add_neg]

end Papers.arxiv_2202_05221
