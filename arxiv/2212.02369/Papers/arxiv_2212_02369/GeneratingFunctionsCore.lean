module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import Papers.arxiv_2212_02369.CylinderIdentities
public import Papers.arxiv_2212_02369.GaussCylinders

import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Generating Functions for Slow-Triangle Partition Families (Core & Tuple Expansions)

Formal power series (`subsetGenSeries`) and real unit-disk analytic generating
functions (`subsetGenEval`) for Section 6 of
`main.tex`: $q$-Pochhammer symbols, classical Euler, Lambert,
distinct-part, and odd-part products, and part-multiplicity geometric-series expansions over
strictly decreasing positive part tuples.

## Main declarations

- **Subset generating series and unit-disk convergence**:
  `subsetGenSeries`, `coeff_subsetGenSeries`,
  `subsetGenSeries_eq_of_card_eq`, `subsetGenEval`,
  `summable_norm_subsetGenEval`, `summable_subsetGenEval`,
  `subsetGenEval_eq_of_card_eq`, `subsetGenEval_eq_tsum_add_two`.
- **$q$-Pochhammer bridges and classical generating functions**:
  `qPochhammerInf_eq_tprod`, `qPochhammerInf_self_eq_tprod`,
  `subsetGenSeries_univ`, `subsetGenEval_univ_eq_inv_qPochhammerInf`,
  `subsetGenEval_univ_eq_tprod`,
  `subsetGenSeries_distinctPartSizes_one`,
  `subsetGenEval_distinctPartSizes_one_eq_tsum_divisors`,
  `subsetGenEval_distinctPartSizes_one_eq_tsum_geom`,
  `subsetGenSeries_distincts_eq_tprod`,
  `subsetGenSeries_odds_eq_tprod`,
  `subsetGenEval_distincts_eq_tprod`,
  `subsetGenEval_odds_eq_tprod`.
- **Part-tuple and multiplicity geometric-series expansions**:
  `StrictlyDecPosTuple`, `PosMultTuple`,
  `tupleWeight`, `partitionOfTuple`,
  `sigmaPartitionEquiv`, `tsum_posMultTuple_pow`,
  `subsetGenEval_eq_tsum_partTuple_of_dim`,
  `subsetGenEval_eq_tsum_partTuple_of_dim_ge`,
  `subsetGenEval_distinctPartSizes`,
  `subsetGenEval_triangle0_eq_tsum`,
  `subsetGenEval_triangle1_eq_tsum`,
  `subsetGenEval_triangleD_eq_tsum`,
  `subsetGenEval_triangle00_eq_tsum` (`01`, `10`, `11`).

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex` (Section 6, lines 1028–1120):
- $q$-Pochhammer notation (`lines 1033–1037`): `TauCeti.qPochhammer_zero`,
  `TauCeti.qPochhammer_def`, `multipliable_one_sub_mul_pow`, `qPochhammerInf_eq_tprod`,
  `qPochhammerInf_self_eq_tprod`.
- All partitions $\mathcal{P}$, fixed-dimension $\mathcal{P}_1$ and $\mathcal{P}_N$, and disjoint
  decomposition (`lines 1043–1060`): `subsetGenSeries_univ`, `multipliable_inv_one_sub_pow`,
  `subsetGenEval_univ_eq_inv_qPochhammerInf`, `subsetGenEval_univ_eq_tprod`,
  `subsetGenSeries_distinctPartSizes_one`, `summable_card_divisors_mul_pow`,
  `subsetGenEval_distinctPartSizes_one_eq_tsum_divisors`, `summable_lambert_geom`,
  `subsetGenEval_distinctPartSizes_one_eq_tsum_geom`, `subsetGenEval_distinctPartSizes`,
  `distinctPartSizes_one_union_triangles`, `subsetGenSeries_univ_decomp`,
  `subsetGenEval_univ_decomp`.
- Triangle and length-two cylinder expansions (`lines 1063–1080`):
  `tsum_posMultTuple_pow`, `subsetGenEval_triangle0_eq_tsum`, `subsetGenEval_triangle1_eq_tsum`,
  `subsetGenEval_triangleD_eq_tsum`, `subsetGenEval_triangle00_eq_tsum`,
  `subsetGenEval_triangle01_eq_tsum`, `subsetGenEval_triangle10_eq_tsum`,
  `subsetGenEval_triangle11_eq_tsum`.
- Distinct-part and odd-part products (`lines 1116, 1120`):
  `subsetGenSeries_odds_eq_distincts`, `subsetGenSeries_distincts_eq_tprod`,
  `subsetGenSeries_odds_eq_tprod`, `subsetGenEval_distincts_eq_tprod`,
  `subsetGenEval_odds_eq_tprod`, `subsetGenEval_distincts_eq_odds`.

## Formalization Notes

See `Papers/arxiv_2212_02369/GeneratingFunctions.lean` for the full errata list of Section 6.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Subset Generating Series and Analytic Unit-Disk Convergence -/

/-- Formal generating power series $\sum_{n=0}^{\infty} p_S(n) X^n \in R\llbracket X \rrbracket$. -/
@[expose] noncomputable def subsetGenSeries (R : Type*) [Semiring R]
    (S : ∀ n : ℕ, Finset n.Partition) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((S n).card : R)

/-- Definitional unfolding of `subsetGenSeries`. -/
theorem subsetGenSeries_def (R : Type*) [Semiring R] (S : ∀ n : ℕ, Finset n.Partition) :
    subsetGenSeries R S = PowerSeries.mk fun n ↦ ((S n).card : R) := rfl

@[simp, grind =]
theorem coeff_subsetGenSeries (R : Type*) [Semiring R]
    (S : ∀ n : ℕ, Finset n.Partition) (n : ℕ) :
    (subsetGenSeries R S).coeff n = ((S n).card : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_subsetGenSeries (R : Type*) [Semiring R]
    (S : ∀ n : ℕ, Finset n.Partition) :
    (subsetGenSeries R S).constantCoeff = ((S 0).card : R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_subsetGenSeries]

@[simp]
theorem map_subsetGenSeries {R A : Type*} [Semiring R] [Semiring A] (f : R →+* A)
    (S : ∀ n : ℕ, Finset n.Partition) :
    PowerSeries.map f (subsetGenSeries R S) = subsetGenSeries A S := by
  ext n; simp

/-- Pointwise equinumerous partition families have identical formal generating power series. -/
theorem subsetGenSeries_eq_of_card_eq (R : Type*) [Semiring R]
    {S₁ S₂ : ∀ n : ℕ, Finset n.Partition} (h : ∀ n, (S₁ n).card = (S₂ n).card) :
    subsetGenSeries R S₁ = subsetGenSeries R S₂ := by
  ext n; simp [h n]

/-- Disjoint unions of partition families add their formal generating power series. -/
theorem subsetGenSeries_union_disjoint (R : Type*) [Semiring R]
    {S₁ S₂ : ∀ n : ℕ, Finset n.Partition} (hd : ∀ n, Disjoint (S₁ n) (S₂ n)) :
    subsetGenSeries R (fun n ↦ S₁ n ∪ S₂ n) = subsetGenSeries R S₁ + subsetGenSeries R S₂ := by
  ext n; simp [Finset.card_union_of_disjoint (hd n)]

/-- Analytic generating function $\sum_{n=0}^{\infty} p_S(n) q^n$ evaluated at `q : ℝ`. -/
@[expose] noncomputable def subsetGenEval (S : ∀ n : ℕ, Finset n.Partition) (q : ℝ) : ℝ :=
  ∑' n : ℕ, ((S n).card : ℝ) * q ^ n

/-- Definitional unfolding of `subsetGenEval`. -/
theorem subsetGenEval_def (S : ∀ n : ℕ, Finset n.Partition) (q : ℝ) :
    subsetGenEval S q = ∑' n : ℕ, ((S n).card : ℝ) * q ^ n := rfl

@[simp]
theorem subsetGenEval_zero (S : ∀ n : ℕ, Finset n.Partition) :
    subsetGenEval S 0 = ((S 0).card : ℝ) := by
  rw [subsetGenEval_def, tsum_eq_single 0] <;> simp +contextual

/-- Absolute summability of $\sum_{n=0}^{\infty} |p_S(n) q^n|$ for any family `S` and `|q| < 1`. -/
theorem summable_norm_subsetGenEval (S : ∀ n : ℕ, Finset n.Partition) {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ ‖((S n).card : ℝ) * q ^ n‖ := by
  refine (Combinatorics.summable_norm_real_weightedPartitionCount_mul_pow
    Combinatorics.hasPolyWeightGrowth_const_one hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Combinatorics.weightedPartitionCount_const_one, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (S n).card_le_univ

/-- Summability of $\sum_{n=0}^{\infty} p_S(n) q^n$ for any family `S` and `|q| < 1`. -/
theorem summable_subsetGenEval (S : ∀ n : ℕ, Finset n.Partition) {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ ((S n).card : ℝ) * q ^ n :=
  (summable_norm_subsetGenEval S hq).of_norm

/-- Summability of $\sum_{n=0}^{\infty} p_S(n + 2) q^{n + 2}$ on `|q| < 1`. -/
theorem summable_subsetGenEval_add_two (S : ∀ n : ℕ, Finset n.Partition) {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ ((S (n + 2)).card : ℝ) * q ^ (n + 2) :=
  (summable_nat_add_iff 2).mpr (summable_subsetGenEval S hq)

/-- Pointwise equinumerous partition families have equal analytic generating functions. -/
theorem subsetGenEval_eq_of_card_eq {S₁ S₂ : ∀ n : ℕ, Finset n.Partition}
    (h : ∀ n, (S₁ n).card = (S₂ n).card) (q : ℝ) :
    subsetGenEval S₁ q = subsetGenEval S₂ q := by
  simp only [subsetGenEval_def, h]

/-- Disjoint unions of partition families add their analytic generating functions on `|q| < 1`. -/
theorem subsetGenEval_union_disjoint {S₁ S₂ : ∀ n : ℕ, Finset n.Partition}
    (hd : ∀ n, Disjoint (S₁ n) (S₂ n)) {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun n ↦ S₁ n ∪ S₂ n) q = subsetGenEval S₁ q + subsetGenEval S₂ q := by
  rw [subsetGenEval_def, subsetGenEval_def, subsetGenEval_def,
    ← (summable_subsetGenEval S₁ hq).tsum_add (summable_subsetGenEval S₂ hq)]
  exact tsum_congr fun n ↦ by rw [Finset.card_union_of_disjoint (hd n), Nat.cast_add, add_mul]

/-- When `S 0 = ∅` and `|q| < 1`, `subsetGenEval S q` shifts to an index-`1` series. -/
theorem subsetGenEval_eq_tsum_add_one {S : ∀ n : ℕ, Finset n.Partition} (h0 : S 0 = ∅)
    {q : ℝ} (hq : |q| < 1) :
    subsetGenEval S q = ∑' n : ℕ, ((S (n + 1)).card : ℝ) * q ^ (n + 1) := by
  rw [subsetGenEval_def, (summable_subsetGenEval S hq).tsum_eq_zero_add, h0]; simp

/-- When `S 0 = ∅`, `S 1 = ∅`, and `|q| < 1`, `subsetGenEval S q` shifts to `n + 2`. -/
theorem subsetGenEval_eq_tsum_add_two {S : ∀ n : ℕ, Finset n.Partition}
    (h0 : S 0 = ∅) (h1 : S 1 = ∅) {q : ℝ} (hq : |q| < 1) :
    subsetGenEval S q = ∑' n : ℕ, ((S (n + 2)).card : ℝ) * q ^ (n + 2) := by
  have hs1 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval S hq)
  rw [subsetGenEval_eq_tsum_add_one h0 hq, hs1.tsum_eq_zero_add, zero_add, h1]; simp

/-- Any subset `S ⊆ distinctPartSizesGe n 2` is empty for `n < 3`. -/
theorem eq_empty_of_subset_distinctPartSizesGe_two {n : ℕ} (hn : n < 3)
    {S : Finset n.Partition} (hS : S ⊆ distinctPartSizesGe n 2) : S = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hge := three_le_of_two_le_numDistinctParts (mem_distinctPartSizesGe.mp (hS hp))
  omega

/-- Every family contained in $\mathcal{P}_{\geq 2}$ shifts cleanly to $n \ge 2$ on `|q| < 1`. -/
theorem subsetGenEval_eq_tsum_add_two_of_subset {S : ∀ n : ℕ, Finset n.Partition}
    (hS : ∀ n, S n ⊆ distinctPartSizesGe n 2) {q : ℝ} (hq : |q| < 1) :
    subsetGenEval S q = ∑' n : ℕ, ((S (n + 2)).card : ℝ) * q ^ (n + 2) :=
  subsetGenEval_eq_tsum_add_two
    (eq_empty_of_subset_distinctPartSizesGe_two (by omega) (hS 0))
    (eq_empty_of_subset_distinctPartSizesGe_two (by omega) (hS 1)) hq

/-! ### $q$-Pochhammer Bridges and Classical Generating Functions -/

/-- For `|q| < 1`, the factors $1 - a q^k$ ($k \ge 0$) of $(a; q)_\infty$ are multipliable. -/
theorem multipliable_one_sub_mul_pow (a : ℝ) {q : ℝ} (hq : |q| < 1) :
    Multipliable fun k : ℕ ↦ 1 - a * q ^ k := by
  refine multipliable_one_sub_of_summable ?_
  exact ((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left |a|).congr fun k ↦ by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Bridge from `TauCeti.qPochhammerInf` to $\prod_{k=0}^\infty (1 - a q^k)$ on `|q| < 1`. -/
theorem qPochhammerInf_eq_tprod (a : ℝ) {q : ℝ} (hq : |q| < 1) :
    TauCeti.qPochhammerInf a q = ∏' k : ℕ, (1 - a * q ^ k) := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  have hm : Multipliable fun n : ℕ ↦ 1 - a * q ^ (n + 1) :=
    (TauCeti.multipliable_one_sub_pow_mul hqn a).congr fun n ↦ by ring
  rw [TauCeti.qPochhammerInf_def, tprod_eq_zero_mul' (f := fun k : ℕ ↦ 1 - a * q ^ k) hm]
  simp only [pow_zero, mul_one]
  exact congrArg _ (tprod_congr fun n ↦ by ring)

/-- At `a = q` with `|q| < 1`, $(q; q)_\infty = \prod_{m=0}^\infty (1 - q^{m+1})$. -/
theorem qPochhammerInf_self_eq_tprod {q : ℝ} (hq : |q| < 1) :
    TauCeti.qPochhammerInf q q = ∏' m : ℕ, (1 - q ^ (m + 1)) := by
  rw [qPochhammerInf_eq_tprod q hq]
  exact tprod_congr fun m ↦ by ring

/-- Formal generating series bridge to `Nat.Partition.partitionSeries`. -/
theorem subsetGenSeries_univ (R : Type*) [Semiring R] :
    subsetGenSeries R (fun _ ↦ Finset.univ) = partitionSeries R := by
  ext n; simp

/-- Multipliability of Euler's reciprocal factors $(1 - q^{m+1})^{-1}$ on `|q| < 1`. -/
theorem multipliable_inv_one_sub_pow {q : ℝ} (hq : |q| < 1) :
    Multipliable fun m : ℕ ↦ (1 - q ^ (m + 1))⁻¹ := by
  simpa only [pow_one] using
    Combinatorics.multipliable_real_inv_one_sub_pow Combinatorics.hasPolyWeightGrowth_const_one hq

/-- Analytic generating function of all partitions $\mathcal{P}$ as an Euler product on
`|q| < 1`: $\sum_{n=0}^\infty p(n) q^n = \prod_{m=0}^\infty (1 - q^{m+1})^{-1}$. -/
theorem subsetGenEval_univ_eq_tprod {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun _ ↦ Finset.univ) q = ∏' m : ℕ, (1 - q ^ (m + 1))⁻¹ := by
  rw [subsetGenEval_def]
  simpa only [Finset.card_univ] using Combinatorics.tsum_real_card_partition_eq_tprod hq

/-- Analytic generating function of all partitions $\mathcal{P}$ in $q$-Pochhammer form on
`|q| < 1`: $\sum_{n=0}^\infty p(n) q^n = (q; q)_\infty^{-1}$. -/
theorem subsetGenEval_univ_eq_inv_qPochhammerInf {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun _ ↦ Finset.univ) q = (TauCeti.qPochhammerInf q q)⁻¹ := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [subsetGenEval_univ_eq_tprod hq, qPochhammerInf_self_eq_tprod hq]
  refine eq_inv_of_mul_eq_one_right ?_
  have hm1 : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hqn 1
  rw [← hm1.tprod_mul (multipliable_inv_one_sub_pow hq)]
  have hfac : ∀ m : ℕ, (1 - q ^ (m + 1)) * (1 - q ^ (m + 1))⁻¹ = 1 := fun m ↦ by
    refine mul_inv_cancel₀ (sub_ne_zero.mpr fun h ↦ ?_)
    have hlt : |q| ^ (m + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq m.succ_ne_zero
    rw [← abs_pow, ← h, abs_one] at hlt
    exact lt_irrefl 1 hlt
  simp [hfac]

/-- Formal generating series bridge for $\mathcal{P}_1$ to `PowerSeries.lambertSeries`. -/
theorem subsetGenSeries_distinctPartSizes_one (R : Type*) [Semiring R] :
    subsetGenSeries R (fun n ↦ distinctPartSizes n 1) =
      PaperLib.PowerSeries.lambertSeries fun _ ↦ (1 : R) := by
  ext n
  rw [coeff_subsetGenSeries, card_distinctPartSizes_one,
    PaperLib.PowerSeries.coeff_lambertSeries, Finset.sum_const, nsmul_one]

/-- Summability of the divisor generating series $\sum_{n=0}^\infty d(n + 1) q^{n + 1}$ on
`|q| < 1`. -/
theorem summable_card_divisors_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun n : ℕ ↦ ((n + 1).divisors.card : ℝ) * q ^ (n + 1) := by
  refine ((summable_nat_add_iff 1).mpr
    (summable_subsetGenEval (fun n ↦ distinctPartSizes n 1) hq)).congr fun n ↦ ?_
  rw [card_distinctPartSizes_one]

/-- Divisor-function expansion of the dimension-one partition generating function on `|q| < 1`. -/
theorem subsetGenEval_distinctPartSizes_one_eq_tsum_divisors {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun n ↦ distinctPartSizes n 1) q =
      ∑' n : ℕ, ((n + 1).divisors.card : ℝ) * q ^ (n + 1) := by
  have h0 : distinctPartSizes 0 1 = ∅ := by ext p; simp [numDistinctParts_zero]
  rw [subsetGenEval_eq_tsum_add_one h0 hq]
  exact tsum_congr fun n ↦ by rw [card_distinctPartSizes_one]

/-- Summability of $\sum_{m=0}^\infty q^{m+1} / (1 - q^{m+1})$ on `|q| < 1`. -/
theorem summable_lambert_geom {q : ℝ} (hq : |q| < 1) :
    Summable fun m : ℕ ↦ q ^ (m + 1) / (1 - q ^ (m + 1)) := by
  have h1q : 0 < 1 - |q| := sub_pos.mpr hq
  have hdom : Summable fun m : ℕ ↦ |q| ^ (m + 1) / (1 - |q|) :=
    (((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left |q|).div_const (1 - |q|)).congr
      fun m ↦ by ring
  refine hdom.of_norm_bounded fun m ↦ ?_
  have hden : 1 - |q| ≤ |1 - q ^ (m + 1)| := by
    have hpow : |q| ^ (m + 1) ≤ |q| := pow_le_of_le_one (abs_nonneg q) hq.le m.succ_ne_zero
    have hsub := abs_sub_abs_le_abs_sub (1 : ℝ) (q ^ (m + 1))
    rw [abs_one, abs_pow] at hsub; linarith
  rw [Real.norm_eq_abs, abs_div, abs_pow]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg q) (m + 1)) h1q hden

/-- For `0 < n`, `n.Partition` decomposes into `distinctPartSizes n 1`, `triangle0 n`,
`triangle1 n`, and `triangleD n`. -/
theorem distinctPartSizes_one_union_triangles {n : ℕ} (hn : 0 < n) :
    distinctPartSizes n 1 ∪ triangle0 n ∪ triangle1 n ∪ triangleD n = Finset.univ := by
  have h2 : distinctPartSizes n 1 ∪ distinctPartSizesGe n 2 = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_distinctPartSizes, mem_distinctPartSizesGe,
      Finset.mem_univ, iff_true]
    have hp := numDistinctParts_pos hn p; omega
  rw [← h2, ← triangle0_union_triangle1_union_triangleD]
  ext p; simp only [Finset.mem_union]; tauto

private theorem card_partition_decomp_pos {n : ℕ} (hn : 0 < n) :
    Fintype.card n.Partition =
      (distinctPartSizes n 1).card + (triangle0 n).card + (triangle1 n).card +
        (triangleD n).card := by
  have hc1 := card_distinctPartSizesGe_two_add_card_distinctPartSizes_one hn
  have hc2 := card_triangle0_add_card_triangle1_add_card_triangleD n
  omega

/-- Formal generating series decomposition of all partitions into `1`, $\mathcal{P}_1$,
$\triangle_0$, $\triangle_1$, and $\triangle_D$. -/
theorem subsetGenSeries_univ_decomp (R : Type*) [Semiring R] :
    subsetGenSeries R (fun _ ↦ Finset.univ) =
      1 + subsetGenSeries R (fun n ↦ distinctPartSizes n 1) +
        subsetGenSeries R triangle0 + subsetGenSeries R triangle1 +
        subsetGenSeries R triangleD := by
  ext n
  simp only [map_add, PowerSeries.coeff_one, coeff_subsetGenSeries]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h1 : distinctPartSizes 0 1 = ∅ := by ext p; simp [numDistinctParts_zero]
    have h0 : triangle0 0 = ∅ :=
      eq_empty_of_subset_distinctPartSizesGe_two (by omega) (Finset.filter_subset _ _)
    have h01 : triangle1 0 = ∅ :=
      eq_empty_of_subset_distinctPartSizesGe_two (by omega) (Finset.filter_subset _ _)
    have h0D : triangleD 0 = ∅ :=
      eq_empty_of_subset_distinctPartSizesGe_two (by omega) (Finset.filter_subset _ _)
    rw [h1, h0, h01, h0D]; simp
  · simp only [hn.ne', ↓reduceIte, zero_add, Finset.card_univ]
    rw [card_partition_decomp_pos hn]
    push_cast; rfl

/-- Analytic generating function decomposition of all partitions on `|q| < 1` into `1`,
$\mathcal{P}_1$, $\triangle_0$, $\triangle_1$, and $\triangle_D$. -/
theorem subsetGenEval_univ_decomp {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun _ ↦ Finset.univ) q =
      1 + subsetGenEval (fun n ↦ distinctPartSizes n 1) q +
        subsetGenEval triangle0 q + subsetGenEval triangle1 q +
        subsetGenEval triangleD q := by
  have hsU := summable_subsetGenEval (fun _ ↦ Finset.univ) hq
  have hs1 := (summable_nat_add_iff 1).mpr
    (summable_subsetGenEval (fun n ↦ distinctPartSizes n 1) hq)
  have hs0 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval triangle0 hq)
  have hsT1 := (summable_nat_add_iff 1).mpr (summable_subsetGenEval triangle1 hq)
  have hsD := (summable_nat_add_iff 1).mpr (summable_subsetGenEval triangleD hq)
  have h10 : distinctPartSizes 0 1 = ∅ := by ext p; simp [numDistinctParts_zero]
  have hT0 : triangle0 0 = ∅ :=
    eq_empty_of_subset_distinctPartSizesGe_two (by omega) (Finset.filter_subset _ _)
  have hT1 : triangle1 0 = ∅ :=
    eq_empty_of_subset_distinctPartSizesGe_two (by omega) (Finset.filter_subset _ _)
  have hTD : triangleD 0 = ∅ :=
    eq_empty_of_subset_distinctPartSizesGe_two (by omega) (Finset.filter_subset _ _)
  rw [subsetGenEval_def, hsU.tsum_eq_zero_add]
  simp only [Finset.card_univ, Fintype.card_unique, Nat.cast_one, pow_zero, mul_one]
  rw [subsetGenEval_eq_tsum_add_one h10 hq, subsetGenEval_eq_tsum_add_one hT0 hq,
    subsetGenEval_eq_tsum_add_one hT1 hq, subsetGenEval_eq_tsum_add_one hTD hq,
    add_assoc 1, add_assoc 1, add_assoc 1, ← hs1.tsum_add hs0,
    ← (hs1.add hs0).tsum_add hsT1, ← ((hs1.add hs0).add hsT1).tsum_add hsD]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have htot : (Fintype.card (n + 1).Partition : ℝ) =
      ((distinctPartSizes (n + 1) 1).card : ℝ) + ((triangle0 (n + 1)).card : ℝ) +
        ((triangle1 (n + 1)).card : ℝ) + ((triangleD (n + 1)).card : ℝ) := by
    rw [card_partition_decomp_pos (Nat.succ_pos n)]; push_cast; rfl
  rw [htot]; ring

/-! ### Distinct-Part and Odd-Part Infinite Products -/

/-- Euler's formal generating series identity equating `odds` and `distincts` over `R`. -/
theorem subsetGenSeries_odds_eq_distincts (R : Type*) [Semiring R] :
    subsetGenSeries R odds = subsetGenSeries R distincts :=
  subsetGenSeries_eq_of_card_eq R euler_partition_identity

/-- `HasProd` infinite-product expansion $\prod_{k=0}^\infty (1 + X^{k+1})$ of
`subsetGenSeries R distincts` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_subsetGenSeries_distincts (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    HasProd (fun k : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1))
      (subsetGenSeries R distincts) := by
  convert hasProd_powerSeriesMk_card_countRestricted R (m := 2) (by omega) using 1
  · ext1 k; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  · ext n; simp [countRestricted_two]

/-- Multipliability of $1 + X^{k+1}$ in `R⟦X⟧` under `PowerSeries.WithPiTopology`. -/
theorem multipliable_one_add_X_pow (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    Multipliable fun k : ℕ ↦ 1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1) :=
  (hasProd_subsetGenSeries_distincts R).multipliable

/-- Formal infinite product for distinct-part partitions. -/
theorem subsetGenSeries_distincts_eq_tprod (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] :
    subsetGenSeries R distincts = ∏' k : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (k + 1)) :=
  (hasProd_subsetGenSeries_distincts R).tprod_eq.symm

/-- `HasProd` infinite-product expansion $\prod_{k=0}^\infty \sum_{j=0}^\infty X^{(2k+1)j}$ of
`subsetGenSeries R odds` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_subsetGenSeries_odds (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] :
    HasProd (fun k : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((2 * k + 1) * j))
      (subsetGenSeries R odds) := by
  have hres := hasProd_powerSeriesMk_card_restricted R (fun m ↦ ¬ Even m)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hcomp : HasProd
      ((fun i : ℕ ↦ if ¬ Even (i + 1) then
          ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1) ∘
        fun k : ℕ ↦ 2 * k)
      (PowerSeries.mk fun n ↦ (#(restricted n (fun m ↦ ¬ Even m)) : R)) := by
    refine (hinj.hasProd_iff ?_).mpr hres
    intro i hi
    have hnot : ¬ ¬ Even (i + 1) := by
      push Not
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd ⟨k, by ring⟩ hi
      · exact ⟨k + 1, by ring⟩
    exact ite_eq_right hnot
  convert hcomp using 1
  · ext1 k
    have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    exact (ite_eq_left hodd).symm
  · rfl

/-- Multipliability of $\sum_{j=0}^\infty X^{(2k+1)j}$ in `R⟦X⟧`. -/
theorem multipliable_subsetGenSeries_odds (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] :
    Multipliable fun k : ℕ ↦ ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((2 * k + 1) * j) :=
  (hasProd_subsetGenSeries_odds R).multipliable

/-- Formal infinite product for odd-part partitions. -/
theorem subsetGenSeries_odds_eq_tprod (R : Type*) [CommSemiring R]
    [TopologicalSpace R] [T2Space R] [IsTopologicalSemiring R] :
    subsetGenSeries R odds =
      ∏' k : ℕ, ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((2 * k + 1) * j) :=
  (hasProd_subsetGenSeries_odds R).tprod_eq.symm

private theorem weightedPartitionCountOn_odd_eq_card_odds (n : ℕ) :
    Combinatorics.weightedPartitionCountOn {m : ℕ | Odd m} (fun _ ↦ 1) n = (odds n).card := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let S : Set ℕ := {m : ℕ | Odd m}
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := ℤ) (S.indicator fun _ ↦ 1)
  have h2 := hasProd_powerSeriesMk_card_restricted ℤ (fun m ↦ ¬ Even m)
  have hfac : (fun m : ℕ ↦
      (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
          (S.indicator (fun _ ↦ 1) (m + 1)) : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) =
      fun m : ℕ ↦ if ¬ Even (m + 1) then ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)
        else 1 := by
    ext1 m
    by_cases hodd : m + 1 ∈ S
    · have hne : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hodd
      rw [Set.indicator_of_mem hodd, ite_eq_left hne, pow_one]
      have hmul : (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
          ((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
        rw [PowerSeries.val_oneSubXPowUnit]; simp_rw [pow_mul]
        exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
      symm
      calc (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j))
          = (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((m + 1) * j)) *
              (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
                (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)) := by
              rw [Units.mul_inv, mul_one]
        _ = (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
              rw [← mul_assoc, hmul, one_mul]
    · have hev : ¬ ¬ Even (m + 1) := by rw [Nat.not_even_iff_odd]; exact hodd
      rw [Set.indicator_of_notMem hodd, ite_eq_right hev, pow_zero, Units.val_one]
  rw [hfac] at h1
  refine Nat.cast_injective (R := ℤ) ?_
  have hc := congrArg (PowerSeries.coeff n) (h1.unique h2)
  rw [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_mk] at hc
  simpa only [Combinatorics.weightedPartitionCountOn_def, S, odds] using hc

/-- `HasProd` convergence of $\prod_{k=0}^\infty (1 - q^{2k+1})^{-1}$ to `subsetGenEval odds q`
on `|q| < 1`. -/
theorem hasProd_subsetGenEval_odds {q : ℝ} (hq : |q| < 1) :
    HasProd (fun k : ℕ ↦ (1 - q ^ (2 * k + 1))⁻¹) (subsetGenEval odds q) := by
  let S : Set ℕ := {m : ℕ | Odd m}
  have hgrow := Combinatorics.hasPolyWeightGrowth_indicator S
    Combinatorics.hasPolyWeightGrowth_const_one
  have hp := Combinatorics.hasProd_real_weightedPartitionCount hgrow hq
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hcomp : HasProd
      ((fun m : ℕ ↦ ((1 - q ^ (m + 1)) ^
          (S.indicator (fun _ ↦ 1) (m + 1)))⁻¹) ∘ fun k : ℕ ↦ 2 * k)
      (∑' n : ℕ, (Combinatorics.weightedPartitionCount (S.indicator fun _ ↦ 1) n : ℝ) * q ^ n) := by
    refine (hinj.hasProd_iff ?_).mpr hp
    intro m hm
    have hnodd : m + 1 ∉ S := fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp; omega⟩
    rw [Set.indicator_of_notMem hnodd, pow_zero, inv_one]
  convert hcomp using 1
  · ext1 k
    have hodd : 2 * k + 1 ∈ S := ⟨k, rfl⟩
    dsimp only [Function.comp_apply]; rw [Set.indicator_of_mem hodd, pow_one]
  · rw [subsetGenEval_def]
    exact tsum_congr fun n ↦ by
      rw [← weightedPartitionCountOn_odd_eq_card_odds, Combinatorics.weightedPartitionCountOn_def]

/-- Multipliability of $(1 - q^{2k+1})^{-1}$ on `|q| < 1`. -/
theorem multipliable_inv_one_sub_pow_odd {q : ℝ} (hq : |q| < 1) :
    Multipliable fun k : ℕ ↦ (1 - q ^ (2 * k + 1))⁻¹ :=
  (hasProd_subsetGenEval_odds hq).multipliable

/-- Analytic infinite product for odd-part partitions $\mathcal{O}$ on `|q| < 1`. -/
theorem subsetGenEval_odds_eq_tprod {q : ℝ} (hq : |q| < 1) :
    subsetGenEval odds q = ∏' k : ℕ, (1 - q ^ (2 * k + 1))⁻¹ :=
  (hasProd_subsetGenEval_odds hq).tprod_eq.symm

/-- Analytic Euler identity equating `subsetGenEval distincts q` and `subsetGenEval odds q`. -/
theorem subsetGenEval_distincts_eq_odds (q : ℝ) :
    subsetGenEval distincts q = subsetGenEval odds q :=
  subsetGenEval_eq_of_card_eq (fun n ↦ (euler_partition_identity n).symm) q

/-- Analytic infinite product for distinct-part partitions $\mathcal{D}$ on `|q| < 1`. -/
theorem subsetGenEval_distincts_eq_tprod {q : ℝ} (hq : |q| < 1) :
    subsetGenEval distincts q = ∏' k : ℕ, (1 + q ^ (k + 1)) := by
  have hqn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [subsetGenEval_distincts_eq_odds, subsetGenEval_odds_eq_tprod hq]
  apply mul_right_cancel₀ (TauCeti.tprod_one_sub_pow_odd_ne_zero hqn)
  rw [TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hqn,
    ← (multipliable_inv_one_sub_pow_odd hq).tprod_mul (TauCeti.multipliable_one_sub_pow_odd hqn)]
  have hfac : ∀ k : ℕ, (1 - q ^ (2 * k + 1))⁻¹ * (1 - q ^ (2 * k + 1)) = 1 := fun k ↦ by
    refine inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ ?_)
    have hlt : |q| ^ (2 * k + 1) < 1 := pow_lt_one₀ (abs_nonneg q) hq (by omega)
    rw [← abs_pow, ← h, abs_one] at hlt
    exact lt_irrefl 1 hlt
  simp [hfac]

/-! ### Part-Tuple and Multiplicity Geometric-Series Expansions -/

/-- Strictly decreasing `m`-tuples $(\lambda_1 > \cdots > \lambda_m > 0)$ of positive integers. -/
abbrev StrictlyDecPosTuple (m : ℕ) : Type :=
  {pv : Fin m → ℕ // StrictAnti pv ∧ ∀ i, 0 < pv i}

/-- `m`-tuples $[k_1, \ldots, k_m]$ of positive integer multiplicities. -/
abbrev PosMultTuple (m : ℕ) : Type :=
  {mv : Fin m → ℕ // ∀ i, 0 < mv i}

/-- Total partition weight $\sum_{i=0}^{m-1} k_i \lambda_i$ of `(pv, mv)`. -/
@[expose] def tupleWeight {m : ℕ} (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m) : ℕ :=
  ∑ i : Fin m, mv.1 i * pv.1 i

theorem tupleWeight_def {m : ℕ} (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m) :
    tupleWeight pv mv = ∑ i : Fin m, mv.1 i * pv.1 i := rfl

/-- Partition $(\lambda_1, \ldots, \lambda_m) \times [k_1, \ldots, k_m]$ of `tupleWeight pv mv`. -/
@[expose] def partitionOfTuple {m : ℕ} (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m) :
    (tupleWeight pv mv).Partition :=
  ofPartMult pv.1 mv.1 pv.2.1 pv.2.2 mv.2 rfl

theorem partitionOfTuple_def {m : ℕ} (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m) :
    partitionOfTuple pv mv = ofPartMult pv.1 mv.1 pv.2.1 pv.2.2 mv.2 rfl := rfl

@[simp]
theorem parts_partitionOfTuple {m : ℕ} (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m) :
    (partitionOfTuple pv mv).parts = ∑ i : Fin m, Multiset.replicate (mv.1 i) (pv.1 i) := rfl

@[simp]
theorem numDistinctParts_partitionOfTuple {m : ℕ} (pv : StrictlyDecPosTuple m)
    (mv : PosMultTuple m) : (partitionOfTuple pv mv).numDistinctParts = m :=
  numDistinctParts_ofPartMult pv.1 mv.1 pv.2.1 pv.2.2 mv.2 rfl

theorem largestPart_partitionOfTuple {m : ℕ} (hm : 0 < m) (pv : StrictlyDecPosTuple m)
    (mv : PosMultTuple m) : (partitionOfTuple pv mv).largestPart = pv.1 ⟨0, hm⟩ :=
  largestPart_eq_of_parts_sum pv.1 mv.1 hm pv.2.1 mv.2 rfl

theorem largestMult_partitionOfTuple {m : ℕ} (hm : 0 < m) (pv : StrictlyDecPosTuple m)
    (mv : PosMultTuple m) : largestMult (partitionOfTuple pv mv) = mv.1 ⟨0, hm⟩ :=
  largestMult_eq_of_parts_sum pv.1 mv.1 hm pv.2.1 mv.2 rfl

theorem smallestPart_partitionOfTuple {m : ℕ} (hm : 0 < m) (pv : StrictlyDecPosTuple m)
    (mv : PosMultTuple m) : (partitionOfTuple pv mv).smallestPart = pv.1 ⟨m - 1, by omega⟩ :=
  smallestPart_eq_of_parts_sum pv.1 mv.1 hm pv.2.1 mv.2 rfl

theorem smallestMult_partitionOfTuple {m : ℕ} (hm : 0 < m) (pv : StrictlyDecPosTuple m)
    (mv : PosMultTuple m) : smallestMult (partitionOfTuple pv mv) = mv.1 ⟨m - 1, by omega⟩ :=
  smallestMult_eq_of_parts_sum pv.1 mv.1 hm pv.2.1 mv.2 rfl

theorem secondLargestPart_partitionOfTuple {m : ℕ} (hm : 2 ≤ m)
    (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m)
    (h2 : 2 ≤ (partitionOfTuple pv mv).numDistinctParts) :
    secondLargestPart (partitionOfTuple pv mv) h2 = pv.1 ⟨1, hm⟩ :=
  secondLargestPart_eq_of_parts_sum pv.1 mv.1 hm pv.2.1 mv.2 rfl

theorem partAt_two_partitionOfTuple {m : ℕ} (hm : 3 ≤ m)
    (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m)
    (h3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts) :
    partAt (partitionOfTuple pv mv) ⟨2, h3⟩ = pv.1 ⟨2, hm⟩ :=
  partAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 rfl ⟨2, h3⟩

theorem penultimateMult_partitionOfTuple {m : ℕ} (hm : 2 ≤ m)
    (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m)
    (h2 : 2 ≤ (partitionOfTuple pv mv).numDistinctParts) :
    penultimateMult (partitionOfTuple pv mv) h2 = mv.1 ⟨m - 2, by omega⟩ :=
  penultimateMult_eq_of_parts_sum pv.1 mv.1 hm pv.2.1 mv.2 rfl

/-- Global bijection between `Σ n : ℕ, n.Partition` and `(m, pv, mv)`. -/
@[expose] def sigmaPartitionEquiv :
    (Σ n : ℕ, n.Partition) ≃ Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m where
  toFun x := ⟨x.2.numDistinctParts,
    (⟨partAt x.2, strictAnti_partAt x.2, partAt_pos x.2⟩, ⟨multAt x.2, multAt_pos x.2⟩)⟩
  invFun y := ⟨tupleWeight y.2.1 y.2.2, partitionOfTuple y.2.1 y.2.2⟩
  left_inv x := sigma_partition_ext (parts_eq_sum_partAt x.2).symm
  right_inv y := by
    rcases y with ⟨m, pv, mv⟩
    have hcast : ∀ {m₁ : ℕ} {pv₁ mv₁ : Fin m₁ → ℕ}
        {hp₁ : StrictAnti pv₁ ∧ ∀ i, 0 < pv₁ i} {hm₁ : ∀ i, 0 < mv₁ i} (he : m₁ = m),
        (∀ i, pv₁ i = pv.1 (Fin.cast he i)) → (∀ i, mv₁ i = mv.1 (Fin.cast he i)) →
        (⟨m₁, (⟨pv₁, hp₁⟩, ⟨mv₁, hm₁⟩)⟩ : Σ k : ℕ, StrictlyDecPosTuple k × PosMultTuple k) =
          ⟨m, (pv, mv)⟩ := by
      intro m₁ pv₁ mv₁ hp₁ hm₁ he hp hv
      subst he
      exact congrArg (Sigma.mk _) (Prod.ext (Subtype.ext (funext hp)) (Subtype.ext (funext hv)))
    exact hcast (numDistinctParts_partitionOfTuple pv mv)
      (partAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 rfl)
      (multAt_eq_of_parts_sum pv.1 mv.1 pv.2.1 mv.2 rfl)

@[simp]
theorem sigmaPartitionEquiv_symm_apply (y : Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m) :
    sigmaPartitionEquiv.symm y = ⟨tupleWeight y.2.1 y.2.2, partitionOfTuple y.2.1 y.2.2⟩ := rfl

private def posNatEquiv : {k : ℕ // 0 < k} ≃ ℕ where
  toFun k := k.1 - 1
  invFun j := ⟨j + 1, j.succ_pos⟩
  left_inv k := Subtype.ext (Nat.sub_add_cancel k.2)
  right_inv _ := rfl

private theorem summable_norm_pos_pow_mul {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : |q| < 1) :
    Summable (fun k : {k : ℕ // 0 < k} ↦ ‖q ^ (k.1 * d)‖) ∧
      (∑' k : {k : ℕ // 0 < k}, q ^ (k.1 * d)) = q ^ d / (1 - q ^ d) := by
  have hqd : ‖q ^ d‖ < 1 := by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq hd.ne'
  have hgeom_n : Summable fun j : ℕ ↦ ‖q ^ d * (q ^ d) ^ j‖ := by
    simpa only [norm_mul] using (summable_norm_iff.mpr
      (summable_geometric_of_norm_lt_one hqd)).mul_left ‖q ^ d‖
  have hrew : ∀ j : ℕ, q ^ ((j + 1) * d) = q ^ d * (q ^ d) ^ j := fun j ↦ by
    rw [Nat.add_mul, one_mul, pow_add, mul_comm j d, pow_mul, mul_comm (q ^ d)]
  have hs : Summable fun k : {k : ℕ // 0 < k} ↦ ‖q ^ (k.1 * d)‖ := by
    refine posNatEquiv.symm.summable_iff.mp (hgeom_n.congr fun j ↦ ?_)
    change ‖q ^ d * (q ^ d) ^ j‖ = ‖q ^ ((j + 1) * d)‖
    rw [hrew j]
  refine ⟨hs, ?_⟩
  rw [← posNatEquiv.symm.tsum_eq]
  have hts : (∑' j : ℕ, q ^ ((posNatEquiv.symm j).1 * d)) = ∑' j : ℕ, q ^ d * (q ^ d) ^ j :=
    tsum_congr fun j ↦ by
      change q ^ ((j + 1) * d) = q ^ d * (q ^ d) ^ j
      exact hrew j
  rw [hts, tsum_mul_left, tsum_geometric_of_norm_lt_one hqd, div_eq_mul_inv]

private def posMultConsEquiv (m : ℕ) :
    PosMultTuple (m + 1) ≃ {k : ℕ // 0 < k} × PosMultTuple m where
  toFun mv := (⟨mv.1 0, mv.2 0⟩, ⟨fun i ↦ mv.1 i.succ, fun i ↦ mv.2 i.succ⟩)
  invFun x := ⟨Fin.cons (α := fun _ : Fin (m + 1) ↦ ℕ) x.1.1 x.2.1,
    fun i ↦ Fin.cases x.1.2 x.2.2 i⟩
  left_inv mv := Subtype.ext (Fin.cons_self_tail mv.1)
  right_inv x := Prod.ext
    (Subtype.ext (Fin.cons_zero (α := fun _ : Fin (m + 1) ↦ ℕ) x.1.1 x.2.1))
    (Subtype.ext (funext fun i ↦ Fin.cons_succ (α := fun _ : Fin (m + 1) ↦ ℕ) x.1.1 x.2.1 i))

private theorem summable_and_tsum_posMultTuple_pow {m : ℕ} (pv : Fin m → ℕ) (hpv : ∀ i, 0 < pv i)
    {q : ℝ} (hq : |q| < 1) :
    (Summable fun mv : PosMultTuple m ↦ ‖q ^ (∑ i : Fin m, mv.1 i * pv i)‖) ∧
      (∑' mv : PosMultTuple m, q ^ (∑ i : Fin m, mv.1 i * pv i)) =
        ∏ i : Fin m, (q ^ pv i / (1 - q ^ pv i)) := by
  induction m with
  | zero =>
    have huniq : Unique (PosMultTuple 0) :=
      { default := ⟨Fin.elim0, fun i ↦ i.elim0⟩
        uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
    exact ⟨Summable.of_finite, by simp [tsum_fintype]⟩
  | succ m ih =>
    obtain ⟨hhead_s, hhead_t⟩ := summable_norm_pos_pow_mul (hpv 0) hq
    obtain ⟨htail_s, htail_t⟩ := ih (fun i ↦ pv i.succ) (fun i ↦ hpv i.succ)
    have hrew : ∀ x : {k : ℕ // 0 < k} × PosMultTuple m,
        q ^ (∑ i : Fin (m + 1), ((posMultConsEquiv m).symm x).1 i * pv i) =
          q ^ (x.1.1 * pv 0) * q ^ (∑ i : Fin m, x.2.1 i * pv i.succ) := fun x ↦ by
      rw [Fin.sum_univ_succ, pow_add]
      have h0 : ((posMultConsEquiv m).symm x).1 0 = x.1.1 := by
        change Fin.cons (α := fun _ : Fin (m + 1) ↦ ℕ) x.1.1 x.2.1 0 = x.1.1
        exact Fin.cons_zero _ _
      have hs : ∀ i : Fin m, ((posMultConsEquiv m).symm x).1 i.succ = x.2.1 i := fun i ↦ by
        change Fin.cons (α := fun _ : Fin (m + 1) ↦ ℕ) x.1.1 x.2.1 i.succ = x.2.1 i
        exact Fin.cons_succ _ _ i
      rw [h0]; simp_rw [hs]
    have hprod_s := hhead_s.mul_norm htail_s
    have hcomp_s : Summable fun mv : PosMultTuple (m + 1) ↦
        ‖q ^ (∑ i : Fin (m + 1), mv.1 i * pv i)‖ := by
      refine (posMultConsEquiv m).symm.summable_iff.mp (hprod_s.congr fun x ↦ ?_)
      change ‖q ^ (x.1.1 * pv 0) * q ^ (∑ i : Fin m, x.2.1 i * pv i.succ)‖ =
        ‖q ^ (∑ i : Fin (m + 1), ((posMultConsEquiv m).symm x).1 i * pv i)‖
      rw [hrew x]
    refine ⟨hcomp_s, ?_⟩
    rw [← (posMultConsEquiv m).symm.tsum_eq]
    have hts : (∑' x : {k : ℕ // 0 < k} × PosMultTuple m,
        q ^ (∑ i : Fin (m + 1), ((posMultConsEquiv m).symm x).1 i * pv i)) =
        ∑' x : {k : ℕ // 0 < k} × PosMultTuple m,
          q ^ (x.1.1 * pv 0) * q ^ (∑ i : Fin m, x.2.1 i * pv i.succ) :=
      tsum_congr hrew
    rw [hts, ← tsum_mul_tsum_of_summable_norm hhead_s htail_s, hhead_t, htail_t, Fin.prod_univ_succ]

/-- Absolute summability over `mv : PosMultTuple m` of $q^{\sum_i k_i \lambda_i}$ on `|q| < 1`. -/
theorem summable_posMultTuple_pow {m : ℕ} (pv : Fin m → ℕ) (hpv : ∀ i, 0 < pv i)
    {q : ℝ} (hq : |q| < 1) :
    Summable fun mv : PosMultTuple m ↦ q ^ (∑ i : Fin m, mv.1 i * pv i) :=
  (summable_and_tsum_posMultTuple_pow pv hpv hq).1.of_norm

/-- Geometric-series identity summing $q^{\sum_{i=1}^m k_i \lambda_i}$ over `mv : PosMultTuple m`
for fixed positive parts `pv` and `|q| < 1`. -/
theorem tsum_posMultTuple_pow {m : ℕ} (pv : Fin m → ℕ) (hpv : ∀ i, 0 < pv i)
    {q : ℝ} (hq : |q| < 1) :
    (∑' mv : PosMultTuple m, q ^ (∑ i : Fin m, mv.1 i * pv i)) =
      ∏ i : Fin m, (q ^ pv i / (1 - q ^ pv i)) :=
  (summable_and_tsum_posMultTuple_pow pv hpv hq).2

theorem summable_subtype_of_ite {α : Type*} {P : α → Prop} [DecidablePred P] {F : α → ℝ}
    (h : Summable fun a ↦ if P a then F a else 0) : Summable fun x : Subtype P ↦ F x.1 :=
  (h.comp_injective Subtype.val_injective).congr fun x ↦ ite_eq_left x.2

theorem tsum_ite_eq_tsum_subtype {α : Type*} (P : α → Prop) [DecidablePred P] (F : α → ℝ) :
    (∑' a : α, if P a then F a else 0) = ∑' x : Subtype P, F x.1 := by
  symm
  have hsupp : Function.support (fun a ↦ if P a then F a else 0) ⊆
      Set.range (Subtype.val : Subtype P → α) := by
    intro a ha; rw [Function.mem_support] at ha
    by_cases hP : P a
    · exact ⟨⟨a, hP⟩, rfl⟩
    · exact absurd (ite_eq_right hP) ha
  rw [← (Subtype.val_injective (p := P)).tsum_eq hsupp]
  exact tsum_congr fun x ↦ (ite_eq_left x.2).symm

theorem tsum_ite_congr_prop {ι : Type*} {P Q : ι → Prop} [DecidablePred P] [DecidablePred Q]
    (f : ι → ℝ) (h : ∀ i, P i ↔ Q i) :
    (∑' i, if P i then f i else 0) = ∑' i, if Q i then f i else 0 :=
  tsum_congr fun i ↦ by
    by_cases hi : P i
    · rw [ite_eq_left hi, ite_eq_left ((h i).mp hi)]
    · rw [ite_eq_right hi, ite_eq_right (fun hq ↦ hi ((h i).mpr hq))]

private theorem summable_norm_sigma_partition_pow {q : ℝ} (hq : |q| < 1) :
    Summable fun y : Σ n : ℕ, n.Partition ↦ |q| ^ y.1 := by
  rw [summable_sigma_of_nonneg fun _ ↦ pow_nonneg (abs_nonneg q) _]
  refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hqabs : abs (abs q) < 1 := by rwa [abs_abs]
  refine (summable_subsetGenEval (fun _ ↦ Finset.univ) hqabs).congr fun n ↦ ?_
  rw [tsum_fintype]
  change ((Finset.univ : Finset n.Partition).card : ℝ) * |q| ^ n = ∑ _ : n.Partition, |q| ^ n
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem summable_and_subsetGenEval_eq_tsum_tuples (S : ∀ n : ℕ, Finset n.Partition)
    (W : (Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m) → Prop) [DecidablePred W]
    (hW : ∀ m (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ W ⟨m, (pv, mv)⟩)
    {q : ℝ} (hq : |q| < 1) :
    (Summable fun x : Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m ↦
      if W x then q ^ tupleWeight x.2.1 x.2.2 else 0) ∧
    subsetGenEval S q =
      ∑' x : Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m,
        if W x then q ^ tupleWeight x.2.1 x.2.2 else 0 := by
  classical
  let g : (Σ n : ℕ, n.Partition) → ℝ := fun y ↦ if y.2 ∈ S y.1 then q ^ y.1 else 0
  have hg_norm : Summable fun y ↦ ‖g y‖ :=
    (summable_norm_sigma_partition_pow hq).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun y ↦ by
      dsimp only [g]
      split_ifs
      · rw [Real.norm_eq_abs, abs_pow]
      · rw [norm_zero]; exact pow_nonneg (abs_nonneg q) _
  have hg : Summable g := hg_norm.of_norm
  have hfg : ∀ x : Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m,
      (if W x then q ^ tupleWeight x.2.1 x.2.2 else 0) = g (sigmaPartitionEquiv.symm x) := by
    rintro ⟨m, pv, mv⟩
    dsimp only [g, sigmaPartitionEquiv_symm_apply]
    by_cases hw : W ⟨m, (pv, mv)⟩
    · rw [ite_eq_left hw, ite_eq_left ((hW m pv mv).mpr hw)]
    · rw [ite_eq_right hw, ite_eq_right (fun hm ↦ hw ((hW m pv mv).mp hm))]
  have hf := (sigmaPartitionEquiv.symm.summable_iff.mpr hg).congr fun x ↦ (hfg x).symm
  refine ⟨hf, ?_⟩
  simp_rw [hfg]
  rw [sigmaPartitionEquiv.symm.tsum_eq g, hg.tsum_sigma, subsetGenEval_def]
  refine tsum_congr fun n ↦ ?_
  dsimp only [g]
  rw [tsum_fintype, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

theorem tsum_sigma_shift_eq {m₀ : ℕ}
    (F : ∀ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m → Prop)
    (hvan : ∀ m, m < m₀ → ∀ pm, ¬ F m pm)
    [∀ m, DecidablePred (F m)] {q : ℝ} :
    (∑' m : ℕ, ∑' pm : StrictlyDecPosTuple m × PosMultTuple m,
      if F m pm then q ^ tupleWeight pm.1 pm.2 else 0) =
    ∑' k : ℕ, ∑' pm : StrictlyDecPosTuple (k + m₀) × PosMultTuple (k + m₀),
      if F (k + m₀) pm then q ^ tupleWeight pm.1 pm.2 else 0 := by
  have hsupp : Function.support
      (fun m : ℕ ↦ ∑' pm : StrictlyDecPosTuple m × PosMultTuple m,
        if F m pm then q ^ tupleWeight pm.1 pm.2 else 0) ⊆
      Set.range (fun k : ℕ ↦ k + m₀) := by
    intro m hm; rw [Function.mem_support] at hm
    by_cases hge : m₀ ≤ m
    · exact ⟨m - m₀, Nat.sub_add_cancel hge⟩
    · exfalso; apply hm
      have hz : ∀ pm, (if F m pm then q ^ tupleWeight pm.1 pm.2 else 0) = 0 :=
        fun pm ↦ ite_eq_right (hvan m (by omega) pm)
      simp [hz]
  exact ((add_left_injective m₀).tsum_eq hsupp).symm

/-- Master fixed-dimension part-tuple expansion on `|q| < 1`. -/
theorem subsetGenEval_eq_tsum_partTuple_of_dim (S : ∀ n : ℕ, Finset n.Partition) (m : ℕ)
    (P : StrictlyDecPosTuple m → Prop)
    (hdim : ∀ n (p : n.Partition), p ∈ S n → p.numDistinctParts = m)
    (hP : ∀ (pv : StrictlyDecPosTuple m) (mv : PosMultTuple m),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ P pv)
    {q : ℝ} (hq : |q| < 1) :
    (Summable fun pv : Subtype P ↦ ∏ i : Fin m, (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) ∧
      subsetGenEval S q =
        ∑' pv : Subtype P, ∏ i : Fin m, (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i)) := by
  classical
  let W : (Σ k : ℕ, StrictlyDecPosTuple k × PosMultTuple k) → Prop :=
    fun x ↦ ∃ hk : x.1 = m, P ⟨x.2.1.1 ∘ Fin.cast hk.symm,
      fun i j hij ↦ x.2.1.2.1 (by simpa using hij), fun i ↦ x.2.1.2.2 _⟩
  have hW : ∀ k (pv : StrictlyDecPosTuple k) (mv : PosMultTuple k),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ W ⟨k, (pv, mv)⟩ := by
    intro k pv mv; constructor
    · intro hmem
      have hk : k = m := by rw [← numDistinctParts_partitionOfTuple pv mv]; exact hdim _ _ hmem
      subst hk; exact ⟨rfl, (hP pv mv).mp hmem⟩
    · rintro ⟨rfl, hP'⟩; exact (hP pv mv).mpr hP'
  obtain ⟨hf, heval⟩ := summable_and_subsetGenEval_eq_tsum_tuples S W hW hq
  have hm_fac : Summable fun pm : StrictlyDecPosTuple m × PosMultTuple m ↦
      if P pm.1 then q ^ tupleWeight pm.1 pm.2 else 0 :=
    (hf.sigma_factor m).congr fun pm ↦ by dsimp only [W]; simp
  have hcol : ∀ pv : StrictlyDecPosTuple m,
      (∑' mv : PosMultTuple m, if P pv then q ^ tupleWeight pv mv else 0) =
        if P pv then ∏ i : Fin m, (q ^ pv.1 i / (1 - q ^ pv.1 i)) else 0 := fun pv ↦ by
    by_cases hPv : P pv
    · simp only [ite_eq_left hPv, tupleWeight_def]; exact tsum_posMultTuple_pow pv.1 pv.2.2 hq
    · simp [ite_eq_right hPv]
  refine ⟨summable_subtype_of_ite (hm_fac.prod.congr hcol), ?_⟩
  rw [heval, hf.tsum_sigma, tsum_eq_single m]
  · have hstep : (∑' pm : StrictlyDecPosTuple m × PosMultTuple m,
        if W ⟨m, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) =
        ∑' pm : StrictlyDecPosTuple m × PosMultTuple m,
          if P pm.1 then q ^ tupleWeight pm.1 pm.2 else 0 :=
      tsum_congr fun pm ↦ by dsimp only [W]; simp
    rw [hstep, hm_fac.tsum_prod]; simp_rw [hcol]; exact tsum_ite_eq_tsum_subtype P _
  · intro k hk
    have hzero : ∀ pm : StrictlyDecPosTuple k × PosMultTuple k,
        (if W ⟨k, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) = 0 := fun pm ↦ by
      rw [ite_eq_right]; rintro ⟨rfl, _⟩; exact hk rfl
    simp [hzero]

/-- Master shifted-dimension ($m = k + m_0$) part-tuple expansion on `|q| < 1`. -/
theorem subsetGenEval_eq_tsum_partTuple_of_dim_ge (S : ∀ n : ℕ, Finset n.Partition) (m₀ : ℕ)
    (P : ∀ k : ℕ, StrictlyDecPosTuple (k + m₀) → Prop)
    (hdim : ∀ n (p : n.Partition), p ∈ S n → m₀ ≤ p.numDistinctParts)
    (hP : ∀ k (pv : StrictlyDecPosTuple (k + m₀)) (mv : PosMultTuple (k + m₀)),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ P k pv)
    {q : ℝ} (hq : |q| < 1) :
    (∀ k : ℕ, Summable fun pv : Subtype (P k) ↦
      ∏ i : Fin (k + m₀), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) ∧
    (Summable fun k : ℕ ↦ ∑' pv : Subtype (P k),
      ∏ i : Fin (k + m₀), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) ∧
    subsetGenEval S q =
      ∑' k : ℕ, ∑' pv : Subtype (P k),
        ∏ i : Fin (k + m₀), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i)) := by
  classical
  let W : (Σ m : ℕ, StrictlyDecPosTuple m × PosMultTuple m) → Prop :=
    fun x ↦ partitionOfTuple x.2.1 x.2.2 ∈ S (tupleWeight x.2.1 x.2.2)
  obtain ⟨hf, heval⟩ := summable_and_subsetGenEval_eq_tsum_tuples S W (fun _ _ _ ↦ Iff.rfl) hq
  have hshift_s := hf.sigma.comp_injective (add_left_injective m₀)
  have hterm : ∀ k : ℕ,
      (Summable fun pv : Subtype (P k) ↦
        ∏ i : Fin (k + m₀), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) ∧
      (∑' pm : StrictlyDecPosTuple (k + m₀) × PosMultTuple (k + m₀),
        if W ⟨k + m₀, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) =
        ∑' pv : Subtype (P k), ∏ i : Fin (k + m₀), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i)) := by
    intro k
    have hk_fac : Summable fun pm : StrictlyDecPosTuple (k + m₀) × PosMultTuple (k + m₀) ↦
        if P k pm.1 then q ^ tupleWeight pm.1 pm.2 else 0 :=
      (hf.sigma_factor (k + m₀)).congr fun pm ↦ by
        dsimp only [W]
        by_cases hm : partitionOfTuple pm.1 pm.2 ∈ S (tupleWeight pm.1 pm.2)
        · rw [ite_eq_left hm, ite_eq_left ((hP k pm.1 pm.2).mp hm)]
        · rw [ite_eq_right hm, ite_eq_right (fun hp ↦ hm ((hP k pm.1 pm.2).mpr hp))]
    have hcol : ∀ pv : StrictlyDecPosTuple (k + m₀),
        (∑' mv : PosMultTuple (k + m₀), if P k pv then q ^ tupleWeight pv mv else 0) =
          if P k pv then ∏ i : Fin (k + m₀), (q ^ pv.1 i / (1 - q ^ pv.1 i)) else 0 := fun pv ↦ by
      by_cases hPv : P k pv
      · simp only [ite_eq_left hPv, tupleWeight_def]; exact tsum_posMultTuple_pow pv.1 pv.2.2 hq
      · simp [ite_eq_right hPv]
    refine ⟨summable_subtype_of_ite (hk_fac.prod.congr hcol), ?_⟩
    have hW_eq : (∑' pm : StrictlyDecPosTuple (k + m₀) × PosMultTuple (k + m₀),
        if W ⟨k + m₀, pm⟩ then q ^ tupleWeight pm.1 pm.2 else 0) =
        ∑' pm : StrictlyDecPosTuple (k + m₀) × PosMultTuple (k + m₀),
          if P k pm.1 then q ^ tupleWeight pm.1 pm.2 else 0 :=
      tsum_ite_congr_prop (fun pm : StrictlyDecPosTuple (k + m₀) × PosMultTuple (k + m₀) ↦
          q ^ tupleWeight pm.1 pm.2)
        (fun pm ↦ hP k pm.1 pm.2)
    rw [hW_eq, hk_fac.tsum_prod]; simp_rw [hcol]; exact tsum_ite_eq_tsum_subtype (P k) _
  refine ⟨fun k ↦ (hterm k).1, hshift_s.congr (fun k ↦ (hterm k).2), ?_⟩
  rw [heval, hf.tsum_sigma]
  rw [tsum_sigma_shift_eq (m₀ := m₀)
    (F := fun m (pm : StrictlyDecPosTuple m × PosMultTuple m) ↦
      partitionOfTuple pm.1 pm.2 ∈ S (tupleWeight pm.1 pm.2))
    (fun m hm pm hmem ↦ by
      have hdim_m := hdim _ _ hmem
      have hnd : (partitionOfTuple pm.1 pm.2).numDistinctParts = m :=
        numDistinctParts_partitionOfTuple pm.1 pm.2
      omega) (q := q)]
  exact tsum_congr fun k ↦ (hterm k).2

/-! #### Fixed-Dimension, Triangle, and Cylinder Part-Tuple Expansions (`main.tex` 1055–1080) -/

/-- Generating-function expansion for $\mathcal{P}_N$ on `|q| < 1`. -/
theorem subsetGenEval_distinctPartSizes (N : ℕ) {q : ℝ} (hq : |q| < 1) :
    (Summable fun pv : StrictlyDecPosTuple N ↦
      ∏ i : Fin N, (q ^ pv.1 i / (1 - q ^ pv.1 i))) ∧
    subsetGenEval (fun n ↦ distinctPartSizes n N) q =
      ∑' pv : StrictlyDecPosTuple N, ∏ i : Fin N, (q ^ pv.1 i / (1 - q ^ pv.1 i)) := by
  let P : StrictlyDecPosTuple N → Prop := fun _ ↦ True
  obtain ⟨hs, heq⟩ := subsetGenEval_eq_tsum_partTuple_of_dim
    (fun n ↦ distinctPartSizes n N) N P
    (fun _ _ hp ↦ mem_distinctPartSizes.mp hp) (fun pv mv ↦ by simp [P, mem_distinctPartSizes]) hq
  let f : StrictlyDecPosTuple N → ℝ := fun pv ↦ ∏ i : Fin N, (q ^ pv.1 i / (1 - q ^ pv.1 i))
  let e : StrictlyDecPosTuple N ≃ Subtype P :=
    { toFun := fun pv ↦ ⟨pv, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hs' : Summable f := (hs.comp_injective e.injective).congr fun _ ↦ rfl
  refine ⟨hs', ?_⟩
  rw [heq]
  exact (Equiv.tsum_eq e (fun x : Subtype P ↦ f x.1)).symm

private def strictlyDecPosTupleOneEquiv : StrictlyDecPosTuple 1 ≃ ℕ where
  toFun pv := pv.1 0 - 1
  invFun m := ⟨fun _ ↦ m + 1, ⟨fun i j hij ↦ absurd hij (by omega), fun _ ↦ m.succ_pos⟩⟩
  left_inv pv := by
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
    exact Nat.sub_add_cancel (pv.2.2 0)
  right_inv _ := rfl

/-- Lambert geometric-series expansion of $\mathcal{P}_1$ on `|q| < 1`. -/
theorem subsetGenEval_distinctPartSizes_one_eq_tsum_geom {q : ℝ} (hq : |q| < 1) :
    subsetGenEval (fun n ↦ distinctPartSizes n 1) q =
      ∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1)) := by
  rw [(subsetGenEval_distinctPartSizes 1 hq).2, ← strictlyDecPosTupleOneEquiv.symm.tsum_eq]
  exact tsum_congr fun m ↦ by rw [Fin.prod_univ_one]; rfl

private theorem tri_part_iff {m : ℕ} (pv : StrictlyDecPosTuple (m + 2)) (mv : PosMultTuple (m + 2))
    (R : ℕ → ℕ → ℕ → Prop) :
    (∃ hp : 2 ≤ (partitionOfTuple pv mv).numDistinctParts,
      R (partitionOfTuple pv mv).largestPart (secondLargestPart (partitionOfTuple pv mv) hp)
        (partitionOfTuple pv mv).smallestPart) ↔
      R (pv.1 0) (pv.1 1) (pv.1 (Fin.last (m + 1))) := by
  have h2 : 2 ≤ (partitionOfTuple pv mv).numDistinctParts := by simp
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨h2, ?_⟩⟩
  · rwa [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
      smallestPart_partitionOfTuple (by omega)] at h
  · rwa [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
      smallestPart_partitionOfTuple (by omega)]

/-- Generating-function expansion for $\triangle_0$ on `|q| < 1`. -/
theorem subsetGenEval_triangle0_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangle0 q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 1))},
        ∏ i : Fin (m + 2), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i)) :=
  (subsetGenEval_eq_tsum_partTuple_of_dim_ge triangle0 2
    (fun m pv ↦ pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 1)))
    (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_triangle0 hp)
    (fun _ pv mv ↦ mem_triangle0.trans (tri_part_iff pv mv fun a b c ↦ a < b + c)) hq).2.2

/-- Generating-function expansion for $\triangle_1$ on `|q| < 1`. -/
theorem subsetGenEval_triangle1_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangle1 q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 1 + pv.1 (Fin.last (m + 1)) < pv.1 0},
        ∏ i : Fin (m + 2), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i)) :=
  (subsetGenEval_eq_tsum_partTuple_of_dim_ge triangle1 2
    (fun m pv ↦ pv.1 1 + pv.1 (Fin.last (m + 1)) < pv.1 0)
    (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_triangle1 hp)
    (fun _ pv mv ↦ mem_triangle1.trans (tri_part_iff pv mv fun a b c ↦ b + c < a)) hq).2.2

/-- Generating-function expansion for $\triangle_D$ on `|q| < 1`. -/
theorem subsetGenEval_triangleD_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangleD q =
      ∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 2) //
          pv.1 0 = pv.1 1 + pv.1 (Fin.last (m + 1))},
        ∏ i : Fin (m + 2), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i)) :=
  (subsetGenEval_eq_tsum_partTuple_of_dim_ge triangleD 2
    (fun m pv ↦ pv.1 0 = pv.1 1 + pv.1 (Fin.last (m + 1)))
    (fun _ _ hp ↦ two_le_numDistinctParts_of_mem_triangleD hp)
    (fun _ pv mv ↦ mem_triangleD.trans (tri_part_iff pv mv fun a b c ↦ a = b + c)) hq).2.2

theorem split_dim_three_two (S : ∀ n : ℕ, Finset n.Partition)
    (hS : ∀ n, S n ⊆ distinctPartSizesGe n 2) {q : ℝ} (hq : |q| < 1) :
    subsetGenEval S q =
      subsetGenEval (fun n ↦ S n ∩ distinctPartSizesGe n 3) q +
        subsetGenEval (fun n ↦ S n ∩ distinctPartSizes n 2) q := by
  have hunion : S = fun n ↦ (S n ∩ distinctPartSizesGe n 3) ∪ (S n ∩ distinctPartSizes n 2) := by
    ext n p
    simp only [Finset.mem_union, Finset.mem_inter, mem_distinctPartSizesGe, mem_distinctPartSizes]
    refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp⟩
    have h2 := mem_distinctPartSizesGe.mp (hS n hp)
    rcases Nat.eq_or_lt_of_le h2 with heq | hlt
    · exact Or.inr ⟨hp, heq.symm⟩
    · exact Or.inl ⟨hp, hlt⟩
  have hdisj : ∀ n, Disjoint (S n ∩ distinctPartSizesGe n 3) (S n ∩ distinctPartSizes n 2) := by
    intro n; rw [Finset.disjoint_left]; intro p h1 h2
    have hge := mem_distinctPartSizesGe.mp (Finset.mem_inter.mp h1).2
    have heq := mem_distinctPartSizes.mp (Finset.mem_inter.mp h2).2
    omega
  conv_lhs => rw [hunion]
  exact subsetGenEval_union_disjoint hdisj hq

private theorem split_cylinder_partTuple (S : ∀ n : ℕ, Finset n.Partition)
    (hS : ∀ n, S n ⊆ distinctPartSizesGe n 2)
    (P₃ : ∀ m : ℕ, StrictlyDecPosTuple (m + 3) → Prop)
    (P₂ : StrictlyDecPosTuple 2 → Prop)
    (hP₃ : ∀ m (pv : StrictlyDecPosTuple (m + 3)) (mv : PosMultTuple (m + 3)),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ P₃ m pv)
    (hP₂ : ∀ (pv : StrictlyDecPosTuple 2) (mv : PosMultTuple 2),
      partitionOfTuple pv mv ∈ S (tupleWeight pv mv) ↔ P₂ pv)
    {q : ℝ} (hq : |q| < 1) :
    subsetGenEval S q =
      (∑' m : ℕ, ∑' pv : Subtype (P₃ m),
        ∏ i : Fin (m + 3), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) +
      ∑' pv : Subtype P₂,
        (q ^ pv.1.1 0 / (1 - q ^ pv.1.1 0)) * (q ^ pv.1.1 1 / (1 - q ^ pv.1.1 1)) := by
  rw [split_dim_three_two S hS hq]
  have h3 := (subsetGenEval_eq_tsum_partTuple_of_dim_ge
    (fun n ↦ S n ∩ distinctPartSizesGe n 3) 3 P₃
    (fun _ _ hp ↦ mem_distinctPartSizesGe.mp (Finset.mem_inter.mp hp).2)
    (fun m pv mv ↦ by
      rw [Finset.mem_inter, mem_distinctPartSizesGe, numDistinctParts_partitionOfTuple,
        and_iff_left (by omega), hP₃ m pv mv]) hq).2.2
  have h2 := (subsetGenEval_eq_tsum_partTuple_of_dim
    (fun n ↦ S n ∩ distinctPartSizes n 2) 2 P₂
    (fun _ _ hp ↦ mem_distinctPartSizes.mp (Finset.mem_inter.mp hp).2)
    (fun pv mv ↦ by
      rw [Finset.mem_inter, mem_distinctPartSizes, numDistinctParts_partitionOfTuple,
        and_iff_left rfl, hP₂ pv mv]) hq).2
  rw [h3, h2]
  exact congrArg _ (tsum_congr fun pv ↦ Fin.prod_univ_two _)

private theorem cyl0_part3_iff {m : ℕ} (pv : StrictlyDecPosTuple (m + 3))
    (mv : PosMultTuple (m + 3)) (R : ℕ → ℕ → ℕ → ℕ → Prop) :
    ((∃ hp3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts,
        (partitionOfTuple pv mv).largestPart <
          secondLargestPart (partitionOfTuple pv mv) (by omega) +
            (partitionOfTuple pv mv).smallestPart ∧
          R (partitionOfTuple pv mv).largestPart
            (secondLargestPart (partitionOfTuple pv mv) (by omega))
            (partAt (partitionOfTuple pv mv) ⟨2, hp3⟩)
            (partitionOfTuple pv mv).smallestPart) ∨
      (∃ hp2 : (partitionOfTuple pv mv).numDistinctParts = 2,
        (partitionOfTuple pv mv).largestPart <
          2 * secondLargestPart (partitionOfTuple pv mv) hp2.ge ∧
          R (partitionOfTuple pv mv).largestPart
            (secondLargestPart (partitionOfTuple pv mv) hp2.ge) 0 0)) ↔
    pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 2)) ∧
      R (pv.1 0) (pv.1 1) (pv.1 2) (pv.1 (Fin.last (m + 2))) := by
  have h3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts := by simp
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨h3, ?_⟩⟩
  · rcases h with ⟨_, h1, h2⟩ | ⟨hp2, _⟩
    · rw [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
        smallestPart_partitionOfTuple (by omega)] at h1
      rw [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
        partAt_two_partitionOfTuple (by omega), smallestPart_partitionOfTuple (by omega)] at h2
      exact ⟨h1, h2⟩
    · simp at hp2
  · rw [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega),
      smallestPart_partitionOfTuple (by omega), partAt_two_partitionOfTuple (by omega)]
    exact ⟨h1, h2⟩

private theorem cyl_part2_iff (pv : StrictlyDecPosTuple 2) (mv : PosMultTuple 2)
    (P₃ : ∀ _ : 3 ≤ (partitionOfTuple pv mv).numDistinctParts, Prop) (R : ℕ → ℕ → Prop) :
    ((∃ hp3 : 3 ≤ (partitionOfTuple pv mv).numDistinctParts, P₃ hp3) ∨
      (∃ hp2 : (partitionOfTuple pv mv).numDistinctParts = 2,
        R (partitionOfTuple pv mv).largestPart
          (secondLargestPart (partitionOfTuple pv mv) hp2.ge))) ↔ R (pv.1 0) (pv.1 1) := by
  have h2 : (partitionOfTuple pv mv).numDistinctParts = 2 := by simp
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨h2, ?_⟩⟩
  · rcases h with ⟨hp3, _⟩ | ⟨_, h1⟩
    · simp at hp3
    · rwa [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega)]
        at h1
  · rwa [largestPart_partitionOfTuple (by omega), secondLargestPart_partitionOfTuple (by omega)]

/-- Generating-function expansion for $\triangle_{00}$. -/
theorem subsetGenEval_triangle00_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangle00 q =
      (∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 3) //
          pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 2)) ∧
            2 * pv.1 1 < pv.1 0 + pv.1 2},
        ∏ i : Fin (m + 3), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) +
      ∑' pv : {pv : StrictlyDecPosTuple 2 //
          pv.1 0 < 2 * pv.1 1 ∧ 3 * pv.1 1 < 2 * pv.1 0},
        (q ^ pv.1.1 0 / (1 - q ^ pv.1.1 0)) * (q ^ pv.1.1 1 / (1 - q ^ pv.1.1 1)) := by
  refine split_cylinder_partTuple triangle00
    (fun n ↦ (triangle00_subset_triangle0 n).trans (Finset.filter_subset _ _)) _ _
    (fun m pv mv ↦ mem_triangle00_iff.trans ?_) (fun pv mv ↦ mem_triangle00_iff.trans ?_) hq
  · simpa using cyl0_part3_iff pv mv fun a b c _ ↦ 2 * b < a + c
  · exact cyl_part2_iff pv mv _ fun a b ↦ a < 2 * b ∧ 3 * b < 2 * a

/-- Generating-function expansion for $\triangle_{01}$. -/
theorem subsetGenEval_triangle01_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangle01 q =
      (∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 3) //
          pv.1 0 < pv.1 1 + pv.1 (Fin.last (m + 2)) ∧
            pv.1 0 + pv.1 2 < 2 * pv.1 1},
        ∏ i : Fin (m + 3), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) +
      ∑' pv : {pv : StrictlyDecPosTuple 2 //
          pv.1 0 < 2 * pv.1 1 ∧ 2 * pv.1 0 < 3 * pv.1 1},
        (q ^ pv.1.1 0 / (1 - q ^ pv.1.1 0)) * (q ^ pv.1.1 1 / (1 - q ^ pv.1.1 1)) := by
  refine split_cylinder_partTuple triangle01
    (fun n ↦ (triangle01_subset_triangle0 n).trans (Finset.filter_subset _ _)) _ _
    (fun m pv mv ↦ mem_triangle01_iff.trans ?_) (fun pv mv ↦ mem_triangle01_iff.trans ?_) hq
  · simpa using cyl0_part3_iff pv mv fun a b c _ ↦ a + c < 2 * b
  · exact cyl_part2_iff pv mv _ fun a b ↦ a < 2 * b ∧ 2 * a < 3 * b

/-- Generating-function expansion for $\triangle_{10}$. -/
theorem subsetGenEval_triangle10_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangle10 q =
      (∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 3) //
          pv.1 1 + pv.1 (Fin.last (m + 2)) < pv.1 0 ∧
            pv.1 0 < pv.1 1 + 2 * pv.1 (Fin.last (m + 2))},
        ∏ i : Fin (m + 3), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) +
      ∑' pv : {pv : StrictlyDecPosTuple 2 //
          2 * pv.1 1 < pv.1 0 ∧ pv.1 0 < 3 * pv.1 1},
        (q ^ pv.1.1 0 / (1 - q ^ pv.1.1 0)) * (q ^ pv.1.1 1 / (1 - q ^ pv.1.1 1)) := by
  refine split_cylinder_partTuple triangle10
    (fun n ↦ (triangle10_subset_triangle1 n).trans (Finset.filter_subset _ _)) _ _
    (fun m pv mv ↦ ?_) (fun pv mv ↦ mem_triangle10_iff.trans ?_) hq
  · rw [mem_triangle10_iff_ge_two]
    simpa [Fin.last] using tri_part_iff (m := m + 1) pv mv fun a b c ↦ b + c < a ∧ a < b + 2 * c
  · exact cyl_part2_iff pv mv _ fun a b ↦ 2 * b < a ∧ a < 3 * b

/-- Generating-function expansion for $\triangle_{11}$. -/
theorem subsetGenEval_triangle11_eq_tsum {q : ℝ} (hq : |q| < 1) :
    subsetGenEval triangle11 q =
      (∑' m : ℕ, ∑' pv : {pv : StrictlyDecPosTuple (m + 3) //
          pv.1 1 + 2 * pv.1 (Fin.last (m + 2)) < pv.1 0},
        ∏ i : Fin (m + 3), (q ^ pv.1.1 i / (1 - q ^ pv.1.1 i))) +
      ∑' pv : {pv : StrictlyDecPosTuple 2 // 3 * pv.1 1 < pv.1 0},
        (q ^ pv.1.1 0 / (1 - q ^ pv.1.1 0)) * (q ^ pv.1.1 1 / (1 - q ^ pv.1.1 1)) := by
  refine split_cylinder_partTuple triangle11
    (fun n ↦ (triangle11_subset_triangle1 n).trans (Finset.filter_subset _ _)) _ _
    (fun m pv mv ↦ ?_) (fun pv mv ↦ mem_triangle11_iff.trans ?_) hq
  · rw [mem_triangle11_iff_ge_two]
    simpa [Fin.last] using tri_part_iff (m := m + 1) pv mv fun a b c ↦ b + 2 * c < a
  · exact cyl_part2_iff pv mv _ fun a b ↦ 3 * b < a

end Papers.arxiv_2212_02369
