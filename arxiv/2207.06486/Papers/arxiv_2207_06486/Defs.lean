module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lang, Hamilton Wan, Nancy Xu,
   "Distributions of hook lengths divisible by two or three", arXiv:2207.06486,
   https://arxiv.org/abs/2207.06486, DOI: https://doi.org/10.1016/j.jnt.2022.11.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Partition.Boltzmann
public import PaperLib.Combinatorics.Young.HookDivisibility
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.CharFun

/-!
# Shared Definitions for Hook-Length Distributions Divisible by Two or Three

This module defines the enumerative, analytic, and probabilistic objects studied in Lang–Wan–Xu
(`arXiv:2207.06486v2`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Colored partition counts, $3$-core Legendre character sums, and generating functions**:
   `twoColoredCount` ($a(m)$), `threeColoredCount` ($b(m)$), `threeCoreCharSum` ($c(k)$),
   `card_coloredPartition_eq_tuple`, `tsum_coloredPartition_gf`, `hookDivGenFun` ($G_t(x; q)$)
   with its bivariate series expansions, and `examplePartition14` ($\lambda = (6, 4, 3, 1)$).
2. **Uniform partition random variables and cumulative distribution function**:
   `hookDivRV` ($\hat{Y}_t(n)$), `normalizedHookDivRV` ($\widetilde{Y}_t(n)$),
   `uniformMeasure_hookDivCount_eq`, `integral_cexp_mul_hookDivRV`, and `hookDivCDF` ($F_t(y, n)$)
   with finite-sum evaluation `hookDivCDF_eq_sum`.
3. **Limiting Gamma parameters, scaled mass functions, support lattices, and local limit bridge**:
   `gammaShape` ($k(t)$), `gammaScale` ($\theta(t)$), `gammaRate` ($r(t)$), `limitingGammaMeasure`
   and `charFun_limitingGammaMeasure`, `limitingGammaPDF` ($g_t(x)$), `scaledSupportDomain`
   ($\mathcal{S}_{t; n}$), `scaledSupportIndex`, `normalizedHookDivPMF` ($\widetilde{f}_{t; n}$),
   `scaledHookDivPMF` ($f_{t; n}$), moment and shift sequences (`hookDivMean`, `hookDivVar`,
   `approxMean`, `approxModeFormula`, `approxStd`, `approxVar`, `cdfShiftArg`), and
   `hookLengthLocalLimitConjecture_iff_scaledHookDivPMF`.

## Main declarations

- Enumerative and generating-function bridges: `twoColoredCount`, `threeColoredCount`,
  `threeCoreCharSum`, `card_coloredPartition_eq_tuple`, `tsum_coloredPartition_gf`,
  `hookDivGenFun`, `hookDivGenFun_eq_tsum`, `examplePartition14`,
  `examplePartition14_hookLength_rows`, `examplePartition14_hookDivCount_two`,
  `examplePartition14_hookDivCount_three`.
- Random variables and CDF on `Nat.Partition n`: `hookDivRV`, `normalizedHookDivRV`,
  `uniformMeasure_hookDivCount_eq`, `hookDivCDF`, `hookDivCDF_eq_sum`.
- Gamma parameters, support lattice, and scaled PMF: `gammaShape`, `gammaScale`, `gammaRate`,
  `limitingGammaMeasure`, `charFun_limitingGammaMeasure`, `limitingGammaPDF`,
  `scaledSupportDomain`, `scaledSupportIndex`, `normalizedHookDivPMF`, `scaledHookDivPMF`,
  `hookDivMean`, `hookDivVar`, `approxMean`, `approxModeFormula`, `approxStd`, `approxVar`,
  `cdfShiftArg`, `hookLengthLocalLimitConjecture_iff_scaledHookDivPMF`.

## Source correspondence

Source file: `hooklengthdistributionsv2.tex`
(`arXiv:2207.06486v2`):
- `\label{fig:young_diagram_example}` (lines 152–164): `examplePartition14`,
  `examplePartition14_hookLength_rows`, `examplePartition14_hookDivCount_two`,
  `examplePartition14_hookDivCount_three`.
- `\label{sec:intro}` (lines 180–209) and `\label{intro_thm:convergence_in_distribution}`
  (lines 375–388): `hookDivRV`, `normalizedHookDivRV`, `gammaShape`, `gammaScale`, `gammaRate`,
  `limitingGammaMeasure`, `limitingGammaPDF`, `scaledSupportDomain`, `scaledSupportIndex`,
  `normalizedHookDivPMF`, `scaledHookDivPMF`, `hookDivCDF`, `hookDivMean`, `hookDivVar`,
  `approxMean`, `approxModeFormula`, `approxStd`, `approxVar`, `cdfShiftArg`.
- `\label{generating_function}` (line 416), `\label{eqn:probability}` (line 417), and
  `\label{eqn:tcolored_gf}` (lines 420–426): `hookDivGenFun`, `hookDivGenFun_eq_tsum`,
  `hookDivGenFun_eq_tsum_eval_hookDivPoly`, `hookDivGenFun_eq_tsum_inner`,
  `hookDivGenFun_eq_tsum_tsum`, `uniformMeasure_hookDivCount_eq`,
  `card_coloredPartition_eq_tuple`, `tsum_coloredPartition_gf`.
- `\label{prop:explicit_coefficients_t_2}` (line 433) and `\label{prop:explicit_coefficients_t_3}`
  (line 503): `twoColoredCount`, `threeColoredCount`, `threeCoreCharSum`,
  `natCast_numPCorePartitions_three_eq_threeCoreCharSum`.
- `\label{sec:conj}` (line 663): `hookLengthLocalLimitConjecture_iff_scaledHookDivPMF`,
  `exists_tendsto_scaledSupportDomain`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2207_06486

/-! ### Colored partition counts, $3$-core character sums, and generating functions -/

/-- The $2$-colored partition count $a(m) = p_{(2)}(m)$. -/
noncomputable def twoColoredCount (m : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (fun _ ↦ 2) m

theorem twoColoredCount_def :
    twoColoredCount = Combinatorics.weightedPartitionCount (fun _ ↦ 2) := by rfl

@[simp, grind =] theorem twoColoredCount_apply (m : ℕ) :
    twoColoredCount m = Combinatorics.weightedPartitionCount (fun _ ↦ 2) m := by rfl

/-- Every $2$-colored partition count $a(m)$ is strictly positive. -/
theorem twoColoredCount_pos (m : ℕ) : 0 < twoColoredCount m :=
  Combinatorics.weightedPartitionCount_pos (by decide) m

/-- Every $2$-colored partition count $a(m)$ is nonzero. -/
theorem twoColoredCount_ne_zero (m : ℕ) : twoColoredCount m ≠ 0 := (twoColoredCount_pos m).ne'

/-- The $3$-colored partition count $b(m) = p_{(3)}(m)$. -/
noncomputable def threeColoredCount (m : ℕ) : ℕ :=
  Combinatorics.weightedPartitionCount (fun _ ↦ 3) m

theorem threeColoredCount_def :
    threeColoredCount = Combinatorics.weightedPartitionCount (fun _ ↦ 3) := by rfl

@[simp, grind =] theorem threeColoredCount_apply (m : ℕ) :
    threeColoredCount m = Combinatorics.weightedPartitionCount (fun _ ↦ 3) m := by rfl

/-- Every $3$-colored partition count $b(m)$ is strictly positive. -/
theorem threeColoredCount_pos (m : ℕ) : 0 < threeColoredCount m :=
  Combinatorics.weightedPartitionCount_pos (by decide) m

/-- Every $3$-colored partition count $b(m)$ is nonzero. -/
theorem threeColoredCount_ne_zero (m : ℕ) : threeColoredCount m ≠ 0 :=
  (threeColoredCount_pos m).ne'

/-- The Legendre divisor-sum $c(k) = \sum_{d \mid 3k + 1} \left(\frac{d}{3}\right)$ governing the
number of $3$-core partitions of $k$. -/
def threeCoreCharSum (k : ℕ) : ℤ := ∑ d ∈ (3 * k + 1).divisors, legendreSym 3 d

theorem threeCoreCharSum_def :
    threeCoreCharSum = fun k : ℕ ↦ ∑ d ∈ (3 * k + 1).divisors, legendreSym 3 d := by rfl

@[simp, grind =] theorem threeCoreCharSum_apply (k : ℕ) :
    threeCoreCharSum k = ∑ d ∈ (3 * k + 1).divisors, legendreSym 3 d := by rfl

/-- The integer cast of the $3$-core partition count $c_3(k)$ equals `threeCoreCharSum k`. -/
theorem natCast_numPCorePartitions_three_eq_threeCoreCharSum (k : ℕ) :
    (Nat.Partition.numPCorePartitions 3 k : ℤ) = threeCoreCharSum k :=
  Nat.Partition.numPCorePartitions_three_eq_sum_legendreSym k

/-- For every $k \in \mathbb{N}$, the Legendre divisor sum `threeCoreCharSum k` is nonnegative. -/
theorem threeCoreCharSum_nonneg (k : ℕ) : 0 ≤ threeCoreCharSum k := by
  rw [← natCast_numPCorePartitions_three_eq_threeCoreCharSum]; exact Int.natCast_nonneg _

/-- `threeCoreCharSum k` vanishes if and only if there are no $3$-core partitions of $k$. -/
theorem threeCoreCharSum_eq_zero_iff (k : ℕ) :
    threeCoreCharSum k = 0 ↔ Nat.Partition.numPCorePartitions 3 k = 0 := by
  rw [← natCast_numPCorePartitions_three_eq_threeCoreCharSum, Int.natCast_eq_zero]

/-- Small-argument benchmark values $c(0) = 1$, $c(1) = 1$, and $c(2) = 2$ of
`threeCoreCharSum`. -/
theorem threeCoreCharSum_small_values :
    threeCoreCharSum 0 = 1 ∧ threeCoreCharSum 1 = 1 ∧ threeCoreCharSum 2 = 2 := by
  simp only [threeCoreCharSum_apply]; decide

/-- The cardinality of $t$-colored partitions of $n$ equals the cardinality of ordered $t$-tuples
of Young diagrams of total weight $n$. -/
theorem card_coloredPartition_eq_tuple (t n : ℕ) :
    Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ t) n) =
      Nat.card {ν : Fin t → YoungDiagram // ∑ r : Fin t, (ν r).card = n} := by
  rw [Combinatorics.card_coloredPartition,
    YoungDiagram.natCard_tuple_sum_card_eq_weightedPartitionCount]

/-- Complex analytic generating function for $t$-colored partition counts on the open unit disk:
$\sum_{m = 0}^\infty p_{(t)}(m)\, y^m = \prod_{m = 0}^\infty ((1 - y^{m + 1})^t)^{-1}$ for
$\lVert y \rVert < 1$. -/
theorem tsum_coloredPartition_gf (t : ℕ) {y : ℂ} (hy : ‖y‖ < 1) :
    (∑' m : ℕ, (Combinatorics.weightedPartitionCount (fun _ ↦ t) m : ℂ) * y ^ m) =
      ∏' m : ℕ, ((1 - y ^ (m + 1)) ^ t)⁻¹ :=
  Combinatorics.tsum_complex_weightedPartitionCount_eq_tprod
    (Combinatorics.hasPolyWeightGrowth_const t) hy

/-- Evaluating `Nat.Partition.hookDivPoly R t n` at `x` for $1 \le t$ expands as the finite sum
$\sum_{m = 0}^{\lfloor n / t \rfloor} p_t(m, n)\, x^m$. -/
theorem eval_hookDivPoly_eq_sum_range {R : Type*} [Semiring R] {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (x : R) :
    Polynomial.eval x (Nat.Partition.hookDivPoly R t n) =
      ∑ m ∈ Finset.range (n / t + 1),
        (Nat.Partition.numPartitionsWithHookDivCount t m n : R) * x ^ m := by
  rw [Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (Nat.Partition.natDegree_hookDivPoly_le ht n))]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.Partition.coeff_hookDivPoly]

/-- Over a topological semiring, the inner series $\sum_{m = 0}^\infty p_t(m, n) x^m$ equals
`Polynomial.eval x (Nat.Partition.hookDivPoly R t n)` for $1 \le t$. -/
theorem tsum_numPartitionsWithHookDivCount_mul_pow {R : Type*} [Semiring R] [TopologicalSpace R]
    {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (x : R) :
    (∑' m : ℕ, (Nat.Partition.numPartitionsWithHookDivCount t m n : R) * x ^ m) =
      Polynomial.eval x (Nat.Partition.hookDivPoly R t n) := by
  rw [eval_hookDivPoly_eq_sum_range ht n x, tsum_eq_sum]; intro m hm
  have hgt : n / t < m := by simpa [Finset.mem_range] using hm
  have hlt : n < t * m := by
    by_contra! hle
    have : m ≤ n / t := (Nat.le_div_iff_mul_le ht).mpr (by rwa [mul_comm])
    omega
  rw [Nat.Partition.numPartitionsWithHookDivCount_eq_zero_of_lt ht hlt, Nat.cast_zero, zero_mul]

/-- Han's bivariate infinite product $G_t(x; q) = \prod_{n = 0}^\infty
\frac{(1 - q^{t(n + 1)})^t}{(1 - (x q^t)^{n + 1})^t (1 - q^{n + 1})}$ for $t$-divisible hook
lengths. -/
noncomputable def hookDivGenFun (t : ℕ) (x q : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t / ((1 - (x * q ^ t) ^ (n + 1)) ^ t * (1 - q ^ (n + 1)))

theorem hookDivGenFun_def :
    hookDivGenFun = fun (t : ℕ) (x q : ℂ) ↦
      ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t /
        ((1 - (x * q ^ t) ^ (n + 1)) ^ t * (1 - q ^ (n + 1))) := by rfl

@[simp, grind =] theorem hookDivGenFun_apply (t : ℕ) (x q : ℂ) :
    hookDivGenFun t x q =
      ∏' n : ℕ, (1 - q ^ (t * (n + 1))) ^ t /
        ((1 - (x * q ^ t) ^ (n + 1)) ^ t * (1 - q ^ (n + 1))) := by rfl

/-- Polynomial-evaluation power-series expansion of `hookDivGenFun` for $1 \le t$,
$\lVert q \rVert < 1$, and $\lVert x q^t \rVert < 1$. -/
theorem hookDivGenFun_eq_tsum_eval_hookDivPoly {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    hookDivGenFun t x q =
      ∑' n : ℕ, Polynomial.eval x (Nat.Partition.hookDivPoly ℂ t n) * q ^ n := by
  rw [hookDivGenFun_apply, Nat.Partition.tsum_eval_hookDivPoly_eq_tprod ht hq hxq]

/-- Finite-inner-sum bivariate expansion of `hookDivGenFun` for $1 \le t$, $\lVert q \rVert < 1$,
and $\lVert x q^t \rVert < 1$. -/
theorem hookDivGenFun_eq_tsum {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    hookDivGenFun t x q =
      ∑' n : ℕ, (∑ m ∈ Finset.range (n / t + 1),
        (Nat.Partition.numPartitionsWithHookDivCount t m n : ℂ) * x ^ m) * q ^ n := by
  rw [hookDivGenFun_eq_tsum_eval_hookDivPoly ht hq hxq]
  exact tsum_congr fun n ↦ by rw [eval_hookDivPoly_eq_sum_range ht n x]

/-- Inner-`tsum` bivariate expansion $G_t(x; q) = \sum_{n = 0}^\infty \left(\sum_{m = 0}^\infty
p_t(m, n)\, x^m\right) q^n$ for $1 \le t$, $\lVert q \rVert < 1$, and $\lVert x q^t \rVert < 1$.
-/
theorem hookDivGenFun_eq_tsum_inner {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    hookDivGenFun t x q =
      ∑' n : ℕ, (∑' m : ℕ, (Nat.Partition.numPartitionsWithHookDivCount t m n : ℂ) * x ^ m) *
        q ^ n := by
  rw [hookDivGenFun_eq_tsum_eval_hookDivPoly ht hq hxq]
  exact tsum_congr fun n ↦ by rw [tsum_numPartitionsWithHookDivCount_mul_pow ht n x]

/-- Double-`tsum` bivariate expansion $G_t(x; q) = \sum_{n = 0}^\infty \sum_{m = 0}^\infty
p_t(m, n)\, x^m q^n$ for $1 \le t$, $\lVert q \rVert < 1$, and $\lVert x q^t \rVert < 1$. -/
theorem hookDivGenFun_eq_tsum_tsum {t : ℕ} (ht : 1 ≤ t) {x q : ℂ} (hq : ‖q‖ < 1)
    (hxq : ‖x * q ^ t‖ < 1) :
    hookDivGenFun t x q =
      ∑' n : ℕ, ∑' m : ℕ,
        (Nat.Partition.numPartitionsWithHookDivCount t m n : ℂ) * x ^ m * q ^ n := by
  rw [hookDivGenFun_eq_tsum ht hq hxq]; refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_mul, tsum_eq_sum]; intro m hm
  have hgt : n / t < m := by simpa [Finset.mem_range] using hm
  have hlt : n < t * m := by
    by_contra! hle
    have : m ≤ n / t := (Nat.le_div_iff_mul_le ht).mpr (by rwa [mul_comm])
    omega
  rw [Nat.Partition.numPartitionsWithHookDivCount_eq_zero_of_lt ht hlt, Nat.cast_zero, zero_mul,
    zero_mul]

/-! ### Introductory Young diagram example $\lambda = (6, 4, 3, 1) \vdash 14$ -/

private def exampleDiagram14 : YoungDiagram := YoungDiagram.ofRowLens [6, 4, 3, 1] (by decide)

/-- The integer partition $\lambda = (6, 4, 3, 1)$ of $14$. -/
def examplePartition14 : (14 : ℕ).Partition := exampleDiagram14.toPartition (by decide)

/-- The parts of `examplePartition14` are $\{6, 4, 3, 1\}$. -/
theorem examplePartition14_parts : examplePartition14.parts = ([6, 4, 3, 1] : List ℕ) := by
  rw [examplePartition14, YoungDiagram.toPartition_parts, exampleDiagram14,
    YoungDiagram.rowLens_ofRowLens_eq_self (by decide)]

private theorem examplePartition14_rowLen (i : ℕ) :
    (YoungDiagram.ofPartition examplePartition14).rowLen i = [6, 4, 3, 1].getD i 0 := by
  have hsort : examplePartition14.parts.sort (· ≥ ·) = [6, 4, 3, 1] := by
    rw [examplePartition14_parts, Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·) (by decide)
  rw [YoungDiagram.rowLen_ofPartition, hsort]

private theorem examplePartition14_colLen (j : ℕ) :
    (YoungDiagram.ofPartition examplePartition14).colLen j =
      ([6, 4, 3, 1].filter (fun x ↦ decide (j < x))).length := by
  rw [YoungDiagram.colLen_ofPartition, examplePartition14_parts, Multiset.filter_coe,
    Multiset.coe_card]

private theorem examplePartition14_hookLength (c : ℕ × ℕ) :
    (YoungDiagram.ofPartition examplePartition14).hookLength c =
      [6, 4, 3, 1].getD c.1 0 - c.2 - 1 +
        (([6, 4, 3, 1].filter (fun x ↦ decide (c.2 < x))).length - c.1 - 1) + 1 := by
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    examplePartition14_rowLen, examplePartition14_colLen]

private theorem examplePartition14_cells :
    (YoungDiagram.ofPartition examplePartition14).cells =
      YoungDiagram.cellsOfRowLens [6, 4, 3, 1] := by
  have hYD : YoungDiagram.ofPartition examplePartition14 = exampleDiagram14 :=
    YoungDiagram.ofPartition_toPartition _
  rw [hYD]; rfl

/-- The four rows of hook lengths of `YoungDiagram.ofPartition examplePartition14` equal
`[9, 7, 6, 4, 2, 1]`, `[6, 4, 3, 1]`, `[4, 2, 1]`, and `[1]`. -/
theorem examplePartition14_hookLength_rows :
    (List.range 4).map (fun i ↦
      (List.range ((YoungDiagram.ofPartition examplePartition14).rowLen i)).map (fun j ↦
        (YoungDiagram.ofPartition examplePartition14).hookLength (i, j))) =
      [[9, 7, 6, 4, 2, 1], [6, 4, 3, 1], [4, 2, 1], [1]] := by
  simp only [examplePartition14_rowLen, examplePartition14_hookLength]; decide

/-- The partition $\lambda = (6, 4, 3, 1)$ of $14$ has $7$ even hook lengths. -/
theorem examplePartition14_hookDivCount_two : examplePartition14.hookDivCount 2 = 7 := by
  rw [Nat.Partition.hookDivCount_def, YoungDiagram.hookDivCount_def,
    YoungDiagram.hookDivCells_def]
  simp only [examplePartition14_cells, examplePartition14_hookLength]; decide

/-- The partition $\lambda = (6, 4, 3, 1)$ of $14$ has $4$ hook lengths divisible by $3$. -/
theorem examplePartition14_hookDivCount_three : examplePartition14.hookDivCount 3 = 4 := by
  rw [Nat.Partition.hookDivCount_def, YoungDiagram.hookDivCount_def,
    YoungDiagram.hookDivCells_def]
  simp only [examplePartition14_cells, examplePartition14_hookLength]; decide

/-! ### Random variables $\hat{Y}_t(n)$, $\widetilde{Y}_t(n)$, uniform law, and CDF -/

/-- The random variable $\hat{Y}_t(n)(\pi) = \mathrm{hookDivCount}_t(\pi)$ on `n.Partition`. -/
def hookDivRV (t n : ℕ) (π : n.Partition) : ℝ := (π.hookDivCount t : ℝ)

theorem hookDivRV_def :
    hookDivRV = fun (t n : ℕ) (π : n.Partition) ↦ (π.hookDivCount t : ℝ) := by rfl

@[simp, grind =] theorem hookDivRV_apply (t n : ℕ) (π : n.Partition) :
    hookDivRV t n π = (π.hookDivCount t : ℝ) := by rfl

@[fun_prop] theorem measurable_hookDivRV (t n : ℕ) : Measurable (hookDivRV t n) :=
  Measurable.of_discrete

/-- Every partition `π` of `n` has at most `n` $t$-divisible hooks for all $t \in \mathbb{N}$. -/
theorem hookDivCount_le_size (t : ℕ) {n : ℕ} (π : n.Partition) : π.hookDivCount t ≤ n := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact (π.hookDivCount_le_div ht).trans (Nat.div_le_self n t)

/-- Under `Nat.Partition.uniformMeasure n`, the probability that a random partition of `n` has
exactly `k` $t$-divisible hooks equals $p_t(k, n) / p(n)$. -/
theorem uniformMeasure_hookDivCount_eq (t k n : ℕ) :
    (Nat.Partition.uniformMeasure n).real {π : n.Partition | π.hookDivCount t = k} =
      (Nat.Partition.numPartitionsWithHookDivCount t k n : ℝ) /
        (Fintype.card n.Partition : ℝ) := by
  rw [Nat.Partition.uniformMeasure_real_set, Nat.Partition.numPartitionsWithHookDivCount_def]
  congr 2; rw [Set.ncard_eq_toFinset_card']; congr 1; ext π; simp

/-- Real-valued random-variable form of $\mathbb{P}(\hat{Y}_t(n) = k) = p_t(k, n) / p(n)$. -/
theorem uniformMeasure_hookDivRV_eq_natCast (t k n : ℕ) :
    (Nat.Partition.uniformMeasure n).real {π : n.Partition | hookDivRV t n π = (k : ℝ)} =
      (Nat.Partition.numPartitionsWithHookDivCount t k n : ℝ) /
        (Fintype.card n.Partition : ℝ) := by
  have hset : {π : n.Partition | hookDivRV t n π = (k : ℝ)} =
      {π : n.Partition | π.hookDivCount t = k} := by ext π; simp [Nat.cast_inj]
  rw [hset, uniformMeasure_hookDivCount_eq]

/-- Integrating $\exp(w \cdot \hat{Y}_t(n))$ against `Nat.Partition.uniformMeasure n` evaluates
$P_t(n, e^w) / p(n)$. -/
theorem integral_cexp_mul_hookDivRV (t n : ℕ) (w : ℂ) :
    (∫ π, Complex.exp (w * (hookDivRV t n π : ℂ)) ∂Nat.Partition.uniformMeasure n) =
      Polynomial.eval (Complex.exp w) (Nat.Partition.hookDivPoly ℂ t n) /
        (Fintype.card n.Partition : ℂ) := by
  rw [integral_fintype Integrable.of_finite, Nat.Partition.eval_hookDivPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [measureReal_def, Nat.Partition.uniformMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.real_smul, hookDivRV_apply, Complex.ofReal_natCast,
    mul_comm w, Complex.exp_nat_mul]
  push_cast; ring

/-- The centered and rescaled hook-divisibility random variable
$\widetilde{Y}_t(n) = \frac{n\pi}{\sqrt{3(t - 1)n}} - \frac{t\pi}{\sqrt{3(t - 1)n}} \hat{Y}_t(n)$.
-/
noncomputable def normalizedHookDivRV (t n : ℕ) (π : n.Partition) : ℝ :=
  ((n : ℝ) * Real.pi) / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) -
    ((t : ℝ) * Real.pi) / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * hookDivRV t n π

theorem normalizedHookDivRV_def :
    normalizedHookDivRV = fun (t n : ℕ) (π : n.Partition) ↦
      ((n : ℝ) * Real.pi) / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) -
        ((t : ℝ) * Real.pi) / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * hookDivRV t n π := by rfl

@[simp, grind =] theorem normalizedHookDivRV_apply (t n : ℕ) (π : n.Partition) :
    normalizedHookDivRV t n π =
      ((n : ℝ) * Real.pi) / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) -
        ((t : ℝ) * Real.pi) / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * hookDivRV t n π := by rfl

/-- Single-fraction form $\widetilde{Y}_t(n)(\pi) =
\frac{(n - t \cdot \mathrm{hookDivCount}_t(\pi))\pi}{\sqrt{3(t - 1)n}}$. -/
theorem normalizedHookDivRV_eq_div (t n : ℕ) (π : n.Partition) :
    normalizedHookDivRV t n π =
      ((n : ℝ) - (t : ℝ) * (π.hookDivCount t : ℝ)) * Real.pi /
        Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) := by
  rw [normalizedHookDivRV_apply, hookDivRV_apply]; ring

@[fun_prop] theorem measurable_normalizedHookDivRV (t n : ℕ) :
    Measurable (normalizedHookDivRV t n) := Measurable.of_discrete

/-- Cumulative distribution function $F_t(y, n) = \mathbb{P}(\hat{Y}_t(n) \le y)$ of
`hookDivRV t n` under `Nat.Partition.uniformMeasure n`. -/
noncomputable def hookDivCDF (t n : ℕ) (y : ℝ) : ℝ :=
  ProbabilityTheory.cdf ((Nat.Partition.uniformMeasure n).map (hookDivRV t n)) y

theorem hookDivCDF_def :
    hookDivCDF = fun (t n : ℕ) (y : ℝ) ↦
      ProbabilityTheory.cdf ((Nat.Partition.uniformMeasure n).map (hookDivRV t n)) y := by rfl

@[simp, grind =] theorem hookDivCDF_apply (t n : ℕ) (y : ℝ) :
    hookDivCDF t n y =
      ProbabilityTheory.cdf ((Nat.Partition.uniformMeasure n).map (hookDivRV t n)) y := by rfl

/-- Sublevel probability formula $F_t(y, n) = \mathbb{P}(\hat{Y}_t(n) \le y)$. -/
theorem hookDivCDF_eq_measureReal (t n : ℕ) (y : ℝ) :
    hookDivCDF t n y =
      (Nat.Partition.uniformMeasure n).real {π : n.Partition | hookDivRV t n π ≤ y} := by
  rw [hookDivCDF_apply, Measure.cdf_map (Nat.Partition.uniformMeasure n) (hookDivRV t n)
    (measurable_hookDivRV t n).aemeasurable y]; rfl

/-- Finite-sum evaluation of `hookDivCDF t n y` over $0 \le m \le n$ with $(m : \mathbb{R}) \le
y$. -/
theorem hookDivCDF_eq_sum (t n : ℕ) (y : ℝ) :
    hookDivCDF t n y =
      (∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦ (m : ℝ) ≤ y),
        (Nat.Partition.numPartitionsWithHookDivCount t m n : ℝ)) /
        (Fintype.card n.Partition : ℝ) := by
  classical
  rw [hookDivCDF_eq_measureReal, Nat.Partition.uniformMeasure_real_set]; congr 1
  have hto : {π : n.Partition | hookDivRV t n π ≤ y}.toFinset =
      ((Finset.range (n + 1)).filter (fun m : ℕ ↦ (m : ℝ) ≤ y)).biUnion
        (fun m ↦ Finset.univ.filter fun π : n.Partition ↦ π.hookDivCount t = m) := by
    ext π
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, hookDivRV_apply, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and]
    exact ⟨fun hle ↦ ⟨π.hookDivCount t, ⟨Nat.lt_succ_of_le (hookDivCount_le_size t π), hle⟩, rfl⟩,
      fun ⟨m, ⟨_, hm⟩, hπ⟩ ↦ hπ ▸ hm⟩
  have hcard : {π : n.Partition | hookDivRV t n π ≤ y}.ncard =
      ∑ m ∈ (Finset.range (n + 1)).filter (fun m : ℕ ↦ (m : ℝ) ≤ y),
        Nat.Partition.numPartitionsWithHookDivCount t m n := by
    rw [Set.ncard_eq_toFinset_card', hto, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun m _ ↦
        (Nat.Partition.numPartitionsWithHookDivCount_def t m n).symm
    · exact fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  exact_mod_cast hcard

/-- For $1 \le t$, `hookDivCDF t n y` sums $p_t(m, n) / p(n)$ over $0 \le m \le \lfloor n / t
\rfloor$ with $(m : \mathbb{R}) \le y$. -/
theorem hookDivCDF_eq_sum_div {t : ℕ} (ht : 1 ≤ t) (n : ℕ) (y : ℝ) :
    hookDivCDF t n y =
      (∑ m ∈ (Finset.range (n / t + 1)).filter (fun m : ℕ ↦ (m : ℝ) ≤ y),
        (Nat.Partition.numPartitionsWithHookDivCount t m n : ℝ)) /
        (Fintype.card n.Partition : ℝ) := by
  rw [hookDivCDF_eq_sum]; congr 1; symm
  refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.range_mono
    (Nat.succ_le_succ (Nat.div_le_self n t)))) fun m hm hnot ↦ ?_
  obtain ⟨_, hmy⟩ := Finset.mem_filter.mp hm
  have hgt : n / t < m := by
    by_contra! hle
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hmy⟩)
  have hlt : n < t * m := by
    by_contra! hle
    have : m ≤ n / t := (Nat.le_div_iff_mul_le ht).mpr (by rwa [mul_comm])
    omega
  rw [Nat.Partition.numPartitionsWithHookDivCount_eq_zero_of_lt ht hlt, Nat.cast_zero]

/-! ### Limiting Gamma parameters, measure, characteristic function, and density -/

/-- Shape parameter $k(t) = (t - 1) / 2$ of the limiting Gamma distribution. -/
noncomputable def gammaShape (t : ℕ) : ℝ := ((t : ℝ) - 1) / 2

theorem gammaShape_def : gammaShape = fun t : ℕ ↦ ((t : ℝ) - 1) / 2 := by rfl

@[simp, grind =] theorem gammaShape_apply (t : ℕ) : gammaShape t = ((t : ℝ) - 1) / 2 := by rfl

/-- Scale parameter $\theta(t) = \sqrt{2 / (t - 1)}$ of the limiting Gamma distribution. -/
noncomputable def gammaScale (t : ℕ) : ℝ := Real.sqrt (2 / ((t : ℝ) - 1))

theorem gammaScale_def : gammaScale = fun t : ℕ ↦ Real.sqrt (2 / ((t : ℝ) - 1)) := by rfl

@[simp, grind =] theorem gammaScale_apply (t : ℕ) :
    gammaScale t = Real.sqrt (2 / ((t : ℝ) - 1)) := by rfl

/-- Rate parameter $r(t) = \sqrt{(t - 1) / 2}$ of the limiting Gamma distribution. -/
noncomputable def gammaRate (t : ℕ) : ℝ := Real.sqrt (((t : ℝ) - 1) / 2)

theorem gammaRate_def : gammaRate = fun t : ℕ ↦ Real.sqrt (((t : ℝ) - 1) / 2) := by rfl

@[simp, grind =] theorem gammaRate_apply (t : ℕ) :
    gammaRate t = Real.sqrt (((t : ℝ) - 1) / 2) := by rfl

/-- For $2 \le t$, the Gamma shape parameter `gammaShape t` is strictly positive. -/
theorem gammaShape_pos {t : ℕ} (ht : 2 ≤ t) : 0 < gammaShape t := by
  rw [gammaShape_apply]; have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  linarith

/-- For $2 \le t$, the Gamma scale parameter `gammaScale t` is strictly positive. -/
theorem gammaScale_pos {t : ℕ} (ht : 2 ≤ t) : 0 < gammaScale t := by
  rw [gammaScale_apply]; have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact Real.sqrt_pos.mpr (div_pos two_pos (by linarith))

/-- For $2 \le t$, the Gamma rate parameter `gammaRate t` is strictly positive. -/
theorem gammaRate_pos {t : ℕ} (ht : 2 ≤ t) : 0 < gammaRate t := by
  rw [gammaRate_apply]; have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  exact Real.sqrt_pos.mpr (div_pos (by linarith) two_pos)

/-- For $2 \le t$, $r(t) = \theta(t)^{-1}$. -/
theorem gammaRate_eq_inv_gammaScale {t : ℕ} (_ht : 2 ≤ t) : gammaRate t = (gammaScale t)⁻¹ := by
  rw [gammaRate_apply, gammaScale_apply, ← Real.sqrt_inv, inv_div]

/-- The limiting Gamma probability law
`ProbabilityTheory.gammaMeasure (gammaShape t) (gammaRate t)` of $\widetilde{Y}_t(n)$. -/
noncomputable def limitingGammaMeasure (t : ℕ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure (gammaShape t) (gammaRate t)

theorem limitingGammaMeasure_def :
    limitingGammaMeasure = fun t : ℕ ↦
      ProbabilityTheory.gammaMeasure (gammaShape t) (gammaRate t) := by rfl

@[simp, grind =] theorem limitingGammaMeasure_apply (t : ℕ) :
    limitingGammaMeasure t = ProbabilityTheory.gammaMeasure (gammaShape t) (gammaRate t) := by rfl

/-- For $2 \le t$, `limitingGammaMeasure t` is a probability measure. -/
theorem isProbabilityMeasure_limitingGammaMeasure {t : ℕ} (ht : 2 ≤ t) :
    IsProbabilityMeasure (limitingGammaMeasure t) := by
  rw [limitingGammaMeasure_apply]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (gammaShape_pos ht) (gammaRate_pos ht)

/-- For $2 \le t$, the characteristic function of `limitingGammaMeasure t` at `ξ : ℝ` equals
$(1 - i \xi / r(t))^{-k(t)}$. -/
theorem charFun_limitingGammaMeasure_div {t : ℕ} (ht : 2 ≤ t) (ξ : ℝ) :
    charFun (limitingGammaMeasure t) ξ =
      (1 - Complex.I * (ξ : ℂ) / (gammaRate t : ℂ)) ^ (-(gammaShape t : ℂ)) := by
  rw [limitingGammaMeasure_apply,
    TauCeti.Probability.charFun_gammaMeasure (gammaShape_pos ht) (gammaRate_pos ht) ξ]

/-- For $2 \le t$, the characteristic function of `limitingGammaMeasure t` at `ξ : ℝ` equals
$(1 - i \xi \theta(t))^{-(t - 1)/2}$. -/
theorem charFun_limitingGammaMeasure {t : ℕ} (ht : 2 ≤ t) (ξ : ℝ) :
    charFun (limitingGammaMeasure t) ξ =
      (1 - Complex.I * (ξ : ℂ) * (gammaScale t : ℂ)) ^ (-(((t : ℝ) - 1) / 2 : ℂ)) := by
  rw [charFun_limitingGammaMeasure_div ht ξ, gammaRate_eq_inv_gammaScale ht, gammaShape_apply]
  push_cast; rw [div_inv_eq_mul]

/-- Closed-form cumulative distribution function of `limitingGammaMeasure t` in terms of
`TauCeti.lowerIncompleteGamma` for $2 \le t$. -/
theorem cdf_limitingGammaMeasure {t : ℕ} (ht : 2 ≤ t) (x : ℝ) :
    ProbabilityTheory.cdf (limitingGammaMeasure t) x =
      TauCeti.lowerIncompleteGamma (gammaShape t) (gammaRate t * x) /
        Real.Gamma (gammaShape t) := by
  rw [limitingGammaMeasure_apply,
    TauCeti.Probability.cdf_gammaMeasure_eq (gammaShape_pos ht) (gammaRate_pos ht) x,
    TauCeti.regularizedGamma_eq_div]

/-- Limiting Gamma probability density function $g_t(x)$ with shape $k(t)$ and rate $r(t)$. -/
noncomputable def limitingGammaPDF (t : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal (gammaShape t) (gammaRate t) x

theorem limitingGammaPDF_def :
    limitingGammaPDF = fun (t : ℕ) (x : ℝ) ↦
      ProbabilityTheory.gammaPDFReal (gammaShape t) (gammaRate t) x := by rfl

@[simp, grind =] theorem limitingGammaPDF_apply (t : ℕ) (x : ℝ) :
    limitingGammaPDF t x = ProbabilityTheory.gammaPDFReal (gammaShape t) (gammaRate t) x := by rfl

/-- Explicit Gamma density formula for `limitingGammaPDF t x` on $x \ge 0$. -/
theorem limitingGammaPDF_of_nonneg {t : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    limitingGammaPDF t x =
      gammaRate t ^ gammaShape t / Real.Gamma (gammaShape t) * x ^ (gammaShape t - 1) *
        Real.exp (-(gammaRate t * x)) := by
  rw [limitingGammaPDF_apply, TauCeti.Probability.gammaPDFReal_of_nonneg hx]

/-- `limitingGammaPDF t x` vanishes on the negative half-line $x < 0$. -/
theorem limitingGammaPDF_of_neg {t : ℕ} {x : ℝ} (hx : x < 0) : limitingGammaPDF t x = 0 := by
  rw [limitingGammaPDF_apply]; exact ite_eq_right (not_le.mpr hx)

/-- For $2 \le t$ and $0 < x$, `limitingGammaPDF t x` is strictly positive. -/
theorem limitingGammaPDF_pos {t : ℕ} (ht : 2 ≤ t) {x : ℝ} (hx : 0 < x) :
    0 < limitingGammaPDF t x := by
  rw [limitingGammaPDF_apply]
  exact ProbabilityTheory.gammaPDFReal_pos (gammaShape_pos ht) (gammaRate_pos ht) hx

/-- At $t = 2$, `limitingGammaPDF 2 0 = 0`. -/
theorem limitingGammaPDF_two_zero : limitingGammaPDF 2 0 = 0 := by
  rw [limitingGammaPDF_of_nonneg le_rfl, gammaShape_apply]
  have hrpow : (0 : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2 - 1) = 0 := Real.zero_rpow (by norm_num)
  rw [hrpow]; ring

/-- At $t = 3$, `limitingGammaPDF 3 x = e^{-x}` for all $x \ge 0$. -/
theorem limitingGammaPDF_three_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    limitingGammaPDF 3 x = Real.exp (-x) := by
  rw [limitingGammaPDF_of_nonneg hx, gammaShape_apply, gammaRate_apply]
  have h1 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  rw [h1, Real.sqrt_one, Real.one_rpow, Real.Gamma_one, div_one, one_mul, sub_self,
    Real.rpow_zero, one_mul, one_mul]

/-- At $t = 3$ and $x = 0$, `limitingGammaPDF 3 0 = 1`. -/
theorem limitingGammaPDF_three_zero : limitingGammaPDF 3 0 = 1 := by
  rw [limitingGammaPDF_three_of_nonneg le_rfl, neg_zero, Real.exp_zero]

/-! ### Support lattice $\mathcal{S}_{t; n}$ and scaled mass function $f_{t; n}(x)$ -/

/-- The support lattice $\mathcal{S}_{t; n} = \left\{x \in \mathbb{R} \;\middle|\;
\frac{n}{t} - \frac{\sqrt{3(t - 1)n}}{t\pi} x \in \{0, 1, \dots, \lfloor n / t \rfloor\}\right\}$.
-/
def scaledSupportDomain (t n : ℕ) : Set ℝ :=
  {x : ℝ | ∃ m : ℕ, m ≤ n / t ∧
    (n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x =
      (m : ℝ)}

theorem scaledSupportDomain_def :
    scaledSupportDomain = fun t n : ℕ ↦
      {x : ℝ | ∃ m : ℕ, m ≤ n / t ∧
        (n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x =
          (m : ℝ)} := by rfl

@[simp, grind =] theorem mem_scaledSupportDomain_iff {t n : ℕ} {x : ℝ} :
    x ∈ scaledSupportDomain t n ↔
      ∃ m : ℕ, m ≤ n / t ∧
        (n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x =
          (m : ℝ) := by rfl

/-- Algebraic inversion of the affine change of variables between $x$ and $y$ for $2 \le t$ and
$1 \le n$. -/
theorem sub_sqrt_div_mul_eq_iff {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (x y : ℝ) :
    (n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x = y ↔
      x = ((n : ℝ) - (t : ℝ) * y) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have hpi0 : Real.pi ≠ 0 := Real.pi_pos.ne'
  have ht1 : 0 < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set D : ℝ := Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))
  have hD0 : D ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor <;> intro h
  · field_simp [ht0, hpi0, hD0] at h ⊢; linarith
  · rw [h]; field_simp [ht0, hpi0, hD0]; ring

/-- Canonical lattice index $m = \left\lfloor \frac{n}{t} - \frac{\sqrt{3(t - 1)n}}{t\pi} x
\right\rfloor_+$ recovering the unique integer witness when $x \in \mathcal{S}_{t; n}$. -/
noncomputable def scaledSupportIndex (t n : ℕ) (x : ℝ) : ℕ :=
  ⌊(n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x⌋₊

theorem scaledSupportIndex_def :
    scaledSupportIndex = fun (t n : ℕ) (x : ℝ) ↦
      ⌊(n : ℝ) / (t : ℝ) -
        Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x⌋₊ := by rfl

@[simp, grind =] theorem scaledSupportIndex_apply (t n : ℕ) (x : ℝ) :
    scaledSupportIndex t n x =
      ⌊(n : ℝ) / (t : ℝ) -
        Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x⌋₊ := by rfl

/-- Uniqueness of the lattice index $m \le \lfloor n / t \rfloor$ for any $x \in
\mathcal{S}_{t; n}$. -/
theorem existsUnique_of_mem_scaledSupportDomain {t n : ℕ} {x : ℝ}
    (hx : x ∈ scaledSupportDomain t n) :
    ∃! m : ℕ, m ≤ n / t ∧
      (n : ℝ) / (t : ℝ) - Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x =
        (m : ℝ) := by
  obtain ⟨m, hm, heq⟩ := mem_scaledSupportDomain_iff.mp hx
  exact ⟨m, ⟨hm, heq⟩, fun m' ⟨_, heq'⟩ ↦ Nat.cast_inj.mp (heq'.symm.trans heq)⟩

/-- If $x \in \mathcal{S}_{t; n}$, then `scaledSupportIndex t n x ≤ n / t` and its real cast
equals $\frac{n}{t} - \frac{\sqrt{3(t - 1)n}}{t\pi} x$. -/
theorem scaledSupportIndex_spec {t n : ℕ} {x : ℝ} (hx : x ∈ scaledSupportDomain t n) :
    scaledSupportIndex t n x ≤ n / t ∧
      (scaledSupportIndex t n x : ℝ) =
        (n : ℝ) / (t : ℝ) -
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) * x := by
  obtain ⟨m, hm, heq⟩ := mem_scaledSupportDomain_iff.mp hx
  have hidx : scaledSupportIndex t n x = m := by
    rw [scaledSupportIndex_apply, heq, Nat.floor_natCast]
  exact ⟨hidx ▸ hm, hidx ▸ heq.symm⟩

/-- For $2 \le t$ and $1 \le n$, every $x \in \mathcal{S}_{t; n}$ equals
$\frac{(n - t m)\pi}{\sqrt{3(t - 1)n}}$ with $m = \mathrm{scaledSupportIndex}(t, n, x)$. -/
theorem eq_div_scaledSupportIndex_of_mem {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ scaledSupportDomain t n) :
    x = ((n : ℝ) - (t : ℝ) * (scaledSupportIndex t n x : ℝ)) * Real.pi /
      Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) :=
  (sub_sqrt_div_mul_eq_iff ht hn x (scaledSupportIndex t n x)).mp
    (scaledSupportIndex_spec hx).2.symm

/-- For $2 \le t$, $1 \le n$, and $m \le \lfloor n / t \rfloor$, the lattice point
$\frac{(n - t m)\pi}{\sqrt{3(t - 1)n}}$ belongs to `scaledSupportDomain t n`. -/
theorem div_mem_scaledSupportDomain {t n m : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (hm : m ≤ n / t) :
    ((n : ℝ) - (t : ℝ) * (m : ℝ)) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ∈
      scaledSupportDomain t n :=
  mem_scaledSupportDomain_iff.mpr ⟨m, hm, (sub_sqrt_div_mul_eq_iff ht hn _ (m : ℝ)).mpr rfl⟩

/-- Evaluating `scaledSupportIndex` at $\frac{(n - t m)\pi}{\sqrt{3(t - 1)n}}$ recovers $m$ for
$2 \le t$ and $1 \le n$. -/
theorem scaledSupportIndex_div {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (m : ℕ) :
    scaledSupportIndex t n
        (((n : ℝ) - (t : ℝ) * (m : ℝ)) * Real.pi /
          Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) = m := by
  rw [scaledSupportIndex_apply, (sub_sqrt_div_mul_eq_iff ht hn _ (m : ℝ)).mpr rfl,
    Nat.floor_natCast]

/-- Point mass function $\widetilde{f}_{t; n}(x) = \mathbb{P}(\widetilde{Y}_t(n) = x)$ of
`normalizedHookDivRV t n` under `Nat.Partition.uniformMeasure n`. -/
noncomputable def normalizedHookDivPMF (t n : ℕ) (x : ℝ) : ℝ :=
  (Nat.Partition.uniformMeasure n).real {π : n.Partition | normalizedHookDivRV t n π = x}

theorem normalizedHookDivPMF_def :
    normalizedHookDivPMF = fun (t n : ℕ) (x : ℝ) ↦
      (Nat.Partition.uniformMeasure n).real
        {π : n.Partition | normalizedHookDivRV t n π = x} := by rfl

@[simp, grind =] theorem normalizedHookDivPMF_apply (t n : ℕ) (x : ℝ) :
    normalizedHookDivPMF t n x =
      (Nat.Partition.uniformMeasure n).real
        {π : n.Partition | normalizedHookDivRV t n π = x} := by rfl

/-- Jacobian-scaled probability mass function $f_{t; n}(x) = \frac{\sqrt{3(t - 1)n}}{t\pi}\,
\widetilde{f}_{t; n}(x)$. -/
noncomputable def scaledHookDivPMF (t n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi)) * normalizedHookDivPMF t n x

theorem scaledHookDivPMF_def :
    scaledHookDivPMF = fun (t n : ℕ) (x : ℝ) ↦
      (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi)) *
        normalizedHookDivPMF t n x := by rfl

@[simp, grind =] theorem scaledHookDivPMF_apply (t n : ℕ) (x : ℝ) :
    scaledHookDivPMF t n x =
      (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi)) *
        normalizedHookDivPMF t n x := by rfl

/-- For $2 \le t$, $1 \le n$, and any $m \in \mathbb{N}$, evaluating `normalizedHookDivPMF t n` at
$x = \frac{(n - t m)\pi}{\sqrt{3(t - 1)n}}$ yields $p_t(m, n) / p(n)$. -/
theorem normalizedHookDivPMF_div {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (m : ℕ) :
    normalizedHookDivPMF t n
        (((n : ℝ) - (t : ℝ) * (m : ℝ)) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) =
      (Nat.Partition.numPartitionsWithHookDivCount t m n : ℝ) /
        (Fintype.card n.Partition : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have ht1 : 0 < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hD0 : Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [normalizedHookDivPMF_apply, ← uniformMeasure_hookDivCount_eq t m n]; congr 1; ext π
  simp only [Set.mem_ofPred_eq, normalizedHookDivRV_eq_div, div_left_inj₀ hD0,
    mul_left_inj' Real.pi_pos.ne', sub_right_inj, mul_right_inj' ht0, Nat.cast_inj]

/-- For $2 \le t$, $1 \le n$, and any $m \in \mathbb{N}$, evaluating `scaledHookDivPMF t n` at
$x = \frac{(n - t m)\pi}{\sqrt{3(t - 1)n}}$ yields $\frac{\sqrt{3(t - 1)n}}{t\pi} \frac{p_t(m, n)}
{p(n)}$. -/
theorem scaledHookDivPMF_div {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (m : ℕ) :
    scaledHookDivPMF t n
        (((n : ℝ) - (t : ℝ) * (m : ℝ)) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) =
      (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi)) *
        ((Nat.Partition.numPartitionsWithHookDivCount t m n : ℝ) /
          (Fintype.card n.Partition : ℝ)) := by
  rw [scaledHookDivPMF_apply, normalizedHookDivPMF_div ht hn m]

/-- For $2 \le t$, $1 \le n$, and $x \in \mathcal{S}_{t; n}$, `normalizedHookDivPMF t n x` equals
$p_t(\mathrm{scaledSupportIndex}(t, n, x), n) / p(n)$. -/
theorem normalizedHookDivPMF_of_mem_scaledSupportDomain {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ scaledSupportDomain t n) :
    normalizedHookDivPMF t n x =
      (Nat.Partition.numPartitionsWithHookDivCount t (scaledSupportIndex t n x) n : ℝ) /
        (Fintype.card n.Partition : ℝ) := by
  conv_lhs => rw [eq_div_scaledSupportIndex_of_mem ht hn hx]
  exact normalizedHookDivPMF_div ht hn (scaledSupportIndex t n x)

/-- For $2 \le t$, $1 \le n$, and $x \in \mathcal{S}_{t; n}$, `scaledHookDivPMF t n x` equals
$\frac{\sqrt{3(t - 1)n}}{t\pi} \frac{p_t(\mathrm{scaledSupportIndex}(t, n, x), n)}{p(n)}$. -/
theorem scaledHookDivPMF_of_mem_scaledSupportDomain {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ scaledSupportDomain t n) :
    scaledHookDivPMF t n x =
      (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi)) *
        ((Nat.Partition.numPartitionsWithHookDivCount t (scaledSupportIndex t n x) n : ℝ) /
          (Fintype.card n.Partition : ℝ)) := by
  rw [scaledHookDivPMF_apply, normalizedHookDivPMF_of_mem_scaledSupportDomain ht hn hx]

/-- Outside `scaledSupportDomain t n`, `normalizedHookDivPMF t n x` vanishes for $2 \le t$ and
$1 \le n$. -/
theorem normalizedHookDivPMF_eq_zero_of_notMem {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∉ scaledSupportDomain t n) : normalizedHookDivPMF t n x = 0 := by
  have hempty : {π : n.Partition | normalizedHookDivRV t n π = x} = ∅ := by
    ext π; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hπ; apply hx; rw [normalizedHookDivRV_eq_div] at hπ; rw [← hπ]
    exact div_mem_scaledSupportDomain ht hn (π.hookDivCount_le_div (by omega))
  rw [normalizedHookDivPMF_apply, hempty, measureReal_empty]

/-- Outside `scaledSupportDomain t n`, `scaledHookDivPMF t n x` vanishes for $2 \le t$ and
$1 \le n$. -/
theorem scaledHookDivPMF_eq_zero_of_notMem {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∉ scaledSupportDomain t n) : scaledHookDivPMF t n x = 0 := by
  rw [scaledHookDivPMF_apply, normalizedHookDivPMF_eq_zero_of_notMem ht hn hx, mul_zero]

/-- Characterization of the support of `scaledHookDivPMF t n` for $2 \le t$ and $1 \le n$. -/
theorem scaledHookDivPMF_ne_zero_iff {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) {x : ℝ} :
    scaledHookDivPMF t n x ≠ 0 ↔
      x ∈ scaledSupportDomain t n ∧
        Nat.Partition.numPartitionsWithHookDivCount t (scaledSupportIndex t n x) n ≠ 0 := by
  by_cases hx : x ∈ scaledSupportDomain t n
  · rw [scaledHookDivPMF_of_mem_scaledSupportDomain ht hn hx]
    have ht1 : 0 < (t : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hfac : Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / ((t : ℝ) * Real.pi) ≠ 0 :=
      div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
        (mul_ne_zero (by linarith) Real.pi_pos.ne')
    have hcard : (Fintype.card n.Partition : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_ne_zero_iff]
    refine ⟨fun h ↦ ⟨hx, Nat.cast_ne_zero.mp (div_ne_zero_iff.mp h.2).1⟩,
      fun h ↦ ⟨hfac, div_ne_zero (Nat.cast_ne_zero.mpr h.2) hcard⟩⟩
  · rw [scaledHookDivPMF_eq_zero_of_notMem ht hn hx]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h.1 hx⟩

/-! ### Exact and asymptotic moment sequences and shift parameter $\xi_{t, n}(x)$ -/

/-- Exact discrete mean $\mathbb{E}[\hat{Y}_t(n)]$ under `Nat.Partition.uniformMeasure n`. -/
noncomputable def hookDivMean (t n : ℕ) : ℝ :=
  ∫ π, hookDivRV t n π ∂Nat.Partition.uniformMeasure n

theorem hookDivMean_def :
    hookDivMean = fun t n : ℕ ↦ ∫ π, hookDivRV t n π ∂Nat.Partition.uniformMeasure n := by rfl

@[simp, grind =] theorem hookDivMean_apply (t n : ℕ) :
    hookDivMean t n = ∫ π, hookDivRV t n π ∂Nat.Partition.uniformMeasure n := by rfl

/-- Exact discrete variance $\mathrm{Var}(\hat{Y}_t(n))$ under
`Nat.Partition.uniformMeasure n`. -/
noncomputable def hookDivVar (t n : ℕ) : ℝ :=
  ProbabilityTheory.variance (hookDivRV t n) (Nat.Partition.uniformMeasure n)

theorem hookDivVar_def :
    hookDivVar = fun t n : ℕ ↦
      ProbabilityTheory.variance (hookDivRV t n) (Nat.Partition.uniformMeasure n) := by rfl

@[simp, grind =] theorem hookDivVar_apply (t n : ℕ) :
    hookDivVar t n =
      ProbabilityTheory.variance (hookDivRV t n) (Nat.Partition.uniformMeasure n) := by rfl

/-- Asymptotic mean sequence $\mu_t(n) = \frac{n}{t} - \frac{(t - 1)\sqrt{6n}}{2\pi t}$ of the
shifted Gamma limit law. -/
noncomputable def approxMean (t n : ℕ) : ℝ :=
  (n : ℝ) / (t : ℝ) - ((t : ℝ) - 1) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ))

theorem approxMean_def :
    approxMean = fun t n : ℕ ↦
      (n : ℝ) / (t : ℝ) -
        ((t : ℝ) - 1) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ)) := by rfl

@[simp, grind =] theorem approxMean_apply (t n : ℕ) :
    approxMean t n =
      (n : ℝ) / (t : ℝ) -
        ((t : ℝ) - 1) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ)) := by rfl

/-- Formal shifted-Gamma mode sequence $\mathrm{mo}_t(n) = \frac{n}{t} - \frac{(t - 3)\sqrt{6n}}
{2\pi t}$. -/
noncomputable def approxModeFormula (t n : ℕ) : ℝ :=
  (n : ℝ) / (t : ℝ) - ((t : ℝ) - 3) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ))

theorem approxModeFormula_def :
    approxModeFormula = fun t n : ℕ ↦
      (n : ℝ) / (t : ℝ) -
        ((t : ℝ) - 3) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ)) := by rfl

@[simp, grind =] theorem approxModeFormula_apply (t n : ℕ) :
    approxModeFormula t n =
      (n : ℝ) / (t : ℝ) -
        ((t : ℝ) - 3) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ)) := by rfl

/-- Asymptotic standard-deviation sequence $\sigma_t(n) = \frac{\sqrt{3(t - 1)n}}{\pi t}$. -/
noncomputable def approxStd (t n : ℕ) : ℝ :=
  Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / (Real.pi * (t : ℝ))

theorem approxStd_def :
    approxStd = fun t n : ℕ ↦
      Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / (Real.pi * (t : ℝ)) := by rfl

@[simp, grind =] theorem approxStd_apply (t n : ℕ) :
    approxStd t n = Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / (Real.pi * (t : ℝ)) := by rfl

/-- Asymptotic variance sequence $\sigma_t^2(n) = \frac{3(t - 1)n}{\pi^2 t^2}$. -/
noncomputable def approxVar (t n : ℕ) : ℝ :=
  3 * ((t : ℝ) - 1) * (n : ℝ) / (Real.pi ^ 2 * (t : ℝ) ^ 2)

theorem approxVar_def :
    approxVar = fun t n : ℕ ↦ 3 * ((t : ℝ) - 1) * (n : ℝ) / (Real.pi ^ 2 * (t : ℝ) ^ 2) := by rfl

@[simp, grind =] theorem approxVar_apply (t n : ℕ) :
    approxVar t n = 3 * ((t : ℝ) - 1) * (n : ℝ) / (Real.pi ^ 2 * (t : ℝ) ^ 2) := by rfl

/-- For $1 \le t$, squaring `approxStd t n` equals `approxVar t n`. -/
theorem sq_approxStd {t : ℕ} (ht : 1 ≤ t) (n : ℕ) : approxStd t n ^ 2 = approxVar t n := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hnn : 0 ≤ 3 * ((t : ℝ) - 1) * (n : ℝ) := by
    have : 0 ≤ (t : ℝ) - 1 := by linarith
    positivity
  rw [approxStd_apply, approxVar_apply, div_pow, Real.sq_sqrt hnn, mul_pow]

/-- For $2 \le t$ and $1 \le n$, $\hat{Y}_t(n) = \frac{n}{t} - \sigma_t(n)\, \widetilde{Y}_t(n)$.
-/
theorem hookDivRV_eq_sub_approxStd_mul {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (π : n.Partition) :
    hookDivRV t n π = (n : ℝ) / (t : ℝ) - approxStd t n * normalizedHookDivRV t n π := by
  rw [hookDivRV_apply, approxStd_apply, mul_comm Real.pi, eq_comm]
  exact (sub_sqrt_div_mul_eq_iff ht hn (normalizedHookDivRV t n π) (π.hookDivCount t : ℝ)).mpr
    (normalizedHookDivRV_eq_div t n π)

/-- For $2 \le t$, `approxMean t n = n / t - approxStd t n * gammaRate t`. -/
theorem approxMean_eq_sub_approxStd_mul_gammaRate {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    approxMean t n = (n : ℝ) / (t : ℝ) - approxStd t n * gammaRate t := by
  have ht1 : 0 < (t : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  rw [approxMean_apply, approxStd_apply, gammaRate_apply]; congr 1
  have hsq : Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * Real.sqrt (((t : ℝ) - 1) / 2) =
      ((t : ℝ) - 1) * Real.sqrt (6 * (n : ℝ)) / 2 := by
    rw [← Real.sqrt_mul (by positivity),
      show 3 * ((t : ℝ) - 1) * (n : ℝ) * (((t : ℝ) - 1) / 2) =
        (((t : ℝ) - 1) / 2) ^ 2 * (6 * (n : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    ring
  calc
    ((t : ℝ) - 1) * Real.sqrt (6 * (n : ℝ)) / (2 * Real.pi * (t : ℝ)) =
        (((t : ℝ) - 1) * Real.sqrt (6 * (n : ℝ)) / 2) / (Real.pi * (t : ℝ)) := by ring
    _ = (Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) * Real.sqrt (((t : ℝ) - 1) / 2)) /
          (Real.pi * (t : ℝ)) := by rw [hsq]
    _ = Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) / (Real.pi * (t : ℝ)) *
          Real.sqrt (((t : ℝ) - 1) / 2) := by ring

/-- Affine CDF shift argument $\xi(n, x) = \mu(n) + \sigma(n) x$. -/
def cdfShiftArg (μ σ : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ := μ n + σ n * x

theorem cdfShiftArg_def :
    cdfShiftArg = fun (μ σ : ℕ → ℝ) (n : ℕ) (x : ℝ) ↦ μ n + σ n * x := by rfl

@[simp, grind =] theorem cdfShiftArg_apply (μ σ : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    cdfShiftArg μ σ n x = μ n + σ n * x := by rfl

/-! ### Equivalence with `Nat.Partition.HookLengthLocalLimitConjecture` for $t \ge 4$ -/

/-- For every $2 \le t$ and $0 < x$, there exists a sequence `xseq : ℕ → ℝ` eventually belonging
to `scaledSupportDomain t n` and converging to `x`. -/
theorem exists_tendsto_scaledSupportDomain {t : ℕ} (ht : 2 ≤ t) {x : ℝ} (hx : 0 < x) :
    ∃ xseq : ℕ → ℝ,
      (∀ᶠ n in Filter.atTop, xseq n ∈ scaledSupportDomain t n) ∧
      Filter.Tendsto xseq Filter.atTop (nhds x) := by
  obtain ⟨m, hm_le, htend⟩ := Nat.Partition.exists_tendsto_hookDivLattice ht hx
  refine ⟨fun n ↦ ((n : ℝ) - (t : ℝ) * (m n : ℝ)) * Real.pi /
    Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)), ?_, htend⟩
  filter_upwards [hm_le, Filter.eventually_ge_atTop 1] with n hmn hn1
  exact div_mem_scaledSupportDomain ht hn1 hmn

/-- Equivalence between `Nat.Partition.HookLengthLocalLimitConjecture` and convergence of
`scaledHookDivPMF t n (xseq n)` to `limitingGammaPDF t x` along arbitrary support-lattice
sequences `xseq n ∈ scaledSupportDomain t n` converging to `x > 0` for $t \ge 4$. -/
theorem hookLengthLocalLimitConjecture_iff_scaledHookDivPMF :
    Nat.Partition.HookLengthLocalLimitConjecture ↔
      ∀ t : ℕ, 4 ≤ t → ∀ x : ℝ, 0 < x → ∀ xseq : ℕ → ℝ,
        (∀ᶠ n in Filter.atTop, xseq n ∈ scaledSupportDomain t n) →
        Filter.Tendsto xseq Filter.atTop (nhds x) →
        Filter.Tendsto (fun n : ℕ ↦ scaledHookDivPMF t n (xseq n)) Filter.atTop
          (nhds (limitingGammaPDF t x)) := by
  rw [Nat.Partition.hookLengthLocalLimitConjecture_iff]
  constructor
  · intro hConj t ht4 x hx xseq hmem htend
    have ht2 : 2 ≤ t := by omega
    let m : ℕ → ℕ := fun n ↦ scaledSupportIndex t n (xseq n)
    have hlat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - (t : ℝ) * (m n : ℝ)) * Real.pi /
        Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))) Filter.atTop (nhds x) := by
      refine htend.congr' ?_
      filter_upwards [hmem, Filter.eventually_ge_atTop 1] with n hn_mem hn1
      exact eq_div_scaledSupportIndex_of_mem ht2 hn1 hn_mem
    have hlim := hConj t ht4 x hx m hlat
    rw [limitingGammaPDF_apply, gammaShape_apply, gammaRate_apply]
    refine hlim.congr' ?_
    filter_upwards [hmem, Filter.eventually_ge_atTop 1] with n hn_mem hn1
    exact (scaledHookDivPMF_of_mem_scaledSupportDomain ht2 hn1 hn_mem).symm
  · intro hPMF t ht4 x hx m htend
    have ht2 : 2 ≤ t := by omega
    let xseq : ℕ → ℝ := fun n ↦
      ((n : ℝ) - (t : ℝ) * (m n : ℝ)) * Real.pi / Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ))
    have hmem : ∀ᶠ n in Filter.atTop, xseq n ∈ scaledSupportDomain t n := by
      filter_upwards [htend.eventually (lt_mem_nhds hx), Filter.eventually_ge_atTop 1]
        with n hpos hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have ht1_pos : (0 : ℝ) < 3 * ((t : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
        linarith
      have hden_pos : 0 < Real.sqrt (3 * ((t : ℝ) - 1) * (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos ht1_pos hn_pos)
      have hsub_pos : 0 < (n : ℝ) - (t : ℝ) * (m n : ℝ) :=
        pos_of_mul_pos_left ((div_pos_iff_of_pos_right hden_pos).mp hpos) Real.pi_pos.le
      have hmul_lt : ((t * m n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      have hmul_le : m n * t ≤ n := by rw [mul_comm]; exact (Nat.cast_lt.mp hmul_lt).le
      exact div_mem_scaledSupportDomain ht2 hn1 ((Nat.le_div_iff_mul_le (by omega)).mpr hmul_le)
    have hlim := hPMF t ht4 x hx xseq hmem htend
    rw [limitingGammaPDF_apply, gammaShape_apply, gammaRate_apply] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    exact scaledHookDivPMF_div ht2 hn1 (m n)

end Papers.arxiv_2207_06486

end
