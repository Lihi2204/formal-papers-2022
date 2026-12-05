module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gwo Dong Lin, Jordan M. Stoyanov, "New
   Characterizations of the Gamma Distribution via Independence of Two Statistics by Using
   Anosov's Theorem", arXiv:2207.11473, https://arxiv.org/abs/2207.11473v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.GammaCharacterization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Topology.Order.Compact

/-!
# Homogeneous Feasible Definite Statistics, Studentized Ratio Bounds, and Base Functions

This module formalizes in Lean with standard axioms the algebraic, topological, and
measure-theoretic theory of homogeneous feasible definite functions and statistics from Gwo Dong Lin
and Jordan M. Stoyanov, *New Characterizations of the Gamma Distribution via Independence of Two
Statistics by Using Anosov's Theorem* (`arXiv:2207.11473`):

* The ordered zero-sum cone $\mathbf{A} \subset \mathbb{R}^n$ (`orderedZeroSumCone`), the centered
  order-statistic vector (`centeredOrderVec`), the compact unit-variance slice
  $\mathbf{A}_n \subset \mathbf{A}$ (`orderedUnitSphere`), and the Studentized order-statistic
  vector (`studentizedOrderVec`).
* Homogeneous feasible definite functions (`IsFeasibleDefinite`) and feasible definite statistics
  (`feasibleStatistic`), including subspace Borel measurability without regularity outside
  $\mathbf{A}$, power reduction from degree $p > 0$ to degree $1$, Pitman--Marsaglia ratio
  independence under Gamma laws, and non-representability of the sample mean.
* Deterministic compactness bounds on $\mathbf{A}_n$ and the almost-sure sandwich bound for
  $Z_n / S_n$ under atomless i.i.d. sampling (`exists_pos_bounds_on_orderedUnitSphere`,
  `lemma1_ae_bounds`).
* All seven concrete families of feasible definite base functions (`rangeBaseFun`, `linearBaseFun`,
  `weightedPowBaseFun`, `pairwiseDiffBaseFun`, `giniBaseFun`, `quadFormBaseFun`,
  `bilinearPowBaseFun`), their feasible-definiteness proofs, statistic identities, and reductions.

## Main declarations

* `Papers.arxiv_2207_11473.orderedZeroSumCone`, `Papers.arxiv_2207_11473.centeredOrderVec`,
  `Papers.arxiv_2207_11473.orderedUnitSphere`, `Papers.arxiv_2207_11473.studentizedOrderVec`.
* `Papers.arxiv_2207_11473.IsFeasibleDefinite`, `Papers.arxiv_2207_11473.feasibleStatistic`,
  `Papers.arxiv_2207_11473.IsFeasibleDefinite.measurable_feasibleStatistic`,
  `Papers.arxiv_2207_11473.IsFeasibleDefinite.rpow_inv`,
  `Papers.arxiv_2207_11473.not_exists_sampleMean_eq_feasibleStatistic`.
* `Papers.arxiv_2207_11473.exists_pos_bounds_on_orderedUnitSphere`,
  `Papers.arxiv_2207_11473.lemma1_ae_bounds`.
* `Papers.arxiv_2207_11473.rangeBaseFun`, `Papers.arxiv_2207_11473.linearBaseFun`,
  `Papers.arxiv_2207_11473.weightedPowBaseFun`, `Papers.arxiv_2207_11473.pairwiseDiffBaseFun`,
  `Papers.arxiv_2207_11473.giniBaseFun`, `Papers.arxiv_2207_11473.quadFormBaseFun`,
  `Papers.arxiv_2207_11473.bilinearPowBaseFun`.

## Source correspondence

`main.tex`:
* Section 2, Eq. (1), lines 108--112 (ordered zero-sum cone $\mathbf{A}$): `orderedZeroSumCone`,
  `zero_mem_orderedZeroSumCone`, `smul_mem_orderedZeroSumCone`, `isClosed_orderedZeroSumCone`.
* Section 2, Eq. (2), lines 114--141 (feasible definite functions and statistics, power reduction,
  and sample mean negative property): `centeredOrderVec`, `IsFeasibleDefinite`, `feasibleStatistic`,
  `IsFeasibleDefinite.measurable_feasibleStatistic`, `IsFeasibleDefinite.rpow_inv`,
  `feasibleStatistic_rpow_inv`, `not_exists_sampleMean_eq_feasibleStatistic`.
* Section 3, Corollaries 1--7 and Eq. (3)--(8), lines 191--315:
  * Corollary 1 (lines 191--201): `rangeBaseFun`, `isFeasibleDefinite_rangeBaseFun`,
    `feasibleStatistic_rangeBaseFun_eq_sampleRange`.
  * Corollary 2 and Eq. (3) (lines 204--221): `linearBaseFun`, `isFeasibleDefinite_linearBaseFun`,
    `feasibleStatistic_linearBaseFun_eq`, `rangeLinearWeights`,
    `linearBaseFun_range_specialization`.
  * Corollary 3 and Eq. (4) (lines 224--241): `weightedPowBaseFun`,
    `isFeasibleDefinite_weightedPowBaseFun`, `feasibleStatistic_weightedPowBaseFun_eq`,
    `feasibleStatistic_weightedPowBaseFun_two_eq_unbiasedSampleVariance`.
  * Corollary 4 and Eq. (5) (lines 244--258): `pairwiseDiffBaseFun`,
    `isFeasibleDefinite_pairwiseDiffBaseFun`, `feasibleStatistic_pairwiseDiffBaseFun_eq`.
  * Corollary 5 and Eq. (6) (lines 260--284): `giniBaseFun`, `isFeasibleDefinite_giniBaseFun`,
    `feasibleStatistic_giniBaseFun_eq_sampleGiniMeanDiff`, `giniBaseFun_eq_pairwiseDiffBaseFun`,
    `giniLinearWeights`, `giniBaseFun_eq_linearBaseFun_of_monotone`,
    `feasibleStatistic_linearBaseFun_giniLinearWeights_eq_sampleGiniMeanDiff`.
  * Corollary 6 and Eq. (7) (lines 286--299): `quadFormBaseFun`,
    `isFeasibleDefinite_quadFormBaseFun`, `feasibleStatistic_quadFormBaseFun_eq`.
  * Corollary 7 and Eq. (8) (lines 302--315): `bilinearPowBaseFun`,
    `isFeasibleDefinite_bilinearPowBaseFun`, `feasibleStatistic_bilinearPowBaseFun_eq`.
* Section 4, Lemma 1 (lines 436--443), Section 5, Step 1 Eq. (17) (lines 533--554), and Step 2
  Eq. (18)--(19) (lines 568--583): `orderedUnitSphere`, `isCompact_orderedUnitSphere`,
  `nonempty_orderedUnitSphere`, `studentizedOrderVec`, `studentizedOrderVec_mem_orderedUnitSphere`,
  `IsFeasibleDefinite.indepFun_sampleMean_feasibleStatistic_div_of_isGammaLaw`,
  `exists_pos_bounds_on_orderedUnitSphere`, `lemma1_ae_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2207_11473

/-! ### 1. Ordered Zero-Sum Cone, Centered Order Vector, and Compact Unit-Variance Slice -/

/-- Ordered zero-sum cone $\mathbf{A} = \{\lambda \in \mathbb{R}^n :
\lambda_1 \le \cdots \le \lambda_n,\ \sum_{i=1}^n \lambda_i = 0\}$. -/
def orderedZeroSumCone (n : ℕ) : Set (Fin n → ℝ) :=
  {lam | Monotone lam ∧ ∑ i : Fin n, lam i = 0}
/-- Definitional unfolding of `orderedZeroSumCone`. -/
theorem orderedZeroSumCone_def (n : ℕ) :
    orderedZeroSumCone n = {lam | Monotone lam ∧ ∑ i : Fin n, lam i = 0} := by
  unfold orderedZeroSumCone; rfl
/-- Membership characterization for `orderedZeroSumCone`. -/
@[simp, grind =]
theorem mem_orderedZeroSumCone_iff {n : ℕ} {lam : Fin n → ℝ} :
    lam ∈ orderedZeroSumCone n ↔ Monotone lam ∧ ∑ i : Fin n, lam i = 0 := by
  rw [orderedZeroSumCone_def]; rfl

/-- The zero vector belongs to `orderedZeroSumCone n` for every `n : ℕ`. -/
theorem zero_mem_orderedZeroSumCone (n : ℕ) : (0 : Fin n → ℝ) ∈ orderedZeroSumCone n :=
  ⟨monotone_const, by simp⟩

/-- Nonnegative scalar multiplication preserves `orderedZeroSumCone n`. -/
theorem smul_mem_orderedZeroSumCone {n : ℕ} {s : ℝ} (hs : 0 ≤ s) {lam : Fin n → ℝ}
    (hlam : lam ∈ orderedZeroSumCone n) : s • lam ∈ orderedZeroSumCone n := by
  rw [mem_orderedZeroSumCone_iff] at hlam ⊢
  refine ⟨fun i j hij ↦ mul_le_mul_of_nonneg_left (hlam.1 hij) hs, ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hlam.2, mul_zero]

/-- `orderedZeroSumCone n` is closed in `Fin n → ℝ`. -/
theorem isClosed_orderedZeroSumCone (n : ℕ) : IsClosed (orderedZeroSumCone n) := by
  have heq : orderedZeroSumCone n =
      (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {lam : Fin n → ℝ | lam i ≤ lam j}) ∩
        {lam : Fin n → ℝ | ∑ i : Fin n, lam i = 0} := by
    ext lam; simp [orderedZeroSumCone_def, Monotone]
  rw [heq]
  have hc : Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, lam i) := by fun_prop
  exact (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)).inter (isClosed_eq hc continuous_const)

/-- `orderedZeroSumCone n` is a Borel measurable subset of `Fin n → ℝ`. -/
theorem measurableSet_orderedZeroSumCone (n : ℕ) : MeasurableSet (orderedZeroSumCone n) :=
  (isClosed_orderedZeroSumCone n).measurableSet

/-- Any constant vector in `orderedZeroSumCone n` vanishes identically. -/
theorem eq_zero_of_const_mem_orderedZeroSumCone {n : ℕ} {lam : Fin n → ℝ}
    (hlam : lam ∈ orderedZeroSumCone n) (hconst : ∀ i j, lam i = lam j) : lam = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · let i₀ : Fin n := ⟨0, hn⟩
    have hsum : ∑ i : Fin n, lam i = (n : ℝ) * lam i₀ := by
      rw [Finset.sum_congr rfl fun i _ ↦ hconst i i₀, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hi₀ : lam i₀ = 0 :=
      (mul_eq_zero.mp (hsum.symm.trans hlam.2)).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    ext i; exact (hconst i i₀).trans hi₀

/-- If a vector in `orderedZeroSumCone n` (`1 ≤ n`) has equal first and last coordinates, then it
is the zero vector. -/
theorem eq_zero_of_endpoints_eq_mem_orderedZeroSumCone {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : lam ∈ orderedZeroSumCone n)
    (hend : lam ⟨0, hn⟩ = lam ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) : lam = 0 := by
  refine eq_zero_of_const_mem_orderedZeroSumCone hlam fun i j ↦ ?_
  have hval : ∀ k : Fin n, lam k = lam ⟨0, hn⟩ := fun k ↦ by
    have hle0 : (⟨0, hn⟩ : Fin n) ≤ k := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have hlen : k ≤ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.mk_le_mk.mpr (by omega)
    exact le_antisymm ((hlam.1 hlen).trans hend.symm.le) (hlam.1 hle0)
  exact (hval i).trans (hval j).symm

/-- Centered order-statistic vector $i \mapsto X_{(i)} - \overline{X}_n$ on `Fin n → ℝ`. -/
def centeredOrderVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x
/-- Definitional unfolding of `centeredOrderVec`. -/
theorem centeredOrderVec_def {n : ℕ} (x : Fin n → ℝ) :
    centeredOrderVec x = fun i ↦ TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x := by
  unfold centeredOrderVec; rfl
/-- Coordinatewise evaluation of `centeredOrderVec`. -/
@[simp, grind =]
theorem centeredOrderVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    centeredOrderVec x i = TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x := by
  rw [centeredOrderVec_def]

/-- `centeredOrderVec x` equals `ProbabilityTheory.centerVec x` reindexed by `Tuple.sort x`. -/
theorem centeredOrderVec_eq_centerVec_comp_sort {n : ℕ} (x : Fin n → ℝ) :
    centeredOrderVec x = ProbabilityTheory.centerVec x ∘ Tuple.sort x := by
  ext i; simp [centeredOrderVec_apply, TauCeti.orderStatistic_def]

/-- For every tuple `x : Fin n → ℝ`, `centeredOrderVec x` lies in `orderedZeroSumCone n`. -/
theorem centeredOrderVec_mem_orderedZeroSumCone {n : ℕ} (x : Fin n → ℝ) :
    centeredOrderVec x ∈ orderedZeroSumCone n := by
  rw [mem_orderedZeroSumCone_iff]
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · simp only [centeredOrderVec_apply, TauCeti.orderStatistic_def]
    exact sub_le_sub_right (Tuple.monotone_sort x hij) _
  · simp_rw [centeredOrderVec_eq_centerVec_comp_sort, Function.comp_apply]
    rw [Equiv.sum_comp (Tuple.sort x) (ProbabilityTheory.centerVec x),
      ProbabilityTheory.sum_centerVec]

/-- Shift invariance of `centeredOrderVec`. -/
theorem centeredOrderVec_add_const {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    centeredOrderVec (fun i ↦ x i + c) = centeredOrderVec x := by
  rcases n with _ | m
  · exact Subsingleton.elim _ _
  · ext i
    have hmono : Monotone (fun u : ℝ ↦ u + c) := fun _ _ h ↦ add_le_add_left h c
    have hcomp : (fun j : Fin (m + 1) ↦ x j + c) = (fun u : ℝ ↦ u + c) ∘ x := rfl
    simp only [centeredOrderVec_apply, ProbabilityTheory.sampleMean_add_const]
    rw [hcomp, TauCeti.orderStatistic_comp_of_monotone _ hmono]; ring

/-- Nonnegative scalar equivariance of `centeredOrderVec`. -/
theorem centeredOrderVec_const_mul_of_nonneg {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Fin n → ℝ) :
    centeredOrderVec (fun i ↦ s * x i) = s • centeredOrderVec x := by
  ext i
  have hmono : Monotone (fun u : ℝ ↦ s * u) := fun _ _ h ↦ mul_le_mul_of_nonneg_left h hs
  have hcomp : (fun j : Fin n ↦ s * x j) = (fun u : ℝ ↦ s * u) ∘ x := rfl
  simp only [centeredOrderVec_apply, Pi.smul_apply, smul_eq_mul,
    ProbabilityTheory.sampleMean_const_mul]
  rw [hcomp, TauCeti.orderStatistic_comp_of_monotone _ hmono]; ring

/-- Permutation invariance of `centeredOrderVec`. -/
theorem centeredOrderVec_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    centeredOrderVec (x ∘ σ) = centeredOrderVec x := by
  ext i
  rw [centeredOrderVec_apply, centeredOrderVec_apply, TauCeti.orderStatistic_comp_perm,
    ProbabilityTheory.sampleMean_comp_equiv]

/-- The sum of squared coordinates of `centeredOrderVec x` equals the centered sum of squares. -/
theorem sum_sq_centeredOrderVec {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, centeredOrderVec x i ^ 2 =
      ∑ i : Fin n, (x i - ProbabilityTheory.sampleMean x) ^ 2 := by
  simp_rw [centeredOrderVec_eq_centerVec_comp_sort, Function.comp_apply]
  rw [Equiv.sum_comp (Tuple.sort x) fun i ↦ ProbabilityTheory.centerVec x i ^ 2]
  simp [ProbabilityTheory.centerVec_apply]

/-- `centeredOrderVec x = 0` holds if and only if all coordinates of `x` coincide. -/
theorem centeredOrderVec_eq_zero_iff {n : ℕ} (x : Fin n → ℝ) :
    centeredOrderVec x = 0 ↔ ∀ i j, x i = x j := by
  have hnorm : (∀ i j, x i = x j) ↔ ∑ i : Fin n, centeredOrderVec x i ^ 2 = 0 := by
    rw [← ProbabilityTheory.centeredL2Norm_eq_zero_iff_const, ← sq_eq_zero_iff,
      ← ProbabilityTheory.sum_sq_centerVec, sum_sq_centeredOrderVec]
    simp [ProbabilityTheory.centerVec_apply]
  rw [hnorm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i _ ↦ by rw [h]; simp,
    fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp (h i (Finset.mem_univ i))⟩

/-- `centeredOrderVec` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_centeredOrderVec {n : ℕ} :
    Measurable (centeredOrderVec : (Fin n → ℝ) → Fin n → ℝ) := by
  have hm : Measurable (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) := by
    rw [ProbabilityTheory.sampleMean_def]; fun_prop
  exact measurable_pi_iff.mpr fun i ↦ (TauCeti.measurable_orderStatistic i).sub hm

/-- Compact unit-variance slice
$\mathbf{A}_n = \{\lambda \in \mathbb{R}^n : \lambda_1 \le \cdots \le \lambda_n,\
\sum_{i=1}^n \lambda_i = 0,\ \sum_{i=1}^n \lambda_i^2 = n - 1\}$. -/
def orderedUnitSphere (n : ℕ) : Set (Fin n → ℝ) :=
  {lam | Monotone lam ∧ ∑ i : Fin n, lam i = 0 ∧ ∑ i : Fin n, lam i ^ 2 = (n : ℝ) - 1}
/-- Definitional unfolding of `orderedUnitSphere`. -/
theorem orderedUnitSphere_def (n : ℕ) :
    orderedUnitSphere n =
      {lam | Monotone lam ∧ ∑ i : Fin n, lam i = 0 ∧ ∑ i : Fin n, lam i ^ 2 = (n : ℝ) - 1} := by
  unfold orderedUnitSphere; rfl
/-- Membership characterization for `orderedUnitSphere`. -/
@[simp, grind =]
theorem mem_orderedUnitSphere_iff {n : ℕ} {lam : Fin n → ℝ} :
    lam ∈ orderedUnitSphere n ↔
      Monotone lam ∧ ∑ i : Fin n, lam i = 0 ∧ ∑ i : Fin n, lam i ^ 2 = (n : ℝ) - 1 := by
  rw [orderedUnitSphere_def]; rfl

/-- `orderedUnitSphere n` is a subset of `orderedZeroSumCone n`. -/
theorem orderedUnitSphere_subset_orderedZeroSumCone (n : ℕ) :
    orderedUnitSphere n ⊆ orderedZeroSumCone n := fun _ h ↦ ⟨h.1, h.2.1⟩

/-- For `2 ≤ n`, the zero vector does not belong to `orderedUnitSphere n`. -/
theorem zero_not_mem_orderedUnitSphere {n : ℕ} (hn : 2 ≤ n) :
    (0 : Fin n → ℝ) ∉ orderedUnitSphere n := by
  intro h0
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq := h0.2.2
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsq
  linarith

/-- Every element of `orderedUnitSphere n` (`2 ≤ n`) is nonzero. -/
theorem ne_zero_of_mem_orderedUnitSphere {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hlam : lam ∈ orderedUnitSphere n) : lam ≠ 0 :=
  fun h0 ↦ zero_not_mem_orderedUnitSphere hn (h0 ▸ hlam)

/-- `orderedUnitSphere n` is closed in `Fin n → ℝ`. -/
theorem isClosed_orderedUnitSphere (n : ℕ) : IsClosed (orderedUnitSphere n) := by
  have heq : orderedUnitSphere n =
      orderedZeroSumCone n ∩ {lam : Fin n → ℝ | ∑ i : Fin n, lam i ^ 2 = (n : ℝ) - 1} := by
    ext lam; simp [orderedUnitSphere_def, orderedZeroSumCone_def, and_assoc]
  rw [heq]
  have hc : Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, lam i ^ 2) := by fun_prop
  exact (isClosed_orderedZeroSumCone n).inter (isClosed_eq hc continuous_const)

/-- `orderedUnitSphere n` is compact in `Fin n → ℝ`. -/
theorem isCompact_orderedUnitSphere (n : ℕ) : IsCompact (orderedUnitSphere n) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_orderedUnitSphere n) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ))
    (r := √(max 0 ((n : ℝ) - 1)))).subset fun lam hlam ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hle_sum : lam i ^ 2 ≤ ∑ j : Fin n, lam j ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (lam j)) (Finset.mem_univ i)
  have hle_max : lam i ^ 2 ≤ max 0 ((n : ℝ) - 1) :=
    (hle_sum.trans_eq hlam.2.2).trans (le_max_right 0 _)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hle_max

/-- Studentized order-statistic vector $i \mapsto (X_{(i)} - \overline{X}_n) / S_n$ on
`Fin n → ℝ`, returning `0` via totalized division when $S_n = 0$. -/
def studentizedOrderVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x) /
    ProbabilityTheory.unbiasedSampleStdDev x
/-- Definitional unfolding of `studentizedOrderVec`. -/
theorem studentizedOrderVec_def {n : ℕ} (x : Fin n → ℝ) :
    studentizedOrderVec x =
      fun i ↦ (TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x) /
        ProbabilityTheory.unbiasedSampleStdDev x := by
  unfold studentizedOrderVec; rfl
/-- Coordinatewise evaluation of `studentizedOrderVec`. -/
@[simp, grind =]
theorem studentizedOrderVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    studentizedOrderVec x i =
      (TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x) /
        ProbabilityTheory.unbiasedSampleStdDev x := by
  rw [studentizedOrderVec_def]

/-- `studentizedOrderVec` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_studentizedOrderVec {n : ℕ} :
    Measurable (studentizedOrderVec : (Fin n → ℝ) → Fin n → ℝ) :=
  measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_centeredOrderVec).div
      ProbabilityTheory.measurable_unbiasedSampleStdDev

/-- For `2 ≤ n`, `0 < unbiasedSampleStdDev x` holds if and only if `x` has at least two distinct
coordinates. -/
theorem unbiasedSampleStdDev_pos_iff_exists_ne {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    0 < ProbabilityTheory.unbiasedSampleStdDev x ↔ ∃ i j, x i ≠ x j := by
  have h0 : ProbabilityTheory.unbiasedSampleStdDev x = 0 ↔ ∀ i j, x i = x j := by
    rw [← sq_eq_zero_iff, ProbabilityTheory.unbiasedSampleStdDev_sq]
    exact ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff (by simpa using hn) x
  have hne := not_congr h0; push Not at hne; rw [← hne]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (ProbabilityTheory.unbiasedSampleStdDev_nonneg x) h.symm⟩

/-- Whenever `0 < unbiasedSampleStdDev x`, `centeredOrderVec x` factors as
`unbiasedSampleStdDev x • studentizedOrderVec x`. -/
theorem centeredOrderVec_eq_smul_studentizedOrderVec {n : ℕ} {x : Fin n → ℝ}
    (hsd : 0 < ProbabilityTheory.unbiasedSampleStdDev x) :
    centeredOrderVec x = ProbabilityTheory.unbiasedSampleStdDev x • studentizedOrderVec x := by
  ext i
  simp only [centeredOrderVec_apply, Pi.smul_apply, smul_eq_mul, studentizedOrderVec_apply]
  exact (mul_div_cancel₀ _ hsd.ne').symm

/-- For `2 ≤ n` and `0 < unbiasedSampleStdDev x`, `studentizedOrderVec x` belongs to the compact
unit-variance slice `orderedUnitSphere n`. -/
theorem studentizedOrderVec_mem_orderedUnitSphere {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hsd : 0 < ProbabilityTheory.unbiasedSampleStdDev x) :
    studentizedOrderVec x ∈ orderedUnitSphere n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hsmul : studentizedOrderVec x =
      (ProbabilityTheory.unbiasedSampleStdDev x)⁻¹ • centeredOrderVec x := by
    ext i; simp [studentizedOrderVec_apply, centeredOrderVec_apply, div_eq_inv_mul]
  have hcone : studentizedOrderVec x ∈ orderedZeroSumCone n := by
    rw [hsmul]
    exact smul_mem_orderedZeroSumCone (inv_nonneg.mpr hsd.le)
      (centeredOrderVec_mem_orderedZeroSumCone x)
  refine ⟨hcone.1, hcone.2, ?_⟩
  simp_rw [studentizedOrderVec_apply, ← centeredOrderVec_apply, div_pow, ← Finset.sum_div,
    sum_sq_centeredOrderVec, ProbabilityTheory.unbiasedSampleStdDev_sq,
    ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin]
  have hss_ne : ∑ i : Fin n, (x i - ProbabilityTheory.sampleMean x) ^ 2 ≠ 0 := fun h0 ↦ by
    have hsd0 : ProbabilityTheory.unbiasedSampleStdDev x ^ 2 = 0 := by
      rw [ProbabilityTheory.unbiasedSampleStdDev_sq, ProbabilityTheory.unbiasedSampleVariance_def,
        Fintype.card_fin, h0, zero_div]
    exact hsd.ne' (sq_eq_zero_iff.mp hsd0)
  field_simp [hn1_pos.ne', hss_ne]

/-- Variant of `studentizedOrderVec_mem_orderedUnitSphere` under `∃ i j, x i ≠ x j`. -/
theorem studentizedOrderVec_mem_orderedUnitSphere_of_exists_ne {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} (hx : ∃ i j, x i ≠ x j) :
    studentizedOrderVec x ∈ orderedUnitSphere n :=
  studentizedOrderVec_mem_orderedUnitSphere hn
    ((unbiasedSampleStdDev_pos_iff_exists_ne hn x).mpr hx)

/-- For `2 ≤ n`, the compact slice `orderedUnitSphere n` is nonempty. -/
theorem nonempty_orderedUnitSphere {n : ℕ} (hn : 2 ≤ n) : (orderedUnitSphere n).Nonempty := by
  let x : Fin n → ℝ := fun i ↦ ((i : ℕ) : ℝ)
  have hx : ∃ i j, x i ≠ x j := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [x]⟩
  exact ⟨studentizedOrderVec x, studentizedOrderVec_mem_orderedUnitSphere_of_exists_ne hn hx⟩

/-! ### 2. Feasible Definite Functions and Feasible Definite Statistics -/

/-- Predicate asserting that `U : (Fin n → ℝ) → ℝ` is a homogeneous feasible definite function on
`orderedZeroSumCone n` of positive homogeneity degree `p`. -/
def IsFeasibleDefinite (n : ℕ) (p : ℝ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  0 < p ∧ ContinuousOn U (orderedZeroSumCone n) ∧
    (∀ lam ∈ orderedZeroSumCone n, 0 ≤ U lam) ∧
    (∀ lam ∈ orderedZeroSumCone n, U lam = 0 ↔ lam = 0) ∧
    (∀ s > 0, ∀ lam ∈ orderedZeroSumCone n, U (s • lam) = s ^ p * U lam)
/-- Definitional unfolding of `IsFeasibleDefinite`. -/
theorem isFeasibleDefinite_def (n : ℕ) (p : ℝ) (U : (Fin n → ℝ) → ℝ) :
    IsFeasibleDefinite n p U =
      (0 < p ∧ ContinuousOn U (orderedZeroSumCone n) ∧
        (∀ lam ∈ orderedZeroSumCone n, 0 ≤ U lam) ∧
        (∀ lam ∈ orderedZeroSumCone n, U lam = 0 ↔ lam = 0) ∧
        (∀ s > 0, ∀ lam ∈ orderedZeroSumCone n, U (s • lam) = s ^ p * U lam)) := by
  unfold IsFeasibleDefinite; rfl
/-- Characterization of `IsFeasibleDefinite` as a conjunction of its defining properties. -/
theorem isFeasibleDefinite_iff {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ} :
    IsFeasibleDefinite n p U ↔
      0 < p ∧ ContinuousOn U (orderedZeroSumCone n) ∧
        (∀ lam ∈ orderedZeroSumCone n, 0 ≤ U lam) ∧
        (∀ lam ∈ orderedZeroSumCone n, U lam = 0 ↔ lam = 0) ∧
        (∀ s > 0, ∀ lam ∈ orderedZeroSumCone n, U (s • lam) = s ^ p * U lam) := by
  rw [isFeasibleDefinite_def]

/-- Positivity of the homogeneity degree `p` of a feasible definite function. -/
theorem IsFeasibleDefinite.degree_pos {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) : 0 < p := hU.1
/-- Continuity of a feasible definite function on `orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.continuousOn {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) : ContinuousOn U (orderedZeroSumCone n) := hU.2.1
/-- Nonnegativity of a feasible definite function on `orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.nonneg {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) {lam : Fin n → ℝ} (hlam : lam ∈ orderedZeroSumCone n) :
    0 ≤ U lam := hU.2.2.1 lam hlam
/-- Definiteness of a feasible definite function on `orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.eq_zero_iff {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) {lam : Fin n → ℝ} (hlam : lam ∈ orderedZeroSumCone n) :
    U lam = 0 ↔ lam = 0 := hU.2.2.2.1 lam hlam
/-- Every feasible definite function maps `0` to `0`. -/
theorem IsFeasibleDefinite.map_zero {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) : U 0 = 0 :=
  (hU.eq_zero_iff (zero_mem_orderedZeroSumCone n)).mpr rfl
/-- Strict positivity of a feasible definite function at every nonzero point of
`orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.pos_of_ne_zero {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) {lam : Fin n → ℝ} (hlam : lam ∈ orderedZeroSumCone n)
    (hne : lam ≠ 0) : 0 < U lam :=
  lt_of_le_of_ne (hU.nonneg hlam) fun h0 ↦ hne ((hU.eq_zero_iff hlam).mp h0.symm)
/-- Positive homogeneity of degree `p` for `0 < s` on `orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.smul_pos {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) {s : ℝ} (hs : 0 < s) {lam : Fin n → ℝ}
    (hlam : lam ∈ orderedZeroSumCone n) : U (s • lam) = s ^ p * U lam := hU.2.2.2.2 s hs lam hlam

/-- Nonnegative homogeneity of degree `p` for `0 ≤ s` on `orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.smul_nonneg {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) {s : ℝ} (hs : 0 ≤ s) {lam : Fin n → ℝ}
    (hlam : lam ∈ orderedZeroSumCone n) : U (s • lam) = s ^ p * U lam := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [zero_smul, hU.map_zero, Real.zero_rpow hU.degree_pos.ne', zero_mul]
  · exact hU.smul_pos hpos hlam

/-- Composing a feasible definite function `U` with any measurable map taking values in
`orderedZeroSumCone n` yields a Borel measurable real-valued map, requiring no regularity of `U`
outside `orderedZeroSumCone n`. -/
theorem IsFeasibleDefinite.measurable_comp {α : Type*} [MeasurableSpace α] {n : ℕ} {p : ℝ}
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n p U) {f : α → Fin n → ℝ}
    (hf : Measurable f) (hmem : ∀ a, f a ∈ orderedZeroSumCone n) :
    Measurable (fun a ↦ U (f a)) :=
  (continuousOn_iff_continuous_domRestrict.mp hU.continuousOn).measurable.comp
    (hf.subtype_mk (h := hmem))

/-- Feasible definite statistic
$Z_n(x) = U(X_{(1)} - \overline{X}_n, \dots, X_{(n)} - \overline{X}_n)$ associated with `U`. -/
def feasibleStatistic {n : ℕ} (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ := U (centeredOrderVec x)
/-- Definitional unfolding of `feasibleStatistic`. -/
theorem feasibleStatistic_def {n : ℕ} (U : (Fin n → ℝ) → ℝ) :
    feasibleStatistic U = fun x ↦ U (centeredOrderVec x) := by unfold feasibleStatistic; rfl
/-- Pointwise evaluation of `feasibleStatistic`. -/
@[simp, grind =]
theorem feasibleStatistic_apply {n : ℕ} (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    feasibleStatistic U x = U (centeredOrderVec x) := by rw [feasibleStatistic_def]

/-- Shift invariance of `feasibleStatistic`. -/
theorem feasibleStatistic_add_const {n : ℕ} (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (c : ℝ) :
    feasibleStatistic U (fun i ↦ x i + c) = feasibleStatistic U x := by
  rw [feasibleStatistic_apply, centeredOrderVec_add_const, feasibleStatistic_apply]

/-- Permutation invariance of `feasibleStatistic`. -/
theorem feasibleStatistic_comp_perm {n : ℕ} (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : feasibleStatistic U (x ∘ σ) = feasibleStatistic U x := by
  rw [feasibleStatistic_apply, centeredOrderVec_comp_perm, feasibleStatistic_apply]

/-- Nonnegativity of `feasibleStatistic U` for every feasible definite function `U`. -/
theorem IsFeasibleDefinite.feasibleStatistic_nonneg {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) (x : Fin n → ℝ) : 0 ≤ feasibleStatistic U x :=
  hU.nonneg (centeredOrderVec_mem_orderedZeroSumCone x)

/-- Vanishing characterization of `feasibleStatistic U`: `feasibleStatistic U x = 0` holds if and
only if all coordinates of `x` coincide. -/
theorem IsFeasibleDefinite.feasibleStatistic_eq_zero_iff {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) (x : Fin n → ℝ) :
    feasibleStatistic U x = 0 ↔ ∀ i j, x i = x j := by
  rw [feasibleStatistic_apply, hU.eq_zero_iff (centeredOrderVec_mem_orderedZeroSumCone x),
    centeredOrderVec_eq_zero_iff]

/-- Positive scaling homogeneity of `feasibleStatistic U` for `0 < s`. -/
theorem IsFeasibleDefinite.feasibleStatistic_const_mul_of_pos {n : ℕ} {p : ℝ}
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n p U) {s : ℝ} (hs : 0 < s)
    (x : Fin n → ℝ) :
    feasibleStatistic U (fun i ↦ s * x i) = s ^ p * feasibleStatistic U x := by
  simp only [feasibleStatistic_apply]
  rw [centeredOrderVec_const_mul_of_nonneg hs.le,
    hU.smul_pos hs (centeredOrderVec_mem_orderedZeroSumCone x)]

/-- Nonnegative scaling homogeneity of `feasibleStatistic U` for `0 ≤ s`. -/
theorem IsFeasibleDefinite.feasibleStatistic_const_mul_of_nonneg {n : ℕ} {p : ℝ}
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n p U) {s : ℝ} (hs : 0 ≤ s)
    (x : Fin n → ℝ) :
    feasibleStatistic U (fun i ↦ s * x i) = s ^ p * feasibleStatistic U x := by
  simp only [feasibleStatistic_apply]
  rw [centeredOrderVec_const_mul_of_nonneg hs,
    hU.smul_nonneg hs (centeredOrderVec_mem_orderedZeroSumCone x)]

/-- Every feasible definite statistic is unconditionally Borel measurable on `Fin n → ℝ` (even
without regularity assumptions on `U` outside `orderedZeroSumCone n`). -/
theorem IsFeasibleDefinite.measurable_feasibleStatistic {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) : Measurable (feasibleStatistic U) :=
  hU.measurable_comp measurable_centeredOrderVec centeredOrderVec_mem_orderedZeroSumCone

/-- For `2 ≤ n` and any degree-`1` feasible definite function `U`, `feasibleStatistic U x` factors
identically as `unbiasedSampleStdDev x * U (studentizedOrderVec x)`. -/
theorem IsFeasibleDefinite.feasibleStatistic_eq_mul_studentizedOrderVec {n : ℕ} (hn : 2 ≤ n)
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U) (x : Fin n → ℝ) :
    feasibleStatistic U x =
      ProbabilityTheory.unbiasedSampleStdDev x * U (studentizedOrderVec x) := by
  rcases lt_or_eq_of_le (ProbabilityTheory.unbiasedSampleStdDev_nonneg x) with hpos | h0
  · have hmem : studentizedOrderVec x ∈ orderedZeroSumCone n :=
      orderedUnitSphere_subset_orderedZeroSumCone n
        (studentizedOrderVec_mem_orderedUnitSphere hn hpos)
    rw [feasibleStatistic_apply, centeredOrderVec_eq_smul_studentizedOrderVec hpos,
      hU.smul_pos hpos hmem, Real.rpow_one]
  · have hconst : ∀ i j, x i = x j := by
      have hvar0 : ProbabilityTheory.unbiasedSampleVariance x = 0 := by
        rw [← ProbabilityTheory.unbiasedSampleStdDev_sq, ← h0, sq, zero_mul]
      exact (ProbabilityTheory.unbiasedSampleVariance_eq_zero_iff (by simpa using hn) x).mp hvar0
    rw [(hU.feasibleStatistic_eq_zero_iff x).mpr hconst, ← h0, zero_mul]

/-- For `2 ≤ n`, `IsFeasibleDefinite n 1 U`, and `0 < unbiasedSampleStdDev x`, the ratio
`feasibleStatistic U x / unbiasedSampleStdDev x` equals `U (studentizedOrderVec x)`. -/
theorem IsFeasibleDefinite.feasibleStatistic_div_unbiasedSampleStdDev_eq {n : ℕ} (hn : 2 ≤ n)
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U) {x : Fin n → ℝ}
    (hsd : 0 < ProbabilityTheory.unbiasedSampleStdDev x) :
    feasibleStatistic U x / ProbabilityTheory.unbiasedSampleStdDev x =
      U (studentizedOrderVec x) := by
  rw [hU.feasibleStatistic_eq_mul_studentizedOrderVec hn x, mul_div_cancel_left₀ _ hsd.ne']

/-- Scale-normalized representation of `feasibleStatistic U x / sampleMean x` for `1 ≤ n`,
`IsFeasibleDefinite n 1 U`, and `0 < sampleMean x`. -/
theorem IsFeasibleDefinite.feasibleStatistic_div_sampleMean_eq {n : ℕ} (hn : 1 ≤ n)
    {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U) {x : Fin n → ℝ}
    (hm : 0 < ProbabilityTheory.sampleMean x) :
    feasibleStatistic U x / ProbabilityTheory.sampleMean x =
      U (fun i ↦ TauCeti.orderStatistic i x / ProbabilityTheory.sampleMean x - 1) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hscaled := hU.feasibleStatistic_const_mul_of_pos (inv_pos.mpr hm) x
  rw [Real.rpow_one, inv_mul_eq_div] at hscaled
  rw [← hscaled, feasibleStatistic_apply]
  congr 1; ext i
  have hmono : Monotone (fun u : ℝ ↦ (ProbabilityTheory.sampleMean x)⁻¹ * u) :=
    fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hm.le)
  have hcomp : (fun j : Fin n ↦ (ProbabilityTheory.sampleMean x)⁻¹ * x j) =
      (fun u : ℝ ↦ (ProbabilityTheory.sampleMean x)⁻¹ * u) ∘ x := rfl
  rw [centeredOrderVec_apply, ProbabilityTheory.sampleMean_const_mul, inv_mul_cancel₀ hm.ne',
    hcomp, TauCeti.orderStatistic_comp_of_monotone _ hmono, inv_mul_eq_div]

/-- Pitman--Marsaglia ratio independence for degree-`1` feasible definite statistics: for `1 ≤ n`
and mutually independent random variables sharing a Gamma law `μ`, the sample mean is independent
of `feasibleStatistic U / sampleMean`. -/
theorem IsFeasibleDefinite.indepFun_sampleMean_feasibleStatistic_div_of_isGammaLaw {n : ℕ}
    (hn : 1 ≤ n) {U : (Fin n → ℝ) → ℝ} (hU : IsFeasibleDefinite n 1 U) {μ : Measure ℝ}
    (hμ : ProbabilityTheory.IsGammaLaw μ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    IndepFun (fun ω ↦ ProbabilityTheory.sampleMean (fun i ↦ X i ω))
      (fun ω ↦ feasibleStatistic U (fun i ↦ X i ω) /
        ProbabilityTheory.sampleMean (fun i ↦ X i ω)) P := by
  have hae_pos : ∀ᵐ ω ∂P, ∀ i : Fin n, 0 < X i ω := by
    refine ae_all_iff.mpr fun i ↦ (ae_map_iff (hlaw i).aemeasurable measurableSet_Ioi).mp ?_
    rw [(hlaw i).map_eq]; exact hμ.ae_pos
  refine ((ProbabilityTheory.indepFun_sampleMean_div_vec_of_isGammaLaw hn hμ hind hlaw).comp
    measurable_id hU.measurable_feasibleStatistic).congr EventuallyEq.rfl ?_
  filter_upwards [hae_pos] with ω hω
  have hm : 0 < ProbabilityTheory.sampleMean (fun j ↦ X j ω) := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    exact div_pos (Finset.sum_pos (fun j _ ↦ hω j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩)
      (Nat.cast_pos.mpr hn)
  dsimp only [Function.comp_apply, id_eq]
  rw [show (fun i ↦ X i ω / ProbabilityTheory.sampleMean (fun j ↦ X j ω)) =
      fun i ↦ (ProbabilityTheory.sampleMean (fun j ↦ X j ω))⁻¹ * X i ω
      from funext fun _ ↦ div_eq_inv_mul _ _,
    hU.feasibleStatistic_const_mul_of_pos (inv_pos.mpr hm), Real.rpow_one, inv_mul_eq_div]

/-- Raising a feasible definite function of homogeneity degree `p` to the power `1 / p` produces a
feasible definite function of homogeneity degree `1`. -/
theorem IsFeasibleDefinite.rpow_inv {n : ℕ} {p : ℝ} {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n p U) :
    IsFeasibleDefinite n 1 (fun lam ↦ (U lam) ^ (1 / p)) := by
  have hp := hU.degree_pos
  refine ⟨zero_lt_one,
    hU.continuousOn.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp.le),
    fun lam hlam ↦ Real.rpow_nonneg (hU.nonneg hlam) _,
    fun lam hlam ↦ ?_,
    fun s hs lam hlam ↦ ?_⟩
  · dsimp only
    rw [Real.rpow_eq_zero (hU.nonneg hlam) (one_div_ne_zero hp.ne'), hU.eq_zero_iff hlam]
  · dsimp only
    rw [hU.smul_pos hs hlam, Real.mul_rpow (Real.rpow_nonneg hs.le p) (hU.nonneg hlam),
      ← Real.rpow_mul hs.le, mul_one_div_cancel hp.ne']

/-- Pointwise identity relating `feasibleStatistic` of `(U ·) ^ (1 / p)` to the `(1 / p)`-th power
of `feasibleStatistic U`. -/
theorem feasibleStatistic_rpow_inv {n : ℕ} {p : ℝ} (U : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    feasibleStatistic (fun lam ↦ (U lam) ^ (1 / p)) x = (feasibleStatistic U x) ^ (1 / p) := by
  simp only [feasibleStatistic_apply]

/-- For `2 ≤ n`, the sample mean cannot be represented as `feasibleStatistic U` for any function
`U : (Fin n → ℝ) → ℝ`. -/
theorem not_exists_sampleMean_eq_feasibleStatistic {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ U : (Fin n → ℝ) → ℝ,
      (ProbabilityTheory.sampleMean : (Fin n → ℝ) → ℝ) = feasibleStatistic U := by
  rintro ⟨U, hU⟩
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let x₁ : Fin n → ℝ := fun _ ↦ 1
  let x₂ : Fin n → ℝ := fun _ ↦ 2
  have hc1 : centeredOrderVec x₁ = 0 := (centeredOrderVec_eq_zero_iff x₁).mpr fun _ _ ↦ rfl
  have hc2 : centeredOrderVec x₂ = 0 := (centeredOrderVec_eq_zero_iff x₂).mpr fun _ _ ↦ rfl
  have hm1 : ProbabilityTheory.sampleMean x₁ = U 0 := by
    simpa [feasibleStatistic_apply, hc1] using congrFun hU x₁
  have hm2 : ProbabilityTheory.sampleMean x₂ = U 0 := by
    simpa [feasibleStatistic_apply, hc2] using congrFun hU x₂
  rw [ProbabilityTheory.sampleMean_const] at hm1 hm2; linarith

/-! ### 3. Compactness Sandwich on the Unit-Variance Slice and Almost-Sure Ratio Bounds -/

/-- For `2 ≤ n` and any degree-`1` feasible definite function `U`, there exist constants
`0 < cLower < cUpper` bounding `U` from below and above on the entire compact slice
`orderedUnitSphere n`. -/
theorem exists_pos_bounds_on_orderedUnitSphere {n : ℕ} (hn : 2 ≤ n) {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n 1 U) :
    ∃ cLower cUpper : ℝ, 0 < cLower ∧ cLower < cUpper ∧
      ∀ lam ∈ orderedUnitSphere n, cLower ≤ U lam ∧ U lam ≤ cUpper := by
  have hcomp : IsCompact (orderedUnitSphere n) := isCompact_orderedUnitSphere n
  have hne : (orderedUnitSphere n).Nonempty := nonempty_orderedUnitSphere hn
  have hcont : ContinuousOn U (orderedUnitSphere n) :=
    hU.continuousOn.mono (orderedUnitSphere_subset_orderedZeroSumCone n)
  obtain ⟨lamMin, hMin_mem, hMin⟩ := hcomp.exists_isMinOn hne hcont
  obtain ⟨lamMax, _, hMax⟩ := hcomp.exists_isMaxOn hne hcont
  have hpos : 0 < U lamMin :=
    hU.pos_of_ne_zero (orderedUnitSphere_subset_orderedZeroSumCone n hMin_mem)
      (ne_zero_of_mem_orderedUnitSphere hn hMin_mem)
  have hle_minmax : U lamMin ≤ U lamMax := isMaxOn_iff.mp hMax lamMin hMin_mem
  refine ⟨U lamMin, U lamMax + 1, hpos, by linarith, fun lam hlam ↦ ?_⟩
  exact ⟨isMinOn_iff.mp hMin lam hlam, by linarith [isMaxOn_iff.mp hMax lam hlam]⟩

/-- Under an atomless probability law `F` and `2 ≤ n`, an i.i.d. sample `X : Fin n → Ω → ℝ` has
strictly positive sample standard deviation almost surely. -/
theorem ae_unbiasedSampleStdDev_pos {n : ℕ} (hn : 2 ≤ n) {F : Measure ℝ}
    [IsProbabilityMeasure F] [NullSingletonClass F] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) F P) :
    ∀ᵐ ω ∂P, 0 < ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ X i ω) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let _ : IsProbabilityMeasure P := (hlaw i₀).isProbabilityMeasure
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hlaw_pair : HasLaw (fun ω ↦ (X i₀ ω, X i₁ ω)) (F.prod F) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hlaw i₀) (hlaw i₁)).mp (hind.indepFun hi₀₁)
  have hdiag_zero : (F.prod F) (Set.diagonal ℝ) = 0 := by
    rw [Measure.prod_apply isClosed_diagonal.measurableSet]
    have hslice : ∀ x : ℝ, F (Prod.mk x ⁻¹' Set.diagonal ℝ) = 0 := fun x ↦ by
      have hset : Prod.mk x ⁻¹' Set.diagonal ℝ = ({x} : Set ℝ) := by
        ext y; simp [Set.mem_diagonal_iff, eq_comm]
      rw [hset]; exact measure_singleton x
    simp [hslice]
  have hae_ne : ∀ᵐ ω ∂P, X i₀ ω ≠ X i₁ ω := by
    rw [ae_iff]
    have hpre : {ω | ¬ X i₀ ω ≠ X i₁ ω} = (fun ω ↦ (X i₀ ω, X i₁ ω)) ⁻¹' Set.diagonal ℝ := by
      ext ω; simp
    rw [hpre,
      ← Measure.map_apply_of_aemeasurable hlaw_pair.aemeasurable isClosed_diagonal.measurableSet,
      hlaw_pair.map_eq]
    exact hdiag_zero
  filter_upwards [hae_ne] with ω hω
  exact (unbiasedSampleStdDev_pos_iff_exists_ne hn (fun i ↦ X i ω)).mpr ⟨i₀, i₁, hω⟩

/-- Under an atomless probability law `F` and `2 ≤ n`, `studentizedOrderVec (X · ω)` lies in
`orderedUnitSphere n` almost surely. -/
theorem ae_studentizedOrderVec_mem_orderedUnitSphere {n : ℕ} (hn : 2 ≤ n) {F : Measure ℝ}
    [IsProbabilityMeasure F] [NullSingletonClass F] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) F P) :
    ∀ᵐ ω ∂P, studentizedOrderVec (fun i ↦ X i ω) ∈ orderedUnitSphere n := by
  filter_upwards [ae_unbiasedSampleStdDev_pos hn hind hlaw] with ω hω
  exact studentizedOrderVec_mem_orderedUnitSphere hn hω

/-- Almost-sure two-sided positive bounds for the ratio of any degree-`1` feasible definite
statistic to the sample standard deviation under atomless i.i.d. sampling (`2 ≤ n`). -/
theorem lemma1_ae_bounds {n : ℕ} (hn : 2 ≤ n) {U : (Fin n → ℝ) → ℝ}
    (hU : IsFeasibleDefinite n 1 U) {F : Measure ℝ} [IsProbabilityMeasure F]
    [NullSingletonClass F] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) F P) :
    ∃ cLower cUpper : ℝ, 0 < cLower ∧ cLower < cUpper ∧
      ∀ᵐ ω ∂P,
        cLower ≤ feasibleStatistic U (fun i ↦ X i ω) /
            ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ X i ω) ∧
          feasibleStatistic U (fun i ↦ X i ω) /
            ProbabilityTheory.unbiasedSampleStdDev (fun i ↦ X i ω) ≤ cUpper := by
  obtain ⟨cLower, cUpper, hc0, hlt, hbounds⟩ := exists_pos_bounds_on_orderedUnitSphere hn hU
  refine ⟨cLower, cUpper, hc0, hlt, ?_⟩
  filter_upwards [ae_unbiasedSampleStdDev_pos hn hind hlaw] with ω hω
  rw [hU.feasibleStatistic_div_unbiasedSampleStdDev_eq hn hω]
  exact hbounds _ (studentizedOrderVec_mem_orderedUnitSphere hn hω)

/-! ### 4. Explicit Base Functions and Algebraic Identities for Specific Statistics -/

/-- Sample-range base function $\lambda \mapsto \lambda_n - \lambda_1$ on `Fin n → ℝ` (returning `0`
when `n = 0`). -/
def rangeBaseFun (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ - lam ⟨0, h⟩ else 0
/-- Definitional unfolding of `rangeBaseFun`. -/
theorem rangeBaseFun_def (n : ℕ) (lam : Fin n → ℝ) :
    rangeBaseFun n lam =
      if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h zero_lt_one⟩ - lam ⟨0, h⟩ else 0 := by
  unfold rangeBaseFun; rfl
/-- Evaluation of `rangeBaseFun` at `n = 0`. -/
@[simp, grind =]
theorem rangeBaseFun_zero (lam : Fin 0 → ℝ) : rangeBaseFun 0 lam = 0 := by simp [rangeBaseFun_def]
/-- Evaluation of `rangeBaseFun` for `0 < n`. -/
theorem rangeBaseFun_of_pos {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    rangeBaseFun n lam = lam ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ - lam ⟨0, hn⟩ := by
  rw [rangeBaseFun_def, dite_eq_left hn]
/-- Evaluation of `rangeBaseFun` on `Fin (m + 1) → ℝ`. -/
@[simp, grind =]
theorem rangeBaseFun_succ {m : ℕ} (lam : Fin (m + 1) → ℝ) :
    rangeBaseFun (m + 1) lam = lam (Fin.last m) - lam 0 := by
  rw [rangeBaseFun_of_pos (Nat.succ_pos m)]; rfl

/-- For `2 ≤ n`, `rangeBaseFun n` is a feasible definite function of degree `1`. -/
theorem isFeasibleDefinite_rangeBaseFun {n : ℕ} (hn : 2 ≤ n) :
    IsFeasibleDefinite n 1 (rangeBaseFun n) := by
  have hpos : 0 < n := by omega
  have heq : rangeBaseFun n =
      fun lam : Fin n → ℝ ↦ lam ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ - lam ⟨0, hpos⟩ :=
    funext (rangeBaseFun_of_pos hpos)
  have hcont : Continuous
      (fun lam : Fin n → ℝ ↦ lam ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ - lam ⟨0, hpos⟩) := by
    fun_prop
  refine ⟨zero_lt_one, heq ▸ hcont.continuousOn, ?_, ?_, ?_⟩
  · intro lam hlam
    rw [rangeBaseFun_of_pos hpos, sub_nonneg]
    exact hlam.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
  · intro lam hlam
    rw [rangeBaseFun_of_pos hpos, sub_eq_zero]
    exact ⟨fun h ↦ eq_zero_of_endpoints_eq_mem_orderedZeroSumCone hpos hlam h.symm,
      fun h ↦ by simp [h]⟩
  · intro s _ lam _
    rw [rangeBaseFun_of_pos hpos, rangeBaseFun_of_pos hpos, Real.rpow_one]
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The feasible statistic associated with `rangeBaseFun n` equals `ProbabilityTheory.sampleRange`.
-/
theorem feasibleStatistic_rangeBaseFun_eq_sampleRange {n : ℕ} (x : Fin n → ℝ) :
    feasibleStatistic (rangeBaseFun n) x = ProbabilityTheory.sampleRange x := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · rw [feasibleStatistic_apply, rangeBaseFun_of_pos hpos,
      ProbabilityTheory.sampleRange_eq_sub hpos, centeredOrderVec_apply, centeredOrderVec_apply]
    ring

/-- Linear L-statistic base function $\lambda \mapsto \sum_{i=1}^n a_i \lambda_i$ on `Fin n → ℝ`. -/
def linearBaseFun {n : ℕ} (a : Fin n → ℝ) (lam : Fin n → ℝ) : ℝ := ∑ i : Fin n, a i * lam i
/-- Definitional unfolding of `linearBaseFun`. -/
theorem linearBaseFun_def {n : ℕ} (a : Fin n → ℝ) :
    linearBaseFun a = fun lam ↦ ∑ i : Fin n, a i * lam i := by unfold linearBaseFun; rfl
/-- Pointwise evaluation of `linearBaseFun`. -/
@[simp, grind =]
theorem linearBaseFun_apply {n : ℕ} (a lam : Fin n → ℝ) :
    linearBaseFun a lam = ∑ i : Fin n, a i * lam i := by rw [linearBaseFun_def]

private lemma mul_linearBaseFun_eq_half_sum_pairs {n : ℕ} (a lam : Fin n → ℝ)
    (hsum : ∑ j : Fin n, lam j = 0) :
    (n : ℝ) * linearBaseFun a lam =
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (lam i - lam j) := by
  have hexp : ∀ i j : Fin n, (a i - a j) * (lam i - lam j) =
      (a i * lam i + a j * lam j) - (a i * lam j + a j * lam i) := fun _ _ ↦ by ring
  rw [linearBaseFun_apply]
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum,
    mul_zero, add_zero, sub_zero, mul_assoc]
  ring

private lemma sub_mul_sub_nonneg_of_monotone {n : ℕ} {a lam : Fin n → ℝ}
    (ha : Monotone a) (hlam : Monotone lam) (i j : Fin n) :
    0 ≤ (a i - a j) * (lam i - lam j) := by
  rcases le_total i j with hij | hji
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hij)) (sub_nonpos.mpr (hlam hij))
  · exact mul_nonneg (sub_nonneg.mpr (ha hji)) (sub_nonneg.mpr (hlam hji))

/-- For any monotone, non-constant weight tuple `a : Fin n → ℝ`, `linearBaseFun a` is a feasible
definite function of degree `1`. -/
theorem isFeasibleDefinite_linearBaseFun {n : ℕ} {a : Fin n → ℝ} (ha_mono : Monotone a)
    (ha_ne : ∃ i j, a i ≠ a j) : IsFeasibleDefinite n 1 (linearBaseFun a) := by
  obtain ⟨i₁, j₁, hij_ne⟩ := ha_ne
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  let k₀ : Fin n := ⟨0, hpos⟩
  let k₁ : Fin n := ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩
  have ha_lt : a k₀ < a k₁ := by
    refine lt_of_le_of_ne (ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))) fun heq ↦ hij_ne ?_
    have hval : ∀ k : Fin n, a k = a k₀ := fun k ↦
      le_antisymm ((ha_mono (Fin.mk_le_mk.mpr (by omega))).trans heq.symm.le)
        (ha_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    exact (hval i₁).trans (hval j₁).symm
  have hcont : Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, a i * lam i) := by fun_prop
  refine ⟨zero_lt_one, linearBaseFun_def a ▸ hcont.continuousOn, ?_, ?_, ?_⟩
  · intro lam hlam
    have hnn : 0 ≤ (n : ℝ) * linearBaseFun a lam := by
      rw [mul_linearBaseFun_eq_half_sum_pairs a lam hlam.2]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        sub_mul_sub_nonneg_of_monotone ha_mono hlam.1 i j)
    exact nonneg_of_mul_nonneg_right hnn hn_pos
  · intro lam hlam
    refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, linearBaseFun_apply]⟩
    have hident := mul_linearBaseFun_eq_half_sum_pairs a lam hlam.2
    rw [h0, mul_zero] at hident
    have hsum0 : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (lam i - lam j) = 0 := by linarith
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      sub_mul_sub_nonneg_of_monotone ha_mono hlam.1 i j).mp hsum0 k₁ (Finset.mem_univ k₁)
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sub_mul_sub_nonneg_of_monotone ha_mono hlam.1 k₁ j).mp hrow0 k₀ (Finset.mem_univ k₀)
    have hd : lam k₁ - lam k₀ = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (sub_pos.mpr ha_lt).ne'
    exact eq_zero_of_endpoints_eq_mem_orderedZeroSumCone hpos hlam (by linarith)
  · intro s _ lam _
    simp only [linearBaseFun_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Pointwise expansion of `feasibleStatistic (linearBaseFun a) x` in terms of order statistics. -/
theorem feasibleStatistic_linearBaseFun_eq {n : ℕ} (a x : Fin n → ℝ) :
    feasibleStatistic (linearBaseFun a) x =
      ∑ i : Fin n, a i * (TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x) := by
  simp only [feasibleStatistic_apply, linearBaseFun_apply, centeredOrderVec_apply]

/-- Linear weights $a = (-1, 0, \dots, 0, 1)$ recovering the sample range from `linearBaseFun`. -/
def rangeLinearWeights (n : ℕ) (i : Fin n) : ℝ :=
  (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) - (if (i : ℕ) = 0 then 1 else 0)
/-- Definitional unfolding of `rangeLinearWeights`. -/
theorem rangeLinearWeights_def (n : ℕ) (i : Fin n) :
    rangeLinearWeights n i =
      (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) - (if (i : ℕ) = 0 then 1 else 0) := by
  unfold rangeLinearWeights; rfl

/-- Monotonicity of `rangeLinearWeights n`. -/
theorem monotone_rangeLinearWeights (n : ℕ) : Monotone (rangeLinearWeights n) := by
  intro i j hij
  have hij_val : (i : ℕ) ≤ (j : ℕ) := Fin.le_iff_val_le_val.mp hij
  rw [rangeLinearWeights_def, rangeLinearWeights_def]
  have h1 : (if (i : ℕ) = n - 1 then (1 : ℝ) else 0) ≤
      (if (j : ℕ) = n - 1 then (1 : ℝ) else 0) := by
    split_ifs with hi hj
    · exact le_rfl
    · exfalso; have := j.isLt; omega
    · norm_num
    · exact le_rfl
  have h2 : (if (j : ℕ) = 0 then (1 : ℝ) else 0) ≤
      (if (i : ℕ) = 0 then (1 : ℝ) else 0) := by
    split_ifs with hj hi
    · exact le_rfl
    · exfalso; omega
    · norm_num
    · exact le_rfl
  linarith

/-- For `2 ≤ n`, `rangeLinearWeights n` takes values `-1` at `0` and `1` at `n - 1`. -/
theorem rangeLinearWeights_endpoints {n : ℕ} (hn : 2 ≤ n) :
    rangeLinearWeights n ⟨0, by omega⟩ = -1 ∧
      rangeLinearWeights n ⟨n - 1, by omega⟩ = 1 := by
  have hne : n - 1 ≠ 0 := by omega
  simp [rangeLinearWeights_def, hne, hne.symm]

/-- Specializing `linearBaseFun` to `rangeLinearWeights n` recovers `rangeBaseFun n` identically. -/
theorem linearBaseFun_range_specialization (n : ℕ) :
    linearBaseFun (rangeLinearWeights n) = rangeBaseFun n := by
  ext lam
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp [linearBaseFun_apply]
  · rw [linearBaseFun_apply, rangeBaseFun_of_pos hpos]
    simp_rw [rangeLinearWeights_def, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    have hlast : (∑ x : Fin n, if (x : ℕ) = n - 1 then lam x else 0) =
        lam ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
      have heq : ∀ x : Fin n, ((x : ℕ) = n - 1) ↔ x = ⟨n - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
        fun x ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp [heq]
    have hfirst : (∑ x : Fin n, if (x : ℕ) = 0 then lam x else 0) = lam ⟨0, hpos⟩ := by
      have heq : ∀ x : Fin n, ((x : ℕ) = 0) ↔ x = ⟨0, hpos⟩ :=
        fun x ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp [heq]
    rw [hlast, hfirst]

/-- Weighted $L^p$ deviation base function $\lambda \mapsto \sum_{i=1}^n a_i |\lambda_i|^p$. -/
def weightedPowBaseFun {n : ℕ} (p : ℝ) (a : Fin n → ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, a i * |lam i| ^ p
/-- Definitional unfolding of `weightedPowBaseFun`. -/
theorem weightedPowBaseFun_def {n : ℕ} (p : ℝ) (a : Fin n → ℝ) :
    weightedPowBaseFun p a = fun lam ↦ ∑ i : Fin n, a i * |lam i| ^ p := by
  unfold weightedPowBaseFun; rfl
/-- Pointwise evaluation of `weightedPowBaseFun`. -/
@[simp, grind =]
theorem weightedPowBaseFun_apply {n : ℕ} (p : ℝ) (a lam : Fin n → ℝ) :
    weightedPowBaseFun p a lam = ∑ i : Fin n, a i * |lam i| ^ p := by rw [weightedPowBaseFun_def]

/-- For `2 ≤ n`, `0 < p`, nonnegative weights `a`, and strictly positive endpoint weights `a 0 > 0`
and `a (n - 1) > 0`, `weightedPowBaseFun p a` is a feasible definite function of degree `p`. -/
theorem isFeasibleDefinite_weightedPowBaseFun {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {a : Fin n → ℝ} (ha0 : 0 < a ⟨0, by omega⟩) (han : 0 < a ⟨n - 1, by omega⟩)
    (ha_nonneg : ∀ i, 0 ≤ a i) :
    IsFeasibleDefinite n p (weightedPowBaseFun p a) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hterm_cont : ∀ i : Fin n, Continuous (fun lam : Fin n → ℝ ↦ a i * |lam i| ^ p) :=
    fun i ↦ continuous_const.mul (((continuous_apply i).abs).rpow_const fun _ ↦ Or.inr hp.le)
  have hcont : Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, a i * |lam i| ^ p) := by fun_prop
  refine ⟨hp, weightedPowBaseFun_def p a ▸ hcont.continuousOn, ?_, ?_, ?_⟩
  · intro lam _
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nonneg i) (Real.rpow_nonneg (abs_nonneg _) p)
  · intro lam hlam
    refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, Real.zero_rpow hp.ne']⟩
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (ha_nonneg i) (Real.rpow_nonneg (abs_nonneg (lam i)) p)).mp h0
    have hl0 : lam i₀ = 0 := by
      have hp0 := (mul_eq_zero.mp (hterms i₀ (Finset.mem_univ i₀))).resolve_left ha0.ne'
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hp0)
    have hl1 : lam i₁ = 0 := by
      have hp1 := (mul_eq_zero.mp (hterms i₁ (Finset.mem_univ i₁))).resolve_left han.ne'
      exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hp1)
    exact eq_zero_of_endpoints_eq_mem_orderedZeroSumCone (by omega) hlam (hl0.trans hl1.symm)
  · intro s hs lam _
    simp only [weightedPowBaseFun_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _)]; ring

/-- Pointwise expansion of `feasibleStatistic (weightedPowBaseFun p a) x`. -/
theorem feasibleStatistic_weightedPowBaseFun_eq {n : ℕ} (p : ℝ) (a x : Fin n → ℝ) :
    feasibleStatistic (weightedPowBaseFun p a) x =
      ∑ i : Fin n, a i * |TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x| ^ p := by
  simp only [feasibleStatistic_apply, weightedPowBaseFun_apply, centeredOrderVec_apply]

/-- Specializing `weightedPowBaseFun` to `p = 2` and uniform weights `1 / (n - 1)` recovers
`ProbabilityTheory.unbiasedSampleVariance`. -/
theorem feasibleStatistic_weightedPowBaseFun_two_eq_unbiasedSampleVariance {n : ℕ}
    (x : Fin n → ℝ) :
    feasibleStatistic (weightedPowBaseFun 2 (fun _ : Fin n ↦ 1 / ((n : ℝ) - 1))) x =
      ProbabilityTheory.unbiasedSampleVariance x := by
  rw [feasibleStatistic_apply, weightedPowBaseFun_apply]
  simp_rw [Real.rpow_two, sq_abs]
  rw [← Finset.mul_sum, sum_sq_centeredOrderVec, ProbabilityTheory.unbiasedSampleVariance_def,
    Fintype.card_fin, one_div_mul_eq_div]

/-- Square-root power reduction of `weightedPowBaseFun 2 (fun _ ↦ 1 / (n - 1))` recovers
`ProbabilityTheory.unbiasedSampleStdDev`. -/
theorem feasibleStatistic_weightedPowBaseFun_two_rpow_inv_eq_unbiasedSampleStdDev {n : ℕ}
    (x : Fin n → ℝ) :
    (feasibleStatistic (weightedPowBaseFun 2 (fun _ : Fin n ↦ 1 / ((n : ℝ) - 1))) x) ^
        (1 / (2 : ℝ)) = ProbabilityTheory.unbiasedSampleStdDev x := by
  rw [feasibleStatistic_weightedPowBaseFun_two_eq_unbiasedSampleVariance,
    ProbabilityTheory.unbiasedSampleStdDev_def, Real.sqrt_eq_rpow]

/-- Pairwise $L^p$ difference base function
$\lambda \mapsto \sum_{i=1}^n \sum_{j=1}^n a_{i,j} |\lambda_i - \lambda_j|^p$. -/
def pairwiseDiffBaseFun {n : ℕ} (p : ℝ) (a : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i - lam j| ^ p
/-- Definitional unfolding of `pairwiseDiffBaseFun`. -/
theorem pairwiseDiffBaseFun_def {n : ℕ} (p : ℝ) (a : Fin n → Fin n → ℝ) :
    pairwiseDiffBaseFun p a = fun lam ↦ ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i - lam j| ^ p := by
  unfold pairwiseDiffBaseFun; rfl
/-- Pointwise evaluation of `pairwiseDiffBaseFun`. -/
@[simp, grind =]
theorem pairwiseDiffBaseFun_apply {n : ℕ} (p : ℝ) (a : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) :
    pairwiseDiffBaseFun p a lam = ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i - lam j| ^ p := by
  rw [pairwiseDiffBaseFun_def]

/-- For `2 ≤ n`, `0 < p`, nonnegative weights `a i j ≥ 0`, and `0 < a 0 (n - 1) + a (n - 1) 0`,
`pairwiseDiffBaseFun p a` is a feasible definite function of degree `p`. -/
theorem isFeasibleDefinite_pairwiseDiffBaseFun {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p)
    {a : Fin n → Fin n → ℝ} (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (ha_pos : 0 < a ⟨0, by omega⟩ ⟨n - 1, by omega⟩ + a ⟨n - 1, by omega⟩ ⟨0, by omega⟩) :
    IsFeasibleDefinite n p (pairwiseDiffBaseFun p a) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hterm_cont : ∀ i j : Fin n,
      Continuous (fun lam : Fin n → ℝ ↦ a i j * |lam i - lam j| ^ p) := fun i j ↦
    continuous_const.mul
      ((((continuous_apply i).sub (continuous_apply j)).abs).rpow_const fun _ ↦ Or.inr hp.le)
  have hcont :
      Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i - lam j| ^ p) := by
    fun_prop
  refine ⟨hp, pairwiseDiffBaseFun_def p a ▸ hcont.continuousOn, ?_, ?_, ?_⟩
  · intro lam _
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha_nonneg i j) (Real.rpow_nonneg (abs_nonneg _) p)
  · intro lam hlam
    refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, Real.zero_rpow hp.ne']⟩
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (ha_nonneg i j) (Real.rpow_nonneg (abs_nonneg _) p)).mp h0
    have ht01 : a i₀ i₁ * |lam i₀ - lam i₁| ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (ha_nonneg i₀ j) (Real.rpow_nonneg (abs_nonneg _) p)).mp
          (hrow i₀ (Finset.mem_univ i₀)) i₁ (Finset.mem_univ i₁)
    have ht10 : a i₁ i₀ * |lam i₁ - lam i₀| ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (ha_nonneg i₁ j) (Real.rpow_nonneg (abs_nonneg _) p)).mp
          (hrow i₁ (Finset.mem_univ i₁)) i₀ (Finset.mem_univ i₀)
    rw [abs_sub_comm (lam i₁) (lam i₀)] at ht10
    have hcomb : (a i₀ i₁ + a i₁ i₀) * |lam i₀ - lam i₁| ^ p = 0 := by
      rw [add_mul, ht01, ht10, add_zero]
    have hp0 : |lam i₀ - lam i₁| ^ p = 0 := (mul_eq_zero.mp hcomb).resolve_left ha_pos.ne'
    have hend : lam i₀ = lam i₁ :=
      sub_eq_zero.mp (abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hp0))
    exact eq_zero_of_endpoints_eq_mem_orderedZeroSumCone (by omega) hlam hend
  · intro s hs lam _
    simp only [pairwiseDiffBaseFun_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _)]; ring

/-- In `feasibleStatistic (pairwiseDiffBaseFun p a) x`, the sample mean cancels pairwise to yield
the double sum of weighted $L^p$ order-statistic differences. -/
theorem feasibleStatistic_pairwiseDiffBaseFun_eq {n : ℕ} (p : ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) :
    feasibleStatistic (pairwiseDiffBaseFun p a) x =
      ∑ i : Fin n, ∑ j : Fin n,
        a i j * |TauCeti.orderStatistic i x - TauCeti.orderStatistic j x| ^ p := by
  simp only [feasibleStatistic_apply, pairwiseDiffBaseFun_apply, centeredOrderVec_apply,
    sub_sub_sub_cancel_right]

/-- Gini mean-difference base function
$\lambda \mapsto \frac{1}{n(n-1)} \sum_{i=1}^n \sum_{j=1}^n |\lambda_i - \lambda_j|$. -/
def giniBaseFun (n : ℕ) (lam : Fin n → ℝ) : ℝ :=
  1 / ((n : ℝ) * ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, |lam i - lam j|
/-- Definitional unfolding of `giniBaseFun`. -/
theorem giniBaseFun_def (n : ℕ) :
    giniBaseFun n =
      fun lam ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, |lam i - lam j| := by
  unfold giniBaseFun; rfl
/-- Pointwise evaluation of `giniBaseFun`. -/
@[simp, grind =]
theorem giniBaseFun_apply (n : ℕ) (lam : Fin n → ℝ) :
    giniBaseFun n lam =
      1 / ((n : ℝ) * ((n : ℝ) - 1)) * ∑ i : Fin n, ∑ j : Fin n, |lam i - lam j| := by
  rw [giniBaseFun_def]

/-- `giniBaseFun n` is the specialization of `pairwiseDiffBaseFun` to `p = 1` and constant weight
`1 / (n * (n - 1))`. -/
theorem giniBaseFun_eq_pairwiseDiffBaseFun (n : ℕ) :
    giniBaseFun n =
      pairwiseDiffBaseFun 1 (fun _ _ : Fin n ↦ 1 / ((n : ℝ) * ((n : ℝ) - 1))) := by
  ext lam; simp [giniBaseFun_apply, pairwiseDiffBaseFun_apply, Finset.mul_sum]

/-- For `2 ≤ n`, `giniBaseFun n` is a feasible definite function of degree `1`. -/
theorem isFeasibleDefinite_giniBaseFun {n : ℕ} (hn : 2 ≤ n) :
    IsFeasibleDefinite n 1 (giniBaseFun n) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hw : (0 : ℝ) < 1 / ((n : ℝ) * ((n : ℝ) - 1)) := one_div_pos.mpr hden
  rw [giniBaseFun_eq_pairwiseDiffBaseFun]
  exact isFeasibleDefinite_pairwiseDiffBaseFun hn zero_lt_one (fun _ _ ↦ hw.le) (add_pos hw hw)

/-- The feasible statistic associated with `giniBaseFun n` equals
`ProbabilityTheory.sampleGiniMeanDiff`. -/
theorem feasibleStatistic_giniBaseFun_eq_sampleGiniMeanDiff {n : ℕ} (x : Fin n → ℝ) :
    feasibleStatistic (giniBaseFun n) x = ProbabilityTheory.sampleGiniMeanDiff x := by
  rw [feasibleStatistic_apply, giniBaseFun_apply,
    ProbabilityTheory.sampleGiniMeanDiff_eq_sum_orderStatistic, one_div_mul_eq_div]
  simp_rw [centeredOrderVec_apply, sub_sub_sub_cancel_right]

/-- Linear L-statistic weights $a_i = \frac{4}{n(n-1)}(i - \frac{n+1}{2})$ (with $1$-based index)
representing Gini's mean difference on monotone tuples. -/
def giniLinearWeights (n : ℕ) (i : Fin n) : ℝ :=
  4 / ((n : ℝ) * ((n : ℝ) - 1)) * (((i : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2)
/-- Definitional unfolding of `giniLinearWeights`. -/
theorem giniLinearWeights_def (n : ℕ) (i : Fin n) :
    giniLinearWeights n i =
      4 / ((n : ℝ) * ((n : ℝ) - 1)) * (((i : ℕ) + 1 : ℝ) - ((n : ℝ) + 1) / 2) := by
  unfold giniLinearWeights; rfl

/-- For `2 ≤ n`, `giniLinearWeights n` is strictly increasing (hence monotone and non-constant). -/
theorem strictMono_giniLinearWeights {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (giniLinearWeights n) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc : (0 : ℝ) < 4 / ((n : ℝ) * ((n : ℝ) - 1)) :=
    div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  intro i j hij
  have hij_cast : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.mp hij
  rw [giniLinearWeights_def, giniLinearWeights_def]
  exact mul_lt_mul_of_pos_left (by linarith) hc

/-- On every monotone tuple `lam : Fin n → ℝ` (and hence on `orderedZeroSumCone n`), `giniBaseFun n`
agrees with `linearBaseFun (giniLinearWeights n)`. -/
theorem giniBaseFun_eq_linearBaseFun_of_monotone {n : ℕ} {lam : Fin n → ℝ}
    (hlam : Monotone lam) :
    giniBaseFun n lam = linearBaseFun (giniLinearWeights n) lam := by
  rw [giniBaseFun_apply, ProbabilityTheory.sum_abs_sub_of_monotone hlam, linearBaseFun_apply]
  simp_rw [giniLinearWeights_def, mul_assoc, ← Finset.mul_sum]; ring

/-- Evaluating `feasibleStatistic (linearBaseFun (giniLinearWeights n))` recovers
`ProbabilityTheory.sampleGiniMeanDiff`. -/
theorem feasibleStatistic_linearBaseFun_giniLinearWeights_eq_sampleGiniMeanDiff {n : ℕ}
    (x : Fin n → ℝ) :
    feasibleStatistic (linearBaseFun (giniLinearWeights n)) x =
      ProbabilityTheory.sampleGiniMeanDiff x := by
  rw [← feasibleStatistic_giniBaseFun_eq_sampleGiniMeanDiff, feasibleStatistic_apply,
    feasibleStatistic_apply,
    giniBaseFun_eq_linearBaseFun_of_monotone (centeredOrderVec_mem_orderedZeroSumCone x).1]

/-- Quadratic-form base function $\lambda \mapsto \sum_{i=1}^n \sum_{j=1}^n A_{i,j} \lambda_i
\lambda_j$ associated with a real matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
def quadFormBaseFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * lam i * lam j
/-- Definitional unfolding of `quadFormBaseFun`. -/
theorem quadFormBaseFun_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    quadFormBaseFun A = fun lam ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * lam i * lam j := by
  unfold quadFormBaseFun; rfl
/-- Pointwise evaluation of `quadFormBaseFun`. -/
@[simp, grind =]
theorem quadFormBaseFun_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    quadFormBaseFun A lam = ∑ i : Fin n, ∑ j : Fin n, A i j * lam i * lam j := by
  rw [quadFormBaseFun_def]

private lemma quadFormBaseFun_eq_dotProduct_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) :
    quadFormBaseFun A lam = dotProduct (star lam) (A.mulVec lam) := by
  rw [quadFormBaseFun_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any positive-definite real matrix `A : Matrix (Fin n) (Fin n) ℝ`, `quadFormBaseFun A` is a
feasible definite function of degree `2`. -/
theorem isFeasibleDefinite_quadFormBaseFun {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : IsFeasibleDefinite n 2 (quadFormBaseFun A) := by
  have hcont :
      Continuous (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * lam i * lam j) := by
    fun_prop
  refine ⟨zero_lt_two, quadFormBaseFun_def A ▸ hcont.continuousOn, ?_, ?_, ?_⟩
  · intro lam _
    rw [quadFormBaseFun_eq_dotProduct_mulVec]
    exact hA.posSemidef.dotProduct_mulVec_nonneg lam
  · intro lam _
    rw [quadFormBaseFun_eq_dotProduct_mulVec]
    refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩
    by_contra hne
    exact (hA.dotProduct_mulVec_pos hne).ne' h0
  · intro s _ lam _
    simp only [quadFormBaseFun_apply, Pi.smul_apply, smul_eq_mul, Real.rpow_two, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise expansion of `feasibleStatistic (quadFormBaseFun A) x`. -/
theorem feasibleStatistic_quadFormBaseFun_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    feasibleStatistic (quadFormBaseFun A) x =
      ∑ i : Fin n, ∑ j : Fin n, A i j *
        (TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x) *
        (TauCeti.orderStatistic j x - ProbabilityTheory.sampleMean x) := by
  simp only [feasibleStatistic_apply, quadFormBaseFun_apply, centeredOrderVec_apply]

/-- Bilinear power-deviation base function
$\lambda \mapsto \sum_{i=1}^n \sum_{j=1}^n a_{i,j} |\lambda_i|^p |\lambda_j|^q$. -/
def bilinearPowBaseFun {n : ℕ} (p q : ℝ) (a : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i| ^ p * |lam j| ^ q
/-- Definitional unfolding of `bilinearPowBaseFun`. -/
theorem bilinearPowBaseFun_def {n : ℕ} (p q : ℝ) (a : Fin n → Fin n → ℝ) :
    bilinearPowBaseFun p q a =
      fun lam ↦ ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i| ^ p * |lam j| ^ q := by
  unfold bilinearPowBaseFun; rfl
/-- Pointwise evaluation of `bilinearPowBaseFun`. -/
@[simp, grind =]
theorem bilinearPowBaseFun_apply {n : ℕ} (p q : ℝ) (a : Fin n → Fin n → ℝ) (lam : Fin n → ℝ) :
    bilinearPowBaseFun p q a lam =
      ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i| ^ p * |lam j| ^ q := by
  rw [bilinearPowBaseFun_def]

/-- For `2 ≤ n`, `0 < p`, `0 < q`, nonnegative weights `a i j ≥ 0`, and positive corner weights
`0 < a 0 0` and `0 < a (n - 1) (n - 1)`, `bilinearPowBaseFun p q a` is a feasible definite function
of degree `p + q`. -/
theorem isFeasibleDefinite_bilinearPowBaseFun {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {a : Fin n → Fin n → ℝ} (ha_nonneg : ∀ i j, 0 ≤ a i j)
    (ha00 : 0 < a ⟨0, by omega⟩ ⟨0, by omega⟩)
    (hann : 0 < a ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩) :
    IsFeasibleDefinite n (p + q) (bilinearPowBaseFun p q a) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨n - 1, by omega⟩
  have hterm_cont : ∀ i j : Fin n,
      Continuous (fun lam : Fin n → ℝ ↦ a i j * |lam i| ^ p * |lam j| ^ q) := fun i j ↦
    (continuous_const.mul (((continuous_apply i).abs).rpow_const fun _ ↦ Or.inr hp.le)).mul
      (((continuous_apply j).abs).rpow_const fun _ ↦ Or.inr hq.le)
  have hcont : Continuous
      (fun lam : Fin n → ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, a i j * |lam i| ^ p * |lam j| ^ q) := by
    fun_prop
  refine ⟨add_pos hp hq, bilinearPowBaseFun_def p q a ▸ hcont.continuousOn, ?_, ?_, ?_⟩
  · intro lam _
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (ha_nonneg i j) (Real.rpow_nonneg (abs_nonneg _) p))
        (Real.rpow_nonneg (abs_nonneg _) q)
  · intro lam hlam
    refine ⟨fun h0 ↦ ?_, fun h ↦ by simp [h, Real.zero_rpow hp.ne']⟩
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (ha_nonneg i j) (Real.rpow_nonneg (abs_nonneg _) p))
        (Real.rpow_nonneg (abs_nonneg _) q)).mp h0
    have hdiag_zero : ∀ k : Fin n, 0 < a k k → lam k = 0 := fun k hak ↦ by
      have htk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (ha_nonneg k j) (Real.rpow_nonneg (abs_nonneg _) p))
          (Real.rpow_nonneg (abs_nonneg _) q)).mp (hrow k (Finset.mem_univ k)) k (Finset.mem_univ k)
      rcases mul_eq_zero.mp htk with hkp | hkq
      · have hp0 := (mul_eq_zero.mp hkp).resolve_left hak.ne'
        exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp.ne').mp hp0)
      · exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq.ne').mp hkq)
    exact eq_zero_of_endpoints_eq_mem_orderedZeroSumCone (by omega) hlam
      ((hdiag_zero i₀ ha00).trans (hdiag_zero i₁ hann).symm)
  · intro s hs lam _
    simp only [bilinearPowBaseFun_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg _),
      Real.mul_rpow hs.le (abs_nonneg _), Real.rpow_add hs p q]; ring

/-- Pointwise expansion of `feasibleStatistic (bilinearPowBaseFun p q a) x`. -/
theorem feasibleStatistic_bilinearPowBaseFun_eq {n : ℕ} (p q : ℝ) (a : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) :
    feasibleStatistic (bilinearPowBaseFun p q a) x =
      ∑ i : Fin n, ∑ j : Fin n, a i j *
        |TauCeti.orderStatistic i x - ProbabilityTheory.sampleMean x| ^ p *
        |TauCeti.orderStatistic j x - ProbabilityTheory.sampleMean x| ^ q := by
  simp only [feasibleStatistic_apply, bilinearPowBaseFun_apply, centeredOrderVec_apply]

/-! ### 5. Non-Vacuity Witness on Three-Sample Gamma Product Space -/

/-- Concrete intended-domain witness for `n = 3` and `F = gammaScaleMeasure 2 3` simultaneously
verifying `IsFeasibleDefinite 3 1 (rangeBaseFun 3)`, Pitman--Marsaglia ratio independence, and the
almost-sure Studentized ratio bounds on `(Fin 3 → ℝ)`. -/
theorem gammaScaleMeasure_three_feasibleDefinite_witness :
    let F := ProbabilityTheory.gammaScaleMeasure 2 3
    let P := Measure.pi fun _ : Fin 3 ↦ F
    IsFeasibleDefinite 3 1 (rangeBaseFun 3) ∧
      IndepFun (ProbabilityTheory.sampleMean : (Fin 3 → ℝ) → ℝ)
        (fun x ↦ feasibleStatistic (rangeBaseFun 3) x / ProbabilityTheory.sampleMean x) P ∧
      ∃ cLower cUpper : ℝ, 0 < cLower ∧ cLower < cUpper ∧
        ∀ᵐ x ∂P,
          cLower ≤ feasibleStatistic (rangeBaseFun 3) x /
              ProbabilityTheory.unbiasedSampleStdDev x ∧
            feasibleStatistic (rangeBaseFun 3) x /
              ProbabilityTheory.unbiasedSampleStdDev x ≤ cUpper := by
  intro F P
  have hγ : ProbabilityTheory.IsGammaLaw F :=
    ProbabilityTheory.isGammaLaw_gammaScaleMeasure zero_lt_two (by norm_num)
  let _ : IsProbabilityMeasure F := hγ.isProbabilityMeasure
  let _ : NullSingletonClass F := hγ.nullSingletonClass
  have hU : IsFeasibleDefinite 3 1 (rangeBaseFun 3) :=
    isFeasibleDefinite_rangeBaseFun (by decide : 2 ≤ 3)
  have hind : iIndepFun (fun (i : Fin 3) (x : Fin 3 → ℝ) ↦ x i) P :=
    iIndepFun_pi (μ := fun _ : Fin 3 ↦ F) fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 3, HasLaw (fun x : Fin 3 → ℝ ↦ x i) F P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 3 ↦ F) i).hasLaw
  exact ⟨hU,
    hU.indepFun_sampleMean_feasibleStatistic_div_of_isGammaLaw (by decide : 1 ≤ 3) hγ hind hlaw,
    lemma1_ae_bounds (by decide : 2 ≤ 3) hU hind hlaw⟩

end Papers.arxiv_2207_11473
