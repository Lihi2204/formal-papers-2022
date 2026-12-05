module

/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_06694.Population
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Sample Local R-Hat Diagnostic, Asymptotic Theory, and Threshold Elicitation

This module formalizes the sample localized Gelman--Rubin convergence diagnostic $\hat{R}(x)$ and
its supremum $\hat{R}_\infty = \sup_x \hat{R}(x)$, together with finite-grid attainment,
distribution-freeness under continuous target laws, the local effective sample size
$\mathrm{ESS}(x)$, the pooled Markov chain CLT, the $\chi^2_{m - 1}$ asymptotic law of
$\mathrm{ESS}(x)(\hat{R}^2(x) - 1)$ (including consistent plug-in estimation and an explicit
i.i.d. witness), and asymptotic Type I error calibration of the threshold $R_{\lim,\alpha}(x)$.

All results are anchored to Sections 2.2--2.4 and Appendix B.1 of Théo Moins, Julyan Arbel, Anne
Dutfoy, and Stéphane Girard, *"On the use of a local $\hat{R}$ to improve MCMC convergence
diagnostic"* (`arXiv:2205.06694`). All declarations live in `namespace Papers.arxiv_2205_06694`.

## Main declarations

* Empirical CDFs and sample local $\hat{R}$ on $m$ chains of length $n$:
  `empiricalChainCdf`, `empiricalPooledCdf`, `empiricalWithinVar`, `empiricalBetweenVar`,
  `empiricalLocalR`, `empiricalLocalRInf`, and multivariate counterparts
  `empiricalChainCdfVec`, `empiricalLocalRVec`, `empiricalLocalRInfVec`.
* Pooled double-sum identity, finite-range bounds (`≤ n * m + 1` and `≤ m * (n + 1)`), and exact
  evaluation at sample points: `empiricalPooledCdf_eq_double_sum`,
  `finite_range_empiricalLocalR`, `ncard_range_empiricalLocalR_le`,
  `ncard_range_empiricalLocalR_le_mul_succ`, `empiricalLocalRInf_eq_sup'_sample`.
* Proposition 2.3 (i) — strict monotone invariance and distribution-freeness of $\hat{R}_\infty$
  under continuous target laws: `empiricalLocalRInf_comp_strictMono`,
  `empiricalLocalRInf_comp_quantile_ae`, `map_empiricalLocalRInf_comp_quantile`,
  `map_empiricalLocalRInf_pi_eq_uniform`, `map_empiricalLocalRInf_pi_eq`,
  `empiricalLocalRInf_comp_cdf_eq`.
* Local effective sample size $\mathrm{ESS}(x) = n m F(x)(1 - F(x)) / \sigma^2(x)$ and pooled
  Markov chain CLT: `localESS`, `localESS_iid`, `tendstoInDistribution_pooled_empiricalCdf`.
* ANOVA centering quadratic form and exact $\chi^2_{m - 1}$ law on i.i.d. standard normals:
  `centeringQuadForm`, `centeringQuadForm_eq_sum_sub_mean_sq`,
  `centeringQuadForm_eq_diag_sub_offdiag`, `hasLaw_centeringQuadForm_stdNormal`.
* Proposition 2.3 (ii) — asymptotic $\chi^2_{m - 1}$ law of $\mathrm{ESS}(x)(\hat{R}^2(x) - 1)$,
  plug-in estimator corollary, and i.i.d. specialization:
  `tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one`,
  `tendstoInDistribution_estESS_empiricalLocalR_sq_sub_one`,
  `tendstoInDistribution_iid_empiricalLocalR_sq_sub_one`.
* Threshold $R_{\lim,\alpha}(x)$ and asymptotic Type I error convergence to $\alpha$:
  `localRLim`, `localRLim_ge_one`, `localRLim_anti_ess`, `localRLim_anti_alpha`,
  `tendsto_typeIError_localRLim`.

## Source correspondence

Anchored to `arXiv:2205.06694` (all names in `Papers.arxiv_2205_06694`):

* Section 2.2 (`content/local_rhat.tex`, lines 63--75): `empiricalChainCdf`, `empiricalPooledCdf`,
  `empiricalWithinVar`, `empiricalBetweenVar`, `empiricalLocalR`, `empiricalLocalRInf`,
  `finite_range_empiricalLocalR`, `ncard_range_empiricalLocalR_le`,
  `ncard_range_empiricalLocalR_le_mul_succ`, `empiricalLocalRInf_eq_sup'_sample`.
* Equations `eq:CLT_MC_j`, `eq:CLT_MC`, and `eq-def-local-ESS` (`content/local_rhat.tex`,
  lines 79--97): `localESS`, `localESS_iid`, `empiricalPooledCdf_eq_double_sum`,
  `tendstoInDistribution_pooled_empiricalCdf`.
* Proposition `prop:asymptotic_R-hat` (i) (`content/local_rhat.tex`, lines 106--110;
  `content/appendix.tex`, lines 148--166): `empiricalLocalRInf_comp_strictMono`,
  `empiricalLocalRInf_comp_quantile_ae`, `map_empiricalLocalRInf_comp_quantile`,
  `map_empiricalLocalRInf_pi_eq_uniform`, `map_empiricalLocalRInf_pi_eq`,
  `empiricalLocalRInf_comp_cdf_eq`.
* Proposition `prop:asymptotic_R-hat` (ii) and consistent-estimator remark
  (`content/local_rhat.tex`, lines 106--120; `content/appendix.tex`, lines 168--212):
  `centeringQuadForm`, `centeringQuadForm_eq_sum_sub_mean_sq`,
  `centeringQuadForm_eq_diag_sub_offdiag`, `hasLaw_centeringQuadForm_stdNormal`,
  `tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one`,
  `tendstoInDistribution_estESS_empiricalLocalR_sq_sub_one`,
  `tendstoInDistribution_iid_empiricalLocalR_sq_sub_one`.
* Equation `eq-Rlimite` and asymptotic Type I error (`content/local_rhat.tex`, lines 121--129):
  `localRLim`, `localRLim_ge_one`, `localRLim_anti_ess`, `localRLim_anti_alpha`,
  `tendsto_typeIError_localRLim`.

## Formalization Notes

* In Proposition `prop:asymptotic_R-hat` (i) (`content/local_rhat.tex`, lines 106--110 of
  `arXiv:2205.06694`), the theorem statement omits continuity of the common distribution $F$ and
  shared within-chain dependence structure (both added in the proof at `content/appendix.tex`,
  lines 148 and 562). Compiling counterexamples for discontinuous $F$ are provided in
  `Papers.arxiv_2205_06694.ExtendedDiagnostics` and documented in
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open Function MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### 1. Empirical CDFs, Empirical Local R(x), and Finite-Grid Evaluation -/

section SampleDefinitions

variable {n m d : ℕ}

/-- Empirical cumulative distribution function
$\hat{F}_j(x) = \frac{1}{n} \sum_{i=1}^n \mathbb{I}\{\theta^{(i, j)} \le x\}$ of chain $j$ from
a sample array `θ : Fin n → Fin m → ℝ`. -/
def empiricalChainCdf (θ : Fin n → Fin m → ℝ) (j : Fin m) (x : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, if θ i j ≤ x then 1 else 0

/-- Pooled empirical cumulative distribution function
$\hat{F}(x) = \frac{1}{m} \sum_{j=1}^m \hat{F}_j(x)$ across all $m$ chains. -/
def empiricalPooledCdf (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, empiricalChainCdf θ j x

/-- Sample within-chain variance
$\hat{W}(x) = \mathrm{withinVar}(\hat{F}_1(x), \dots, \hat{F}_m(x))$. -/
def empiricalWithinVar (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℝ :=
  withinVar (fun j ↦ empiricalChainCdf θ j x)

/-- Sample between-chain variance
$\hat{B}(x) = \mathrm{betweenVar}(\hat{F}_1(x), \dots, \hat{F}_m(x))$. -/
def empiricalBetweenVar (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℝ :=
  betweenVar (fun j ↦ empiricalChainCdf θ j x)

/-- Sample local Gelman--Rubin diagnostic
$\hat{R}(x) = \mathrm{localR}(\hat{F}_1, \dots, \hat{F}_m)(x)$. -/
def empiricalLocalR (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℝ :=
  localR (empiricalChainCdf θ) x

/-- Sample supremum diagnostic $\hat{R}_\infty = \sup_{x \in \mathbb{R}} \hat{R}(x)$. -/
def empiricalLocalRInf (θ : Fin n → Fin m → ℝ) : ℝ :=
  localRInf (empiricalChainCdf θ)

/-- Multivariate empirical cumulative distribution function
$\hat{F}_j(\boldsymbol{x}) = \frac{1}{n}\sum_{i=1}^n \mathbb{I}\{\theta^{(i, j)}\le\boldsymbol{x}\}$
on $\mathbb{R}^d$. -/
def empiricalChainCdfVec (θ : Fin n → Fin m → Fin d → ℝ) (j : Fin m) (x : Fin d → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, if ∀ r, θ i j r ≤ x r then 1 else 0

/-- Multivariate sample local diagnostic $\hat{R}(\boldsymbol{x})$ on $\mathbb{R}^d$. -/
def empiricalLocalRVec (θ : Fin n → Fin m → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  localR (empiricalChainCdfVec θ) x

/-- Multivariate sample supremum diagnostic $\hat{R}_\infty$ on $\mathbb{R}^d$. -/
def empiricalLocalRInfVec (θ : Fin n → Fin m → Fin d → ℝ) : ℝ :=
  localRInf (empiricalChainCdfVec θ)

/-- Explicit formula for `empiricalChainCdf`. -/
theorem empiricalChainCdf_def (θ : Fin n → Fin m → ℝ) (j : Fin m) (x : ℝ) :
    empiricalChainCdf θ j x = (1 / (n : ℝ)) * ∑ i : Fin n, if θ i j ≤ x then 1 else 0 :=
  (rfl)

/-- Explicit formula for `empiricalPooledCdf`. -/
theorem empiricalPooledCdf_def (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalPooledCdf θ x = (1 / (m : ℝ)) * ∑ j : Fin m, empiricalChainCdf θ j x :=
  (rfl)

/-- Explicit formula for `empiricalWithinVar`. -/
theorem empiricalWithinVar_def (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalWithinVar θ x = withinVar (fun j ↦ empiricalChainCdf θ j x) :=
  (rfl)

/-- Explicit formula for `empiricalBetweenVar`. -/
theorem empiricalBetweenVar_def (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalBetweenVar θ x = betweenVar (fun j ↦ empiricalChainCdf θ j x) :=
  (rfl)

/-- Explicit formula for `empiricalLocalR`. -/
theorem empiricalLocalR_def (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalLocalR θ x = localR (empiricalChainCdf θ) x :=
  (rfl)

/-- Explicit formula for `empiricalLocalRInf`. -/
theorem empiricalLocalRInf_def (θ : Fin n → Fin m → ℝ) :
    empiricalLocalRInf θ = localRInf (empiricalChainCdf θ) :=
  (rfl)

/-- Explicit formula for `empiricalChainCdfVec`. -/
theorem empiricalChainCdfVec_def (θ : Fin n → Fin m → Fin d → ℝ) (j : Fin m) (x : Fin d → ℝ) :
    empiricalChainCdfVec θ j x =
      (1 / (n : ℝ)) * ∑ i : Fin n, if ∀ r, θ i j r ≤ x r then 1 else 0 :=
  (rfl)

/-- Explicit formula for `empiricalLocalRVec`. -/
theorem empiricalLocalRVec_def (θ : Fin n → Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    empiricalLocalRVec θ x = localR (empiricalChainCdfVec θ) x :=
  (rfl)

/-- Explicit formula for `empiricalLocalRInfVec`. -/
theorem empiricalLocalRInfVec_def (θ : Fin n → Fin m → Fin d → ℝ) :
    empiricalLocalRInfVec θ = localRInf (empiricalChainCdfVec θ) :=
  (rfl)

/-- The pooled empirical CDF equals the double average
$\frac{1}{n m} \sum_{j=1}^m \sum_{i=1}^n \mathbb{I}\{\theta^{(i, j)} \le x\}$. -/
theorem empiricalPooledCdf_eq_double_sum (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalPooledCdf θ x =
      (1 / ((n : ℝ) * (m : ℝ))) * ∑ j : Fin m, ∑ i : Fin n, if θ i j ≤ x then 1 else 0 := by
  rw [empiricalPooledCdf_def]; simp_rw [empiricalChainCdf_def, ← mul_sum]; ring

/-- Each empirical chain CDF value lies in $[0, 1]$. -/
theorem empiricalChainCdf_mem_Icc (θ : Fin n → Fin m → ℝ) (j : Fin m) (x : ℝ) :
    empiricalChainCdf θ j x ∈ Set.Icc 0 1 := by
  rw [empiricalChainCdf_def]
  refine ⟨mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ by split_ifs <;> norm_num), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hle : (∑ i : Fin n, if θ i j ≤ x then (1 : ℝ) else 0) ≤ (n : ℝ) := by
      calc (∑ i : Fin n, if θ i j ≤ x then (1 : ℝ) else 0)
          ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
        _ = (n : ℝ) := by simp
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (one_div_mul_cancel hn_pos.ne')

/-- Each empirical chain CDF is monotone in $x$. -/
theorem monotone_empiricalChainCdf (θ : Fin n → Fin m → ℝ) (j : Fin m) :
    Monotone (empiricalChainCdf θ j) := fun x y hxy ↦ by
  rw [empiricalChainCdf_def, empiricalChainCdf_def]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
  by_cases hix : θ i j ≤ x
  · simp [hix, hix.trans hxy]
  · simp [hix]; split_ifs <;> norm_num

/-- Each empirical chain CDF equals $1$ above all sample values in that chain (for $n > 0$). -/
theorem empiricalChainCdf_eq_one_of_forall_le [NeZero n] (θ : Fin n → Fin m → ℝ) (j : Fin m)
    {x : ℝ} (hx : ∀ i, θ i j ≤ x) :
    empiricalChainCdf θ j x = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empiricalChainCdf_def]; simp [hx, hn]

/-- Each empirical chain CDF equals $0$ strictly below all sample values in that chain. -/
theorem empiricalChainCdf_eq_zero_of_forall_lt (θ : Fin n → Fin m → ℝ) (j : Fin m)
    {x : ℝ} (hx : ∀ i, x < θ i j) :
    empiricalChainCdf θ j x = 0 := by
  rw [empiricalChainCdf_def]; simp [fun i ↦ not_le.mpr (hx i)]

/-- The empirical local diagnostic satisfies $\hat{R}(x) \ge 1$ everywhere. -/
theorem empiricalLocalR_ge_one (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    1 ≤ empiricalLocalR θ x :=
  localR_ge_one fun j ↦ empiricalChainCdf_mem_Icc θ j x

/-- Squared empirical local diagnostic $\hat{R}(x)^2 = 1 + \hat{B}(x) / \hat{W}(x)$. -/
theorem empiricalLocalR_sq (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalLocalR θ x ^ 2 = 1 + empiricalBetweenVar θ x / empiricalWithinVar θ x := by
  rw [empiricalLocalR_def, localR_def, empiricalBetweenVar_def, empiricalWithinVar_def]
  exact localRVal_sq fun j ↦ empiricalChainCdf_mem_Icc θ j x

/-- Measurability of the empirical chain CDF with respect to the sample array. -/
@[fun_prop]
theorem measurable_empiricalChainCdf (j : Fin m) (x : ℝ) :
    Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalChainCdf θ j x) := by
  simp_rw [empiricalChainCdf_def]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
  have hmeas : Measurable (fun θ : Fin n → Fin m → ℝ ↦ θ i j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact Measurable.ite (hmeas measurableSet_Iic) measurable_const measurable_const

/-- Measurability of the empirical local diagnostic with respect to the sample array. -/
@[fun_prop]
theorem measurable_empiricalLocalR (x : ℝ) :
    Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalLocalR θ x) := by
  simp_rw [empiricalLocalR_def, localR_def, localRVal_def, betweenVar_def, withinVar_def]
  refine Real.continuous_sqrt.measurable.comp (measurable_const.add (Measurable.div ?_ ?_))
  · refine Measurable.sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_empiricalChainCdf j x).pow_const 2))
      ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
        measurable_empiricalChainCdf j x)).pow_const 2)
  · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      (measurable_empiricalChainCdf j x).mul
        (measurable_const.sub (measurable_empiricalChainCdf j x)))

/-- Count of sample entries across all $m$ chains that are at most $x$. -/
private def empiricalCount (θ : Fin n → Fin m → ℝ) (x : ℝ) : ℕ :=
  ∑ j : Fin m, ∑ i : Fin n, if θ i j ≤ x then 1 else 0

private lemma empiricalCount_le (θ : Fin n → Fin m → ℝ) (x : ℝ) :
    empiricalCount θ x ≤ n * m := by
  unfold empiricalCount
  calc (∑ j : Fin m, ∑ i : Fin n, if θ i j ≤ x then 1 else 0)
      ≤ ∑ _j : Fin m, ∑ _i : Fin n, (1 : ℕ) :=
        sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ by split_ifs <;> omega
    _ = n * m := by simp [mul_comm]

private lemma empiricalChainCdf_eq_of_empiricalCount_eq {θ : Fin n → Fin m → ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hcount : empiricalCount θ x = empiricalCount θ y) :
    (fun j ↦ empiricalChainCdf θ j x) = fun j ↦ empiricalChainCdf θ j y := by
  have hle_j : ∀ j : Fin m,
      (∑ i : Fin n, if θ i j ≤ x then (1 : ℕ) else 0) ≤
        ∑ i : Fin n, if θ i j ≤ y then 1 else 0 := fun j ↦
    sum_le_sum fun i _ ↦ by
      by_cases hix : θ i j ≤ x
      · simp [hix, hix.trans hxy]
      · simp [hix]
  have heq_j : ∀ j : Fin m,
      (∑ i : Fin n, if θ i j ≤ x then (1 : ℕ) else 0) =
        ∑ i : Fin n, if θ i j ≤ y then 1 else 0 := fun j ↦
    (sum_eq_sum_iff_of_le (fun k _ ↦ hle_j k)).mp hcount j (mem_univ j)
  ext j
  rw [empiricalChainCdf_def, empiricalChainCdf_def]
  congr 1
  simpa using congrArg (Nat.cast (R := ℝ)) (heq_j j)

private lemma range_empiricalLocalR_subset (θ : Fin n → Fin m → ℝ) :
    Set.range (empiricalLocalR θ) ⊆
      Set.range (fun k : Fin (n * m + 1) ↦
        let _ : DecidablePred (fun k : ℕ ↦ ∃ x, empiricalCount θ x = k) := Classical.decPred _
        if h : ∃ x, empiricalCount θ x = k.val then empiricalLocalR θ h.choose else 1) := by
  rintro _ ⟨x, rfl⟩
  let k : Fin (n * m + 1) := ⟨empiricalCount θ x, Nat.lt_succ_of_le (empiricalCount_le θ x)⟩
  refine ⟨k, ?_⟩
  have hex : ∃ y, empiricalCount θ y = k.val := ⟨x, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  have hcount : empiricalCount θ hex.choose = empiricalCount θ x := hex.choose_spec
  rcases le_total hex.choose x with hle | hle
  · simpa [empiricalLocalR_def, localR_def] using
      congrArg localRVal (empiricalChainCdf_eq_of_empiricalCount_eq hle hcount)
  · simpa [empiricalLocalR_def, localR_def] using
      congrArg localRVal (empiricalChainCdf_eq_of_empiricalCount_eq hle hcount.symm).symm

/-- For fixed sample `θ`, `empiricalLocalR θ` factors through the total empirical count taking
values in `{0, ..., n * m}`, so its range is finite. -/
theorem finite_range_empiricalLocalR (θ : Fin n → Fin m → ℝ) :
    (Set.range (empiricalLocalR θ)).Finite :=
  (Set.finite_range _).subset (range_empiricalLocalR_subset θ)

/-- Sharp cardinality bound on the number of distinct values taken by $\hat{R}(x)$:
`|(range (empiricalLocalR θ))| ≤ n * m + 1`. -/
theorem ncard_range_empiricalLocalR_le (θ : Fin n → Fin m → ℝ) :
    (Set.range (empiricalLocalR θ)).ncard ≤ n * m + 1 := by
  calc (Set.range (empiricalLocalR θ)).ncard
      ≤ (Set.range _).ncard :=
        Set.ncard_le_ncard (range_empiricalLocalR_subset θ) (Set.finite_range _)
    _ ≤ (Set.univ : Set (Fin (n * m + 1))).ncard := by
        simpa [Set.image_univ] using Set.ncard_image_le (s := (Set.univ : Set (Fin (n * m + 1))))
    _ = n * m + 1 := by simp

/-- Upper bound on the number of distinct values taken by $\hat{R}(x)$: for $m \ge 1$,
$\hat{R}(x)$ takes at most $m(n + 1)$ distinct values as $x$ varies over $\mathbb{R}$. -/
theorem ncard_range_empiricalLocalR_le_mul_succ [NeZero m] (θ : Fin n → Fin m → ℝ) :
    (Set.range (empiricalLocalR θ)).ncard ≤ m * (n + 1) := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  exact (ncard_range_empiricalLocalR_le θ).trans (by nlinarith)

private lemma empiricalLocalRInf_zero_left (θ : Fin 0 → Fin m → ℝ) :
    empiricalLocalRInf θ = 1 := by
  have hfun : localR (empiricalChainCdf θ) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
    simp [localR_def, empiricalChainCdf_def, localRVal_const]
  rw [empiricalLocalRInf_def, localRInf_def, hfun, Set.range_const, csSup_singleton]

private lemma empiricalLocalRInf_zero_right (θ : Fin n → Fin 0 → ℝ) :
    empiricalLocalRInf θ = 1 := by
  have hfun : localR (empiricalChainCdf θ) = fun _ ↦ (1 : ℝ) := funext fun x ↦ by
    simp [localR_def, localRVal_def, betweenVar_def, withinVar_def]
  rw [empiricalLocalRInf_def, localRInf_def, hfun, Set.range_const, csSup_singleton]

/-- Exact finite-sample evaluation of $\hat{R}_\infty$: for $n \ge 1$ and $m \ge 1$,
$\hat{R}_\infty$ is attained at the sample points $\theta^{(i, j)}$ and equals
$\max_{(i, j)} \hat{R}(\theta^{(i, j)})$. -/
theorem empiricalLocalRInf_eq_sup'_sample [NeZero n] [NeZero m] (θ : Fin n → Fin m → ℝ) :
    empiricalLocalRInf θ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun ij : Fin n × Fin m ↦ empiricalLocalR θ (θ ij.1 ij.2)) := by
  have hbdd : BddAbove (Set.range (empiricalLocalR θ)) :=
    (finite_range_empiricalLocalR θ).bddAbove
  rw [empiricalLocalRInf_def, localRInf_def]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun ij _ ↦ le_csSup hbdd ⟨θ ij.1 ij.2, rfl⟩)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  let S : Finset (Fin n × Fin m) := Finset.univ.filter (fun ij ↦ θ ij.1 ij.2 ≤ x)
  by_cases hS : S.Nonempty
  · obtain ⟨ij₀, hij₀_mem, hij₀_max⟩ := S.exists_max_image (fun ij ↦ θ ij.1 ij.2) hS
    have hθ₀_le : θ ij₀.1 ij₀.2 ≤ x := (mem_filter.mp hij₀_mem).2
    have hcdf_eq : (fun j ↦ empiricalChainCdf θ j x) =
        fun j ↦ empiricalChainCdf θ j (θ ij₀.1 ij₀.2) := by
      ext j; rw [empiricalChainCdf_def, empiricalChainCdf_def]; congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      by_cases hix : θ i j ≤ x
      · simp [hix, hij₀_max (i, j) (mem_filter.mpr ⟨mem_univ _, hix⟩)]
      · have hnot : ¬θ i j ≤ θ ij₀.1 ij₀.2 := fun h ↦ hix (h.trans hθ₀_le)
        simp [hix, hnot]
    have hrx : localR (empiricalChainCdf θ) x = empiricalLocalR θ (θ ij₀.1 ij₀.2) := by
      simp only [empiricalLocalR_def, localR_def]; exact congrArg localRVal hcdf_eq
    rw [hrx]
    exact Finset.le_sup' (fun ij : Fin n × Fin m ↦ empiricalLocalR θ (θ ij.1 ij.2)) (mem_univ ij₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hlt : ∀ j i, x < θ i j := fun j i ↦ by
      by_contra hle
      have hmem : (i, j) ∈ S := mem_filter.mpr ⟨mem_univ _, not_lt.mp hle⟩
      simp [hS] at hmem
    have hzero : (fun j ↦ empiricalChainCdf θ j x) = fun _ ↦ (0 : ℝ) :=
      funext fun j ↦ empiricalChainCdf_eq_zero_of_forall_lt θ j (hlt j)
    have hrx : localR (empiricalChainCdf θ) x = 1 := by
      simp only [localR_def, hzero, localRVal_const]
    rw [hrx]
    have h0 : (⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩,
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ∈ (Finset.univ : Finset (Fin n × Fin m)) :=
      mem_univ _
    exact (empiricalLocalR_ge_one θ _).trans
      (Finset.le_sup' (fun ij : Fin n × Fin m ↦ empiricalLocalR θ (θ ij.1 ij.2)) h0)

/-- Measurability of the sample supremum diagnostic $\hat{R}_\infty$ with respect to the sample
array `θ : Fin n → Fin m → ℝ`. -/
@[fun_prop]
theorem measurable_empiricalLocalRInf :
    Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalLocalRInf θ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp_rw [empiricalLocalRInf_zero_left]; exact measurable_const
  · rcases eq_or_ne m 0 with rfl | hm
    · simp_rw [empiricalLocalRInf_zero_right]; exact measurable_const
    · have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      simp_rw [empiricalLocalRInf_eq_sup'_sample]
      have hmeas_ij : ∀ ij : Fin n × Fin m,
          Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalLocalR θ (θ ij.1 ij.2)) := fun ij ↦ by
        have hcdf_ij : ∀ j : Fin m,
            Measurable (fun θ : Fin n → Fin m → ℝ ↦ empiricalChainCdf θ j (θ ij.1 ij.2)) := by
          intro j; simp_rw [empiricalChainCdf_def]
          refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
          have hm1 : Measurable (fun θ : Fin n → Fin m → ℝ ↦ θ i j) :=
            (measurable_pi_apply j).comp (measurable_pi_apply i)
          have hm2 : Measurable (fun θ : Fin n → Fin m → ℝ ↦ θ ij.1 ij.2) :=
            (measurable_pi_apply ij.2).comp (measurable_pi_apply ij.1)
          exact Measurable.ite (measurableSet_le hm1 hm2) measurable_const measurable_const
        simp_rw [empiricalLocalR_def, localR_def, localRVal_def, betweenVar_def, withinVar_def]
        refine Real.continuous_sqrt.measurable.comp (measurable_const.add (Measurable.div ?_ ?_))
        · exact Measurable.sub (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
            (hcdf_ij j).pow_const 2))
            ((measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hcdf_ij j)).pow_const 2)
        · exact measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
            (hcdf_ij j).mul (measurable_const.sub (hcdf_ij j)))
      have hmeas_sup : ∀ (t : Finset (Fin n × Fin m)) (ht : t.Nonempty),
          Measurable (fun θ : Fin n → Fin m → ℝ ↦
            t.sup' ht (fun ij ↦ empiricalLocalR θ (θ ij.1 ij.2))) := fun t ht ↦ by
        induction ht using Finset.Nonempty.cons_induction with
        | singleton ij => simpa using hmeas_ij ij
        | cons ij t hnot ht ih => simp_rw [Finset.sup'_cons ht]; exact (hmeas_ij ij).sup ih
      exact hmeas_sup Finset.univ Finset.univ_nonempty

end SampleDefinitions

/-! ### 2. Proposition 2.3 (i): Monotone Invariance and Distribution-Freeness of $\hat{R}_\infty$ -/

section DistributionFreeness

variable {n m : ℕ}

/-- Strict monotone invariance on a subset: if `φ : ℝ → ℝ` is strictly increasing on a set `S`
containing all sample values `θ i j`, then applying `φ` entrywise leaves `empiricalLocalRInf`
unchanged. -/
theorem empiricalLocalRInf_comp_strictMonoOn {φ : ℝ → ℝ} {S : Set ℝ}
    (hφ : StrictMonoOn φ S) {θ : Fin n → Fin m → ℝ} (hθ : ∀ i j, θ i j ∈ S) :
    empiricalLocalRInf (fun i j ↦ φ (θ i j)) = empiricalLocalRInf θ := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [empiricalLocalRInf_zero_left, empiricalLocalRInf_zero_left]
  · rcases eq_or_ne m 0 with rfl | hm
    · rw [empiricalLocalRInf_zero_right, empiricalLocalRInf_zero_right]
    · have : NeZero n := ⟨hn⟩
      have : NeZero m := ⟨hm⟩
      rw [empiricalLocalRInf_eq_sup'_sample, empiricalLocalRInf_eq_sup'_sample]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun ij _ ↦ ?_
      have hcdf : (fun j ↦ empiricalChainCdf (fun i j ↦ φ (θ i j)) j (φ (θ ij.1 ij.2))) =
          fun j ↦ empiricalChainCdf θ j (θ ij.1 ij.2) := by
        ext j; rw [empiricalChainCdf_def, empiricalChainCdf_def]; congr 1
        refine sum_congr rfl fun i _ ↦ ?_
        simp [hφ.le_iff_le (hθ i j) (hθ ij.1 ij.2)]
      simp only [empiricalLocalR_def, localR_def]; exact congrArg localRVal hcdf

/-- **Strict monotone invariance of $\hat{R}_\infty$**: for any strictly increasing transformation
`φ : ℝ → ℝ` and any sample array `θ : Fin n → Fin m → ℝ`,
`empiricalLocalRInf (fun i j ↦ φ (θ i j)) = empiricalLocalRInf θ`. -/
theorem empiricalLocalRInf_comp_strictMono {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (θ : Fin n → Fin m → ℝ) :
    empiricalLocalRInf (fun i j ↦ φ (θ i j)) = empiricalLocalRInf θ :=
  empiricalLocalRInf_comp_strictMonoOn (hφ.strictMonoOn Set.univ) (fun _ _ ↦ Set.mem_univ _)

/-- Almost-sure invariance under quantile coupling: for any probability measure `F` on `ℝ` with
continuous cumulative distribution function and any uniform-rank process
`U : Ω → Fin n → Fin m → ℝ` taking values almost surely in `(0, 1)`, transforming `U` by
`F.quantile` leaves $\hat{R}_\infty$ almost surely unchanged. -/
theorem empiricalLocalRInf_comp_quantile_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF : Continuous (cdf F)) {U : Ω → Fin n → Fin m → ℝ}
    (hU : ∀ i j, ∀ᵐ ω ∂P, U ω i j ∈ Set.Ioo (0 : ℝ) 1) :
    (fun ω ↦ empiricalLocalRInf (fun i j ↦ F.quantile (U ω i j))) =ᵐ[P]
      fun ω ↦ empiricalLocalRInf (U ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i j, U ω i j ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hU i j
  filter_upwards [hall] with ω hω
  exact empiricalLocalRInf_comp_strictMonoOn (Measure.strictMonoOn_quantile F hF) hω

/-- Law-invariance under quantile coupling: for any probability measure `F` on `ℝ` with
continuous cumulative distribution function, the law of
`empiricalLocalRInf (fun i j ↦ F.quantile (U ω i j))` equals the law of
`empiricalLocalRInf (U ω)` and therefore does not depend on `F`. -/
theorem map_empiricalLocalRInf_comp_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Measure ℝ} (hF : Continuous (cdf F)) {U : Ω → Fin n → Fin m → ℝ}
    (hU : ∀ i j, ∀ᵐ ω ∂P, U ω i j ∈ Set.Ioo (0 : ℝ) 1) :
    P.map (fun ω ↦ empiricalLocalRInf (fun i j ↦ F.quantile (U ω i j))) =
      P.map (fun ω ↦ empiricalLocalRInf (U ω)) :=
  Measure.map_congr (empiricalLocalRInf_comp_quantile_ae hF hU)

private lemma uniformMeasure_zero_one_eq_volume_Ioo :
    TauCeti.Probability.uniformMeasure (0 : ℝ) 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  have h1 : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by simp
  rw [h1, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

/-- Distribution-freeness under i.i.d. product measures: for any probability measure `F` on `ℝ`
with continuous cumulative distribution function, the pushforward law of `empiricalLocalRInf` under
the i.i.d. sample law `Measure.pi (fun _ : Fin n ↦ Measure.pi (fun _ : Fin m ↦ F))` equals its
pushforward law under standard uniform samples `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem map_empiricalLocalRInf_pi_eq_uniform (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) :
    (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F).map empiricalLocalRInf =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦
        TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map empiricalLocalRInf := by
  let U : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hU_eq : U = volume.restrict (Set.Ioo (0 : ℝ) 1) := uniformMeasure_zero_one_eq_volume_Ioo
  have hq_meas : Measurable F.quantile := Measure.measurable_quantile F
  have hq_map : U.map F.quantile = F := by rw [hU_eq]; exact Measure.map_quantile_volume_Ioo F
  have hpi_inner : (Measure.pi fun _ : Fin m ↦ U).map (fun v j ↦ F.quantile (v j)) =
      Measure.pi fun _ : Fin m ↦ F := by
    rw [Measure.pi_map_pi (fun _ ↦ hq_meas.aemeasurable)]; simp [hq_map]
  have hinner_meas : Measurable (fun v : Fin m → ℝ ↦ fun j ↦ F.quantile (v j)) :=
    Measurable.of_eval fun j ↦ hq_meas.comp (measurable_pi_apply j)
  have hpi_outer : (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ U).map
      (fun θ i j ↦ F.quantile (θ i j)) =
        Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F := by
    rw [Measure.pi_map_pi (fun _ ↦ hinner_meas.aemeasurable)]; simp [hpi_inner]
  have houter_meas : Measurable (fun θ : Fin n → Fin m → ℝ ↦ fun i j ↦ F.quantile (θ i j)) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      hq_meas.comp ((measurable_pi_apply j).comp (measurable_pi_apply i))
  rw [← hpi_outer, Measure.map_map measurable_empiricalLocalRInf houter_meas]
  have hU_Ioo : ∀ᵐ u ∂U, u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hU_eq]; exact ae_restrict_mem measurableSet_Ioo
  have hcoord : ∀ (i : Fin n) (j : Fin m),
      ∀ᵐ θ ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ U),
        θ i j ∈ Set.Ioo (0 : ℝ) 1 := fun i j ↦
    ((measurePreserving_eval (fun _ : Fin m ↦ U) j).comp
      (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ U) i)
      ).quasiMeasurePreserving.ae hU_Ioo
  exact map_empiricalLocalRInf_comp_quantile hF hcoord

/-- Equality of i.i.d. laws across continuous target distributions: for any two probability
measures `F₁, F₂` on `ℝ` with continuous cumulative distribution functions, the i.i.d. distribution
of `empiricalLocalRInf` is identical under `F₁` and `F₂`. -/
theorem map_empiricalLocalRInf_pi_eq (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁]
    [IsProbabilityMeasure F₂] (hF₁ : Continuous (cdf F₁)) (hF₂ : Continuous (cdf F₂)) :
    (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F₁).map empiricalLocalRInf =
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F₂).map empiricalLocalRInf :=
  (map_empiricalLocalRInf_pi_eq_uniform F₁ hF₁).trans
    (map_empiricalLocalRInf_pi_eq_uniform F₂ hF₂).symm

/-- Pointwise invariance under a strictly increasing cumulative distribution function: for any
sample `θ : Fin n → Fin m → ℝ` (including correlated Markov chains) and any distribution `F` with
strictly increasing `cdf F`, applying the probability integral transform `cdf F` preserves
$\hat{R}_\infty$ pointwise. -/
theorem empiricalLocalRInf_comp_cdf_eq (F : Measure ℝ) (hF_mono : StrictMono (cdf F))
    (θ : Fin n → Fin m → ℝ) :
    empiricalLocalRInf (fun i j ↦ cdf F (θ i j)) = empiricalLocalRInf θ :=
  empiricalLocalRInf_comp_strictMono hF_mono θ

/-- Probability integral transform: if `F` is a probability measure on `ℝ` with continuous
cumulative distribution function, then `F.map (cdf F) = uniformMeasure 0 1`. -/
theorem map_cdf_eq_uniformMeasure (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Continuous (cdf F)) :
    F.map (cdf F) = TauCeti.Probability.uniformMeasure (0 : ℝ) 1 := by
  have : NullSingletonClass F := ⟨fun x ↦ (Measure.continuousAt_cdf_iff F x).mp hF.continuousAt⟩
  rw [Measure.cdf_map_eq_volume_restrict F, uniformMeasure_zero_one_eq_volume_Ioo]
  exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm

end DistributionFreeness

/-! ### 3. Local Effective Sample Size, Pooled CLT, and Centering Quadratic Form -/

section LocalESSAndQuadraticForm

/-- Local effective sample size
$\mathrm{ESS}(x) = n m \frac{F(x)(1 - F(x))}{\sigma^2(x)}$. -/
def localESS (n m : ℕ) (Fx σSq : ℝ) : ℝ :=
  (n : ℝ) * (m : ℝ) * (Fx * (1 - Fx)) / σSq

/-- Explicit formula for `localESS`. -/
theorem localESS_def (n m : ℕ) (Fx σSq : ℝ) :
    localESS n m Fx σSq = (n : ℝ) * (m : ℝ) * (Fx * (1 - Fx)) / σSq :=
  (rfl)

/-- In the i.i.d. case $\sigma^2(x) = F(x)(1 - F(x)) \ne 0$, the local effective sample size
simplifies to $n m$. -/
theorem localESS_iid (n m : ℕ) {Fx : ℝ} (hFx : Fx * (1 - Fx) ≠ 0) :
    localESS n m Fx (Fx * (1 - Fx)) = (n : ℝ) * (m : ℝ) := by
  rw [localESS_def, mul_div_cancel_right₀ _ hFx]

/-- Positivity of `localESS` when $n \ge 1$, $m \ge 1$, $F(x) \in (0, 1)$, and $\sigma^2(x) > 0$. -/
theorem localESS_pos {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {Fx σSq : ℝ}
    (hFx : Fx ∈ Set.Ioo (0 : ℝ) 1) (hσSq : 0 < σSq) :
    0 < localESS n m Fx σSq := by
  rw [localESS_def]
  have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h3 : 0 < Fx * (1 - Fx) := mul_pos hFx.1 (sub_pos.mpr hFx.2)
  positivity

/-- Pooled Markov chain central limit theorem: if $m \ge 1$ chains are mutually independent and
each chain empirical CDF satisfies
$\sqrt{n}(\hat{F}_j(x) - F(x)) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$, then the pooled
empirical CDF satisfies $\sqrt{n m}(\hat{F}(x) - F(x)) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$. -/
theorem tendstoInDistribution_pooled_empiricalCdf {m : ℕ} [NeZero m]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Θ : (n : ℕ) → Ω n → Fin n → Fin m → ℝ} {x Fx σSq : ℝ} {hσSq : 0 ≤ σSq}
    {Z₀ : Ω₀ → ℝ} (hZ₀ : HasLaw Z₀ (gaussianReal 0 (NNReal.mk σSq hσSq)) P₀)
    (hind : ∀ n, iIndepFun (fun j ω ↦ empiricalChainCdf (Θ n ω) j x) (P n))
    (hclt : ∀ j : Fin m,
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
        atTop Z₀ P P₀) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * (m : ℝ)) * (empiricalPooledCdf (Θ n ω) x - Fx))
      atTop Z₀ P P₀ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hsqrtm_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let ξ : (n : ℕ) → Fin m → Ω n → ℝ :=
    fun n j ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx)
  have hξ_aem : ∀ n j, AEMeasurable (ξ n j) (P n) := fun n j ↦ (hclt j).forall_aemeasurable n
  have hξ_ind : ∀ n, iIndepFun (ξ n) (P n) := fun n ↦
    (hind n).comp (fun _ y ↦ √(n : ℝ) * (y - Fx)) (fun _ ↦ by fun_prop)
  have hpool_eq : ∀ (n : ℕ) (ω : Ω n),
      √((n : ℝ) * (m : ℝ)) * (empiricalPooledCdf (Θ n ω) x - Fx) =
        (√(m : ℝ))⁻¹ * ∑ j : Fin m, ξ n j ω := fun n ω ↦ by
    dsimp only [ξ]
    rw [empiricalPooledCdf_def, Real.sqrt_mul (Nat.cast_nonneg n), ← mul_sum, sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsq : √(m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsqrtm_pos.ne']; rw [hsq]
  simp_rw [hpool_eq]
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (Finset.aemeasurable_fun_sum _ fun j _ ↦ hξ_aem n j).const_mul _)
    hZ₀.aemeasurable fun t ↦ ?_
  have hcf : ∀ n,
      charFun ((P n).map (fun ω ↦ (√(m : ℝ))⁻¹ * ∑ j : Fin m, ξ n j ω)) t =
        ∏ j : Fin m, charFun ((P n).map (ξ n j)) ((√(m : ℝ))⁻¹ * t) := fun n ↦ by
    rw [charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun j _ ↦ hξ_aem n j)]
    have hsum_cf := congrFun ((hξ_ind n).charFun_map_fun_sum_eq_prod (hξ_aem n)) ((√(m : ℝ))⁻¹ * t)
    simpa [Finset.prod_apply] using hsum_cf
  simp_rw [hcf]
  have hlim_prod :
      Tendsto (fun n ↦ ∏ j : Fin m, charFun ((P n).map (ξ n j)) ((√(m : ℝ))⁻¹ * t))
        atTop (𝓝 (∏ _j : Fin m, charFun (P₀.map Z₀) ((√(m : ℝ))⁻¹ * t))) :=
    tendsto_finsetProd _ fun j _ ↦ (hclt j).tendsto_charFun ((√(m : ℝ))⁻¹ * t)
  convert hlim_prod using 1
  rw [hZ₀.map_eq, prod_const, card_univ, Fintype.card_fin]
  simp only [charFun_gaussianReal, Complex.ofReal_zero, ← Complex.exp_nat_mul]
  congr 1
  have hsq : ((√(m : ℝ)) : ℂ) ^ 2 = (m : ℂ) := by exact_mod_cast Real.sq_sqrt hm_pos.le
  have hm_neC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hsm_neC : (√(m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrtm_pos.ne'
  push_cast
  congr 1
  field_simp [hsm_neC, hm_neC]
  rw [hsq]
  field_simp [hm_neC]
  ring

/-- ANOVA centering quadratic form $\frac{1}{m} \sum_{j < k} (\xi_j - \xi_k)^2$. -/
def centeringQuadForm {m : ℕ} (ξ : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (j < ·), (ξ j - ξ k) ^ 2

/-- Explicit formula for `centeringQuadForm`. -/
theorem centeringQuadForm_def {m : ℕ} (ξ : Fin m → ℝ) :
    centeringQuadForm ξ =
      (1 / (m : ℝ)) * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (j < ·), (ξ j - ξ k) ^ 2 :=
  (rfl)

/-- Continuity of `centeringQuadForm`. -/
@[fun_prop]
theorem continuous_centeringQuadForm {m : ℕ} :
    Continuous (centeringQuadForm (m := m)) := by
  unfold centeringQuadForm
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    continuous_finsetSum _ fun k _ ↦ ((continuous_apply j).sub (continuous_apply k)).pow 2)

/-- Identity expressing `centeringQuadForm ξ` as `m * betweenVar ξ`. -/
theorem centeringQuadForm_eq_mul_betweenVar {m : ℕ} (ξ : Fin m → ℝ) :
    centeringQuadForm ξ = (m : ℝ) * betweenVar ξ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [centeringQuadForm_def]
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [centeringQuadForm_def, betweenVar_eq_pairwise_sum]; field_simp [hmR]

/-- Centered-sum identity:
`centeringQuadForm ξ = ∑ j, (ξ j - mean ξ) ^ 2`. -/
theorem centeringQuadForm_eq_sum_sub_mean_sq {m : ℕ} (ξ : Fin m → ℝ) :
    centeringQuadForm ξ = ∑ j : Fin m, (ξ j - (1 / (m : ℝ)) * ∑ k : Fin m, ξ k) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [centeringQuadForm_def]
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    set μ := (1 / (m : ℝ)) * ∑ k : Fin m, ξ k
    have hμ : ∑ j : Fin m, ξ j = (m : ℝ) * μ := by dsimp [μ]; field_simp [hmR]
    have hsum : ∑ j : Fin m, (ξ j - μ) ^ 2 = (m : ℝ) * betweenVar ξ := by
      calc ∑ j : Fin m, (ξ j - μ) ^ 2
          = ∑ j : Fin m, (ξ j ^ 2 - 2 * μ * ξ j + μ ^ 2) := sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ j : Fin m, ξ j ^ 2 - 2 * μ * (∑ j : Fin m, ξ j) + (m : ℝ) * μ ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ = (m : ℝ) * betweenVar ξ := by rw [betweenVar_def, hμ]; field_simp [hmR]; ring
    rw [hsum, centeringQuadForm_eq_mul_betweenVar]

/-- Diagonal-minus-off-diagonal expansion of `centeringQuadForm`:
`centeringQuadForm ξ = ((m - 1) / m) * ∑ j, ξ j ^ 2 - (1 / m) * ∑ j, ∑ k ≠ j, ξ j * ξ k`. -/
theorem centeringQuadForm_eq_diag_sub_offdiag {m : ℕ} (ξ : Fin m → ℝ) :
    centeringQuadForm ξ =
      ((m - 1 : ℝ) / (m : ℝ)) * (∑ j : Fin m, ξ j ^ 2) -
        (1 / (m : ℝ)) * ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ξ j * ξ k := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [centeringQuadForm_def]
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [centeringQuadForm_eq_mul_betweenVar, betweenVar_def]
    have hoff : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ξ j * ξ k =
        (∑ j : Fin m, ξ j) ^ 2 - ∑ j : Fin m, ξ j ^ 2 := by
      have htot : (∑ j : Fin m, ξ j ^ 2) +
          ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ξ j * ξ k = (∑ j : Fin m, ξ j) ^ 2 := by
        calc (∑ j : Fin m, ξ j ^ 2) + ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, ξ j * ξ k
            = ∑ j : Fin m, (ξ j * ξ j + ∑ k ∈ Finset.univ.erase j, ξ j * ξ k) := by
              rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin m, ξ j * ∑ k : Fin m, ξ k := sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]
              exact Finset.add_sum_erase Finset.univ (fun k ↦ ξ j * ξ k) (mem_univ j)
          _ = (∑ j : Fin m, ξ j) ^ 2 := by rw [← sum_mul, sq]
      linarith
    rw [hoff]; field_simp [hmR]; ring

private lemma norm_sq_starProjection_ones_orth {m : ℕ} [NeZero m]
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖(Submodule.span ℝ ({WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))} :
        Set (EuclideanSpace ℝ (Fin m))))ᗮ.starProjection x‖ ^ 2 =
      centeringQuadForm (fun j ↦ x.ofLp j) := by
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ ({ones} : Set _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hones_norm_sq : ‖ones‖ ^ 2 = (m : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [ones]
  have hinner : inner ℝ ones x = ∑ j : Fin m, x.ofLp j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, ones]
  let c : ℝ := (1 / (m : ℝ)) * ∑ j : Fin m, x.ofLp j
  let v : EuclideanSpace ℝ (Fin m) := x - c • ones
  have hv_orth : v ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨a, rfl⟩
    rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hones_norm_sq, hinner]
    dsimp [c]; field_simp [hm_pos.ne']; ring
  have hc_mem : c • ones ∈ L := Submodule.smul_mem L c (Submodule.subset_span (Set.mem_singleton _))
  have hproj : Lᗮ.starProjection x = v := by
    have hdecomp : x = c • ones + v := by dsimp [v]; abel
    have h0 : Lᗮ.starProjection (c • ones) = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hc_mem
    rw [hdecomp, map_add, h0, Submodule.starProjection_eq_self_iff.mpr hv_orth, zero_add]
  rw [hproj, EuclideanSpace.real_norm_sq_eq, centeringQuadForm_eq_sum_sub_mean_sq]
  refine sum_congr rfl fun j _ ↦ ?_
  simp [v, ones, c]

private lemma finrank_ones_orth {m : ℕ} [NeZero m] :
    Module.finrank ℝ (Submodule.span ℝ ({WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))} :
        Set (EuclideanSpace ℝ (Fin m))))ᗮ = m - 1 := by
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦
      v.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) h0
    simp [ones] at hcoord
  have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ones} : Set _))
  rw [finrank_span_singleton hones_ne, finrank_euclideanSpace_fin] at htot
  change 1 + Module.finrank ℝ (Submodule.span ℝ ({WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))} :
    Set (EuclideanSpace ℝ (Fin m))))ᗮ = m at htot
  omega

/-- Exact $\chi^2_{m - 1}$ law of `centeringQuadForm` on i.i.d. standard Gaussian vectors: if
`Z : Ω → Fin m → ℝ` has i.i.d. `gaussianReal 0 1` coordinates with `m ≥ 1`, then
`centeringQuadForm ∘ Z` has law `chiSquaredMeasure (m - 1 : ℝ)`. -/
theorem hasLaw_centeringQuadForm_stdNormal {m : ℕ} [NeZero m] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin m → ℝ}
    (hZ : HasLaw Z (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ centeringQuadForm (Z ω))
      (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)) P := by
  let ones : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := (Submodule.span ℝ ({ones} : Set _))ᗮ
  have hstd : HasLaw (fun ω ↦ WithLp.toLp 2 (Z ω)) (stdGaussian (EuclideanSpace ℝ (Fin m))) P := by
    refine ⟨(PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable
      hZ.aemeasurable, ?_⟩
    change P.map ((WithLp.toLp 2) ∘ Z) = stdGaussian (EuclideanSpace ℝ (Fin m))
    rw [← AEMeasurable.map_map_of_aemeasurable
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable hZ.aemeasurable,
      hZ.map_eq]
    exact map_pi_eq_stdGaussian
  have hproj_law : HasLaw (fun ω ↦ ‖K.starProjection (WithLp.toLp 2 (Z ω))‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ K : ℝ)) P := by
    refine ⟨by fun_prop, ?_⟩
    have hcomp : (fun ω ↦ ‖K.starProjection (WithLp.toLp 2 (Z ω))‖ ^ 2) =
        (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖K.starProjection x‖ ^ 2) ∘
          (fun ω ↦ WithLp.toLp 2 (Z ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hstd.aemeasurable,
      hstd.map_eq, K.map_norm_sq_starProjection_stdGaussian]
  have hfun : (fun ω ↦ ‖K.starProjection (WithLp.toLp 2 (Z ω))‖ ^ 2) =
      fun ω ↦ centeringQuadForm (Z ω) := funext fun ω ↦ norm_sq_starProjection_ones_orth _
  have hdim : (Module.finrank ℝ K : ℝ) = (m : ℝ) - 1 := by
    rw [finrank_ones_orth, Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m)), Nat.cast_one]
  rwa [hfun, hdim] at hproj_law

end LocalESSAndQuadraticForm

/-! ### 4. Proposition 2.3 (ii): Chi-Squared Asymptotics of Local $\hat{R}(x)$ -/

section ChiSquaredAsymptotics

private lemma tendsto_measureReal_abs_mul_ge_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Y : (n : ℕ) → Ω n → ℝ} {Z : Ω₀ → ℝ} {a : ℕ → ℝ}
    (hYZ : TendstoInDistribution Y atTop Z P P₀) (ha : Tendsto a atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |a n * Y n ω|}) atTop (𝓝 0) := by
  have hprod : TendstoInDistribution (fun n ω ↦ a n * Y n ω) atTop (fun _ : Ω₀ ↦ (0 : ℝ)) P P₀ := by
    have h0 : TendstoInDistribution (fun n ω ↦ (Y n ω, a n)) atTop
        (fun ω₀ ↦ (Z ω₀, (0 : ℝ))) P P₀ :=
      hYZ.prodMk_of_tendsto_measure_dist_ge (fun _ ↦ aemeasurable_const) fun δ hδ ↦ by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ha.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
        have hemp : {ω : Ω n | δ ≤ dist (a n) 0} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hn h
        rw [hemp, measureReal_empty]
    simpa [Function.comp_def, mul_zero] using h0.continuous_comp (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
      (continuous_snd.mul continuous_fst)
  have hclosed : IsClosed {y : ℝ | ε ≤ |y|} := isClosed_le continuous_const continuous_abs
  have hlim_limsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hprod.tendsto hclosed
  have hzero : P₀.map (fun _ : Ω₀ ↦ (0 : ℝ)) {y : ℝ | ε ≤ |y|} = 0 := by
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ hclosed.measurableSet]
    simp [not_le.mpr hε]
  rw [ProbabilityMeasure.coe_mk, hzero] at hlim_limsup
  have ht0 : Tendsto (fun n ↦ ((P n).map (fun ω ↦ a n * Y n ω)) {y : ℝ | ε ≤ |y|}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le (by simp) (by simpa using hlim_limsup)
  have hreal : Tendsto (fun n ↦ (((P n).map (fun ω ↦ a n * Y n ω)) {y : ℝ | ε ≤ |y|}).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht0
  refine hreal.congr fun n ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hprod.forall_aemeasurable n) hclosed.measurableSet]; rfl

private lemma tendstoInDistribution_pi_stdNormal {m : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : (n : ℕ) → Fin m → Ω n → ℝ} {Z : Ω₀ → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P₀)
    (hind : ∀ n, iIndepFun (ξ n) (P n))
    (hmarg : ∀ j : Fin m, TendstoInDistribution (fun n ω ↦ ξ n j ω) atTop Z P P₀) :
    TendstoInDistribution (fun n ω j ↦ ξ n j ω) atTop (fun v : Fin m → ℝ ↦ v)
      P (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  have hξ_aem : ∀ n j, AEMeasurable (ξ n j) (P n) := fun n j ↦ (hmarg j).forall_aemeasurable n
  have hvec_euc : TendstoInDistribution (fun n ω ↦ WithLp.toLp 2 (fun j ↦ ξ n j ω))
      atTop (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m))
      P (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp_aemeasurable
        (AEMeasurable.of_eval fun j ↦ hξ_aem n j))
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.aemeasurable fun t ↦ ?_
    have hcf_n : ∀ n,
        charFun ((P n).map (fun ω ↦ WithLp.toLp 2 (fun j ↦ ξ n j ω))) t =
          ∏ j : Fin m, charFun ((P n).map (ξ n j)) (t.ofLp j) := fun n ↦
      (iIndepFun_iff_charFun_pi (hξ_aem n)).mp (hind n) t
    have hcf_lim :
        charFun ((Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (WithLp.toLp 2)) t =
          ∏ j : Fin m, charFun (P₀.map Z) (t.ofLp j) := by
      rw [charFun_pi]; exact prod_congr rfl fun j _ ↦ by rw [hZ.map_eq]
    simp_rw [hcf_n, hcf_lim]
    exact tendsto_finsetProd _ fun j _ ↦ (hmarg j).tendsto_charFun (t.ofLp j)
  simpa [Function.comp_def] using hvec_euc.continuous_comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))

private lemma empiricalChainCdf_tendstoInMeasure {m : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Θ : (n : ℕ) → Ω n → Fin n → Fin m → ℝ} {x Fx : ℝ} {Z₀ : Ω₀ → ℝ}
    (hclt : ∀ j : Fin m,
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
        atTop Z₀ P P₀)
    (j : Fin m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |empiricalChainCdf (Θ n ω) j x - Fx|})
      atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine (tendsto_measureReal_abs_mul_ge_zero (hclt j) ha hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  congr 1; ext ω
  have heq : (√(n : ℝ))⁻¹ * (√(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx)) =
      empiricalChainCdf (Θ n ω) j x - Fx := by field_simp [hn_pos.ne']
  simp only [Set.mem_ofPred_eq, heq]

private lemma empiricalWithinVar_tendstoInMeasure {m : ℕ} [NeZero m]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Θ : (n : ℕ) → Ω n → Fin n → Fin m → ℝ} {x Fx : ℝ} (hFx : Fx ∈ Set.Ioo (0 : ℝ) 1)
    {Z₀ : Ω₀ → ℝ}
    (hclt : ∀ j : Fin m,
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
        atTop Z₀ P P₀)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |empiricalWithinVar (Θ n ω) x - Fx * (1 - Fx)|})
      atTop (𝓝 0) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hle_j : ∀ (n : ℕ) (ω : Ω n),
      |empiricalWithinVar (Θ n ω) x - Fx * (1 - Fx)| ≤
        (1 / (m : ℝ)) * ∑ j : Fin m, |empiricalChainCdf (Θ n ω) j x - Fx| := fun n ω ↦ by
    have hdiff : empiricalWithinVar (Θ n ω) x - Fx * (1 - Fx) =
        (1 / (m : ℝ)) * ∑ j : Fin m,
          (empiricalChainCdf (Θ n ω) j x - Fx) * (1 - empiricalChainCdf (Θ n ω) j x - Fx) := by
      rw [empiricalWithinVar_def, withinVar_def]
      have h1 : Fx * (1 - Fx) = (1 / (m : ℝ)) * ∑ _j : Fin m, Fx * (1 - Fx) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hm_pos.ne']
      rw [h1, ← mul_sub, ← sum_sub_distrib]
      exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < (1 : ℝ) / (m : ℝ))]
    refine mul_le_mul_of_nonneg_left
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)) (by positivity)
    rw [abs_mul]
    have hmem := empiricalChainCdf_mem_Icc (Θ n ω) j x
    have hfac : |1 - empiricalChainCdf (Θ n ω) j x - Fx| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2, hFx.1, hFx.2]
    exact mul_le_of_le_one_right (abs_nonneg _) hfac
  have hsub : ∀ n,
      {ω | ε ≤ |empiricalWithinVar (Θ n ω) x - Fx * (1 - Fx)|} ⊆
        ⋃ j : Fin m, {ω | ε ≤ |empiricalChainCdf (Θ n ω) j x - Fx|} := fun n ω hω ↦ by
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_contra hall
    push Not at hall
    have hsum_lt : (∑ j : Fin m, |empiricalChainCdf (Θ n ω) j x - Fx|) < (m : ℝ) * ε :=
      (sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hall j).trans_eq (by simp)
    have hlt : (1 / (m : ℝ)) * ∑ j : Fin m, |empiricalChainCdf (Θ n ω) j x - Fx| < ε :=
      (mul_lt_mul_of_pos_left hsum_lt (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
    have hge : ε ≤ |empiricalWithinVar (Θ n ω) x - Fx * (1 - Fx)| := hω
    linarith [hle_j n ω]
  have hsum_tendsto :
      Tendsto (fun n ↦ ∑ j : Fin m, (P n).real {ω | ε ≤ |empiricalChainCdf (Θ n ω) j x - Fx|})
        atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin m))
      fun j _ ↦ empiricalChainCdf_tendstoInMeasure hclt j hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_tendsto
  exact (measureReal_mono (hsub n)).trans (measureReal_iUnion_fintype_le _)

/-- Asymptotic $\chi^2_{m - 1}$ law of the scaled local diagnostic: suppose $m \ge 1$ chains are
mutually independent and each chain empirical CDF satisfies the Markov chain central limit theorem
$\sqrt{n}(\hat{F}_j(x) - F(x)) \xrightarrow{d} \mathcal{N}(0, \sigma^2)$ with $F(x) \in (0, 1)$
and $\sigma^2 > 0$. Then
$$\mathrm{ESS}(x)\bigl(\hat{R}^2(x) - 1\bigr) \xrightarrow{d} \chi^2_{m - 1}$$
as $n \to \infty$. -/
theorem tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one {m : ℕ} [NeZero m]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ωχ : Type*} [MeasurableSpace Ωχ] {Pχ : Measure Ωχ} [IsProbabilityMeasure Pχ]
    {Θ : (n : ℕ) → Ω n → Fin n → Fin m → ℝ} {x Fx σSq : ℝ}
    (hFx : Fx ∈ Set.Ioo (0 : ℝ) 1) (hσSq : 0 < σSq)
    {Z₀ : Ω₀ → ℝ} (hZ₀ : HasLaw Z₀ (gaussianReal 0 (NNReal.mk σSq hσSq.le)) P₀)
    {Q : Ωχ → ℝ} (hQ : HasLaw Q (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)) Pχ)
    (hind : ∀ n, iIndepFun (fun j ω ↦ empiricalChainCdf (Θ n ω) j x) (P n))
    (hclt : ∀ j : Fin m,
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
        atTop Z₀ P P₀) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1))
      atTop Q P Pχ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hFx_prod_pos : 0 < Fx * (1 - Fx) := mul_pos hFx.1 (sub_pos.mpr hFx.2)
  let ξ : (n : ℕ) → Fin m → Ω n → ℝ :=
    fun n j ω ↦ (√σSq)⁻¹ * (√(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
  have hZ_std : HasLaw (fun ω₀ ↦ (√σSq)⁻¹ * Z₀ ω₀) (gaussianReal 0 1) P₀ := by
    have hdiv := gaussianReal_div_const hZ₀ (√σSq)
    have hv : NNReal.mk σSq hσSq.le / NNReal.mk (√σSq ^ 2) (sq_nonneg _) = 1 := by
      ext; simp [Real.sq_sqrt hσSq.le, div_self hσSq.ne']
    rw [zero_div, hv] at hdiv
    simpa [div_eq_inv_mul] using hdiv
  have hξ_marg : ∀ j : Fin m,
      TendstoInDistribution (fun n ω ↦ ξ n j ω) atTop (fun ω₀ ↦ (√σSq)⁻¹ * Z₀ ω₀) P P₀ :=
    fun j ↦ (hclt j).continuous_comp (g := fun y : ℝ ↦ (√σSq)⁻¹ * y) (by fun_prop)
  have hξ_ind : ∀ n, iIndepFun (ξ n) (P n) := fun n ↦
    (hind n).comp (fun _ y ↦ (√σSq)⁻¹ * (√(n : ℝ) * (y - Fx))) (fun _ ↦ by fun_prop)
  have hξ_joint := tendstoInDistribution_pi_stdNormal hZ_std hξ_ind hξ_marg
  have hquad_pi : TendstoInDistribution (fun n ω ↦ centeringQuadForm (fun j ↦ ξ n j ω)) atTop
      centeringQuadForm P (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    simpa [Function.comp_def] using hξ_joint.continuous_comp
      (g := centeringQuadForm (m := m)) continuous_centeringQuadForm
  have hquad_law : HasLaw centeringQuadForm
      (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1))
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) :=
    hasLaw_centeringQuadForm_stdNormal HasLaw.id
  have hquad : TendstoInDistribution (fun n ω ↦ centeringQuadForm (fun j ↦ ξ n j ω)) atTop
      Q P Pχ := by
    refine ⟨hquad_pi.forall_aemeasurable, hQ.aemeasurable, ?_⟩
    have heq : (⟨(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map centeringQuadForm,
        inferInstance⟩ : ProbabilityMeasure ℝ) = ⟨Pχ.map Q, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hquad_law.map_eq.trans hQ.map_eq.symm)
    exact heq ▸ hquad_pi.tendsto
  have hF_aem : ∀ n j, AEMeasurable (fun ω ↦ empiricalChainCdf (Θ n ω) j x) (P n) := fun n j ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (fun ω ↦ empiricalChainCdf (Θ 0 ω) j x) = fun _ ↦ (0 : ℝ) := by
        ext ω; simp [empiricalChainCdf_def]
      rw [h0]; exact aemeasurable_const
    · have hn_pos : (0 : ℝ) < √(n : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hrec : (fun ω ↦ empiricalChainCdf (Θ n ω) j x) =
          fun ω ↦ (√(n : ℝ))⁻¹ * (√(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx)) + Fx := by
        ext ω; field_simp [hn_pos.ne']; ring
      rw [hrec]; exact (((hclt j).forall_aemeasurable n).const_mul _).add_const Fx
  have hW_aem : ∀ n, AEMeasurable (fun ω ↦ empiricalWithinVar (Θ n ω) x) (P n) := fun n ↦ by
    simp_rw [empiricalWithinVar_def, withinVar_def]
    exact (Finset.aemeasurable_fun_sum _ fun j _ ↦
      (hF_aem n j).mul (aemeasurable_const.sub (hF_aem n j))).const_mul _
  have hnum : TendstoInDistribution
      (fun n ω ↦ (Fx * (1 - Fx)) * centeringQuadForm (fun j ↦ ξ n j ω)) atTop
      (fun ωχ ↦ (Fx * (1 - Fx)) * Q ωχ) P Pχ :=
    hquad.continuous_comp (g := fun y : ℝ ↦ (Fx * (1 - Fx)) * y) (by fun_prop)
  have hratio := hnum.div_of_tendsto_measure_abs_sub_ge hFx_prod_pos.ne' hW_aem
    fun ε hε ↦ empiricalWithinVar_tendstoInMeasure hFx hclt hε
  have hlim_cancel : (fun ωχ ↦ (Fx * (1 - Fx)) * Q ωχ / (Fx * (1 - Fx))) = Q := by
    ext ωχ; exact mul_div_cancel_left₀ _ hFx_prod_pos.ne'
  rw [hlim_cancel] at hratio
  have hident : ∀ (n : ℕ) (ω : Ω n),
      localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1) =
        (Fx * (1 - Fx)) * centeringQuadForm (fun j ↦ ξ n j ω) /
          empiricalWithinVar (Θ n ω) x := fun n ω ↦ by
    rw [empiricalLocalR_sq, add_sub_cancel_left, empiricalBetweenVar_def, localESS_def]
    rcases eq_or_ne n 0 with rfl | hn
    · have hb0 : betweenVar (fun j ↦ empiricalChainCdf (Θ 0 ω) j x) = 0 := by
        simp [empiricalChainCdf_def]
      have hξ0 : centeringQuadForm (fun j ↦ ξ 0 j ω) = 0 := by simp [ξ, centeringQuadForm_def]
      simp [hb0, hξ0]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hB : betweenVar (fun j ↦ empiricalChainCdf (Θ n ω) j x) =
          (σSq / ((n : ℝ) * (m : ℝ))) * centeringQuadForm (fun j ↦ ξ n j ω) := by
        rw [centeringQuadForm_def, betweenVar_eq_pairwise_sum]
        have hdiff_sq : ∀ j k : Fin m,
            (ξ n j ω - ξ n k ω) ^ 2 =
              ((n : ℝ) / σSq) *
                (empiricalChainCdf (Θ n ω) j x - empiricalChainCdf (Θ n ω) k x) ^ 2 := fun j k ↦ by
          dsimp only [ξ]
          have hsub :
              (√σSq)⁻¹ * (√(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx)) -
                  (√σSq)⁻¹ * (√(n : ℝ) * (empiricalChainCdf (Θ n ω) k x - Fx)) =
                (√(n : ℝ) / √σSq) *
                  (empiricalChainCdf (Θ n ω) j x - empiricalChainCdf (Θ n ω) k x) := by ring
          rw [hsub, mul_pow, div_pow, Real.sq_sqrt hn_pos.le, Real.sq_sqrt hσSq.le]
        simp_rw [hdiff_sq, ← mul_sum]; field_simp [hn_pos.ne', hm_pos.ne', hσSq.ne']
      rw [hB]
      by_cases hw : empiricalWithinVar (Θ n ω) x = 0
      · simp [hw]
      · field_simp [hn_pos.ne', hm_pos.ne', hσSq.ne', hw]
  simpa only [← hident] using hratio

/-- Consistent plug-in estimator corollary: if $\widehat{\mathrm{ESS}}(x)$ is a consistent
estimator of $\mathrm{ESS}(x)$ in the sense that
$\widehat{\mathrm{ESS}}_n(x) / \mathrm{ESS}_n(x) \xrightarrow{p} 1$, then
$\widehat{\mathrm{ESS}}_n(x)(\hat{R}^2(x) - 1) \xrightarrow{d} \chi^2_{m - 1}$. -/
theorem tendstoInDistribution_estESS_empiricalLocalR_sq_sub_one {m : ℕ} [NeZero m]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ωχ : Type*} [MeasurableSpace Ωχ] {Pχ : Measure Ωχ} [IsProbabilityMeasure Pχ]
    {Θ : (n : ℕ) → Ω n → Fin n → Fin m → ℝ} {x Fx σSq : ℝ}
    (hFx : Fx ∈ Set.Ioo (0 : ℝ) 1) (hσSq : 0 < σSq)
    {Z₀ : Ω₀ → ℝ} (hZ₀ : HasLaw Z₀ (gaussianReal 0 (NNReal.mk σSq hσSq.le)) P₀)
    {Q : Ωχ → ℝ} (hQ : HasLaw Q (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)) Pχ)
    (hind : ∀ n, iIndepFun (fun j ω ↦ empiricalChainCdf (Θ n ω) j x) (P n))
    (hclt : ∀ j : Fin m,
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
        atTop Z₀ P P₀)
    {estESS : (n : ℕ) → Ω n → ℝ} (hest_aem : ∀ n, AEMeasurable (estESS n) (P n))
    (hest_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |estESS n ω / localESS n m Fx σSq - 1|})
        atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ estESS n ω * (empiricalLocalR (Θ n ω) x ^ 2 - 1))
      atTop Q P Pχ := by
  have hmain := tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one hFx hσSq hZ₀ hQ hind hclt
  have hmul := hmain.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n ω ↦ estESS n ω / localESS n m Fx σSq) (c := (1 : ℝ))
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
    (fun n ↦ (hest_aem n).div_const _)
    (fun ε hε ↦ by simpa only [Real.dist_eq] using hest_cons ε hε)
  have h1Q : (fun ωχ ↦ (1 : ℝ) * Q ωχ) = Q := by ext ωχ; simp
  rw [h1Q] at hmul
  have hTarget_aem : ∀ n, AEMeasurable
      (fun ω ↦ estESS n ω * (empiricalLocalR (Θ n ω) x ^ 2 - 1)) (P n) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : (fun ω ↦ estESS 0 ω * (empiricalLocalR (Θ 0 ω) x ^ 2 - 1)) =
          fun _ ↦ (0 : ℝ) := funext fun ω ↦ by
        simp [empiricalLocalR_def, localR_def, empiricalChainCdf_def, localRVal_const]
      rw [h0]; exact aemeasurable_const
    · have hess_pos : 0 < localESS n m Fx σSq :=
        localESS_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero (NeZero.ne m)) hFx hσSq
      have heq : (fun ω ↦ estESS n ω * (empiricalLocalR (Θ n ω) x ^ 2 - 1)) =
          fun ω ↦ (estESS n ω / localESS n m Fx σSq) *
            (localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1)) := funext fun ω ↦ by
        field_simp [hess_pos.ne']
      rw [heq]; exact hmul.forall_aemeasurable n
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hmul hTarget_aem fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hess_pos : 0 < localESS n m Fx σSq :=
    localESS_pos (by omega) (Nat.pos_of_ne_zero (NeZero.ne m)) hFx hσSq
  have hemp : {ω : Ω n | ε ≤ dist (estESS n ω * (empiricalLocalR (Θ n ω) x ^ 2 - 1))
      (estESS n ω / localESS n m Fx σSq *
        (localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1)))} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω
      have heq : estESS n ω * (empiricalLocalR (Θ n ω) x ^ 2 - 1) =
          estESS n ω / localESS n m Fx σSq *
            (localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1)) := by
        field_simp [hess_pos.ne']
      rw [heq, dist_self] at hω; exact not_le.mpr hε hω
  rw [hemp, measureReal_empty]

private lemma iIndepFun_empiricalChainCdf_pi {n m : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F]
    (x : ℝ) :
    iIndepFun (fun j (θ : Fin n → Fin m → ℝ) ↦ empiricalChainCdf θ j x)
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F) := by
  let P_n : Measure (Fin n → Fin m → ℝ) :=
    Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F
  let swapSigma : ((_ : Fin n) × Fin m) ≃ ((_ : Fin m) × Fin n) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun p ↦ ⟨p.2, p.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have htranspose : MeasurePreserving (fun (θ : Fin n → Fin m → ℝ) j i ↦ θ i j)
      P_n (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F) := by
    have hm := (TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin n) ↦ F)).comp
      ((measurePreserving_piCongrLeft (fun _ : (_ : Fin m) × Fin n ↦ F) swapSigma).comp
        (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin m) ↦ F)).symm)
    have hcomp :
        (⇑(MeasurableEquiv.piCurry fun (_ : Fin m) (_ : Fin n) ↦ ℝ) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) swapSigma) ∘
          ⇑(MeasurableEquiv.piCurry fun (_ : Fin n) (_ : Fin m) ↦ ℝ).symm) =
            fun (θ : Fin n → Fin m → ℝ) j i ↦ θ i j := by
      ext θ j i; rfl
    exact hcomp ▸ hm
  let g : (Fin n → ℝ) → ℝ := fun v ↦ (1 / (n : ℝ)) * ∑ i : Fin n, if v i ≤ x then 1 else 0
  have hg_meas : Measurable g := measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    Measurable.ite ((measurable_pi_apply i) measurableSet_Iic) measurable_const measurable_const)
  have hind_T : iIndepFun (fun j (v : Fin m → Fin n → ℝ) ↦ g (v j))
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F) :=
    iIndepFun_pi (μ := fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F)
      (X := fun _ ↦ g) (fun _ ↦ hg_meas.aemeasurable)
  have hmeas_j : ∀ j : Fin m, Measurable (fun θ : Fin n → Fin m → ℝ ↦ g (fun i ↦ θ i j)) :=
    fun j ↦ hg_meas.comp (Measurable.of_eval fun i ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmeas_vj : ∀ j : Fin m, Measurable (fun v : Fin m → Fin n → ℝ ↦ g (v j)) :=
    fun j ↦ hg_meas.comp (measurable_pi_apply j)
  have hmeas_v : Measurable (fun (v : Fin m → Fin n → ℝ) j ↦ g (v j)) :=
    Measurable.of_eval hmeas_vj
  have hpre : iIndepFun (fun j θ ↦ g (fun i ↦ θ i j)) P_n := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas_j j).aemeasurable)]
    have h1 : P_n.map (fun θ j ↦ g (fun i ↦ θ i j)) =
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F).map (fun v j ↦ g (v j)) := by
      change P_n.map ((fun (v : Fin m → Fin n → ℝ) j ↦ g (v j)) ∘ (fun θ j i ↦ θ i j)) = _
      rw [← Measure.map_map hmeas_v htranspose.measurable, htranspose.map_eq]
    have h2 : ∀ j : Fin m, P_n.map (fun θ ↦ g (fun i ↦ θ i j)) =
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ F).map (fun v ↦ g (v j)) := by
      intro j
      change P_n.map ((fun (v : Fin m → Fin n → ℝ) ↦ g (v j)) ∘ (fun θ j i ↦ θ i j)) = _
      rw [← Measure.map_map (hmeas_vj j) htranspose.measurable, htranspose.map_eq]
    rw [h1]; simp_rw [h2]
    exact (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hmeas_vj j).aemeasurable)).mp hind_T
  simpa [g, empiricalChainCdf_def] using hpre

/-- Concrete i.i.d. specialization of the asymptotic $\chi^2_{m - 1}$ law:
for any probability measure `F` on `ℝ`, any point `x : ℝ` with $F(x) \in (0, 1)$, and any
number of chains $m \ge 1$, under the canonical i.i.d. product sample laws
`P n := Measure.pi (fun _ : Fin n ↦ Measure.pi (fun _ : Fin m ↦ F))`,
$$n m \bigl(\hat{R}^2(x) - 1\bigr) \xrightarrow{d} \chi^2_{m - 1}$$
as $n \to \infty$. -/
theorem tendstoInDistribution_iid_empiricalLocalR_sq_sub_one {m : ℕ} [NeZero m]
    (F : Measure ℝ) [IsProbabilityMeasure F] {x : ℝ}
    (hFx : cdf F x ∈ Set.Ioo (0 : ℝ) 1)
    {Ωχ : Type*} [MeasurableSpace Ωχ] {Pχ : Measure Ωχ} [IsProbabilityMeasure Pχ]
    {Q : Ωχ → ℝ} (hQ : HasLaw Q (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)) Pχ) :
    TendstoInDistribution
      (fun (n : ℕ) (θ : Fin n → Fin m → ℝ) ↦
        (n : ℝ) * (m : ℝ) * (empiricalLocalR θ x ^ 2 - 1))
      atTop Q
      (fun n ↦ Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F) Pχ := by
  let σSq : ℝ := cdf F x * (1 - cdf F x)
  have hσSq : 0 < σSq := mul_pos hFx.1 (sub_pos.mpr hFx.2)
  have hess_eq : ∀ n : ℕ, localESS n m (cdf F x) σSq = (n : ℝ) * (m : ℝ) :=
    fun n ↦ localESS_iid n m hσSq.ne'
  simp_rw [← hess_eq]
  let P : (n : ℕ) → Measure (Fin n → Fin m → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F
  have hind : ∀ n, iIndepFun (fun j (θ : Fin n → Fin m → ℝ) ↦ empiricalChainCdf θ j x) (P n) :=
    fun n ↦ iIndepFun_empiricalChainCdf_pi F x
  let Pinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ F
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ if ω i ≤ x then 1 else 0
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    Measurable.ite ((measurable_pi_apply i) measurableSet_Iic) measurable_const measurable_const
  have hY_ind : iIndepFun Y Pinf :=
    iIndepFun_infinitePi (X := fun _ (z : ℝ) ↦ if z ≤ x then (1 : ℝ) else 0)
      fun _ ↦ Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) Pinf Pinf := fun i ↦ by
    have hmp : ∀ k : ℕ, MeasurePreserving (fun ω : ℕ → ℝ ↦ ω k) Pinf F :=
      fun k ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F) k
    have hind_meas : Measurable (fun z : ℝ ↦ if z ≤ x then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    refine ⟨(hY_meas i).aemeasurable, (hY_meas 0).aemeasurable, ?_⟩
    change Pinf.map ((fun z : ℝ ↦ if z ≤ x then (1 : ℝ) else 0) ∘ fun ω : ℕ → ℝ ↦ ω i) =
      Pinf.map ((fun z : ℝ ↦ if z ≤ x then (1 : ℝ) else 0) ∘ fun ω : ℕ → ℝ ↦ ω 0)
    rw [← Measure.map_map hind_meas (hmp i).measurable,
      ← Measure.map_map hind_meas (hmp 0).measurable, (hmp i).map_eq, (hmp 0).map_eq]
  have hY0_mem : MemLp (Y 0) 2 Pinf :=
    MemLp.of_bound (hY_meas 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by dsimp [Y]; split_ifs <;> norm_num)
  have hY0_mean : Pinf[Y 0] = cdf F x := by
    have hmp0 := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F) 0
    have hY0_ind : Y 0 = ((fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iic x).indicator 1 := by
      ext ω; by_cases h : ω 0 ≤ x <;> simp [Y, h]
    rw [hY0_ind, integral_indicator_one ((measurable_pi_apply 0) measurableSet_Iic), cdf_eq_real,
      ← hmp0.map_eq, map_measureReal_apply hmp0.measurable measurableSet_Iic]
  have hY0_var : Var[Y 0; Pinf] = σSq := by
    rw [variance_eq_sub hY0_mem]
    have hsq : Y 0 ^ 2 = Y 0 := by ext ω; dsimp [Y]; split_ifs <;> norm_num
    change Pinf[Y 0 ^ 2] - Pinf[Y 0] ^ 2 = σSq
    rw [hsq, hY0_mean]; dsimp [σSq]; ring
  have hvar_nn : Var[Y 0; Pinf].toNNReal = NNReal.mk σSq hσSq.le := by
    ext; simp [hY0_var, Real.toNNReal_of_nonneg hσSq.le]
  have hclt_inf : TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → ℝ) ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x))
      atTop (id : ℝ → ℝ) (fun _ ↦ Pinf) (gaussianReal 0 (NNReal.mk σSq hσSq.le)) := by
    have h := tendstoInDistribution_inv_sqrt_mul_sum_sub
      (P := Pinf) (P' := gaussianReal 0 (NNReal.mk σSq hσSq.le)) (X := Y) (Y := id)
      (hvar_nn.symm ▸ HasLaw.id) hY0_mem hY_ind hY_ident
    simpa only [hY0_mean] using h
  have hclt : ∀ j : Fin m,
      TendstoInDistribution
        (fun (n : ℕ) θ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x))
        atTop (id : ℝ → ℝ) P (gaussianReal 0 (NNReal.mk σSq hσSq.le)) := fun j ↦ by
    refine ⟨fun n ↦ (((measurable_empiricalChainCdf j x).sub_const _).const_mul _).aemeasurable,
      aemeasurable_id, ?_⟩
    have hmap_eq : ∀ n : ℕ,
        (P n).map (fun θ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x)) =
          Pinf.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x)) := by
      intro n
      let f_n : (Fin n → ℝ) → ℝ := fun v ↦
        √(n : ℝ) * ((1 / (n : ℝ)) * (∑ i : Fin n, if v i ≤ x then 1 else 0) - cdf F x)
      have hf_n_meas : Measurable f_n := measurable_const.mul
        ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          Measurable.ite ((measurable_pi_apply i) measurableSet_Iic)
            measurable_const measurable_const)).sub_const _)
      have hproj_P : MeasurePreserving (fun (θ : Fin n → Fin m → ℝ) i ↦ θ i j)
          (P n) (Measure.pi fun _ : Fin n ↦ F) :=
        measurePreserving_pi (fun _ : Fin n ↦ Measure.pi fun _ : Fin m ↦ F) (fun _ : Fin n ↦ F)
          (fun _ ↦ measurePreserving_eval (fun _ : Fin m ↦ F) j)
      have hproj_inf : MeasurePreserving (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω i.val)
          Pinf (Measure.pi fun _ : Fin n ↦ F) := by
        have hrest : MeasurePreserving (Finset.range n).restrict Pinf
            (Measure.pi fun _ : ↥(Finset.range n) ↦ F) :=
          ⟨Finset.measurable_restrict _, Measure.infinitePi_map_restrict _⟩
        let e : ↥(Finset.range n) ≃ Fin n :=
          { toFun := fun k ↦ ⟨k.val, Finset.mem_range.mp k.2⟩
            invFun := fun i ↦ ⟨i.val, Finset.mem_range.mpr i.isLt⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Fin.ext rfl }
        exact (measurePreserving_piCongrLeft (fun _ : Fin n ↦ F) e).comp hrest
      have hlhs : (fun θ : Fin n → Fin m → ℝ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x)) =
          f_n ∘ fun θ i ↦ θ i j := rfl
      have hrhs : (fun ω : ℕ → ℝ ↦
            (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x)) =
          f_n ∘ fun ω (i : Fin n) ↦ ω i.val := by
        ext ω; dsimp only [Function.comp_def, f_n, Y]
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ if ω k ≤ x then (1 : ℝ) else 0) n]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [hsq]
      rw [hlhs, hrhs, ← Measure.map_map hf_n_meas hproj_P.measurable,
        ← Measure.map_map hf_n_meas hproj_inf.measurable, hproj_P.map_eq, hproj_inf.map_eq]
    have hprob_eq :
        (fun n : ℕ ↦ (⟨(P n).map (fun θ ↦ √(n : ℝ) * (empiricalChainCdf θ j x - cdf F x)),
          inferInstance⟩ : ProbabilityMeasure ℝ)) =
        fun n ↦ ⟨Pinf.map (fun ω ↦ (√(n : ℝ))⁻¹ *
          (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) * cdf F x)), inferInstance⟩ := by
      ext1 n; exact ProbabilityMeasure.toMeasure_injective (hmap_eq n)
    rw [hprob_eq]; exact hclt_inf.tendsto
  exact tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one hFx hσSq HasLaw.id hQ hind hclt

end ChiSquaredAsymptotics

/-! ### 5. Threshold $R_{\lim,\alpha}(x)$ and Asymptotic Type I Error -/

section ThresholdAndTypeIError

/-- Asymptotic threshold $R_{\lim,\alpha}(x) = \sqrt{1 + z_{m - 1, 1 - \alpha} / \mathrm{ESS}(x)}$,
where $z_{m - 1, 1 - \alpha}$ is the $(1 - \alpha)$-quantile of the $\chi^2_{m - 1}$
distribution. -/
def localRLim (m : ℕ) (α ess : ℝ) : ℝ :=
  √(1 + (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)).quantile (1 - α) / ess)

/-- Explicit formula for `localRLim`. -/
theorem localRLim_def (m : ℕ) (α ess : ℝ) :
    localRLim m α ess =
      √(1 + (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)).quantile (1 - α) / ess) :=
  (rfl)

/-- For $m \ge 2$ and $\alpha \in (0, 1)$, the $(1 - \alpha)$-quantile of $\chi^2_{m - 1}$ is
strictly positive. -/
theorem chiSquared_quantile_pos {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)).quantile (1 - α) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  rw [TauCeti.Probability.quantile_chiSquaredMeasure hm1.le h1α]
  exact mul_pos zero_lt_two (TauCeti.inverseRegularizedGamma_pos (half_pos hm1) h1α)

/-- The threshold satisfies $R_{\lim,\alpha}(x) \ge 1$ for $m \ge 2$, $\alpha \in (0, 1)$, and
$\mathrm{ESS}(x) > 0$. -/
theorem localRLim_ge_one {m : ℕ} (hm : 2 ≤ m) {α ess : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hess : 0 < ess) :
    1 ≤ localRLim m α ess := by
  rw [localRLim_def]
  exact Real.le_sqrt_of_sq_le (by linarith [div_pos (chiSquared_quantile_pos hm hα) hess])

/-- Squared threshold identity $R_{\lim,\alpha}(x)^2 = 1 + z_{m-1, 1-\alpha} / \mathrm{ESS}(x)$. -/
theorem localRLim_sq {m : ℕ} (hm : 2 ≤ m) {α ess : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hess : 0 < ess) :
    localRLim m α ess ^ 2 =
      1 + (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)).quantile (1 - α) / ess := by
  rw [localRLim_def, Real.sq_sqrt]
  exact add_nonneg zero_le_one (div_nonneg (chiSquared_quantile_pos hm hα).le hess.le)

/-- Antitonicity of `localRLim` in the effective sample size `ess > 0`: larger effective sample
size yields a stricter (smaller) threshold. -/
theorem localRLim_anti_ess {m : ℕ} (hm : 2 ≤ m) {α ess₁ ess₂ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (h1 : 0 < ess₁) (h12 : ess₁ ≤ ess₂) :
    localRLim m α ess₂ ≤ localRLim m α ess₁ := by
  rw [localRLim_def, localRLim_def]
  exact Real.sqrt_le_sqrt (add_le_add_right
    (div_le_div_of_nonneg_left (chiSquared_quantile_pos hm hα).le h1 h12) 1)

/-- Antitonicity of `localRLim` in the Type I error level `α ∈ (0, 1)`: smaller significance
level `α` yields a higher threshold. -/
theorem localRLim_anti_alpha {m : ℕ} (hm : 2 ≤ m) {α₁ α₂ ess : ℝ}
    (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1)
    (h12 : α₁ ≤ α₂) (hess : 0 < ess) :
    localRLim m α₂ ess ≤ localRLim m α₁ ess := by
  rw [localRLim_def, localRLim_def]
  refine Real.sqrt_le_sqrt (add_le_add_right (div_le_div_of_nonneg_right ?_ hess.le) 1)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm1.le
  have _ : NullSingletonClass (TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)) :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hm1
  exact (Measure.strictMonoOn_quantile_of_noAtoms _).monotoneOn
    ⟨sub_pos.mpr hα₂.2, sub_lt_self 1 hα₂.1⟩ ⟨sub_pos.mpr hα₁.2, sub_lt_self 1 hα₁.1⟩
    (sub_le_sub_left h12 1)

/-- Asymptotic Type I error calibration: when $m \ge 2$ chains are mutually independent and each
chain empirical CDF satisfies the Markov chain central limit theorem with $F(x) \in (0, 1)$,
$\sigma^2 > 0$, and significance level $\alpha \in (0, 1)$,
$$\mathbb{P}\bigl(\hat{R}(x) \ge R_{\lim,\alpha}(x)\bigr) \longrightarrow \alpha$$
as $n \to \infty$. -/
theorem tendsto_typeIError_localRLim {m : ℕ} (hm : 2 ≤ m)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Θ : (n : ℕ) → Ω n → Fin n → Fin m → ℝ} {x Fx σSq α : ℝ}
    (hFx : Fx ∈ Set.Ioo (0 : ℝ) 1) (hσSq : 0 < σSq) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {Z₀ : Ω₀ → ℝ} (hZ₀ : HasLaw Z₀ (gaussianReal 0 (NNReal.mk σSq hσSq.le)) P₀)
    (hind : ∀ n, iIndepFun (fun j ω ↦ empiricalChainCdf (Θ n ω) j x) (P n))
    (hclt : ∀ j : Fin m,
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (empiricalChainCdf (Θ n ω) j x - Fx))
        atTop Z₀ P P₀) :
    Tendsto
      (fun n ↦ (P n).real {ω | empiricalLocalR (Θ n ω) x ≥ localRLim m α (localESS n m Fx σSq)})
      atTop (𝓝 α) := by
  have _ : NeZero m := ⟨by omega⟩
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let μχ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure ((m : ℝ) - 1)
  have _ : IsProbabilityMeasure μχ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm1.le
  have hnoatom : NullSingletonClass μχ :=
    TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hm1
  let q : ℝ := μχ.quantile (1 - α)
  have h1α : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩
  have hcdf_q : cdf μχ q = 1 - α := Measure.cdf_quantile_of_noAtoms μχ h1α.1 h1α.2
  let Y : (n : ℕ) → Ω n → ℝ :=
    fun n ω ↦ localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1)
  have hdist : TendstoInDistribution Y atTop (id : ℝ → ℝ) P μχ :=
    tendstoInDistribution_localESS_empiricalLocalR_sq_sub_one hFx hσSq hZ₀ HasLaw.id hind hclt
  have hmap_id : μχ.map (id : ℝ → ℝ) = μχ := Measure.map_id
  have _ : NullSingletonClass (μχ.map (id : ℝ → ℝ)) := hmap_id.symm ▸ hnoatom
  have hcdf_pt : ∀ t : ℝ,
      Tendsto (fun n ↦ (P n).real {ω | Y n ω ≤ t}) atTop (𝓝 (cdf μχ t)) := fun t ↦ by
    have h := MeasureTheory.TendstoInDistribution.tendsto_cdf hdist t
    rw [hmap_id] at h
    refine h.congr fun n ↦ ?_
    rw [Measure.cdf_map (P n) (Y n) (hdist.forall_aemeasurable n) t]; rfl
  have hlt_tendsto : Tendsto (fun n ↦ (P n).real {ω | Y n ω < q}) atTop (𝓝 (1 - α)) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hcont : Continuous (cdf μχ) := Measure.continuous_cdf_of_noAtoms μχ
      obtain ⟨r, hrq, har⟩ :=
        ((hcont.continuousAt (x := q)).eventually (lt_mem_nhds (by rwa [hcdf_q]))).exists_lt
      filter_upwards [(hcdf_pt r).eventually (lt_mem_nhds har)] with n hn
      exact hn.trans_le (measureReal_mono fun ω (hω : Y n ω ≤ r) ↦ lt_of_le_of_lt hω hrq)
    · filter_upwards [(hcdf_pt q).eventually (gt_mem_nhds (by rwa [hcdf_q]))] with n hn
      exact lt_of_le_of_lt (measureReal_mono fun ω (hω : Y n ω < q) ↦ le_of_lt hω) hn
  have hge_tendsto : Tendsto (fun n ↦ (P n).real {ω | q ≤ Y n ω}) atTop (𝓝 α) := by
    have hsub : Tendsto (fun n ↦ 1 - (P n).real {ω | Y n ω < q}) atTop (𝓝 α) := by
      simpa [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlt_tendsto
    refine hsub.congr fun n ↦ ?_
    have hmeas : NullMeasurableSet {ω | Y n ω < q} (P n) :=
      nullMeasurableSet_lt (hdist.forall_aemeasurable n) aemeasurable_const
    have hcompl : {ω | q ≤ Y n ω} = {ω | Y n ω < q}ᶜ := by ext ω; simp [not_lt]
    rw [hcompl, probReal_compl_eq_one_sub₀ hmeas]
  refine hge_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hess_pos : 0 < localESS n m Fx σSq := localESS_pos (by omega) (by omega) hFx hσSq
  have hset : {ω | q ≤ Y n ω} =
      {ω | empiricalLocalR (Θ n ω) x ≥ localRLim m α (localESS n m Fx σSq)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, ge_iff_le]
    have hR1 : 0 ≤ empiricalLocalR (Θ n ω) x := (zero_le_one).trans (empiricalLocalR_ge_one _ _)
    have hL1 : 0 ≤ localRLim m α (localESS n m Fx σSq) :=
      (zero_le_one).trans (localRLim_ge_one hm hα hess_pos)
    rw [← sq_le_sq₀ hL1 hR1, localRLim_sq hm hα hess_pos]
    change q ≤ localESS n m Fx σSq * (empiricalLocalR (Θ n ω) x ^ 2 - 1) ↔
      1 + q / localESS n m Fx σSq ≤ empiricalLocalR (Θ n ω) x ^ 2
    exact ⟨fun h ↦ by linarith [(div_le_iff₀' hess_pos).mpr h],
      fun h ↦ (div_le_iff₀' hess_pos).mp (by linarith)⟩
  rw [hset]

end ThresholdAndTypeIError

end Papers.arxiv_2205_06694
