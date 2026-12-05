module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongda Hu, Arthur Charpentier, Mario
   Ghossoub, Alexander Schied, "Multiarmed Bandits Problem Under the Mean-Variance Setting",
   arXiv:2212.09192, https://arxiv.org/abs/2212.09192. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09192.AlgorithmAndRegret
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Multi-Armed Bandits Under the Mean-Variance Setting: Witnesses and Errata

This module establishes intended-domain non-vacuity witnesses for the main results and provides
compiling Lean counterexamples for each mathematical discrepancy in the source paper.

## Main declarations

- Infinite Gaussian bandit model: `gaussianBanditRewards`, `gaussianBanditMeasure`,
  `isSubGaussianWith_of_hasLaw_gaussianReal`, `isIIDBanditRewards_gaussianBandit`,
  `isIndependentArms_gaussianBandit`, `isSubGaussianWith_gaussianBandit`,
  `armMean_gaussianBandit`, `armVar_gaussianBandit`.
- Concrete two-arm independent Gaussian witness (`K = 2`): `witness2Mu`, `witness2Var`,
  `witness2Measure`, `witness2Rewards`, `optArms_witness2`, `witness2_thm1_expected_regret_bound`,
  `witness2_thm1_tendsto_expected_regret_zero`, `witness2_thm2_repaired_high_prob_regret_bound`.
- Concrete three-arm dependent transformed witness (`K = 3`): `witness3Mu`, `witness3Var`,
  `witness3Measure`, `witness3Rewards`, `optArms_witness3`,
  `witness3_lem4_expected_pulls_bound`, `witness3_thm2_repaired_high_prob_regret_bound`.
- Source discrepancy counterexamples: `erratum_phi_remark_discontinuous`,
  `erratum_phiInv_threshold`,
  `erratum_lem11_missing_one_sub_rho`, `erratum_varphi_not_concave`,
  `erratum_thm1_gap_missing_one_sub_rho`, `erratum_thm1_multiple_optimal_arms`,
  `erratum_eq10_dependent_per_pull`, `erratum_thm2_div_theta_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09192

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

section GaussianBandits

/-- Any real random variable following a Gaussian distribution `gaussianReal μ v` is sub-Gaussian
with any parameter `θ ≥ 0` satisfying `(v : ℝ) ≤ θ ^ 2`. -/
theorem isSubGaussianWith_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} {θ : ℝ}
    (hY : HasLaw Y (gaussianReal μ v) P) (hθ : 0 ≤ θ) (hv : (v : ℝ) ≤ θ ^ 2) :
    IsSubGaussianWith Y θ P := by
  have := hY.isProbabilityMeasure
  have hint : ∫ ω', Y ω' ∂P = μ := by
    rw [hY.integral_eq, integral_id_gaussianReal]
  have hsub : HasLaw (fun ω ↦ Y ω - μ) (gaussianReal 0 v) P := by
    simpa only [sub_self] using gaussianReal_sub_const hY μ
  refine ⟨hθ, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [hint]
    exact hsub.integrable_comp (integrable_exp_mul_gaussianReal t)
  · rw [hint, mgf_gaussianReal hsub t]
    refine Real.exp_le_exp.mpr ?_
    rw [zero_mul, zero_add]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg t)) (by norm_num)

/-- Coordinate reward array `X t i ω = ω t i` on the sequence space `ℕ → Fin K → ℝ`. -/
def gaussianBanditRewards (K : ℕ) : ℕ → Fin K → (ℕ → Fin K → ℝ) → ℝ :=
  fun t i ω ↦ ω t i

/-- Unfolding lemma for `gaussianBanditRewards`. -/
theorem gaussianBanditRewards_def (K : ℕ) :
    gaussianBanditRewards K = fun t i ω ↦ ω t i := rfl

/-- Product probability measure on `ℕ → Fin K → ℝ` under which rounds `t : ℕ` and arms `i : Fin K`
are mutually independent with `X t i ~ gaussianReal (μ i) (v i)`. -/
noncomputable def gaussianBanditMeasure {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    Measure (ℕ → Fin K → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i)))

/-- Unfolding lemma for `gaussianBanditMeasure`. -/
theorem gaussianBanditMeasure_def {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    gaussianBanditMeasure μ v =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i))) :=
  rfl

/-- `gaussianBanditMeasure μ v` is a probability measure. -/
instance instIsProbabilityMeasureGaussianBanditMeasure {K : ℕ} (μ : Fin K → ℝ)
    (v : Fin K → ℝ≥0) : IsProbabilityMeasure (gaussianBanditMeasure μ v) := by
  rw [gaussianBanditMeasure_def]
  infer_instance

/-- Each coordinate `gaussianBanditRewards K t i` has law `gaussianReal (μ i) (v i)` under
`gaussianBanditMeasure μ v`. -/
theorem hasLaw_gaussianBanditRewards {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    (t : ℕ) (i : Fin K) :
    HasLaw (gaussianBanditRewards K t i) (gaussianReal (μ i) (v i))
      (gaussianBanditMeasure μ v) := by
  have h1 : HasLaw (fun x : Fin K → ℝ ↦ x i) (gaussianReal (μ i) (v i))
      (Measure.pi (fun j : Fin K ↦ gaussianReal (μ j) (v j))) :=
    (measurePreserving_eval (fun j : Fin K ↦ gaussianReal (μ j) (v j)) i).hasLaw
  have h2 : HasLaw (fun ω : ℕ → Fin K → ℝ ↦ ω t)
      (Measure.pi (fun j : Fin K ↦ gaussianReal (μ j) (v j)))
      (gaussianBanditMeasure μ v) :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ Measure.pi (fun j : Fin K ↦ gaussianReal (μ j) (v j))) t).hasLaw
  exact h1.comp h2

/-- `gaussianBanditRewards K` satisfies `IsIIDBanditRewards` under `gaussianBanditMeasure μ v`. -/
theorem isIIDBanditRewards_gaussianBandit {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    IsIIDBanditRewards (gaussianBanditRewards K) (gaussianBanditMeasure μ v) := by
  refine ⟨fun t i ↦ (measurable_pi_apply i).comp (measurable_pi_apply t), ?_, fun t ↦ ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ (x : Fin K → ℝ) ↦ x) (fun _ ↦ measurable_id)
  · have ht : HasLaw (fun ω : ℕ → Fin K → ℝ ↦ ω t)
        (Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i)))
        (gaussianBanditMeasure μ v) :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i))) t).hasLaw
    have h0 : HasLaw (fun ω : ℕ → Fin K → ℝ ↦ ω 0)
        (Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i)))
        (gaussianBanditMeasure μ v) :=
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i))) 0).hasLaw
    exact ht.identDistrib h0

/-- `gaussianBanditRewards K` satisfies `IsIndependentArms` under `gaussianBanditMeasure μ v`. -/
theorem isIndependentArms_gaussianBandit {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) :
    IsIndependentArms (gaussianBanditRewards K) (gaussianBanditMeasure μ v) := by
  intro t
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ ?_)).mpr ?_
  · exact ((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable
  have ht : (gaussianBanditMeasure μ v).map (fun ω ↦ ω t) =
      Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i)) :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ Measure.pi (fun i : Fin K ↦ gaussianReal (μ i) (v i))) t).map_eq
  change (gaussianBanditMeasure μ v).map (fun ω ↦ ω t) =
    Measure.pi (fun i : Fin K ↦ (gaussianBanditMeasure μ v).map (gaussianBanditRewards K t i))
  rw [ht, show (fun i : Fin K ↦ gaussianReal (μ i) (v i)) =
      (fun i : Fin K ↦ (gaussianBanditMeasure μ v).map (gaussianBanditRewards K t i)) from
    funext fun i ↦ (hasLaw_gaussianBanditRewards μ v t i).map_eq.symm]

/-- Every arm of the Gaussian bandit is sub-Gaussian with parameter `θ` provided `0 ≤ θ` and
`(v i : ℝ) ≤ θ ^ 2`. -/
theorem isSubGaussianWith_gaussianBandit {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hv : ∀ i, (v i : ℝ) ≤ θ ^ 2) (i : Fin K) :
    IsSubGaussianWith (gaussianBanditRewards K 0 i) θ (gaussianBanditMeasure μ v) :=
  isSubGaussianWith_of_hasLaw_gaussianReal (hasLaw_gaussianBanditRewards μ v 0 i) hθ (hv i)

/-- The true arm mean of `gaussianBanditRewards K` under `gaussianBanditMeasure μ v` is `μ i`. -/
@[simp]
theorem armMean_gaussianBandit {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) (i : Fin K) :
    armMean (gaussianBanditRewards K) (gaussianBanditMeasure μ v) i = μ i := by
  rw [armMean_def, (hasLaw_gaussianBanditRewards μ v 0 i).integral_eq, integral_id_gaussianReal]

/-- The true arm variance of `gaussianBanditRewards K` under `gaussianBanditMeasure μ v` is
`(v i : ℝ)`. -/
@[simp]
theorem armVar_gaussianBandit {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) (i : Fin K) :
    armVar (gaussianBanditRewards K) (gaussianBanditMeasure μ v) i = (v i : ℝ) := by
  rw [armVar_def, (hasLaw_gaussianBanditRewards μ v 0 i).variance_eq, variance_id_gaussianReal]

/-- The true mean-variance objective of arm `i` in `gaussianBanditMeasure μ v` equals
`meanVar ρ (μ i) (v i)`. -/
theorem armMeanVar_gaussianBandit {K : ℕ} (μ : Fin K → ℝ) (v : Fin K → ℝ≥0) (ρ : ℝ)
    (i : Fin K) :
    armMeanVar (gaussianBanditRewards K) (gaussianBanditMeasure μ v) ρ i =
      meanVar ρ (μ i) (v i) := by
  rw [armMeanVar_def, armMean_gaussianBandit, armVar_gaussianBandit]

end GaussianBandits

section ConcreteWitness2

/-- True arm means `![0, 1]` for the concrete two-arm independent Gaussian bandit witness. -/
def witness2Mu : Fin 2 → ℝ := ![0, 1]

/-- True arm variances `![4, 1]` for the concrete two-arm independent Gaussian bandit witness. -/
def witness2Var : Fin 2 → ℝ≥0 := ![4, 1]

/-- Probability measure for the concrete two-arm independent Gaussian bandit witness. -/
noncomputable def witness2Measure : Measure (ℕ → Fin 2 → ℝ) :=
  gaussianBanditMeasure witness2Mu witness2Var

/-- Reward process for the concrete two-arm independent Gaussian bandit witness. -/
def witness2Rewards : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → ℝ :=
  gaussianBanditRewards 2

/-- The two-arm Gaussian witness is an i.i.d. bandit reward process. -/
theorem isIIDBanditRewards_witness2 : IsIIDBanditRewards witness2Rewards witness2Measure :=
  isIIDBanditRewards_gaussianBandit witness2Mu witness2Var

/-- The two-arm Gaussian witness has independent arms. -/
theorem isIndependentArms_witness2 : IsIndependentArms witness2Rewards witness2Measure :=
  isIndependentArms_gaussianBandit witness2Mu witness2Var

/-- Every arm of the two-arm Gaussian witness is sub-Gaussian with parameter `θ = 2`. -/
theorem isSubGaussianWith_witness2 (i : Fin 2) :
    IsSubGaussianWith (witness2Rewards 0 i) 2 witness2Measure :=
  isSubGaussianWith_gaussianBandit witness2Mu witness2Var (by norm_num)
    (fun j ↦ by fin_cases j <;> norm_num [witness2Var]) i

/-- At `ρ = 1 / 2`, arm `0` of the two-arm Gaussian witness has mean-variance `2`. -/
theorem armMeanVar_witness2_zero :
    armMeanVar witness2Rewards witness2Measure (1 / 2) 0 = 2 := by
  rw [witness2Rewards, witness2Measure, armMeanVar_gaussianBandit, meanVar_def]
  norm_num [witness2Mu, witness2Var]

/-- At `ρ = 1 / 2`, arm `1` of the two-arm Gaussian witness has mean-variance `0`. -/
theorem armMeanVar_witness2_one :
    armMeanVar witness2Rewards witness2Measure (1 / 2) 1 = 0 := by
  rw [witness2Rewards, witness2Measure, armMeanVar_gaussianBandit, meanVar_def]
  norm_num [witness2Mu, witness2Var]

/-- At `ρ = 1 / 2`, the optimal mean-variance of the two-arm Gaussian witness is `0`. -/
theorem optMeanVar_witness2 :
    optMeanVar witness2Rewards witness2Measure (1 / 2) = 0 := by
  refine le_antisymm ?_ ?_
  · exact (optMeanVar_le _ _ _ 1).trans_eq armMeanVar_witness2_one
  · rw [optMeanVar_eq_inf', Finset.le_inf'_iff]
    intro j _
    fin_cases j <;> dsimp
    · linarith [armMeanVar_witness2_zero]
    · exact armMeanVar_witness2_one.ge

/-- At `ρ = 1 / 2`, the unique optimal arm of the two-arm Gaussian witness is arm `1`. -/
theorem optArms_witness2 : optArms witness2Rewards witness2Measure (1 / 2) = {1} := by
  ext i
  rw [mem_optArms_iff, Set.mem_singleton_iff]
  fin_cases i <;> dsimp
  · constructor
    · intro h
      linarith [h 1, armMeanVar_witness2_zero, armMeanVar_witness2_one]
    · intro h
      simp at h
  · constructor
    · intro _
      rfl
    · intro _ j
      fin_cases j <;> dsimp
      · linarith [armMeanVar_witness2_zero, armMeanVar_witness2_one]
      · exact le_rfl

/-- At `ρ = 1 / 2`, the suboptimal arm set of the two-arm Gaussian witness is `{0}`. -/
theorem suboptArms_witness2 : suboptArms witness2Rewards witness2Measure (1 / 2) = {0} := by
  ext i
  rw [mem_suboptArms_iff, optArms_witness2, Set.mem_singleton_iff, Finset.mem_singleton]
  fin_cases i <;> decide

/-- Arm `0` belongs to `suboptArms` of the two-arm Gaussian witness at `ρ = 1 / 2`. -/
theorem zero_mem_suboptArms_witness2 :
    (0 : Fin 2) ∈ suboptArms witness2Rewards witness2Measure (1 / 2) := by
  rw [suboptArms_witness2, Finset.mem_singleton]

/-- At `ρ = 1 / 2`, arm `0` of the two-arm Gaussian witness has positive gap `2`. -/
theorem armGap_witness2_zero :
    armGap witness2Rewards witness2Measure (1 / 2) 0 = 2 ∧
      0 < armGap witness2Rewards witness2Measure (1 / 2) 0 := by
  have h : armGap witness2Rewards witness2Measure (1 / 2) 0 = 2 := by
    rw [armGap_def, armMeanVar_witness2_zero, optMeanVar_witness2, sub_zero]
  exact ⟨h, by linarith⟩

/-- The maximum absolute mean difference for arm `0` of the two-arm Gaussian witness is `1`. -/
theorem maxMeanDiff_witness2_zero :
    maxMeanDiff witness2Rewards witness2Measure 0 = 1 := by
  refine le_antisymm ((maxMeanDiff_le_iff _ _ _).mpr fun h ↦ ?_) ?_
  · rw [witness2Rewards, witness2Measure, armMean_gaussianBandit, armMean_gaussianBandit]
    fin_cases h <;> norm_num [witness2Mu]
  · refine le_trans ?_ (abs_armMean_sub_le_maxMeanDiff witness2Rewards witness2Measure 0 1)
    rw [witness2Rewards, witness2Measure, armMean_gaussianBandit, armMean_gaussianBandit]
    norm_num [witness2Mu]

/-- All optimal arms of the two-arm Gaussian witness share the same true mean. -/
theorem witness2_hOptMean :
    ∀ i ∈ optArms witness2Rewards witness2Measure (1 / 2),
      ∀ j ∈ optArms witness2Rewards witness2Measure (1 / 2),
        armMean witness2Rewards witness2Measure i = armMean witness2Rewards witness2Measure j := by
  intro i hi j hj
  rw [optArms_witness2, Set.mem_singleton_iff] at hi hj
  rw [hi, hj]

/-- Expected regret upper bound instantiated on the concrete two-arm Gaussian witness. -/
theorem witness2_thm1_expected_regret_bound {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, learningRegret (ralcbPolicy 2 (1 / 2) 2) witness2Rewards witness2Measure
        (1 / 2) n ω ∂witness2Measure ≤
      (8 * Real.log (n : ℝ) / phiInv (1 / 2) 2 1 + 5) * 4 / (n : ℝ) + 25 / (n : ℝ) := by
  have h := thm1_expected_regret_bound isIIDBanditRewards_witness2 isIndependentArms_witness2
    isSubGaussianWith_witness2 (by norm_num : (0 : ℝ) < 2)
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hn witness2_hOptMean
  rw [suboptArms_witness2, Finset.sum_singleton, armGap_witness2_zero.1, maxMeanDiff_witness2_zero]
    at h
  have hsum : ∑ i : Fin 2, armVar witness2Rewards witness2Measure i = 5 := by
    rw [Fin.sum_univ_two, witness2Rewards, witness2Measure, armVar_gaussianBandit,
      armVar_gaussianBandit]
    norm_num [witness2Var]
  rw [hsum] at h
  have hnum : (8 * Real.log (n : ℝ) / phiInv (1 / 2) 2 (2 / 2) + 5) * (2 + 2 * 1 ^ 2) / (n : ℝ) +
      5 / (n : ℝ) * 5 =
      (8 * Real.log (n : ℝ) / phiInv (1 / 2) 2 1 + 5) * 4 / (n : ℝ) + 25 / (n : ℝ) := by
    norm_num; ring
  linarith

/-- Consistency instantiated on the concrete two-arm Gaussian witness: expected regret converges
to `0` as `n → ∞`. -/
theorem witness2_thm1_tendsto_expected_regret_zero :
    Filter.Tendsto
      (fun n ↦ ∫ ω, learningRegret (ralcbPolicy 2 (1 / 2) 2) witness2Rewards witness2Measure
        (1 / 2) n ω ∂witness2Measure)
      Filter.atTop (nhds 0) :=
  thm1_tendsto_expected_regret_zero isIIDBanditRewards_witness2 isIndependentArms_witness2
    isSubGaussianWith_witness2 (by norm_num : (0 : ℝ) < 2)
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) witness2_hOptMean

/-- High-probability regret bound instantiated on the concrete two-arm Gaussian witness. -/
theorem witness2_thm2_repaired_high_prob_regret_bound {n t₀ : ℕ} (hn : 2 ≤ n) (ht₀ : 1 ≤ t₀) :
    1 - 8 / (n : ℝ) ^ 3 - 8 / (t₀ : ℝ) ≤
      witness2Measure.real
        {ω | learningRegret (ralcbPolicy 2 (1 / 2) 2) witness2Rewards witness2Measure
            (1 / 2) n ω ≤
          (8 * Real.log (n : ℝ) / phiInv (1 / 2) 2 1 + (t₀ : ℝ) + 1) * 4 / (n : ℝ) +
            phiConcaveBound (1 / 2) 2 (16 * Real.log (n : ℝ) / (n : ℝ)) +
            512 * Real.log (n : ℝ) / (n : ℝ)} := by
  have h := thm2_repaired_high_prob_regret_bound isIIDBanditRewards_witness2
    isSubGaussianWith_witness2 (by norm_num : (0 : ℝ) < 2)
    (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hn hn ht₀ witness2_hOptMean
  rw [suboptArms_witness2, Finset.card_singleton, Finset.sum_singleton, armGap_witness2_zero.1,
    maxMeanDiff_witness2_zero] at h
  have hlhs : 1 - 4 * ((2 : ℕ) : ℝ) / (n : ℝ) ^ 3 - 8 * ((1 : ℕ) : ℝ) / (t₀ : ℝ) =
      1 - 8 / (n : ℝ) ^ 3 - 8 / (t₀ : ℝ) := by norm_num
  have hrhs : (8 * Real.log (n : ℝ) / phiInv (1 / 2) 2 (2 / 2) + (t₀ : ℝ) + 1) *
        (2 + 2 * 1 ^ 2) / (n : ℝ) +
      phiConcaveBound (1 / 2) 2 (8 * ((2 : ℕ) : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
      64 * ((2 : ℕ) : ℝ) * 2 ^ 2 * Real.log (n : ℝ) / (n : ℝ) =
      (8 * Real.log (n : ℝ) / phiInv (1 / 2) 2 1 + (t₀ : ℝ) + 1) * 4 / (n : ℝ) +
        phiConcaveBound (1 / 2) 2 (16 * Real.log (n : ℝ) / (n : ℝ)) +
        512 * Real.log (n : ℝ) / (n : ℝ) := by
    norm_num
  rwa [hlhs, hrhs] at h

end ConcreteWitness2

section ConcreteWitness3

/-- True base arm means `![0, 1, 2]` for the concrete three-arm dependent witness. -/
def witness3Mu : Fin 3 → ℝ := ![0, 1, 2]

/-- True base arm variances `![1, 1, 1]` for the concrete three-arm dependent witness. -/
def witness3Var : Fin 3 → ℝ≥0 := ![1, 1, 1]

/-- Probability measure for the concrete three-arm dependent witness. -/
noncomputable def witness3Measure : Measure (ℕ → Fin 3 → ℝ) :=
  gaussianBanditMeasure witness3Mu witness3Var

/-- Base three-arm independent Gaussian reward array. -/
def witness3BaseRewards : ℕ → Fin 3 → (ℕ → Fin 3 → ℝ) → ℝ :=
  gaussianBanditRewards 3

/-- Pairwise-averaged dependent three-arm bandit obtained via `examplePairMatrix`. -/
noncomputable def witness3Rewards : ℕ → Fin 3 → (ℕ → Fin 3 → ℝ) → ℝ :=
  transformedBanditRewards examplePairMatrix witness3BaseRewards

/-- True means `![1 / 2, 1, 3 / 2]` of the transformed dependent arms. -/
noncomputable def witness3TransMu : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]

/-- The transformed dependent three-arm bandit satisfies `IsIIDBanditRewards`. -/
theorem isIIDBanditRewards_witness3 : IsIIDBanditRewards witness3Rewards witness3Measure :=
  isIIDBanditRewards_examplePairMatrix (isIIDBanditRewards_gaussianBandit witness3Mu witness3Var)

/-- Every arm of the transformed dependent three-arm bandit is sub-Gaussian with parameter `1`. -/
theorem isSubGaussianWith_witness3 (j : Fin 3) :
    IsSubGaussianWith (witness3Rewards 0 j) 1 witness3Measure :=
  isSubGaussianWith_examplePairMatrix
    (isIIDBanditRewards_gaussianBandit witness3Mu witness3Var)
    (fun i ↦ isSubGaussianWith_gaussianBandit witness3Mu witness3Var (by norm_num)
      (fun k ↦ by fin_cases k <;> norm_num [witness3Var]) i)
    0 j

private lemma hasLaw_half_sum_witness3 {a b : Fin 3} (hab : a ≠ b) :
    HasLaw (fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 a ω +
        (1 / 2 : ℝ) * witness3BaseRewards 0 b ω)
      (gaussianReal ((witness3Mu a + witness3Mu b) / 2) (1 / 2)) witness3Measure := by
  have hind : IndepFun (witness3BaseRewards 0 a) (witness3BaseRewards 0 b) witness3Measure :=
    (isIndependentArms_gaussianBandit witness3Mu witness3Var 0).indepFun hab
  have ha : HasLaw (fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 a ω)
      (gaussianReal ((1 / 2 : ℝ) * witness3Mu a)
        (.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * witness3Var a)) witness3Measure :=
    gaussianReal_const_mul (hasLaw_gaussianBanditRewards witness3Mu witness3Var 0 a) (1 / 2)
  have hb : HasLaw (fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 b ω)
      (gaussianReal ((1 / 2 : ℝ) * witness3Mu b)
        (.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * witness3Var b)) witness3Measure :=
    gaussianReal_const_mul (hasLaw_gaussianBanditRewards witness3Mu witness3Var 0 b) (1 / 2)
  have hind' : IndepFun (fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 a ω)
      (fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 b ω) witness3Measure :=
    hind.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind' ha hb
  have hv_eq : .mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * witness3Var a +
      .mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * witness3Var b = (1 / 2 : ℝ≥0) := by
    ext
    have hva : (witness3Var a : ℝ) = 1 := by fin_cases a <;> norm_num [witness3Var]
    have hvb : (witness3Var b : ℝ) = 1 := by fin_cases b <;> norm_num [witness3Var]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk, hva, hvb]
    norm_num
  have hm_eq : (1 / 2 : ℝ) * witness3Mu a + (1 / 2 : ℝ) * witness3Mu b =
      (witness3Mu a + witness3Mu b) / 2 := by ring
  refine ⟨(ha.aemeasurable.add hb.aemeasurable), ?_⟩
  change witness3Measure.map
    ((fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 a ω) +
     (fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 b ω)) = _
  rw [hsum, hv_eq, hm_eq]

/-- Marginal Gaussian law of each transformed arm `witness3Rewards 0 j` under `witness3Measure`. -/
theorem hasLaw_witness3 (j : Fin 3) :
    HasLaw (witness3Rewards 0 j) (gaussianReal (witness3TransMu j) (1 / 2)) witness3Measure := by
  fin_cases j <;> dsimp
  · have hfn : witness3Rewards 0 0 =
        fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 0 ω +
          (1 / 2 : ℝ) * witness3BaseRewards 0 1 ω := by
      ext ω
      rw [witness3Rewards, transformedBanditRewards_apply, Fin.sum_univ_three,
        examplePairMatrix_def]
      simp
    rw [hfn]
    simpa [witness3TransMu, witness3Mu] using hasLaw_half_sum_witness3 (a := 0) (b := 1) (by decide)
  · have hfn : witness3Rewards 0 1 =
        fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 0 ω +
          (1 / 2 : ℝ) * witness3BaseRewards 0 2 ω := by
      ext ω
      rw [witness3Rewards, transformedBanditRewards_apply, Fin.sum_univ_three,
        examplePairMatrix_def]
      simp
    rw [hfn]
    simpa [witness3TransMu, witness3Mu] using hasLaw_half_sum_witness3 (a := 0) (b := 2) (by decide)
  · have hfn : witness3Rewards 0 2 =
        fun ω ↦ (1 / 2 : ℝ) * witness3BaseRewards 0 1 ω +
          (1 / 2 : ℝ) * witness3BaseRewards 0 2 ω := by
      ext ω
      rw [witness3Rewards, transformedBanditRewards_apply, Fin.sum_univ_three,
        examplePairMatrix_def]
      simp
    rw [hfn]
    have hm : (witness3Mu 1 + witness3Mu 2) / 2 = witness3TransMu 2 := by
      norm_num [witness3Mu, witness3TransMu]
    simpa [hm] using hasLaw_half_sum_witness3 (a := 1) (b := 2) (by decide)

/-- True arm mean of the transformed dependent bandit arm `j`. -/
@[simp]
theorem armMean_witness3 (j : Fin 3) :
    armMean witness3Rewards witness3Measure j = witness3TransMu j := by
  rw [armMean_def, (hasLaw_witness3 j).integral_eq, integral_id_gaussianReal]

/-- True arm variance of the transformed dependent bandit arm `j` is `1 / 2`. -/
@[simp]
theorem armVar_witness3 (j : Fin 3) :
    armVar witness3Rewards witness3Measure j = 1 / 2 := by
  rw [armVar_def, (hasLaw_witness3 j).variance_eq, variance_id_gaussianReal]
  norm_num

/-- At `ρ = 1 / 2`, the transformed dependent three-arm bandit has unique optimal arm `2`. -/
theorem optArms_witness3 : optArms witness3Rewards witness3Measure (1 / 2) = {2} := by
  ext j
  rw [mem_optArms_iff, Set.mem_singleton_iff]
  have hmv : ∀ k : Fin 3, armMeanVar witness3Rewards witness3Measure (1 / 2) k =
      (1 / 2 : ℝ) * (1 / 2) - (1 / 2) * witness3TransMu k := fun k ↦ by
    rw [armMeanVar_def, meanVar_def, armMean_witness3, armVar_witness3]; ring
  fin_cases j <;> dsimp
  · constructor
    · intro h
      have h2 := h 2
      rw [hmv 0, hmv 2] at h2
      norm_num [witness3TransMu] at h2
    · intro h; simp at h
  · constructor
    · intro h
      have h2 := h 2
      rw [hmv 1, hmv 2] at h2
      norm_num [witness3TransMu] at h2
    · intro h; simp at h
  · constructor
    · intro _; rfl
    · intro _ k
      rw [hmv 2, hmv k]
      fin_cases k <;> dsimp <;> norm_num [witness3TransMu]

/-- All optimal arms of the transformed dependent three-arm bandit share the same true mean. -/
theorem witness3_hOptMean :
    ∀ i ∈ optArms witness3Rewards witness3Measure (1 / 2),
      ∀ j ∈ optArms witness3Rewards witness3Measure (1 / 2),
        armMean witness3Rewards witness3Measure i = armMean witness3Rewards witness3Measure j := by
  intro i hi j hj
  rw [optArms_witness3, Set.mem_singleton_iff] at hi hj
  rw [hi, hj]

/-- Expected suboptimal-pull bound instantiated on arm `0` of the dependent transformed three-arm
bandit. -/
theorem witness3_lem4_expected_pulls_bound {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, (pullCount (ralcbPolicy 3 (1 / 2) 1) witness3Rewards 0 n ω : ℝ) ∂witness3Measure ≤
      8 * Real.log (n : ℝ) /
          phiInv (1 / 2) 1 (armGap witness3Rewards witness3Measure (1 / 2) 0 / 2) +
        5 :=
  lem4_expected_pulls_bound isIIDBanditRewards_witness3 isSubGaussianWith_witness3
    (by norm_num : (0 : ℝ) < 1) (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hn
    (by rw [optArms_witness3, Set.mem_singleton_iff]; decide)

/-- High-probability finite-time regret bound instantiated on the dependent transformed three-arm
bandit (without requiring `IsIndependentArms`). -/
theorem witness3_thm2_repaired_high_prob_regret_bound {n t₀ : ℕ} (hn : 3 ≤ n) (ht₀ : 1 ≤ t₀) :
    1 - 4 * (3 : ℝ) / (n : ℝ) ^ 3 -
        8 * ((suboptArms witness3Rewards witness3Measure (1 / 2)).card : ℝ) / (t₀ : ℝ) ≤
      witness3Measure.real
        {ω | learningRegret (ralcbPolicy 3 (1 / 2) 1) witness3Rewards witness3Measure
            (1 / 2) n ω ≤
          (∑ i ∈ suboptArms witness3Rewards witness3Measure (1 / 2),
            (8 * Real.log (n : ℝ) /
              phiInv (1 / 2) 1 (armGap witness3Rewards witness3Measure (1 / 2) i / 2) +
                (t₀ : ℝ) + 1) *
              (armGap witness3Rewards witness3Measure (1 / 2) i +
                2 * maxMeanDiff witness3Rewards witness3Measure i ^ 2)) / (n : ℝ) +
            phiConcaveBound (1 / 2) 1 (8 * (3 : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
            64 * (3 : ℝ) * 1 ^ 2 * Real.log (n : ℝ) / (n : ℝ)} :=
  thm2_repaired_high_prob_regret_bound isIIDBanditRewards_witness3 isSubGaussianWith_witness3
    (by norm_num : (0 : ℝ) < 1) (by constructor <;> norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (by omega : 2 ≤ n) hn ht₀ witness3_hOptMean

end ConcreteWitness3

section ErrataCounterexamples

/-- Second-branch exploration formula printed in the paper's remark, which drops `(1 - ρ) * θ^2 * x`
(reducing the coefficient from `33` to `32`). -/
noncomputable def phiPaperRemark (ρ θ x : ℝ) : ℝ :=
  32 * (1 - ρ) * θ ^ 2 * x + ρ * θ * Real.sqrt x

/-- The remark's second-branch formula strictly underestimates `phi` at `ρ = 0, θ = 1, x = 1`
(`32 < 33`), making the remark's piecewise expression discontinuous at `x = 1 / 2`. -/
theorem erratum_phi_remark_discontinuous :
    phiPaperRemark 0 1 1 = 32 ∧ phi 0 1 1 = 33 ∧ phiPaperRemark 0 1 1 < phi 0 1 1 := by
  have h1 : phiPaperRemark 0 1 1 = 32 := by norm_num [phiPaperRemark]
  have h2 : phi 0 1 1 = 33 := by
    rw [phi_eq_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- Piecewise inverse formula printed in the paper, using the erroneous threshold `17 / 2` and
dividing by `(1 - ρ)` without guarding `ρ = 1`. -/
noncomputable def phiInvPaper (ρ θ y : ℝ) : ℝ :=
  if y < (17 / 2) * (1 - ρ) * θ ^ 2 + (Real.sqrt 2 / 2) * ρ * θ then
    let A := (1 - ρ) * θ ^ 2
    let B₁ := 16 * Real.sqrt 2 * A + ρ * θ
    ((-B₁ + Real.sqrt (B₁ ^ 2 + 4 * A * y)) / (2 * A)) ^ 2
  else
    let A := (1 - ρ) * θ ^ 2
    let B := ρ * θ
    ((-B + Real.sqrt (B ^ 2 + 132 * A * y)) / (66 * A)) ^ 2

/-- The paper's printed inverse fails `phi ρ θ (phiInvPaper ρ θ y) = y` at `ρ = 0, θ = 1, y = 10`
and collapses to `0` at `ρ = 1, θ = 1, y = 1`. -/
theorem erratum_phiInv_threshold :
    10 < phi 0 1 (phiInvPaper 0 1 10) ∧ phi 0 1 (phiInvPaper 0 1 10) ≠ 10 ∧
      phiInvPaper 1 1 1 = 0 ∧ phi 1 1 (phiInvPaper 1 1 1) ≠ 1 := by
  have hval10 : phiInvPaper 0 1 10 = 10 / 33 := by
    have hge : ¬ ((10 : ℝ) < (17 / 2) * (1 - 0) * 1 ^ 2 + (Real.sqrt 2 / 2) * 0 * 1) := by
      norm_num
    rw [phiInvPaper]
    split_ifs with hlt
    · exact absurd hlt hge
    dsimp only
    norm_num
    rw [show (1320 : ℝ) = 66 ^ 2 * (10 / 33) by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    have hsq : (Real.sqrt (10 / 33)) ^ 2 = 10 / 33 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hphi10 : phi 0 1 (phiInvPaper 0 1 10) = 32 * Real.sqrt (5 / 33) + 10 / 33 := by
    rw [hval10, phi_eq_of_lt_half (by norm_num) (by norm_num)]
    norm_num
  have hsqrt_gt : 10 / 33 < Real.sqrt (5 / 33) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hgt10 : 10 < phi 0 1 (phiInvPaper 0 1 10) := by
    rw [hphi10]
    linarith
  have hrho1 : phiInvPaper 1 1 1 = 0 := by
    rw [phiInvPaper]
    split_ifs <;> norm_num
  refine ⟨hgt10, ne_of_gt hgt10, hrho1, ?_⟩
  rw [hrho1, phi_zero]
  norm_num

/-- Exploration formula printed in the paper's proof section, omitting `(1 - ρ)` on the first two
terms and dividing by `1 - ρ` on the third. -/
noncomputable def phiPaperProof (ρ θ x : ℝ) : ℝ :=
  32 * θ ^ 2 * max (Real.sqrt (x / 2)) x + θ ^ 2 * x + ρ * θ * Real.sqrt x / (1 - ρ)

/-- The proof-section formula strictly disagrees with `phi` at `ρ = 1 / 2, θ = 1, x = 1` (`17 ≠ 34`)
and fails at `ρ = 1, θ = 1, x = 1` (`1 ≠ 33`). -/
theorem erratum_lem11_missing_one_sub_rho :
    phi (1 / 2) 1 1 = 17 ∧ phiPaperProof (1 / 2) 1 1 = 34 ∧
      phi (1 / 2) 1 1 ≠ phiPaperProof (1 / 2) 1 1 ∧
      phi 1 1 1 ≠ phiPaperProof 1 1 1 := by
  have h1 : phi (1 / 2) 1 1 = 17 := by
    rw [phi_eq_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    norm_num
  have h2 : phiPaperProof (1 / 2) 1 1 = 34 := by
    rw [phiPaperProof]
    have hmax : max (Real.sqrt (1 / 2 : ℝ)) 1 = 1 :=
      max_eq_right (Real.sqrt_le_one.mpr (by norm_num))
    rw [hmax]
    norm_num
  have h3 : phi 1 1 1 = 1 := by simp [phi_one]
  have h4 : phiPaperProof 1 1 1 = 33 := by
    rw [phiPaperProof]
    have hmax : max (Real.sqrt (1 / 2 : ℝ)) 1 = 1 :=
      max_eq_right (Real.sqrt_le_one.mpr (by norm_num))
    rw [hmax]
    norm_num
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- `phi 0 1` is not concave: it violates midpoint concavity at `x₁ = 1 / 100` and `x₂ = 10`. -/
theorem erratum_varphi_not_concave :
    phi 0 1 ((1 / 100 + 10) / 2) < (phi 0 1 (1 / 100) + phi 0 1 10) / 2 := by
  have hmid : phi 0 1 ((1 / 100 + 10) / 2) = 33033 / 200 := by
    rw [phi_eq_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ (1 / 100 + 10) / 2)]
    norm_num
  have h10 : phi 0 1 10 = 330 := by
    rw [phi_eq_of_half_le (by norm_num : (1 / 2 : ℝ) ≤ 10)]
    norm_num
  have h01 : 2 < phi 0 1 (1 / 100) := by
    rw [phi_eq_of_lt_half (by norm_num) (by norm_num)]
    have hsqrt : (1 / 15 : ℝ) < Real.sqrt ((1 / 100) / 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  linarith

/-- On a two-arm independent Gaussian bandit with `μ = ![0, 100]`, `v = ![1, 1]`, `ρ = 0`, `θ = 1`,
and `n = 2`, both arms are optimal (`suboptArms = ∅`), yet the RALCB expected regret is `2499.5`,
strictly exceeding the paper's unguarded upper bound `5`. -/
theorem erratum_thm1_multiple_optimal_arms :
    let X : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → ℝ := gaussianBanditRewards 2
    let P : Measure (ℕ → Fin 2 → ℝ) := gaussianBanditMeasure ![0, 100] ![1, 1]
    IsIIDBanditRewards X P ∧ IsIndependentArms X P ∧
      (∀ j, IsSubGaussianWith (X 0 j) 1 P) ∧
      optArms X P 0 = Set.univ ∧ suboptArms X P 0 = ∅ ∧
      ∫ ω, learningRegret (ralcbPolicy 2 0 1) X P 0 2 ω ∂P = 4999 / 2 ∧
      (5 : ℝ) < ∫ ω, learningRegret (ralcbPolicy 2 0 1) X P 0 2 ω ∂P := by
  intro X P
  have hIID := isIIDBanditRewards_gaussianBandit (![0, 100] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ≥0)
  have hIndep := isIndependentArms_gaussianBandit (![0, 100] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ≥0)
  have hsg : ∀ j, IsSubGaussianWith (X 0 j) 1 P :=
    isSubGaussianWith_gaussianBandit _ _ (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num)
  have hvar : ∀ j : Fin 2, armVar X P j = 1 := fun j ↦ by
    change armVar (gaussianBanditRewards 2) (gaussianBanditMeasure _ _) j = 1
    rw [armVar_gaussianBandit]
    fin_cases j <;> norm_num
  have hopt : optArms X P 0 = Set.univ := by
    ext i
    simp [mem_optArms_iff, armMeanVar_def, meanVar_zero, hvar]
  have hsub : suboptArms X P 0 = ∅ := by
    ext i
    simp [mem_suboptArms_iff, hopt]
  have hoptMV : optMeanVar X P 0 = 1 := by
    rw [← (mem_optArms_iff_eq_optMeanVar X P 0 0).mp (by simp [hopt]), armMeanVar_def,
      meanVar_zero, hvar 0]
  have hreg : ∀ ω, learningRegret (ralcbPolicy 2 0 1) X P 0 2 ω =
      (X 0 0 ω - X 0 1 ω) ^ 2 / 4 - 1 := fun ω ↦ by
    have ha0 : armSeq (ralcbPolicy 2 0 1) X 0 ω = 0 :=
      armSeq_ralcbPolicy_lt 0 1 X (by norm_num : 0 < 2) ω
    have ha1 : armSeq (ralcbPolicy 2 0 1) X 1 ω = 1 :=
      armSeq_ralcbPolicy_lt 0 1 X (by norm_num : 1 < 2) ω
    have hp0 : pullCount (ralcbPolicy 2 0 1) X 0 0 ω = 0 := pullCount_zero _ _ _ _
    have hp1 : pullCount (ralcbPolicy 2 0 1) X 1 1 ω = 0 := by
      rw [pullCount_add_one, pullCount_zero, zero_add, ha0]
      decide
    have ho0 : obsReward (ralcbPolicy 2 0 1) X 0 ω = X 0 0 ω := by
      rw [obsReward_eq, ha0, hp0]
    have ho1 : obsReward (ralcbPolicy 2 0 1) X 1 ω = X 0 1 ω := by
      rw [obsReward_eq, ha1, hp1]
    have hmean : policyMean (ralcbPolicy 2 0 1) X 2 ω = (X 0 0 ω + X 0 1 ω) / 2 := by
      rw [policyMean_eq_sampleMean, sampleMean_def, Finset.sum_range_succ, Finset.sum_range_one,
        ho0, ho1]
      norm_num
    have hvar_pol : policyVar (ralcbPolicy 2 0 1) X 2 ω = (X 0 0 ω - X 0 1 ω) ^ 2 / 4 := by
      rw [policyVar_eq_sampleVar, sampleVar_def, Finset.sum_range_succ, Finset.sum_range_one,
        ho0, ho1, ← policyMean_eq_sampleMean, hmean]
      norm_num; ring
    rw [learningRegret_def, policyMeanVar_eq_sampleMeanVar, sampleMeanVar_def, meanVar_zero,
      ← policyVar_eq_sampleVar, hvar_pol, hoptMV]
  have hZ : HasLaw (fun ω ↦ X 0 0 ω - X 0 1 ω) (gaussianReal (-100) 2) P := by
    have h0 := hasLaw_gaussianBanditRewards (![0, 100] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ≥0) 0 0
    have h1 := hasLaw_gaussianBanditRewards (![0, 100] : Fin 2 → ℝ) (![1, 1] : Fin 2 → ℝ≥0) 0 1
    have h1n : HasLaw (-X 0 1) (gaussianReal (-100) 1) P := gaussianReal_neg h1
    have hind : IndepFun (X 0 0) (-X 0 1) P :=
      ((hIndep 0).indepFun (by decide : (0 : Fin 2) ≠ 1)).neg_right
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind h0 h1n
    have hZ_eq : (fun ω ↦ X 0 0 ω - X 0 1 ω) = X 0 0 + (-X 0 1) := by
      ext ω; simp [sub_eq_add_neg]
    rw [hZ_eq]
    refine ⟨h0.aemeasurable.add h1n.aemeasurable, ?_⟩
    rw [hadd]
    congr 1
    · norm_num [Matrix.cons_val_zero]
    · simp; norm_num
  have hZ_sq : ∫ ω, (X 0 0 ω - X 0 1 ω) ^ 2 ∂P = 10002 := by
    have hmem : MemLp (fun ω ↦ X 0 0 ω - X 0 1 ω) 2 P :=
      hZ.memLp (memLp_id_gaussianReal 2)
    have hveq := variance_eq_sub hmem
    rw [hZ.variance_eq, variance_id_gaussianReal, hZ.integral_eq, integral_id_gaussianReal] at hveq
    change (2 : ℝ) = (∫ ω, (X 0 0 ω - X 0 1 ω) ^ 2 ∂P) - (-100) ^ 2 at hveq
    linarith
  have hint_eq : ∫ ω, learningRegret (ralcbPolicy 2 0 1) X P 0 2 ω ∂P = 4999 / 2 := by
    simp_rw [hreg]
    have hZ2_int : Integrable (fun ω ↦ (X 0 0 ω - X 0 1 ω) ^ 2 / 4) P :=
      ((hZ.memLp (memLp_id_gaussianReal 2)).integrable_sq).div_const 4
    rw [integral_sub hZ2_int (integrable_const 1), integral_div, hZ_sq, integral_const,
      smul_eq_mul, probReal_univ, one_mul]
    norm_num
  exact ⟨hIID, hIndep, hsg, hopt, hsub, hint_eq, by linarith⟩

/-- When the `(1 - ρ)` factor is omitted from the gap definition `Δ_i` (as printed in Theorem 1's
statement), a genuinely suboptimal non-degenerate Gaussian arm can receive a negative gap value
with negative `(Δ_i + 2 Γ_{i,max}^2)`. -/
theorem erratum_thm1_gap_missing_one_sub_rho :
    let X : ℕ → Fin 2 → (ℕ → Fin 2 → ℝ) → ℝ := gaussianBanditRewards 2
    let P : Measure (ℕ → Fin 2 → ℝ) := gaussianBanditMeasure ![2, 0] ![11, 1]
    let ρ : ℝ := 9 / 10
    let printedGap : ℝ := (armVar X P 1 - armVar X P 0) - ρ * (armMean X P 1 - armMean X P 0)
    IsIIDBanditRewards X P ∧ IsIndependentArms X P ∧
      (∀ j, IsSubGaussianWith (X 0 j) 4 P) ∧
      optArms X P ρ = {0} ∧ armGap X P ρ 1 = 4 / 5 ∧
      printedGap = -41 / 5 ∧ printedGap ≠ armGap X P ρ 1 ∧
      printedGap + 2 * maxMeanDiff X P 1 ^ 2 < 0 := by
  intro X P ρ printedGap
  have hIID := isIIDBanditRewards_gaussianBandit (![2, 0] : Fin 2 → ℝ) (![11, 1] : Fin 2 → ℝ≥0)
  have hIndep := isIndependentArms_gaussianBandit (![2, 0] : Fin 2 → ℝ) (![11, 1] : Fin 2 → ℝ≥0)
  have hsg : ∀ j, IsSubGaussianWith (X 0 j) 4 P :=
    isSubGaussianWith_gaussianBandit _ _ (by norm_num)
      (fun j ↦ by fin_cases j <;> norm_num)
  have hm0 : armMean X P 0 = 2 := by
    change armMean (gaussianBanditRewards 2) (gaussianBanditMeasure _ _) 0 = 2
    rw [armMean_gaussianBandit]; norm_num
  have hm1 : armMean X P 1 = 0 := by
    change armMean (gaussianBanditRewards 2) (gaussianBanditMeasure _ _) 1 = 0
    rw [armMean_gaussianBandit]; norm_num
  have hv0 : armVar X P 0 = 11 := by
    change armVar (gaussianBanditRewards 2) (gaussianBanditMeasure _ _) 0 = 11
    rw [armVar_gaussianBandit]; norm_num
  have hv1 : armVar X P 1 = 1 := by
    change armVar (gaussianBanditRewards 2) (gaussianBanditMeasure _ _) 1 = 1
    rw [armVar_gaussianBandit]; norm_num
  have hmv0 : armMeanVar X P ρ 0 = -7 / 10 := by
    rw [armMeanVar_def, meanVar_def, hm0, hv0]; norm_num [ρ]
  have hmv1 : armMeanVar X P ρ 1 = 1 / 10 := by
    rw [armMeanVar_def, meanVar_def, hm1, hv1]; norm_num [ρ]
  have hopt : optArms X P ρ = {0} := by
    ext i; rw [mem_optArms_iff, Set.mem_singleton_iff]
    fin_cases i <;> dsimp
    · exact ⟨fun _ ↦ rfl, fun _ j ↦ by
        fin_cases j <;> dsimp <;> linarith [hmv0, hmv1]⟩
    · exact ⟨fun h ↦ by linarith [h 0, hmv0, hmv1], fun h ↦ by simp at h⟩
  have hoptMV : optMeanVar X P ρ = -7 / 10 := by
    rw [← (mem_optArms_iff_eq_optMeanVar X P ρ 0).mp (by simp [hopt]), hmv0]
  have hgap : armGap X P ρ 1 = 4 / 5 := by
    rw [armGap_def, hmv1, hoptMV]; norm_num
  have hmax : maxMeanDiff X P 1 = 2 := by
    refine le_antisymm ((maxMeanDiff_le_iff _ _ _).mpr fun h ↦ ?_) ?_
    · fin_cases h <;> simp [hm0, hm1]
    · refine le_trans ?_ (abs_armMean_sub_le_maxMeanDiff X P 1 0)
      simp [hm0, hm1]
  have hpg : printedGap = -41 / 5 := by
    dsimp [printedGap]; rw [hv0, hv1, hm0, hm1]; norm_num [ρ]
  refine ⟨hIID, hIndep, hsg, hopt, hgap, hpg, by linarith, ?_⟩
  rw [hpg, hmax]; norm_num

/-- Fair Bernoulli probability measure on `Bool` assigning probability `1 / 2` to each outcome. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

/-- `fairBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  rw [fairBoolMeasure]
  infer_instance

/-- Infinite i.i.d. fair coin-flip probability measure on `ℕ → Bool`. -/
noncomputable def rademacherPairMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)

/-- `rademacherPairMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRademacherPairMeasure :
    IsProbabilityMeasure rademacherPairMeasure := by
  rw [rademacherPairMeasure]
  infer_instance

/-- Dependent two-arm i.i.d. Rademacher-pair reward process: arm `0` yields `±c` and arm `1` yields
`X t 0 ω - ε`. -/
def rademacherPairRewards (c ε : ℝ) : ℕ → Fin 2 → (ℕ → Bool) → ℝ :=
  fun t i ω ↦
    let x0 := if ω t then c else -c
    if i = 0 then x0 else x0 - ε

/-- Causal two-arm policy that pulls arm `0` at round `0`, and at round `1` pulls arm `1` if the
first reward was negative and arm `0` otherwise. -/
noncomputable def rademacherDecisionPolicy : CausalPolicy 2 where
  choose t h :=
    if ht : t = 1 then
      if (h ⟨0, by omega⟩).2 < 0 then 1 else 0
    else 0
  measurable_choose t := by
    by_cases ht : t = 1
    · subst ht
      simp only [↓reduceDIte]
      exact Measurable.ite
        (measurableSet_lt (measurable_snd.comp (measurable_pi_apply _)) measurable_const)
        measurable_const measurable_const
    · simp only [ht, ↓reduceDIte]
      exact measurable_const

private lemma integral_rademacherPair_two (g : Bool × Bool → ℝ) :
    ∫ ω, g (ω 0, ω 1) ∂rademacherPairMeasure =
      (g (true, true) + g (true, false) + g (false, true) + g (false, false)) / 4 := by
  have hm : Measurable (fun ω : ℕ → Bool ↦ (ω 0, ω 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmap : rademacherPairMeasure.map (fun ω ↦ (ω 0, ω 1)) =
      fairBoolMeasure.prod fairBoolMeasure :=
    Measure.infinitePi_map_eval_prod (by decide : (0 : ℕ) ≠ 1)
  have hint : Integrable g (fairBoolMeasure.prod fairBoolMeasure) := .of_finite
  rw [← integral_map hm.aemeasurable (hmap ▸ hint.aestronglyMeasurable), hmap,
    integral_prod g hint]
  have hinner : ∀ x : Bool,
      ∫ y : Bool, g (x, y) ∂fairBoolMeasure =
        (1 / 2 : ℝ) * g (x, true) + (1 / 2 : ℝ) * g (x, false) :=
    fun x ↦ by
      rw [fairBoolMeasure, integral_bernoulliMeasure]
      norm_num
  simp_rw [hinner]
  rw [fairBoolMeasure, integral_bernoulliMeasure]
  norm_num; ring

private lemma integral_rademacherPair_one (g : Bool → ℝ) :
    ∫ ω, g (ω 0) ∂rademacherPairMeasure = (g true + g false) / 2 := by
  have h := integral_rademacherPair_two (fun p ↦ g p.1)
  simpa using h.trans (by ring)

/-- With `c = 1 / 100`, `ε = 1 / 10 ^ 6`, `ρ = 1`, and `n = 2`, the dependent Rademacher-pair
bandit has a unique optimal arm `{0}` and satisfies all assumptions of the expected regret bound
except arm independence, while `rademacherDecisionPolicy` achieves expected regret `c / 4 + ε / 4`
strictly exceeding the paper's unguarded upper bound. -/
theorem erratum_eq10_dependent_per_pull :
    let c : ℝ := 1 / 100
    let ε : ℝ := 1 / 10 ^ 6
    let X := rademacherPairRewards c ε
    let P := rademacherPairMeasure
    let π := rademacherDecisionPolicy
    IsIIDBanditRewards X P ∧
      (∀ i, IsSubGaussianWith (X 0 i) c P) ∧
      optArms X P 1 = {0} ∧
      armGap X P 1 1 = ε ∧
      maxMeanDiff X P 1 = ε ∧
      (∀ i, armVar X P i = c ^ 2) ∧
      ∫ ω, learningRegret π X P 1 2 ω ∂P = c / 4 + ε / 4 ∧
      (∫ ω, (pullCount π X 1 2 ω : ℝ) ∂P) * (ε + 2 * ε ^ 2) / 2 +
          (5 / 2 : ℝ) * (armVar X P 0 + armVar X P 1) <
        ∫ ω, learningRegret π X P 1 2 ω ∂P := by
  intro c ε X P π
  have hmeas_X : ∀ t i, Measurable (X t i) := fun t i ↦ by
    have h0 : Measurable (fun ω : ℕ → Bool ↦ if ω t then c else -c) :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)
        measurable_const measurable_const
    by_cases hi : i = 0
    · have heq : X t i = fun ω ↦ if ω t then c else -c :=
        funext fun ω ↦ by simp [X, rademacherPairRewards, hi]
      rw [heq]; exact h0
    · have heq : X t i = fun ω ↦ (if ω t then c else -c) - ε :=
        funext fun ω ↦ by simp [X, rademacherPairRewards, hi]
      rw [heq]; exact h0.sub_const ε
  have hIID : IsIIDBanditRewards X P := by
    let g : Bool → Fin 2 → ℝ := fun b i ↦
      let x0 := if b then c else -c
      if i = 0 then x0 else x0 - ε
    have hg : Measurable g := measurable_of_countable g
    refine ⟨hmeas_X, ?_, fun t ↦ ?_⟩
    · exact (iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)).comp
        (fun _ ↦ g) (fun _ ↦ hg)
    · have ht : HasLaw (fun ω : ℕ → Bool ↦ g (ω t)) (fairBoolMeasure.map g) P :=
        ⟨hg.comp (measurable_pi_apply t) |>.aemeasurable, by
          change Measure.map (g ∘ fun ω ↦ ω t) P = _
          dsimp only [P, rademacherPairMeasure]
          rw [← Measure.map_map hg (measurable_pi_apply t), Measure.infinitePi_map_eval]⟩
      have h0 : HasLaw (fun ω : ℕ → Bool ↦ g (ω 0)) (fairBoolMeasure.map g) P :=
        ⟨hg.comp (measurable_pi_apply 0) |>.aemeasurable, by
          change Measure.map (g ∘ fun ω ↦ ω 0) P = _
          dsimp only [P, rademacherPairMeasure]
          rw [← Measure.map_map hg (measurable_pi_apply 0), Measure.infinitePi_map_eval]⟩
      exact ht.identDistrib h0
  have hsg : ∀ i, IsSubGaussianWith (X 0 i) c P := by
    intro i
    fin_cases i <;> dsimp
    · have hb : ∀ᵐ ω ∂P, X 0 0 ω ∈ Set.Icc (-c) c := Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : ω 0 <;> simp [X, rademacherPairRewards, h] <;> norm_num [c]
      simpa using isSubGaussianWith_of_mem_Icc (hmeas_X 0 0).aemeasurable hb
    · have hb : ∀ᵐ ω ∂P, X 0 1 ω ∈ Set.Icc (-c - ε) (c - ε) :=
          Filter.Eventually.of_forall fun ω ↦ by
        by_cases h : ω 0 <;> simp [X, rademacherPairRewards, h] <;> norm_num [c, ε]
      have hsg1 := isSubGaussianWith_of_mem_Icc (hmeas_X 0 1).aemeasurable hb
      simpa [show ((c - ε) - (-c - ε)) / 2 = c by ring] using hsg1
  have hm0 : armMean X P 0 = 0 := by
    rw [armMean_def]
    change ∫ ω, (if ω 0 then c else -c) ∂P = 0
    dsimp only [P]
    rw [integral_rademacherPair_one (fun b ↦ if b then c else -c)]
    norm_num
  have hm1 : armMean X P 1 = -ε := by
    rw [armMean_def]
    change ∫ ω, ((if ω 0 then c else -c) - ε) ∂P = -ε
    dsimp only [P]
    rw [integral_rademacherPair_one (fun b ↦ (if b then c else -c) - ε)]
    simp; ring
  have hv0 : armVar X P 0 = c ^ 2 := by
    rw [armVar_def, variance_eq_integral (hmeas_X 0 0).aemeasurable]
    change ∫ ω, ((if ω 0 then c else -c) - armMean X P 0) ^ 2 ∂P = c ^ 2
    rw [hm0]
    dsimp only [P]
    rw [integral_rademacherPair_one (fun b ↦ ((if b then c else -c) - 0) ^ 2)]
    simp
  have hv1 : armVar X P 1 = c ^ 2 := by
    rw [armVar_def, variance_eq_integral (hmeas_X 0 1).aemeasurable]
    change ∫ ω, (((if ω 0 then c else -c) - ε) - armMean X P 1) ^ 2 ∂P = c ^ 2
    rw [hm1]
    dsimp only [P]
    rw [integral_rademacherPair_one (fun b ↦ (((if b then c else -c) - ε) - -ε) ^ 2)]
    simp
  have hvar : ∀ i : Fin 2, armVar X P i = c ^ 2 := fun i ↦ by fin_cases i <;> assumption
  have hopt : optArms X P 1 = {0} := by
    ext i
    rw [mem_optArms_iff, Set.mem_singleton_iff]
    fin_cases i <;> dsimp
    · constructor
      · intro _; rfl
      · intro _ j
        fin_cases j <;> dsimp <;> simp [armMeanVar_def, meanVar_one, hm0, hm1]; norm_num [ε]
    · constructor
      · intro h
        have h0 := h 0
        simp [armMeanVar_def, meanVar_one, hm0, hm1] at h0
        norm_num [ε] at h0
      · intro h; simp at h
  have hoptMV : optMeanVar X P 1 = 0 := by
    rw [← (mem_optArms_iff_eq_optMeanVar X P 1 0).mp (by simp [hopt]), armMeanVar_def,
      meanVar_one, hm0, neg_zero]
  have hgap1 : armGap X P 1 1 = ε := by
    rw [armGap_def, armMeanVar_def, meanVar_one, hm1, hoptMV]
    ring
  have hmax1 : maxMeanDiff X P 1 = ε := by
    refine le_antisymm ((maxMeanDiff_le_iff _ _ _).mpr fun h ↦ ?_) ?_
    · fin_cases h <;> dsimp <;> simp [hm0, hm1] <;> norm_num [ε]
    · refine le_trans ?_ (abs_armMean_sub_le_maxMeanDiff X P 1 0)
      simp [hm0, hm1]; norm_num [ε]
  have ha0 : ∀ ω, armSeq π X 0 ω = 0 := fun ω ↦ by
    change π.choose 0 (armHistory π X 0 ω) = 0
    simp [π, rademacherDecisionPolicy]
  have ha1 : ∀ ω, armSeq π X 1 ω = if ω 0 then 0 else 1 := fun ω ↦ by
    change (if (armHistory π X 1 ω ⟨0, by omega⟩).2 < 0 then (1 : Fin 2) else 0) =
      if ω 0 then 0 else 1
    rw [armHistory_apply, show ((⟨0, by omega⟩ : Fin 1) : ℕ) = 0 from rfl,
      obsReward_eq, ha0, pullCount_zero]
    by_cases h0 : ω 0 <;> simp [X, rademacherPairRewards, h0, c]
  have hreg_pt : ∀ ω, learningRegret π X P 1 2 ω =
      (fun p : Bool × Bool ↦
        if p.1 then if p.2 then -c else 0 else c + ε / 2) (ω 0, ω 1) := fun ω ↦ by
    have ho0 : obsReward π X 0 ω = if ω 0 then c else -c := by
      simp [obsReward_eq, ha0, pullCount_zero, X, rademacherPairRewards]
    have ho1 : obsReward π X 1 ω =
        if ω 0 then (if ω 1 then c else -c) else -c - ε := by
      rw [obsReward_eq, ha1]
      by_cases h0 : ω 0
      · have hp : pullCount π X 0 1 ω = 1 := by
          rw [pullCount_add_one, pullCount_zero, ha0]; simp
        simp [h0, hp, X, rademacherPairRewards]
      · have hp : pullCount π X 1 1 ω = 0 := by
          rw [pullCount_add_one, pullCount_zero, ha0]; simp
        simp [h0, hp, X, rademacherPairRewards]
    rw [learningRegret_def, policyMeanVar_eq_sampleMeanVar, sampleMeanVar_def, meanVar_one,
      hoptMV, sub_zero, sampleMean_def, Finset.sum_range_succ, Finset.sum_range_one, ho0, ho1]
    by_cases h0 : ω 0 <;> by_cases h1 : ω 1 <;> simp [h0, h1] <;> ring
  have hreg_int : ∫ ω, learningRegret π X P 1 2 ω ∂P = c / 4 + ε / 4 := by
    let g : Bool × Bool → ℝ := fun p ↦ if p.1 then if p.2 then -c else 0 else c + ε / 2
    have heq : ∫ ω, learningRegret π X P 1 2 ω ∂P =
        ∫ ω, g (ω 0, ω 1) ∂rademacherPairMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall hreg_pt)
    rw [heq, integral_rademacherPair_two g]
    simp only [g]
    norm_num
  have hpull_pt : ∀ ω, (pullCount π X 1 2 ω : ℝ) = if ω 0 then 0 else 1 := fun ω ↦ by
    rw [pullCount_add_one, pullCount_add_one, pullCount_zero, ha0, ha1]
    by_cases h0 : ω 0 <;> simp [h0]
  have hpull_int : ∫ ω, (pullCount π X 1 2 ω : ℝ) ∂P = 1 / 2 := by
    let g : Bool → ℝ := fun b ↦ if b then (0 : ℝ) else 1
    have heq : ∫ ω, (pullCount π X 1 2 ω : ℝ) ∂P =
        ∫ ω, g (ω 0) ∂rademacherPairMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall hpull_pt)
    rw [heq, integral_rademacherPair_one g]
    simp [g]
  have hcmp : (∫ ω, (pullCount π X 1 2 ω : ℝ) ∂P) * (ε + 2 * ε ^ 2) / 2 +
      (5 / 2 : ℝ) * (armVar X P 0 + armVar X P 1) <
      ∫ ω, learningRegret π X P 1 2 ω ∂P := by
    rw [hpull_int, hv0, hv1, hreg_int]
    norm_num [c, ε]
  exact ⟨hIID, hsg, hopt, hgap1, hmax1, hvar, hreg_int, hcmp⟩

/-- Uniform probability mass function on `Fin 4`. -/
noncomputable def uniformFin4PMF : PMF (Fin 4) :=
  PMF.ofFintype (fun _ : Fin 4 ↦ (4 : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

/-- Uniform probability measure on `Fin 4`. -/
noncomputable def uniformFin4 : Measure (Fin 4) :=
  uniformFin4PMF.toMeasure

/-- `uniformFin4` is a probability measure. -/
instance instIsProbabilityMeasureUniformFin4 : IsProbabilityMeasure uniformFin4 := by
  rw [uniformFin4]
  infer_instance

/-- Reward map taking values `![-θ, 0, 0, θ]` on `Fin 4`, inducing `(1/4, 1/2, 1/4)` weights on
`{-θ, 0, θ}`. -/
def threePointVal (θ : ℝ) : Fin 4 → ℝ := ![-θ, 0, 0, θ]

/-- Independent two-arm three-point reward array on `ℕ → Fin 2 → Fin 4`. -/
def threePointRewards (θ : ℝ) : ℕ → Fin 2 → (ℕ → Fin 2 → Fin 4) → ℝ :=
  fun t i ω ↦ threePointVal θ (ω t i)

/-- Product probability measure on `ℕ → Fin 2 → Fin 4` with independent coordinates distributed as
`uniformFin4`. -/
noncomputable def threePointMeasure : Measure (ℕ → Fin 2 → Fin 4) :=
  Measure.infinitePi (fun _ : ℕ ↦ Measure.pi (fun _ : Fin 2 ↦ uniformFin4))

/-- `threePointMeasure` is a probability measure. -/
instance instIsProbabilityMeasureThreePointMeasure : IsProbabilityMeasure threePointMeasure := by
  rw [threePointMeasure]
  infer_instance

/-- Printed upper bound formula of the paper's high-probability regret theorem when
`suboptArms = ∅`. -/
noncomputable def paperThm2RHS (K : ℕ) (ρ θ : ℝ) (n : ℕ) : ℝ :=
  phi ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / θ +
    16 * Real.sqrt 2 * (K : ℝ) * θ * Real.log (n : ℝ) / (n : ℝ)

private lemma hasLaw_threePoint_coord (t : ℕ) (i : Fin 2) :
    HasLaw (fun ω : ℕ → Fin 2 → Fin 4 ↦ ω t i) uniformFin4 threePointMeasure :=
  (measurePreserving_eval (fun _ : Fin 2 ↦ uniformFin4) i).hasLaw.comp
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ Measure.pi (fun _ : Fin 2 ↦ uniformFin4)) t).hasLaw

private lemma integral_threePoint (f : Fin 4 → ℝ) (t : ℕ) (i : Fin 2) :
    ∫ ω, f (ω t i) ∂threePointMeasure = (f 0 + f 1 + f 2 + f 3) / 4 := by
  have hf : AEStronglyMeasurable f uniformFin4 := (measurable_of_countable f).aestronglyMeasurable
  change ∫ ω, (f ∘ fun ω' ↦ ω' t i) ω ∂threePointMeasure = _
  rw [(hasLaw_threePoint_coord t i).integral_comp hf, uniformFin4, PMF.integral_eq_sum]
  simp only [uniformFin4PMF, PMF.ofFintype_apply, Fin.sum_univ_four]
  norm_num [ENNReal.toReal_inv]
  ring

private lemma threePoint_tuple_measureReal (a b c : Fin 4) :
    threePointMeasure.real {ω | ω 0 0 = a ∧ ω 0 1 = b ∧ ω 1 0 = c} = 1 / 64 := by
  let S₀ : Set (Fin 2 → Fin 4) := {v | v 0 = a ∧ v 1 = b}
  let S₁ : Set (Fin 2 → Fin 4) := {v | v 0 = c}
  have hset : {ω : ℕ → Fin 2 → Fin 4 | ω 0 0 = a ∧ ω 0 1 = b ∧ ω 1 0 = c} =
      Set.pi ({0, 1} : Finset ℕ) (fun t ↦ if t = 0 then S₀ else S₁) := by
    ext ω
    simp [S₀, S₁, and_assoc]
  have hm0 : MeasurableSet S₀ := .of_discrete
  have hm1 : MeasurableSet S₁ := .of_discrete
  have hpi0 : Measure.pi (fun _ : Fin 2 ↦ uniformFin4) S₀ = (4 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹ := by
    have hS0 : S₀ = Set.univ.pi ![{a}, {b}] := by
      ext v
      simp [S₀, Fin.forall_fin_two]
    rw [hS0, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uniformFin4,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    simp [uniformFin4PMF]
  have hpi1 : Measure.pi (fun _ : Fin 2 ↦ uniformFin4) S₁ = (4 : ℝ≥0∞)⁻¹ := by
    have hS1 : S₁ = Set.univ.pi ![{c}, Set.univ] := by
      ext v
      simp [S₁, Fin.forall_fin_two]
    rw [hS1, Measure.pi_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, uniformFin4,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), measure_univ, mul_one]
    simp [uniformFin4PMF]
  rw [measureReal_def, hset, threePointMeasure, Measure.infinitePi_pi]
  · rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [↓reduceIte, (by decide : ¬ (1 : ℕ) = 0), hpi0, hpi1]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
  · intro t _; split_ifs <;> assumption

/-- On the two-arm independent three-point sub-Gaussian bandit (`K = 2, ρ = 0, n = 3, θ = 1000`),
all assumptions of the high-probability regret theorem hold, yet `ralcbPolicy 2 0 θ` exceeds
`paperThm2RHS` on an event of measure `3 / 32`, leaving the good-regret probability at most
`29 / 32 < 25 / 27 = 1 - 2 / 3^3`. -/
theorem erratum_thm2_div_theta_counterexample :
    let θ : ℝ := 1000
    let X := threePointRewards θ
    let P := threePointMeasure
    IsIIDBanditRewards X P ∧ IsIndependentArms X P ∧
      (∀ i, IsSubGaussianWith (X 0 i) θ P) ∧
      (∀ i, armMean X P i = 0) ∧
      (∀ i, armVar X P i = θ ^ 2 / 2) ∧
      optArms X P 0 = Set.univ ∧ suboptArms X P 0 = ∅ ∧
      P.real {ω | learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω ≤ paperThm2RHS 2 0 θ 3} ≤
        29 / 32 ∧
      (29 / 32 : ℝ) < 1 - 2 / (3 : ℝ) ^ 3 := by
  intro θ X P
  have hmeas_X : ∀ t i, Measurable (X t i) := fun t i ↦
    (measurable_of_countable (threePointVal θ)).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hIID : IsIIDBanditRewards X P := by
    let g : (Fin 2 → Fin 4) → (Fin 2 → ℝ) := fun v i ↦ threePointVal θ (v i)
    have hg : Measurable g := measurable_of_countable g
    refine ⟨hmeas_X, ?_, fun t ↦ ?_⟩
    · exact (iIndepFun_infinitePi (X := fun _ (v : Fin 2 → Fin 4) ↦ v) (fun _ ↦ measurable_id)).comp
        (fun _ ↦ g) (fun _ ↦ hg)
    · have ht : HasLaw (fun ω : ℕ → Fin 2 → Fin 4 ↦ g (ω t))
          ((Measure.pi (fun _ : Fin 2 ↦ uniformFin4)).map g) P :=
        ⟨hg.comp (measurable_pi_apply t) |>.aemeasurable, by
          change Measure.map (g ∘ fun ω ↦ ω t) P = _
          dsimp only [P, threePointMeasure]
          rw [← Measure.map_map hg (measurable_pi_apply t), Measure.infinitePi_map_eval]⟩
      have h0 : HasLaw (fun ω : ℕ → Fin 2 → Fin 4 ↦ g (ω 0))
          ((Measure.pi (fun _ : Fin 2 ↦ uniformFin4)).map g) P :=
        ⟨hg.comp (measurable_pi_apply 0) |>.aemeasurable, by
          change Measure.map (g ∘ fun ω ↦ ω 0) P = _
          dsimp only [P, threePointMeasure]
          rw [← Measure.map_map hg (measurable_pi_apply 0), Measure.infinitePi_map_eval]⟩
      exact ht.identDistrib h0
  have hIndep : IsIndependentArms X P := by
    intro t
    have hind_raw : iIndepFun (fun i (ω : ℕ → Fin 2 → Fin 4) ↦ ω t i) P := by
      refine (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ ?_)).mpr ?_
      · exact ((measurable_pi_apply i).comp (measurable_pi_apply t)).aemeasurable
      have ht : P.map (fun ω ↦ ω t) = Measure.pi (fun _ : Fin 2 ↦ uniformFin4) := by
        dsimp only [P, threePointMeasure]
        exact Measure.infinitePi_map_eval _ t
      change P.map (fun ω ↦ ω t) =
        Measure.pi (fun i : Fin 2 ↦ P.map (fun ω ↦ ω t i))
      rw [ht, show (fun _ : Fin 2 ↦ uniformFin4) =
          (fun i : Fin 2 ↦ P.map (fun ω ↦ ω t i)) from
        funext fun i ↦ (hasLaw_threePoint_coord t i).map_eq.symm]
    exact hind_raw.comp (fun _ ↦ threePointVal θ) (fun _ ↦ measurable_of_countable _)
  have hsg : ∀ i, IsSubGaussianWith (X 0 i) θ P := fun i ↦ by
    have hval : ∀ a : Fin 4, threePointVal θ a ∈ Set.Icc (-θ) θ := fun a ↦ by
      fin_cases a <;> norm_num [threePointVal, θ]
    have hb : ∀ᵐ ω ∂P, X 0 i ω ∈ Set.Icc (-θ) θ :=
      Filter.Eventually.of_forall fun ω ↦ hval (ω 0 i)
    simpa using isSubGaussianWith_of_mem_Icc (hmeas_X 0 i).aemeasurable hb
  have hm : ∀ i : Fin 2, armMean X P i = 0 := fun i ↦ by
    rw [armMean_def]
    change ∫ ω, threePointVal θ (ω 0 i) ∂P = 0
    rw [integral_threePoint]
    norm_num [threePointVal]
  have hv : ∀ i : Fin 2, armVar X P i = θ ^ 2 / 2 := fun i ↦ by
    rw [armVar_def, variance_eq_integral (hmeas_X 0 i).aemeasurable, ← armMean_def, hm i]
    change ∫ ω, (threePointVal θ (ω 0 i) - 0) ^ 2 ∂P = θ ^ 2 / 2
    rw [integral_threePoint (fun k ↦ (threePointVal θ k - 0) ^ 2)]
    norm_num [threePointVal]
  have hopt : optArms X P 0 = Set.univ := by
    ext i; simp [mem_optArms_iff, armMeanVar_def, meanVar_zero, hv]
  have hsub : suboptArms X P 0 = ∅ := by
    ext i; simp [mem_suboptArms_iff, hopt]
  have hoptMV : optMeanVar X P 0 = θ ^ 2 / 2 := by
    rw [← (mem_optArms_iff_eq_optMeanVar X P 0 0).mp (by simp [hopt]), armMeanVar_def,
      meanVar_zero, hv 0]
  have hseq2 : ∀ ω, armSeq (ralcbPolicy 2 0 θ) X 2 ω = 0 := fun ω ↦ by
    change finArgmin (fun i : Fin 2 ↦
      ralcbScore 0 θ (2 + 1) (histPullCount (armHistory (ralcbPolicy 2 0 θ) X 2 ω) i)
        (histSampleMeanVar (armHistory (ralcbPolicy 2 0 θ) X 2 ω) 0 i)) = 0
    have hconst : ∀ i : Fin 2,
        ralcbScore 0 θ (2 + 1) (histPullCount (armHistory (ralcbPolicy 2 0 θ) X 2 ω) i)
            (histSampleMeanVar (armHistory (ralcbPolicy 2 0 θ) X 2 ω) 0 i) =
          -phi 0 θ (8 * Real.log 3) := fun i ↦ by
      rw [ralcbScore_def, histPullCount_armHistory, histSampleMeanVar_armHistory, sampleMeanVar_def,
        meanVar_zero]
      have hp : pullCount (ralcbPolicy 2 0 θ) X i 2 ω = 1 := by
        rw [pullCount_add_one, pullCount_add_one, pullCount_zero,
          armSeq_ralcbPolicy_lt 0 θ X (by norm_num : 0 < 2),
          armSeq_ralcbPolicy_lt 0 θ X (by norm_num : 1 < 2)]
        fin_cases i <;> decide
      have hsv : sampleVar (fun r ↦ X r i) 1 ω = 0 := by
        simp [sampleVar_def, sampleMean_def]
      rw [hp, hsv]
      norm_num
    simp_rw [hconst]
    have hmin : finArgmin (fun _ : Fin 2 ↦ -phi 0 θ (8 * Real.log 3)) =
        if -phi 0 θ (8 * Real.log 3) < -phi 0 θ (8 * Real.log 3) then (1 : Fin 2) else 0 := rfl
    rw [hmin]
    split_ifs with hlt
    · exact absurd hlt (lt_irrefl _)
    · rfl
  have hreg_pt : ∀ ω, learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω =
      ((X 0 0 ω - (X 0 0 ω + X 0 1 ω + X 1 0 ω) / 3) ^ 2 +
        (X 0 1 ω - (X 0 0 ω + X 0 1 ω + X 1 0 ω) / 3) ^ 2 +
        (X 1 0 ω - (X 0 0 ω + X 0 1 ω + X 1 0 ω) / 3) ^ 2) / 3 - θ ^ 2 / 2 := by
    intro ω
    have ha0 : armSeq (ralcbPolicy 2 0 θ) X 0 ω = 0 :=
      armSeq_ralcbPolicy_lt 0 θ X (by norm_num : 0 < 2) ω
    have ha1 : armSeq (ralcbPolicy 2 0 θ) X 1 ω = 1 :=
      armSeq_ralcbPolicy_lt 0 θ X (by norm_num : 1 < 2) ω
    have ho0 : obsReward (ralcbPolicy 2 0 θ) X 0 ω = X 0 0 ω := by
      simp [obsReward_eq, ha0, pullCount_zero]
    have ho1 : obsReward (ralcbPolicy 2 0 θ) X 1 ω = X 0 1 ω := by
      have hp : pullCount (ralcbPolicy 2 0 θ) X 1 1 ω = 0 := by
        rw [pullCount_add_one, pullCount_zero, ha0]; decide
      rw [obsReward_eq, ha1, hp]
    have ho2 : obsReward (ralcbPolicy 2 0 θ) X 2 ω = X 1 0 ω := by
      have hp : pullCount (ralcbPolicy 2 0 θ) X 0 2 ω = 1 := by
        rw [pullCount_add_one, pullCount_add_one, pullCount_zero, ha0, ha1]; decide
      rw [obsReward_eq, hseq2, hp]
    rw [learningRegret_def, policyMeanVar_eq_sampleMeanVar, sampleMeanVar_def, meanVar_zero,
      hoptMV, sampleVar_def]
    simp only [sampleMean_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ho0, ho1,
      ho2]
    ring
  have hrhs_lt : paperThm2RHS 2 0 θ 3 < (7 / 18 : ℝ) * θ ^ 2 := by
    have hlog_ge : (2 / 3 : ℝ) ≤ Real.log 3 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 3)
      rw [one_div, Real.log_inv] at h
      linarith
    have hlog_le : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hhalf : (1 / 2 : ℝ) ≤ 8 * (2 : ℝ) * Real.log 3 / 3 := by linarith
    have hphi : phi 0 θ (8 * (2 : ℝ) * Real.log 3 / 3) = 176 * θ ^ 2 * Real.log 3 := by
      rw [phi_eq_of_half_le hhalf]
      ring
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 : phi 0 θ (8 * (2 : ℝ) * Real.log 3 / 3) / θ ≤ 352000 := by
      rw [hphi]
      norm_num [θ]
      linarith
    have h2 : 16 * Real.sqrt 2 * (2 : ℝ) * θ * Real.log 3 / 3 ≤ 32000 := by
      have hpos1 : 0 ≤ 16 * Real.sqrt 2 * (2 : ℝ) * θ := by positivity
      have hmul1 : 16 * Real.sqrt 2 * (2 : ℝ) * θ * Real.log 3 ≤
          16 * (3 / 2 : ℝ) * (2 : ℝ) * θ * 2 :=
        mul_le_mul (by linarith) hlog_le (Real.log_nonneg (by norm_num)) (by positivity)
      norm_num [θ] at hmul1 ⊢
      linarith
    rw [paperThm2RHS]
    norm_num at h1 h2 ⊢
    linarith
  let tuples : Finset (Fin 4 × Fin 4 × Fin 4) :=
    {(0, 0, 3), (0, 3, 0), (3, 0, 0), (3, 3, 0), (3, 0, 3), (0, 3, 3)}
  let E : Fin 4 × Fin 4 × Fin 4 → Set (ℕ → Fin 2 → Fin 4) :=
    fun p ↦ {ω | ω 0 0 = p.1 ∧ ω 0 1 = p.2.1 ∧ ω 1 0 = p.2.2}
  let bad : Set (ℕ → Fin 2 → Fin 4) := ⋃ p ∈ tuples, E p
  have hbad_sub : bad ⊆
      {ω | paperThm2RHS 2 0 θ 3 < learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω} := by
    intro ω hω
    simp only [bad, Set.mem_iUnion, exists_prop] at hω
    obtain ⟨p, hp, hEq⟩ := hω
    have hreg7 : learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω = (7 / 18 : ℝ) * θ ^ 2 := by
      rw [hreg_pt]
      rcases hEq with ⟨h00, h01, h10⟩
      have hvals :
          (X 0 0 ω = -θ ∧ X 0 1 ω = -θ ∧ X 1 0 ω = θ) ∨
          (X 0 0 ω = -θ ∧ X 0 1 ω = θ ∧ X 1 0 ω = -θ) ∨
          (X 0 0 ω = θ ∧ X 0 1 ω = -θ ∧ X 1 0 ω = -θ) ∨
          (X 0 0 ω = θ ∧ X 0 1 ω = θ ∧ X 1 0 ω = -θ) ∨
          (X 0 0 ω = θ ∧ X 0 1 ω = -θ ∧ X 1 0 ω = θ) ∨
          (X 0 0 ω = -θ ∧ X 0 1 ω = θ ∧ X 1 0 ω = θ) := by
        simp only [tuples, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [X, threePointRewards, threePointVal, h00, h01, h10]
      rcases hvals with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
        · rw [a, b, c]; ring
    change paperThm2RHS 2 0 θ 3 < learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω
    rw [hreg7]
    exact hrhs_lt
  have hbad_meas : (3 / 32 : ℝ) ≤ P.real bad := by
    have hdisj : Set.PairwiseDisjoint (tuples : Set (Fin 4 × Fin 4 × Fin 4)) E := by
      intro p _ q _ hpq
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨hp1, hp2, hp3⟩ ⟨hq1, hq2, hq3⟩
      exact hpq (Prod.ext (hp1.symm.trans hq1) (Prod.ext (hp2.symm.trans hq2) (hp3.symm.trans hq3)))
    have hmE : ∀ p ∈ tuples, MeasurableSet (E p) := fun p _ ↦
      (measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_pi_apply 0))
        measurable_const).inter
        ((measurableSet_eq_fun ((measurable_pi_apply 1).comp (measurable_pi_apply 0))
          measurable_const).inter
          (measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_pi_apply 1))
            measurable_const))
    have hcard : tuples.card = 6 := by decide
    rw [show P.real bad = ∑ p ∈ tuples, P.real (E p) from
      measureReal_biUnion_finset hdisj hmE]
    have hsum : ∑ p ∈ tuples, P.real (E p) = 3 / 32 := by
      have hterm : ∀ p ∈ tuples, P.real (E p) = 1 / 64 := fun p _ ↦
        threePoint_tuple_measureReal p.1 p.2.1 p.2.2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    linarith
  have hgood_meas : P.real
      {ω | learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω ≤ paperThm2RHS 2 0 θ 3} ≤ 29 / 32 := by
    have hm_good : MeasurableSet
        {ω | learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω ≤ paperThm2RHS 2 0 θ 3} :=
      measurableSet_le (measurable_learningRegret _ hmeas_X P 0 3) measurable_const
    have hcompl :
        {ω | learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω ≤ paperThm2RHS 2 0 θ 3}ᶜ =
        {ω | paperThm2RHS 2 0 θ 3 < learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω} := by
      ext ω; simp [not_le]
    have hadd := measureReal_add_measureReal_compl (μ := P) hm_good
    rw [probReal_univ, hcompl] at hadd
    have hge : (3 / 32 : ℝ) ≤
        P.real {ω | paperThm2RHS 2 0 θ 3 < learningRegret (ralcbPolicy 2 0 θ) X P 0 3 ω} :=
      hbad_meas.trans (measureReal_mono hbad_sub)
    linarith
  exact ⟨hIID, hIndep, hsg, hm, hv, hopt, hsub, hgood_meas, by norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2212_09192
