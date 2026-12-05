module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2210_09080.Defs
public import Papers.arxiv_2210_09080.MarkovProjections

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Probability.Independence.Integration

/-!
# Carrying-Capacity Microbial Growth ODEs, Sequencing Simulation, and OLS Estimation

Appendices A.1–A.3 and the Chapter 6 perturbation-of-exponential-growth formula of
`arXiv:2210.09080v1`, formalized under standard Lean axioms.

## Main declarations
* **Section 1 (`diffeq.tex`, `multi_batch.tex`)**: `growthFrameworkLogRate`, `growthFrameworkVel`,
  `expGrowthVel`, `indepLogisticVel`, `commonCapLogisticVel`, `glvVel`, `krinsmanSimLogRate`,
  `krinsmanSimVel`, `competitiveLvVel`, `marinoModelLogRate`, `marinoImprovedLogRate`,
  `log_eq_add_perturbation_integral`, `tendsto_krinsmanSim_zero_of_nonneg_totalAbundance`,
  `krinsmanSim_forward_invariant`, `indepLogistic_counterexample`, `marinoModels_counterexample`.
* **Section 2 (`simulation.tex`)**: `fixSigns`, `signFixedRateKernel`, `simEulerStep`,
  `signFixedSimEulerStep`, `signFixedSimVel`, `readsStep`, `readsTrajectory_relicDna_decomposition`,
  `integral_deriv_jordan_decomposition`, `copyNumber_ratio_distortion`,
  `mergedDropletReads_card_and_sum`, `pcrAmplifiedReads`, `spikeInNormalizedReads`,
  `one_le_integral_mul_integral_inv`, `le_integral_spikeInNormalizedReads`.
* **Section 3 (`parametric_estimator.tex`)**: `condExp_log_glvStep_sub`,
  `condExp_log_glvTrajectory_sub`, `condExp_log_glvTrajectory_sub_fiber`, `glvValidBatches`,
  `glvDesignMatrix`, `glvResponseVec`, `glvLeastSquaresLoss`,
  `isMinOn_glvLeastSquaresLoss_iff_isLeastSquaresSol`, `glvLeastSquares_normal_eq_and_existsUnique`,
  `glvOlsEstimator`, `glvOlsEstimator_recovers_trueParams`.

## Source correspondence
* `appendices/diffeq.tex:1–143` (`\label{eq:exponential}`–`\label{eq:competitive-lv}`) &
  `log_ratios/multi_batch.tex:66–91` (`\label{eq:perturbation_of_exp_growth}`): Section 1.
* `appendices/simulation.tex:21–157` (`\label{eq:simulation_update}`–
  `\label{eq:normalized_and_amplified}`): Section 2.
* `appendices/parametric_estimator.tex:6–85` (`\label{eq:cond_exp_transitions}`–
  `\label{eq:cond_exp_transitions_glv}`): Section 3.
-/

public section
namespace Papers.arxiv_2210_09080
open Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal Matrix NNReal Topology
noncomputable section

/-! ### 1. Unified Microbial Growth ODEs, Carrying-Capacity Invariance & Marino Counterexamples -/

section GrowthFramework
/-- Equivalence of `d(log f)/dt = v` and `df/dt = f(t) * v` for continuous `f` with `0 < f t`. -/
theorem hasDerivAt_log_iff_hasDerivAt_mul {f : ℝ → ℝ} {t v : ℝ} (hcont : ContinuousAt f t)
    (hf : 0 < f t) : HasDerivAt (fun τ ↦ Real.log (f τ)) v t ↔ HasDerivAt f (f t * v) t := by
  refine ⟨fun hlog ↦ ?_,
    fun hlin ↦ by simpa only [mul_div_cancel_left₀ v hf.ne'] using hlin.log hf.ne'⟩
  have heq : (fun τ ↦ Real.exp (Real.log (f τ))) =ᶠ[𝓝 t] f :=
    (hcont.eventually (lt_mem_nhds hf)).mono fun τ hτ ↦ Real.exp_log hτ
  exact (by simpa only [Real.exp_log hf] using hlog.exp :
    HasDerivAt (fun τ ↦ Real.exp (Real.log (f τ))) (f t * v) t).congr_of_eventuallyEq heq.symm

variable {ι : Type*}
/-- Common logarithmic growth-rate framework `G_s * (1 - H_s / K_s)`. -/
def growthFrameworkLogRate (G H K : ι → ℝ) (s : ι) : ℝ := G s * (1 - H s / K s)
@[simp, grind =] theorem growthFrameworkLogRate_apply (G H K : ι → ℝ) (s : ι) :
    growthFrameworkLogRate G H K s = G s * (1 - H s / K s) := (rfl)
/-- Common linear velocity framework `n_s * G_s(n) * (1 - H_s(n) / K_s)`. -/
def growthFrameworkVel (G H : (ι → ℝ) → ι → ℝ) (K n : ι → ℝ) (s : ι) : ℝ :=
  n s * growthFrameworkLogRate (G n) (H n) K s
@[simp, grind =] theorem growthFrameworkVel_apply (G H : (ι → ℝ) → ι → ℝ) (K n : ι → ℝ) (s : ι) :
    growthFrameworkVel G H K n s = n s * (G n s * (1 - H n s / K s)) := (rfl)
/-- Multi-strain exponential growth velocity `n_s * r_s`. -/
def expGrowthVel (r : ι → ℝ) : (ι → ℝ) → ι → ℝ :=
  growthFrameworkVel (fun _ ↦ r) (fun _ _ ↦ 0) (fun _ ↦ 1)
@[simp, grind =] theorem expGrowthVel_apply (r n : ι → ℝ) (s : ι) :
    expGrowthVel r n s = n s * r s := by simp [expGrowthVel]
/-- Exact exponential trajectory `n₀ s * exp (r s * t)` solving `expGrowthVel`. -/
theorem hasDerivAt_expGrowth (r n₀ : ι → ℝ) (s : ι) (t : ℝ) :
    HasDerivAt (fun τ ↦ n₀ s * Real.exp (r s * τ))
      (expGrowthVel r (fun σ ↦ n₀ σ * Real.exp (r σ * t)) s) t := by
  have hd : HasDerivAt (fun τ ↦ r s * τ) (r s) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (r s)
  simpa only [expGrowthVel_apply, mul_assoc] using hd.exp.const_mul (n₀ s)
/-- Uniqueness of the global exponential trajectory `n t s = n 0 s * exp (r s * t)`. -/
theorem eq_mul_exp_of_hasDerivAt_expGrowthVel {r : ι → ℝ} {n : ℝ → ι → ℝ} {s : ι}
    (hderiv : ∀ t, HasDerivAt (fun τ ↦ n τ s) (expGrowthVel r (n t) s) t) (t : ℝ) :
    n t s = n 0 s * Real.exp (r s * t) := by
  have hconst : ∀ τ, HasDerivAt (fun u ↦ n u s * Real.exp (-(r s * u))) 0 τ := fun τ ↦ by
    have hd : HasDerivAt (fun u ↦ -(r s * u)) (-r s) τ := by
      simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul (r s)).fun_neg
    have hprod := (hderiv τ).fun_mul hd.exp
    have halg : expGrowthVel r (n τ) s * Real.exp (-(r s * τ)) +
        n τ s * (Real.exp (-(r s * τ)) * -r s) = 0 := by rw [expGrowthVel_apply]; ring
    rwa [halg] at hprod
  have h0 : n t s * Real.exp (-(r s * t)) = n 0 s := by
    simpa using is_const_of_deriv_eq_zero (fun u ↦ (hconst u).differentiableAt)
      (fun u ↦ (hconst u).deriv) t 0
  rw [← h0, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
/-- Independent strain-specific logistic velocity `n_s * r_s * (1 - n_s / K_s)`. -/
def indepLogisticVel (r K : ι → ℝ) : (ι → ℝ) → ι → ℝ := growthFrameworkVel (fun _ ↦ r) id K
@[simp, grind =] theorem indepLogisticVel_apply (r K n : ι → ℝ) (s : ι) :
    indepLogisticVel r K n s = n s * (r s * (1 - n s / K s)) := (rfl)

section FiniteStrains
variable [Fintype ι]
/-- Multi-batch exponential log-count, batch-mean, and total-log-count normalization identities. -/
theorem expGrowth_multiBatch_identities {B : Type*} [Fintype B] (r : ι → ℝ) (t : B → ℝ) (s : ι) :
    let n : ℝ → ι → ℝ := fun τ σ ↦ Real.exp (r σ * τ)
    (∀ b, Real.log (n (t b) s) = r s * t b) ∧
    sampleMean (fun b ↦ Real.log (n (t b) s)) = r s * sampleMean t ∧
    (∀ b, t b ≠ 0 → Real.log (n (t b) s) / totalAbundance (fun σ ↦ Real.log (n (t b) σ)) =
      r s / totalAbundance r) := by
  intro n; have hlog : ∀ b σ, Real.log (n (t b) σ) = r σ * t b := fun b σ ↦ Real.log_exp _
  refine ⟨fun b ↦ hlog b s, by simp only [sampleMean_def, hlog, ← Finset.mul_sum, mul_div_assoc],
    fun b htb ↦ ?_⟩
  have hsum : totalAbundance (fun σ ↦ Real.log (n (t b) σ)) = totalAbundance r * t b := by
    simp only [totalAbundance_def, hlog, Finset.sum_mul]
  rw [hlog b s, hsum, mul_div_mul_right _ _ htb]
/-- Shared-carrying-capacity logistic velocity `n_s * r_s * (1 - totalAbundance n / K)`. -/
def commonCapLogisticVel (r : ι → ℝ) (K : ℝ) : (ι → ℝ) → ι → ℝ :=
  growthFrameworkVel (fun _ ↦ r) (fun n _ ↦ totalAbundance n) (fun _ ↦ K)
@[simp, grind =] theorem commonCapLogisticVel_apply (r : ι → ℝ) (K : ℝ) (n : ι → ℝ) (s : ι) :
    commonCapLogisticVel r K n s = n s * (r s * (1 - totalAbundance n / K)) := (rfl)
/-- Generalized Lotka-Volterra velocity `n_s * (r_s + ∑ σ, α σ s * n σ)`. -/
def glvVel (r : ι → ℝ) (α : Matrix ι ι ℝ) : (ι → ℝ) → ι → ℝ :=
  growthFrameworkVel (fun n s ↦ r s + ∑ σ, α σ s * n σ) (fun _ _ ↦ 0) (fun _ ↦ 1)
@[simp, grind =] theorem glvVel_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (n : ι → ℝ) (s : ι) :
    glvVel r α n s = n s * (r s + ∑ σ, α σ s * n σ) := by simp [glvVel]
/-- Log-growth rate `(r_s + ∑ σ, α σ s * n σ) * (1 - totalAbundance n / K)` of `krinsmanSimVel`. -/
def krinsmanSimLogRate (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ) (n : ι → ℝ) (s : ι) : ℝ :=
  growthFrameworkLogRate (fun s' ↦ r s' + ∑ σ, α σ s' * n σ) (fun _ ↦ totalAbundance n)
    (fun _ ↦ K) s
@[simp, grind =] theorem krinsmanSimLogRate_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ)
    (n : ι → ℝ) (s : ι) :
    krinsmanSimLogRate r α K n s = (r s + ∑ σ, α σ s * n σ) * (1 - totalAbundance n / K) := (rfl)
/-- Combined direct-and-indirect carrying-capacity velocity. -/
def krinsmanSimVel (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ) : (ι → ℝ) → ι → ℝ :=
  growthFrameworkVel (fun n s ↦ r s + ∑ σ, α σ s * n σ) (fun n _ ↦ totalAbundance n) (fun _ ↦ K)
@[simp, grind =] theorem krinsmanSimVel_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ) (n : ι → ℝ)
    (s : ι) : krinsmanSimVel r α K n s =
      n s * ((r s + ∑ σ, α σ s * n σ) * (1 - totalAbundance n / K)) := (rfl)
/-- Competitive Lotka-Volterra velocity `n_s * r_s * (1 - (∑ σ, α σ s * n σ) / K_s)`. -/
def competitiveLvVel (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ι → ℝ) : (ι → ℝ) → ι → ℝ :=
  growthFrameworkVel (fun _ ↦ r) (fun n s ↦ ∑ σ, α σ s * n σ) K
@[simp, grind =] theorem competitiveLvVel_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (K n : ι → ℝ)
    (s : ι) : competitiveLvVel r α K n s = n s * (r s * (1 - (∑ σ, α σ s * n σ) / K s)) := (rfl)
/-- For unrestricted `α`, `H_s(n) = ∑ σ, α σ s * n σ` violates `0 ≤ H_s ≤ 1` on `n ≥ 0`. -/
theorem competitiveLv_limitingFactor_unbounded [Nonempty ι] (s : ι) :
    (∃ (α : Matrix ι ι ℝ) (n : ι → ℝ), (∀ σ, 0 ≤ n σ) ∧ ∑ σ, α σ s * n σ < 0) ∧
    (∃ (α : Matrix ι ι ℝ) (n : ι → ℝ), (∀ σ, 0 ≤ n σ) ∧ 1 < ∑ σ, α σ s * n σ) := by
  have hge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨⟨Matrix.of fun _ _ ↦ -1, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩,
    ⟨Matrix.of fun _ _ ↦ 2, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩⟩ <;>
  · simp only [Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
/-- Marino et al.'s additive logarithmic growth rate `r_s * (1 - n_s / K) + ∑ σ, α σ s * n σ`. -/
def marinoModelLogRate (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ) (n : ι → ℝ) (s : ι) : ℝ :=
  r s * (1 - n s / K) + ∑ σ, α σ s * n σ
@[simp, grind =] theorem marinoModelLogRate_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ)
    (n : ι → ℝ) (s : ι) :
    marinoModelLogRate r α K n s = r s * (1 - n s / K) + ∑ σ, α σ s * n σ := (rfl)
/-- Modified Marino shared-capacity additive logarithmic growth rate. -/
def marinoImprovedLogRate (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ) (n : ι → ℝ) (s : ι) : ℝ :=
  r s * (1 - totalAbundance n / K) + ∑ σ, α σ s * n σ
@[simp, grind =] theorem marinoImprovedLogRate_apply (r : ι → ℝ) (α : Matrix ι ι ℝ) (K : ℝ)
    (n : ι → ℝ) (s : ι) :
    marinoImprovedLogRate r α K n s = r s * (1 - totalAbundance n / K) + ∑ σ, α σ s * n σ := (rfl)
/-- Perturbation-of-exponential-growth integral identity for positive `C¹` solutions of
`krinsmanSimVel`. -/
theorem log_eq_add_perturbation_integral {r : ι → ℝ} {α : Matrix ι ι ℝ} {K t : ℝ} {n : ℝ → ι → ℝ}
    {s : ι} (ht : 0 ≤ t) (hcont : ∀ σ, ContinuousOn (fun τ ↦ n τ σ) (Icc 0 t))
    (hpos : ∀ τ ∈ Icc 0 t, 0 < n τ s)
    (hderiv : ∀ τ ∈ Ioo 0 t, HasDerivAt (fun u ↦ n u s) (krinsmanSimVel r α K (n τ) s) τ) :
    Real.log (n t s) = Real.log (n 0 s) + r s * t + ∫ τ in (0 : ℝ)..t,
      ((∑ σ, α σ s * n τ σ) - (r s + ∑ σ, α σ s * n τ σ) * totalAbundance (n τ) / K) := by
  let δf : ℝ → ℝ := fun τ ↦
    (∑ σ, α σ s * n τ σ) - (r s + ∑ σ, α σ s * n τ σ) * totalAbundance (n τ) / K
  have hδ_cont : ContinuousOn δf (Icc 0 t) := by simp only [δf, totalAbundance_def]; fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((hcont s).log fun τ hτ ↦ (hpos τ hτ).ne') (f' := fun τ ↦ r s + δf τ) (fun τ hτ ↦ by
      have hlin := hderiv τ hτ; rw [krinsmanSimVel_apply] at hlin
      have hlog := (hasDerivAt_log_iff_hasDerivAt_mul hlin.continuousAt
        (hpos τ (Ioo_subset_Icc_self hτ))).mpr hlin
      have halg : (r s + ∑ σ, α σ s * n τ σ) * (1 - totalAbundance (n τ) / K) = r s + δf τ := by
        dsimp [δf]; ring
      rwa [halg] at hlog) ((continuousOn_const.add hδ_cont).intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hδ_cont.intervalIntegrable_of_Icc ht), intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm t (r s)] at hftc; linarith
end FiniteStrains
end GrowthFramework

section ForwardInvariance
variable {ι : Type*} [Fintype ι]
/-- Simultaneous convergence of `krinsmanSimLogRate` and `krinsmanSimVel` to `0` as
`totalAbundance (n t) → K` (`K ≠ 0`) with bounded coordinates. -/
theorem tendsto_krinsmanSim_zero_of_totalAbundance {l : Filter ℝ} {r : ι → ℝ} {α : Matrix ι ι ℝ}
    {K : ℝ} {n : ℝ → ι → ℝ} (hK : K ≠ 0) (hbdd : ∃ M : ℝ, ∀ᶠ t in l, ∀ σ, |n t σ| ≤ M)
    (htot : Tendsto (fun t ↦ totalAbundance (n t)) l (𝓝 K)) (s : ι) :
    Tendsto (fun t ↦ krinsmanSimLogRate r α K (n t) s) l (𝓝 0) ∧
    Tendsto (fun t ↦ krinsmanSimVel r α K (n t) s) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd; set B : ℝ := max M 0
  have hB : ∀ᶠ t in l, ∀ σ, |n t σ| ≤ B := hM.mono fun t ht σ ↦ (ht σ).trans (le_max_left M 0)
  have hfac : Tendsto (fun t ↦ |1 - totalAbundance (n t) / K|) l (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ 1 - totalAbundance (n t) / K) l (𝓝 (1 - K / K)) :=
      tendsto_const_nhds.sub (htot.div_const K)
    rw [div_self hK, sub_self] at h1; simpa using h1.abs
  set C₁ : ℝ := |r s| + ∑ σ, |α σ s| * B
  have hlog : Tendsto (fun t ↦ krinsmanSimLogRate r α K (n t) s) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hB.mono fun t ht ↦ ?_)
      (by simpa using hfac.const_mul C₁)
    rw [Real.norm_eq_abs, krinsmanSimLogRate_apply, abs_mul]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    refine (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _).trans (add_le_add_right ?_ _)
    exact Finset.sum_le_sum fun σ _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ht σ) (abs_nonneg _)
  refine ⟨hlog, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hB.mono fun t ht ↦ ?_)
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hlog).const_mul B)
  simp only [Real.norm_eq_abs, krinsmanSimVel_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right (ht s) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
/-- On `n ≥ 0`, `totalAbundance (n t) → K` (`0 < K`) forces all log and linear velocities to `0`. -/
theorem tendsto_krinsmanSim_zero_of_nonneg_totalAbundance {l : Filter ℝ} {r : ι → ℝ}
    {α : Matrix ι ι ℝ} {K : ℝ} {n : ℝ → ι → ℝ} (hK : 0 < K) (hnn : ∀ᶠ t in l, ∀ σ, 0 ≤ n t σ)
    (htot : Tendsto (fun t ↦ totalAbundance (n t)) l (𝓝 K)) (s : ι) :
    Tendsto (fun t ↦ krinsmanSimLogRate r α K (n t) s) l (𝓝 0) ∧
    Tendsto (fun t ↦ krinsmanSimVel r α K (n t) s) l (𝓝 0) := by
  refine tendsto_krinsmanSim_zero_of_totalAbundance hK.ne' ⟨K + 1, ?_⟩ htot s
  refine (hnn.and (htot.eventually (gt_mem_nhds (show K < K + 1 by linarith)))).mono
    fun t ⟨ht_nn, ht_lt⟩ σ ↦ ?_
  rw [abs_of_nonneg (ht_nn σ)]
  have hle : n t σ ≤ totalAbundance (n t) := by
    rw [totalAbundance_def]; exact Finset.single_le_sum (fun σ' _ ↦ ht_nn σ') (Finset.mem_univ σ)
  linarith

private theorem eq_mul_exp_integral_of_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T) {f c : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hc : ContinuousOn c (Icc 0 T))
    (hderiv : ∀ t ∈ Ico 0 T, HasDerivWithinAt f (c t * f t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, f t = f 0 * Real.exp (∫ τ in (0 : ℝ)..t, c τ) := by
  let proj : ℝ → ℝ := fun τ ↦ max 0 (min T τ)
  have hproj_id : ∀ τ ∈ Icc 0 T, proj τ = τ := fun τ hτ ↦ by
    simp only [proj, min_eq_right hτ.2, max_eq_right hτ.1]
  let cExt : ℝ → ℝ := fun τ ↦ c (proj τ)
  have hcExt : Continuous cExt := hc.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  let z : ℝ → ℝ := fun t ↦ f 0 * Real.exp (∫ τ in (0 : ℝ)..t, cExt τ)
  have hz_deriv : ∀ t, HasDerivAt z (cExt t * z t) t := fun t ↦ by
    have hint := intervalIntegral.integral_hasStrictDerivAt_right (hcExt.intervalIntegrable 0 t)
      (hcExt.stronglyMeasurableAtFilter volume (𝓝 t)) hcExt.continuousAt
    convert hint.hasDerivAt.exp.const_mul (f 0) using 1; dsimp [z]; ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hd_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t ↦ f t - z t) (f' := fun t ↦ c t * (f t - z t)) (K := max M 0) (a := 0) (b := T)
    (hf.sub hz_cont.continuousOn) (fun t ht ↦ by
      have hmem : Icc 0 T ∈ 𝓝[≥] t := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio T, isOpen_Iio.mem_nhds ht.2, fun u ⟨hu1, hu2⟩ ↦ ⟨ht.1.trans hu2, hu1.le⟩⟩
      have hct : cExt t = c t := congrArg c (hproj_id t (Ico_subset_Icc_self ht))
      simpa only [mul_sub] using ((hderiv t ht).mono_of_mem_nhdsWithin hmem).fun_sub
        (by simpa only [hct] using (hz_deriv t).hasDerivWithinAt :
          HasDerivWithinAt z (c t * z t) (Ici t) t))
    (by simp [z]) fun t ht ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right
        ((hM t (Ico_subset_Icc_self ht)).trans (le_max_left M 0)) (norm_nonneg _)
  intro t ht
  have hint_eq : (∫ τ in (0 : ℝ)..t, cExt τ) = ∫ τ in (0 : ℝ)..t, c τ :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ; exact congrArg c (hproj_id τ ⟨hτ.1, hτ.2.trans ht.2⟩)
  rw [sub_eq_zero.mp (hd_zero t ht)]; simp only [z, hint_eq]

/-- Duhamel formulas for `n t s` and `totalAbundance (n t) - K` under `krinsmanSimVel`. -/
theorem krinsmanSim_duhamel_formulas {T K : ℝ} {r : ι → ℝ} {α : Matrix ι ι ℝ} {n : ℝ → ι → ℝ}
    (hK : K ≠ 0) (hT : 0 ≤ T) (hcont : ∀ s, ContinuousOn (fun t ↦ n t s) (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ s,
      HasDerivWithinAt (fun τ ↦ n τ s) (krinsmanSimVel r α K (n t) s) (Icc 0 T) t) :
    (∀ t ∈ Icc 0 T, ∀ s,
      n t s = n 0 s * Real.exp (∫ τ in (0 : ℝ)..t, krinsmanSimLogRate r α K (n τ) s)) ∧
    (∀ t ∈ Icc 0 T, totalAbundance (n t) - K = (totalAbundance (n 0) - K) *
      Real.exp (∫ τ in (0 : ℝ)..t, -(∑ s, n τ s * (r s + ∑ σ, α σ s * n τ σ)) / K)) := by
  have htot_cont : ContinuousOn (fun t ↦ totalAbundance (n t)) (Icc 0 T) := by
    simp only [totalAbundance_def]; fun_prop
  refine ⟨fun t ht s ↦ eq_mul_exp_integral_of_hasDerivWithinAt hT (hcont s)
    (by simp only [krinsmanSimLogRate_apply, totalAbundance_def]; fun_prop) (fun τ hτ ↦ by
      simpa only [krinsmanSimVel_apply, krinsmanSimLogRate_apply, mul_comm (n τ s)]
        using hderiv τ (Ico_subset_Icc_self hτ) s) t ht, fun t ht ↦ ?_⟩
  let cTot : ℝ → ℝ := fun τ ↦ -(∑ s, n τ s * (r s + ∑ σ, α σ s * n τ σ)) / K
  have hcTot : ContinuousOn cTot (Icc 0 T) := by dsimp [cTot]; fun_prop
  refine eq_mul_exp_integral_of_hasDerivWithinAt (f := fun u ↦ totalAbundance (n u) - K)
    hT (htot_cont.sub continuousOn_const) hcTot (fun τ hτ ↦ ?_) t ht
  have hsum_deriv : HasDerivWithinAt (fun u ↦ totalAbundance (n u) - K)
      (∑ s, krinsmanSimVel r α K (n τ) s) (Icc 0 T) τ := by
    simp only [totalAbundance_def]
    exact (HasDerivWithinAt.fun_sum fun s _ ↦ hderiv τ (Ico_subset_Icc_self hτ) s).sub_const K
  have halg : (∑ s, krinsmanSimVel r α K (n τ) s) = cTot τ * (totalAbundance (n τ) - K) := by
    have hpull : (∑ s, krinsmanSimVel r α K (n τ) s) =
        (∑ s, n τ s * (r s + ∑ σ, α σ s * n τ σ)) * (1 - totalAbundance (n τ) / K) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [krinsmanSimVel_apply, mul_assoc]
    rw [hpull]; dsimp [cTot]; field_simp [hK]; ring
  rwa [halg] at hsum_deriv
/-- For arbitrary `r` and `α`, any continuous trajectory of `krinsmanSimVel r α K` (`0 < K`) on
`[0, T]` with `n 0 ≥ 0` and `totalAbundance (n 0) ≤ K` preserves `n ≥ 0`, `realSupport`, and
`totalAbundance ≤ K`. -/
theorem krinsmanSim_forward_invariant {T K : ℝ} {r : ι → ℝ} {α : Matrix ι ι ℝ} {n : ℝ → ι → ℝ}
    (hK : 0 < K) (hT : 0 ≤ T) (hcont : ∀ s, ContinuousOn (fun t ↦ n t s) (Icc 0 T))
    (hderiv : ∀ t ∈ Icc 0 T, ∀ s,
      HasDerivWithinAt (fun τ ↦ n τ s) (krinsmanSimVel r α K (n t) s) (Icc 0 T) t)
    (hn0 : ∀ s, 0 ≤ n 0 s) (htot0 : totalAbundance (n 0) ≤ K) :
    (∀ t ∈ Icc 0 T, ∀ s, 0 ≤ n t s) ∧
    (∀ t ∈ Icc 0 T, ∀ s, (n 0 s = 0 ↔ n t s = 0) ∧ (0 < n 0 s ↔ 0 < n t s)) ∧
    (∀ t ∈ Icc 0 T, realSupport (n t) = realSupport (n 0)) ∧
    (∀ t ∈ Icc 0 T, totalAbundance (n t) ≤ K) ∧ (∀ t ∈ Icc 0 T, ∀ s, n t s ∈ Icc 0 K) ∧
    (∀ t ∈ Icc 0 T, 1 - totalAbundance (n t) / K ∈ Icc 0 1) := by
  obtain ⟨hcoord, hgap⟩ := krinsmanSim_duhamel_formulas hK.ne' hT hcont hderiv
  have hnn : ∀ t ∈ Icc 0 T, ∀ s, 0 ≤ n t s := fun t ht s ↦ by
    rw [hcoord t ht s]; exact mul_nonneg (hn0 s) (Real.exp_pos _).le
  have hiff : ∀ t ∈ Icc 0 T, ∀ s, (n 0 s = 0 ↔ n t s = 0) ∧ (0 < n 0 s ↔ 0 < n t s) :=
    fun t ht s ↦ by
      rw [hcoord t ht s]
      exact ⟨⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)⟩,
        ⟨fun h ↦ mul_pos h (Real.exp_pos _), fun h ↦ pos_of_mul_pos_left h (Real.exp_pos _).le⟩⟩
  have hsupp : ∀ t ∈ Icc 0 T, realSupport (n t) = realSupport (n 0) := fun t ht ↦ by
    ext s; simpa only [mem_realSupport] using (hiff t ht s).2.symm
  have hcap : ∀ t ∈ Icc 0 T, totalAbundance (n t) ≤ K := fun t ht ↦ by
    have hle : totalAbundance (n t) - K ≤ 0 := by
      rw [hgap t ht]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htot0) (Real.exp_pos _).le
    linarith
  refine ⟨hnn, hiff, hsupp, hcap, fun t ht s ↦ ⟨hnn t ht s, ?_⟩, fun t ht ↦ ?_⟩
  · have hle : n t s ≤ totalAbundance (n t) := by
      rw [totalAbundance_def]; exact Finset.single_le_sum (fun σ _ ↦ hnn t ht σ) (Finset.mem_univ s)
    exact hle.trans (hcap t ht)
  · have htot_nn : 0 ≤ totalAbundance (n t) := by
      rw [totalAbundance_def]; exact Finset.sum_nonneg fun σ _ ↦ hnn t ht σ
    exact ⟨sub_nonneg.mpr ((div_le_one hK).mpr (hcap t ht)),
      sub_le_self 1 (div_nonneg htot_nn hK.le)⟩
end ForwardInvariance

section MarinoCounterexamples
/-- Explicit two-strain logistic trajectory `t ↦ K / (1 + exp (-r_s * t))`. -/
def indepLogisticHalfCapTraj (r : Fin 2 → ℝ) (K t : ℝ) (s : Fin 2) : ℝ :=
  K / (1 + Real.exp (-(r s * t)))
@[simp, grind =] theorem indepLogisticHalfCapTraj_apply (r : Fin 2 → ℝ) (K t : ℝ) (s : Fin 2) :
    indepLogisticHalfCapTraj r K t s = K / (1 + Real.exp (-(r s * t))) := (rfl)
/-- Starting at `(K / 2, K / 2)` (`totalAbundance = K`), `indepLogisticHalfCapTraj` solves
`indepLogisticVel r (fun _ ↦ K)` yet has `totalAbundance > K` for every `t > 0`. -/
theorem indepLogistic_counterexample {r : Fin 2 → ℝ} {K : ℝ} (hK : 0 < K) (hr0 : 0 < r 0)
    (hr1 : 0 < r 1) : let n := indepLogisticHalfCapTraj r K
    (∀ t s, HasDerivAt (fun τ ↦ n τ s) (indepLogisticVel r (fun _ ↦ K) (n t) s) t) ∧
    n 0 0 = K / 2 ∧ n 0 1 = K / 2 ∧ totalAbundance (n 0) = K ∧
    HasDerivAt (fun τ ↦ totalAbundance (n τ)) ((r 0 + r 1) * K / 4) 0 ∧
    0 < (r 0 + r 1) * K / 4 ∧ ∀ t > 0, K < totalAbundance (n t) := by
  intro n; have hden_pos : ∀ t s, 0 < 1 + Real.exp (-(r s * t)) := fun t s ↦ by positivity
  have hsol : ∀ t s, HasDerivAt (fun τ ↦ n τ s) (indepLogisticVel r (fun _ ↦ K) (n t) s) t := by
    intro t s
    have hlin : HasDerivAt (fun τ ↦ -(r s * τ)) (-r s) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (r s)).fun_neg
    have hdiv := (hasDerivAt_const t K).div (by simpa using hlin.exp.const_add 1 :
      HasDerivAt (fun τ ↦ 1 + Real.exp (-(r s * τ))) (Real.exp (-(r s * t)) * (-r s)) t)
      (hden_pos t s).ne'
    have halg : (0 * (1 + Real.exp (-(r s * t))) - K * (Real.exp (-(r s * t)) * (-r s))) /
        (1 + Real.exp (-(r s * t))) ^ 2 = indepLogisticVel r (fun _ ↦ K) (n t) s := by
      simp only [n, indepLogisticHalfCapTraj_apply, indepLogisticVel_apply]
      have hd := (hden_pos t s).ne'; field_simp [hK.ne', hd]; ring
    rwa [halg] at hdiv
  have hn0 : ∀ s, n 0 s = K / 2 := fun s ↦ by
    simp only [n, indepLogisticHalfCapTraj_apply, mul_zero, neg_zero, Real.exp_zero]; ring
  have htot0 : totalAbundance (n 0) = K := by
    rw [totalAbundance_def, Fin.sum_univ_two, hn0 0, hn0 1]; ring
  have htot_deriv : HasDerivAt (fun τ ↦ totalAbundance (n τ)) ((r 0 + r 1) * K / 4) 0 := by
    have hsum : HasDerivAt (fun τ ↦ totalAbundance (n τ))
        (∑ s : Fin 2, indepLogisticVel r (fun _ ↦ K) (n 0) s) 0 := by
      simp only [totalAbundance_def]; exact HasDerivAt.fun_sum fun s _ ↦ hsol 0 s
    have halg : (∑ s : Fin 2, indepLogisticVel r (fun _ ↦ K) (n 0) s) = (r 0 + r 1) * K / 4 := by
      rw [Fin.sum_univ_two, indepLogisticVel_apply, indepLogisticVel_apply, hn0 0, hn0 1]
      field_simp [hK.ne']; ring
    rwa [halg] at hsum
  refine ⟨hsol, hn0 0, hn0 1, htot0, htot_deriv, by positivity, fun t ht ↦ ?_⟩
  have hhalf : ∀ s : Fin 2, 0 < r s → K / 2 < n t s := fun s hrs ↦ by
    dsimp [n, indepLogisticHalfCapTraj]
    have hexp_lt : Real.exp (-(r s * t)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact div_lt_div_of_pos_left hK (hden_pos t s) (by linarith)
  rw [totalAbundance_def, Fin.sum_univ_two]; linarith [hhalf 0 hr0, hhalf 1 hr1]
/-- At `n₀ = ![K / 2, K / 2]` (`totalAbundance n₀ = K`) with `0 < α σ s` and `0 ≤ r s`, both
Marino models yield positive aggregate velocity and exceed `K` for small `t > 0`. -/
theorem marinoModels_counterexample {r : Fin 2 → ℝ} {α : Matrix (Fin 2) (Fin 2) ℝ} {K : ℝ}
    (hK : 0 < K) (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) (hα : ∀ σ s, 0 < α σ s) :
    let n₀ : Fin 2 → ℝ := ![K / 2, K / 2]
    totalAbundance n₀ = K ∧ 0 < (∑ s, n₀ s * marinoModelLogRate r α K n₀ s) ∧
    0 < (∑ s, n₀ s * marinoImprovedLogRate r α K n₀ s) ∧
    ∀ n : ℝ → Fin 2 → ℝ, n 0 = n₀ →
      (∀ s, HasDerivAt (fun t ↦ n t s) (n 0 s * marinoImprovedLogRate r α K (n 0) s) 0) →
      ∀ᶠ t in 𝓝[>] 0, K < totalAbundance (n t) := by
  intro n₀; have hn0_val : ∀ s : Fin 2, n₀ s = K / 2 := fun s ↦ by fin_cases s <;> rfl
  have htot0 : totalAbundance n₀ = K := by
    rw [totalAbundance_def, Fin.sum_univ_two, hn0_val 0, hn0_val 1]; ring
  have hhalf_pos : 0 < K / 2 := half_pos hK
  have hint_pos : ∀ s : Fin 2, 0 < ∑ σ : Fin 2, α σ s * n₀ σ := fun s ↦ by
    rw [Fin.sum_univ_two, hn0_val 0, hn0_val 1]; have := hα 0 s; have := hα 1 s; positivity
  have hdiv : K / 2 / K = 1 / 2 := by field_simp [hK.ne']
  have h1 : 0 < ∑ s : Fin 2, n₀ s * marinoModelLogRate r α K n₀ s := by
    rw [Fin.sum_univ_two]
    have hm0 : 0 < n₀ 0 * marinoModelLogRate r α K n₀ 0 := by
      rw [marinoModelLogRate_apply, hn0_val 0, hdiv]
      exact mul_pos hhalf_pos (by nlinarith [hint_pos 0])
    have hm1 : 0 < n₀ 1 * marinoModelLogRate r α K n₀ 1 := by
      rw [marinoModelLogRate_apply, hn0_val 1, hdiv]
      exact mul_pos hhalf_pos (by nlinarith [hint_pos 1])
    linarith
  have h2 : 0 < ∑ s : Fin 2, n₀ s * marinoImprovedLogRate r α K n₀ s := by
    rw [Fin.sum_univ_two]
    have hi : ∀ s : Fin 2, 0 < n₀ s * marinoImprovedLogRate r α K n₀ s := fun s ↦ by
      rw [marinoImprovedLogRate_apply, htot0, div_self hK.ne', sub_self, mul_zero, zero_add,
        hn0_val s]
      exact mul_pos hhalf_pos (hint_pos s)
    linarith [hi 0, hi 1]
  refine ⟨htot0, h1, h2, fun n hn hderiv ↦ ?_⟩
  have hsum_deriv : HasDerivAt (fun t ↦ totalAbundance (n t))
      (∑ s, n₀ s * marinoImprovedLogRate r α K n₀ s) 0 := by
    simp only [totalAbundance_def]; simpa only [hn] using HasDerivAt.fun_sum fun s _ ↦ hderiv s
  refine ((hsum_deriv.tendsto_slope_zero_right.eventually (lt_mem_nhds h2)).and
    self_mem_nhdsWithin).mono fun t ⟨ht_slope, ht_pos⟩ ↦ ?_
  have ht_pos' : (0 : ℝ) < t := ht_pos
  simp only [zero_add, smul_eq_mul, hn, htot0] at ht_slope
  linarith [pos_of_mul_pos_right ht_slope (inv_nonneg.mpr ht_pos'.le)]
end MarinoCounterexamples

/-! ### 2. Discretized Nutrient-Limited Simulation, `fixSigns`, Relic DNA & Spike-In PCR -/

section SimulationStepAndFixSigns
@[simp] private theorem realSign_eq_neg_one_iff {x : ℝ} : realSign x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realSign_of_neg hx, hx]
  · simp
  · rw [realSign_of_pos hx]; constructor <;> intro h <;> linarith
/-- Sign-correction factor `fixSigns x y` (`-1` when both arguments are negative, `1` otherwise). -/
def fixSigns (x y : ℝ) : ℝ :=
  if realSign x = -1 ∧ realSign y = -1 then -realSign x * realSign y else 1
@[simp, grind =] theorem fixSigns_eq_ite (x y : ℝ) :
    fixSigns x y = if x < 0 ∧ y < 0 then -1 else 1 := by
  rw [fixSigns]; simp only [realSign_eq_neg_one_iff]; split_ifs with h
  · rw [realSign_of_neg h.1, realSign_of_neg h.2]; ring
  · rfl
/-- Symmetry of `fixSigns`. -/
theorem fixSigns_symm (x y : ℝ) : fixSigns x y = fixSigns y x := by
  simp only [fixSigns_eq_ite, and_comm]
/-- When `0 ≤ y`, `fixSigns x y = 1`. -/
theorem fixSigns_of_nonneg_right (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : fixSigns x y = 1 := by
  rw [fixSigns_eq_ite]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hy h.2)
/-- Below carrying capacity (`h ≤ K`), `fixSigns g (K - h) = 1`. -/
theorem fixSigns_sub_of_le (g : ℝ) {h K : ℝ} (hh : h ≤ K) : fixSigns g (K - h) = 1 :=
  fixSigns_of_nonneg_right g (sub_nonneg.mpr hh)
/-- Piecewise-smooth product identity `fixSigns x y * x * y = x * y - 2 * (min x 0 * min y 0)`. -/
theorem fixSigns_mul_mul_eq (x y : ℝ) :
    fixSigns x y * x * y = x * y - 2 * (min x 0 * min y 0) := by
  rw [fixSigns_eq_ite]; split_ifs with h
  · rw [min_eq_left h.1.le, min_eq_left h.2.le]; ring
  · push Not at h; rcases le_or_gt 0 x with hx | hx
    · rw [min_eq_right hx]; ring
    · rw [min_eq_right (h hx)]; ring
/-- Two-variable rate kernel `fixSigns g (K - h) * g * (1 - h / K)`. -/
def signFixedRateKernel (K : ℝ) (p : ℝ × ℝ) : ℝ := fixSigns p.1 (K - p.2) * p.1 * (1 - p.2 / K)
@[simp, grind =] theorem signFixedRateKernel_apply (K : ℝ) (p : ℝ × ℝ) :
    signFixedRateKernel K p = fixSigns p.1 (K - p.2) * p.1 * (1 - p.2 / K) := (rfl)
/-- For `0 < K < h` and `g < 0`, `g * (1 - h / K) > 0` while `signFixedRateKernel K (g, h) < 0`. -/
theorem signFixedRateKernel_neg_of_neg_of_gt {K g h : ℝ} (hK : 0 < K) (hg : g < 0) (hh : K < h) :
    0 < g * (1 - h / K) ∧ signFixedRateKernel K (g, h) < 0 := by
  have hpos : 0 < g * (1 - h / K) := mul_pos_of_neg_of_neg hg (sub_neg.mpr ((one_lt_div hK).mpr hh))
  have hfix : fixSigns g (K - h) = -1 := by
    rw [fixSigns_eq_ite]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨hg, sub_neg.mpr hh⟩)
  exact ⟨hpos, by rw [signFixedRateKernel_apply, hfix]; linarith⟩
/-- Global continuity of `signFixedRateKernel K` on all of `ℝ × ℝ` (`K ≠ 0`). -/
theorem continuous_signFixedRateKernel {K : ℝ} (hK : K ≠ 0) :
    Continuous (signFixedRateKernel K) := by
  have heq : signFixedRateKernel K = fun p : ℝ × ℝ ↦
      (p.1 * (K - p.2) - 2 * (min p.1 0 * min (K - p.2) 0)) / K := by
    ext p; have hdiv : 1 - p.2 / K = (K - p.2) / K := by field_simp [hK]
    rw [signFixedRateKernel_apply, hdiv, ← mul_div_assoc, fixSigns_mul_mul_eq]
  rw [heq]; fun_prop
/-- `C^∞` smoothness of `signFixedRateKernel K` off `{q | q.1 = 0 ∨ q.2 = K}`. -/
theorem contDiffAt_signFixedRateKernel (K : ℝ) {p : ℝ × ℝ}
    (hp : p ∉ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = K}) :
    ContDiffAt ℝ (⊤ : ℕ∞) (signFixedRateKernel K) p := by
  have hp1 : p.1 ≠ 0 := fun h ↦ hp (Or.inl h); have hp2 : p.2 ≠ K := fun h ↦ hp (Or.inr h)
  by_cases hneg : p.1 < 0 ∧ K < p.2
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 < 0 ∧ K < q.2} :=
      (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd)
    have hev : signFixedRateKernel K =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ -q.1 * (1 - q.2 / K) := by
      filter_upwards [hopen.mem_nhds hneg] with q hq
      rw [signFixedRateKernel_apply, fixSigns_eq_ite,
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨hq.1, sub_neg.mpr hq.2⟩)]; ring
    exact ((contDiff_fst.neg.mul
      (contDiff_const.sub (contDiff_snd.div_const K))).contDiffAt).congr_of_eventuallyEq hev
  · have hpos_or : 0 < p.1 ∨ p.2 < K := (lt_or_gt_of_ne hp1).elim
      (fun h1 ↦ Or.inr (lt_of_le_of_ne (not_lt.mp fun h2 ↦ hneg ⟨h1, h2⟩) hp2)) Or.inl
    have hopen : IsOpen {q : ℝ × ℝ | 0 < q.1 ∨ q.2 < K} :=
      (isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_snd continuous_const)
    have hev : signFixedRateKernel K =ᶠ[𝓝 p] fun q : ℝ × ℝ ↦ q.1 * (1 - q.2 / K) := by
      filter_upwards [hopen.mem_nhds hpos_or] with q hq
      have hfix : fixSigns q.1 (K - q.2) = 1 := by
        rw [fixSigns_eq_ite]; refine ite_eq_right_iff.mpr fun hn ↦ False.elim ?_
        rcases hq with hq' | hq' <;> linarith [hn.1, hn.2]
      rw [signFixedRateKernel_apply, hfix]; ring
    exact ((contDiff_fst.mul
      (contDiff_const.sub (contDiff_snd.div_const K))).contDiffAt).congr_of_eventuallyEq hev
/-- Planar Lebesgue measure zero of the singular locus `{p : ℝ × ℝ | p.1 = 0 ∨ p.2 = K}`. -/
theorem volume_signFixedSingularSet_eq_zero (K : ℝ) :
    volume {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = K} = 0 := by
  have hsub : {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = K} ⊆
      (({0} : Set ℝ) ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ ({K} : Set ℝ)) :=
    fun ⟨_, _⟩ h ↦ h.elim (fun hx ↦ Or.inl ⟨hx, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton]; simp

/-- Almost-everywhere `C^∞` smoothness of `signFixedRateKernel K` on `ℝ × ℝ`
(`simulation.tex:90`). -/
theorem ae_contDiffAt_signFixedRateKernel (K : ℝ) :
    ∀ᵐ p ∂volume, ContDiffAt ℝ (⊤ : ℕ∞) (signFixedRateKernel K) p :=
  Filter.Eventually.mono (compl_mem_ae_iff.mpr (volume_signFixedSingularSet_eq_zero K))
    fun _ hp ↦ contDiffAt_signFixedRateKernel K hp

variable {ι : Type*} [Fintype ι] (r : ι → ℝ) (α : Matrix ι ι ℝ)
/-- Discretized stochastic nutrient-limited Euler-Maruyama update. -/
def simEulerStep (K dt : ℝ) (n ε : ι → ℝ) : ι → ℝ := fun s ↦ if n s = 0 then 0
  else n s * Real.exp ((dt * (r s + ∑ σ, α σ s * n σ) + ε s) * ((K - totalAbundance n) / K))
@[simp, grind =] theorem simEulerStep_apply (K dt : ℝ) (n ε : ι → ℝ) (s : ι) :
    simEulerStep r α K dt n ε s = if n s = 0 then 0
      else n s * Real.exp ((dt * (r s + ∑ σ, α σ s * n σ) + ε s) *
        ((K - totalAbundance n) / K)) := (rfl)
/-- Sign-fixed stochastic nutrient-limited Euler-Maruyama update. -/
def signFixedSimEulerStep (K dt : ℝ) (n ε : ι → ℝ) : ι → ℝ := fun s ↦ if n s = 0 then 0
  else n s * Real.exp (fixSigns (r s + ∑ σ, α σ s * n σ) (K - totalAbundance n) *
    (dt * (r s + ∑ σ, α σ s * n σ) + ε s) * ((K - totalAbundance n) / K))
@[simp, grind =] theorem signFixedSimEulerStep_apply (K dt : ℝ) (n ε : ι → ℝ) (s : ι) :
    signFixedSimEulerStep r α K dt n ε s = if n s = 0 then 0
      else n s * Real.exp (fixSigns (r s + ∑ σ, α σ s * n σ) (K - totalAbundance n) *
        (dt * (r s + ∑ σ, α σ s * n σ) + ε s) * ((K - totalAbundance n) / K)) := (rfl)
/-- Piecewise log-ratio increment of `signFixedSimEulerStep`. -/
theorem log_signFixedSimEulerStep_sub_log (K dt : ℝ) (n ε : ι → ℝ) (s : ι) :
    Real.log (signFixedSimEulerStep r α K dt n ε s) - Real.log (n s) =
      if n s = 0 then 0 else fixSigns (r s + ∑ σ, α σ s * n σ) (K - totalAbundance n) *
        (dt * (r s + ∑ σ, α σ s * n σ) + ε s) * ((K - totalAbundance n) / K) := by
  rw [signFixedSimEulerStep_apply]; split_ifs with h
  · rw [h, sub_self]
  · rw [Real.log_mul h (Real.exp_ne_zero _), Real.log_exp]; ring
/-- On `totalAbundance n ≤ K`, `signFixedSimEulerStep` agrees identically with `simEulerStep`. -/
theorem signFixedSimEulerStep_eq_simEulerStep_of_le (K dt : ℝ) {n : ι → ℝ}
    (hn : totalAbundance n ≤ K) (ε : ι → ℝ) :
    signFixedSimEulerStep r α K dt n ε = simEulerStep r α K dt n ε := by
  ext s
  simp only [signFixedSimEulerStep_apply, simEulerStep_apply, fixSigns_sub_of_le _ hn, one_mul]
/-- Sign-fixed continuous-time simulation velocity. -/
def signFixedSimVel (K : ℝ) (n : ι → ℝ) (s : ι) : ℝ :=
  n s * signFixedRateKernel K (r s + ∑ σ, α σ s * n σ, totalAbundance n)
@[simp, grind =] theorem signFixedSimVel_apply (K : ℝ) (n : ι → ℝ) (s : ι) :
    signFixedSimVel r α K n s = n s * (fixSigns (r s + ∑ σ, α σ s * n σ) (K - totalAbundance n) *
      (r s + ∑ σ, α σ s * n σ) * (1 - totalAbundance n / K)) := (rfl)
/-- Global continuity of `signFixedSimVel r α K` on `ι → ℝ` (`K ≠ 0`). -/
theorem continuous_signFixedSimVel {K : ℝ} (hK : K ≠ 0) : Continuous (signFixedSimVel r α K) := by
  refine continuous_pi fun s ↦ ?_
  refine (continuous_apply s).mul ((continuous_signFixedRateKernel hK).comp ?_)
  refine Continuous.prodMk (by fun_prop) ?_; rw [funext totalAbundance_def]; fun_prop
end SimulationStepAndFixSigns

section RelicDnaAndCopyNumber
variable {ι : Type*}
/-- Per-step observed 16S read update `R_s + max (B_s * (N_next_s - N_curr_s)) 0`. -/
def readsStep (B R N_curr N_next : ι → ℝ) : ι → ℝ :=
  fun s ↦ R s + max (B s * (N_next s - N_curr s)) 0
@[simp, grind =] theorem readsStep_apply (B R N_curr N_next : ι → ℝ) (s : ι) :
    readsStep B R N_curr N_next s = R s + max (B s * (N_next s - N_curr s)) 0 := (rfl)
/-- Monotonicity `R s ≤ readsStep B R N_curr N_next s` reflecting persistence of relic DNA. -/
theorem le_readsStep (B R N_curr N_next : ι → ℝ) (s : ι) : R s ≤ readsStep B R N_curr N_next s :=
  le_add_of_nonneg_right (le_max_right _ _)
/-- Cumulative read trajectory formula over `T` discrete simulation steps. -/
theorem readsTrajectory_eq {B : ι → ℝ} {R N : ℕ → ι → ℝ}
    (hstep : ∀ k, R (k + 1) = readsStep B (R k) (N k) (N (k + 1))) (T : ℕ) (s : ι) :
    R T s = R 0 s + ∑ k ∈ Finset.range T, max (B s * (N (k + 1) s - N k s)) 0 := by
  induction T with
  | zero => simp
  | succ T ih => rw [hstep T, readsStep_apply, ih, Finset.sum_range_succ, add_assoc]
/-- Discrete Jordan decomposition of scaled living-cell change and non-negative relic-DNA reads. -/
theorem readsTrajectory_relicDna_decomposition {B : ι → ℝ} {R N : ℕ → ι → ℝ}
    (hstep : ∀ k, R (k + 1) = readsStep B (R k) (N k) (N (k + 1))) (T : ℕ) (s : ι) :
    B s * (N T s - N 0 s) = (∑ k ∈ Finset.range T, max (B s * (N (k + 1) s - N k s)) 0) -
      (∑ k ∈ Finset.range T, max (-(B s * (N (k + 1) s - N k s))) 0) ∧
    R T s - (R 0 s + B s * (N T s - N 0 s)) =
      ∑ k ∈ Finset.range T, max (-(B s * (N (k + 1) s - N k s))) 0 ∧
    0 ≤ R T s - (R 0 s + B s * (N T s - N 0 s)) := by
  have hjordan : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · rw [max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le), zero_sub, neg_neg]
  have h1 : B s * (N T s - N 0 s) = (∑ k ∈ Finset.range T, max (B s * (N (k + 1) s - N k s)) 0) -
      (∑ k ∈ Finset.range T, max (-(B s * (N (k + 1) s - N k s))) 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun k ↦ N k s), Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (hjordan _).symm
  have h2 : R T s - (R 0 s + B s * (N T s - N 0 s)) =
      ∑ k ∈ Finset.range T, max (-(B s * (N (k + 1) s - N k s))) 0 := by
    rw [readsTrajectory_eq hstep T s, h1]; ring
  exact ⟨h1, h2, h2 ▸ Finset.sum_nonneg fun k _ ↦ le_max_right _ _⟩
/-- Continuous-time integral Jordan decomposition of `n t s - n 0 s` for `C¹` `n`. -/
theorem integral_deriv_jordan_decomposition {n : ℝ → ι → ℝ} {s : ι} {t : ℝ}
    (hC1 : ContDiff ℝ 1 (fun u ↦ n u s)) :
    n t s - n 0 s = ∫ τ in (0 : ℝ)..t, deriv (fun u ↦ n u s) τ ∧
    (∫ τ in (0 : ℝ)..t, deriv (fun u ↦ n u s) τ) =
      (∫ τ in (0 : ℝ)..t, max (deriv (fun u ↦ n u s) τ) 0) -
        ∫ τ in (0 : ℝ)..t, max (-deriv (fun u ↦ n u s) τ) 0 := by
  let g := fun u ↦ n u s; have hg_cont : Continuous (deriv g) := hC1.continuous_deriv le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ (hC1.differentiable one_ne_zero τ).hasDerivAt)
    (hg_cont.intervalIntegrable (μ := volume) 0 t)
  have hpos_int : IntervalIntegrable (fun τ ↦ max (deriv g τ) 0) volume 0 t :=
    (hg_cont.max continuous_const).intervalIntegrable 0 t
  have hneg_int : IntervalIntegrable (fun τ ↦ max (-deriv g τ) 0) volume 0 t :=
    (hg_cont.neg.max continuous_const).intervalIntegrable 0 t
  refine ⟨hftc.symm, ?_⟩; rw [← intervalIntegral.integral_sub hpos_int hneg_int]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rcases le_or_gt 0 (deriv g τ) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]
/-- Living ratio `2` vs 16S read ratio `2 / 3` for `N = ![2, 1]` and copy numbers `B = ![1, 3]`. -/
theorem copyNumber_ratio_distortion :
    let N : Fin 2 → ℝ := ![2, 1]; let B : Fin 2 → ℝ := ![1, 3]
    N 0 / N 1 = 2 ∧ (B 0 * N 0) / (B 1 * N 1) = 2 / 3 := by norm_num
/-- Post-merging droplet read profiles obtained by merging `m` disjoint droplet pairs. -/
def mergedDropletReads {δ : Type*} [Fintype δ] [DecidableEq δ] {m : ℕ}
    (u v : Fin m ↪ δ) (R : δ → ι → ℝ) :
    (↥(Finset.univ \ (Finset.univ.image u ∪ Finset.univ.image v)) ⊕ Fin m) → ι → ℝ :=
  Sum.elim (fun d ↦ R d.1) (fun i ↦ R (u i) + R (v i))
/-- Merging `m` disjoint droplet pairs reduces droplet count by `m` and conserves total reads. -/
theorem mergedDropletReads_card_and_sum {δ : Type*} [Fintype δ] [DecidableEq δ] {m : ℕ}
    {u v : Fin m ↪ δ} (hdisj : Disjoint (Finset.univ.image u) (Finset.univ.image v))
    (R : δ → ι → ℝ) (s : ι) :
    Fintype.card (↥(Finset.univ \ (Finset.univ.image u ∪ Finset.univ.image v)) ⊕ Fin m) + m =
      Fintype.card δ ∧ (∑ x, mergedDropletReads u v R x s) = ∑ d : δ, R d s := by
  set U : Finset δ := Finset.univ.image u; set V : Finset δ := Finset.univ.image v
  set W : Finset δ := Finset.univ \ (U ∪ V); have hsub : U ∪ V ⊆ Finset.univ := Finset.subset_univ _
  have hUV_card : (U ∪ V).card = m + m := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ u.injective,
      Finset.card_image_of_injective _ v.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
      Finset.card_sdiff_of_subset hsub, Finset.card_univ, hUV_card]
    have hle : m + m ≤ Fintype.card δ := by
      rw [← hUV_card, ← Finset.card_univ]; exact Finset.card_le_card hsub
    omega
  · rw [Fintype.sum_sum_type]
    simp only [mergedDropletReads, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_add_distrib]
    rw [Finset.sum_coe_sort W (fun d ↦ R d s),
      ← Finset.sum_image (f := fun d ↦ R d s) (fun _ _ _ _ h ↦ u.injective h),
      ← Finset.sum_image (f := fun d ↦ R d s) (fun _ _ _ _ h ↦ v.injective h),
      ← Finset.sum_union hdisj, ← Finset.sum_union Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hsub]
end RelicDnaAndCopyNumber

section PcrAndSpikeIn
variable {ι : Type*}
/-- PCR-amplified read vector `A_s = a * ξ_s * R_s`. -/
def pcrAmplifiedReads (a : ℝ) (ξ R : ι → ℝ) : ι → ℝ := fun s ↦ a * ξ s * R s
@[simp, grind =] theorem pcrAmplifiedReads_apply (a : ℝ) (ξ R : ι → ℝ) (s : ι) :
    pcrAmplifiedReads a ξ R s = a * ξ s * R s := (rfl)
/-- Spike-in normalized read vector `O_s = A_s / (a * ξ_M * M)`. -/
def spikeInNormalizedReads (a ξM M : ℝ) (A : ι → ℝ) : ι → ℝ := fun s ↦ A s / (a * ξM * M)
@[simp, grind =] theorem spikeInNormalizedReads_apply (a ξM M : ℝ) (A : ι → ℝ) (s : ι) :
    spikeInNormalizedReads a ξM M A s = A s / (a * ξM * M) := (rfl)
/-- Exact cancellation of shared droplet factor `a ≠ 0` under spike-in normalization. -/
theorem spikeInNormalizedReads_pcrAmplifiedReads {a : ℝ} (ha : a ≠ 0) (ξM M : ℝ) (ξ R : ι → ℝ)
    (s : ι) :
    spikeInNormalizedReads a ξM M (pcrAmplifiedReads a ξ R) s = (ξ s / (ξM * M)) * R s := by
  rw [spikeInNormalizedReads_apply, pcrAmplifiedReads_apply]
  calc (a * ξ s * R s) / (a * ξM * M) = (a * (ξ s * R s)) / (a * (ξM * M)) := by ring_nf
    _ = (ξ s * R s) / (ξM * M) := mul_div_mul_left _ _ ha
    _ = (ξ s / (ξM * M)) * R s := by ring
/-- Reciprocal expectation inequality `1 ≤ (∫ M ∂μ) * (∫ M⁻¹ ∂μ)` for a.e.-positive `M`. -/
theorem one_le_integral_mul_integral_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : Ω → ℝ} (hpos : ∀ᵐ ω ∂μ, 0 < M ω) (hM : Integrable M μ)
    (hMinv : Integrable (fun ω ↦ (M ω)⁻¹) μ) :
    1 ≤ (∫ ω, M ω ∂μ) * (∫ ω, (M ω)⁻¹ ∂μ) := by
  set c : ℝ := ∫ ω, M ω ∂μ
  have hc_pos : 0 < c := by
    rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hM]
    have hsub : (Function.support M)ᶜ ⊆ {ω | ¬ 0 < M ω} := fun _ hω hlt ↦ hω (ne_of_gt hlt)
    have hcompl : μ (Function.support M)ᶜ = 0 := measure_mono_null hsub (ae_iff.mp hpos)
    have huniv := measure_univ_le_add_compl (μ := μ) (Function.support M)
    rw [measure_univ, hcompl, add_zero] at huniv; exact zero_lt_one.trans_le huniv
  have hae : (fun _ : Ω ↦ (2 : ℝ)) ≤ᵐ[μ] fun ω ↦ c⁻¹ * M ω + c * (M ω)⁻¹ :=
    hpos.mono fun ω hω ↦ by
      have hsq : 0 ≤ (M ω - c) ^ 2 / (c * M ω) := by positivity
      have hid : c⁻¹ * M ω + c * (M ω)⁻¹ - 2 = (M ω - c) ^ 2 / (c * M ω) := by
        field_simp [hc_pos.ne', hω.ne']; ring
      linarith
  have hint := integral_mono_ae (integrable_const (2 : ℝ))
    ((hM.const_mul c⁻¹).fun_add (hMinv.const_mul c)) hae
  rw [integral_const, probReal_univ, one_smul, integral_add (hM.const_mul c⁻¹) (hMinv.const_mul c),
    integral_const_mul, integral_const_mul] at hint
  linarith [inv_mul_cancel₀ hc_pos.ne']
/-- Spike-in bound `R_s ≤ (∫ M ∂μ) * (∫ O_s ∂μ)` under independence with `𝔼[ξ_s] = 1` and
`𝔼[ξ_M] ≤ 1`. -/
theorem le_integral_spikeInNormalizedReads {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a ξM M : Ω → ℝ} {ξ : Ω → ι → ℝ} {R : ι → ℝ} {s : ι} (hR : 0 ≤ R s)
    (ha : ∀ᵐ ω ∂μ, a ω ≠ 0) (hξM_pos : ∀ᵐ ω ∂μ, 0 < ξM ω) (hM_pos : ∀ᵐ ω ∂μ, 0 < M ω)
    (hξs_int : Integrable (fun ω ↦ ξ ω s) μ) (hξM_int : Integrable ξM μ)
    (hξMinv_int : Integrable (fun ω ↦ (ξM ω)⁻¹) μ) (hM_int : Integrable M μ)
    (hMinv_int : Integrable (fun ω ↦ (M ω)⁻¹) μ)
    (hind₁ : IndepFun (fun ω ↦ ξ ω s) (fun ω ↦ (ξM ω)⁻¹ * (M ω)⁻¹) μ)
    (hind₂ : IndepFun (fun ω ↦ (ξM ω)⁻¹) (fun ω ↦ (M ω)⁻¹) μ)
    (hE_ξs : ∫ ω, ξ ω s ∂μ = 1) (hE_ξM : ∫ ω, ξM ω ∂μ ≤ 1) :
    R s ≤ (∫ ω, M ω ∂μ) *
      ∫ ω, spikeInNormalizedReads (a ω) (ξM ω) (M ω) (pcrAmplifiedReads (a ω) (ξ ω) R) s ∂μ := by
  have hcongr : (∫ ω, spikeInNormalizedReads (a ω) (ξM ω) (M ω)
        (pcrAmplifiedReads (a ω) (ξ ω) R) s ∂μ) =
      (∫ ω, ξ ω s * ((ξM ω)⁻¹ * (M ω)⁻¹) ∂μ) * R s := by
    rw [← integral_mul_const]; refine integral_congr_ae (ha.mono fun ω hω ↦ ?_)
    dsimp only; rw [spikeInNormalizedReads_pcrAmplifiedReads hω]; ring
  have hprod₁ : (∫ ω, ξ ω s * ((ξM ω)⁻¹ * (M ω)⁻¹) ∂μ) =
      (∫ ω, ξ ω s ∂μ) * ∫ ω, (ξM ω)⁻¹ * (M ω)⁻¹ ∂μ :=
    hind₁.integral_mul_eq_mul_integral hξs_int.1 (hξMinv_int.1.mul hMinv_int.1)
  have hprod₂ : (∫ ω, (ξM ω)⁻¹ * (M ω)⁻¹ ∂μ) = (∫ ω, (ξM ω)⁻¹ ∂μ) * ∫ ω, (M ω)⁻¹ ∂μ :=
    hind₂.integral_mul_eq_mul_integral hξMinv_int.1 hMinv_int.1
  have h1_M := one_le_integral_mul_integral_inv hM_pos hM_int hMinv_int
  have h1_ξM := one_le_integral_mul_integral_inv hξM_pos hξM_int hξMinv_int
  have hξMinv_nn : 0 ≤ ∫ ω, (ξM ω)⁻¹ ∂μ :=
    integral_nonneg_of_ae (hξM_pos.mono fun _ h ↦ inv_nonneg.mpr h.le)
  rw [hcongr, hprod₁, hprod₂, hE_ξs, one_mul]
  have hprod : 1 ≤ (∫ ω, (ξM ω)⁻¹ ∂μ) * ((∫ ω, M ω ∂μ) * ∫ ω, (M ω)⁻¹ ∂μ) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) h1_M
  calc R s = 1 * R s := (one_mul _).symm
    _ ≤ ((∫ ω, (ξM ω)⁻¹ ∂μ) * ((∫ ω, M ω ∂μ) * ∫ ω, (M ω)⁻¹ ∂μ)) * R s :=
        mul_le_mul_of_nonneg_right hprod hR
    _ = (∫ ω, M ω ∂μ) * (((∫ ω, (ξM ω)⁻¹ ∂μ) * ∫ ω, (M ω)⁻¹ ∂μ) * R s) := by ring
end PcrAndSpikeIn

/-! ### 3. Pseudo-Longitudinal Conditional Expectation & OLS Interaction Estimator -/

section ConditionalExpectationTransitions
private theorem integrable_and_integral_finset_sum {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ u, Integrable (f a) μ) :
    Integrable (fun ω ↦ ∑ a ∈ u, f a ω) μ ∧
      (∫ ω, ∑ a ∈ u, f a ω ∂μ) = ∑ a ∈ u, ∫ ω, f a ω ∂μ := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    have h1 := hf a (Finset.mem_insert_self a u)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp only [Finset.sum_insert ha]; exact ⟨h1.fun_add h2.1, by rw [integral_add h1 h2.1, h2.2]⟩

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  (r : ι → ℝ) (α : Matrix ι ι ℝ)

/-- Sub-event conditional expectation linearity across `glvDiscreteStep` when `𝔼[ε_s | E] = 0`. -/
theorem condExp_log_glvStep_sub {E : Set Ω} (hEm : MeasurableSet E) (hE : μ E ≠ 0)
    {N_prev N_curr ε : Ω → ι → ℝ} {s : ι} (hpos : ∀ ω ∈ E, 0 < N_prev ω s)
    (hstep : ∀ ω ∈ E, N_curr ω = glvDiscreteStep r α (N_prev ω) (ε ω))
    (hc : Integrable (fun ω ↦ Real.log (N_curr ω s)) μ[|E])
    (hp : Integrable (fun ω ↦ Real.log (N_prev ω s)) μ[|E])
    (hN : ∀ σ, Integrable (fun ω ↦ N_prev ω σ) μ[|E]) (hε : Integrable (fun ω ↦ ε ω s) μ[|E])
    (hε0 : ∫ ω, ε ω s ∂μ[|E] = 0) :
    (∫ ω, Real.log (N_curr ω s) ∂μ[|E]) - (∫ ω, Real.log (N_prev ω s) ∂μ[|E]) =
      r s + ∑ σ, α σ s * ∫ ω, N_prev ω σ ∂μ[|E] := by
  have huniv : (μ[|E]).real univ = 1 :=
    @probReal_univ _ _ (μ[|E]) (ProbabilityTheory.cond_isProbabilityMeasure hE)
  have hconst_int : Integrable (fun _ : Ω ↦ r s) μ[|E] := integrable_const (r s)
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_finset_sum μ[|E] Finset.univ
    (f := fun σ ω ↦ α σ s * N_prev ω σ) (fun σ _ ↦ (hN σ).const_mul (α σ s))
  have hae : (fun ω ↦ Real.log (N_curr ω s) - Real.log (N_prev ω s)) =ᵐ[μ[|E]]
      fun ω ↦ (r s + ∑ σ, α σ s * N_prev ω σ) + ε ω s := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hEm] with ω hω
    rw [hstep ω hω, log_glvDiscreteStep_sub_log r α (ε ω) (hpos ω hω)]
  rw [← integral_sub hc hp, integral_congr_ae hae, integral_add (hconst_int.fun_add hsum_int) hε,
    hε0, add_zero, integral_add hconst_int hsum_int, integral_const, huniv, one_smul, hsum_eq]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ integral_const_mul (α σ s) _

/-- Pseudo-longitudinal conditional expectation transition identity on `{ω | 0 < N 0 ω s}`. -/
theorem condExp_log_glvTrajectory_sub {N ε : ℕ → Ω → ι → ℝ}
    (hstep : ∀ β ω, N (β + 1) ω = glvDiscreteStep r α (N β ω) (ε β ω)) (b : ℕ) (s : ι)
    (hEm : MeasurableSet {ω | 0 < N 0 ω s}) (hE : μ {ω | 0 < N 0 ω s} ≠ 0)
    (hc : Integrable (fun ω ↦ Real.log (N (b + 1) ω s)) μ[|{ω | 0 < N 0 ω s}])
    (hp : Integrable (fun ω ↦ Real.log (N b ω s)) μ[|{ω | 0 < N 0 ω s}])
    (hN : ∀ σ, Integrable (fun ω ↦ N b ω σ) μ[|{ω | 0 < N 0 ω s}])
    (hε : Integrable (fun ω ↦ ε b ω s) μ[|{ω | 0 < N 0 ω s}])
    (hε0 : ∫ ω, ε b ω s ∂μ[|{ω | 0 < N 0 ω s}] = 0) :
    (∫ ω, Real.log (N (b + 1) ω s) ∂μ[|{ω | 0 < N 0 ω s}]) -
        (∫ ω, Real.log (N b ω s) ∂μ[|{ω | 0 < N 0 ω s}]) =
      r s + ∑ σ, α σ s * ∫ ω, N b ω σ ∂μ[|{ω | 0 < N 0 ω s}] :=
  condExp_log_glvStep_sub r α hEm hE
    (fun ω hω ↦ (glvTrajectory_pos_iff (x := fun β ↦ N β ω) (fun β ↦ hstep β ω) b s).mpr hω)
    (fun ω _ ↦ hstep b ω) hc hp hN hε hε0

/-- Longitudinal fiber-conditioned transition identity on `{ω | N b ω s = v ∧ 0 < N 0 ω s}`. -/
theorem condExp_log_glvTrajectory_sub_fiber {N ε : ℕ → Ω → ι → ℝ}
    (hstep : ∀ β ω, N (β + 1) ω = glvDiscreteStep r α (N β ω) (ε β ω)) (b : ℕ) (s : ι) (v : ℝ)
    (hEm : MeasurableSet {ω | N b ω s = v ∧ 0 < N 0 ω s})
    (hE : μ {ω | N b ω s = v ∧ 0 < N 0 ω s} ≠ 0)
    (hc : Integrable (fun ω ↦ Real.log (N (b + 1) ω s)) μ[|{ω | N b ω s = v ∧ 0 < N 0 ω s}])
    (hN : ∀ σ, Integrable (fun ω ↦ N b ω σ) μ[|{ω | N b ω s = v ∧ 0 < N 0 ω s}])
    (hε : Integrable (fun ω ↦ ε b ω s) μ[|{ω | N b ω s = v ∧ 0 < N 0 ω s}])
    (hε0 : ∫ ω, ε b ω s ∂μ[|{ω | N b ω s = v ∧ 0 < N 0 ω s}] = 0) :
    let E := {ω | N b ω s = v ∧ 0 < N 0 ω s}
    (∫ ω, Real.log (N (b + 1) ω s) ∂μ[|E]) - (∫ ω, Real.log (N b ω s) ∂μ[|E]) =
      r s + ∑ σ, α σ s * ∫ ω, N b ω σ ∂μ[|E] ∧ (∫ ω, Real.log (N b ω s) ∂μ[|E]) = Real.log v := by
  intro E; have huniv : (μ[|E]).real univ = 1 :=
    @probReal_univ _ _ (μ[|E]) (ProbabilityTheory.cond_isProbabilityMeasure hE)
  have hae_v : (fun ω ↦ Real.log (N b ω s)) =ᵐ[μ[|E]] fun _ ↦ Real.log v := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hEm] with ω hω; exact congrArg Real.log hω.1
  refine ⟨condExp_log_glvStep_sub r α hEm hE
    (fun ω hω ↦ (glvTrajectory_pos_iff (x := fun β ↦ N β ω) (fun β ↦ hstep β ω) b s).mpr hω.2)
    (fun ω _ ↦ hstep b ω) hc ((integrable_const (Real.log v)).congr hae_v.symm) hN hε hε0, ?_⟩
  rw [integral_congr_ae hae_v, integral_const, huniv, one_smul]
end ConditionalExpectationTransitions

section ParametricOlsEstimator
/-- Droplet subset `{d : δ | 0 < M d s}` in which strain `s` has strictly positive abundance. -/
def positiveDroplets {δ ι : Type*} [Fintype δ] (M : δ → ι → ℝ) (s : ι) : Finset δ :=
  Finset.univ.filter fun d ↦ 0 < M d s
@[simp, grind =] theorem mem_positiveDroplets {δ ι : Type*} [Fintype δ] {M : δ → ι → ℝ} {s : ι}
    {d : δ} : d ∈ positiveDroplets M s ↔ 0 < M d s := by simp [positiveDroplets]
/-- Predecessor batch `b - 1` on `Fin B` (clamped at `0` for `b = 0`). -/
def prevBatch {B : ℕ} (b : Fin B) : Fin B :=
  ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
@[simp, grind =] theorem val_prevBatch {B : ℕ} (b : Fin B) : (prevBatch b).val = b.val - 1 := (rfl)
/-- True parameter vector `(r_s, α_{· s})` indexed by `Option ι`. -/
def glvTrueParamVec {ι : Type*} (r : ι → ℝ) (α : Matrix ι ι ℝ) (s : ι) : Option ι → ℝ
  | none => r s | some σ => α σ s
@[simp, grind =] theorem glvTrueParamVec_none {ι : Type*} (r : ι → ℝ) (α : Matrix ι ι ℝ) (s : ι) :
    glvTrueParamVec r α s none = r s := (rfl)
@[simp, grind =] theorem glvTrueParamVec_some {ι : Type*} (r : ι → ℝ) (α : Matrix ι ι ℝ)
    (s σ : ι) : glvTrueParamVec r α s (some σ) = α σ s := (rfl)

section HeterogeneousBatches
variable {B : ℕ} {δ : Fin B → Type*} [∀ b, Fintype (δ b)]
/-- Non-initial batches where strain `s` is observed in both batches `b` and `b - 1`. -/
def glvValidBatches {ι : Type*} (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) : Finset (Fin B) :=
  Finset.univ.filter fun b ↦ 0 < b.val ∧ (positiveDroplets (N b) s).Nonempty ∧
    (positiveDroplets (N (prevBatch b)) s).Nonempty
@[simp, grind =] theorem mem_glvValidBatches {ι : Type*} {N : (b : Fin B) → δ b → ι → ℝ} {s : ι}
    {b : Fin B} : b ∈ glvValidBatches N s ↔ 0 < b.val ∧ (positiveDroplets (N b) s).Nonempty ∧
      (positiveDroplets (N (prevBatch b)) s).Nonempty := by simp [glvValidBatches]
/-- Regression design matrix with intercept `1` at `none` and conditional sample means at `some`. -/
def glvDesignMatrix {ι : Type*} (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) :
    Matrix (↥(glvValidBatches N s)) (Option ι) ℝ := Matrix.of fun b col ↦ match col with
  | none => 1
  | some σ =>
      condSampleMean (fun d ↦ N (prevBatch b.1) d σ) (positiveDroplets (N (prevBatch b.1)) s)
@[simp, grind =] theorem glvDesignMatrix_apply_none {ι : Type*} (N : (b : Fin B) → δ b → ι → ℝ)
    (s : ι) (b : ↥(glvValidBatches N s)) : glvDesignMatrix N s b none = 1 := (rfl)
@[simp, grind =] theorem glvDesignMatrix_apply_some {ι : Type*} (N : (b : Fin B) → δ b → ι → ℝ)
    (s : ι) (b : ↥(glvValidBatches N s)) (σ : ι) : glvDesignMatrix N s b (some σ) =
      condSampleMean (fun d ↦ N (prevBatch b.1) d σ)
        (positiveDroplets (N (prevBatch b.1)) s) := (rfl)
/-- Regression response vector of differences of empirical conditional log-means. -/
def glvResponseVec {ι : Type*} (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) :
    ↥(glvValidBatches N s) → ℝ := fun b ↦
  condSampleMean (fun d ↦ Real.log (N b.1 d s)) (positiveDroplets (N b.1) s) -
    condSampleMean (fun d ↦ Real.log (N (prevBatch b.1) d s))
      (positiveDroplets (N (prevBatch b.1)) s)
@[simp, grind =] theorem glvResponseVec_apply {ι : Type*} (N : (b : Fin B) → δ b → ι → ℝ) (s : ι)
    (b : ↥(glvValidBatches N s)) : glvResponseVec N s b =
      condSampleMean (fun d ↦ Real.log (N b.1 d s)) (positiveDroplets (N b.1) s) -
        condSampleMean (fun d ↦ Real.log (N (prevBatch b.1) d s))
          (positiveDroplets (N (prevBatch b.1)) s) := (rfl)

variable {ι : Type*} [Fintype ι]
/-- Residual sum-of-squares objective over `glvValidBatches N s`. -/
def glvLeastSquaresLoss (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) (θ : Option ι → ℝ) : ℝ :=
  ∑ b ∈ glvValidBatches N s,
    ((condSampleMean (fun d ↦ Real.log (N b d s)) (positiveDroplets (N b) s) -
      condSampleMean (fun d ↦ Real.log (N (prevBatch b) d s))
        (positiveDroplets (N (prevBatch b)) s)) -
      (θ none + ∑ σ, θ (some σ) *
        condSampleMean (fun d ↦ N (prevBatch b) d σ) (positiveDroplets (N (prevBatch b)) s))) ^ 2
/-- Exact Euclidean-norm representation `glvLeastSquaresLoss N s θ.ofLp = ‖X θ - y‖ ^ 2`. -/
theorem glvLeastSquaresLoss_eq_norm_sq [DecidableEq ι] (N : (b : Fin B) → δ b → ι → ℝ) (s : ι)
    (θ : EuclideanSpace ℝ (Option ι)) : glvLeastSquaresLoss N s θ.ofLp =
      ‖(glvDesignMatrix N s).toEuclideanLin θ - WithLp.toLp 2 (glvResponseVec N s)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, glvLeastSquaresLoss, ← Finset.sum_coe_sort (glvValidBatches N s)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hlin : ((glvDesignMatrix N s).toEuclideanLin θ).ofLp b = θ.ofLp none + ∑ σ, θ.ofLp (some σ) *
      condSampleMean (fun d ↦ N (prevBatch b.1) d σ) (positiveDroplets (N (prevBatch b.1)) s) := by
    change ((glvDesignMatrix N s) *ᵥ θ.ofLp) b = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, glvDesignMatrix_apply_none,
      glvDesignMatrix_apply_some, one_mul, mul_comm]
  have hy : (WithLp.toLp 2 (glvResponseVec N s)).ofLp b = glvResponseVec N s b := rfl
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hlin, hy, glvResponseVec_apply]; ring
/-- Minimizing `glvLeastSquaresLoss` on `univ` is equivalent to `Matrix.IsLeastSquaresSol`. -/
theorem isMinOn_glvLeastSquaresLoss_iff_isLeastSquaresSol [DecidableEq ι]
    (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) (θ : EuclideanSpace ℝ (Option ι)) :
    IsMinOn (glvLeastSquaresLoss N s) univ θ.ofLp ↔
      (glvDesignMatrix N s).IsLeastSquaresSol (WithLp.toLp 2 (glvResponseVec N s)) θ := by
  rw [isMinOn_univ_iff, Matrix.isLeastSquaresSol_iff]; refine ⟨fun h η ↦ ?_, fun h η ↦ ?_⟩
  · have hsq := h η.ofLp; rw [glvLeastSquaresLoss_eq_norm_sq, glvLeastSquaresLoss_eq_norm_sq] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 η)) 2
    rwa [← glvLeastSquaresLoss_eq_norm_sq N s θ,
      ← glvLeastSquaresLoss_eq_norm_sq N s (WithLp.toLp 2 η)] at hsq
/-- Normal equations `(Xᵀ * X) *ᵥ θ = Xᵀ *ᵥ y` and unique minimum-Euclidean-norm OLS solution. -/
theorem glvLeastSquares_normal_eq_and_existsUnique [DecidableEq ι] (N : (b : Fin B) → δ b → ι → ℝ)
    (s : ι) : let X := glvDesignMatrix N s; let y := WithLp.toLp 2 (glvResponseVec N s)
    (∀ θ : EuclideanSpace ℝ (Option ι),
      X.IsLeastSquaresSol y θ ↔ (Xᵀ * X) *ᵥ θ.ofLp = Xᵀ *ᵥ glvResponseVec N s) ∧
    ∃! θ : EuclideanSpace ℝ (Option ι),
      X.IsLeastSquaresSol y θ ∧ ∀ η, X.IsLeastSquaresSol y η → ‖θ‖ ≤ ‖η‖ := by
  intro X y; refine ⟨fun θ ↦ ?_, Matrix.existsUnique_isLeastSquaresSol_norm_eq X y⟩
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, y]
/-- Missing-data OLS estimator returning `0` on `glvValidBatches N s = ∅` and `X⁺ y` otherwise. -/
def glvOlsEstimator (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) : EuclideanSpace ℝ (Option ι) :=
  if (glvValidBatches N s).Nonempty then
    (glvDesignMatrix N s).pinv.toEuclideanLin (WithLp.toLp 2 (glvResponseVec N s)) else 0
/-- When `glvValidBatches N s = ∅`, `glvOlsEstimator N s = 0`. -/
theorem glvOlsEstimator_of_empty {N : (b : Fin B) → δ b → ι → ℝ} {s : ι}
    (hempty : glvValidBatches N s = ∅) : glvOlsEstimator N s = 0 := by
  rw [glvOlsEstimator]; exact ite_eq_right_iff.mpr fun hne ↦ False.elim (by simp [hempty] at hne)
/-- Unconditional agreement with `X⁺ y` and global least-squares optimality of `glvOlsEstimator`. -/
theorem glvOlsEstimator_eq_pinv_and_isLeastSquaresSol [DecidableEq ι]
    (N : (b : Fin B) → δ b → ι → ℝ) (s : ι) :
    glvOlsEstimator N s =
      (glvDesignMatrix N s).pinv.toEuclideanLin (WithLp.toLp 2 (glvResponseVec N s)) ∧
    (glvDesignMatrix N s).IsLeastSquaresSol (WithLp.toLp 2 (glvResponseVec N s))
      (glvOlsEstimator N s) := by
  have heq : glvOlsEstimator N s =
      (glvDesignMatrix N s).pinv.toEuclideanLin (WithLp.toLp 2 (glvResponseVec N s)) := by
    rw [glvOlsEstimator]; split_ifs with hne
    · rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hy0 : WithLp.toLp 2 (glvResponseVec N s) = 0 := by
        ext ⟨b, hb⟩; exact False.elim (Finset.notMem_empty b (hne ▸ hb))
      rw [hy0, map_zero]
  exact ⟨heq, by rw [heq]; exact Matrix.isLeastSquaresSol_pinv _ _⟩
end HeterogeneousBatches

/-- Exact recovery of `(r_s, fun σ ↦ α σ s)` by `glvOlsEstimator` when transitions follow
`glvDiscreteStep r α`, empirical conditional noise means vanish, and `IsUnit (Xᵀ * X)`. -/
theorem glvOlsEstimator_recovers_trueParams {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ℕ}
    {δ : Type*} [Fintype δ] (r : ι → ℝ) (α : Matrix ι ι ℝ) {N ε : Fin B → δ → ι → ℝ} {s : ι}
    (hstep : ∀ b ∈ glvValidBatches N s, ∀ d,
      N b d = glvDiscreteStep r α (N (prevBatch b) d) (ε b d))
    (hnoise : ∀ b ∈ glvValidBatches N s,
      condSampleMean (fun d ↦ ε b d s) (positiveDroplets (N (prevBatch b)) s) = 0)
    (hgram : IsUnit ((glvDesignMatrix N s)ᵀ * glvDesignMatrix N s)) :
    (glvOlsEstimator N s).ofLp = glvTrueParamVec r α s ∧ (glvOlsEstimator N s).ofLp none = r s ∧
    (fun σ ↦ (glvOlsEstimator N s).ofLp (some σ)) = fun σ ↦ α σ s := by
  have hy_eq : glvResponseVec N s = (glvDesignMatrix N s) *ᵥ glvTrueParamVec r α s := by
    ext ⟨b, hb⟩; set A : Finset δ := positiveDroplets (N (prevBatch b)) s
    have hpos_eq : positiveDroplets (N b) s = A := by
      ext d; simp only [A, mem_positiveDroplets, hstep b hb d, glvDiscreteStep_pos_iff]
    have hA_ne : (A.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mem_glvValidBatches.mp hb).2.2.card_ne_zero
    have hlog_step : ∑ d ∈ A, (Real.log (N b d s) - Real.log (N (prevBatch b) d s)) =
        ∑ d ∈ A, (r s + (∑ σ, α σ s * N (prevBatch b) d σ) + ε b d s) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [hstep b hb d, log_glvDiscreteStep_sub_log r α (ε b d) (mem_positiveDroplets.mp hd)]
    have hresp : glvResponseVec N s ⟨b, hb⟩ =
        r s + (∑ σ, α σ s * condSampleMean (fun d ↦ N (prevBatch b) d σ) A) +
          condSampleMean (fun d ↦ ε b d s) A := by
      rw [glvResponseVec_apply, hpos_eq]
      change condSampleMean (fun d ↦ Real.log (N b d s)) A -
        condSampleMean (fun d ↦ Real.log (N (prevBatch b) d s)) A = _
      simp only [condSampleMean_def, ← sub_div, ← Finset.sum_sub_distrib, hlog_step,
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hswap : (∑ x ∈ A, ∑ σ, α σ s * N (prevBatch b) x σ) =
          ∑ σ, α σ s * ∑ x ∈ A, N (prevBatch b) x σ := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap, add_div, add_div, mul_div_cancel_left₀ (r s) hA_ne, Finset.sum_div]
      congr 1; congr 1; exact Finset.sum_congr rfl fun σ _ ↦ mul_div_assoc (α σ s) _ _
    rw [hresp, hnoise b hb, add_zero]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, glvDesignMatrix_apply_none,
      glvDesignMatrix_apply_some, glvTrueParamVec_none, glvTrueParamVec_some, mul_one, mul_comm]
    rfl
  have hsol := (glvOlsEstimator_eq_pinv_and_isLeastSquaresSol N s).2
  have hnorm := ((glvLeastSquares_normal_eq_and_existsUnique N s).1 (glvOlsEstimator N s)).mp hsol
  rw [hy_eq, Matrix.mulVec_mulVec] at hnorm
  have heq := Matrix.mulVec_injective_of_isUnit hgram hnorm
  exact ⟨heq, congrFun heq none, funext fun σ ↦ congrFun heq (some σ)⟩
end ParametricOlsEstimator
end
end Papers.arxiv_2210_09080
