module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02049.CooperativeEquilibrium
public import Papers.arxiv_2212_02049.GaussianLinearRegression
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Experimental Models, Quantitative Instantiation, and Second-Derivative Counterexample

This module formalizes the experimental agent cost function, the compiling counterexample to
the Appendix B second-derivative claim, the quantitative cooperative-equilibrium and
budget-balance instantiation for the 10-agent, 100-dimensional Gaussian linear regression
experiment, and the logistic regression sample loss and differentiability verification.

## Main declarations

* `Papers.arxiv_2212_02049.expCost`, `Papers.arxiv_2212_02049.isCostFunction_expCost`,
  `Papers.arxiv_2212_02049.not_forall_deriv2_pos_of_isCostFunction`,
  `Papers.arxiv_2212_02049.deriv2_auxUtilityFn_neg_expCost`: experimental affine-on-`(0, ∞)`
  minibatch cost function, refutation of strict positivity of `h''` under `IsCostFunction`, and
  strict concavity of the auxiliary utility function for `expCost`.
* `Papers.arxiv_2212_02049.linReg_oaMechanism_instantiation`,
  `Papers.arxiv_2212_02049.linReg_oaMechanism_coop_reward_eq`,
  `Papers.arxiv_2212_02049.linReg_oaMechanism_reward_values`: joint instantiation of cooperative
  equilibrium and budget balance on the 10-agent, 100-dimensional Gaussian linear regression
  setup with target minibatch size `8`, general cooperative reward `ν + 1`, and exact expected
  rewards and utilities across minibatch choices `0, 2, 4, 8, 16`.
* `Papers.arxiv_2212_02049.logRegLoss`, `Papers.arxiv_2212_02049.contDiff_logRegLoss`,
  `Papers.arxiv_2212_02049.sampleGrad_logRegLoss`,
  `Papers.arxiv_2212_02049.isDifferentiableLoss_logRegLoss`,
  `Papers.arxiv_2212_02049.memLp_sampleGrad_logRegLoss`,
  `Papers.arxiv_2212_02049.logReg_oaMechanism_instantiation`: logistic regression sample loss,
  `C¹` regularity, closed-form gradient, differentiability, `L²` integrability, and cooperative
  equilibrium instantiation.

## Source correspondence

Formalized from `05_Experiments.tex` and `App02.tex`
(`arXiv:2212.02049v1`).

## Formalization Notes

In Appendix B (`App02.tex`, line 22), the proof of the
cooperative-equilibrium and budget-balance theorem writes that convexity of `h` on `(0, ∞)` implies
`h''(s) > 0` for all `s > 0`. In fact, convexity only implies `h''(s) ≥ 0`, and the paper's own
experimental cost function `expCost` (`h(s) = s + 1` for `s > 0`, `h(0) = 0`) satisfies
`IsCostFunction expCost` (`isCostFunction_expCost`) while having `deriv (deriv expCost) s = 0` for
all `s > 0` (`deriv2_expCost_of_pos`), witnessing `not_forall_deriv2_pos_of_isCostFunction`. The
downstream strict concavity `J''(s) < 0` on `(0, ∞)` (`deriv2_auxUtilityFn_neg_expCost`) remains
valid because `h'(ν) > 0` and `h''(s) ≥ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2212_02049

section ExperimentalCostAndCounterexample

/-- Experimental agent minibatch cost function: `0` for `s ≤ 0` and `s + 1` for `s > 0`. -/
noncomputable def expCost (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else s + 1

/-- Definitional unfolding of `expCost`. -/
theorem expCost_def (s : ℝ) : expCost s = if s ≤ 0 then 0 else s + 1 :=
  rfl

/-- Evaluation of `expCost` at nonpositive arguments. -/
@[simp, grind =]
theorem expCost_of_nonpos {s : ℝ} (hs : s ≤ 0) : expCost s = 0 := by
  simp [expCost_def, hs]

/-- Evaluation of `expCost` at strictly positive arguments. -/
@[simp, grind =]
theorem expCost_of_pos {s : ℝ} (hs : 0 < s) : expCost s = s + 1 := by
  simp [expCost_def, not_le.mpr hs]

/-- For every `s > 0`, the first derivative of `expCost` at `s` is `1`. -/
theorem deriv_expCost_of_pos : ∀ {s : ℝ}, 0 < s → deriv expCost s = 1 := by
  intro s hs
  have hev : expCost =ᶠ[nhds s] fun x : ℝ ↦ x + 1 :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun _ hx ↦ expCost_of_pos hx
  exact ((hasDerivAt_id s).add_const 1).congr_of_eventuallyEq hev |>.deriv

/-- For every `s > 0`, the second derivative of `expCost` at `s` is `0`. -/
theorem deriv2_expCost_of_pos : ∀ {s : ℝ}, 0 < s → deriv (deriv expCost) s = 0 := by
  intro s hs
  have hev : deriv expCost =ᶠ[nhds s] fun _ : ℝ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun _ hx ↦ deriv_expCost_of_pos hx
  exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev |>.deriv

/-- The experimental cost function `expCost` satisfies all assumptions of `IsCostFunction`. -/
theorem isCostFunction_expCost : IsCostFunction expCost := by
  rw [isCostFunction_iff]
  refine ⟨?_, expCost_of_nonpos le_rfl, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    rcases le_or_gt x 0 with hx0 | hx0
    · have hx_eq : x = 0 := le_antisymm hx0 hx
      subst hx_eq
      rw [expCost_of_nonpos le_rfl, expCost_of_pos hxy]
      linarith
    · have hy0 : 0 < y := lt_trans hx0 hxy
      rw [expCost_of_pos hx0, expCost_of_pos hy0]
      linarith
  · have hcongr : Set.EqOn expCost (fun x : ℝ ↦ x + 1) (Set.Ioi 0) :=
      fun _ hx ↦ expCost_of_pos hx
    exact (differentiableOn_id.add_const 1).congr hcongr
  · have hcongr : Set.EqOn (deriv expCost) (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) :=
      fun _ hx ↦ deriv_expCost_of_pos hx
    exact (differentiableOn_const 1).congr hcongr
  · have hcongr : Set.EqOn (fun x : ℝ ↦ x + 1) expCost (Set.Ioi 0) :=
      fun _ hx ↦ (expCost_of_pos hx).symm
    exact ((convexOn_id (convex_Ioi (0 : ℝ))).add
      (convexOn_const (1 : ℝ) (convex_Ioi (0 : ℝ)))).congr hcongr

/-- Counterexample refuting the intermediate claim that `IsCostFunction h` implies
`0 < deriv (deriv h) s` for `s > 0`: `expCost` satisfies `IsCostFunction expCost`, yet its second
derivative vanishes identically on `(0, ∞)`. -/
theorem not_forall_deriv2_pos_of_isCostFunction :
    ¬ (∀ h : ℝ → ℝ, IsCostFunction h → ∀ s : ℝ, 0 < s → 0 < deriv (deriv h) s) := by
  intro hforall
  have hpos := hforall expCost isCostFunction_expCost 1 zero_lt_one
  rw [deriv2_expCost_of_pos zero_lt_one] at hpos
  exact lt_irrefl 0 hpos

/-- Even though `deriv (deriv expCost) s = 0` on `(0, ∞)`, the auxiliary utility function
`auxUtilityFn expCost ν` still has strictly negative second derivative on `(0, ∞)` whenever
`0 < ν`. -/
theorem deriv2_auxUtilityFn_neg_expCost :
    ∀ {ν s : ℝ}, 0 < ν → 0 < s → deriv (deriv (auxUtilityFn expCost ν)) s < 0 :=
  fun hν hs ↦ deriv2_auxUtilityFn_neg isCostFunction_expCost hν hs

end ExperimentalCostAndCounterexample

section QuantitativeInstantiation

private lemma linReg_oaMechanism_coop_and_bb (θ θStar : EuclideanSpace ℝ (Fin 100))
    (ν : Fin 17) (hν : ν ≠ 0) :
    HasCooperativeEquilibrium
        (expectedUtility (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
          (fun j i ω ↦ ω (j, i))
          (oaReward 10 expCost ν
            (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
          expCost)
        ν ∧
      IsBudgetBalanced
        (expectedReward (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
          (fun j i ω ↦ ω (j, i))
          (oaReward 10 expCost ν
            (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ)))
        expCost ν :=
  oaMechanism_cooperativeEquilibrium_and_budgetBalanced
    (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegMeasure 100 θStar)
    (linRegLoss θStar) θ (isDifferentiableLoss_linRegLoss θStar)
    (memLp_sampleGrad_linRegLoss θStar θ)
    (singleSampleGradVar_linRegLoss_pos (by omega : 0 < 100) θStar θ)
    (fun j i ω ↦ ω (j, i)) (iIndepFun_roundSampleSpace 10 16 (linRegMeasure 100 θStar))
    (hasLaw_roundSampleSpace_eval 10 16 (linRegMeasure 100 θStar))
    expCost isCostFunction_expCost (by omega : 2 ≤ 10) ν hν

/-- Joint instantiation of cooperative Nash equilibrium and budget balance on the 10-agent,
100-dimensional Gaussian linear regression experiment with maximum minibatch `16`, target minibatch
size `ν = 8`, and experimental cost `expCost`. -/
theorem linReg_oaMechanism_instantiation (θ θStar : EuclideanSpace ℝ (Fin 100)) :
    HasCooperativeEquilibrium
        (expectedUtility (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
          (fun k i ω ↦ ω (k, i))
          (oaReward 10 expCost 8
            (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
          expCost)
        ⟨8, by omega⟩ ∧
      IsBudgetBalanced
        (expectedReward (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
          (fun k i ω ↦ ω (k, i))
          (oaReward 10 expCost 8
            (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ)))
        expCost ⟨8, by omega⟩ :=
  linReg_oaMechanism_coop_and_bb θ θStar ⟨8, by omega⟩ (by decide)

/-- Under cooperation at any nonzero target minibatch size `ν : Fin 17` in the 10-agent,
100-dimensional Gaussian linear regression experiment, every agent's expected per-round reward
equals `(ν : ℝ) + 1` (e.g., `2` for `ν = 1` and `17` for `ν = 16`). -/
theorem linReg_oaMechanism_coop_reward_eq (θ θStar : EuclideanSpace ℝ (Fin 100))
    (ν : Fin 17) (hν : ν ≠ 0) (k : Fin 10) :
    expectedReward (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
        (fun j i ω ↦ ω (j, i))
        (oaReward 10 expCost ν
          (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
        k (fun _ ↦ ν) =
      (ν : ℝ) + 1 := by
  have hbb := (linReg_oaMechanism_coop_and_bb θ θStar ν hν).2
  have hν_pos : (0 : ℝ) < (ν : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hν))
  rw [(isBudgetBalanced_iff _ _ _).1 hbb k, expCost_of_pos hν_pos]

private lemma linReg_oaMechanism_dev_eq (θ θStar : EuclideanSpace ℝ (Fin 100)) (k : Fin 10)
    (s : Fin 17) (hs : s ≠ 0) :
    expectedUtility (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
        (fun j i ω ↦ ω (j, i))
        (oaReward 10 expCost ((⟨8, by omega⟩ : Fin 17) : ℕ)
          (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
        expCost k (Function.update (fun _ ↦ ⟨8, by omega⟩) k s) =
      9 + 8 * (1 - 8 / (s : ℝ)) - ((s : ℝ) + 1) ∧
    expectedReward (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
        (fun j i ω ↦ ω (j, i))
        (oaReward 10 expCost ((⟨8, by omega⟩ : Fin 17) : ℕ)
          (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
        k (Function.update (fun _ ↦ ⟨8, by omega⟩) k s) =
      9 + 8 * (1 - 8 / (s : ℝ)) := by
  have hu : expectedUtility (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegLoss θStar) θ
      (fun j i ω ↦ ω (j, i))
      (oaReward 10 expCost ((⟨8, by omega⟩ : Fin 17) : ℕ)
        (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
      expCost k (Function.update (fun _ ↦ ⟨8, by omega⟩) k s) =
      auxUtilityFn expCost ((⟨8, by omega⟩ : Fin 17) : ℝ) (s : ℝ) :=
    expectedUtility_oaReward_coop_profile_eq
      (roundSampleSpace 10 16 (linRegMeasure 100 θStar)) (linRegMeasure 100 θStar)
      (linRegLoss θStar) θ (isDifferentiableLoss_linRegLoss θStar)
      (memLp_sampleGrad_linRegLoss θStar θ)
      (singleSampleGradVar_linRegLoss_pos (by omega : 0 < 100) θStar θ)
      (fun j i ω ↦ ω (j, i)) (iIndepFun_roundSampleSpace 10 16 (linRegMeasure 100 θStar))
      (hasLaw_roundSampleSpace_eval 10 16 (linRegMeasure 100 θStar))
      expCost (by omega : 2 ≤ 10) k ⟨8, by omega⟩ (by decide) s hs
  have hs_pos : (0 : ℝ) < (s : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 hs))
  have hν_pos : (0 : ℝ) < ((⟨8, by omega⟩ : Fin 17) : ℝ) := by norm_num
  have hν_val : ((⟨8, by omega⟩ : Fin 17) : ℝ) = 8 := by norm_num
  have hu_eq : expectedUtility (roundSampleSpace 10 16 (linRegMeasure 100 θStar))
      (linRegLoss θStar) θ (fun j i ω ↦ ω (j, i))
      (oaReward 10 expCost ((⟨8, by omega⟩ : Fin 17) : ℕ)
        (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
      expCost k (Function.update (fun _ ↦ ⟨8, by omega⟩) k s) =
      9 + 8 * (1 - 8 / (s : ℝ)) - ((s : ℝ) + 1) := by
    rw [hu, auxUtilityFn_def, expCost_of_pos hν_pos, deriv_expCost_of_pos hν_pos,
      expCost_of_pos hs_pos, hν_val]
    ring
  refine ⟨hu_eq, ?_⟩
  have hdef := expectedUtility_def (roundSampleSpace 10 16 (linRegMeasure 100 θStar))
    (linRegLoss θStar) θ (fun j i ω ↦ ω (j, i))
    (oaReward 10 expCost ((⟨8, by omega⟩ : Fin 17) : ℕ)
      (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ))
    expCost k (Function.update (fun _ ↦ ⟨8, by omega⟩) k s)
  rw [Function.update_self, expCost_of_pos hs_pos] at hdef
  linarith

/-- Exact expected rewards and expected utilities in the 10-agent, 100-dimensional Gaussian linear
regression experiment with target minibatch size `ν = 8` when all other agents cooperate and agent
`k` chooses `s = 8` (`9` and `0`), `s = 0` (`0` and `0`), `s = 2` (`-15` and `-18`), `s = 4`
(`1` and `-4`), or `s = 16` (`13` and `-4`). -/
theorem linReg_oaMechanism_reward_values (θ θStar : EuclideanSpace ℝ (Fin 100)) (k : Fin 10) :
    let P := roundSampleSpace 10 16 (linRegMeasure 100 θStar)
    let 𝒟 := linRegMeasure 100 θStar
    let Z : Fin 10 → Fin 16 →
        (Fin 10 × Fin 16 → ℝ × EuclideanSpace ℝ (Fin 100)) →
        ℝ × EuclideanSpace ℝ (Fin 100) :=
      fun j i ω ↦ ω (j, i)
    let ν : Fin 17 := ⟨8, by omega⟩
    let R := oaReward 10 expCost ν (singleSampleGradVar (linRegLoss θStar) 𝒟 θ)
    let expR := expectedReward P (linRegLoss θStar) θ Z R
    let expU := expectedUtility P (linRegLoss θStar) θ Z R expCost
    expR k (fun _ ↦ ν) = 9 ∧
      expU k (fun _ ↦ ν) = 0 ∧
      expR k (Function.update (fun _ ↦ ν) k 0) = 0 ∧
      expU k (Function.update (fun _ ↦ ν) k 0) = 0 ∧
      expR k (Function.update (fun _ ↦ ν) k ⟨2, by omega⟩) = -15 ∧
      expU k (Function.update (fun _ ↦ ν) k ⟨2, by omega⟩) = -18 ∧
      expR k (Function.update (fun _ ↦ ν) k ⟨4, by omega⟩) = 1 ∧
      expU k (Function.update (fun _ ↦ ν) k ⟨4, by omega⟩) = -4 ∧
      expR k (Function.update (fun _ ↦ ν) k ⟨16, by omega⟩) = 13 ∧
      expU k (Function.update (fun _ ↦ ν) k ⟨16, by omega⟩) = -4 := by
  dsimp only
  have h8 := linReg_oaMechanism_dev_eq θ θStar k ⟨8, by omega⟩ (by decide)
  have h2 := linReg_oaMechanism_dev_eq θ θStar k ⟨2, by omega⟩ (by decide)
  have h4 := linReg_oaMechanism_dev_eq θ θStar k ⟨4, by omega⟩ (by decide)
  have h16 := linReg_oaMechanism_dev_eq θ θStar k ⟨16, by omega⟩ (by decide)
  rw [Function.update_eq_self] at h8
  have hr0 := expectedReward_oaReward_zero (roundSampleSpace 10 16 (linRegMeasure 100 θStar))
    (linRegLoss θStar) θ (fun j i ω ↦ ω (j, i)) expCost 8
    (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ) k
    (Function.update (fun _ : Fin 10 ↦ (⟨8, by omega⟩ : Fin 17)) k 0) (by simp)
  have hu0 := expectedUtility_oaReward_update_zero_eq_zero
    (roundSampleSpace 10 16 (linRegMeasure 100 θStar))
    (linRegLoss θStar) θ (fun j i ω ↦ ω (j, i)) expCost isCostFunction_expCost
    (singleSampleGradVar (linRegLoss θStar) (linRegMeasure 100 θStar) θ) k ⟨8, by omega⟩
  rcases h8 with ⟨hu8, hr8⟩
  rcases h2 with ⟨hu2, hr2⟩
  rcases h4 with ⟨hu4, hr4⟩
  rcases h16 with ⟨hu16, hr16⟩
  norm_num at hu8 hr8 hu2 hr2 hu4 hr4 hu16 hr16
  exact ⟨hr8, hu8, hr0, hu0, hr2, hu2, hr4, hu4, hr16, hu16⟩

end QuantitativeInstantiation

section LogisticRegression

/-- Logistic regression sample loss `log(1 + exp(-z.1 * ⟪z.2, θ⟫))` for parameter `θ` and
label-feature sample `z`. -/
noncomputable def logRegLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + Real.exp (-z.1 * ⟪z.2, θ⟫))

/-- Definitional unfolding of `logRegLoss`. -/
theorem logRegLoss_def {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    logRegLoss θ z = Real.log (1 + Real.exp (-z.1 * ⟪z.2, θ⟫)) :=
  rfl

/-- The logistic regression sample loss is strictly positive everywhere. -/
theorem logRegLoss_pos {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 < logRegLoss θ z := by
  rw [logRegLoss_def]
  exact Real.log_pos (by linarith [Real.exp_pos (-z.1 * ⟪z.2, θ⟫)])

/-- For every sample `z`, the logistic regression loss `θ ↦ logRegLoss θ z` is `C¹` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_logRegLoss {d : ℕ} :
    ∀ z : ℝ × EuclideanSpace ℝ (Fin d), ContDiff ℝ 1 (fun θ ↦ logRegLoss θ z) := by
  intro z
  rw [show (fun θ : EuclideanSpace ℝ (Fin d) ↦ logRegLoss θ z) =
      fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp (-z.1 * ⟪z.2, θ⟫))
    from funext fun θ ↦ logRegLoss_def θ z]
  refine ContDiff.log ?_ fun θ ↦ by positivity
  exact contDiff_const.add ((contDiff_const.mul (innerSL ℝ z.2).contDiff).exp)

private lemma hasFDerivAt_logRegLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ logRegLoss θ' z)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((-z.1 / (1 + Real.exp (z.1 * ⟪z.2, θ⟫))) • z.2)) θ := by
  have hfn : (fun θ' : EuclideanSpace ℝ (Fin d) ↦ logRegLoss θ' z) =
      fun θ' : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp (-z.1 * ⟪z.2, θ'⟫)) :=
    funext fun θ' ↦ logRegLoss_def θ' z
  rw [hfn]
  have h1 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ -z.1 * ⟪z.2, θ'⟫)
      ((-z.1) • innerSL ℝ z.2) θ :=
    (innerSL ℝ z.2).hasFDerivAt.const_mul (-z.1)
  have h2 : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin d) ↦ 1 + Real.exp (-z.1 * ⟪z.2, θ'⟫))
      (Real.exp (-z.1 * ⟪z.2, θ⟫) • ((-z.1) • innerSL ℝ z.2)) θ :=
    h1.exp.const_add 1
  have h3 := h2.log (by positivity)
  have hdual : (1 + Real.exp (-z.1 * ⟪z.2, θ⟫))⁻¹ •
      (Real.exp (-z.1 * ⟪z.2, θ⟫) • ((-z.1) • innerSL ℝ z.2)) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        ((-z.1 / (1 + Real.exp (z.1 * ⟪z.2, θ⟫))) • z.2) := by
    ext θ'
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    set x := z.1 * ⟪z.2, θ⟫
    have hexp_neg : Real.exp (-z.1 * ⟪z.2, θ⟫) = Real.exp (-x) := by
      congr 1
      ring
    have hexp_mul : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hden1 : 1 + Real.exp (-x) ≠ 0 := by positivity
    have hden2 : 1 + Real.exp x ≠ 0 := by positivity
    have hfrac : (1 + Real.exp (-x))⁻¹ * Real.exp (-x) = (1 + Real.exp x)⁻¹ := by
      field_simp
      rw [mul_add, hexp_mul]
      ring
    rw [hexp_neg]
    calc (1 + Real.exp (-x))⁻¹ * (Real.exp (-x) * (-z.1 * ⟪z.2, θ'⟫))
        = ((1 + Real.exp (-x))⁻¹ * Real.exp (-x)) * (-z.1) * ⟪z.2, θ'⟫ := by ring
      _ = (1 + Real.exp x)⁻¹ * (-z.1) * ⟪z.2, θ'⟫ := by rw [hfrac]
      _ = (-z.1 / (1 + Real.exp x)) * ⟪z.2, θ'⟫ := by ring
      _ = ⟪(-z.1 / (1 + Real.exp x)) • z.2, θ'⟫ := by rw [real_inner_smul_left]
  rw [hdual] at h3
  exact h3

/-- Closed-form single-sample gradient of `logRegLoss`:
`(-z.1 / (1 + Real.exp (z.1 * ⟪z.2, θ⟫))) • z.2`. -/
theorem sampleGrad_logRegLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    sampleGrad logRegLoss θ z = (-z.1 / (1 + Real.exp (z.1 * ⟪z.2, θ⟫))) • z.2 := by
  rw [sampleGrad_def]
  exact (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_logRegLoss θ z)).gradient

/-- Uniform gradient norm bound `‖sampleGrad logRegLoss θ z‖ ≤ |z.1| * ‖z.2‖`. -/
theorem norm_sampleGrad_logRegLoss_le {d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖sampleGrad logRegLoss θ z‖ ≤ |z.1| * ‖z.2‖ := by
  rw [sampleGrad_logRegLoss, norm_smul, Real.norm_eq_abs, abs_div, abs_neg]
  have hden_ge : 1 ≤ 1 + Real.exp (z.1 * ⟪z.2, θ⟫) := by linarith [Real.exp_pos (z.1 * ⟪z.2, θ⟫)]
  have habs_den : |1 + Real.exp (z.1 * ⟪z.2, θ⟫)| = 1 + Real.exp (z.1 * ⟪z.2, θ⟫) :=
    abs_of_pos (by positivity)
  rw [habs_den]
  exact mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg z.1) hden_ge) (norm_nonneg z.2)

private lemma log_one_add_exp_le (t : ℝ) : Real.log (1 + Real.exp t) ≤ 1 + |t| := by
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have hexp_t : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
  have hexp_abs : (1 : ℝ) ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  calc 1 + Real.exp t ≤ Real.exp |t| + Real.exp |t| := add_le_add hexp_abs hexp_t
    _ = 2 * Real.exp |t| := by ring
    _ ≤ Real.exp 1 * Real.exp |t| := mul_le_mul_of_nonneg_right hexp1 (by positivity)

private lemma continuous_logRegLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ logRegLoss θ z) := by
  rw [show (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ logRegLoss θ z) =
      fun z ↦ Real.log (1 + Real.exp (-z.1 * ⟪z.2, θ⟫))
    from funext fun z ↦ logRegLoss_def θ z]
  exact Continuous.log (by fun_prop) (fun z ↦ by positivity)

private lemma continuous_sampleGrad_logRegLoss {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (sampleGrad logRegLoss θ) := by
  rw [show sampleGrad logRegLoss θ =
      fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ (-z.1 / (1 + Real.exp (z.1 * ⟪z.2, θ⟫))) • z.2
    from funext fun z ↦ sampleGrad_logRegLoss θ z]
  exact Continuous.smul
    (Continuous.div continuous_fst.neg
      (continuous_const.add
        (Real.continuous_exp.comp (continuous_fst.mul (continuous_snd.inner continuous_const))))
      (fun z ↦ ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))))
    continuous_snd

/-- For any probability measure `𝒟` with finite second moments on `(z.1, z.2)`, the logistic
regression loss satisfies `IsDifferentiableLoss logRegLoss 𝒟`. -/
theorem isDifferentiableLoss_logRegLoss {d : ℕ}
    (𝒟 : Measure (ℝ × EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure 𝒟]
    (hz1 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1) 2 𝒟)
    (hz2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2) 2 𝒟) :
    IsDifferentiableLoss logRegLoss 𝒟 := by
  rw [isDifferentiableLoss_iff]
  have hprod_int : Integrable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖z.1‖ * ‖z.2‖) 𝒟 :=
    hz1.norm.integrable_mul hz2.norm
  have hloss_int : ∀ θ : EuclideanSpace ℝ (Fin d), Integrable (fun z ↦ logRegLoss θ z) 𝒟 := by
    intro θ
    refine ((integrable_const (1 : ℝ)).add (hprod_int.const_mul ‖θ‖)).mono'
      (continuous_logRegLoss θ).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (le_of_lt (logRegLoss_pos θ z)), logRegLoss_def]
    calc Real.log (1 + Real.exp (-z.1 * ⟪z.2, θ⟫))
        ≤ 1 + |-z.1 * ⟪z.2, θ⟫| := log_one_add_exp_le _
      _ = 1 + |z.1| * |⟪z.2, θ⟫| := by rw [abs_mul, abs_neg]
      _ ≤ 1 + |z.1| * (‖z.2‖ * ‖θ‖) := by
        gcongr
        exact abs_real_inner_le_norm z.2 θ
      _ = 1 + ‖θ‖ * (‖z.1‖ * ‖z.2‖) := by
        rw [Real.norm_eq_abs]
        ring
  have hgrad_int : ∀ θ : EuclideanSpace ℝ (Fin d), Integrable (sampleGrad logRegLoss θ) 𝒟 := by
    intro θ
    refine hprod_int.mono' (continuous_sampleGrad_logRegLoss θ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa [Real.norm_eq_abs] using norm_sampleGrad_logRegLoss_le θ z
  refine ⟨contDiff_logRegLoss, hloss_int, hgrad_int, fun θ ↦ ?_⟩
  let F' : EuclideanSpace ℝ (Fin d) → (ℝ × EuclideanSpace ℝ (Fin d)) →
      StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := fun θ' z ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (sampleGrad logRegLoss θ' z)
  have hF_meas : ∀ᶠ θ' in nhds θ,
      AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ logRegLoss θ' z) 𝒟 :=
    Filter.Eventually.of_forall fun θ' ↦ (continuous_logRegLoss θ').aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' θ) 𝒟 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable
      (hgrad_int θ).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂𝒟, ∀ θ' ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ‖F' θ' z‖ ≤ ‖z.1‖ * ‖z.2‖ := by
    refine Filter.Eventually.of_forall fun z θ' _ ↦ ?_
    simp only [F', LinearIsometryEquiv.norm_map]
    simpa [Real.norm_eq_abs] using norm_sampleGrad_logRegLoss_le θ' z
  have hdiff : ∀ᵐ z ∂𝒟, ∀ θ' ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      HasFDerivAt (fun x ↦ logRegLoss x z) (F' θ' z) θ' := by
    refine Filter.Eventually.of_forall fun z θ' _ ↦ ?_
    simpa [F', sampleGrad_logRegLoss] using hasFDerivAt_logRegLoss θ' z
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas
    (hloss_int θ) hF'_meas hbound hprod_int hdiff
  have hint_dual : ∫ z, F' θ z ∂𝒟 =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)))
        (∫ z, sampleGrad logRegLoss θ z ∂𝒟) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).toContinuousLinearMap.integral_comp_comm
      (hgrad_int θ)
  rw [hint_dual] at hfderiv
  exact hasGradientAt_iff_hasFDerivAt.2 hfderiv

/-- Under finite fourth moments on `(z.1, z.2)`, the single-sample gradient of logistic regression
belongs to `L²(𝒟)`. -/
theorem memLp_sampleGrad_logRegLoss {d : ℕ}
    (𝒟 : Measure (ℝ × EuclideanSpace ℝ (Fin d)))
    (hz1 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1) 4 𝒟)
    (hz2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2) 4 𝒟)
    (θ : EuclideanSpace ℝ (Fin d)) :
    MemLp (sampleGrad logRegLoss θ) 2 𝒟 := by
  have := holderTriple_four_four_two
  have hprod : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖z.1‖ * ‖z.2‖) 2 𝒟 :=
    hz1.norm.mul hz2.norm
  refine hprod.mono (continuous_sampleGrad_logRegLoss θ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2))]
  simpa [Real.norm_eq_abs] using norm_sampleGrad_logRegLoss_le θ z

/-- Joint instantiation of cooperative Nash equilibrium and budget balance on the 10-agent logistic
regression experiment with maximum minibatch `16`, target minibatch size `ν = 8`, and experimental
cost `expCost` under finite fourth moments and nondegenerate gradient variance. -/
theorem logReg_oaMechanism_instantiation {d : ℕ}
    (𝒟 : Measure (ℝ × EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure 𝒟]
    (hz1 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1) 4 𝒟)
    (hz2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2) 4 𝒟)
    (θ : EuclideanSpace ℝ (Fin d))
    (hσ : 0 < singleSampleGradVar logRegLoss 𝒟 θ) :
    let P := roundSampleSpace 10 16 𝒟
    let Z : Fin 10 → Fin 16 →
        (Fin 10 × Fin 16 → ℝ × EuclideanSpace ℝ (Fin d)) →
        ℝ × EuclideanSpace ℝ (Fin d) :=
      fun k i ω ↦ ω (k, i)
    let ν : Fin 17 := ⟨8, by omega⟩
    let R := oaReward 10 expCost ν (singleSampleGradVar logRegLoss 𝒟 θ)
    HasCooperativeEquilibrium (expectedUtility P logRegLoss θ Z R expCost) ν ∧
      IsBudgetBalanced (expectedReward P logRegLoss θ Z R) expCost ν := by
  have hz1_2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.1) 2 𝒟 :=
    hz1.mono_exponent (by norm_num)
  have hz2_2 : MemLp (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ z.2) 2 𝒟 :=
    hz2.mono_exponent (by norm_num)
  exact oaMechanism_cooperativeEquilibrium_and_budgetBalanced
    (roundSampleSpace 10 16 𝒟) 𝒟 logRegLoss θ
    (isDifferentiableLoss_logRegLoss 𝒟 hz1_2 hz2_2)
    (memLp_sampleGrad_logRegLoss 𝒟 hz1 hz2 θ) hσ
    (fun k i ω ↦ ω (k, i)) (iIndepFun_roundSampleSpace 10 16 𝒟)
    (hasLaw_roundSampleSpace_eval 10 16 𝒟)
    expCost isCostFunction_expCost (by omega : 2 ≤ 10) ⟨8, by omega⟩ (by decide)

end LogisticRegression

end Papers.arxiv_2212_02049
