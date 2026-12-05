module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz R. Bielecki, Igor Cialenco, and
   Andrzej Ruszczyński, "Risk Filtering and Risk-Averse Control of Markovian Systems Subject to
   Model Uncertainty", arXiv:2206.09235 (v1), https://arxiv.org/abs/2206.09235. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2206_09235.RiskSensitiveControl

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Clinical-Trials Risk-Sensitive Counterexamples and Non-Vacuity Witnesses

Explicit two-stage clinical-trials counterexample demonstrating that the un-tilted Section 5.3
multiplicative Bellman recursion fails when running costs depend on the unknown parameter `θ`,
together with multi-action (`U = Bool`) non-vacuity witnesses for both `tiltedOptPolicy` and
`multOptPolicy` (`arXiv:2206.09235v1`, Section 5.3, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2206_09235.ctRate`, `Papers.arxiv_2206_09235.ctRate_mem`,
  `Papers.arxiv_2206_09235.ctPrior`: two-state clinical-trials recovery rates and uniform
  Bernoulli prior.
* `Papers.arxiv_2206_09235.multBellmanW_lt_optValue_clinicalTrials`,
  `Papers.arxiv_2206_09235.not_multOptPolicy_eq_multBellmanW_clinicalTrials`: strict separation
  and disproof of the un-tilted Section 5.3 verification equality under parameter-dependent running
  costs (`\label{sec:med}`, line 1780).
* `Papers.arxiv_2206_09235.strictSubopt_tiltedOptPolicy_clinicalTrials`,
  `Papers.arxiv_2206_09235.strictSubopt_multOptPolicy_clinicalTrials`: multi-action non-vacuity
  witnesses showing strict improvement over suboptimal admissible policies.

## Source correspondence

* Section 5.3 (`\label{sec:med}`, unnumbered theorem at line 1780): analysis of the un-tilted
  multiplicative DP recursion `\eqref{opt-T-1-wa}` on the clinical-trials model.

## Formalization Notes

In Section 5.3 (`\label{sec:med}`, line 1780) of `arXiv:2206.09235v1`, the verification theorem
claims $\min_\pi v_1^\pi(h_1) = v_1^{\pi^*}(h_1) = \kappa^{-1} \ln W_1(x_1, \xi_1)$ using
un-tilted Bayes updates `\eqref{xi-t+1}`. Under parameter-dependent running costs
`c_t(x, u, θ) = if θ then 1 else 0`, `multBellmanW_lt_optValue_clinicalTrials` and
`not_multOptPolicy_eq_multBellmanW_clinicalTrials` show strict inequality
$\kappa^{-1} \ln W_1(x_1, \xi_1) < v_1^{\pi^*}(h_1)$. Both sharp repairs
(`isLeast_mdpPolicyValue_entropic_of_thetaIndepRunning` and
`isLeast_mdpPolicyValue_entropic_tiltedBellmanW`) are proved in
`Papers.arxiv_2206_09235.RiskSensitiveControl`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-! ### Clinical-Trials Discrepancy Counterexample and Multi-Action Non-Vacuity Witnesses -/

section CounterexampleAndWitnesses

/-- Clinical-trials recovery probability `ctRate θ u`: `3 / 4` when `θ = true`, `1 / 4` when
`θ = false`. -/
def ctRate {U : Type*} : Bool → U → ℝ := fun θ _ ↦ if θ then 3 / 4 else 1 / 4

/-- Stagewise clinical-trials recovery probabilities lie in `[0, 1]`. -/
theorem ctRate_mem {U : Type*} (θ : Bool) (u : U) :
    ctRate θ u ∈ Set.Icc (0 : ℝ) 1 := by
  cases θ <;> exact Set.mem_Icc.mpr ⟨by norm_num [ctRate], by norm_num [ctRate]⟩

/-- Uniform Bernoulli(1/2) prior over `Bool` for the clinical-trials witnesses. -/
def ctPrior : ProbabilityMeasure Bool :=
  bernoulliProb (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)

private theorem bernoulliProb_singleton_false (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by
  rw [bernoulliProb_toMeasure]
  simp

private theorem bernoulliProb_singleton_true (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) {true} = ENNReal.ofReal p := by
  rw [bernoulliProb_toMeasure]
  simp

private theorem bayesUpdate_ctKernel_false :
    bayesUpdate (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () false ctPrior =
      bernoulliProb (1 / 4) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) := by
  have hden : bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () false
      ctPrior = ENNReal.ofReal (1 / 2) := by
    have hreal : (bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () false
        ctPrior).toReal = 1 / 2 := by
      rw [bayesDenom_def, ← integral_toReal .of_discrete
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
      change ∫ θ, ((clinicalTrialsKernel ctRate ctRate_mem θ false () : Measure Bool)
        {false}).toReal ∂(ctPrior : Measure Bool) = 1 / 2
      rw [ctPrior, integral_bernoulliProb]
      simp [clinicalTrialsKernel_apply, bernoulliProb_singleton_false, ctRate]
      norm_num
    have hlt : bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () false
        ctPrior < ⊤ :=
      ((lintegral_mono (μ := (ctPrior : Measure Bool)) fun _ ↦ prob_le_one).trans_eq
        (by rw [lintegral_const, one_mul, measure_univ])).trans_lt ENNReal.one_lt_top
    rw [← ENNReal.ofReal_toReal hlt.ne, hreal]
  have hne : bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () false
      ctPrior ≠ 0 := by rw [hden]; norm_num
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hr := bayesUpdate_real_apply_of_ne_zero hne {b}
  have hl : (bayesUpdate (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () false
      ctPrior).toMeasure {b} = ENNReal.ofReal ((bayesUpdate (clinicalTrialsKernel (U := Unit)
        ctRate ctRate_mem) false () false ctPrior).toMeasure.real {b}) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hl, hr]
  cases b
  · rw [bernoulliProb_singleton_false]
    congr 1
    rw [setIntegral_congr_fun .of_discrete
        (g := fun _ ↦ (clinicalTrialsKernel ctRate ctRate_mem false false () : Measure Bool).real
          {false})
        fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ],
      setIntegral_const, smul_eq_mul, ctPrior, integral_bernoulliProb]
    simp [Measure.real, bernoulliProb_singleton_false, clinicalTrialsKernel_apply, ctRate]
    norm_num
  · rw [bernoulliProb_singleton_true]
    congr 1
    rw [setIntegral_congr_fun .of_discrete
        (g := fun _ ↦ (clinicalTrialsKernel ctRate ctRate_mem true false () : Measure Bool).real
          {false})
        fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ],
      setIntegral_const, smul_eq_mul, ctPrior, integral_bernoulliProb]
    simp [Measure.real, bernoulliProb_singleton_false, bernoulliProb_singleton_true,
      clinicalTrialsKernel_apply, ctRate]
    norm_num

private theorem bayesUpdate_ctKernel_true :
    bayesUpdate (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () true ctPrior =
      bernoulliProb (3 / 4) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) := by
  have hden : bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () true
      ctPrior = ENNReal.ofReal (1 / 2) := by
    have hreal : (bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () true
        ctPrior).toReal = 1 / 2 := by
      rw [bayesDenom_def, ← integral_toReal .of_discrete
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
      change ∫ θ, ((clinicalTrialsKernel ctRate ctRate_mem θ false () : Measure Bool)
        {true}).toReal ∂(ctPrior : Measure Bool) = 1 / 2
      rw [ctPrior, integral_bernoulliProb]
      simp [clinicalTrialsKernel_apply, bernoulliProb_singleton_true, ctRate]
      norm_num
    have hlt : bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () true
        ctPrior < ⊤ :=
      ((lintegral_mono (μ := (ctPrior : Measure Bool)) fun _ ↦ prob_le_one).trans_eq
        (by rw [lintegral_const, one_mul, measure_univ])).trans_lt ENNReal.one_lt_top
    rw [← ENNReal.ofReal_toReal hlt.ne, hreal]
  have hne : bayesDenom (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () true
      ctPrior ≠ 0 := by rw [hden]; norm_num
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun b ↦ ?_
  have hr := bayesUpdate_real_apply_of_ne_zero hne {b}
  have hl : (bayesUpdate (clinicalTrialsKernel (U := Unit) ctRate ctRate_mem) false () true
      ctPrior).toMeasure {b} = ENNReal.ofReal ((bayesUpdate (clinicalTrialsKernel (U := Unit)
        ctRate ctRate_mem) false () true ctPrior).toMeasure.real {b}) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hl, hr]
  cases b
  · rw [bernoulliProb_singleton_false]
    congr 1
    rw [setIntegral_congr_fun .of_discrete
        (g := fun _ ↦ (clinicalTrialsKernel ctRate ctRate_mem false false () : Measure Bool).real
          {true})
        fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ],
      setIntegral_const, smul_eq_mul, ctPrior, integral_bernoulliProb]
    simp [Measure.real, bernoulliProb_singleton_false, bernoulliProb_singleton_true,
      clinicalTrialsKernel_apply, ctRate]
    norm_num
  · rw [bernoulliProb_singleton_true]
    congr 1
    rw [setIntegral_congr_fun .of_discrete
        (g := fun _ ↦ (clinicalTrialsKernel ctRate ctRate_mem true false () : Measure Bool).real
          {true})
        fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ],
      setIntegral_const, smul_eq_mul, ctPrior, integral_bernoulliProb]
    simp [Measure.real, bernoulliProb_singleton_true, clinicalTrialsKernel_apply, ctRate]
    norm_num

private theorem sInf_image_univ_unit (f : Unit → ℝ) :
    sInf (f '' (Set.univ : Set Unit)) = f () := by
  have himg : f '' (Set.univ : Set Unit) = {f ()} := by
    ext y
    exact ⟨fun ⟨(), _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨(), Set.mem_univ (), hy.symm⟩⟩
  rw [himg, csInf_singleton]

/-- Two-stage clinical-trials counterexample with parameter-dependent dose-mismatch running cost
`c_t(x, u, θ) = |0 - θ|`: every initial-state-consistent history has strictly positive probability,
yet the un-tilted Bellman value `1⁻¹ * log W₁(x₁, ξ₁) = log((5 + 6 e + 5 e²) / 16)` is strictly
smaller than the true entropic policy value `log((1 + e²) / 2)`. -/
theorem multBellmanW_lt_optValue_clinicalTrials :
    let K := clinicalTrialsKernel (U := Unit) ctRate ctRate_mem
    let U_adm : Set.Icc 1 2 → Bool → Set Unit := fun _ _ ↦ Set.univ
    let c : Set.Icc 1 2 → Bool → Unit → Bool → ℝ := fun _ _ _ θ ↦ if θ then 1 else 0
    let π₀ : Policy Bool Unit 2 := fun _ _ ↦ ()
    let hT : 1 ≤ 2 := by decide
    let ξ₁ := ctPrior
    (∀ (t : Set.Icc 1 2) (h : StateHistory Bool t.val),
      initialState t.2.1 h = false → historyProb K π₀ hT false ξ₁ t.2.2 h ≠ 0) ∧
    mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π₀ hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) =
      Real.log ((1 + Real.exp 2) / 2) ∧
    (1 : ℝ)⁻¹ * Real.log (multBellmanW 1 K U_adm c 1 false ξ₁) =
      Real.log ((5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16) ∧
    (1 : ℝ)⁻¹ * Real.log (multBellmanW 1 K U_adm c 1 false ξ₁) <
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π₀ hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) := by
  intro K U_adm c π₀ hT ξ₁
  have hprob : ∀ (t : Set.Icc 1 2) (h : StateHistory Bool t.val),
      initialState t.2.1 h = false → historyProb K π₀ hT false ξ₁ t.2.2 h ≠ 0 := by
    rintro ⟨t, ht⟩ h hinit
    obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp ht
    dsimp only at h
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl
    · have hh : h = singletonHistory false := by
        rw [← singletonHistory_eq_of_len_one h]
        congr 1
        simpa [currentState_def, initialState_def] using hinit
      rw [hh, bayesianPathLaw_singletonHistory]
      exact one_ne_zero
    · have hh : h = snocHistory (singletonHistory false)
          (currentState (Nat.le_add_left 1 1) h) := by
        conv_lhs => rw [← snocHistory_prefixHistory_currentState h]
        congr 1
        rw [← singletonHistory_eq_of_len_one (prefixHistory (by decide) h)]
        congr 1
        have hi : initialState le_rfl (prefixHistory (by decide) h) = false := by
          rwa [initialState_prefixHistory]
        simpa [currentState_def, initialState_def] using hi
      rw [hh, bayesianPathLaw_snocHistory (t := 1) le_rfl (by decide)
        (by rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero)]
      rw [bayesianPathLaw_singletonHistory, one_mul, currentState_singletonHistory,
        posteriorBelief_singletonHistory]
      have hθ : true ∈ atomSupp ξ₁ := by
        rw [mem_atomSupp_iff, show ξ₁ = ctPrior from rfl, ctPrior, bernoulliProb_singleton_true]
        norm_num
      have hx' : currentState (Nat.le_add_left 1 1) h ∈ atomSupp (K true false ()) := by
        rw [mem_atomSupp_iff]
        cases currentState (Nat.le_add_left 1 1) h <;>
          simp [K, clinicalTrialsKernel_apply, bernoulliProb_singleton_false,
            bernoulliProb_singleton_true] <;> norm_num [ctRate]
      exact bayesUpdate_denom_ne_zero hθ hx'
  have hv : mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π₀ hT false ξ₁
      ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) =
      Real.log ((1 + Real.exp 2) / 2) := by
    rw [mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue one_pos, inv_one, one_mul,
      multPolicyValue_eq_beliefTailMultVal, posteriorBelief_singletonHistory]
    congr 1
    rw [beliefTailMultVal_def]
    have hcost (xs : TailPath Bool 1 2) (θ : Bool) :
        totalTailCost (policyCostSeq c π₀ le_rfl hT (singletonHistory false)) (xs, θ) =
          if θ then 2 else 0 := by
      rw [totalTailCost_def,
        show (Finset.univ : Finset (Set.Icc 1 2)) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
        Finset.sum_pair (by decide)]
      cases θ
      · simp [c]
      · simp [c]; norm_num
    simp_rw [one_mul, hcost, integral_const, probReal_univ, one_smul]
    rw [show ξ₁ = ctPrior from rfl, ctPrior, integral_bernoulliProb]
    simp only [↓reduceIte, Bool.false_eq_true, Real.exp_zero]
    ring
  have hw2 (x₂ : Bool) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
      multBellmanW 1 K U_adm c 2 x₂ (bernoulliProb p hp) =
        (1 - p) + p * Real.exp 1 := by
    rw [multBellmanW_terminal 1 K U_adm c hT x₂ (bernoulliProb p hp),
      show U_adm ⟨2, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x₂ = Set.univ from rfl, sInf_image_univ_unit,
      integral_bernoulliProb]
    simp [c]
  have hw1 : (1 : ℝ)⁻¹ * Real.log (multBellmanW 1 K U_adm c 1 false ξ₁) =
      Real.log ((5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16) := by
    rw [inv_one, one_mul]
    congr 1
    rw [multBellmanW_eq_csInf_multActionObj 1 K U_adm c
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ false ξ₁,
      show U_adm ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ false = Set.univ from rfl,
      sInf_image_univ_unit]
    have hK (θ : Bool) : (K θ false () : Measure Bool) =
        bernoulliProb (ctRate θ ()) (ctRate_mem θ ()) :=
      congrArg (fun ν : ProbabilityMeasure Bool ↦ (ν : Measure Bool))
        (clinicalTrialsKernel_apply ctRate ctRate_mem θ false ())
    rw [multActionObj_def]
    change ∫ θ, ∫ x', Real.exp (1 * c ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ false () θ) *
      multBellmanW 1 K U_adm c 2 x' (bayesUpdate K false () x' ctPrior)
      ∂(K θ false () : Measure Bool) ∂(ctPrior : Measure Bool) = _
    simp_rw [hK, integral_bernoulliProb]
    dsimp only [K] at hw2 ⊢
    rw [bayesUpdate_ctKernel_false, bayesUpdate_ctKernel_true, hw2, hw2, ctPrior,
      integral_bernoulliProb]
    simp only [c, ctRate, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, Real.exp_zero,
      one_mul]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    ring
  refine ⟨hprob, hv, hw1, ?_⟩
  rw [hw1, hv]
  refine Real.log_lt_log (by positivity) ?_
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hdiff : 0 < (1 + Real.exp 2) / 2 - (5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16 := by
    rw [hexp2, show (1 + Real.exp 1 * Real.exp 1) / 2 -
        (5 + 6 * Real.exp 1 + 5 * (Real.exp 1 * Real.exp 1)) / 16 =
      3 * (Real.exp 1 - 1) ^ 2 / 16 by ring]
    have hsub : 0 < Real.exp 1 - 1 := sub_pos.mpr he1
    positivity
  linarith

/-- Concrete multi-action (`U = Bool`, `X = Bool`, `Θ = Bool`, `T = 2`) clinical-trials witness
with parameter-dependent dose-mismatch stage costs `|u - θ|` where `tiltedOptPolicy` strictly
outperforms a suboptimal admissible policy. -/
theorem strictSubopt_tiltedOptPolicy_clinicalTrials :
    let K := clinicalTrialsKernel (U := Bool) ctRate ctRate_mem
    let U_adm : Set.Icc 1 2 → Bool → Set Bool := fun _ _ ↦ Set.univ
    let hU : ∀ t x, (U_adm t x).Nonempty := fun _ _ ↦ Set.univ_nonempty
    let c : Set.Icc 1 2 → Bool → Bool → Bool → ℝ := fun _ _ u θ ↦ if u = θ then 0 else 1
    let hT : 1 ≤ 2 := by decide
    let ξ₁ := ctPrior
    let π_opt := tiltedOptPolicy 1 K U_adm hU c ξ₁
    let π_sub : Policy Bool Bool 2 := fun _ _ ↦ false
    IsAdmissiblePolicy U_adm π_opt ∧ IsAdmissiblePolicy U_adm π_sub ∧
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_opt hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) <
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_sub hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) := by
  intro K U_adm hU c hT ξ₁ π_opt π_sub
  let π_adapt : Policy Bool Bool 2 := fun t h ↦
    if t.val = 1 then false else currentState t.2.1 h
  have hadm_opt : IsAdmissiblePolicy U_adm π_opt :=
    isAdmissiblePolicy_tiltedOptPolicy 1 K U_adm hU c ξ₁
  have hadm_sub : IsAdmissiblePolicy U_adm π_sub :=
    (isAdmissiblePolicy_iff U_adm _).mpr fun _ _ ↦ Set.mem_univ _
  have hadm_adapt : IsAdmissiblePolicy U_adm π_adapt :=
    (isAdmissiblePolicy_iff U_adm _).mpr fun _ _ ↦ Set.mem_univ _
  have hle_opt : mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_opt hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) ≤
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_adapt hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) := by
    rw [mdpPolicyValue_entropic_tiltedOptPolicy_eq one_pos K U_adm hU c hT false ξ₁]
    exact mdpPolicyValue_entropic_ge_tiltedBellmanW one_pos K U_adm hU c hT false ξ₁ hadm_adapt
  refine ⟨hadm_opt, hadm_sub, hle_opt.trans_lt ?_⟩
  clear hadm_opt hadm_sub hadm_adapt hle_opt
  rw [← not_le, mdpPolicyValue_entropic_le_iff_multPolicyValue_le one_pos, not_le]
  rw [multPolicyValue_eq_beliefTailMultVal, multPolicyValue_eq_beliefTailMultVal,
    posteriorBelief_singletonHistory, posteriorBelief_singletonHistory]
  have hsub_val : beliefTailMultVal 1 K c π_sub le_rfl hT (singletonHistory false) ξ₁ =
      (1 + Real.exp 2) / 2 := by
    rw [beliefTailMultVal_def]
    have hcost (xs : TailPath Bool 1 2) (θ : Bool) :
        totalTailCost (policyCostSeq c π_sub le_rfl hT (singletonHistory false)) (xs, θ) =
          if θ then 2 else 0 := by
      rw [totalTailCost_def,
        show (Finset.univ : Finset (Set.Icc 1 2)) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
        Finset.sum_pair (by decide)]
      cases θ
      · simp [c, π_sub]
      · simp [c, π_sub]; norm_num
    simp_rw [one_mul, hcost, integral_const, probReal_univ, one_smul]
    rw [show ξ₁ = ctPrior from rfl, ctPrior, integral_bernoulliProb]
    simp only [↓reduceIte, Bool.false_eq_true, Real.exp_zero]
    ring
  have hadapt_val : beliefTailMultVal 1 K c π_adapt le_rfl hT (singletonHistory false) ξ₁ =
      (3 + 4 * Real.exp 1 + Real.exp 2) / 8 := by
    rw [beliefTailMultVal_def]
    have hinner (θ : Bool) :
        ∫ xs, Real.exp (1 * totalTailCost
            (policyCostSeq c π_adapt le_rfl hT (singletonHistory false)) (xs, θ))
          ∂(tailLawTheta K π_adapt θ (singletonHistory false) : Measure (TailPath Bool 1 2)) =
        if θ then (3 * Real.exp 1 + Real.exp 2) / 4 else (3 + Real.exp 1) / 4 := by
      rw [integral_tailLawTheta_of_lt (t := 1) le_rfl (by decide) .of_finite]
      simp_rw [integral_tailLawTheta_self, totalTailCost_consIoc (by decide : 1 < 2),
        totalTailCost_terminal, sliceCostSeq_policyCostSeq le_rfl (by decide : 1 < 2),
        headCostFun_policyCostSeq]
      dsimp only [K]
      rw [stepKernel_def, clinicalTrialsKernel_apply, integral_bernoulliProb]
      cases θ
      · simp only [ctRate, Bool.false_eq_true, ↓reduceIte, one_div,
          currentState_singletonHistory, Bool.ite_false_left, decide_true, Bool.not_true,
          Bool.and_self, Nat.reduceAdd, currentState_snocHistory, OfNat.ofNat_ne_one, decide_false,
          Bool.not_false, Bool.and_false, add_zero, mul_zero, Real.exp_zero, mul_one,
          Bool.true_eq_false, zero_add, c, π_adapt]
        ring
      · simp only [ctRate, ↓reduceIte, currentState_singletonHistory, Bool.ite_false_left,
          decide_true, Bool.not_true, Bool.and_self, Bool.false_eq_true, Nat.reduceAdd,
          currentState_snocHistory, OfNat.ofNat_ne_one, decide_false, Bool.not_false,
          Bool.and_false, one_mul, add_zero, mul_one, c, π_adapt]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        ring
    simp_rw [hinner]
    rw [show ξ₁ = ctPrior from rfl, ctPrior, integral_bernoulliProb]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [hadapt_val, hsub_val]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  have hdiff : 0 < (1 + Real.exp 2) / 2 - (3 + 4 * Real.exp 1 + Real.exp 2) / 8 := by
    rw [hexp2, show (1 + Real.exp 1 * Real.exp 1) / 2 -
        (3 + 4 * Real.exp 1 + Real.exp 1 * Real.exp 1) / 8 =
      (Real.exp 1 - 1) * (3 * Real.exp 1 - 1) / 8 by ring]
    have h1 : 0 < Real.exp 1 - 1 := by linarith
    have h2 : 0 < 3 * Real.exp 1 - 1 := by linarith
    positivity
  linarith

/-- Concrete multi-action (`U = Bool`, `X = Bool`, `Θ = Bool`, `T = 2`) clinical-trials witness
with parameter-independent stage-1 cost and parameter-dependent stage-2 dose-mismatch cost where
`multOptPolicy` strictly outperforms a suboptimal admissible policy. -/
theorem strictSubopt_multOptPolicy_clinicalTrials :
    let K := clinicalTrialsKernel (U := Bool) ctRate ctRate_mem
    let U_adm : Set.Icc 1 2 → Bool → Set Bool := fun _ _ ↦ Set.univ
    let hU : ∀ t x, (U_adm t x).Nonempty := fun _ _ ↦ Set.univ_nonempty
    let c : Set.Icc 1 2 → Bool → Bool → Bool → ℝ := fun t _ u θ ↦
      if t.val = 1 then (if u then 1 else 0) else (if u = θ then 0 else 1)
    let hT : 1 ≤ 2 := by decide
    let ξ₁ := ctPrior
    let π_opt := multOptPolicy 1 K U_adm hU c ξ₁
    let π_sub : Policy Bool Bool 2 := fun _ _ ↦ false
    (∀ (t : Set.Icc 1 2), t.val < 2 → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂) ∧
      IsAdmissiblePolicy U_adm π_opt ∧ IsAdmissiblePolicy U_adm π_sub ∧
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_opt hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) <
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_sub hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) := by
  intro K U_adm hU c hT ξ₁ π_opt π_sub
  have hc : ∀ (t : Set.Icc 1 2), t.val < 2 → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂ := by
    rintro ⟨t, ht⟩ ht2 x u θ₁ θ₂
    dsimp only at ht2
    have ht₁ := (Set.mem_Icc.mp ht).1
    have ht1 : t = 1 := by omega
    simp [c, ht1]
  let π_adapt : Policy Bool Bool 2 := fun t h ↦
    if t.val = 1 then false else currentState t.2.1 h
  have hadm_opt : IsAdmissiblePolicy U_adm π_opt :=
    isAdmissiblePolicy_multOptPolicy 1 K U_adm hU c ξ₁
  have hadm_sub : IsAdmissiblePolicy U_adm π_sub :=
    (isAdmissiblePolicy_iff U_adm _).mpr fun _ _ ↦ Set.mem_univ _
  have hadm_adapt : IsAdmissiblePolicy U_adm π_adapt :=
    (isAdmissiblePolicy_iff U_adm _).mpr fun _ _ ↦ Set.mem_univ _
  have hle_opt : mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_opt hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) ≤
      mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_adapt hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) := by
    rw [mdpPolicyValue_entropic_multOptPolicy_eq_of_thetaIndepRunning one_pos K U_adm hU c hc
      hT false ξ₁]
    exact mdpPolicyValue_entropic_ge_of_thetaIndepRunning one_pos K U_adm hU c hc
      hT false ξ₁ hadm_adapt
  refine ⟨hc, hadm_opt, hadm_sub, hle_opt.trans_lt ?_⟩
  rw [← not_le, mdpPolicyValue_entropic_le_iff_multPolicyValue_le one_pos, not_le]
  rw [multPolicyValue_eq_beliefTailMultVal, multPolicyValue_eq_beliefTailMultVal,
    posteriorBelief_singletonHistory, posteriorBelief_singletonHistory]
  have hsub_val : beliefTailMultVal 1 K c π_sub le_rfl hT (singletonHistory false) ξ₁ =
      (1 + Real.exp 1) / 2 := by
    rw [beliefTailMultVal_def]
    have hcost (xs : TailPath Bool 1 2) (θ : Bool) :
        totalTailCost (policyCostSeq c π_sub le_rfl hT (singletonHistory false)) (xs, θ) =
          if θ then 1 else 0 := by
      rw [totalTailCost_def,
        show (Finset.univ : Finset (Set.Icc 1 2)) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
        Finset.sum_pair (by decide)]
      cases θ <;> simp [c, π_sub]
    simp_rw [one_mul, hcost, integral_const, probReal_univ, one_smul]
    rw [show ξ₁ = ctPrior from rfl, ctPrior, integral_bernoulliProb]
    simp only [↓reduceIte, Bool.false_eq_true, Real.exp_zero]
    ring
  have hadapt_val : beliefTailMultVal 1 K c π_adapt le_rfl hT (singletonHistory false) ξ₁ =
      (3 + Real.exp 1) / 4 := by
    rw [beliefTailMultVal_def]
    have hinner (θ : Bool) :
        ∫ xs, Real.exp (1 * totalTailCost
            (policyCostSeq c π_adapt le_rfl hT (singletonHistory false)) (xs, θ))
          ∂(tailLawTheta K π_adapt θ (singletonHistory false) : Measure (TailPath Bool 1 2)) =
        (3 + Real.exp 1) / 4 := by
      rw [integral_tailLawTheta_of_lt (t := 1) le_rfl (by decide) .of_finite]
      simp_rw [integral_tailLawTheta_self, totalTailCost_consIoc (by decide : 1 < 2),
        totalTailCost_terminal, sliceCostSeq_policyCostSeq le_rfl (by decide : 1 < 2),
        headCostFun_policyCostSeq]
      dsimp only [K]
      rw [stepKernel_def, clinicalTrialsKernel_apply, integral_bernoulliProb]
      cases θ <;> simp only [ctRate, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        one_div, currentState_singletonHistory, Bool.ite_false_left, decide_true, Bool.not_true,
        Bool.and_self, Nat.reduceAdd, currentState_snocHistory, OfNat.ofNat_ne_one, decide_false,
        Bool.not_false, Bool.and_false, add_zero, zero_add, mul_zero, mul_one, Real.exp_zero,
        c, π_adapt] <;> ring
    simp_rw [hinner]
    rw [show ξ₁ = ctPrior from rfl, ctPrior, integral_bernoulliProb]
    ring
  rw [hadapt_val, hsub_val]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  linarith

/-- Literal negation of the un-tilted Section 5.3 verification equality on the two-stage
clinical-trials counterexample: every initial-state-consistent history has positive probability,
yet `v₁^{multOptPolicy}(h₁) ≠ κ⁻¹ log W₁(x₁, ξ₁)` and `κ⁻¹ log W₁(x₁, ξ₁)` is not the minimum
policy value over admissible policies. -/
theorem not_multOptPolicy_eq_multBellmanW_clinicalTrials :
    let K := clinicalTrialsKernel (U := Unit) ctRate ctRate_mem
    let U_adm : Set.Icc 1 2 → Bool → Set Unit := fun _ _ ↦ Set.univ
    let hU : ∀ t x, (U_adm t x).Nonempty := fun _ _ ↦ Set.univ_nonempty
    let c : Set.Icc 1 2 → Bool → Unit → Bool → ℝ := fun _ _ _ θ ↦ if θ then 1 else 0
    let hT : 1 ≤ 2 := by decide
    let ξ₁ := ctPrior
    let π_star := multOptPolicy 1 K U_adm hU c ξ₁
    (∀ (t : Set.Icc 1 2) (h : StateHistory Bool t.val),
      initialState t.2.1 h = false → historyProb K π_star hT false ξ₁ t.2.2 h ≠ 0) ∧
    mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π_star hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false) ≠
      (1 : ℝ)⁻¹ * Real.log (multBellmanW 1 K U_adm c 1 false ξ₁) ∧
    ¬ IsLeast ((fun π ↦ mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT
        false ξ₁ ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory false)) ''
          {π | IsAdmissiblePolicy U_adm π})
        ((1 : ℝ)⁻¹ * Real.log (multBellmanW 1 K U_adm c 1 false ξ₁)) := by
  intro K U_adm hU c hT ξ₁ π_star
  let π₀ : Policy Bool Unit 2 := fun _ _ ↦ ()
  have hpi : π_star = π₀ := by funext _ _; rfl
  obtain ⟨hprob, _, _, hlt⟩ := multBellmanW_lt_optValue_clinicalTrials
  refine ⟨fun t h hi ↦ hpi ▸ hprob t h hi, ?_, ?_⟩
  · rw [hpi]; exact hlt.ne'
  · rintro ⟨⟨π, _, heq⟩, _⟩
    have hπ₀ : π = π₀ := by funext _ _; rfl
    rw [hπ₀] at heq
    dsimp only at heq
    exact hlt.ne' heq

end CounterexampleAndWitnesses

end Papers.arxiv_2206_09235
