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

public import Papers.arxiv_2206_09235.FilterModels
public import Papers.arxiv_2206_09235.OptimalControl

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Risk-Sensitive Control, Multiplicative Bellman Recursion, and Cost-Tilted Bayes DP

Formalization of risk-sensitive optimal control under model uncertainty for the entropic dynamic
risk filter, the multiplicative exponential criterion and Bellman recursion, and the general
exponentially cost-tilted Bayes dynamic programming verification (`arXiv:2206.09235v1`, Section
5.3, under standard Lean axioms). Concrete clinical-trials counterexamples and multi-action
non-vacuity witnesses live in `Papers.arxiv_2206_09235.RiskSensitiveWitnesses`.

## Main declarations

* `Papers.arxiv_2206_09235.multPolicyValue`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_entropic_le_iff_multPolicyValue_le`.
* `Papers.arxiv_2206_09235.multBellmanW`, `Papers.arxiv_2206_09235.multOptSelector`,
  `Papers.arxiv_2206_09235.multOptPolicy`, `Papers.arxiv_2206_09235.multGlobalOptPolicy`,
  `Papers.arxiv_2206_09235.multMarginalOp`, `Papers.arxiv_2206_09235.multTransitionOp`,
  `Papers.arxiv_2206_09235.multBellmanW_eq_sInf_multMarginalOp`,
  `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_entropic_of_thetaIndepRunning`,
  `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_entropic_qmp_of_thetaIndepRunning`.
* `Papers.arxiv_2206_09235.tiltedBayesUpdate`, `Papers.arxiv_2206_09235.tiltedBellmanW`,
  `Papers.arxiv_2206_09235.tiltedOptSelector`, `Papers.arxiv_2206_09235.tiltedOptPolicy`,
  `Papers.arxiv_2206_09235.beliefTailMultVal`,
  `Papers.arxiv_2206_09235.multPolicyValue_eq_beliefTailMultVal`,
  `Papers.arxiv_2206_09235.isLeast_mdpPolicyValue_entropic_tiltedBellmanW`.

## Source correspondence

* Section 5.3, Eqs. (5.17)–(5.19): multiplicative exponential objective $w_t^\pi(h_t)$, log-MGF
  identity $v_t^\pi(h_t) = \kappa^{-1} \ln w_t^\pi(h_t)$, and problem equivalence.
* Section 5.3, Eqs. (5.20)–(5.26): multiplicative Bellman recursion $W_t$,
  quasi-Markov selector $\varphi_t$, operator representation via $(\widehat{\rho}_t, \sigma_t)$,
  and optimality verification when running costs $c_1, \dots, c_{T-1}$ are independent of $\theta$.

## Formalization Notes

In Section 5.3 of `arXiv:2206.09235v1`, the backward recursion Eq. (5.25) propagates the
parameter belief via the un-tilted Bayes operator of Lemma 5.2. When running costs $c_t$ for
$t < T$ depend on $\theta$ (as in the clinical-trials dose-mismatch cost $|u - \theta|$), the
exponential factor $e^{\kappa c_t(x, u, \theta)}$ tilts the conditional distribution of $\Theta$
given $X_{t+1}$; `RiskSensitiveWitnesses.multBellmanW_lt_optValue_clinicalTrials` exhibits a
two-stage clinical-trials instance where $\kappa^{-1} \ln W_1(x_1, \xi_1) < v_1^{\pi_0}(h_1)$.
Propagating beliefs via `tiltedBayesUpdate` restores unconditional optimality for all stage cost
functions (`isLeast_mdpPolicyValue_entropic_tiltedBellmanW`), and reduces to the Section 5.3
un-tilted recursion whenever running costs $c_1, \dots, c_{T-1}$ do not depend on $\theta$
(`isLeast_mdpPolicyValue_entropic_of_thetaIndepRunning` and
`isLeast_mdpPolicyValue_entropic_qmp_of_thetaIndepRunning`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-! ### 1. Multiplicative Exponential Criterion and Problem Equivalence -/

private theorem integral_pos_of_forall_pos {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : ∀ a, 0 < f a) : 0 < ∫ a, f a ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun a ↦ (hf a).le) .of_finite,
    show Function.support f = Set.univ from Set.eq_univ_iff_forall.mpr fun a ↦ (hf a).ne',
    measure_univ]
  exact zero_lt_one

private theorem integral_condProbTheta_consIoc {X Θ : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Nonempty X] [Finite Θ] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] {t T : ℕ} (ht : t < T) (P : TailJointProb X Θ t T) (θ : Θ)
    (f : TailPath X t T → ℝ) :
    ∫ xs, f xs ∂(condProbTheta P θ : Measure (TailPath X t T)) =
      ∫ x, (∫ ys, f (consIoc x ys)
        ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)))
        ∂(firstStepCondProb ht P θ : Measure X) := by
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype (TailPath X (t + 1) T) := Fintype.ofFinite _
  have _ : Fintype (TailPath X t T) := Fintype.ofFinite _
  rw [integral_fintype .of_finite, integral_fintype .of_finite]
  simp_rw [integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (tailPathSuccEquiv X ht).symm _ _ fun p ↦ ?_).symm
  rcases p with ⟨x, ys⟩
  rw [tailPathSuccEquiv_symm_apply, ← mul_assoc]
  congr 1
  have hm := mul_condSliceTailProb_apply ht P θ x (measurableSet_singleton ys)
  rw [Set.image_singleton] at hm
  simp only [Measure.real, ← ENNReal.toReal_mul, hm]

private theorem entropicDynamicRiskFilter_eq_log_integral_exp {X Θ : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X] [Finite Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {κ : ℝ} (hκ : 0 < κ) {T : ℕ}
    (t : Set.Icc 1 T) (Z : CondCostSeq X Θ t.val T) (P : TailJointProb X Θ t.val T) :
    entropicDynamicRiskFilter X Θ κ T t Z P =
      κ⁻¹ * Real.log (∫ p, Real.exp (κ * totalTailCost Z p)
        ∂(P : Measure (TailPath X t.val T × Θ))) := by
  rcases t with ⟨t, ht₁, htT⟩
  dsimp only at Z P ⊢
  induction hk : T - t generalizing t with
  | zero =>
    obtain rfl : t = T := by omega
    rw [entropicDynamicRiskFilter_def,
      mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨ht₁, htT⟩),
      entropicRiskMap_apply, entropicRisk_apply]
    congr 2
    conv_rhs => rw [← semidirectProb_marginalTheta_condKernelTheta P]
    rw [integral_semidirectProb (marginalTheta P) (condKernelTheta P) .of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    simp_rw [totalTailCost_terminal]
    rw [integral_const, probReal_univ, one_smul]
  | succ k ih =>
    have ht : t < T := by omega
    rw [entropicDynamicRiskFilter_def,
      mkDynamicRiskFilter_lt (Set.mem_Icc.mpr ⟨ht₁, htT⟩) ht,
      entropicRiskMap_apply, entropicRisk_apply]
    congr 2
    conv_rhs => rw [← semidirectProb_marginalTheta_condKernelTheta P]
    rw [integral_semidirectProb (marginalTheta P) (condKernelTheta P) .of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    have hstep (x : X) :
        mkDynamicRiskFilter (fun _ ↦ entropicRiskMap Θ κ) (fun _ _ ↦ entropicRiskMap X κ)
          ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩ (sliceCostSeq Z x)
          (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) =
        κ⁻¹ * Real.log (∫ ys, Real.exp (κ * totalTailCost (sliceCostSeq Z x) (ys, θ))
          ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T))) := by
      have h1 := ih (t + 1) (Nat.le_add_left 1 t) ht (sliceCostSeq Z x)
        (sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x) (by omega)
      rw [entropicDynamicRiskFilter_def] at h1
      rw [h1, sliceTailProb_diracSemidirectProb_eq, integral_prod _ .of_finite]
      simp only [integral_dirac]
    simp_rw [hstep, entropicRiskMap_apply, entropicRisk_apply]
    have hpos_ys (x : X) : 0 < ∫ ys, Real.exp (κ * totalTailCost (sliceCostSeq Z x) (ys, θ))
        ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)) :=
      integral_pos_of_forall_pos _ fun _ ↦ Real.exp_pos _
    have hX : ∫ x, Real.exp (κ * (κ⁻¹ * Real.log
          (∫ ys, Real.exp (κ * totalTailCost (sliceCostSeq Z x) (ys, θ))
            ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)))))
          ∂(firstStepCondProb ht P θ : Measure X) =
        ∫ x, (∫ ys, Real.exp (κ * totalTailCost (sliceCostSeq Z x) (ys, θ))
          ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)))
          ∂(firstStepCondProb ht P θ : Measure X) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [mul_inv_cancel_left₀ hκ.ne', Real.exp_log (hpos_ys x)]
    have hpos_X : 0 < ∫ x, (∫ ys, Real.exp (κ * totalTailCost (sliceCostSeq Z x) (ys, θ))
        ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)))
        ∂(firstStepCondProb ht P θ : Measure X) :=
      integral_pos_of_forall_pos _ hpos_ys
    rw [hX, mul_add, Real.exp_add, mul_inv_cancel_left₀ hκ.ne', Real.exp_log hpos_X,
      ← condProbTheta_toMeasure, integral_condProbTheta_consIoc ht P θ, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ys ↦ ?_)
    dsimp only
    rw [totalTailCost_consIoc ht, mul_add, Real.exp_add]

section MultiplicativeCriterion

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Nonempty X]
  [Finite Θ] [MeasurableSingletonClass Θ]

/-- Multiplicative exponential policy objective
`w_t^π(h_t) = E^π[exp(κ ∑_{k=t}^T c_k(X_k, π_k, Θ)) | H_t = h_t]`. -/
def multPolicyValue {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) : ℝ :=
  ∫ p, Real.exp (κ * totalTailCost (policyCostSeq c π t.2.1 t.2.2 h) p)
    ∂(tailJointLaw K π hT x₁ ξ₁ t.2.2 h : Measure (TailPath X t.val T × Θ))

theorem multPolicyValue_def {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) :
    multPolicyValue κ K c π hT x₁ ξ₁ t h =
      ∫ p, Real.exp (κ * totalTailCost (policyCostSeq c π t.2.1 t.2.2 h) p)
        ∂(tailJointLaw K π hT x₁ ξ₁ t.2.2 h : Measure (TailPath X t.val T × Θ)) := (rfl)

/-- The multiplicative exponential policy objective `multPolicyValue` is strictly positive. -/
theorem multPolicyValue_pos {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) :
    0 < multPolicyValue κ K c π hT x₁ ξ₁ t h :=
  integral_pos_of_forall_pos _ fun _ ↦ Real.exp_pos _

/-- Terminal-stage formula `w_T^π(h_T) = ∫_Θ exp(κ c_T(x_T, π_T(h_T), θ)) dξ_T^{π, h_T}(θ)`. -/
theorem multPolicyValue_terminal {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (h : StateHistory X T) :
    multPolicyValue κ K c π hT x₁ ξ₁ ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h =
      ∫ θ, Real.exp (κ * c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ (currentState hT h)
          (π ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h) θ)
        ∂(posteriorBelief K π hT x₁ ξ₁ le_rfl h : Measure Θ) := by
  rw [multPolicyValue_def, tailJointLaw_def,
    integral_semidirectProb (posteriorBelief K π hT x₁ ξ₁ le_rfl h) (tailLawKernel K π h)
      .of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp_rw [totalTailCost_terminal, headCostFun_policyCostSeq]
  rw [integral_const, probReal_univ, one_smul]

/-- Exact logarithmic identity `v_t^π(h_t) = κ⁻¹ log w_t^π(h_t)` relating the entropic policy
risk value to the multiplicative exponential objective when `0 < κ`. -/
theorem mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T)
    (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁ t h =
      κ⁻¹ * Real.log (multPolicyValue κ K c π hT x₁ ξ₁ t h) := by
  rw [mdpPolicyValue_def, entropicDynamicRiskFilter_eq_log_integral_exp hκ, multPolicyValue_def]

/-- Order equivalence between minimizing the entropic policy risk `v_t^π(h_t)` and minimizing
the multiplicative exponential criterion `w_t^π(h_t)` when `0 < κ`. -/
theorem mdpPolicyValue_entropic_le_iff_multPolicyValue_le {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π₁ π₂ : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T)
    (h : StateHistory X t.val) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π₁ hT x₁ ξ₁ t h ≤
        mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π₂ hT x₁ ξ₁ t h ↔
      multPolicyValue κ K c π₁ hT x₁ ξ₁ t h ≤ multPolicyValue κ K c π₂ hT x₁ ξ₁ t h := by
  rw [mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue hκ,
    mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue hκ,
    mul_le_mul_iff_right₀ (inv_pos.mpr hκ),
    Real.log_le_log_iff (multPolicyValue_pos κ K c π₁ hT x₁ ξ₁ t h)
      (multPolicyValue_pos κ K c π₂ hT x₁ ξ₁ t h)]

end MultiplicativeCriterion

/-! ### 2. Multiplicative Bellman Recursion and Operator Representation -/

private theorem exists_mem_eq_csInf_image {U : Type*} [Finite U] {S : Set U} (hS : S.Nonempty)
    (f : U → ℝ) : ∃ u ∈ S, f u = sInf (f '' S) ∧ ∀ v ∈ S, f u ≤ f v := by
  obtain ⟨u, hu, hmin⟩ := Set.exists_min_image S f S.toFinite hS
  refine ⟨u, hu, le_antisymm ?_ ?_, hmin⟩
  · exact le_csInf (hS.image f) (by rintro _ ⟨v, hv, rfl⟩; exact hmin v hv)
  · exact csInf_le (S.toFinite.image f).bddBelow (Set.mem_image_of_mem f hu)

private def minSelector {U : Type*} [Finite U] {S : Set U} (hS : S.Nonempty) (f : U → ℝ) : U :=
  (exists_mem_eq_csInf_image hS f).choose

private theorem minSelector_mem {U : Type*} [Finite U] {S : Set U} (hS : S.Nonempty) (f : U → ℝ) :
    minSelector hS f ∈ S :=
  (exists_mem_eq_csInf_image hS f).choose_spec.1

private theorem minSelector_eq_csInf {U : Type*} [Finite U] {S : Set U} (hS : S.Nonempty)
    (f : U → ℝ) : f (minSelector hS f) = sInf (f '' S) :=
  (exists_mem_eq_csInf_image hS f).choose_spec.2.1

private theorem minSelector_le {U : Type*} [Finite U] {S : Set U} (hS : S.Nonempty) (f : U → ℝ)
    {v : U} (hv : v ∈ S) : f (minSelector hS f) ≤ f v :=
  (exists_mem_eq_csInf_image hS f).choose_spec.2.2 v hv

section MultiplicativeBellman

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Un-tilted multiplicative Bellman value function `W_t(x, ξ)` with boundary `W_{T+1} ≡ 1` and
standard Bayes belief transition `bayesUpdate`. -/
def multBellmanW {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : ℕ) (x : X) (ξ : ProbabilityMeasure Θ) : ℝ :=
  if ht : 1 ≤ t ∧ t ≤ T then
    sInf ((fun u ↦ ∫ θ, ∫ x', Real.exp (κ * c ⟨t, Set.mem_Icc.mpr ht⟩ x u θ) *
      multBellmanW κ K U_adm c (t + 1) x' (bayesUpdate K x u x' ξ)
      ∂(K θ x u : Measure X) ∂(ξ : Measure Θ)) '' U_adm ⟨t, Set.mem_Icc.mpr ht⟩ x)
  else 1
termination_by T + 1 - t

/-- Action-value integrand minimized at stage `t` in the un-tilted multiplicative DP recursion. -/
def multActionObj {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) (u : U) : ℝ :=
  ∫ θ, ∫ x', Real.exp (κ * c t x u θ) *
    multBellmanW κ K U_adm c (t.val + 1) x' (bayesUpdate K x u x' ξ)
    ∂(K θ x u : Measure X) ∂(ξ : Measure Θ)

theorem multActionObj_def {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) (u : U) :
    multActionObj κ K U_adm c t x ξ u =
      ∫ θ, ∫ x', Real.exp (κ * c t x u θ) *
        multBellmanW κ K U_adm c (t.val + 1) x' (bayesUpdate K x u x' ξ)
        ∂(K θ x u : Measure X) ∂(ξ : Measure Θ) := (rfl)

@[simp, grind =] theorem multBellmanW_succ_horizon {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (x : X) (ξ : ProbabilityMeasure Θ) :
    multBellmanW κ K U_adm c (T + 1) x ξ = 1 := by
  rw [multBellmanW, dite_eq_right (by omega)]

theorem multBellmanW_eq_csInf_multActionObj {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    multBellmanW κ K U_adm c t.val x ξ =
      sInf (multActionObj κ K U_adm c t x ξ '' U_adm t x) := by
  rcases t with ⟨t, ht⟩
  obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp ht
  conv_lhs => rw [multBellmanW]
  exact dite_eq_left ⟨ht₁, htT⟩

/-- Terminal-stage multiplicative Bellman equation
`W_T(x, ξ) = inf_{u ∈ U_adm(T, x)} ∫_Θ exp(κ c_T(x, u, θ)) dξ(θ)`. -/
theorem multBellmanW_terminal {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T)
    (x : X) (ξ : ProbabilityMeasure Θ) :
    multBellmanW κ K U_adm c T x ξ =
      sInf ((fun u ↦ ∫ θ, Real.exp (κ * c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x u θ)
        ∂(ξ : Measure Θ)) '' U_adm ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x) := by
  rw [multBellmanW_eq_csInf_multActionObj κ K U_adm c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ x ξ]
  congr 1; ext y; constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
  · simp [multActionObj]
  · simp [multActionObj]

/-- Greedy quasi-Markov control selector `φ_t(x, ξ)` attaining `multBellmanW` on `U_adm t x`. -/
def multOptSelector [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) : U :=
  minSelector (hU t x) (multActionObj κ K U_adm c t x ξ)

theorem multOptSelector_mem [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    multOptSelector κ K U_adm hU c t x ξ ∈ U_adm t x :=
  minSelector_mem (hU t x) _

theorem multActionObj_multOptSelector [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    multActionObj κ K U_adm c t x ξ (multOptSelector κ K U_adm hU c t x ξ) =
      multBellmanW κ K U_adm c t.val x ξ :=
  (minSelector_eq_csInf (hU t x) _).trans
    (multBellmanW_eq_csInf_multActionObj κ K U_adm c t x ξ).symm

/-- `multOptSelector` minimizes `multActionObj` over `U_adm t x`. -/
theorem isMinOn_multOptSelector [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    IsMinOn (multActionObj κ K U_adm c t x ξ) (U_adm t x)
      (multOptSelector κ K U_adm hU c t x ξ) :=
  isMinOn_iff.mpr fun _ hv ↦ minSelector_le (hU t x) _ hv

private def propagatedBelief {T : ℕ}
    (upd : Set.Icc 1 T → X → U → X → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (φ : Set.Icc 1 T → X → ProbabilityMeasure Θ → U) (ξ₁ : ProbabilityMeasure Θ) :
    ∀ {t : ℕ} (_ht₁ : 1 ≤ t) (_htT : t ≤ T), StateHistory X t → ProbabilityMeasure Θ
  | 0, ht₁, _, _ => nomatch ht₁
  | 1, _, _, _ => ξ₁
  | s + 2, _, htT, h =>
      let hs₁ : 1 ≤ s + 1 := Nat.le_add_left 1 s
      let hsT : s + 1 ≤ T := (Nat.le_succ (s + 1)).trans htT
      let hp := prefixHistory (Nat.le_succ (s + 1)) h
      let ξp := propagatedBelief upd φ ξ₁ hs₁ hsT hp
      let xp := currentState hs₁ hp
      upd ⟨s + 1, Set.mem_Icc.mpr ⟨hs₁, hsT⟩⟩ xp
        (φ ⟨s + 1, Set.mem_Icc.mpr ⟨hs₁, hsT⟩⟩ xp ξp)
        (currentState (Nat.le_add_left 1 (s + 1)) h) ξp

omit [MeasurableSpace X] in
private theorem propagatedBelief_one {T : ℕ}
    (upd : Set.Icc 1 T → X → U → X → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (φ : Set.Icc 1 T → X → ProbabilityMeasure Θ → U) (ξ₁ : ProbabilityMeasure Θ)
    (hT : 1 ≤ T) (h : StateHistory X 1) :
    propagatedBelief upd φ ξ₁ le_rfl hT h = ξ₁ := (rfl)

omit [MeasurableSpace X] in
private theorem propagatedBelief_snocHistory {t T : ℕ}
    (upd : Set.Icc 1 T → X → U → X → ProbabilityMeasure Θ → ProbabilityMeasure Θ)
    (φ : Set.Icc 1 T → X → ProbabilityMeasure Θ → U) (ξ₁ : ProbabilityMeasure Θ)
    (ht₁ : 1 ≤ t) (ht : t < T) (h : StateHistory X t) (x' : X) :
    propagatedBelief upd φ ξ₁ (Nat.le_add_left 1 t) ht (snocHistory h x') =
      let ξt := propagatedBelief upd φ ξ₁ ht₁ ht.le h
      let xt := currentState ht₁ h
      upd ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ xt
        (φ ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ xt ξt) x' ξt := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht₁
  simp [propagatedBelief]

/-- Candidate optimal policy `π*` generated from `multOptSelector` and standard `bayesUpdate`. -/
def multOptPolicy [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  fun t h ↦ multOptSelector κ K U_adm hU c t (currentState t.2.1 h)
    (propagatedBelief (fun _ ↦ bayesUpdate K) (multOptSelector κ K U_adm hU c) ξ₁ t.2.1 t.2.2 h)

/-- Admissibility of the candidate optimal policy `multOptPolicy`. -/
theorem isAdmissiblePolicy_multOptPolicy [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (multOptPolicy κ K U_adm hU c ξ₁) :=
  (isAdmissiblePolicy_iff U_adm _).mpr fun t _ ↦ multOptSelector_mem κ K U_adm hU c t _ _

/-- Strict positivity `0 < W_t(x, ξ)` of `multBellmanW` at all stages `t : ℕ`. -/
theorem multBellmanW_pos [Finite X] [MeasurableSingletonClass X] [Finite Θ]
    [MeasurableSingletonClass Θ] [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : ℕ) (x : X) (ξ : ProbabilityMeasure Θ) :
    0 < multBellmanW κ K U_adm c t x ξ := by
  induction hk : T + 1 - t generalizing t x ξ with
  | zero =>
    rw [multBellmanW, dite_eq_right (by omega)]
    exact zero_lt_one
  | succ k ih =>
    by_cases ht : 1 ≤ t ∧ t ≤ T
    · rw [← multActionObj_multOptSelector κ K U_adm hU c ⟨t, Set.mem_Icc.mpr ht⟩ x ξ]
      refine integral_pos_of_forall_pos _ fun θ ↦ integral_pos_of_forall_pos _ fun x' ↦ ?_
      exact mul_pos (Real.exp_pos _) (ih (t + 1) x' _ (by omega))
    · rw [multBellmanW, dite_eq_right ht]
      exact zero_lt_one

/-- Exponential marginal operator `ρ̂_t(f; ξ) = ∫_Θ exp(κ f(θ)) dξ(θ)` of the multiplicative DP. -/
def multMarginalOp (κ : ℝ) (f : Θ → ℝ) (ξ : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, Real.exp (κ * f θ) ∂(ξ : Measure Θ)

@[simp, grind =] theorem multMarginalOp_apply (κ : ℝ) (f : Θ → ℝ) (ξ : ProbabilityMeasure Θ) :
    multMarginalOp κ f ξ = ∫ θ, Real.exp (κ * f θ) ∂(ξ : Measure Θ) := (rfl)

/-- Logarithmic transition operator `σ_t(h; ν) = κ⁻¹ log ∫_X h(x') dν(x')` of the multiplicative
DP representation. -/
def multTransitionOp (κ : ℝ) (h : X → ℝ) (ν : ProbabilityMeasure X) : ℝ :=
  κ⁻¹ * Real.log (∫ x', h x' ∂(ν : Measure X))

@[simp, grind =] theorem multTransitionOp_apply (κ : ℝ) (h : X → ℝ) (ν : ProbabilityMeasure X) :
    multTransitionOp κ h ν = κ⁻¹ * Real.log (∫ x', h x' ∂(ν : Measure X)) := (rfl)

/-- Operator representation of the multiplicative Bellman recursion `W_t(x, ξ)` in terms of
`multMarginalOp` and `multTransitionOp` when `0 < κ`. -/
theorem multBellmanW_eq_sInf_multMarginalOp [Finite X] [MeasurableSingletonClass X] [Finite Θ]
    [MeasurableSingletonClass Θ] [Finite U] {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    multBellmanW κ K U_adm c t.val x ξ =
      sInf ((fun u ↦ multMarginalOp κ (fun θ ↦ c t x u θ +
        multTransitionOp κ (fun x' ↦ multBellmanW κ K U_adm c (t.val + 1) x'
          (bayesUpdate K x u x' ξ)) (K θ x u)) ξ) '' U_adm t x) := by
  rw [multBellmanW_eq_csInf_multActionObj]
  congr 1; refine Set.image_congr fun u _ ↦ ?_
  dsimp only [multActionObj, multMarginalOp, multTransitionOp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  have hpos : 0 < ∫ x', multBellmanW κ K U_adm c (t.val + 1) x' (bayesUpdate K x u x' ξ)
      ∂(K θ x u : Measure X) :=
    integral_pos_of_forall_pos _ fun x' ↦ multBellmanW_pos κ K U_adm hU c (t.val + 1) x' _
  rw [integral_const_mul, mul_add, Real.exp_add, mul_inv_cancel_left₀ hκ.ne', Real.exp_log hpos]

end MultiplicativeBellman

/-! ### 3. Exponentially Cost-Tilted Bayes DP and Optimality Verification -/

section TiltedBayesAndVerification

variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Unnormalized cost-tilted observation likelihood
`∫⁻ θ, ENNReal.ofReal (exp(κ c_t(x, u, θ))) * K_θ({x'} | x, u) dξ(θ)`. -/
abbrev tiltedBayesDenom (κ : ℝ) (c_t : X → U → Θ → ℝ) (K : TransitionLaw X U Θ)
    (x : X) (u : U) (x' : X) (ξ : ProbabilityMeasure Θ) : ℝ≥0∞ :=
  ∫⁻ θ, ENNReal.ofReal (Real.exp (κ * c_t x u θ)) * (K θ x u).toMeasure {x'} ∂(ξ : Measure Θ)

/-- Exponentially cost-tilted Bayes belief update `ξ̃^{κ, c_t, u, x', ξ}` weighting each parameter
`θ` by `exp(κ c_t(x, u, θ)) * K_θ({x'} | x, u)` with prior fallback on zero-mass transitions. -/
def tiltedBayesUpdate (κ : ℝ) (c_t : X → U → Θ → ℝ) (K : TransitionLaw X U Θ)
    (x : X) (u : U) (x' : X) (ξ : ProbabilityMeasure Θ) : ProbabilityMeasure Θ :=
  if h : tiltedBayesDenom κ c_t K x u x' ξ = 0 ∨ tiltedBayesDenom κ c_t K x u x' ξ = ⊤ then ξ
  else
    @Measure.toProbabilityMeasure _ _
      ((tiltedBayesDenom κ c_t K x u x' ξ)⁻¹ • ξ.toMeasure.withDensity
        fun θ ↦ ENNReal.ofReal (Real.exp (κ * c_t x u θ)) * (K θ x u).toMeasure {x'})
      ⟨by
        rcases not_or.mp h with ⟨h0, htop⟩
        rw [smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul,
          ENNReal.inv_mul_cancel h0 htop]⟩

private theorem tiltedBayesDenom_ne_top [Finite Θ] (κ : ℝ) (c_t : X → U → Θ → ℝ)
    (K : TransitionLaw X U Θ) (x : X) (u : U) (x' : X) (ξ : ProbabilityMeasure Θ) :
    tiltedBayesDenom κ c_t K x u x' ξ ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (Set.toFinite (Set.range fun θ ↦ Real.exp (κ * c_t x u θ))).bddAbove
  have hle : tiltedBayesDenom κ c_t K x u x' ξ ≤ ENNReal.ofReal M := by
    calc tiltedBayesDenom κ c_t K x u x' ξ
        ≤ ∫⁻ _, ENNReal.ofReal M * 1 ∂(ξ : Measure Θ) :=
          lintegral_mono fun θ ↦ mul_le_mul' (ENNReal.ofReal_le_ofReal (hM ⟨θ, rfl⟩)) prob_le_one
      _ = ENNReal.ofReal M := by simp
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

theorem tiltedBayesUpdate_eq_of_eq_zero (κ : ℝ) (c_t : X → U → Θ → ℝ) (K : TransitionLaw X U Θ)
    (x : X) (u : U) (x' : X) (ξ : ProbabilityMeasure Θ)
    (h0 : tiltedBayesDenom κ c_t K x u x' ξ = 0) :
    tiltedBayesUpdate κ c_t K x u x' ξ = ξ := by
  unfold tiltedBayesUpdate
  exact dite_eq_left (Or.inl h0)

theorem tiltedBayesUpdate_toMeasure_of_ne_zero [Finite Θ] (κ : ℝ) (c_t : X → U → Θ → ℝ)
    (K : TransitionLaw X U Θ) (x : X) (u : U) (x' : X) (ξ : ProbabilityMeasure Θ)
    (hne : tiltedBayesDenom κ c_t K x u x' ξ ≠ 0) :
    (tiltedBayesUpdate κ c_t K x u x' ξ).toMeasure =
      (tiltedBayesDenom κ c_t K x u x' ξ)⁻¹ • ξ.toMeasure.withDensity
        fun θ ↦ ENNReal.ofReal (Real.exp (κ * c_t x u θ)) * (K θ x u).toMeasure {x'} := by
  unfold tiltedBayesUpdate
  have hnot : ¬ (tiltedBayesDenom κ c_t K x u x' ξ = 0 ∨
      tiltedBayesDenom κ c_t K x u x' ξ = ⊤) :=
    not_or.mpr ⟨hne, tiltedBayesDenom_ne_top κ c_t K x u x' ξ⟩
  rw [dite_eq_right hnot, Measure.coe_toProbabilityMeasure]

/-- Unconditional real disintegration identity for `tiltedBayesUpdate`. -/
theorem mul_integral_tiltedBayesUpdate [Finite Θ] [MeasurableSingletonClass Θ] (κ : ℝ)
    (c_t : X → U → Θ → ℝ) (K : TransitionLaw X U Θ) (x : X) (u : U) (x' : X)
    (ξ : ProbabilityMeasure Θ) (g : Θ → ℝ) :
    (∫ θ, Real.exp (κ * c_t x u θ) * (K θ x u : Measure X).real {x'} ∂(ξ : Measure Θ)) *
        (∫ θ, g θ ∂(tiltedBayesUpdate κ c_t K x u x' ξ : Measure Θ)) =
      ∫ θ, Real.exp (κ * c_t x u θ) * (K θ x u : Measure X).real {x'} * g θ
        ∂(ξ : Measure Θ) := by
  have _ : Fintype Θ := Fintype.ofFinite Θ
  let w : Θ → ℝ≥0∞ := fun θ ↦
    ENNReal.ofReal (Real.exp (κ * c_t x u θ)) * (K θ x u).toMeasure {x'}
  have hw_top (θ : Θ) : w θ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hw_real (θ : Θ) : (w θ).toReal =
      Real.exp (κ * c_t x u θ) * (K θ x u : Measure X).real {x'} := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, Measure.real]
  have hden_real : (tiltedBayesDenom κ c_t K x u x' ξ).toReal =
      ∫ θ, Real.exp (κ * c_t x u θ) * (K θ x u : Measure X).real {x'} ∂(ξ : Measure Θ) := by
    rw [← integral_congr_ae (Filter.Eventually.of_forall hw_real)]
    exact (integral_toReal .of_discrete
      (Filter.Eventually.of_forall fun θ ↦ (hw_top θ).lt_top)).symm
  by_cases h0 : tiltedBayesDenom κ c_t K x u x' ξ = 0
  · have hden0 : ∫ θ, Real.exp (κ * c_t x u θ) * (K θ x u : Measure X).real {x'}
        ∂(ξ : Measure Θ) = 0 := by rw [← hden_real, h0, ENNReal.toReal_zero]
    rw [hden0, zero_mul]
    have hae := (lintegral_eq_zero_iff .of_discrete).mp h0
    refine (integral_eq_zero_of_ae (hae.mono fun θ hθ ↦ ?_)).symm
    simp only [Pi.zero_apply] at hθ ⊢
    have hw0 : Real.exp (κ * c_t x u θ) * (K θ x u : Measure X).real {x'} = 0 := by
      rw [← hw_real θ]; dsimp only [w]; rw [hθ, ENNReal.toReal_zero]
    rw [hw0, zero_mul]
  · have htop := tiltedBayesDenom_ne_top κ c_t K x u x' ξ
    rw [← hden_real, integral_fintype .of_finite, integral_fintype .of_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, Measure.real,
      tiltedBayesUpdate_toMeasure_of_ne_zero κ c_t K x u x' ξ h0, smul_apply,
      withDensity_apply _ (measurableSet_singleton θ), smul_eq_mul,
      MeasureTheory.setLIntegral_congr_fun (g := fun _ ↦ w θ) (measurableSet_singleton θ)
        (fun θ' hθ' ↦ by dsimp only; rw [Set.mem_singleton_iff.mp hθ']),
      MeasureTheory.setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_mul, hw_real θ, ← Measure.real]
    have hd_ne : (tiltedBayesDenom κ c_t K x u x' ξ).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨h0, htop⟩
    field_simp [hd_ne]

/-- When `c_t(x, u, θ)` does not depend on `θ`, `tiltedBayesUpdate` coincides with `bayesUpdate`. -/
theorem tiltedBayesUpdate_eq_bayesUpdate_of_thetaIndep [Countable Θ] [MeasurableSingletonClass Θ]
    (κ : ℝ) (c_t : X → U → Θ → ℝ) (K : TransitionLaw X U Θ) (x : X) (u : U) (x' : X)
    (ξ : ProbabilityMeasure Θ) (hc : ∀ θ₁ θ₂, c_t x u θ₁ = c_t x u θ₂) :
    tiltedBayesUpdate κ c_t K x u x' ξ = bayesUpdate K x u x' ξ := by
  have hneΘ : Nonempty Θ := by
    by_contra! h
    have h1 : (ξ : Measure Θ) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨θ₀⟩ := hneΘ
  let r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (κ * c_t x u θ₀))
  have hr0 : r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hr_top : r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hfun : (fun θ ↦ ENNReal.ofReal (Real.exp (κ * c_t x u θ)) * (K θ x u).toMeasure {x'}) =
      fun θ ↦ r * (K θ x u).toMeasure {x'} := by
    ext θ; rw [hc θ θ₀]
  have hden : tiltedBayesDenom κ c_t K x u x' ξ = r * bayesDenom K x u x' ξ := by
    change ∫⁻ θ, ENNReal.ofReal (Real.exp (κ * c_t x u θ)) * (K θ x u).toMeasure {x'}
      ∂(ξ : Measure Θ) = r * ∫⁻ θ, (K θ x u).toMeasure {x'} ∂(ξ : Measure Θ)
    rw [hfun, lintegral_const_mul r .of_discrete]
  by_cases hb0 : bayesDenom K x u x' ξ = 0
  · have ht0 : tiltedBayesDenom κ c_t K x u x' ξ = 0 := by rw [hden, hb0, mul_zero]
    rw [tiltedBayesUpdate_eq_of_eq_zero _ _ _ _ _ _ _ ht0, bayesUpdate_eq_of_eq_zero hb0]
  · have hble : bayesDenom K x u x' ξ ≤ 1 := (lintegral_mono fun _ ↦ prob_le_one).trans (by simp)
    have hb_top : bayesDenom K x u x' ξ ≠ ⊤ := (hble.trans_lt ENNReal.one_lt_top).ne
    have ht0 : tiltedBayesDenom κ c_t K x u x' ξ ≠ 0 := by
      rw [hden]; exact mul_ne_zero hr0 hb0
    have ht_top : tiltedBayesDenom κ c_t K x u x' ξ ≠ ⊤ := by
      rw [hden]; exact ENNReal.mul_ne_top hr_top hb_top
    apply ProbabilityMeasure.toMeasure_injective
    ext D hD
    unfold tiltedBayesUpdate
    rw [dite_eq_right (not_or.mpr ⟨ht0, ht_top⟩), Measure.coe_toProbabilityMeasure,
      bayesUpdate_toMeasure_of_ne_zero hb0, smul_apply, smul_apply, withDensity_apply _ hD,
      withDensity_apply _ hD, smul_eq_mul, smul_eq_mul, hfun, hden, ENNReal.mul_inv (Or.inl hr0)
        (Or.inl hr_top), lintegral_const_mul r .of_discrete]
    rw [mul_comm r⁻¹ (bayesDenom K x u x' ξ)⁻¹, mul_assoc, ← mul_assoc r⁻¹ r,
      ENNReal.inv_mul_cancel hr0 hr_top, one_mul]

/-- Cost-tilted multiplicative Bellman value function `W̃_t(x, ξ)` propagating beliefs via
`tiltedBayesUpdate` with boundary `W̃_{T+1} ≡ 1`. -/
def tiltedBellmanW {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : ℕ) (x : X) (ξ : ProbabilityMeasure Θ) : ℝ :=
  if ht : 1 ≤ t ∧ t ≤ T then
    sInf ((fun u ↦ ∫ θ, ∫ x', Real.exp (κ * c ⟨t, Set.mem_Icc.mpr ht⟩ x u θ) *
      tiltedBellmanW κ K U_adm c (t + 1) x'
        (tiltedBayesUpdate κ (c ⟨t, Set.mem_Icc.mpr ht⟩) K x u x' ξ)
      ∂(K θ x u : Measure X) ∂(ξ : Measure Θ)) '' U_adm ⟨t, Set.mem_Icc.mpr ht⟩ x)
  else 1
termination_by T + 1 - t

/-- Action-value integrand minimized at stage `t` in the cost-tilted multiplicative DP recursion. -/
def tiltedActionObj {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) (u : U) : ℝ :=
  ∫ θ, ∫ x', Real.exp (κ * c t x u θ) *
    tiltedBellmanW κ K U_adm c (t.val + 1) x' (tiltedBayesUpdate κ (c t) K x u x' ξ)
    ∂(K θ x u : Measure X) ∂(ξ : Measure Θ)

@[simp, grind =] theorem tiltedBellmanW_succ_horizon {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (x : X) (ξ : ProbabilityMeasure Θ) :
    tiltedBellmanW κ K U_adm c (T + 1) x ξ = 1 := by
  rw [tiltedBellmanW, dite_eq_right (by omega)]

theorem tiltedBellmanW_eq_csInf_tiltedActionObj {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    tiltedBellmanW κ K U_adm c t.val x ξ =
      sInf (tiltedActionObj κ K U_adm c t x ξ '' U_adm t x) := by
  rcases t with ⟨t, ht⟩
  obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp ht
  conv_lhs => rw [tiltedBellmanW]
  exact dite_eq_left ⟨ht₁, htT⟩

/-- Greedy cost-tilted control selector `φ̃_t(x, ξ)` attaining `tiltedBellmanW` on `U_adm t x`. -/
def tiltedOptSelector [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) : U :=
  minSelector (hU t x) (tiltedActionObj κ K U_adm c t x ξ)

theorem tiltedOptSelector_mem [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    tiltedOptSelector κ K U_adm hU c t x ξ ∈ U_adm t x :=
  minSelector_mem (hU t x) _

theorem tiltedActionObj_tiltedOptSelector [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : Set.Icc 1 T) (x : X) (ξ : ProbabilityMeasure Θ) :
    tiltedActionObj κ K U_adm c t x ξ (tiltedOptSelector κ K U_adm hU c t x ξ) =
      tiltedBellmanW κ K U_adm c t.val x ξ :=
  (minSelector_eq_csInf (hU t x) _).trans
    (tiltedBellmanW_eq_csInf_tiltedActionObj κ K U_adm c t x ξ).symm

/-- Optimal risk-sensitive policy `π̃*` propagating beliefs via `tiltedBayesUpdate`. -/
def tiltedOptPolicy [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  fun t h ↦ tiltedOptSelector κ K U_adm hU c t (currentState t.2.1 h)
    (propagatedBelief (fun s ↦ tiltedBayesUpdate κ (c s) K)
      (tiltedOptSelector κ K U_adm hU c) ξ₁ t.2.1 t.2.2 h)

/-- Admissibility of the cost-tilted optimal policy `tiltedOptPolicy`. -/
theorem isAdmissiblePolicy_tiltedOptPolicy [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (tiltedOptPolicy κ K U_adm hU c ξ₁) :=
  (isAdmissiblePolicy_iff U_adm _).mpr fun t _ ↦ tiltedOptSelector_mem κ K U_adm hU c t _ _

/-- Strict positivity `0 < W̃_t(x, ξ)` of `tiltedBellmanW` at all stages `t : ℕ`. -/
theorem tiltedBellmanW_pos [Finite X] [MeasurableSingletonClass X] [Finite Θ]
    [MeasurableSingletonClass Θ] [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (t : ℕ) (x : X) (ξ : ProbabilityMeasure Θ) :
    0 < tiltedBellmanW κ K U_adm c t x ξ := by
  induction hk : T + 1 - t generalizing t x ξ with
  | zero =>
    rw [tiltedBellmanW, dite_eq_right (by omega)]
    exact zero_lt_one
  | succ k ih =>
    by_cases ht : 1 ≤ t ∧ t ≤ T
    · rw [← tiltedActionObj_tiltedOptSelector κ K U_adm hU c ⟨t, Set.mem_Icc.mpr ht⟩ x ξ]
      refine integral_pos_of_forall_pos _ fun θ ↦ integral_pos_of_forall_pos _ fun x' ↦ ?_
      exact mul_pos (Real.exp_pos _) (ih (t + 1) x' _ (by omega))
    · rw [tiltedBellmanW, dite_eq_right ht]
      exact zero_lt_one

section VerificationProofs

variable [Finite X] [MeasurableSingletonClass X] [Nonempty X]
  [Finite Θ] [MeasurableSingletonClass Θ]

/-- Belief-parameterized multiplicative exponential tail policy objective
`M_t^π(h_t, ξ) = ∫_Θ (∫ exp(κ ∑_{k=t}^T c_k(X_k, π_k, θ)) dP_θ^{π, h_t}) dξ(θ)`. -/
def beliefTailMultVal {t T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (h : StateHistory X t) (ξ : ProbabilityMeasure Θ) : ℝ :=
  ∫ θ, (∫ xs, Real.exp (κ * totalTailCost (policyCostSeq c π ht₁ htT h) (xs, θ))
    ∂(tailLawTheta K π θ h : Measure (TailPath X t T))) ∂(ξ : Measure Θ)

omit [Finite Θ] [MeasurableSingletonClass Θ] in
/-- Definitional unfolding identity for `beliefTailMultVal`. -/
theorem beliefTailMultVal_def {t T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (h : StateHistory X t) (ξ : ProbabilityMeasure Θ) :
    beliefTailMultVal κ K c π ht₁ htT h ξ =
      ∫ θ, (∫ xs, Real.exp (κ * totalTailCost (policyCostSeq c π ht₁ htT h) (xs, θ))
        ∂(tailLawTheta K π θ h : Measure (TailPath X t T))) ∂(ξ : Measure Θ) := (rfl)

/-- Expresses `multPolicyValue` via `beliefTailMultVal` evaluated at the Bayes posterior
`posteriorBelief`. -/
theorem multPolicyValue_eq_beliefTailMultVal {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (t : Set.Icc 1 T) (h : StateHistory X t.val) :
    multPolicyValue κ K c π hT x₁ ξ₁ t h =
      beliefTailMultVal κ K c π t.2.1 t.2.2 h (posteriorBelief K π hT x₁ ξ₁ t.2.2 h) := by
  rw [multPolicyValue_def, tailJointLaw_def,
    integral_semidirectProb (posteriorBelief K π hT x₁ ξ₁ t.2.2 h) (tailLawKernel K π h)
      .of_finite]
  simp_rw [probKernel_apply]
  rfl

omit [Finite Θ] [MeasurableSingletonClass Θ] in
private theorem beliefTailMultVal_terminal {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (h : StateHistory X T) (ξ : ProbabilityMeasure Θ) :
    beliefTailMultVal κ K c π hT le_rfl h ξ =
      tiltedActionObj κ K U_adm c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ (currentState hT h) ξ
        (π ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h) := by
  dsimp only [beliefTailMultVal, tiltedActionObj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [integral_tailLawTheta_self, totalTailCost_terminal, headCostFun_policyCostSeq]
  simp

private theorem beliefTailMultVal_step {t T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T) (ht₁ : 1 ≤ t) (ht : t < T)
    (h : StateHistory X t) (ξ : ProbabilityMeasure Θ) :
    beliefTailMultVal κ K c π ht₁ ht.le h ξ =
      let ti : Set.Icc 1 T := ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
      let x := currentState ht₁ h
      let u := π ti h
      ∫ θ, ∫ x', Real.exp (κ * c ti x u θ) *
        beliefTailMultVal κ K c π (Nat.le_add_left 1 t) ht (snocHistory h x')
          (tiltedBayesUpdate κ (c ti) K x u x' ξ)
        ∂(K θ x u : Measure X) ∂(ξ : Measure Θ) := by
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype Θ := Fintype.ofFinite Θ
  let ti : Set.Icc 1 T := ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
  let x := currentState ht₁ h
  let u := π ti h
  let g : X → Θ → ℝ := fun x' θ ↦
    ∫ ys, Real.exp (κ * totalTailCost
      (policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x')) (ys, θ))
      ∂(tailLawTheta K π θ (snocHistory h x') : Measure (TailPath X (t + 1) T))
  have h1 : beliefTailMultVal κ K c π ht₁ ht.le h ξ =
      ∫ θ, (∫ x', Real.exp (κ * c ti x u θ) * g x' θ ∂(K θ x u : Measure X))
        ∂(ξ : Measure Θ) := by
    dsimp only [beliefTailMultVal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [integral_tailLawTheta_of_lt ht₁ ht .of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
    have hinner (ys : TailPath X (t + 1) T) :
        Real.exp (κ * totalTailCost (policyCostSeq c π ht₁ ht.le h) (consIoc x' ys, θ)) =
          Real.exp (κ * c ti x u θ) * Real.exp (κ * totalTailCost
            (policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x')) (ys, θ)) := by
      rw [totalTailCost_consIoc ht, headCostFun_policyCostSeq, sliceCostSeq_policyCostSeq,
        mul_add, Real.exp_add]
    dsimp only
    simp_rw [hinner, integral_const_mul]
    rfl
  rw [h1]
  have hswap1 : ∫ θ, (∫ x', Real.exp (κ * c ti x u θ) * g x' θ ∂(K θ x u : Measure X))
        ∂(ξ : Measure Θ) =
      ∑ x' : X, ∫ θ, Real.exp (κ * c ti x u θ) * (K θ x u : Measure X).real {x'} * g x' θ
        ∂(ξ : Measure Θ) := by
    simp_rw [integral_fintype (μ := (K _ x u : Measure X)) .of_finite,
      integral_fintype (μ := (ξ : Measure Θ)) .of_finite, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
    ring
  have hswap2 : ∫ θ, (∫ x', Real.exp (κ * c ti x u θ) *
        beliefTailMultVal κ K c π (Nat.le_add_left 1 t) ht (snocHistory h x')
          (tiltedBayesUpdate κ (c ti) K x u x' ξ) ∂(K θ x u : Measure X)) ∂(ξ : Measure Θ) =
      ∑ x' : X, (∫ θ, Real.exp (κ * c ti x u θ) * (K θ x u : Measure X).real {x'}
        ∂(ξ : Measure Θ)) * beliefTailMultVal κ K c π (Nat.le_add_left 1 t) ht
          (snocHistory h x') (tiltedBayesUpdate κ (c ti) K x u x' ξ) := by
    simp_rw [integral_fintype (μ := (K _ x u : Measure X)) .of_finite,
      integral_fintype (μ := (ξ : Measure Θ)) .of_finite, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun θ _ ↦ ?_
    ring
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  exact (mul_integral_tiltedBayesUpdate κ (c ti) K x u x' ξ (g x')).symm

private theorem tiltedBellmanW_le_beliefTailMultVal [Finite U] {t T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ s x, (U_adm s x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ) {π : Policy X U T}
    (hπ : IsAdmissiblePolicy U_adm π) (ht₁ : 1 ≤ t) (htT : t ≤ T) (h : StateHistory X t)
    (ξ : ProbabilityMeasure Θ) :
    tiltedBellmanW κ K U_adm c t (currentState ht₁ h) ξ ≤
      beliefTailMultVal κ K c π ht₁ htT h ξ := by
  have hπ_mem := (isAdmissiblePolicy_iff U_adm π).mp hπ
  induction hk : T - t generalizing t ξ with
  | zero =>
    obtain rfl : T = t := by omega
    rw [beliefTailMultVal_terminal κ K U_adm c π ht₁ h ξ,
      ← tiltedActionObj_tiltedOptSelector κ K U_adm hU c
        ⟨T, Set.mem_Icc.mpr ⟨ht₁, le_rfl⟩⟩ (currentState ht₁ h) ξ]
    exact minSelector_le (hU ⟨T, Set.mem_Icc.mpr ⟨ht₁, le_rfl⟩⟩ (currentState ht₁ h)) _
      (hπ_mem ⟨T, Set.mem_Icc.mpr ⟨ht₁, le_rfl⟩⟩ h)
  | succ k ih =>
    have ht : t < T := by omega
    let ti : Set.Icc 1 T := ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
    rw [beliefTailMultVal_step κ K c π ht₁ ht h ξ,
      ← tiltedActionObj_tiltedOptSelector κ K U_adm hU c ti (currentState ht₁ h) ξ]
    refine (minSelector_le (hU ti (currentState ht₁ h)) _ (hπ_mem ti h)).trans ?_
    refine integral_mono .of_finite .of_finite fun θ ↦ integral_mono .of_finite .of_finite
      fun x' ↦ mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    simpa [currentState_snocHistory] using
      ih (Nat.le_add_left 1 t) ht (snocHistory h x')
        (tiltedBayesUpdate κ (c ti) K (currentState ht₁ h) (π ti h) x' ξ) (by omega)

private theorem beliefTailMultVal_tiltedOptPolicy_eq [Finite U] {t T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ s x, (U_adm s x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (htT : t ≤ T) (h : StateHistory X t) :
    let ξt := propagatedBelief (fun s ↦ tiltedBayesUpdate κ (c s) K)
      (tiltedOptSelector κ K U_adm hU c) ξ₁ ht₁ htT h
    beliefTailMultVal κ K c (tiltedOptPolicy κ K U_adm hU c ξ₁) ht₁ htT h ξt =
      tiltedBellmanW κ K U_adm c t (currentState ht₁ h) ξt := by
  induction hk : T - t generalizing t with
  | zero =>
    obtain rfl : T = t := by omega
    dsimp only
    rw [beliefTailMultVal_terminal κ K U_adm c _ ht₁ h]
    exact tiltedActionObj_tiltedOptSelector κ K U_adm hU c
      ⟨T, Set.mem_Icc.mpr ⟨ht₁, le_rfl⟩⟩ (currentState ht₁ h) _
  | succ k ih =>
    have ht : t < T := by omega
    dsimp only
    let ti : Set.Icc 1 T := ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
    let ξt := propagatedBelief (fun s ↦ tiltedBayesUpdate κ (c s) K)
      (tiltedOptSelector κ K U_adm hU c) ξ₁ ht₁ ht.le h
    rw [beliefTailMultVal_step κ K c _ ht₁ ht h ξt,
      ← tiltedActionObj_tiltedOptSelector κ K U_adm hU c ti (currentState ht₁ h) ξt]
    dsimp only [tiltedActionObj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_))
    have hstep := ih (Nat.le_add_left 1 t) ht (snocHistory h x') (by omega)
    dsimp only at hstep
    rw [propagatedBelief_snocHistory (ht₁ := ht₁) (ht := ht)] at hstep
    dsimp only at hstep
    dsimp only [tiltedOptPolicy]
    change Real.exp _ * beliefTailMultVal κ K c (tiltedOptPolicy κ K U_adm hU c ξ₁)
        (Nat.le_add_left 1 t) ht (snocHistory h x') _ = _
    rw [hstep, currentState_snocHistory]

/-- General risk-sensitive lower bound: for every admissible policy `π` and every stage cost `c`,
`κ⁻¹ log W̃₁(x₁, ξ₁) ≤ v₁^π(h₁)` when `0 < κ`. -/
theorem mdpPolicyValue_entropic_ge_tiltedBellmanW [Finite U] {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) {π : Policy X U T}
    (hπ : IsAdmissiblePolicy U_adm π) :
    κ⁻¹ * Real.log (tiltedBellmanW κ K U_adm c 1 x₁ ξ₁) ≤
      mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁) := by
  rw [mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue hκ,
    mul_le_mul_iff_right₀ (inv_pos.mpr hκ),
    Real.log_le_log_iff (tiltedBellmanW_pos κ K U_adm hU c 1 x₁ ξ₁)
      (multPolicyValue_pos κ K c π hT x₁ ξ₁ ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
        (singletonHistory x₁)),
    multPolicyValue_eq_beliefTailMultVal, posteriorBelief_singletonHistory]
  simpa [currentState_singletonHistory] using
    tiltedBellmanW_le_beliefTailMultVal κ K U_adm hU c hπ le_rfl hT (singletonHistory x₁) ξ₁

/-- Exact attainment of the optimal risk-sensitive value `κ⁻¹ log W̃₁(x₁, ξ₁)` by
`tiltedOptPolicy` for arbitrary stage cost functions `c` when `0 < κ`. -/
theorem mdpPolicyValue_entropic_tiltedOptPolicy_eq [Finite U] {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c
        (tiltedOptPolicy κ K U_adm hU c ξ₁) hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁) =
      κ⁻¹ * Real.log (tiltedBellmanW κ K U_adm c 1 x₁ ξ₁) := by
  rw [mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue hκ,
    multPolicyValue_eq_beliefTailMultVal, posteriorBelief_singletonHistory]
  congr 2
  have heq := beliefTailMultVal_tiltedOptPolicy_eq κ K U_adm hU c ξ₁ le_rfl hT
    (singletonHistory x₁)
  simpa [propagatedBelief_one, currentState_singletonHistory] using heq

/-- Complete cost-tilted dynamic programming verification: `κ⁻¹ log W̃₁(x₁, ξ₁)` is the minimum
entropic risk value over all admissible policies, attained by `tiltedOptPolicy`. -/
theorem isLeast_mdpPolicyValue_entropic_tiltedBellmanW [Finite U] {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsLeast ((fun π ↦ mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
      ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁)) ''
        {π | IsAdmissiblePolicy U_adm π})
      (κ⁻¹ * Real.log (tiltedBellmanW κ K U_adm c 1 x₁ ξ₁)) := by
  refine ⟨⟨tiltedOptPolicy κ K U_adm hU c ξ₁, isAdmissiblePolicy_tiltedOptPolicy κ K U_adm hU c ξ₁,
    mdpPolicyValue_entropic_tiltedOptPolicy_eq hκ K U_adm hU c hT x₁ ξ₁⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  exact mdpPolicyValue_entropic_ge_tiltedBellmanW hκ K U_adm hU c hT x₁ ξ₁ hπ

omit [Finite X] [MeasurableSingletonClass X] [Nonempty X] in
/-- When running costs `c_t` (`t < T`) are independent of `θ`, the un-tilted `multBellmanW`
coincides with `tiltedBellmanW` everywhere. -/
theorem multBellmanW_eq_tiltedBellmanW_of_thetaIndepRunning {T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (t : ℕ) (x : X) (ξ : ProbabilityMeasure Θ) :
    multBellmanW κ K U_adm c t x ξ = tiltedBellmanW κ K U_adm c t x ξ := by
  induction hk : T + 1 - t generalizing t x ξ with
  | zero =>
    rw [multBellmanW, tiltedBellmanW, dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ k ih =>
    by_cases ht : 1 ≤ t ∧ t ≤ T
    · rw [multBellmanW_eq_csInf_multActionObj κ K U_adm c ⟨t, Set.mem_Icc.mpr ht⟩ x ξ,
        tiltedBellmanW_eq_csInf_tiltedActionObj κ K U_adm c ⟨t, Set.mem_Icc.mpr ht⟩ x ξ]
      refine congrArg sInf (Set.image_congr fun u _ ↦ ?_)
      dsimp only [multActionObj, tiltedActionObj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
        integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_))
      dsimp only
      by_cases hlt : t < T
      · rw [tiltedBayesUpdate_eq_bayesUpdate_of_thetaIndep κ (c ⟨t, Set.mem_Icc.mpr ht⟩)
          K x u x' ξ (hc ⟨t, Set.mem_Icc.mpr ht⟩ hlt x u), ih (t + 1) x' _ (by omega)]
      · obtain rfl : t = T := by omega
        simp
    · rw [multBellmanW, tiltedBellmanW, dite_eq_right ht, dite_eq_right ht]

omit [Finite X] [MeasurableSingletonClass X] [Nonempty X] in
/-- When running costs `c_t` (`t < T`) are independent of `θ`, `multOptPolicy` coincides with
`tiltedOptPolicy`. -/
theorem multOptPolicy_eq_tiltedOptPolicy_of_thetaIndepRunning [Finite U] {T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (ξ₁ : ProbabilityMeasure Θ) :
    multOptPolicy κ K U_adm hU c ξ₁ = tiltedOptPolicy κ K U_adm hU c ξ₁ := by
  have hsel : multOptSelector κ K U_adm hU c = tiltedOptSelector κ K U_adm hU c := by
    ext t x ξ; dsimp only [multOptSelector, tiltedOptSelector]
    congr 1; ext u; dsimp only [multActionObj, tiltedActionObj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_))
    dsimp only
    by_cases hlt : t.val < T
    · rw [tiltedBayesUpdate_eq_bayesUpdate_of_thetaIndep κ (c t) K x u x' ξ (hc t hlt x u),
        multBellmanW_eq_tiltedBellmanW_of_thetaIndepRunning κ K U_adm c hc]
    · have heq : t.val = T := le_antisymm t.2.2 (Nat.not_lt.mp hlt)
      simp [heq]
  have hbel : ∀ {t : ℕ} (ht₁ : 1 ≤ t) (htT : t ≤ T) (h : StateHistory X t),
      propagatedBelief (fun _ ↦ bayesUpdate K) (multOptSelector κ K U_adm hU c) ξ₁ ht₁ htT h =
        propagatedBelief (fun s ↦ tiltedBayesUpdate κ (c s) K)
          (tiltedOptSelector κ K U_adm hU c) ξ₁ ht₁ htT h := by
    intro t ht₁ htT h
    induction t, ht₁ using Nat.le_induction with
    | base => rfl
    | succ s hs₁ ih =>
      rw [← snocHistory_prefixHistory_currentState h,
        propagatedBelief_snocHistory (ht₁ := hs₁) (ht := htT),
        propagatedBelief_snocHistory (ht₁ := hs₁) (ht := htT)]
      dsimp only
      rw [ih (Nat.le_of_succ_le htT), hsel,
        tiltedBayesUpdate_eq_bayesUpdate_of_thetaIndep κ
          (c ⟨s, Set.mem_Icc.mpr ⟨hs₁, Nat.le_of_succ_le htT⟩⟩) K _ _ _ _
          (hc ⟨s, Set.mem_Icc.mpr ⟨hs₁, Nat.le_of_succ_le htT⟩⟩ htT _ _)]
  ext t h
  dsimp only [multOptPolicy, tiltedOptPolicy]
  rw [hbel, hsel]

/-- Lower-bound verification for the un-tilted multiplicative Bellman function `multBellmanW` when
running costs `c_1, …, c_{T-1}` do not depend on `θ` and `0 < κ`. -/
theorem mdpPolicyValue_entropic_ge_of_thetaIndepRunning [Finite U] {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) {π : Policy X U T}
    (hπ : IsAdmissiblePolicy U_adm π) :
    κ⁻¹ * Real.log (multBellmanW κ K U_adm c 1 x₁ ξ₁) ≤
      mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁) := by
  rw [multBellmanW_eq_tiltedBellmanW_of_thetaIndepRunning κ K U_adm c hc]
  exact mdpPolicyValue_entropic_ge_tiltedBellmanW hκ K U_adm hU c hT x₁ ξ₁ hπ

/-- Optimality attainment of `multOptPolicy` for the un-tilted multiplicative Bellman value
`multBellmanW` when running costs `c_1, …, c_{T-1}` do not depend on `θ` and `0 < κ`. -/
theorem mdpPolicyValue_entropic_multOptPolicy_eq_of_thetaIndepRunning [Finite U] {T : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c
        (multOptPolicy κ K U_adm hU c ξ₁) hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁) =
      κ⁻¹ * Real.log (multBellmanW κ K U_adm c 1 x₁ ξ₁) := by
  rw [multOptPolicy_eq_tiltedOptPolicy_of_thetaIndepRunning κ K U_adm hU c hc,
    multBellmanW_eq_tiltedBellmanW_of_thetaIndepRunning κ K U_adm c hc]
  exact mdpPolicyValue_entropic_tiltedOptPolicy_eq hκ K U_adm hU c hT x₁ ξ₁

/-- Complete dynamic programming verification for `multBellmanW` and `multOptPolicy` when running
costs `c_1, …, c_{T-1}` are independent of `θ` (while terminal cost `c_T` may depend arbitrarily
on `θ`) and `0 < κ`. -/
theorem isLeast_mdpPolicyValue_entropic_of_thetaIndepRunning [Finite U] {T : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsLeast ((fun π ↦ mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
      ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁)) ''
        {π | IsAdmissiblePolicy U_adm π})
      (κ⁻¹ * Real.log (multBellmanW κ K U_adm c 1 x₁ ξ₁)) := by
  rw [multBellmanW_eq_tiltedBellmanW_of_thetaIndepRunning κ K U_adm c hc]
  exact isLeast_mdpPolicyValue_entropic_tiltedBellmanW hκ K U_adm hU c hT x₁ ξ₁

/-- Globally quasi-Markov optimal risk-sensitive policy `multGlobalOptPolicy` induced by the
un-tilted multiplicative selector `multOptSelector` via `globalQMPPolicy`. -/
def multGlobalOptPolicy [Finite U] {T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ)
    (U_adm : Set.Icc 1 T → X → Set U) (hU : ∀ t x, (U_adm t x).Nonempty)
    (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) : Policy X U T :=
  globalQMPPolicy K (multOptSelector κ K U_adm hU c) hT x₁ ξ₁

/-- Admissibility of `multGlobalOptPolicy`. -/
theorem isAdmissiblePolicy_multGlobalOptPolicy [Finite U] {T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T)
    (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsAdmissiblePolicy U_adm (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) :=
  isAdmissiblePolicy_globalQMPPolicy K hT x₁ ξ₁ (multOptSelector_mem κ K U_adm hU c)

/-- Global quasi-Markov property of `multGlobalOptPolicy`. -/
theorem isQuasiMarkovPolicy_multGlobalOptPolicy [Finite U] {T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ) (hT : 1 ≤ T)
    (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsQuasiMarkovPolicy K hT x₁ ξ₁ (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) :=
  isQuasiMarkovPolicy_globalQMPPolicy K (multOptSelector κ K U_adm hU c) hT x₁ ξ₁

private theorem beliefTailMultVal_multGlobalOptPolicy_eq_of_thetaIndepRunning [Finite U]
    {t T : ℕ} (κ : ℝ) (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ s x, (U_adm s x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (s : Set.Icc 1 T), s.val < T → ∀ x u θ₁ θ₂, c s x u θ₁ = c s x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (h : StateHistory X t)
    (hpos : historyProb K (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁ htT h ≠ 0) :
    beliefTailMultVal κ K c (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) ht₁ htT h
        (posteriorBelief K (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁ htT h) =
      multBellmanW κ K U_adm c t (currentState ht₁ h)
        (posteriorBelief K (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁ htT h) := by
  let π_star := multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁
  induction hk : T - t generalizing t with
  | zero =>
    obtain rfl : T = t := by omega
    let tT : Set.Icc 1 T := ⟨T, Set.mem_Icc.mpr ⟨ht₁, le_rfl⟩⟩
    have hact : π_star tT h = multOptSelector κ K U_adm hU c tT (currentState ht₁ h)
        (posteriorBelief K π_star hT x₁ ξ₁ le_rfl h) :=
      globalQMPPolicy_apply K (multOptSelector κ K U_adm hU c) hT x₁ ξ₁ tT h
    rw [beliefTailMultVal_terminal κ K U_adm c _ ht₁ h]
    change tiltedActionObj κ K U_adm c tT (currentState ht₁ h)
        (posteriorBelief K π_star hT x₁ ξ₁ le_rfl h) (π_star tT h) = _
    rw [hact]
    have hT1 : tT.val + 1 = T + 1 := rfl
    dsimp only [tiltedActionObj]
    simp_rw [hT1, tiltedBellmanW_succ_horizon, mul_one, integral_const, probReal_univ, one_smul]
    rw [← multActionObj_multOptSelector κ K U_adm hU c tT]
    dsimp only [multActionObj]
    simp_rw [hT1, multBellmanW_succ_horizon, mul_one, integral_const, probReal_univ, one_smul]
    rfl
  | succ k ih =>
    have ht : t < T := by omega
    let ti : Set.Icc 1 T := ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
    let ξt := posteriorBelief K π_star hT x₁ ξ₁ ht.le h
    let xt := currentState ht₁ h
    have hact : π_star ti h = multOptSelector κ K U_adm hU c ti xt ξt :=
      globalQMPPolicy_apply K (multOptSelector κ K U_adm hU c) hT x₁ ξ₁ ti h
    rw [beliefTailMultVal_step κ K c π_star ht₁ ht h ξt,
      ← multActionObj_multOptSelector κ K U_adm hU c ti xt ξt]
    change ∫ θ, ∫ x', Real.exp (κ * c ti xt (π_star ti h) θ) *
        beliefTailMultVal κ K c π_star (Nat.le_add_left 1 t) ht (snocHistory h x')
          (tiltedBayesUpdate κ (c ti) K xt (π_star ti h) x' ξt)
        ∂(K θ xt (π_star ti h) : Measure X) ∂(ξt : Measure Θ) =
      multActionObj κ K U_adm c ti xt ξt (multOptSelector κ K U_adm hU c ti xt ξt)
    dsimp only [multActionObj]
    rw [hact]
    refine integral_congr_ae (ae_iff_of_countable.mpr fun θ hθ ↦ ?_)
    have hθ' : θ ∈ atomSupp ξt := (mem_atomSupp_iff ξt θ).mpr hθ
    refine integral_congr_ae (ae_iff_of_countable.mpr fun x' hx' ↦ ?_)
    dsimp only
    have hx'' : x' ∈ atomSupp (K θ (currentState ht₁ h) (π_star ti h)) := by
      rw [hact]; exact (mem_atomSupp_iff _ x').mpr hx'
    have hpos' := (bayesianPathLaw_snocHistory_ne_zero ht₁ ht hpos hθ' hx'').1
    have hpost : posteriorBelief K π_star hT x₁ ξ₁ ht (snocHistory h x') =
        bayesUpdate K xt (π_star ti h) x' ξt :=
      posteriorBelief_snocHistory ht₁ ht hpos'
    have hstep := ih (Nat.le_add_left 1 t) ht (snocHistory h x') hpos' (by omega)
    rw [tiltedBayesUpdate_eq_bayesUpdate_of_thetaIndep κ (c ti) K xt _ x' ξt (hc ti ht xt _),
      ← hact, ← hpost, hstep, currentState_snocHistory]

/-- Optimality attainment of `multGlobalOptPolicy` for `multBellmanW` when running costs
`c_1, …, c_{T-1}` do not depend on `θ` and `0 < κ`. -/
theorem mdpPolicyValue_entropic_multGlobalOptPolicy_eq_of_thetaIndepRunning [Finite U] {T : ℕ}
    {κ : ℝ} (hκ : 0 < κ) (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c
        (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁) =
      κ⁻¹ * Real.log (multBellmanW κ K U_adm c 1 x₁ ξ₁) := by
  rw [mdpPolicyValue_entropic_eq_inv_mul_log_multPolicyValue hκ,
    multPolicyValue_eq_beliefTailMultVal]
  have h1 : historyProb K (multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁) hT x₁ ξ₁ hT
      (singletonHistory x₁) ≠ 0 := by
    rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero
  congr 2
  simpa only [currentState_singletonHistory, posteriorBelief_singletonHistory] using
    beliefTailMultVal_multGlobalOptPolicy_eq_of_thetaIndepRunning κ K U_adm hU c hc hT x₁ ξ₁
      le_rfl hT (singletonHistory x₁) h1

/-- Complete dynamic programming verification for `multBellmanW` and `multGlobalOptPolicy`
(including admissibility and global `IsQuasiMarkovPolicy`) when running costs `c_1, …, c_{T-1}`
are independent of `θ` and `0 < κ`. -/
theorem isLeast_mdpPolicyValue_entropic_qmp_of_thetaIndepRunning [Finite U] {T : ℕ} {κ : ℝ}
    (hκ : 0 < κ) (K : TransitionLaw X U Θ) (U_adm : Set.Icc 1 T → X → Set U)
    (hU : ∀ t x, (U_adm t x).Nonempty) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    let t₁ : Set.Icc 1 T := ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
    let π_star := multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁
    IsAdmissiblePolicy U_adm π_star ∧
      IsQuasiMarkovPolicy K hT x₁ ξ₁ π_star ∧
      mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π_star hT x₁ ξ₁ t₁
          (singletonHistory x₁) = κ⁻¹ * Real.log (multBellmanW κ K U_adm c 1 x₁ ξ₁) ∧
      IsLeast ((fun π ↦ mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
        t₁ (singletonHistory x₁)) '' {π | IsAdmissiblePolicy U_adm π})
        (κ⁻¹ * Real.log (multBellmanW κ K U_adm c 1 x₁ ξ₁)) :=
  ⟨isAdmissiblePolicy_multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁,
    isQuasiMarkovPolicy_multGlobalOptPolicy κ K U_adm hU c hT x₁ ξ₁,
    mdpPolicyValue_entropic_multGlobalOptPolicy_eq_of_thetaIndepRunning hκ K U_adm hU c hc hT x₁ ξ₁,
    isLeast_mdpPolicyValue_entropic_of_thetaIndepRunning hκ K U_adm hU c hc hT x₁ ξ₁⟩

end VerificationProofs

end TiltedBayesAndVerification

end Papers.arxiv_2206_09235
