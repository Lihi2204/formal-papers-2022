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

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Additive and Entropic Risk Filter Examples and Recursive Dynamic Risk Filters

Complete formalization of the additive expectation risk filter, its conditional-expectation and
recursive disintegration representations in uncertain MDPs, the entropic risk-sensitive dynamic
filter and clinical-trials Bernoulli model, general continuation-value decompositions, additive
recursiveness, entropic recursiveness under parameter-independent running costs, and the
clinical-trials counterexample under parameter-dependent running costs (`arXiv:2206.09235v1`,
Sections 3.3 and 4, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2206_09235.marginalRiskMap_mkDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.additiveDynamicRiskFilter_eq_mkDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.isRegular_additiveDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.marginalRiskMap_additiveDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.transitionRiskMap_additiveDynamicRiskFilter`.
* `Papers.arxiv_2206_09235.mdpPolicyValue_additiveDynamicRiskFilter_eq_condIntegral`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_additiveDynamicRiskFilter_disintegration`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_additiveDynamicRiskFilter_disintegration_tailLaw`.
* `Papers.arxiv_2206_09235.isRegular_entropicDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.entropicDynamicRiskFilter_eq_entropicRisk_totalTailCost`,
  `Papers.arxiv_2206_09235.entropicRiskMap_step_posteriorBelief_eq`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_entropicDynamicRiskFilter_eq_condIntegral`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_entropicDynamicRiskFilter_stageOne`,
  `Papers.arxiv_2206_09235.entropicRiskMap_nextStepLawTheta_clinicalTrialsKernel`,
  `Papers.arxiv_2206_09235.clinicalDoseCost`.
* `Papers.arxiv_2206_09235.condContinuationValue_eq_of_mem_atomSupp`,
  `Papers.arxiv_2206_09235.mdpPolicyValue_mkDynamicRiskFilter_lt_eq_condContinuationValue`,
  `Papers.arxiv_2206_09235.isRecursiveWithOperators_additiveDynamicRiskFilter`,
  `Papers.arxiv_2206_09235.isRecursiveDynamicFilter_additiveDynamicRiskFilter`.
* Entropic recursiveness under $\theta$-independent running costs:
`Papers.arxiv_2206_09235.isRecursiveWithOperators_entropicDynamicRiskFilter_of_thetaIndepRunning`
  and
`Papers.arxiv_2206_09235.isRecursiveDynamicFilter_entropicDynamicRiskFilter_of_thetaIndepRunning`.
* `Papers.arxiv_2206_09235.not_isRecursive_entropicDynamicRiskFilter_clinicalTrials`,
  `Papers.arxiv_2206_09235.not_isRecursiveDynamicFilter_entropicDynamicRiskFilter_clinicalTrials`.

## Source correspondence

* Section 3.3:
  additive expectation and entropic conditional/dynamic risk filters, MDP conditional expectation
  and risk-sensitive log-MGF representations, and the clinical-trials Bernoulli model.
* Section 4: continuation-value decomposition, recursive
  dynamic risk filters, additive recursiveness, and entropic recursiveness analysis.

## Formalization Notes

In Section 4.1 (line 1482) of `arXiv:2206.09235v1`, the text remarks that the entropic dynamic
risk filter from `\label{e:trials-tom}` is recursive by analogy with `\label{eq:hope}`. That holds
whenever running costs $c_1, \dots, c_{T-1}$ do not depend on the unknown parameter $\theta$
(`isRecursiveDynamicFilter_entropicDynamicRiskFilter_of_thetaIndepRunning`), where $e^{\kappa c_t}$
factors out of the Bayes posterior integral. When running costs depend on $\theta$ — such as the
dose-mismatch cost $|u - \theta|$ of `\label{e:trials-tom}` — the exponential weight tilts the
posterior parameter distribution, so recursiveness with respect to the un-tilted Bayes posterior
`posteriorBelief` fails (`not_isRecursive_entropicDynamicRiskFilter_clinicalTrials` and
`not_isRecursiveDynamicFilter_entropicDynamicRiskFilter_clinicalTrials`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2206_09235

/-! ### 1. Disintegration Helpers and Additive Expectation Risk Filter -/

private theorem map_congr_atomSupp {α : Type*} [MeasurableSpace α]
    {r : (α → ℝ) → ProbabilityMeasure α → ℝ} (hr : HasSupportPropertyMap r)
    {μ : ProbabilityMeasure α} {f g : α → ℝ} (hfg : Set.EqOn f g (atomSupp μ)) :
    r f μ = r g μ := by
  rw [hasSupportPropertyMap_iff.mp hr f μ, Set.indicator_congr hfg,
    ← hasSupportPropertyMap_iff.mp hr g μ]

private theorem nonempty_of_probMeasure {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) : Nonempty α := by
  by_contra h; rw [not_nonempty_iff] at h
  have h1 : (μ : Measure α) Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1

private theorem pos_integral_of_pos {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) {f : α → ℝ} (hf : ∀ a, 0 < f a) :
    0 < ∫ a, f a ∂(μ : Measure α) := by
  cases nonempty_fintype α
  obtain ⟨a₀, _, hmin⟩ := Finset.exists_min_image Finset.univ f
    (Finset.univ_nonempty_iff.mpr (nonempty_of_probMeasure μ))
  have hconst : ∫ _ : α, f a₀ ∂(μ : Measure α) = f a₀ := by
    rw [integral_const, probReal_univ, one_smul]
  exact (hf a₀).trans_le
    (hconst ▸ integral_mono (integrable_const _) .of_finite fun a ↦ hmin a (Finset.mem_univ a))

private theorem integral_snd_marginalTheta {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    [Finite Θ] [MeasurableSingletonClass Θ] (P : ProbabilityMeasure (Y × Θ)) (g : Θ → ℝ) :
    ∫ p, g p.2 ∂(P : Measure (Y × Θ)) = ∫ θ, g θ ∂(marginalTheta P : Measure Θ) := by
  rw [marginalTheta_toMeasure, Measure.snd,
    integral_map measurable_snd.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

private theorem integral_sliceTailProb_diracSemidirectProb {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [Finite X] [MeasurableSingletonClass X]
    [Finite Θ] [MeasurableSingletonClass Θ] [Nonempty X] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) (x : X) (G : TailPath X (t + 1) T × Θ → ℝ) :
    ∫ q, G q ∂(sliceTailProb ht (diracSemidirectProb θ (condKernelTheta P)) x :
        Measure (TailPath X (t + 1) T × Θ)) =
      ∫ ys, G (ys, θ) ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)) := by
  rw [sliceTailProb_diracSemidirectProb_eq ht P θ x, integral_prod _ .of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ys ↦ ?_)
  dsimp only; exact integral_dirac (fun θ' ↦ G (ys, θ')) θ

private theorem integral_condProbTheta_eq_firstStep_condSlice {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] [Finite X] [MeasurableSingletonClass X]
    [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty X] {t T : ℕ} (ht : t < T)
    (P : TailJointProb X Θ t T) (θ : Θ) (f : TailPath X t T → ℝ) :
    ∫ xs, f xs ∂(condProbTheta P θ : Measure (TailPath X t T)) =
      ∫ x, (∫ ys, f (consIoc x ys) ∂(condSliceTailProb ht P θ x :
          Measure (TailPath X (t + 1) T))) ∂(firstStepCondProb ht P θ : Measure X) := by
  cases nonempty_fintype X
  rw [integral_fintype .of_finite, integral_fintype .of_finite]
  simp_rw [smul_eq_mul, integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [← (tailPathSuccEquiv X ht).symm.sum_comp (fun xs ↦
    (condProbTheta P θ : Measure (TailPath X t T)).real {xs} * f xs), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ys _ ↦ ?_
  rw [tailPathSuccEquiv_symm_apply]; congr 1
  have hmul := mul_condSliceTailProb_apply ht P θ x (A := {ys}) (.of_discrete)
  rw [Set.image_singleton] at hmul
  simpa only [Measure.real, ENNReal.toReal_mul] using (congrArg ENNReal.toReal hmul).symm

/-- `marginalRiskMap` of `mkDynamicRiskFilter ρHat σ` recovers `ρHat` at every stage whenever
`ρHat` and `σ` are normalized. -/
theorem marginalRiskMap_mkDynamicRiskFilter {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    [Countable Θ] [MeasurableSingletonClass Θ] [Nonempty X] {T : ℕ}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    (hρHat : ∀ i, IsNormalizedMap (ρHat i)) (hσ : ∀ j θ, IsNormalizedMap (σ j θ))
    (t : Set.Icc 1 T) :
    marginalRiskMap t.val T (mkDynamicRiskFilter ρHat σ t) = ρHat t := by
  have hnorm_ge {s : ℕ} (hs₁ : 1 ≤ s) (hsT : s ≤ T) :
      IsNormalizedCondFilter (mkDynamicRiskFilter ρHat σ ⟨s, Set.mem_Icc.mpr ⟨hs₁, hsT⟩⟩) := by
    induction hk : T - s generalizing s with
    | zero =>
      obtain rfl : s = T := by omega
      exact isNormalizedCondFilter_iff.mpr fun P ↦ by
        rw [mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨hs₁, hsT⟩), headCostFun_zero]
        exact isNormalizedMap_iff.mp (hρHat _) _
    | succ k ih =>
      have hs : s < T := by omega
      have ih_next := ih (Nat.le_add_left 1 s) hs (by omega)
      exact isNormalizedCondFilter_iff.mpr fun P ↦ by
        rw [mkDynamicRiskFilter_lt (Set.mem_Icc.mpr ⟨hs₁, hsT⟩) hs,
          ← isNormalizedMap_iff.mp (hρHat ⟨s, Set.mem_Icc.mpr ⟨hs₁, hsT⟩⟩) (marginalTheta P)]
        congr 1; ext θ; rw [headCostFun_zero, Pi.zero_apply, zero_add,
          ← isNormalizedMap_iff.mp (hσ ⟨s, Set.mem_Ico.mpr ⟨hs₁, hs⟩⟩ θ) (firstStepCondProb hs P θ)]
        congr 1; ext x; rw [sliceCostSeq_zero]; exact isNormalizedCondFilter_iff.mp ih_next _
  ext U Λ; rw [marginalRiskMap_apply]
  rcases t with ⟨t, htmem⟩; obtain ⟨ht₁, htT⟩ := Set.mem_Icc.mp htmem
  by_cases ht : t < T
  · rw [mkDynamicRiskFilter_lt htmem ht, marginalTheta_semidirectProb]
    congr 1; ext θ; rw [headCostFun_liftInitCost htT,
      show (fun x ↦ mkDynamicRiskFilter ρHat σ ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩
          (sliceCostSeq (liftInitCost t T U) x) _) = 0 from funext fun x ↦ by
        rw [sliceCostSeq_liftInitCost, Pi.zero_apply]
        exact isNormalizedCondFilter_iff.mp (hnorm_ge (Nat.le_add_left 1 t) ht) _,
      isNormalizedMap_iff.mp (hσ ⟨t, Set.mem_Ico.mpr ⟨ht₁, ht⟩⟩ θ), add_zero]
  · obtain rfl : t = T := by omega
    rw [mkDynamicRiskFilter_terminal htmem, headCostFun_liftInitCost le_rfl,
      marginalTheta_semidirectProb]

section AdditiveRiskFilter
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Finite Θ] [MeasurableSingletonClass Θ] [Nonempty X]

/-- The additive dynamic risk filter coincides with the backward-recursive filter generated by
`expectationMap Θ` and `expectationMap X`. -/
theorem additiveDynamicRiskFilter_eq_mkDynamicRiskFilter (T : ℕ) :
    additiveDynamicRiskFilter X Θ T =
      mkDynamicRiskFilter (fun _ ↦ expectationMap Θ) (fun _ _ ↦ expectationMap X) := by
  have hrec {t : ℕ} (ht₁ : 1 ≤ t) (htT : t ≤ T) : ∀ (Z : CondCostSeq X Θ t T)
      (P : TailJointProb X Θ t T), additiveCondRiskFilter X Θ t T Z P =
        mkDynamicRiskFilter (fun _ ↦ expectationMap Θ) (fun _ _ ↦ expectationMap X)
          ⟨t, Set.mem_Icc.mpr ⟨ht₁, htT⟩⟩ Z P := by
    induction hk : T - t generalizing t with
    | zero =>
      obtain rfl : t = T := by omega
      intro Z P
      rw [additiveCondRiskFilter_apply, mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨ht₁, htT⟩),
        expectationMap_apply]
      simp_rw [totalTailCost_terminal]; exact integral_snd_marginalTheta P (headCostFun le_rfl Z)
    | succ k ih =>
      have ht : t < T := by omega
      have ih_next := ih (Nat.le_add_left 1 t) ht (by omega)
      intro Z P
      rw [additiveCondRiskFilter_apply, mkDynamicRiskFilter_lt (Set.mem_Icc.mpr ⟨ht₁, htT⟩) ht,
        expectationMap_apply]
      conv_lhs => rw [← semidirectProb_marginalTheta_condKernelTheta P]
      rw [integral_semidirectProb _ _ .of_finite]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [← condProbTheta_toMeasure,
        integral_condProbTheta_eq_firstStep_condSlice ht P θ (fun xs ↦ totalTailCost Z (xs, θ)),
        expectationMap_apply]
      simp_rw [totalTailCost_consIoc ht, ← ih_next, additiveCondRiskFilter_apply,
        integral_sliceTailProb_diracSemidirectProb ht P θ]
      have hadd (x : X) :
          ∫ ys, (headCostFun ht.le Z θ + totalTailCost (sliceCostSeq Z x) (ys, θ))
              ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)) =
            headCostFun ht.le Z θ + ∫ ys, totalTailCost (sliceCostSeq Z x) (ys, θ)
              ∂(condSliceTailProb ht P θ x : Measure (TailPath X (t + 1) T)) := by
        rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
      simp_rw [hadd]
      rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
  ext ⟨t, ht⟩ Z P; rw [additiveDynamicRiskFilter_apply]
  exact hrec (Set.mem_Icc.mp ht).1 (Set.mem_Icc.mp ht).2 Z P

/-- Full six-axiom regularity bundle for `additiveDynamicRiskFilter X Θ T`. -/
theorem isRegular_additiveDynamicRiskFilter (T : ℕ) :
    IsNormalizedFilter (additiveDynamicRiskFilter X Θ T) ∧
      IsMonotonicFilter (additiveDynamicRiskFilter X Θ T) ∧
      IsTranslationInvariantFilter (additiveDynamicRiskFilter X Θ T) ∧
      HasSupportPropertyFilter (additiveDynamicRiskFilter X Θ T) ∧
      IsParameterConsistentFilter (additiveDynamicRiskFilter X Θ T) ∧
      IsTimeConsistentFilter (additiveDynamicRiskFilter X Θ T) := by
  rw [additiveDynamicRiskFilter_eq_mkDynamicRiskFilter]
  exact isRegular_mkDynamicRiskFilter
    (fun _ ↦ ⟨isNormalizedMap_expectationMap Θ, isMonotonicMap_expectationMap Θ,
      isTranslationInvariantMap_expectationMap Θ, hasSupportPropertyMap_expectationMap Θ⟩)
    (fun _ _ ↦ ⟨isNormalizedMap_expectationMap X, isMonotonicMap_expectationMap X,
      hasSupportPropertyMap_expectationMap X⟩)

/-- `additiveDynamicRiskFilter` is normalized. -/
theorem isNormalizedFilter_additiveDynamicRiskFilter (T : ℕ) :
    IsNormalizedFilter (additiveDynamicRiskFilter X Θ T) :=
  (isRegular_additiveDynamicRiskFilter T).1

/-- `additiveDynamicRiskFilter` is monotonic. -/
theorem isMonotonicFilter_additiveDynamicRiskFilter (T : ℕ) :
    IsMonotonicFilter (additiveDynamicRiskFilter X Θ T) :=
  (isRegular_additiveDynamicRiskFilter T).2.1

/-- `additiveDynamicRiskFilter` is translation invariant. -/
theorem isTranslationInvariantFilter_additiveDynamicRiskFilter (T : ℕ) :
    IsTranslationInvariantFilter (additiveDynamicRiskFilter X Θ T) :=
  (isRegular_additiveDynamicRiskFilter T).2.2.1

/-- `additiveDynamicRiskFilter` has the atomic support property. -/
theorem hasSupportPropertyFilter_additiveDynamicRiskFilter (T : ℕ) :
    HasSupportPropertyFilter (additiveDynamicRiskFilter X Θ T) :=
  (isRegular_additiveDynamicRiskFilter T).2.2.2.1

/-- `additiveDynamicRiskFilter` is parameter consistent. -/
theorem isParameterConsistentFilter_additiveDynamicRiskFilter (T : ℕ) :
    IsParameterConsistentFilter (additiveDynamicRiskFilter X Θ T) :=
  (isRegular_additiveDynamicRiskFilter T).2.2.2.2.1

/-- `additiveDynamicRiskFilter` is time consistent. -/
theorem isTimeConsistentFilter_additiveDynamicRiskFilter (T : ℕ) :
    IsTimeConsistentFilter (additiveDynamicRiskFilter X Θ T) :=
  (isRegular_additiveDynamicRiskFilter T).2.2.2.2.2

/-- The marginal risk mapping of `additiveDynamicRiskFilter X Θ T` at stage `t` is
`expectationMap Θ`. -/
@[simp, grind =] theorem marginalRiskMap_additiveDynamicRiskFilter {T : ℕ} (t : Set.Icc 1 T) :
    marginalRiskMap t.val T (additiveDynamicRiskFilter X Θ T t) = expectationMap Θ := by
  rw [additiveDynamicRiskFilter_eq_mkDynamicRiskFilter]
  exact marginalRiskMap_mkDynamicRiskFilter (fun _ ↦ isNormalizedMap_expectationMap Θ)
    (fun _ _ ↦ isNormalizedMap_expectationMap X) t

/-- The transition risk mapping of `additiveDynamicRiskFilter X Θ T` at stage `t < T` and `θ` is
`expectationMap X`. -/
@[simp, grind =] theorem transitionRiskMap_additiveDynamicRiskFilter {t T : ℕ}
    (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) :
    transitionRiskMap (additiveDynamicRiskFilter X Θ T) ht₁ ht θ = expectationMap X := by
  rw [additiveDynamicRiskFilter_eq_mkDynamicRiskFilter]
  exact transitionRiskMap_mkDynamicRiskFilter
    (fun _ ↦ ⟨isNormalizedMap_expectationMap Θ, isTranslationInvariantMap_expectationMap Θ,
      hasSupportPropertyMap_expectationMap Θ⟩)
    ht₁ ht (fun _ _ _ ↦ isNormalizedMap_expectationMap X) θ
end AdditiveRiskFilter

/-! ### 2. Additive Risk Filter in the Uncertain MDP Setup -/

section AdditiveMDP
variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Finite Θ] [MeasurableSingletonClass Θ] [Nonempty X]

private theorem integral_tailJointLaw_eq_cond_bayesianPathLaw {t T : ℕ}
    (K : TransitionLaw X U Θ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) {htT : t ≤ T} {h : StateHistory X t}
    (hpos : historyProb K π hT x₁ ξ₁ htT h ≠ 0) (F : TailPath X t T × Θ → ℝ) :
    ∫ p, F p ∂(tailJointLaw K π hT x₁ ξ₁ htT h : Measure (TailPath X t T × Θ)) =
      ∫ w, F (pathTail w.1, w.2)
        ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|bayesianHistoryEvent htT h]) := by
  rw [integral_cond_bayesianPathLaw_eq ht₁ hpos .of_finite, tailJointLaw_def,
    integral_semidirectProb _ _ .of_finite]
  simp_rw [probKernel_apply]

/-- Conditional-expectation representation of the policy value under `additiveDynamicRiskFilter`
given a positive-probability state history `h`. -/
theorem mdpPolicyValue_additiveDynamicRiskFilter_eq_condIntegral {t T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (h : StateHistory X t) (hpos : historyProb K π hT x₁ ξ₁ htT h ≠ 0) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
        ⟨t, Set.mem_Icc.mpr ⟨ht₁, htT⟩⟩ h =
      ∫ w, totalTailCost (policyCostSeq c π ht₁ htT h) (pathTail w.1, w.2)
        ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|bayesianHistoryEvent htT h]) := by
  rw [mdpPolicyValue_def, additiveDynamicRiskFilter_apply, additiveCondRiskFilter_apply]
  exact integral_tailJointLaw_eq_cond_bayesianPathLaw K π hT x₁ ξ₁ ht₁ hpos _

/-- One-step disintegration of `mdpPolicyValue (additiveDynamicRiskFilter X Θ T)` at `t < T`
via `expectationMap Θ`, `expectationMap X`, `firstStepCondProb`, `sliceTailProb`, and
`posteriorBelief`. -/
theorem mdpPolicyValue_additiveDynamicRiskFilter_disintegration {t T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T)
    (h : StateHistory X t) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
        ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h =
      expectationMap Θ
        (fun θ ↦ c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h)
            (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) θ +
          expectationMap X
            (fun x' ↦ additiveCondRiskFilter X Θ (t + 1) T
              (policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x'))
              (sliceTailProb ht (diracSemidirectProb θ
                (condKernelTheta (tailJointLaw K π hT x₁ ξ₁ ht.le h))) x'))
            (firstStepCondProb ht (tailJointLaw K π hT x₁ ξ₁ ht.le h) θ))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h) := by
  rw [mdpPolicyValue_def, additiveDynamicRiskFilter_eq_mkDynamicRiskFilter,
    mkDynamicRiskFilter_lt (Set.mem_Icc.mpr ⟨ht₁, ht.le⟩) ht, marginalTheta_tailJointLaw,
    headCostFun_policyCostSeq]
  congr 1; ext θ; congr 1; congr 1; ext x'
  rw [sliceCostSeq_policyCostSeq,
    ← additiveDynamicRiskFilter_apply T ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩,
    additiveDynamicRiskFilter_eq_mkDynamicRiskFilter]

/-- Disintegration of `mdpPolicyValue (additiveDynamicRiskFilter X Θ T)` at `t < T` directly in
terms of `nextStepLawTheta` and shifted `tailLawKernel`. -/
theorem mdpPolicyValue_additiveDynamicRiskFilter_disintegration_tailLaw {t T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T)
    (h : StateHistory X t) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
        ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h =
      expectationMap Θ
        (fun θ ↦ c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h)
            (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) θ +
          expectationMap X
            (fun x' ↦ additiveCondRiskFilter X Θ (t + 1) T
              (policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x'))
              (diracSemidirectProb θ (tailLawKernel K π (snocHistory h x'))))
            (nextStepLawTheta K π ht θ h))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h) := by
  rw [mdpPolicyValue_additiveDynamicRiskFilter_disintegration K c π hT x₁ ξ₁ ht₁ ht h]
  refine map_congr_atomSupp (hasSupportPropertyMap_expectationMap Θ) fun θ hθ ↦ ?_
  rw [firstStepCondProb_tailJointLaw_of_mem_atomSupp ht hθ]; congr 1
  refine map_congr_atomSupp (hasSupportPropertyMap_expectationMap X) fun x' hx' ↦ ?_
  rw [nextStepLawTheta_eq_kernel ht₁ ht θ h] at hx'
  rw [sliceTailProb_diracSemidirectProb_tailJointLaw ht₁ ht hθ hx']
end AdditiveMDP

/-! ### 3. Entropic Dynamic Risk Filter and Clinical-Trials Bernoulli Model -/

section EntropicRiskFilter
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Finite Θ] [MeasurableSingletonClass Θ] [Nonempty X]

/-- Full six-axiom regularity bundle for `entropicDynamicRiskFilter X Θ κ T` when `0 < κ`. -/
theorem isRegular_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    IsNormalizedFilter (entropicDynamicRiskFilter X Θ κ T) ∧
      IsMonotonicFilter (entropicDynamicRiskFilter X Θ κ T) ∧
      IsTranslationInvariantFilter (entropicDynamicRiskFilter X Θ κ T) ∧
      HasSupportPropertyFilter (entropicDynamicRiskFilter X Θ κ T) ∧
      IsParameterConsistentFilter (entropicDynamicRiskFilter X Θ κ T) ∧
      IsTimeConsistentFilter (entropicDynamicRiskFilter X Θ κ T) := by
  rw [entropicDynamicRiskFilter_def]
  exact isRegular_mkDynamicRiskFilter
    (fun _ ↦ ⟨isNormalizedMap_entropicRiskMap Θ κ, isMonotonicMap_entropicRiskMap Θ hκ,
      isTranslationInvariantMap_entropicRiskMap Θ hκ, hasSupportPropertyMap_entropicRiskMap Θ κ⟩)
    (fun _ _ ↦ ⟨isNormalizedMap_entropicRiskMap X κ, isMonotonicMap_entropicRiskMap X hκ,
      hasSupportPropertyMap_entropicRiskMap X κ⟩)

/-- `entropicDynamicRiskFilter` is normalized for `0 < κ`. -/
theorem isNormalizedFilter_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    IsNormalizedFilter (entropicDynamicRiskFilter X Θ κ T) :=
  (isRegular_entropicDynamicRiskFilter hκ T).1

/-- `entropicDynamicRiskFilter` is monotonic for `0 < κ`. -/
theorem isMonotonicFilter_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    IsMonotonicFilter (entropicDynamicRiskFilter X Θ κ T) :=
  (isRegular_entropicDynamicRiskFilter hκ T).2.1

/-- `entropicDynamicRiskFilter` is translation invariant for `0 < κ`. -/
theorem isTranslationInvariantFilter_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    IsTranslationInvariantFilter (entropicDynamicRiskFilter X Θ κ T) :=
  (isRegular_entropicDynamicRiskFilter hκ T).2.2.1

/-- `entropicDynamicRiskFilter` has the atomic support property for `0 < κ`. -/
theorem hasSupportPropertyFilter_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    HasSupportPropertyFilter (entropicDynamicRiskFilter X Θ κ T) :=
  (isRegular_entropicDynamicRiskFilter hκ T).2.2.2.1

/-- `entropicDynamicRiskFilter` is parameter consistent for `0 < κ`. -/
theorem isParameterConsistentFilter_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    IsParameterConsistentFilter (entropicDynamicRiskFilter X Θ κ T) :=
  (isRegular_entropicDynamicRiskFilter hκ T).2.2.2.2.1

/-- `entropicDynamicRiskFilter` is time consistent for `0 < κ`. -/
theorem isTimeConsistentFilter_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ) (T : ℕ) :
    IsTimeConsistentFilter (entropicDynamicRiskFilter X Θ κ T) :=
  (isRegular_entropicDynamicRiskFilter hκ T).2.2.2.2.2

omit [Finite X] [MeasurableSingletonClass X] in
/-- The marginal risk mapping of `entropicDynamicRiskFilter X Θ κ T` at stage `t` is
`entropicRiskMap Θ κ`. -/
@[simp, grind =] theorem marginalRiskMap_entropicDynamicRiskFilter (κ : ℝ) {T : ℕ}
    (t : Set.Icc 1 T) :
    marginalRiskMap t.val T (entropicDynamicRiskFilter X Θ κ T t) = entropicRiskMap Θ κ := by
  rw [entropicDynamicRiskFilter_def]
  exact marginalRiskMap_mkDynamicRiskFilter (fun _ ↦ isNormalizedMap_entropicRiskMap Θ κ)
    (fun _ _ ↦ isNormalizedMap_entropicRiskMap X κ) t

omit [Finite X] [MeasurableSingletonClass X] in
/-- The transition risk mapping of `entropicDynamicRiskFilter X Θ κ T` at stage `t < T` and `θ`
is `entropicRiskMap X κ` whenever `0 < κ`. -/
@[simp, grind =] theorem transitionRiskMap_entropicDynamicRiskFilter {κ : ℝ} (hκ : 0 < κ)
    {t T : ℕ} (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) :
    transitionRiskMap (entropicDynamicRiskFilter X Θ κ T) ht₁ ht θ = entropicRiskMap X κ := by
  rw [entropicDynamicRiskFilter_def]
  exact transitionRiskMap_mkDynamicRiskFilter
    (fun _ ↦ ⟨isNormalizedMap_entropicRiskMap Θ κ, isTranslationInvariantMap_entropicRiskMap Θ hκ,
      hasSupportPropertyMap_entropicRiskMap Θ κ⟩)
    ht₁ ht (fun _ _ _ ↦ isNormalizedMap_entropicRiskMap X κ) θ

/-- Exact closed-form log-moment-generating-function representation of
`entropicDynamicRiskFilter X Θ κ T` as `entropicRisk` of `totalTailCost Z` under `P`. -/
theorem entropicDynamicRiskFilter_eq_entropicRisk_totalTailCost {κ : ℝ} (hκ : 0 < κ) {T : ℕ}
    (t : Set.Icc 1 T) (Z : CondCostSeq X Θ t.val T) (P : TailJointProb X Θ t.val T) :
    entropicDynamicRiskFilter X Θ κ T t Z P =
      entropicRisk (P : Measure (TailPath X t.val T × Θ)) κ (totalTailCost Z) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hrec {s : ℕ} (hs₁ : 1 ≤ s) (hsT : s ≤ T) :
      ∀ (W : CondCostSeq X Θ s T) (Q : TailJointProb X Θ s T),
        entropicDynamicRiskFilter X Θ κ T ⟨s, Set.mem_Icc.mpr ⟨hs₁, hsT⟩⟩ W Q =
          entropicRisk (Q : Measure (TailPath X s T × Θ)) κ (totalTailCost W) := by
    induction hk : T - s generalizing s with
    | zero =>
      obtain rfl : s = T := by omega
      intro W Q
      rw [entropicDynamicRiskFilter_def, mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨hs₁, hsT⟩),
        entropicRiskMap_apply, entropicRisk_apply, entropicRisk_apply]
      simp_rw [totalTailCost_terminal]
      rw [integral_snd_marginalTheta Q (fun θ ↦ Real.exp (κ * headCostFun le_rfl W θ))]
    | succ k ih =>
      have hs : s < T := by omega
      have ih_next := ih (Nat.le_add_left 1 s) hs (by omega)
      intro W Q
      rw [entropicDynamicRiskFilter_def, mkDynamicRiskFilter_lt (Set.mem_Icc.mpr ⟨hs₁, hsT⟩) hs,
        entropicRiskMap_apply, entropicRisk_apply, entropicRisk_apply]
      congr 1; congr 1
      conv_rhs => rw [← semidirectProb_marginalTheta_condKernelTheta Q]
      rw [integral_semidirectProb _ _ .of_finite]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
      dsimp only; rw [← condProbTheta_toMeasure]
      simp_rw [← entropicDynamicRiskFilter_def, ih_next, entropicRisk_apply,
        integral_sliceTailProb_diracSemidirectProb hs Q θ, entropicRiskMap_apply,
        entropicRisk_apply]
      have hinner (x : X) :
          Real.exp (κ * (κ⁻¹ * Real.log (∫ ys,
              Real.exp (κ * totalTailCost (sliceCostSeq W x) (ys, θ))
                ∂(condSliceTailProb hs Q θ x : Measure (TailPath X (s + 1) T))))) =
            ∫ ys, Real.exp (κ * totalTailCost (sliceCostSeq W x) (ys, θ))
              ∂(condSliceTailProb hs Q θ x : Measure (TailPath X (s + 1) T)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hκ0, one_mul, Real.exp_log
          (pos_integral_of_pos (condSliceTailProb hs Q θ x) fun _ ↦ Real.exp_pos _)]
      simp_rw [hinner]
      have houter_pos := pos_integral_of_pos (firstStepCondProb hs Q θ) fun x ↦
        pos_integral_of_pos (condSliceTailProb hs Q θ x) fun ys ↦
          Real.exp_pos (κ * totalTailCost (sliceCostSeq W x) (ys, θ))
      rw [mul_add, Real.exp_add, ← mul_assoc, mul_inv_cancel₀ hκ0, one_mul,
        Real.exp_log houter_pos, ← integral_const_mul,
        integral_condProbTheta_eq_firstStep_condSlice hs Q θ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ys ↦ ?_)
      dsimp only; rw [totalTailCost_consIoc hs, mul_add, Real.exp_add]
  rcases t with ⟨s, hsmem⟩
  exact hrec (Set.mem_Icc.mp hsmem).1 (Set.mem_Icc.mp hsmem).2 Z P

/-- Explicit log-exponential integral formula for `entropicDynamicRiskFilter X Θ κ T` when
`0 < κ`. -/
theorem entropicDynamicRiskFilter_eq_log_integral_exp {κ : ℝ} (hκ : 0 < κ) {T : ℕ}
    (t : Set.Icc 1 T) (Z : CondCostSeq X Θ t.val T) (P : TailJointProb X Θ t.val T) :
    entropicDynamicRiskFilter X Θ κ T t Z P =
      κ⁻¹ * Real.log (∫ p, Real.exp (κ * totalTailCost Z p)
        ∂(P : Measure (TailPath X t.val T × Θ))) := by
  rw [entropicDynamicRiskFilter_eq_entropicRisk_totalTailCost hκ, entropicRisk_apply]
end EntropicRiskFilter

section EntropicMDP
variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Finite Θ] [MeasurableSingletonClass Θ] [Nonempty X]

/-- Evaluation of `entropicRiskMap Θ κ` on `posteriorBelief` as a log-moment-generating
integral. -/
theorem entropicRiskMap_posteriorBelief_apply {t T : ℕ} (κ : ℝ)
    (K : TransitionLaw X U Θ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (htT : t ≤ T) (h : StateHistory X t) (v : Θ → ℝ) :
    entropicRiskMap Θ κ v (posteriorBelief K π hT x₁ ξ₁ htT h) =
      κ⁻¹ * Real.log (∫ θ, Real.exp (κ * v θ)
        ∂(posteriorBelief K π hT x₁ ξ₁ htT h : Measure Θ)) := by
  rw [entropicRiskMap_apply, entropicRisk_apply]

/-- Nested one-step entropic risk evaluation on `posteriorBelief` and `firstStepCondProb`
simplifies to the joint next-step log-MGF and conditional path expectation. -/
theorem entropicRiskMap_step_posteriorBelief_eq {t T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (π : Policy X U T) (hT : 1 ≤ T) (x₁ : X)
    (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T) (h : StateHistory X t)
    (v : Θ → ℝ) (w : X → Θ → ℝ) :
    entropicRiskMap Θ κ
        (fun θ ↦ v θ + entropicRiskMap X κ (fun y ↦ w y θ)
          (firstStepCondProb ht (tailJointLaw K π hT x₁ ξ₁ ht.le h) θ))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h) =
      κ⁻¹ * Real.log (∫ θ, ∫ y, Real.exp (κ * (v θ + w y θ))
        ∂(nextStepLawTheta K π ht θ h : Measure X)
        ∂(posteriorBelief K π hT x₁ ξ₁ ht.le h : Measure Θ)) ∧
    (historyProb K π hT x₁ ξ₁ ht.le h ≠ 0 →
      entropicRiskMap Θ κ
          (fun θ ↦ v θ + entropicRiskMap X κ (fun y ↦ w y θ)
            (firstStepCondProb ht (tailJointLaw K π hT x₁ ξ₁ ht.le h) θ))
          (posteriorBelief K π hT x₁ ξ₁ ht.le h) =
        κ⁻¹ * Real.log (∫ ω, Real.exp (κ * (v ω.2 + w (headIoc ht (pathTail ω.1)) ω.2))
          ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|bayesianHistoryEvent ht.le h]))) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hfirst : entropicRiskMap Θ κ
      (fun θ ↦ v θ + entropicRiskMap X κ (fun y ↦ w y θ)
        (firstStepCondProb ht (tailJointLaw K π hT x₁ ξ₁ ht.le h) θ))
      (posteriorBelief K π hT x₁ ξ₁ ht.le h) =
    κ⁻¹ * Real.log (∫ θ, ∫ y, Real.exp (κ * (v θ + w y θ))
      ∂(nextStepLawTheta K π ht θ h : Measure X)
      ∂(posteriorBelief K π hT x₁ ξ₁ ht.le h : Measure Θ)) := by
    rw [map_congr_atomSupp (hasSupportPropertyMap_entropicRiskMap Θ κ) (g := fun θ ↦
      v θ + entropicRiskMap X κ (fun y ↦ w y θ) (nextStepLawTheta K π ht θ h)) fun θ hθ ↦ by
        dsimp only; rw [firstStepCondProb_tailJointLaw_of_mem_atomSupp ht hθ]]
    rw [entropicRiskMap_apply, entropicRisk_apply]; congr 1; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [entropicRiskMap_apply, entropicRisk_apply, mul_add, Real.exp_add, ← mul_assoc,
      mul_inv_cancel₀ hκ0, one_mul, Real.exp_log (pos_integral_of_pos
        (nextStepLawTheta K π ht θ h) fun _ ↦ Real.exp_pos _), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [mul_add, Real.exp_add])
  refine ⟨hfirst, fun hpos ↦ hfirst.trans ?_⟩
  congr 1; congr 1
  rw [integral_cond_bayesianPathLaw_eq ht₁ hpos (F := fun p : TailPath X t T × Θ ↦
    Real.exp (κ * (v p.2 + w (headIoc ht p.1) p.2))) .of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [nextStepLawTheta_toMeasure,
    integral_map (measurable_headIoc ht).aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Conditional log-MGF representation of `mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T)`
given any positive-probability history `h`. -/
theorem mdpPolicyValue_entropicDynamicRiskFilter_eq_condIntegral {t T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (htT : t ≤ T)
    (h : StateHistory X t) (hpos : historyProb K π hT x₁ ξ₁ htT h ≠ 0) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
        ⟨t, Set.mem_Icc.mpr ⟨ht₁, htT⟩⟩ h =
      κ⁻¹ * Real.log (∫ w, Real.exp (κ * totalTailCost (policyCostSeq c π ht₁ htT h)
          (pathTail w.1, w.2))
        ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|bayesianHistoryEvent htT h])) := by
  rw [mdpPolicyValue_def, entropicDynamicRiskFilter_eq_log_integral_exp hκ]
  congr 1; congr 1
  exact integral_tailJointLaw_eq_cond_bayesianPathLaw K π hT x₁ ξ₁ ht₁ hpos _

/-- Full-horizon entropic risk-sensitive criterion at stage `t = 1` given a positive-probability
initial history `h₁`. -/
theorem mdpPolicyValue_entropicDynamicRiskFilter_stageOne {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (h₁ : StateHistory X 1)
    (hpos : historyProb K π hT x₁ ξ₁ hT h₁ ≠ 0) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁ =
      κ⁻¹ * Real.log (∫ w, Real.exp (κ * ∑ s : Set.Icc 1 T,
          c s (w.1 s) (π s (pathHistory (Set.mem_Icc.mp s.2).2 w.1)) w.2)
        ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|bayesianHistoryEvent hT h₁])) := by
  rw [mdpPolicyValue_entropicDynamicRiskFilter_eq_condIntegral hκ K c π hT x₁ ξ₁ le_rfl hT h₁ hpos]
  congr 1; congr 1
  have hae : ∀ᵐ w ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|bayesianHistoryEvent hT h₁]),
      w ∈ bayesianHistoryEvent hT h₁ := by
    rw [ae_iff, cond_apply .of_discrete,
      show bayesianHistoryEvent hT h₁ ∩ {w | w ∉ bayesianHistoryEvent hT h₁} = ∅ by ext; simp,
      measure_empty, mul_zero]
  refine integral_congr_ae (hae.mono fun w hw ↦ ?_)
  dsimp only; congr 1; congr 1; rw [totalTailCost_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hglue : glueHistoryPrefix h₁ (tailPrefixIoc (Set.mem_Icc.mp s.2).2 (pathTail (t := 1) w.1)) =
      pathHistory (Set.mem_Icc.mp s.2).2 w.1 := by
    rw [glueHistoryPrefix_tailPrefixIoc, glueHistoryPrefix_eq_glueHistoryTail, ← hw,
      glueHistoryTail_pathHistory_pathTail hT, ← pathHistory_def]
  rw [policyCostSeq_apply, hglue, currentState_def, pathHistory_apply]

/-- Unconditional stage-1 entropic risk-sensitive criterion at `singletonHistory x₁`. -/
theorem mdpPolicyValue_entropicDynamicRiskFilter_singletonHistory {T : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T) K c π hT x₁ ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (singletonHistory x₁) =
      κ⁻¹ * Real.log (∫ w, Real.exp (κ * ∑ s : Set.Icc 1 T,
          c s (w.1 s) (π s (pathHistory (Set.mem_Icc.mp s.2).2 w.1)) w.2)
        ∂((bayesianPathLaw K π hT x₁ ξ₁).toMeasure[|
          bayesianHistoryEvent hT (singletonHistory x₁)])) :=
  mdpPolicyValue_entropicDynamicRiskFilter_stageOne hκ K c π hT x₁ ξ₁ (singletonHistory x₁)
    (by rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero)
end EntropicMDP

section ClinicalTrials
/-- In the clinical-trials model, `nextStepLawTheta` equals the Bernoulli law with toxicity
probability `Ψ θ (π_t h)`. -/
@[grind =] theorem nextStepLawTheta_clinicalTrialsKernel {U Θ : Type*} {t T : ℕ}
    (Ψ : Θ → U → ℝ) (hΨ : ∀ θ u, Ψ θ u ∈ Set.Icc 0 1) (π : Policy Bool U T)
    (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) (h : StateHistory Bool t) :
    nextStepLawTheta (clinicalTrialsKernel Ψ hΨ) π ht θ h =
      bernoulliProb (Ψ θ (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h))
        (hΨ θ (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h)) := by
  rw [nextStepLawTheta_eq_kernel ht₁ ht, stepKernel_def, clinicalTrialsKernel_apply]

/-- Closed-form Bernoulli entropic transition risk formula for the clinical-trials transition
kernel `clinicalTrialsKernel Ψ hΨ`. -/
theorem entropicRiskMap_nextStepLawTheta_clinicalTrialsKernel {U Θ : Type*} {t T : ℕ} (κ : ℝ)
    (Ψ : Θ → U → ℝ) (hΨ : ∀ θ u, Ψ θ u ∈ Set.Icc 0 1) (π : Policy Bool U T)
    (ht₁ : 1 ≤ t) (ht : t < T) (θ : Θ) (h : StateHistory Bool t) (w : Bool → Θ → ℝ) :
    entropicRiskMap Bool κ (fun y ↦ w y θ)
        (nextStepLawTheta (clinicalTrialsKernel Ψ hΨ) π ht θ h) =
      κ⁻¹ * Real.log ((1 - Ψ θ (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h)) * Real.exp (κ * w false θ) +
        Ψ θ (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) * Real.exp (κ * w true θ)) := by
  rw [nextStepLawTheta_clinicalTrialsKernel Ψ hΨ π ht₁ ht θ h, entropicRiskMap_apply,
    entropicRisk_apply, integral_bernoulliProb]

/-- Clinical-trials dose-mismatch stage cost `|appliedDose u - targetDose θ|` penalizing over- and
under-dosage relative to the unknown target dose. -/
def clinicalDoseCost {X U Θ : Type*} {T : ℕ} (appliedDose : U → ℝ) (targetDose : Θ → ℝ) :
    Set.Icc 1 T → X → U → Θ → ℝ :=
  fun _ _ u θ ↦ |appliedDose u - targetDose θ|

theorem clinicalDoseCost_def {X U Θ : Type*} {T : ℕ} (appliedDose : U → ℝ) (targetDose : Θ → ℝ) :
    clinicalDoseCost (X := X) (T := T) appliedDose targetDose =
      fun _ _ u θ ↦ |appliedDose u - targetDose θ| := (rfl)

@[simp, grind =] theorem clinicalDoseCost_apply {X U Θ : Type*} {T : ℕ}
    (appliedDose : U → ℝ) (targetDose : Θ → ℝ) (t : Set.Icc 1 T) (x : X) (u : U) (θ : Θ) :
    clinicalDoseCost appliedDose targetDose t x u θ = |appliedDose u - targetDose θ| := (rfl)

theorem clinicalDoseCost_nonneg {X U Θ : Type*} {T : ℕ}
    (appliedDose : U → ℝ) (targetDose : Θ → ℝ) (t : Set.Icc 1 T) (x : X) (u : U) (θ : Θ) :
    0 ≤ clinicalDoseCost appliedDose targetDose t x u θ :=
  abs_nonneg _
end ClinicalTrials

/-! ### 4. Recursive Dynamic Risk Filters, Additive & Entropic Recursiveness, and Counterexample -/

section ContinuationDecomposition
variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Countable X] [MeasurableSingletonClass X] [Nonempty X]
  [Countable Θ] [MeasurableSingletonClass Θ]

/-- On parameter and transition support atoms, `condContinuationValue` evaluates `ρ` at `t + 1`
on the shifted policy cost sequence and `diracSemidirectProb θ (tailLawKernel K π (h, x'))`. -/
theorem condContinuationValue_eq_of_mem_atomSupp {t T : ℕ} (ρ : DynamicRiskFilter X Θ T)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T)
    {θ : Θ} {h : StateHistory X t} {x' : X}
    (hθ : θ ∈ atomSupp (posteriorBelief K π hT x₁ ξ₁ ht.le h))
    (hx' : x' ∈ atomSupp (stepKernel K π ht₁ ht.le θ h)) :
    condContinuationValue ρ K c π hT x₁ ξ₁ ht₁ ht θ h x' =
      ρ ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩
        (policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x'))
        (diracSemidirectProb θ (tailLawKernel K π (snocHistory h x'))) := by
  rw [condContinuationValue_def, sliceCostSeq_policyCostSeq,
    sliceTailProb_diracSemidirectProb_tailJointLaw ht₁ ht hθ hx']

/-- Compact one-step policy-value decomposition of `mkDynamicRiskFilter ρHat σ` in terms of
`condContinuationValue`, `nextStepLawTheta`, and `posteriorBelief`. -/
theorem mdpPolicyValue_mkDynamicRiskFilter_lt_eq_condContinuationValue {t T : ℕ}
    {ht₁ : 1 ≤ t} {ht : t < T}
    {ρHat : Set.Icc 1 T → MarginalRiskMap Θ} {σ : Set.Ico 1 T → Θ → TransitionRiskMap X}
    (hsupp : HasSupportPropertyMap (ρHat ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩))
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (h : StateHistory X t) :
    mdpPolicyValue (mkDynamicRiskFilter ρHat σ) K c π hT x₁ ξ₁
        ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h =
      ρHat ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
        (fun θ ↦ c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h)
            (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) θ +
          σ ⟨t, Set.mem_Ico.mpr ⟨ht₁, ht⟩⟩ θ
            (fun x' ↦ condContinuationValue (mkDynamicRiskFilter ρHat σ)
              K c π hT x₁ ξ₁ ht₁ ht θ h x')
            (nextStepLawTheta K π ht θ h))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h) := by
  rw [mdpPolicyValue_def, mkDynamicRiskFilter_lt (Set.mem_Icc.mpr ⟨ht₁, ht.le⟩) ht,
    marginalTheta_tailJointLaw, headCostFun_policyCostSeq]
  refine map_congr_atomSupp hsupp fun θ hθ ↦ ?_
  dsimp only; rw [firstStepCondProb_tailJointLaw_of_mem_atomSupp ht hθ]
  simp only [condContinuationValue_def]

/-- Compact one-step policy-value decomposition of any regular dynamic risk filter `ρ` via its
canonical `marginalRiskMap`, `transitionRiskMap`, and `condContinuationValue`. -/
theorem mdpPolicyValue_eq_condContinuationValue_of_regular {t T : ℕ}
    {ρ : DynamicRiskFilter X Θ T} (hnorm : IsNormalizedFilter ρ) (hmono : IsMonotonicFilter ρ)
    (htrans : IsTranslationInvariantFilter ρ) (hsupp : HasSupportPropertyFilter ρ)
    (hparam : IsParameterConsistentFilter ρ) (htc : IsTimeConsistentFilter ρ)
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T)
    (h : StateHistory X t) :
    mdpPolicyValue ρ K c π hT x₁ ξ₁ ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h =
      marginalRiskMap t T (ρ ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩)
        (fun θ ↦ c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h)
            (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) θ +
          transitionRiskMap ρ ht₁ ht θ
            (fun x' ↦ condContinuationValue ρ K c π hT x₁ ξ₁ ht₁ ht θ h x')
            (nextStepLawTheta K π ht θ h))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h) := by
  obtain ⟨ρHat, σ, hρHat, hσ_eq, hσ, hρ_eq⟩ :=
    (dynamicRiskFilter_structure_iff ρ).mp ⟨hnorm, hmono, htrans, hsupp, hparam, htc⟩
  have hHat_eq : marginalRiskMap t T (ρ ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩) =
      ρHat ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ := by
    rw [hρ_eq]; exact marginalRiskMap_mkDynamicRiskFilter (fun i ↦ (hρHat i).1)
      (fun j θ ↦ (hσ j θ).1) ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩
  have htr_eq : transitionRiskMap ρ ht₁ ht = σ ⟨t, Set.mem_Ico.mpr ⟨ht₁, ht⟩⟩ :=
    (hσ_eq ⟨t, Set.mem_Ico.mpr ⟨ht₁, ht⟩⟩).symm
  rw [hHat_eq, htr_eq]; conv_lhs => rw [hρ_eq]
  conv in condContinuationValue ρ _ _ _ _ _ _ _ _ _ _ _ => rw [hρ_eq]
  exact mdpPolicyValue_mkDynamicRiskFilter_lt_eq_condContinuationValue
    (hρHat ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩).2.2.2 K c π hT x₁ ξ₁ h
end ContinuationDecomposition

section RecursiveAnalysis
variable {X U Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  [Finite X] [MeasurableSingletonClass X] [Finite Θ] [MeasurableSingletonClass Θ] [Nonempty X]

omit [Nonempty X] in
private theorem integral_step_eq_bayesUpdate (K : TransitionLaw X U Θ) (x : X) (u : U)
    (ξ : ProbabilityMeasure Θ) (g : X → Θ → ℝ) (F : X → ℝ)
    (hF : ∀ x', bayesDenom K x u x' ξ ≠ 0 →
      F x' = ∫ θ, g x' θ ∂(bayesUpdate K x u x' ξ : Measure Θ)) :
    ∫ θ, (∫ x', g x' θ ∂(K θ x u : Measure X)) ∂(ξ : Measure Θ) =
      ∫ θ, (∫ x', F x' ∂(K θ x u : Measure X)) ∂(ξ : Measure Θ) := by
  cases nonempty_fintype X; cases nonempty_fintype Θ
  simp_rw [integral_fintype .of_finite, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  by_cases hd : bayesDenom K x u x' ξ = 0
  · have hzero (θ : Θ) : (ξ : Measure Θ).real {θ} * (K θ x u : Measure X).real {x'} = 0 := by
      have hlint : ∫⁻ θ', (K θ' x u).toMeasure {x'} ∂(ξ : Measure Θ) = 0 := hd
      have hle : (K θ x u).toMeasure {x'} * (ξ : Measure Θ) {θ} ≤
          ∫⁻ θ', (K θ' x u).toMeasure {x'} ∂(ξ : Measure Θ) := by
        calc (K θ x u).toMeasure {x'} * (ξ : Measure Θ) {θ}
            = ∫⁻ _ in ({θ} : Set Θ), (K θ x u).toMeasure {x'} ∂(ξ : Measure Θ) := by
              rw [MeasureTheory.setLIntegral_const]
          _ = ∫⁻ θ' in ({θ} : Set Θ), (K θ' x u).toMeasure {x'} ∂(ξ : Measure Θ) :=
              setLIntegral_congr_fun (.of_discrete) fun θ' hθ' ↦ by
                rw [Set.mem_singleton_iff.mp hθ']
          _ ≤ ∫⁻ θ', (K θ' x u).toMeasure {x'} ∂(ξ : Measure Θ) :=
              setLIntegral_le_lintegral _ _
      have hm0 : (K θ x u).toMeasure {x'} * (ξ : Measure Θ) {θ} = 0 :=
        le_antisymm (hle.trans_eq hlint) zero_le
      simpa only [Measure.real, mul_comm, ENNReal.toReal_mul, ENNReal.toReal_zero] using
        congrArg ENNReal.toReal hm0
    simp_rw [hzero, zero_mul]
  · rw [hF x' hd, integral_fintype .of_finite]
    simp_rw [smul_eq_mul]
    rw [← Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hbu := bayesUpdate_real_apply_of_ne_zero (K := K) (x := x) (u := u) (x' := x')
      (ξ := ξ) hd {θ}
    have hset : ∫ θ' in ({θ} : Set Θ), (K θ' x u).toMeasure.real {x'} ∂(ξ : Measure Θ) =
        (ξ : Measure Θ).real {θ} * (K θ x u : Measure X).real {x'} := by
      rw [setIntegral_congr_fun (.of_discrete) (g := fun _ ↦ (K θ x u : Measure X).real {x'})
        fun θ' hθ' ↦ by rw [Set.mem_singleton_iff.mp hθ'], setIntegral_const, smul_eq_mul]
    have hden_sum : ∫ θ', (K θ' x u).toMeasure.real {x'} ∂(ξ : Measure Θ) =
        ∑ i : Θ, (ξ : Measure Θ).real {i} * (K i x u : Measure X).real {x'} := by
      rw [integral_fintype .of_finite]; simp_rw [smul_eq_mul]
    have hden_ne : (∑ i : Θ, (ξ : Measure Θ).real {i} * (K i x u : Measure X).real {x'}) ≠ 0 := by
      intro hsum0; apply hd; rw [bayesDenom_def, lintegral_fintype]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_contra hi
      have hpos_i : 0 < (ξ : Measure Θ).real {i} * (K i x u : Measure X).real {x'} :=
        mul_pos (ENNReal.toReal_pos (right_ne_zero_of_mul hi) (measure_ne_top _ _))
          (ENNReal.toReal_pos (left_ne_zero_of_mul hi) (measure_ne_top _ _))
      have hle_sum := Finset.single_le_sum
        (f := fun j : Θ ↦ (ξ : Measure Θ).real {j} * (K j x u : Measure X).real {x'})
        (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg) (Finset.mem_univ i)
      linarith
    change _ = (∑ i : Θ, (ξ : Measure Θ).real {i} * (K i x u : Measure X).real {x'}) *
      ((bayesUpdate K x u x' ξ).toMeasure.real {θ} * g x' θ)
    rw [hbu, hset, hden_sum, ← mul_assoc, mul_div_cancel₀ _ hden_ne]

/-- Terminal policy value of `additiveDynamicRiskFilter` as posterior parameter expectation. -/
theorem mdpPolicyValue_additiveDynamicRiskFilter_terminal {T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (h : StateHistory X T) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
        ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h =
      ∫ θ, c ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ (currentState hT h)
          (π ⟨T, Set.mem_Icc.mpr ⟨hT, le_rfl⟩⟩ h) θ
        ∂(posteriorBelief K π hT x₁ ξ₁ le_rfl h : Measure Θ) := by
  rw [mdpPolicyValue_def, additiveDynamicRiskFilter_eq_mkDynamicRiskFilter,
    mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨hT, le_rfl⟩), marginalTheta_tailJointLaw,
    headCostFun_policyCostSeq, expectationMap_apply]

/-- Recursive one-step Bellman-type evaluation of `mdpPolicyValue (additiveDynamicRiskFilter X Θ T)`
along any positive-probability history `h` at stage `t < T`. -/
theorem mdpPolicyValue_additiveDynamicRiskFilter_step {t T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ) (π : Policy X U T)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) (ht₁ : 1 ≤ t) (ht : t < T)
    (h : StateHistory X t) (hpos : historyProb K π hT x₁ ξ₁ ht.le h ≠ 0) :
    mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
        ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h =
      expectationMap Θ
        (fun θ ↦ c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ (currentState ht₁ h)
            (π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h) θ +
          expectationMap X
            (fun x' ↦ mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
              ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩ (snocHistory h x'))
            (nextStepLawTheta K π ht θ h))
        (posteriorBelief K π hT x₁ ξ₁ ht.le h) := by
  let x := currentState ht₁ h
  let u := π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h
  let ξ := posteriorBelief K π hT x₁ ξ₁ ht.le h
  let Z' (x' : X) := policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x')
  let g (x' : X) (θ : Θ) :=
    ∫ ys, totalTailCost (Z' x') (ys, θ) ∂(tailLawTheta K π θ (snocHistory h x') : Measure _)
  rw [mdpPolicyValue_def, additiveDynamicRiskFilter_apply, additiveCondRiskFilter_apply,
    tailJointLaw_def, integral_semidirectProb _ _ .of_finite]
  simp_rw [probKernel_apply]
  have hsplit (θ : Θ) :
      ∫ xs, totalTailCost (policyCostSeq c π ht₁ ht.le h) (xs, θ)
          ∂(tailLawTheta K π θ h : Measure _) =
        c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ + ∫ x', g x' θ ∂(K θ x u : Measure X) := by
    rw [integral_tailLawTheta_of_lt ht₁ ht .of_finite]
    simp_rw [totalTailCost_consIoc ht, headCostFun_policyCostSeq,
      sliceCostSeq_policyCostSeq ht₁ ht]
    have hinner (x' : X) :
        ∫ ys, (c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ + totalTailCost (Z' x') (ys, θ))
            ∂(tailLawTheta K π θ (snocHistory h x') : Measure _) =
          c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ + g x' θ := by
      rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
    change ∫ x', (c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ + g x' θ) ∂(K θ x u : Measure X) = _
    rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
  simp_rw [hsplit]; rw [expectationMap_apply]
  simp_rw [nextStepLawTheta_eq_kernel ht₁ ht, expectationMap_apply]
  change ∫ θ, (c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ + ∫ x', g x' θ ∂(K θ x u : Measure X))
      ∂(ξ : Measure Θ) =
    ∫ θ, (c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ +
        ∫ x', mdpPolicyValue (additiveDynamicRiskFilter X Θ T) K c π hT x₁ ξ₁
          ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩ (snocHistory h x')
          ∂(K θ x u : Measure X))
      ∂(ξ : Measure Θ)
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite]; congr 1
  refine integral_step_eq_bayesUpdate K x u ξ g _ fun x' hd ↦ ?_
  have hpos' : historyProb K π hT x₁ ξ₁ ht (snocHistory h x') ≠ 0 := by
    rw [bayesianPathLaw_snocHistory ht₁ ht hpos x']; exact mul_ne_zero hpos hd
  rw [mdpPolicyValue_def, additiveDynamicRiskFilter_apply, additiveCondRiskFilter_apply,
    tailJointLaw_def, posteriorBelief_snocHistory ht₁ ht hpos',
    integral_semidirectProb _ _ .of_finite]
  simp_rw [probKernel_apply]; rfl

/-- `additiveDynamicRiskFilter X Θ T` is recursive with operators `expectationMap Θ` and
`expectationMap X` for every uncertain MDP `(K, c, x₁, ξ₁)`. -/
theorem isRecursiveWithOperators_additiveDynamicRiskFilter {T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsRecursiveWithOperators (additiveDynamicRiskFilter X Θ T)
      (fun _ ↦ expectationMap Θ) (fun _ _ ↦ expectationMap X) K c hT x₁ ξ₁ := by
  rw [isRecursiveWithOperators_iff]
  refine ⟨fun _ ↦ ⟨isNormalizedMap_expectationMap Θ, isMonotonicMap_expectationMap Θ,
      isTranslationInvariantMap_expectationMap Θ, hasSupportPropertyMap_expectationMap Θ⟩,
    fun _ _ ↦ ⟨isNormalizedMap_expectationMap X, isMonotonicMap_expectationMap X,
      hasSupportPropertyMap_expectationMap X⟩,
    additiveDynamicRiskFilter_eq_mkDynamicRiskFilter T,
    fun π h _ ↦ by
      rw [expectationMap_apply]
      exact mdpPolicyValue_additiveDynamicRiskFilter_terminal K c π hT x₁ ξ₁ h,
    fun π t ht₁ ht h hpos ↦
      mdpPolicyValue_additiveDynamicRiskFilter_step K c π hT x₁ ξ₁ ht₁ ht h hpos⟩

/-- `additiveDynamicRiskFilter X Θ T` is a recursive dynamic risk filter for every uncertain MDP
`(K, c, x₁, ξ₁)`. -/
theorem isRecursiveDynamicFilter_additiveDynamicRiskFilter {T : ℕ}
    (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsRecursiveDynamicFilter (additiveDynamicRiskFilter X Θ T) K c hT x₁ ξ₁ :=
  isRecursiveDynamicFilter_iff.mpr
    ⟨_, _, isRecursiveWithOperators_additiveDynamicRiskFilter K c hT x₁ ξ₁⟩

/-- When `0 < κ` and non-terminal running costs `c t x u θ` (`t < T`) do not depend on `θ`,
`entropicDynamicRiskFilter X Θ κ T` is recursive with `entropicRiskMap Θ κ` and
`entropicRiskMap X κ` (allowing terminal costs `c T x u θ` to depend arbitrarily on `θ`). -/
theorem isRecursiveWithOperators_entropicDynamicRiskFilter_of_thetaIndepRunning {T : ℕ}
    {κ : ℝ} (hκ : 0 < κ) (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsRecursiveWithOperators (entropicDynamicRiskFilter X Θ κ T)
      (fun _ ↦ entropicRiskMap Θ κ) (fun _ _ ↦ entropicRiskMap X κ) K c hT x₁ ξ₁ := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  obtain ⟨θ₀⟩ := nonempty_of_probMeasure ξ₁
  rw [isRecursiveWithOperators_iff]
  refine ⟨fun _ ↦ ⟨isNormalizedMap_entropicRiskMap Θ κ, isMonotonicMap_entropicRiskMap Θ hκ,
      isTranslationInvariantMap_entropicRiskMap Θ hκ, hasSupportPropertyMap_entropicRiskMap Θ κ⟩,
    fun _ _ ↦ ⟨isNormalizedMap_entropicRiskMap X κ, isMonotonicMap_entropicRiskMap X hκ,
      hasSupportPropertyMap_entropicRiskMap X κ⟩,
    entropicDynamicRiskFilter_def X Θ κ T,
    fun π h _ ↦ by
      rw [mdpPolicyValue_def, entropicDynamicRiskFilter_def,
        mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨hT, le_rfl⟩), marginalTheta_tailJointLaw,
        headCostFun_policyCostSeq],
    fun π t ht₁ ht h hpos ↦ ?_⟩
  let x := currentState ht₁ h
  let u := π ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ h
  let c₀ := c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ₀
  have hc_eq (θ : Θ) : c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ = c₀ :=
    hc ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ ht x u θ θ₀
  let ξ := posteriorBelief K π hT x₁ ξ₁ ht.le h
  let Z' (x' : X) := policyCostSeq c π (Nat.le_add_left 1 t) ht (snocHistory h x')
  let g (x' : X) (θ : Θ) := ∫ ys, Real.exp (κ * totalTailCost (Z' x') (ys, θ))
    ∂(tailLawTheta K π θ (snocHistory h x') : Measure _)
  let F (x' : X) := Real.exp (κ * mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T)
    K c π hT x₁ ξ₁ ⟨t + 1, Set.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩⟩ (snocHistory h x'))
  rw [mdpPolicyValue_def, entropicDynamicRiskFilter_eq_log_integral_exp hκ,
    tailJointLaw_def, integral_semidirectProb _ _ .of_finite]
  simp_rw [probKernel_apply]
  have hlhs_theta (θ : Θ) :
      ∫ xs, Real.exp (κ * totalTailCost (policyCostSeq c π ht₁ ht.le h) (xs, θ))
          ∂(tailLawTheta K π θ h : Measure _) =
        Real.exp (κ * c₀) * ∫ x', g x' θ ∂(K θ x u : Measure X) := by
    rw [integral_tailLawTheta_of_lt ht₁ ht .of_finite]
    simp_rw [totalTailCost_consIoc ht, headCostFun_policyCostSeq,
      sliceCostSeq_policyCostSeq ht₁ ht]
    have hinner (x' : X) :
        ∫ ys, Real.exp (κ * (c ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ x u θ +
              totalTailCost (Z' x') (ys, θ)))
            ∂(tailLawTheta K π θ (snocHistory h x') : Measure _) =
          Real.exp (κ * c₀) * g x' θ := by
      simp_rw [hc_eq θ, mul_add, Real.exp_add]
      exact integral_const_mul (Real.exp (κ * c₀)) _
    rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
    change ∫ x', Real.exp (κ * c₀) * g x' θ ∂(K θ x u : Measure X) = _
    exact integral_const_mul (Real.exp (κ * c₀)) _
  simp_rw [hlhs_theta, integral_const_mul]
  rw [entropicRiskMap_apply, entropicRisk_apply]; congr 1; congr 1
  have hrhs_theta (θ : Θ) :
      Real.exp (κ * (c ⟨t, ⟨ht₁, ht.le⟩⟩ x u θ +
          entropicRiskMap X κ (fun x' ↦ mdpPolicyValue (entropicDynamicRiskFilter X Θ κ T)
            K c π hT x₁ ξ₁ ⟨t + 1, ⟨Nat.le_add_left 1 t, ht⟩⟩ (snocHistory h x'))
            (nextStepLawTheta K π ht θ h))) =
        Real.exp (κ * c₀) * ∫ x', F x' ∂(K θ x u : Measure X) := by
    rw [show (⟨t, ⟨ht₁, ht.le⟩⟩ : Set.Icc 1 T) = ⟨t, Set.mem_Icc.mpr ⟨ht₁, ht.le⟩⟩ from rfl,
      hc_eq θ, nextStepLawTheta_eq_kernel ht₁ ht, stepKernel_def, entropicRiskMap_apply,
      entropicRisk_apply, mul_add, Real.exp_add, ← mul_assoc, mul_inv_cancel₀ hκ0, one_mul,
      Real.exp_log (pos_integral_of_pos (K θ x u) fun _ ↦ Real.exp_pos _)]
  conv_rhs =>
    rw [integral_congr_ae (Filter.Eventually.of_forall hrhs_theta), integral_const_mul]
  congr 1
  refine integral_step_eq_bayesUpdate K x u ξ g F fun x' hd ↦ ?_
  have hpos' : historyProb K π hT x₁ ξ₁ ht (snocHistory h x') ≠ 0 := by
    rw [bayesianPathLaw_snocHistory ht₁ ht hpos x']; exact mul_ne_zero hpos hd
  dsimp only [F]
  rw [mdpPolicyValue_def, entropicDynamicRiskFilter_eq_log_integral_exp hκ,
    tailJointLaw_def, posteriorBelief_snocHistory ht₁ ht hpos',
    integral_semidirectProb _ _ .of_finite, ← mul_assoc, mul_inv_cancel₀ hκ0, one_mul]
  simp_rw [probKernel_apply]
  exact Real.exp_log (pos_integral_of_pos (bayesUpdate K x u x' ξ) fun θ ↦
    pos_integral_of_pos (tailLawTheta K π θ (snocHistory h x')) fun _ ↦ Real.exp_pos _)

/-- Existential recursive-filter form of entropic recursiveness under `θ`-independent running
costs. -/
theorem isRecursiveDynamicFilter_entropicDynamicRiskFilter_of_thetaIndepRunning {T : ℕ}
    {κ : ℝ} (hκ : 0 < κ) (K : TransitionLaw X U Θ) (c : Set.Icc 1 T → X → U → Θ → ℝ)
    (hc : ∀ (t : Set.Icc 1 T), t.val < T → ∀ x u θ₁ θ₂, c t x u θ₁ = c t x u θ₂)
    (hT : 1 ≤ T) (x₁ : X) (ξ₁ : ProbabilityMeasure Θ) :
    IsRecursiveDynamicFilter (entropicDynamicRiskFilter X Θ κ T) K c hT x₁ ξ₁ :=
  isRecursiveDynamicFilter_iff.mpr ⟨_, _,
    isRecursiveWithOperators_entropicDynamicRiskFilter_of_thetaIndepRunning hκ K c hc hT x₁ ξ₁⟩
end RecursiveAnalysis

section EntropicClinicalCounterexample

private theorem bernoulliProb_singleton_false {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) {false} = ENNReal.ofReal (1 - p) ∧
    (bernoulliProb p hp : Measure Bool).real {false} = 1 - p := by
  have hm : (bernoulliProb p hp : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by
    rw [bernoulliProb_toMeasure]; simp
  exact ⟨hm, by rw [Measure.real, hm, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]⟩

private theorem bernoulliProb_singleton_true {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (bernoulliProb p hp : Measure Bool) {true} = ENNReal.ofReal p ∧
    (bernoulliProb p hp : Measure Bool).real {true} = p := by
  have hm : (bernoulliProb p hp : Measure Bool) {true} = ENNReal.ofReal p := by
    rw [bernoulliProb_toMeasure]; simp
  exact ⟨hm, by rw [Measure.real, hm, ENNReal.toReal_ofReal hp.1]⟩

/-- Two-stage clinical-trials counterexample (`T = 2, X = Bool, Θ = Bool, U = Unit`,
`Ψ false () = 1 / 4`, `Ψ true () = 3 / 4`, dose-mismatch cost `c t _ () θ = if θ then 1 else 0`,
`κ = 1`, `x₁ = false`, uniform prior `ξ₁ = bernoulliProb (1 / 2)`) demonstrating that
`entropicDynamicRiskFilter Bool Bool 1 2` is not recursive with `entropicRiskMap Bool 1`. -/
theorem not_isRecursive_entropicDynamicRiskFilter_clinicalTrials :
    let Ψ : Bool → Unit → ℝ := fun θ _ ↦ if θ then 3 / 4 else 1 / 4
    let hΨ : ∀ θ u, Ψ θ u ∈ Set.Icc 0 1 := fun θ _ ↦ by
      cases θ <;> exact Set.mem_Icc.mpr ⟨by norm_num [Ψ], by norm_num [Ψ]⟩
    let K : TransitionLaw Bool Unit Bool := clinicalTrialsKernel Ψ hΨ
    let c : Set.Icc 1 2 → Bool → Unit → Bool → ℝ :=
      clinicalDoseCost (fun () ↦ 0) (fun θ ↦ if θ then 1 else 0)
    let hT : 1 ≤ 2 := by decide
    let ξ₁ : ProbabilityMeasure Bool :=
      bernoulliProb (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    let π : Policy Bool Unit 2 := fun _ _ ↦ ()
    let h₁ : StateHistory Bool 1 := singletonHistory false
    (∀ t x u θ, c t x u θ = if θ then 1 else 0) ∧
    (historyProb K π hT false ξ₁ hT h₁ ≠ 0 ∧
      ∀ x₂ : Bool, historyProb K π hT false ξ₁ le_rfl (snocHistory h₁ x₂) ≠ 0) ∧
    mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT false ξ₁
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁ =
      Real.log ((1 + Real.exp 2) / 2) ∧
    entropicRiskMap Bool 1
        (fun θ ↦ c ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (currentState le_rfl h₁)
            (π ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁) θ +
          entropicRiskMap Bool 1
            (fun x' ↦ mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT false ξ₁
              ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ (snocHistory h₁ x'))
            (nextStepLawTheta K π (by decide) θ h₁))
        (posteriorBelief K π hT false ξ₁ hT h₁) =
      Real.log ((5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16) ∧
    Real.log ((5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16) <
      Real.log ((1 + Real.exp 2) / 2) ∧
    ¬ IsRecursiveWithOperators (entropicDynamicRiskFilter Bool Bool 1 2)
        (fun _ ↦ entropicRiskMap Bool 1) (fun _ _ ↦ entropicRiskMap Bool 1)
        K c hT false ξ₁ := by
  intro Ψ hΨ K c hT ξ₁ π h₁
  have hc_val (t : Set.Icc 1 2) (x : Bool) (u : Unit) (θ : Bool) :
      c t x u θ = if θ then 1 else 0 := by cases θ <;> simp [c, clinicalDoseCost_apply]
  have hp_half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hpos₁ : historyProb K π hT false ξ₁ hT h₁ ≠ 0 := by
    rw [bayesianPathLaw_singletonHistory]; exact one_ne_zero
  have hpost₁ : posteriorBelief K π hT false ξ₁ hT h₁ = ξ₁ := posteriorBelief_singletonHistory
  have hcur₁ : currentState le_rfl h₁ = false := currentState_singletonHistory le_rfl false
  have hπ₁ : π ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁ = () := rfl
  have hden (x₂ : Bool) : bayesDenom K false () x₂ ξ₁ ≠ 0 := by
    refine bayesUpdate_denom_ne_zero (θ := false) ?_ ?_
    · dsimp only [ξ₁]; rw [mem_atomSupp_iff, (bernoulliProb_singleton_false hp_half).1]; norm_num
    · rw [mem_atomSupp_iff]; dsimp only [K]; rw [clinicalTrialsKernel_apply]
      cases x₂
      · rw [(bernoulliProb_singleton_false (hΨ false ())).1]; norm_num [Ψ]
      · rw [(bernoulliProb_singleton_true (hΨ false ())).1]; norm_num [Ψ]
  have hpos₂ (x₂ : Bool) : historyProb K π hT false ξ₁ le_rfl (snocHistory h₁ x₂) ≠ 0 := by
    have hsnoc := bayesianPathLaw_snocHistory (K := K) (π := π) (hT := hT) (x₁ := false)
      (ξ₁ := ξ₁) le_rfl (by decide : 1 < 2) hpos₁ x₂
    rw [hsnoc, hpost₁, hcur₁, hπ₁]; exact mul_ne_zero hpos₁ (hden x₂)
  have hlhs : mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT false ξ₁
      ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁ = Real.log ((1 + Real.exp 2) / 2) := by
    rw [mdpPolicyValue_def, entropicDynamicRiskFilter_eq_log_integral_exp one_pos, inv_one,
      one_mul]; congr 1
    have hcost (p : TailPath Bool 1 2 × Bool) :
        1 * totalTailCost (policyCostSeq c π le_rfl hT h₁) p = if p.2 then 2 else 0 := by
      have huniv : (Finset.univ : Finset (Set.Icc 1 2)) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [one_mul, totalTailCost_def, huniv, Finset.sum_pair (by decide),
        policyCostSeq_apply, policyCostSeq_apply, hc_val, hc_val]
      cases p.2 <;> norm_num
    simp_rw [hcost]
    rw [integral_snd_marginalTheta _ (fun θ : Bool ↦ Real.exp (if θ then 2 else 0)),
      marginalTheta_tailJointLaw, hpost₁]
    dsimp only [ξ₁]; rw [integral_bernoulliProb]; norm_num; ring
  have hv₂ (x₂ : Bool) :
      Real.exp (mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT false ξ₁
        ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ (snocHistory h₁ x₂)) =
        if x₂ then (1 + 3 * Real.exp 1) / 4 else (3 + Real.exp 1) / 4 := by
    rw [mdpPolicyValue_def, entropicDynamicRiskFilter_def,
      mkDynamicRiskFilter_terminal (Set.mem_Icc.mpr ⟨by decide, le_rfl⟩),
      marginalTheta_tailJointLaw, headCostFun_policyCostSeq]
    have hpost₂ : posteriorBelief K π hT false ξ₁ le_rfl (snocHistory h₁ x₂) =
        bayesUpdate K false () x₂ ξ₁ := by
      have hp := posteriorBelief_snocHistory (K := K) (π := π) (hT := hT)
        (x₁ := false) (ξ₁ := ξ₁) le_rfl (by decide : 1 < 2) (hpos₂ x₂)
      rwa [hpost₁, hcur₁, hπ₁] at hp
    rw [hpost₂, entropicRiskMap_apply, entropicRisk_apply, inv_one, one_mul,
      Real.exp_log (pos_integral_of_pos (bayesUpdate K false () x₂ ξ₁) fun _ ↦ Real.exp_pos _),
      integral_fintype .of_finite, Fintype.sum_bool]
    simp_rw [smul_eq_mul, one_mul, hc_val]
    have hbu_f := bayesUpdate_real_apply_of_ne_zero (hden x₂) {false}
    have hbu_t := bayesUpdate_real_apply_of_ne_zero (hden x₂) {true}
    have hset_b (b : Bool) :
        ∫ θ in ({b} : Set Bool), (K θ false ()).toMeasure.real {x₂} ∂(ξ₁ : Measure Bool) =
          (1 / 2) * (K b false () : Measure Bool).real {x₂} := by
      rw [setIntegral_congr_fun (.of_discrete)
        (g := fun _ ↦ (K b false () : Measure Bool).real {x₂})
        fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ], setIntegral_const, smul_eq_mul]
      dsimp only [ξ₁]
      cases b
      · rw [(bernoulliProb_singleton_false hp_half).2]; norm_num
      · rw [(bernoulliProb_singleton_true hp_half).2]
    have hden_val : ∫ θ, (K θ false ()).toMeasure.real {x₂} ∂(ξ₁ : Measure Bool) = 1 / 2 := by
      dsimp only [ξ₁, K]; rw [integral_bernoulliProb, clinicalTrialsKernel_apply,
        clinicalTrialsKernel_apply]
      cases x₂
      · rw [(bernoulliProb_singleton_false (hΨ false ())).2,
          (bernoulliProb_singleton_false (hΨ true ())).2]; norm_num [Ψ]
      · rw [(bernoulliProb_singleton_true (hΨ false ())).2,
          (bernoulliProb_singleton_true (hΨ true ())).2]; norm_num [Ψ]
    change (bayesUpdate K false () x₂ ξ₁).toMeasure.real {true} * Real.exp (if true then 1 else 0) +
      (bayesUpdate K false () x₂ ξ₁).toMeasure.real {false} * Real.exp (if false then 1 else 0) = _
    rw [hbu_t, hbu_f, hset_b true, hset_b false, hden_val]
    dsimp only [K]; rw [clinicalTrialsKernel_apply, clinicalTrialsKernel_apply]
    cases x₂
    · rw [(bernoulliProb_singleton_false (hΨ true ())).2,
        (bernoulliProb_singleton_false (hΨ false ())).2]; norm_num [Ψ]; ring
    · rw [(bernoulliProb_singleton_true (hΨ true ())).2,
        (bernoulliProb_singleton_true (hΨ false ())).2]; norm_num [Ψ]; ring
  have hrhs : entropicRiskMap Bool 1
      (fun θ ↦ c ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (currentState le_rfl h₁)
          (π ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁) θ +
        entropicRiskMap Bool 1
          (fun x' ↦ mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT false ξ₁
            ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ (snocHistory h₁ x'))
          (nextStepLawTheta K π (by decide) θ h₁))
      (posteriorBelief K π hT false ξ₁ hT h₁) =
      Real.log ((5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16) := by
    rw [hpost₁, entropicRiskMap_apply, entropicRisk_apply, inv_one, one_mul]
    dsimp only [ξ₁]; rw [integral_bernoulliProb]; congr 1
    have hstep (θ : Bool) :
        Real.exp (1 * (c ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ (currentState le_rfl h₁)
            (π ⟨1, Set.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ h₁) θ +
          entropicRiskMap Bool 1
            (fun x' ↦ mdpPolicyValue (entropicDynamicRiskFilter Bool Bool 1 2) K c π hT false ξ₁
              ⟨2, Set.mem_Icc.mpr ⟨by decide, le_rfl⟩⟩ (snocHistory h₁ x'))
            (nextStepLawTheta K π (by decide) θ h₁))) =
          Real.exp (if θ then 1 else 0) *
            ((1 - Ψ θ ()) * ((3 + Real.exp 1) / 4) +
              Ψ θ () * ((1 + 3 * Real.exp 1) / 4)) := by
      rw [one_mul, Real.exp_add, hc_val, nextStepLawTheta_clinicalTrialsKernel Ψ hΨ π le_rfl
        (by decide), entropicRiskMap_apply, entropicRisk_apply, inv_one, one_mul,
        Real.exp_log (pos_integral_of_pos _ fun _ ↦ Real.exp_pos _), integral_bernoulliProb]
      simp_rw [one_mul, hv₂]; rfl
    rw [hstep false, hstep true]
    have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    dsimp only [Ψ]; norm_num; linear_combination (5 / 16) * he2
  have hlt : Real.log ((5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16) <
      Real.log ((1 + Real.exp 2) / 2) := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
    have he_sq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
    refine Real.log_lt_log (by positivity) ?_
    have hdiff : (1 + Real.exp 2) / 2 - (5 + 6 * Real.exp 1 + 5 * Real.exp 2) / 16 =
        3 * (Real.exp 1 - 1) ^ 2 / 16 := by linear_combination -(3 / 16) * he_sq
    have hpos_sq : 0 < 3 * (Real.exp 1 - 1) ^ 2 / 16 := by
      have : 0 < Real.exp 1 - 1 := sub_pos.mpr he1
      positivity
    linarith
  refine ⟨hc_val, ⟨hpos₁, hpos₂⟩, hlhs, hrhs, hlt, fun hrec ↦ ?_⟩
  have heq := (isRecursiveWithOperators_iff.mp hrec).2.2.2.2 π le_rfl (by decide : 1 < 2) h₁ hpos₁
  rw [hlhs, hrhs] at heq; exact hlt.ne' heq

/-- No marginal and transition operators `(ρHat, σ)` whatsoever make
`entropicDynamicRiskFilter Bool Bool 1 2` satisfy `IsRecursiveDynamicFilter` on the two-stage
clinical-trials instance with parameter-dependent dose-mismatch running costs. -/
theorem not_isRecursiveDynamicFilter_entropicDynamicRiskFilter_clinicalTrials :
    let Ψ : Bool → Unit → ℝ := fun θ _ ↦ if θ then 3 / 4 else 1 / 4
    let hΨ : ∀ θ u, Ψ θ u ∈ Set.Icc 0 1 := fun θ _ ↦ by
      cases θ <;> exact Set.mem_Icc.mpr ⟨by norm_num [Ψ], by norm_num [Ψ]⟩
    let K : TransitionLaw Bool Unit Bool := clinicalTrialsKernel Ψ hΨ
    let c : Set.Icc 1 2 → Bool → Unit → Bool → ℝ :=
      clinicalDoseCost (fun () ↦ 0) (fun θ ↦ if θ then 1 else 0)
    let ξ₁ : ProbabilityMeasure Bool :=
      bernoulliProb (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    ¬ IsRecursiveDynamicFilter (entropicDynamicRiskFilter Bool Bool 1 2)
        K c (by decide) false ξ₁ := by
  intro Ψ hΨ K c ξ₁ hrec_dyn
  obtain ⟨ρHat, σ, hrec⟩ := isRecursiveDynamicFilter_iff.mp hrec_dyn
  obtain ⟨hρHat, hσ, hfilter_eq, _, _⟩ := isRecursiveWithOperators_iff.mp hrec
  have hHat_eq : ρHat = fun _ ↦ entropicRiskMap Bool 1 := by
    ext i f μ
    have hi := marginalRiskMap_mkDynamicRiskFilter (fun k ↦ (hρHat k).1)
      (fun j θ ↦ (hσ j θ).1) i
    rw [← hfilter_eq, marginalRiskMap_entropicDynamicRiskFilter] at hi
    exact congrFun (congrFun hi.symm f) μ
  have hσ_eq : σ = fun _ _ ↦ entropicRiskMap Bool 1 := by
    ext ⟨j, hj⟩ θ f ν
    obtain ⟨hj₁, hj₂⟩ := Set.mem_Ico.mp hj
    have htr := transitionRiskMap_mkDynamicRiskFilter
      (fun k ↦ ⟨(hρHat k).1, (hρHat k).2.2.1, (hρHat k).2.2.2⟩)
      hj₁ hj₂ (fun k θ' _ ↦ (hσ k θ').1) θ
    rw [← hfilter_eq, transitionRiskMap_entropicDynamicRiskFilter one_pos hj₁ hj₂ θ] at htr
    exact congrFun (congrFun htr.symm f) ν
  rw [hHat_eq, hσ_eq] at hrec
  exact not_isRecursive_entropicDynamicRiskFilter_clinicalTrials.2.2.2.2.2 hrec

end EntropicClinicalCounterexample

end Papers.arxiv_2206_09235
