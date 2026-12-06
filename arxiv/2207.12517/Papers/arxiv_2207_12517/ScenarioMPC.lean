module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Micheli and John Lygeros,
   "Scenario-based Stochastic MPC for systems with uncertain dynamics",
   arXiv:2207.12517 (v1), https://arxiv.org/abs/2207.12517. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.ScenarioOptimization.CampiGaratti
public import Papers.arxiv_2207_12517.ChanceFormulation
public import Papers.arxiv_2207_12517.SlackBenchmark

import Mathlib.Analysis.Convex.Continuous

/-!
# Finite-Sample Scenario MPC Guarantees, Sample Complexity, and Benchmark Verification

This module proves the finite-sample probabilistic feasibility guarantees, epigraph scenario
guarantees, epistemic–stochastic risk-splitting trade-offs, sequential historical-sampling
guarantees, explicit sample-complexity bounds, sub-diagonal linear-horizon-growth policy bounds,
soft-constrained slack scenario guarantees, exact sample-count thresholds, and unconditional
numerical benchmark guarantees for Sections III–V of Francesco Micheli and John Lygeros,
*Scenario-based Stochastic MPC for systems with uncertain dynamics* (`arXiv:2207.12517v1`).

1. **Known-dynamics scenario MPC guarantees**:
   finite-sample Campi–Garatti feasibility guarantees for deterministic convex policy objectives
   `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge` and trajectory-convex
   constraints
   `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge_of_convexOn`, together with
   the
   $(d + 1)$-dimensional epigraph guarantee
   `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_epigraph_prob_ge`
   providing simultaneous worst-case cost and chance-constraint satisfaction for sample-dependent
   convex trajectory costs (including $d = 0$).
2. **Uncertain-dynamics nested scenario MPC guarantees and risk splitting**:
   finite-sample nested epistemic–stochastic chance-constraint guarantees under $P_\vartheta \otimes
   \kappa$ (`Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge`), closed-loop
   causal
   state-affine feedback guarantees under trajectory convexity
   `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge_of_convexOn`, the $(d +
   1)$-dimensional
   nested epigraph guarantee
   `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_epigraph_nested_prob_ge`, and
   simultaneous epistemic–stochastic risk splitting across all pairs $(\varepsilon_1,
   \varepsilon_2) \in [0, 1]^2$ with $\bar{\varepsilon} \le \varepsilon_1 \varepsilon_2$
   (`Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_risk_splitting_prob_ge`).
3. **Sequential historical sampling, explicit sample complexity, and sub-diagonal policies**:
   end-to-end guarantee for sequential parameter and historical-trajectory residual sampling
   `Papers.arxiv_2207_12517.algo1SequentialSample_nested_prob_ge`, explicit Chernoff-type
   sample-complexity
   sufficiency
   `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_of_nestedSampleComplexityBound_le`, and
   the
   linear-horizon-growth sub-diagonal disturbance-feedback policy guarantee
   `Papers.arxiv_2207_12517.subdiagScenarioMPC_nested_prob_ge` at reduced support dimension
   $m T + m n (T - 1)$.
4. **Soft-constrained slack scenario MPC and concrete benchmark verification**:
   unconditional soft-constrained slack scenario guarantees
   `Papers.arxiv_2207_12517.slackKnownScenarioMPC_prob_ge`,
   `Papers.arxiv_2207_12517.slackUncertainScenarioMPC_nested_prob_ge`,
   and `Papers.arxiv_2207_12517.slackAlgo1SequentialSample_nested_prob_ge`, exact `IsLeast`
   sample-count
   characterizations `Papers.arxiv_2207_12517.isLeast_benchmark_known_sample_523` and
   `Papers.arxiv_2207_12517.isLeast_benchmark_ud_sample_1776`, and unconditional end-to-end
   probabilistic
   guarantees for Ground-Truth Scenario MPC (`Papers.arxiv_2207_12517.benchmarkGTSMPC_prob_ge`),
   Least-Squares
   Scenario MPC (`Papers.arxiv_2207_12517.benchmarkLSSMPC_prob_ge`,
   `Papers.arxiv_2207_12517.benchmarkLSSMPC_canonicalExcitation_prob_ge`), and bootstrap-based
   Uncertain-Dynamics
   Scenario MPC (`Papers.arxiv_2207_12517.benchmarkUDSMPC_prob_ge`).

## Main declarations

- `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge`,
  `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge_of_convexOn`,
  `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_epigraph_prob_ge`.
- `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge_of_convexOn`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_epigraph_nested_prob_ge`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_risk_splitting_prob_ge`.
- `Papers.arxiv_2207_12517.algo1SequentialSample_nested_prob_ge`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_of_nestedSampleComplexityBound_le`,
  `Papers.arxiv_2207_12517.subdiagScenarioMPC_nested_prob_ge`.
- `Papers.arxiv_2207_12517.slackKnownScenarioMPC_prob_ge`,
  `Papers.arxiv_2207_12517.slackUncertainScenarioMPC_nested_prob_ge`,
  `Papers.arxiv_2207_12517.slackAlgo1SequentialSample_nested_prob_ge`,
  `Papers.arxiv_2207_12517.isLeast_benchmark_known_sample_523`,
  `Papers.arxiv_2207_12517.isLeast_benchmark_ud_sample_1776`,
  `Papers.arxiv_2207_12517.bootstrapExpectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.benchmarkGTSMPC_prob_ge`,
  `Papers.arxiv_2207_12517.benchmarkLSSMPC_prob_ge`,
  `Papers.arxiv_2207_12517.benchmarkLSSMPC_canonicalExcitation_prob_ge`,
  `Papers.arxiv_2207_12517.benchmarkUDSMPC_prob_ge`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section III, and epigraph cost remark:
  `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge`,
  `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge_of_convexOn`,
  `Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_epigraph_prob_ge`.
- Section IV-A, and epistemic–stochastic risk-splitting
  remark:
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge_of_convexOn`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_epigraph_nested_prob_ge`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_risk_splitting_prob_ge`.
- Section IV-B and Section IV-C (`Computational complexity`, $\tilde{N}$ and
  sub-diagonal $\Lambda$ restriction):
  `Papers.arxiv_2207_12517.algo1SequentialSample_nested_prob_ge`,
  `Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_of_nestedSampleComplexityBound_le`,
  `Papers.arxiv_2207_12517.subdiagScenarioMPC_nested_prob_ge`.
- Section V,
  slack penalty reformulation ($d = 26$, $\rho = 10^5$, $N = 523$, $N = 1776$), and `GT-SMPC`,
  `LS-SMPC`, `UD-SMPC`:
  `Papers.arxiv_2207_12517.slackKnownScenarioMPC_prob_ge`,
  `Papers.arxiv_2207_12517.slackUncertainScenarioMPC_nested_prob_ge`,
  `Papers.arxiv_2207_12517.slackAlgo1SequentialSample_nested_prob_ge`,
  `Papers.arxiv_2207_12517.isLeast_benchmark_known_sample_523`,
  `Papers.arxiv_2207_12517.isLeast_benchmark_ud_sample_1776`,
  `Papers.arxiv_2207_12517.bootstrapExpectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.bootstrapExpectedQuadraticPolicyCost_def`,
  `Papers.arxiv_2207_12517.benchmarkGTSMPC_prob_ge`,
  `Papers.arxiv_2207_12517.benchmarkLSSMPC_prob_ge`,
  `Papers.arxiv_2207_12517.benchmarkLSSMPC_canonicalExcitation_prob_ge`,
  `Papers.arxiv_2207_12517.benchmarkUDSMPC_prob_ge`.

## Formalization Notes

In `arXiv:2207.12517v1`, `\label{Thm:Scenario_MPC_Basic}` and `\label{Thm:Scenario_MPC_nested}`
refer to the sampled Scenario Programs `\label{eq:SP_AB_given}` and `\label{eq:SP_eta_theta}`
written with empirical sample-average objectives $\frac{1}{N} \sum_{i=1}^N \tilde{J}$, whereas the
cited Campi–Garatti $d$-dimensional binomial tail bound applies to a deterministic convex policy
objective $J_0(\pi)$ (such as the expected cost $\mathbb{E}[\tilde{J}]$ of the target FHOC
formulations `\label{eq:MPC_problem_Matrix_form_known_theta}` and
`\label{eq:MPC_problem_Matrix_form_short}`) and can be exceeded under a disturbance-dependent
sample-average objective (`Papers.arxiv_2207_12517.counterexample_theorem1_sampleAverage` and
`Papers.arxiv_2207_12517.counterexample_theorem2_sampleAverage` in
`Papers.arxiv_2207_12517.ChanceFormulation`). Both repaired formulations—deterministic convex
policy objectives $J_0$ at dimension $d$ and sample-dependent convex trajectory costs $J$ via the
$(d + 1)$-dimensional epigraph program—are formalized and proved below.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open Matrix MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators ENNReal Finset Topology

/-! ### Automatic continuity and measurability of convex functions on finite-dimensional spaces -/

section AutomaticConvexRegularity

private lemma continuous_of_convexOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Continuous φ :=
  hφ.locallyLipschitz.continuous

private lemma measurable_of_convexOn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    Measurable φ :=
  (continuous_of_convexOn_univ hφ).measurable

private lemma zero_sample_prob_ge_of_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {ε β : ℝ} (hd : 1 ≤ d)
    (hTail : ChanceConstrained.scenarioBinomialTail 0 d ε ≤ β)
    (μ : Measure Ω) (S : Set Ω) :
    1 - β ≤ μ.real S := by
  have hd_pos : 0 < d := lt_of_lt_of_le Nat.zero_lt_one hd
  have h1 : 1 ≤ β := by
    rwa [ChanceConstrained.scenarioBinomialTail_eq_one_of_lt hd_pos ε] at hTail
  exact (sub_nonpos.mpr h1).trans measureReal_nonneg

private lemma measurable_tildef_known {Θ : Type*} {n m T : ℕ}
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (π : DisturbanceAffinePolicy m n T) :
    Measurable fun η : Fin T → Fin n → ℝ ↦ tildef f A B x_τ π θbar η := by
  have hctrl : Continuous fun η : Fin T → Fin n → ℝ ↦ π.evalControl η := by
    have heq : (fun η : Fin T → Fin n → ℝ ↦ π.evalControl η) =
        fun η ↦ π.gamma + π.evalGain η :=
      funext fun η ↦ DisturbanceAffinePolicy.evalControl_def π η
    rw [heq]
    exact continuous_const.add (LinearMap.continuous_of_finiteDimensional π.evalGain)
  have hstate :
      Continuous fun η : Fin T → Fin n → ℝ ↦ policyStateTraj (A θbar) (B θbar) x_τ π η := by
    have heq : (fun η : Fin T → Fin n → ℝ ↦ policyStateTraj (A θbar) (B θbar) x_τ π η) =
        fun η ↦ predF (A θbar) T x_τ + predG (A θbar) (B θbar) T π.gamma +
          (predH (A θbar) T η + predG (A θbar) (B θbar) T (π.evalGain η)) :=
      funext fun η ↦ policyStateTraj_def (A θbar) (B θbar) x_τ π η
    rw [heq]
    exact continuous_const.add ((LinearMap.continuous_of_finiteDimensional (predH (A θbar) T)).add
      ((LinearMap.continuous_of_finiteDimensional (predG (A θbar) (B θbar) T)).comp
        (LinearMap.continuous_of_finiteDimensional π.evalGain)))
  have htildef : Continuous fun η : Fin T → Fin n → ℝ ↦ tildef f A B x_τ π θbar η := by
    have heq : (fun η : Fin T → Fin n → ℝ ↦ tildef f A B x_τ π θbar η) =
        fun η ↦ f (policyStateTraj (A θbar) (B θbar) x_τ π η, π.evalControl η) :=
      funext fun η ↦ tildef_apply f A B x_τ π θbar η
    rw [heq]
    exact (continuous_of_convexOn_univ hf).comp (hstate.prodMk hctrl)
  exact htildef.measurable

private lemma measurable_tildeJ_known {Θ : Type*} {n m T : ℕ}
    {J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (π : DisturbanceAffinePolicy m n T) :
    Measurable fun η : Fin T → Fin n → ℝ ↦ tildeJ J A B x_τ π θbar η := by
  have heq : (fun η : Fin T → Fin n → ℝ ↦ tildeJ J A B x_τ π θbar η) =
      fun η ↦ tildef J A B x_τ π θbar η := by
    ext η; rw [tildeJ_apply, tildef_apply]
  rw [heq]
  exact measurable_tildef_known hJ A B x_τ θbar π

private lemma measurable_tildeJ_uncertain {Θ : Type*} [MeasurableSpace Θ] {n m T : ℕ}
    {J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    (x_τ : Fin n → ℝ) (π : DisturbanceAffinePolicy m n T) :
    Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildeJ J A B x_τ π ω.1 ω.2 := by
  have heq : (fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildeJ J A B x_τ π ω.1 ω.2) =
      fun ω ↦ tildef J A B x_τ π ω.1 ω.2 := by
    ext ω; rw [tildeJ_apply, tildef_apply]
  rw [heq]
  exact measurable_tildef (measurable_of_convexOn_univ hJ) hA hB x_τ π

private lemma univ_inter_iInter_eq_knownScenarioFeasibleSet {Θ : Type*} {n m T M : ℕ}
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin M → Fin T → Fin n → ℝ) :
    (Set.univ : Set (DisturbanceAffinePolicy m n T)) ∩
        (⋂ i : Fin M, {π | tildef f A B x_τ π θbar (ηs i) ≤ 0}) =
      knownScenarioFeasibleSet f A B x_τ θbar ηs := by
  ext π; simp [mem_knownScenarioFeasibleSet_iff]

private lemma univ_inter_iInter_eq_uncertainScenarioFeasibleSet {Θ : Type*} {n m T M : ℕ}
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)) :
    (Set.univ : Set (DisturbanceAffinePolicy m n T)) ∩
        (⋂ i : Fin M, {π | tildef f A B x_τ π (ωs i).1 (ωs i).2 ≤ 0}) =
      uncertainScenarioFeasibleSet f A B x_τ ωs := by
  ext π; simp [mem_uncertainScenarioFeasibleSet_iff]

private lemma univ_prod_inter_iInter_eq_epigraphScenarioFeasibleSet {Θ : Type*} {n m T M : ℕ}
    (J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)) :
    ((Set.univ : Set (DisturbanceAffinePolicy m n T)) ×ˢ (Set.univ : Set ℝ)) ∩
        (⋂ i : Fin M, {p : DisturbanceAffinePolicy m n T × ℝ |
          max (tildeJ J A B x_τ p.1 (ωs i).1 (ωs i).2 - p.2)
            (tildef f A B x_τ p.1 (ωs i).1 (ωs i).2) ≤ 0}) =
      epigraphScenarioFeasibleSet J f A B x_τ ωs := by
  ext p; simp [mem_epigraphScenarioFeasibleSet_iff, max_le_iff]

end AutomaticConvexRegularity

/-! ### 1. Known-dynamics Scenario MPC feasibility and epigraph guarantees -/

section KnownDynamicsScenarioMPC
variable {Θ : Type*} {m n T N : ℕ}

/-- Finite-sample feasibility guarantee for known-dynamics Scenario MPC: when the policy-space
dimension $d = m T + m n \frac{(T - 1) T}{2}$ satisfies $1 \le d$, $J_0$ is a deterministic convex
policy objective on `DisturbanceAffinePolicy m n T`, $\pi \mapsto \tilde{f}(\pi, \bar{\vartheta},
\boldsymbol{\eta})$ is convex for each disturbance sequence $\boldsymbol{\eta}$ and measurable in
$\boldsymbol{\eta}$ for each $\pi$, every nonempty multisample Scenario Program admits a unique
minimizer of $J_0$, $\varepsilon_1 \in [0, 1]$, and `scenarioBinomialTail N d ε₁ ≤ β`, the unique
$N$-scenario optimizer satisfies `IsKnownDynamicsCCFeasible` with $P_{\boldsymbol{\eta}}^N$-
probability at least $1 - \beta$. -/
theorem knownDynamicsScenarioMPC_feasible_prob_ge
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ}
    {P_η : Measure (Fin T → Fin n → ℝ)} [IsProbabilityMeasure P_η]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hf_conv : ∀ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θbar η)
    (hf_meas : ∀ π, Measurable fun η ↦ tildef f A B x_τ π θbar η)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ηs : Fin M → Fin T → Fin n → ℝ,
      ∃! π, π ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ∧
        IsMinOn J₀ (knownScenarioFeasibleSet f A B x_τ θbar ηs) π)
    {ε₁ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) ε₁ ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_η).real {ηs : Fin N → Fin T → Fin n → ℝ |
      ∃ πstar, πstar ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ∧
        IsMinOn J₀ (knownScenarioFeasibleSet f A B x_τ θbar ηs) πstar ∧
        IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ πstar} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le hd hTail _ _
  · let d := m * T + m * n * ((T - 1) * T / 2)
    have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
    let zstar : (Fin N → Fin T → Fin n → ℝ) → DisturbanceAffinePolicy m n T :=
      fun ηs ↦ (hSP hN1 ηs).choose
    have hz_spec : ∀ ηs : Fin N → Fin T → Fin n → ℝ,
        (zstar ηs ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ∧
          IsMinOn J₀ (knownScenarioFeasibleSet f A B x_τ θbar ηs) (zstar ηs)) ∧
        ∀ π, π ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ∧
          IsMinOn J₀ (knownScenarioFeasibleSet f A B x_τ θbar ηs) π → π = zstar ηs :=
      fun ηs ↦ (hSP hN1 ηs).choose_spec
    have hfeas_eq : ∀ {M : ℕ} (ηs : Fin M → Fin T → Fin n → ℝ),
        (Set.univ : Set (DisturbanceAffinePolicy m n T)) ∩
          (⋂ i : Fin M, {π | tildef f A B x_τ π θbar (ηs i) ≤ 0}) =
        knownScenarioFeasibleSet f A B x_τ θbar ηs :=
      univ_inter_iInter_eq_knownScenarioFeasibleSet f A B x_τ θbar
    have hcg := ChanceConstrained.measureReal_satisfied_ge_of_scenarioBinomialTail_le P_η hd
      (finrank_disturbanceAffinePolicy m n T) isClosed_univ convex_univ
      (continuous_of_convexOn_univ hJ₀) hJ₀
      (fun η ↦ continuous_of_convexOn_univ (hf_conv η)) hf_conv hf_meas
      (zstar := zstar)
      (fun ηs ↦ (hfeas_eq ηs).symm ▸ (hz_spec ηs).1.1)
      (fun ηs ↦ (hfeas_eq ηs).symm ▸ (hz_spec ηs).1.2)
      (fun ηs π hmem hmin ↦ (hz_spec ηs).2 π ⟨hfeas_eq ηs ▸ hmem, hfeas_eq ηs ▸ hmin⟩)
      (fun ηs' ↦ by simpa only [hfeas_eq ηs'] using hSP (Nat.le_add_left 1 d) ηs')
      hε₁0 hε₁1 hTail
    refine hcg.trans (measureReal_mono fun ηs hηs ↦ ?_)
    exact ⟨zstar ηs, (hz_spec ηs).1.1, (hz_spec ηs).1.2, isKnownDynamicsCCFeasible_iff.mpr hηs⟩

/-- Trajectory-convex specialization of
`Papers.arxiv_2207_12517.knownDynamicsScenarioMPC_feasible_prob_ge`:
convexity of the state-input constraint $f$ on $(\mathbb{R}^n)^T \times (\mathbb{R}^m)^T$
automatically supplies both policy convexity and Borel measurability of $\tilde{f}$. -/
theorem knownDynamicsScenarioMPC_feasible_prob_ge_of_convexOn
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ}
    {P_η : Measure (Fin T → Fin n → ℝ)} [IsProbabilityMeasure P_η]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ηs : Fin M → Fin T → Fin n → ℝ,
      ∃! π, π ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ∧
        IsMinOn J₀ (knownScenarioFeasibleSet f A B x_τ θbar ηs) π)
    {ε₁ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) ε₁ ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_η).real {ηs : Fin N → Fin T → Fin n → ℝ |
      ∃ πstar, πstar ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ∧
        IsMinOn J₀ (knownScenarioFeasibleSet f A B x_τ θbar ηs) πstar ∧
        IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ πstar} :=
  knownDynamicsScenarioMPC_feasible_prob_ge hd hJ₀
    (fun η ↦ convexOn_tildef_of_convexOn hf A B x_τ θbar η)
    (measurable_tildef_known hf A B x_τ θbar) hSP hε₁0 hε₁1 hTail

/-- Epigraph scenario guarantee for known-dynamics Scenario MPC with a sample-dependent convex
trajectory cost $J$ and convex trajectory constraint $f$ (valid for all $m, n, T \in \mathbb{N}$,
including $d = 0$): whenever $\varepsilon_1 \in [0, 1]$ and
`scenarioBinomialTail N (d + 1) ε₁ ≤ β`, with $P_{\boldsymbol{\eta}}^N$-probability at least
$1 - \beta$ the unique epigraph minimizer $(\pi^*, t^*)$ satisfies both the joint worst-case cost
and state-input constraint bound $P_{\boldsymbol{\eta}}(\tilde{J}(\pi^*, \bar{\vartheta},
\boldsymbol{\eta}) \le t^* \land \tilde{f}(\pi^*, \bar{\vartheta}, \boldsymbol{\eta}) \le 0) \ge
1 - \varepsilon_1$ and `IsKnownDynamicsCCFeasible`. -/
theorem knownDynamicsScenarioMPC_epigraph_prob_ge
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ}
    {P_η : Measure (Fin T → Fin n → ℝ)} [IsProbabilityMeasure P_η]
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ηs : Fin M → Fin T → Fin n → ℝ,
      ∃! p, p ∈ epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i)) ∧
        IsMinOn Prod.snd (epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i))) p)
    {ε₁ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2) + 1) ε₁ ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_η).real {ηs : Fin N → Fin T → Fin n → ℝ |
      ∃ πstar tstar,
        (πstar, tstar) ∈ epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i)) ∧
        IsMinOn Prod.snd
          (epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i))) (πstar, tstar) ∧
        1 - ε₁ ≤ P_η.real {η | tildeJ J A B x_τ πstar θbar η ≤ tstar ∧
          tildef f A B x_τ πstar θbar η ≤ 0} ∧
        IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ πstar} := by
  let d := m * T + m * n * ((T - 1) * T / 2)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le (Nat.le_add_left 1 d) hTail _ _
  · have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
    let pstar : (Fin N → Fin T → Fin n → ℝ) → DisturbanceAffinePolicy m n T × ℝ :=
      fun ηs ↦ (hSP hN1 ηs).choose
    have hp_spec : ∀ ηs : Fin N → Fin T → Fin n → ℝ,
        (pstar ηs ∈ epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i)) ∧
          IsMinOn Prod.snd
            (epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i))) (pstar ηs)) ∧
        ∀ p, p ∈ epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i)) ∧
          IsMinOn Prod.snd
            (epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i))) p → p = pstar ηs :=
      fun ηs ↦ (hSP hN1 ηs).choose_spec
    have hepi_eq : ∀ {M : ℕ} (ηs : Fin M → Fin T → Fin n → ℝ),
        ((Set.univ : Set (DisturbanceAffinePolicy m n T)) ×ˢ (Set.univ : Set ℝ)) ∩
          (⋂ i : Fin M, {p : DisturbanceAffinePolicy m n T × ℝ |
            max (tildeJ J A B x_τ p.1 θbar (ηs i) - p.2)
              (tildef f A B x_τ p.1 θbar (ηs i)) ≤ 0}) =
        epigraphScenarioFeasibleSet J f A B x_τ (fun i ↦ (θbar, ηs i)) :=
      fun ηs ↦ univ_prod_inter_iInter_eq_epigraphScenarioFeasibleSet J f A B x_τ
        (fun i ↦ (θbar, ηs i))
    have hJ_conv : ∀ η, ConvexOn ℝ Set.univ fun π ↦ tildeJ J A B x_τ π θbar η :=
      fun η ↦ convexOn_tildeJ_of_convexOn hJ A B x_τ θbar η
    have hf_conv : ∀ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θbar η :=
      fun η ↦ convexOn_tildef_of_convexOn hf A B x_τ θbar η
    have hcg := ChanceConstrained.measureReal_epigraph_satisfied_ge_of_scenarioBinomialTail_le P_η
      (finrank_disturbanceAffinePolicy m n T) isClosed_univ convex_univ
      (fun η ↦ continuous_of_convexOn_univ (hJ_conv η)) hJ_conv
      (measurable_tildeJ_known hJ A B x_τ θbar)
      (fun η ↦ continuous_of_convexOn_univ (hf_conv η)) hf_conv
      (measurable_tildef_known hf A B x_τ θbar)
      (zEpi := fun ηs ↦ (pstar ηs).1) (tEpi := fun ηs ↦ (pstar ηs).2)
      (fun ηs ↦ (hepi_eq ηs).symm ▸ (hp_spec ηs).1.1)
      (fun ηs ↦ (hepi_eq ηs).symm ▸ (hp_spec ηs).1.2)
      (fun ηs p hmem hmin ↦ (hp_spec ηs).2 p ⟨hepi_eq ηs ▸ hmem, hepi_eq ηs ▸ hmin⟩)
      (fun ηs' ↦ by simpa only [hepi_eq ηs'] using hSP (by omega : 1 ≤ d + 2) ηs')
      hε₁0 hε₁1 hTail
    refine hcg.trans (measureReal_mono fun ηs hηs ↦ ?_)
    have hfeas : IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ (pstar ηs).1 :=
      isKnownDynamicsCCFeasible_iff.mpr <| le_trans hηs <|
        measureReal_mono
          (s₁ := {η | tildeJ J A B x_τ (pstar ηs).1 θbar η ≤ (pstar ηs).2 ∧
            tildef f A B x_τ (pstar ηs).1 θbar η ≤ 0}) fun _ h ↦ h.2
    exact ⟨(pstar ηs).1, (pstar ηs).2, (hp_spec ηs).1.1, (hp_spec ηs).1.2, hηs, hfeas⟩

end KnownDynamicsScenarioMPC

/-! ### 2. Uncertain-dynamics nested Scenario MPC guarantees and risk splitting -/

section UncertainDynamicsScenarioMPC
variable {Θ : Type*} [MeasurableSpace Θ] {m n T N : ℕ}

private lemma uncertain_exists_measurable_joint_good
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2)) (hN_pos : 0 < N)
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hf_conv : ∀ θ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θ η)
    (hf_meas : ∀ π, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {εbar β : ℝ} (hε0 : 0 ≤ εbar) (hε1 : εbar ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) εbar ≤ β) :
    ∃ (JointGood : Set (Fin N → Θ × (Fin T → Fin n → ℝ))),
      MeasurableSet JointGood ∧
      1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real JointGood ∧
      ∀ ωs ∈ JointGood, ∃ πstar,
        πstar ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) πstar ∧
        IsJointDynamicsCCFeasible f A B x_τ P_θ κ εbar πstar := by
  let d := m * T + m * n * ((T - 1) * T / 2)
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
  let zstar : (Fin N → Θ × (Fin T → Fin n → ℝ)) → DisturbanceAffinePolicy m n T :=
    fun ωs ↦ (hSP hN1 ωs).choose
  have hz_spec : ∀ ωs : Fin N → Θ × (Fin T → Fin n → ℝ), _ := fun ωs ↦ (hSP hN1 ωs).choose_spec
  have hfeas_eq : ∀ {M : ℕ} (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)),
      (Set.univ : Set (DisturbanceAffinePolicy m n T)) ∩
        (⋂ i : Fin M, {π | tildef f A B x_τ π (ωs i).1 (ωs i).2 ≤ 0}) =
      uncertainScenarioFeasibleSet f A B x_τ ωs :=
    univ_inter_iInter_eq_uncertainScenarioFeasibleSet f A B x_τ
  have hf_cont : ∀ ω : Θ × (Fin T → Fin n → ℝ),
      Continuous fun π ↦ tildef f A B x_τ π ω.1 ω.2 :=
    fun ω ↦ continuous_of_convexOn_univ (hf_conv ω.1 ω.2)
  have hz_meas : Measurable zstar :=
    ChanceConstrained.measurable_scenarioOptimizer isClosed_univ convex_univ
      (continuous_of_convexOn_univ hJ₀) hJ₀ hf_cont (fun ω ↦ hf_conv ω.1 ω.2) hf_meas
      (fun ωs ↦ (hfeas_eq ωs).symm ▸ (hz_spec ωs).1.1)
      (fun ωs ↦ (hfeas_eq ωs).symm ▸ (hz_spec ωs).1.2)
      (fun ωs π hmem hmin ↦ (hz_spec ωs).2 π ⟨hfeas_eq ωs ▸ hmem, hfeas_eq ωs ▸ hmin⟩)
  let JointGood : Set (Fin N → Θ × (Fin T → Fin n → ℝ)) :=
    {ωs | 1 - εbar ≤ (P_θ ⊗ₘ κ).real {ω | tildef f A B x_τ (zstar ωs) ω.1 ω.2 ≤ 0}}
  refine ⟨JointGood, measurableSet_le measurable_const
      ((ChanceConstrained.measurable_satisfiedProb (P_θ ⊗ₘ κ) hf_cont hf_meas).comp hz_meas),
    ChanceConstrained.measureReal_satisfied_ge_of_scenarioBinomialTail_le (P_θ ⊗ₘ κ) hd
      (finrank_disturbanceAffinePolicy m n T) isClosed_univ convex_univ
      (continuous_of_convexOn_univ hJ₀) hJ₀ hf_cont (fun ω ↦ hf_conv ω.1 ω.2) hf_meas
      (zstar := zstar)
      (fun ωs ↦ (hfeas_eq ωs).symm ▸ (hz_spec ωs).1.1)
      (fun ωs ↦ (hfeas_eq ωs).symm ▸ (hz_spec ωs).1.2)
      (fun ωs π hmem hmin ↦ (hz_spec ωs).2 π ⟨hfeas_eq ωs ▸ hmem, hfeas_eq ωs ▸ hmin⟩)
      (fun ωs' ↦ by simpa only [hfeas_eq ωs'] using hSP (Nat.le_add_left 1 d) ωs')
      hε0 hε1 hTail,
    fun ωs hωs ↦ ⟨zstar ωs, (hz_spec ωs).1.1, (hz_spec ωs).1.2,
      isJointDynamicsCCFeasible_iff.mpr hωs⟩⟩

/-- Finite-sample nested chance-constraint guarantee for uncertain-dynamics Scenario MPC: when
$1 \le d = m T + m n \frac{(T - 1) T}{2}$, $J_0$ is convex on `DisturbanceAffinePolicy m n T`,
$\pi \mapsto \tilde{f}(\pi, \vartheta, \boldsymbol{\eta})$ is convex for each $(\vartheta,
\boldsymbol{\eta})$ and jointly measurable in $(\vartheta, \boldsymbol{\eta})$ for each $\pi$,
every nonempty multisample Scenario Program has a unique minimizer of $J_0$,
$\varepsilon_1, \varepsilon_2 \in [0, 1]$, and `scenarioBinomialTail N d (ε₁ * ε₂) ≤ β`, with
$(P_\vartheta \otimes \kappa)^N$-probability at least $1 - \beta$ the unique scenario optimizer
satisfies `IsNestedDynamicsCCFeasible`. -/
theorem uncertainDynamicsScenarioMPC_nested_prob_ge
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hf_conv : ∀ θ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θ η)
    (hf_meas : ∀ π, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar, πstar ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
          IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) πstar ∧
          IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ πstar} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le hd hTail _ _
  · obtain ⟨JointGood, _, hjoint, himp⟩ := uncertain_exists_measurable_joint_good hd hN_pos P_θ κ
      hJ₀ hf_conv hf_meas hSP (mul_nonneg hε₁0 hε₂0)
      ((mul_le_of_le_one_left hε₂0 hε₁1).trans hε₂1) hTail
    refine hjoint.trans (measureReal_mono fun ωs hωs ↦ ?_)
    obtain ⟨πstar, hmem, hmin, hjc⟩ := himp ωs hωs
    exact ⟨πstar, hmem, hmin, isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible
      ⟨hε₁0, hε₁1⟩ ⟨hε₂0, hε₂1⟩ (hf_meas πstar) hjc⟩

/-- Trajectory-convex and causal state-affine closed-loop specialization of
`Papers.arxiv_2207_12517.uncertainDynamicsScenarioMPC_nested_prob_ge`: when $f$ is convex on
$(\mathbb{R}^n)^T \times (\mathbb{R}^m)^T$ and $A, B$ are measurable on $\Theta$, with
$(P_\vartheta \otimes \kappa)^N$-probability at least $1 - \beta$ the unique scenario optimizer
$\pi^*$ satisfies both `IsNestedDynamicsCCFeasible` and the closed-loop causal state-affine
finite-horizon nested chance constraint via `disturbanceAffineEquivCausalStateAffine`. -/
theorem uncertainDynamicsScenarioMPC_nested_prob_ge_of_convexOn
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar, πstar ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
          IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) πstar ∧
          IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ πstar ∧
          1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η : Fin T → Fin n → ℝ |
            ∃ xPlus u, xPlus = horizonRolloutState (A θ) (B θ) x_τ u η ∧
              u = (disturbanceAffineEquivCausalStateAffine (A θ) (B θ) x_τ πstar).evalState xPlus ∧
              f (xPlus, u) ≤ 0}}} := by
  have hmain := uncertainDynamicsScenarioMPC_nested_prob_ge hd P_θ κ hJ₀
    (fun θ η ↦ convexOn_tildef_of_convexOn hf A B x_τ θ η)
    (measurable_tildef (measurable_of_convexOn_univ hf) hA hB x_τ)
    hSP hε₁0 hε₁1 hε₂0 hε₂1 hTail
  refine hmain.trans (measureReal_mono fun ωs ⟨πstar, hmem, hmin, hnest⟩ ↦ ?_)
  exact ⟨πstar, hmem, hmin, hnest,
    (isNestedDynamicsCCFeasible_iff_causalStateAffine f A B x_τ P_θ κ ε₁ ε₂ πstar).mp hnest⟩

/-- Nested epigraph scenario guarantee for uncertain-dynamics Scenario MPC with sample-dependent
convex trajectory cost $J$ and convex trajectory constraint $f$ (valid for all $m, n, T \in
\mathbb{N}$, including $d = 0$): whenever $\varepsilon_1, \varepsilon_2 \in [0, 1]$ and
`scenarioBinomialTail N (d + 1) (ε₁ * ε₂) ≤ β`, with $(P_\vartheta \otimes \kappa)^N$-probability
at least $1 - \beta$ the unique epigraph optimizer $(\pi^*, t^*)$ satisfies both the nested joint
cost-and-constraint guarantee and `IsNestedDynamicsCCFeasible`. -/
theorem uncertainDynamicsScenarioMPC_epigraph_nested_prob_ge
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! p, p ∈ epigraphScenarioFeasibleSet J f A B x_τ ωs ∧
        IsMinOn Prod.snd (epigraphScenarioFeasibleSet J f A B x_τ ωs) p)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2) + 1) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar tstar,
          (πstar, tstar) ∈ epigraphScenarioFeasibleSet J f A B x_τ ωs ∧
          IsMinOn Prod.snd (epigraphScenarioFeasibleSet J f A B x_τ ωs) (πstar, tstar) ∧
          1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η : Fin T → Fin n → ℝ |
            tildeJ J A B x_τ πstar θ η ≤ tstar ∧ tildef f A B x_τ πstar θ η ≤ 0}} ∧
          IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ πstar} := by
  let d := m * T + m * n * ((T - 1) * T / 2)
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le (Nat.le_add_left 1 d) hTail _ _
  · have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
    let pstar : (Fin N → Θ × (Fin T → Fin n → ℝ)) → DisturbanceAffinePolicy m n T × ℝ :=
      fun ωs ↦ (hSP hN1 ωs).choose
    have hp_spec : ∀ ωs : Fin N → Θ × (Fin T → Fin n → ℝ),
        (pstar ωs ∈ epigraphScenarioFeasibleSet J f A B x_τ ωs ∧
          IsMinOn Prod.snd (epigraphScenarioFeasibleSet J f A B x_τ ωs) (pstar ωs)) ∧
        ∀ p, p ∈ epigraphScenarioFeasibleSet J f A B x_τ ωs ∧
          IsMinOn Prod.snd (epigraphScenarioFeasibleSet J f A B x_τ ωs) p → p = pstar ωs :=
      fun ωs ↦ (hSP hN1 ωs).choose_spec
    have hepi_eq : ∀ {M : ℕ} (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)),
        ((Set.univ : Set (DisturbanceAffinePolicy m n T)) ×ˢ (Set.univ : Set ℝ)) ∩
          (⋂ i : Fin M, {p : DisturbanceAffinePolicy m n T × ℝ |
            max (tildeJ J A B x_τ p.1 (ωs i).1 (ωs i).2 - p.2)
              (tildef f A B x_τ p.1 (ωs i).1 (ωs i).2) ≤ 0}) =
        epigraphScenarioFeasibleSet J f A B x_τ ωs :=
      univ_prod_inter_iInter_eq_epigraphScenarioFeasibleSet J f A B x_τ
    have hJ_conv : ∀ ω : Θ × (Fin T → Fin n → ℝ),
        ConvexOn ℝ Set.univ fun π ↦ tildeJ J A B x_τ π ω.1 ω.2 :=
      fun ω ↦ convexOn_tildeJ_of_convexOn hJ A B x_τ ω.1 ω.2
    have hf_conv : ∀ ω : Θ × (Fin T → Fin n → ℝ),
        ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π ω.1 ω.2 :=
      fun ω ↦ convexOn_tildef_of_convexOn hf A B x_τ ω.1 ω.2
    have hcg :=
      ChanceConstrained.measureReal_epigraph_nested_satisfied_ge_of_scenarioBinomialTail_le P_θ κ
        (finrank_disturbanceAffinePolicy m n T) isClosed_univ convex_univ
        (fun ω ↦ continuous_of_convexOn_univ (hJ_conv ω)) hJ_conv
        (measurable_tildeJ_uncertain hJ hA hB x_τ)
        (fun ω ↦ continuous_of_convexOn_univ (hf_conv ω)) hf_conv
        (measurable_tildef (measurable_of_convexOn_univ hf) hA hB x_τ)
        (zEpi := fun ωs ↦ (pstar ωs).1) (tEpi := fun ωs ↦ (pstar ωs).2)
        (fun ωs ↦ (hepi_eq ωs).symm ▸ (hp_spec ωs).1.1)
        (fun ωs ↦ (hepi_eq ωs).symm ▸ (hp_spec ωs).1.2)
        (fun ωs p hmem hmin ↦ (hp_spec ωs).2 p ⟨hepi_eq ωs ▸ hmem, hepi_eq ωs ▸ hmin⟩)
        (fun ωs' ↦ by simpa only [hepi_eq ωs'] using hSP (by omega : 1 ≤ d + 2) ωs')
        hε₁0 hε₁1 hε₂0 hε₂1 hTail
    refine hcg.trans (measureReal_mono fun ωs hωs ↦ ?_)
    have hnest : IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ (pstar ωs).1 :=
      isNestedDynamicsCCFeasible_iff.mpr <| le_trans hωs <|
        measureReal_mono fun θ hθ ↦ le_trans hθ <|
          measureReal_mono
            (s₁ := {η | tildeJ J A B x_τ (pstar ωs).1 θ η ≤ (pstar ωs).2 ∧
              tildef f A B x_τ (pstar ωs).1 θ η ≤ 0}) fun _ h ↦ h.2
    exact ⟨(pstar ωs).1, (pstar ωs).2, (hp_spec ωs).1.1, (hp_spec ωs).1.2, hωs, hnest⟩

/-- Simultaneous epistemic–stochastic risk-splitting guarantee for uncertain-dynamics Scenario MPC:
for fixed scenario count $N$ and joint violation budget $\bar{\varepsilon} \in [0, 1]$ satisfying
`scenarioBinomialTail N d εbar ≤ β`, with $(P_\vartheta \otimes \kappa)^N$-probability at least
$1 - \beta$ the single scenario optimizer $\pi^*$ simultaneously satisfies
`IsNestedDynamicsCCFeasible` for every pair $(\varepsilon_1, \varepsilon_2) \in [0, 1] \times
[0, 1]$ with $\bar{\varepsilon} \le \varepsilon_1 \varepsilon_2$. -/
theorem uncertainDynamicsScenarioMPC_risk_splitting_prob_ge
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hf_conv : ∀ θ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θ η)
    (hf_meas : ∀ π, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {εbar β : ℝ} (hε0 : 0 ≤ εbar) (hε1 : εbar ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) εbar ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar, πstar ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
          IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) πstar ∧
          ∀ ε₁ ∈ Icc (0 : ℝ) 1, ∀ ε₂ ∈ Icc (0 : ℝ) 1, εbar ≤ ε₁ * ε₂ →
            IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ πstar} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le hd hTail _ _
  · obtain ⟨JointGood, _, hjoint, himp⟩ := uncertain_exists_measurable_joint_good hd hN_pos P_θ κ
      hJ₀ hf_conv hf_meas hSP hε0 hε1 hTail
    refine hjoint.trans (measureReal_mono fun ωs hωs ↦ ?_)
    obtain ⟨πstar, hmem, hmin, hjc⟩ := himp ωs hωs
    exact ⟨πstar, hmem, hmin,
      forall_isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible (hf_meas πstar) hjc⟩

end UncertainDynamicsScenarioMPC

/-! ### 3. Sequential historical sampling, sample complexity, and sub-diagonal policies -/

section SequentialSamplingAndComplexity
variable {Θ : Type*} [MeasurableSpace Θ] {m n T N : ℕ}

private lemma measurable_algo1SequentialSample {A : Θ → Matrix (Fin n) (Fin n) ℝ}
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (algo1SequentialSample (N := N) (T := T) A B) := by
  rw [algo1SequentialSample_def]
  exact Measurable.of_eval fun i ↦
    (measurable_algo1SingleSample hA hB).comp (measurable_pi_apply i)

/-- End-to-end probabilistic guarantee for sequential parameter and historical-trajectory residual
sampling (`algo1SequentialSample`): drawing $N$ independent parameter-trajectory pairs from
$P_\vartheta \times P_{\mathrm{hist}}$ and reconstructing state-transition residuals conditioned on
each sampled parameter produces a unique scenario optimizer satisfying `IsNestedDynamicsCCFeasible`
with respect to `historicalResidualKernel` with $(P_\vartheta \times P_{\mathrm{hist}})^N$-
probability at least $1 - \beta$. -/
theorem algo1SequentialSample_nested_prob_ge
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2)) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ.prod P_hist).real
      {samples : Fin N → Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) |
        ∃ πstar,
          πstar ∈ uncertainScenarioFeasibleSet f A B x_τ (algo1SequentialSample A B samples) ∧
          IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ (algo1SequentialSample A B samples))
            πstar ∧
          IsNestedDynamicsCCFeasible f A B x_τ P_θ (historicalResidualKernel hA hB P_hist)
            ε₁ ε₂ πstar} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le hd hTail _ _
  · have hf_meas : ∀ π, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2 :=
      measurable_tildef (measurable_of_convexOn_univ hf) hA hB x_τ
    obtain ⟨JointGood, hJointGood_meas, hjoint, himp⟩ :=
      uncertain_exists_measurable_joint_good (x_τ := x_τ) hd hN_pos P_θ
        (historicalResidualKernel hA hB P_hist) hJ₀
        (fun θ η ↦ convexOn_tildef_of_convexOn hf A B x_τ θ η) hf_meas hSP
        (mul_nonneg hε₁0 hε₂0) ((mul_le_of_le_one_left hε₂0 hε₁1).trans hε₂1) hTail
    have hΦ_meas : Measurable (algo1SequentialSample (N := N) (T := T) A B) :=
      measurable_algo1SequentialSample hA hB
    rw [← map_algo1SequentialSample_pi hA hB P_θ P_hist,
      map_measureReal_apply hΦ_meas hJointGood_meas] at hjoint
    refine hjoint.trans (measureReal_mono fun samples hs ↦ ?_)
    obtain ⟨πstar, hmem, hmin, hjc⟩ := himp _ hs
    exact ⟨πstar, hmem, hmin, isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible
      ⟨hε₁0, hε₁1⟩ ⟨hε₂0, hε₂1⟩ (hf_meas πstar) hjc⟩

/-- Explicit Chernoff-type sample-complexity corollary for uncertain-dynamics Scenario MPC: whenever
$\varepsilon_1, \varepsilon_2, \beta \in (0, 1]$ and the scenario count $N$ satisfies
`nestedSampleComplexityBound d ε₁ ε₂ β ≤ N` (where $d = m T + m n \frac{(T - 1) T}{2} \ge 1$), the
unique scenario optimizer satisfies `IsNestedDynamicsCCFeasible` with $(P_\vartheta \otimes
\kappa)^N$-probability at least $1 - \beta$. -/
theorem uncertainDynamicsScenarioMPC_of_nestedSampleComplexityBound_le
    (hd : 1 ≤ m * T + m * n * ((T - 1) * T / 2))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hf_conv : ∀ θ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θ η)
    (hf_meas : ∀ π, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hN : nestedSampleComplexityBound (m * T + m * n * ((T - 1) * T / 2)) ε₁ ε₂ β ≤ (N : ℝ)) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar, πstar ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ∧
          IsMinOn J₀ (uncertainScenarioFeasibleSet f A B x_τ ωs) πstar ∧
          IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ πstar} :=
  uncertainDynamicsScenarioMPC_nested_prob_ge hd P_θ κ hJ₀ hf_conv hf_meas hSP
    hε₁0.le hε₁1 hε₂0.le hε₂1
    (scenarioBinomialTail_le_of_nestedSampleComplexityBound_le hε₁0 hε₁1 hε₂0 hε₂1 hβ0 hβ1 hN)

/-- Sub-diagonal disturbance-feedback policy guarantee with linear horizon dimension growth:
restricting the Scenario Program to `subdiagPolicySubmodule m n T` reduces the active support
dimension to $d_{\mathrm{sub}} = m T + m n (T - 1)$, guaranteeing `IsNestedDynamicsCCFeasible` with
$(P_\vartheta \otimes \kappa)^N$-probability at least $1 - \beta$ whenever
$1 \le m T + m n (T - 1)$ and `scenarioBinomialTail N (m * T + m * n * (T - 1)) (ε₁ * ε₂) ≤ β`. -/
theorem subdiagScenarioMPC_nested_prob_ge
    (hd : 1 ≤ m * T + m * n * (T - 1))
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ} (hJ₀ : ConvexOn ℝ Set.univ J₀)
    (hf_conv : ∀ θ η, ConvexOn ℝ Set.univ fun π ↦ tildef f A B x_τ π θ η)
    (hf_meas : ∀ π, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hSP : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
      ∃! π, π ∈ (subdiagPolicySubmodule m n T : Set (DisturbanceAffinePolicy m n T)) ∩
          uncertainScenarioFeasibleSet f A B x_τ ωs ∧
        IsMinOn J₀ ((subdiagPolicySubmodule m n T : Set (DisturbanceAffinePolicy m n T)) ∩
          uncertainScenarioFeasibleSet f A B x_τ ωs) π)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * (T - 1)) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar,
          πstar ∈ (subdiagPolicySubmodule m n T : Set (DisturbanceAffinePolicy m n T)) ∩
            uncertainScenarioFeasibleSet f A B x_τ ωs ∧
          IsMinOn J₀ ((subdiagPolicySubmodule m n T : Set (DisturbanceAffinePolicy m n T)) ∩
            uncertainScenarioFeasibleSet f A B x_τ ωs) πstar ∧
          IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ πstar} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact zero_sample_prob_ge_of_tail_le hd hTail _ _
  · let S := subdiagPolicySubmodule m n T
    let d_sub := m * T + m * n * (T - 1)
    have hN1 : 1 ≤ N := Nat.succ_le_of_lt hN_pos
    let Jsub : S → ℝ := fun q ↦ J₀ q.1
    let gsub : S → Θ × (Fin T → Fin n → ℝ) → ℝ := fun q ω ↦ tildef f A B x_τ q.1 ω.1 ω.2
    have hJsub_conv : ConvexOn ℝ Set.univ Jsub := hJ₀.comp_linearMap S.subtype
    have hgsub_conv : ∀ ω, ConvexOn ℝ Set.univ (fun q : S ↦ gsub q ω) :=
      fun ω ↦ (hf_conv ω.1 ω.2).comp_linearMap S.subtype
    have hmem_iff : ∀ {M : ℕ} (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)) (r : S),
        (r ∈ (Set.univ : Set S) ∩ ⋂ i : Fin M, {q : S | gsub q (ωs i) ≤ 0}) ↔
          r.1 ∈ (S : Set (DisturbanceAffinePolicy m n T)) ∩
            uncertainScenarioFeasibleSet f A B x_τ ωs := by
      intro M ωs r
      simp [gsub, mem_uncertainScenarioFeasibleSet_iff]
    have hsub_min_iff : ∀ {M : ℕ} (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)) (q : S),
        (q ∈ (Set.univ : Set S) ∩ ⋂ i : Fin M, {q : S | gsub q (ωs i) ≤ 0}) ∧
          IsMinOn Jsub ((Set.univ : Set S) ∩ ⋂ i : Fin M, {q : S | gsub q (ωs i) ≤ 0}) q ↔
        q.1 ∈ (S : Set (DisturbanceAffinePolicy m n T)) ∩
            uncertainScenarioFeasibleSet f A B x_τ ωs ∧
          IsMinOn J₀ ((S : Set (DisturbanceAffinePolicy m n T)) ∩
            uncertainScenarioFeasibleSet f A B x_τ ωs) q.1 := by
      intro M ωs q
      refine ⟨fun ⟨hm, hmin⟩ ↦ ⟨(hmem_iff ωs q).mp hm, fun π hπ ↦ ?_⟩,
        fun ⟨hm, hmin⟩ ↦ ⟨(hmem_iff ωs q).mpr hm, fun q' hq' ↦ hmin ((hmem_iff ωs q').mp hq')⟩⟩
      exact hmin ((hmem_iff ωs ⟨π, hπ.1⟩).mpr ⟨hπ.1, hπ.2⟩)
    have hSP_sub : ∀ {M : ℕ}, 1 ≤ M → ∀ ωs : Fin M → Θ × (Fin T → Fin n → ℝ),
        ∃! q : S, (q ∈ (Set.univ : Set S) ∩ ⋂ i : Fin M, {q : S | gsub q (ωs i) ≤ 0}) ∧
          IsMinOn Jsub ((Set.univ : Set S) ∩ ⋂ i : Fin M, {q : S | gsub q (ωs i) ≤ 0}) q := by
      intro M hM ωs
      obtain ⟨π₀, hπ₀, huniq⟩ := hSP hM ωs
      refine ⟨⟨π₀, hπ₀.1.1⟩, (hsub_min_iff ωs ⟨π₀, hπ₀.1.1⟩).mpr hπ₀, fun q hq ↦ ?_⟩
      exact Subtype.ext (huniq q.1 ((hsub_min_iff ωs q).mp hq))
    let qstar : (Fin N → Θ × (Fin T → Fin n → ℝ)) → S := fun ωs ↦ (hSP_sub hN1 ωs).choose
    have hq_spec : ∀ ωs : Fin N → Θ × (Fin T → Fin n → ℝ), _ :=
      fun ωs ↦ (hSP_sub hN1 ωs).choose_spec
    have hcg := ChanceConstrained.measureReal_nested_satisfied_ge_of_scenarioBinomialTail_le P_θ κ
      hd (finrank_subdiagPolicySubmodule m n T) isClosed_univ convex_univ
      (continuous_of_convexOn_univ hJsub_conv) hJsub_conv
      (fun ω ↦ continuous_of_convexOn_univ (hgsub_conv ω)) hgsub_conv
      (fun q ↦ hf_meas q.1) (zstar := qstar)
      (fun ωs ↦ (hq_spec ωs).1.1) (fun ωs ↦ (hq_spec ωs).1.2)
      (fun ωs q hm hmin ↦ (hq_spec ωs).2 q ⟨hm, hmin⟩)
      (fun ωs' ↦ hSP_sub (Nat.le_add_left 1 d_sub) ωs')
      hε₁0 hε₁1 hε₂0 hε₂1 hTail
    refine hcg.trans (measureReal_mono fun ωs hωs ↦ ?_)
    obtain ⟨hmem_amb, hmin_amb⟩ := (hsub_min_iff ωs (qstar ωs)).mp (hq_spec ωs).1
    exact ⟨(qstar ωs).1, hmem_amb, hmin_amb, isNestedDynamicsCCFeasible_iff.mpr hωs⟩

end SequentialSamplingAndComplexity

/-! ### 4. Soft-constrained slack guarantees, exact thresholds, and benchmark verification -/

section SlackScenarioAndBenchmarks

private lemma slackFeas_eq_inter_iInter {Θ : Type*} {m n T M : ℕ}
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ξ : Fin M → Θ × (Fin T → Fin n → ℝ)) :
    slackPolicyDomain m n T ∩
        (⋂ i : Fin M, {z | slackTildef f A B x_τ z (ξ i).1 (ξ i).2 ≤ 0}) =
      {z ∈ slackPolicyDomain m n T |
        ∀ i : Fin M, slackTildef f A B x_τ z (ξ i).1 (ξ i).2 ≤ 0} := by
  ext z; simp

private lemma measurable_slackTildef_known {Θ : Type*} {m n T : ℕ}
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (z : DisturbanceAffinePolicy m n T × ℝ) :
    Measurable fun η : Fin T → Fin n → ℝ ↦ slackTildef f A B x_τ z θbar η := by
  have heq : (fun η : Fin T → Fin n → ℝ ↦ slackTildef f A B x_τ z θbar η) =
      fun η ↦ tildef f A B x_τ z.1 θbar η - z.2 := by
    ext η; rw [slackTildef_apply]
  rw [heq]
  exact (measurable_tildef_known hf A B x_τ θbar z.1).sub measurable_const

/-- Unconditional soft-constrained slack Scenario MPC guarantee for known dynamics: for any convex
state-input constraint $f$, strictly convex nonnegative quadratically coercive policy objective
$J_0$, positive slack penalty weight $\rho > 0$, and $\varepsilon_1 \in [0, 1]$ with
`scenarioBinomialTail N (d + 1) ε₁ ≤ β`, every multisample slack Scenario Program is automatically
feasible with a unique minimizer $(\pi^*, \sigma^*)$, and with $P_{\boldsymbol{\eta}}^N$-probability
at least $1 - \beta$ one has $\sigma^* \ge 0$ and
$P_{\boldsymbol{\eta}}(\tilde{f}_{\mathrm{slack}}((\pi^*, \sigma^*), \bar{\vartheta},
\boldsymbol{\eta}) \le 0) \ge 1 - \varepsilon_1$. -/
theorem slackKnownScenarioMPC_prob_ge {Θ : Type*} {m n T N : ℕ}
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ}
    {P_η : Measure (Fin T → Fin n → ℝ)} [IsProbabilityMeasure P_η]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ}
    (hJ₀_sconv : StrictConvexOn ℝ Set.univ J₀)
    (hJ₀_nonneg : ∀ π, 0 ≤ J₀ π)
    (hJ₀_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤ J₀ π)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ε₁ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2) + 1) ε₁ ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_η).real {ηs : Fin N → Fin T → Fin n → ℝ |
      ∃ πstar σstar,
        (πstar, σstar) ∈ {z ∈ slackPolicyDomain m n T |
          ∀ i : Fin N, slackTildef f A B x_τ z θbar (ηs i) ≤ 0} ∧
        IsMinOn (slackPenalizedObj J₀ ρ) {z ∈ slackPolicyDomain m n T |
          ∀ i : Fin N, slackTildef f A B x_τ z θbar (ηs i) ≤ 0} (πstar, σstar) ∧
        0 ≤ σstar ∧
        1 - ε₁ ≤ P_η.real {η | slackTildef f A B x_τ (πstar, σstar) θbar η ≤ 0}} := by
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  have hJ₀_conv : ConvexOn ℝ Set.univ J₀ := hJ₀_sconv.convexOn
  have hJ₀_cont : Continuous J₀ := continuous_of_convexOn_univ hJ₀_conv
  have hSP_all : ∀ {M : ℕ} (ηs : Fin M → Fin T → Fin n → ℝ),
      ∃! z, z ∈ slackPolicyDomain m n T ∩
          (⋂ i : Fin M, {z | slackTildef f A B x_τ z θbar (ηs i) ≤ 0}) ∧
        IsMinOn (slackPenalizedObj J₀ ρ)
          (slackPolicyDomain m n T ∩
            ⋂ i : Fin M, {z | slackTildef f A B x_τ z θbar (ηs i) ≤ 0}) z := by
    intro M ηs
    rw [slackFeas_eq_inter_iInter f A B x_τ (fun i ↦ (θbar, ηs i))]
    exact (existsUnique_isMinOn_slackPenalizedObj f hf_cont hf A B x_τ (fun i ↦ (θbar, ηs i))
      J₀ hJ₀_cont hJ₀_sconv hJ₀_nonneg hJ₀_coerc hρ).2
  let zstar : (Fin N → Fin T → Fin n → ℝ) → DisturbanceAffinePolicy m n T × ℝ :=
    fun ηs ↦ (hSP_all ηs).choose
  have hz_spec : ∀ ηs : Fin N → Fin T → Fin n → ℝ, _ := fun ηs ↦ (hSP_all ηs).choose_spec
  have hcg := ChanceConstrained.measureReal_satisfied_ge_of_scenarioBinomialTail_le P_η
    (Nat.le_add_left 1 _) (finrank_slackPolicySpace m n T)
    (isClosed_slackPolicyDomain m n T) (convex_slackPolicyDomain m n T)
    (continuous_slackPenalizedObj hJ₀_cont ρ)
    ((convexOn_slackPenalizedObj hJ₀_conv ρ).subset (subset_univ _)
      (convex_slackPolicyDomain m n T))
    (fun η ↦ continuous_slackTildef hf_cont A B x_τ θbar η)
    (fun η ↦ (convexOn_slackTildef hf A B x_τ θbar η).subset (subset_univ _)
      (convex_slackPolicyDomain m n T))
    (measurable_slackTildef_known hf A B x_τ θbar)
    (zstar := zstar)
    (fun ηs ↦ (hz_spec ηs).1.1) (fun ηs ↦ (hz_spec ηs).1.2)
    (fun ηs z hm hmin ↦ (hz_spec ηs).2 z ⟨hm, hmin⟩)
    (fun ηs' ↦ hSP_all ηs')
    hε₁0 hε₁1 hTail
  refine hcg.trans (measureReal_mono fun ηs hηs ↦ ?_)
  have hmem_dom : 0 ≤ (zstar ηs).2 := mem_slackPolicyDomain_iff.mp (hz_spec ηs).1.1.1
  have hfeas_eq := slackFeas_eq_inter_iInter f A B x_τ (fun i : Fin N ↦ (θbar, ηs i))
  exact ⟨(zstar ηs).1, (zstar ηs).2, hfeas_eq ▸ (hz_spec ηs).1.1, hfeas_eq ▸ (hz_spec ηs).1.2,
    hmem_dom, hηs⟩

/-- Shared measurable joint-satisfaction event and optimizer construction for uncertain-dynamics
soft-constrained slack Scenario MPC. -/
private lemma slackUncertain_exists_measurable_joint_good
    {Θ : Type*} [MeasurableSpace Θ] {m n T N : ℕ}
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ}
    (hJ₀_sconv : StrictConvexOn ℝ Set.univ J₀)
    (hJ₀_nonneg : ∀ π, 0 ≤ J₀ π)
    (hJ₀_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤ J₀ π)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2) + 1) (ε₁ * ε₂) ≤ β) :
    ∃ (JointGood : Set (Fin N → Θ × (Fin T → Fin n → ℝ))),
      MeasurableSet JointGood ∧
      1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real JointGood ∧
      ∀ ωs ∈ JointGood, ∃ πstar σstar,
        (πstar, σstar) ∈ {z ∈ slackPolicyDomain m n T |
          ∀ i : Fin N, slackTildef f A B x_τ z (ωs i).1 (ωs i).2 ≤ 0} ∧
        IsMinOn (slackPenalizedObj J₀ ρ) {z ∈ slackPolicyDomain m n T |
          ∀ i : Fin N, slackTildef f A B x_τ z (ωs i).1 (ωs i).2 ≤ 0} (πstar, σstar) ∧
        0 ≤ σstar ∧
        1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η |
          slackTildef f A B x_τ (πstar, σstar) θ η ≤ 0}} := by
  have hf_cont : Continuous f := continuous_of_convexOn_univ hf
  have hJ₀_conv : ConvexOn ℝ Set.univ J₀ := hJ₀_sconv.convexOn
  have hJ₀_cont : Continuous J₀ := continuous_of_convexOn_univ hJ₀_conv
  have hSP_all : ∀ {M : ℕ} (ωs : Fin M → Θ × (Fin T → Fin n → ℝ)),
      ∃! z, z ∈ slackPolicyDomain m n T ∩
          (⋂ i : Fin M, {z | slackTildef f A B x_τ z (ωs i).1 (ωs i).2 ≤ 0}) ∧
        IsMinOn (slackPenalizedObj J₀ ρ)
          (slackPolicyDomain m n T ∩
            ⋂ i : Fin M, {z | slackTildef f A B x_τ z (ωs i).1 (ωs i).2 ≤ 0}) z := by
    intro M ωs
    rw [slackFeas_eq_inter_iInter f A B x_τ ωs]
    exact (existsUnique_isMinOn_slackPenalizedObj f hf_cont hf A B x_τ ωs
      J₀ hJ₀_cont hJ₀_sconv hJ₀_nonneg hJ₀_coerc hρ).2
  let zstar : (Fin N → Θ × (Fin T → Fin n → ℝ)) → DisturbanceAffinePolicy m n T × ℝ :=
    fun ωs ↦ (hSP_all ωs).choose
  have hz_spec : ∀ ωs : Fin N → Θ × (Fin T → Fin n → ℝ), _ := fun ωs ↦ (hSP_all ωs).choose_spec
  have hg_cont : ∀ ω : Θ × (Fin T → Fin n → ℝ),
      Continuous fun z : DisturbanceAffinePolicy m n T × ℝ ↦ slackTildef f A B x_τ z ω.1 ω.2 :=
    fun ω ↦ continuous_slackTildef hf_cont A B x_τ ω.1 ω.2
  have hg_conv : ∀ ω : Θ × (Fin T → Fin n → ℝ),
      ConvexOn ℝ (slackPolicyDomain m n T)
        fun z : DisturbanceAffinePolicy m n T × ℝ ↦ slackTildef f A B x_τ z ω.1 ω.2 :=
    fun ω ↦ (convexOn_slackTildef hf A B x_τ ω.1 ω.2).subset (subset_univ _)
      (convex_slackPolicyDomain m n T)
  have hg_meas : ∀ z : DisturbanceAffinePolicy m n T × ℝ,
      Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ slackTildef f A B x_τ z ω.1 ω.2 :=
    measurable_slackTildef (measurable_of_convexOn_univ hf) hA hB x_τ
  have hz_meas : Measurable zstar :=
    ChanceConstrained.measurable_scenarioOptimizer (isClosed_slackPolicyDomain m n T)
      (convex_slackPolicyDomain m n T) (continuous_slackPenalizedObj hJ₀_cont ρ)
      ((convexOn_slackPenalizedObj hJ₀_conv ρ).subset (subset_univ _)
        (convex_slackPolicyDomain m n T))
      hg_cont hg_conv hg_meas
      (fun ωs ↦ (hz_spec ωs).1.1) (fun ωs ↦ (hz_spec ωs).1.2)
      (fun ωs z hm hmin ↦ (hz_spec ωs).2 z ⟨hm, hmin⟩)
  let JointGood : Set (Fin N → Θ × (Fin T → Fin n → ℝ)) :=
    {ωs | 1 - ε₁ * ε₂ ≤ (P_θ ⊗ₘ κ).real {ω | slackTildef f A B x_τ (zstar ωs) ω.1 ω.2 ≤ 0}}
  refine ⟨JointGood, measurableSet_le measurable_const
      ((ChanceConstrained.measurable_satisfiedProb (P_θ ⊗ₘ κ) hg_cont hg_meas).comp hz_meas),
    ChanceConstrained.measureReal_satisfied_ge_of_scenarioBinomialTail_le (P_θ ⊗ₘ κ)
      (Nat.le_add_left 1 _) (finrank_slackPolicySpace m n T)
      (isClosed_slackPolicyDomain m n T) (convex_slackPolicyDomain m n T)
      (continuous_slackPenalizedObj hJ₀_cont ρ)
      ((convexOn_slackPenalizedObj hJ₀_conv ρ).subset (subset_univ _)
        (convex_slackPolicyDomain m n T))
      hg_cont hg_conv hg_meas (zstar := zstar)
      (fun ωs ↦ (hz_spec ωs).1.1) (fun ωs ↦ (hz_spec ωs).1.2)
      (fun ωs z hm hmin ↦ (hz_spec ωs).2 z ⟨hm, hmin⟩) (fun ωs' ↦ hSP_all ωs')
      (mul_nonneg hε₁0 hε₂0) ((mul_le_of_le_one_left hε₂0 hε₁1).trans hε₂1) hTail,
    fun ωs hωs ↦ ?_⟩
  have hmem_dom : 0 ≤ (zstar ωs).2 := mem_slackPolicyDomain_iff.mp (hz_spec ωs).1.1.1
  have hfeas_eq := slackFeas_eq_inter_iInter f A B x_τ ωs
  have hnest := ChanceConstrained.measureReal_nested_of_compProd_ge P_θ κ
    (measurableSet_le (hg_meas (zstar ωs)) measurable_const) hε₁0 hε₁1 hε₂0 hε₂1 hωs
  exact ⟨(zstar ωs).1, (zstar ωs).2, hfeas_eq ▸ (hz_spec ωs).1.1, hfeas_eq ▸ (hz_spec ωs).1.2,
    hmem_dom, hnest⟩

/-- Unconditional soft-constrained slack Scenario MPC guarantee for uncertain dynamics under
$P_\vartheta \otimes \kappa$: for any convex constraint $f$, measurable parametrizations $A, B$,
strictly convex nonnegative quadratically coercive policy objective $J_0$, slack penalty $\rho > 0$,
and $\varepsilon_1, \varepsilon_2 \in [0, 1]$ with
`scenarioBinomialTail N (d + 1) (ε₁ * ε₂) ≤ β`, with $(P_\vartheta \otimes \kappa)^N$-probability
at least $1 - \beta$ the unique slack-policy minimizer $(\pi^*, \sigma^*)$ satisfies
$\sigma^* \ge 0$ and the nested relaxed chance constraint. -/
theorem slackUncertainScenarioMPC_nested_prob_ge {Θ : Type*} [MeasurableSpace Θ] {m n T N : ℕ}
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (κ : Kernel Θ (Fin T → Fin n → ℝ)) [IsMarkovKernel κ]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ}
    (hJ₀_sconv : StrictConvexOn ℝ Set.univ J₀)
    (hJ₀_nonneg : ∀ π, 0 ≤ J₀ π)
    (hJ₀_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤ J₀ π)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2) + 1) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ ⊗ₘ κ).real
      {ωs : Fin N → Θ × (Fin T → Fin n → ℝ) |
        ∃ πstar σstar,
          (πstar, σstar) ∈ {z ∈ slackPolicyDomain m n T |
            ∀ i : Fin N, slackTildef f A B x_τ z (ωs i).1 (ωs i).2 ≤ 0} ∧
          IsMinOn (slackPenalizedObj J₀ ρ) {z ∈ slackPolicyDomain m n T |
            ∀ i : Fin N, slackTildef f A B x_τ z (ωs i).1 (ωs i).2 ≤ 0} (πstar, σstar) ∧
          0 ≤ σstar ∧
          1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η |
            slackTildef f A B x_τ (πstar, σstar) θ η ≤ 0}}} := by
  obtain ⟨JointGood, _, hjoint, himp⟩ := slackUncertain_exists_measurable_joint_good hf hA hB P_θ κ
    hJ₀_sconv hJ₀_nonneg hJ₀_coerc hρ hε₁0 hε₁1 hε₂0 hε₂1 hTail
  exact hjoint.trans (measureReal_mono himp)

/-- End-to-end soft-constrained slack Scenario MPC guarantee under sequential parameter and
historical-trajectory residual sampling (`algo1SequentialSample`): without any external feasibility
assumption, with $(P_\vartheta \times P_{\mathrm{hist}})^N$-probability at least $1 - \beta$ the
unique slack-policy minimizer $(\pi^*, \sigma^*)$ satisfies $\sigma^* \ge 0$ and the nested relaxed
chance constraint with respect to `historicalResidualKernel`. -/
theorem slackAlgo1SequentialSample_nested_prob_ge {Θ : Type*} [MeasurableSpace Θ] {m n T N : ℕ}
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    {x_τ : Fin n → ℝ}
    (P_θ : Measure Θ) [IsProbabilityMeasure P_θ]
    (P_hist : Measure ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)))
    [IsProbabilityMeasure P_hist]
    {J₀ : DisturbanceAffinePolicy m n T → ℝ}
    (hJ₀_sconv : StrictConvexOn ℝ Set.univ J₀)
    (hJ₀_nonneg : ∀ π, 0 ≤ J₀ π)
    (hJ₀_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤ J₀ π)
    {ρ : ℝ} (hρ : 0 < ρ)
    {ε₁ ε₂ β : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (hTail : ChanceConstrained.scenarioBinomialTail N
      (m * T + m * n * ((T - 1) * T / 2) + 1) (ε₁ * ε₂) ≤ β) :
    1 - β ≤ (Measure.pi fun _ : Fin N ↦ P_θ.prod P_hist).real
      {samples : Fin N → Θ × ((Fin (T + 1) → Fin n → ℝ) × (Fin T → Fin m → ℝ)) |
        ∃ πstar σstar,
          (πstar, σstar) ∈ {z ∈ slackPolicyDomain m n T |
            ∀ i : Fin N, slackTildef f A B x_τ z
              (algo1SequentialSample A B samples i).1
              (algo1SequentialSample A B samples i).2 ≤ 0} ∧
          IsMinOn (slackPenalizedObj J₀ ρ) {z ∈ slackPolicyDomain m n T |
            ∀ i : Fin N, slackTildef f A B x_τ z
              (algo1SequentialSample A B samples i).1
              (algo1SequentialSample A B samples i).2 ≤ 0} (πstar, σstar) ∧
          0 ≤ σstar ∧
          1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤
            (historicalResidualKernel hA hB P_hist θ).real {η |
              slackTildef f A B x_τ (πstar, σstar) θ η ≤ 0}}} := by
  obtain ⟨JointGood, hJointGood_meas, hjoint, himp⟩ :=
    slackUncertain_exists_measurable_joint_good (x_τ := x_τ)
      hf hA hB P_θ (historicalResidualKernel hA hB P_hist)
      hJ₀_sconv hJ₀_nonneg hJ₀_coerc hρ hε₁0 hε₁1 hε₂0 hε₂1 hTail
  have hΦ_meas : Measurable (algo1SequentialSample (N := N) (T := T) A B) :=
    measurable_algo1SequentialSample hA hB
  rw [← map_algo1SequentialSample_pi hA hB P_θ P_hist,
    map_measureReal_apply hΦ_meas hJointGood_meas] at hjoint
  exact hjoint.trans (measureReal_mono fun samples hs ↦ himp _ hs)

/-- Exact least sample-count characterization for known-dynamics benchmark Scenario MPC: $523$ is
the least natural number $N$ satisfying `scenarioBinomialTail N 26 (1 / 10) ≤ 10⁻¹ ^ 5`. -/
theorem isLeast_benchmark_known_sample_523 :
    IsLeast {N : ℕ | ChanceConstrained.scenarioBinomialTail N 26 (1 / 10) ≤ (10 : ℝ)⁻¹ ^ 5}
      523 := by
  refine ⟨scenarioBinomialTail_benchmark_known_523, fun N hN ↦ ?_⟩
  by_contra hlt
  have hle522 : N ≤ 522 := by omega
  have hmono := ChanceConstrained.antitone_scenarioBinomialTail_left (d := 26) (ε := 1 / 10)
    (by norm_num) (by norm_num) hle522
  exact scenarioBinomialTail_benchmark_known_522_gt (hmono.trans hN)

/-- Exact least sample-count characterization for uncertain-dynamics benchmark Scenario MPC: $1776$
is the least natural number $N$ satisfying
`scenarioBinomialTail N 26 ((1 / 10) * (3 / 10)) ≤ 10⁻¹ ^ 5`. -/
theorem isLeast_benchmark_ud_sample_1776 :
    IsLeast {N : ℕ |
      ChanceConstrained.scenarioBinomialTail N 26 ((1 / 10) * (3 / 10)) ≤ (10 : ℝ)⁻¹ ^ 5}
      1776 := by
  refine ⟨scenarioBinomialTail_benchmark_ud_1776, fun N hN ↦ ?_⟩
  by_contra hlt
  have hle1775 : N ≤ 1775 := by omega
  have hmono := ChanceConstrained.antitone_scenarioBinomialTail_left (d := 26)
    (ε := (1 / 10) * (3 / 10)) (by norm_num) (by norm_num) hle1775
  exact scenarioBinomialTail_benchmark_ud_1775_gt (hmono.trans hN)

private lemma benchmarkHorizonLaw_eq_pi :
    benchmarkDisturbanceHorizonLaw =
      Measure.pi fun _ : Fin 5 ↦ Measure.pi fun _ : Fin 2 ↦
        symmIntervalProb (a := 1 / 50) (by norm_num) := by
  rw [benchmarkDisturbanceHorizonLaw_def, benchmarkDisturbanceStepLaw_def]

private lemma strictConvexOn_benchmarkExpectedCost
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) :
    StrictConvexOn ℝ Set.univ
      (expectedQuadraticPolicyCost 1 (1 / 10) A B benchmarkInitialState
        benchmarkDisturbanceHorizonLaw) := by
  rw [benchmarkHorizonLaw_eq_pi]
  exact strictConvexOn_expectedQuadraticPolicyCost (by norm_num) zero_le_one (by norm_num)
    A B benchmarkInitialState

private lemma benchmarkExpectedCost_nonneg
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (π : DisturbanceAffinePolicy 1 2 5) :
    0 ≤ expectedQuadraticPolicyCost 1 (1 / 10) A B benchmarkInitialState
      benchmarkDisturbanceHorizonLaw π := by
  rw [benchmarkHorizonLaw_eq_pi]
  exact expectedQuadraticPolicyCost_nonneg (by norm_num) zero_le_one (by norm_num)
    A B benchmarkInitialState π

private lemma exists_coercive_benchmarkExpectedCost
    (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ) :
    ∃ c > 0, ∀ π : DisturbanceAffinePolicy 1 2 5,
      c * ‖π‖ ^ 2 ≤ expectedQuadraticPolicyCost 1 (1 / 10) A B benchmarkInitialState
        benchmarkDisturbanceHorizonLaw π := by
  simp_rw [benchmarkHorizonLaw_eq_pi]
  exact exists_coercive_expectedQuadraticPolicyCost (by norm_num) zero_le_one (by norm_num)
    A B benchmarkInitialState

/-- Unconditional finite-sample probabilistic guarantee for Ground-Truth Scenario MPC (`GT-SMPC`)
on the two-state, single-input, horizon-$5$ benchmark plant `(benchmarkSystemA, benchmarkSystemB)`
from `benchmarkInitialState` under `benchmarkDisturbanceHorizonLaw` with $N = 523$ scenarios,
violation budget $\varepsilon_1 = 0.1$, slack penalty weight `benchmarkSlackWeight` ($10^5$), and
confidence level $1 - 10^{-5}$. -/
theorem benchmarkGTSMPC_prob_ge :
    1 - (10 : ℝ)⁻¹ ^ 5 ≤
      (Measure.pi fun _ : Fin 523 ↦ benchmarkDisturbanceHorizonLaw).real
        {ηs : Fin 523 → Fin 5 → Fin 2 → ℝ |
          ∃ πstar σstar,
            (πstar, σstar) ∈ {z ∈ slackPolicyDomain 1 2 5 |
              ∀ i : Fin 523, slackTildef benchmarkStateConstraint
                (fun _ : Unit ↦ benchmarkSystemA) (fun _ : Unit ↦ benchmarkSystemB)
                benchmarkInitialState z () (ηs i) ≤ 0} ∧
            IsMinOn (slackPenalizedObj
                (expectedQuadraticPolicyCost 1 (1 / 10) benchmarkSystemA benchmarkSystemB
                  benchmarkInitialState benchmarkDisturbanceHorizonLaw)
                benchmarkSlackWeight) {z ∈ slackPolicyDomain 1 2 5 |
              ∀ i : Fin 523, slackTildef benchmarkStateConstraint
                (fun _ : Unit ↦ benchmarkSystemA) (fun _ : Unit ↦ benchmarkSystemB)
                benchmarkInitialState z () (ηs i) ≤ 0} (πstar, σstar) ∧
            0 ≤ σstar ∧
            1 - 1 / 10 ≤ benchmarkDisturbanceHorizonLaw.real {η |
              slackTildef benchmarkStateConstraint
                (fun _ : Unit ↦ benchmarkSystemA) (fun _ : Unit ↦ benchmarkSystemB)
                benchmarkInitialState (πstar, σstar) () η ≤ 0}} :=
  slackKnownScenarioMPC_prob_ge convexOn_benchmarkStateConstraint
    (strictConvexOn_benchmarkExpectedCost benchmarkSystemA benchmarkSystemB)
    (benchmarkExpectedCost_nonneg benchmarkSystemA benchmarkSystemB)
    (exists_coercive_benchmarkExpectedCost benchmarkSystemA benchmarkSystemB)
    benchmarkSlackWeight_pos (by norm_num) (by norm_num)
    scenarioBinomialTail_benchmark_known_523

/-- Unconditional finite-sample probabilistic guarantee for Least-Squares Scenario MPC (`LS-SMPC`)
on any identification dataset `D_Id` at $N = 523$ scenarios, violation budget $\varepsilon_1 = 0.1$,
and confidence level $1 - 10^{-5}$, certifying relaxed state-constraint satisfaction under the
identified Moore–Penrose least-squares plant `ltiLeastSquaresEstimator D_Id`. -/
theorem benchmarkLSSMPC_prob_ge {L : ℕ}
    (D_Id : Fin L → (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    1 - (10 : ℝ)⁻¹ ^ 5 ≤
      (Measure.pi fun _ : Fin 523 ↦ benchmarkDisturbanceHorizonLaw).real
        {ηs : Fin 523 → Fin 5 → Fin 2 → ℝ |
          ∃ πstar σstar,
            (πstar, σstar) ∈ {z ∈ slackPolicyDomain 1 2 5 |
              ∀ i : Fin 523, slackTildef benchmarkStateConstraint
                (fun _ : Unit ↦ (ltiLeastSquaresEstimator D_Id).1)
                (fun _ : Unit ↦ (ltiLeastSquaresEstimator D_Id).2)
                benchmarkInitialState z () (ηs i) ≤ 0} ∧
            IsMinOn (slackPenalizedObj
                (expectedQuadraticPolicyCost 1 (1 / 10)
                  (ltiLeastSquaresEstimator D_Id).1 (ltiLeastSquaresEstimator D_Id).2
                  benchmarkInitialState benchmarkDisturbanceHorizonLaw)
                benchmarkSlackWeight) {z ∈ slackPolicyDomain 1 2 5 |
              ∀ i : Fin 523, slackTildef benchmarkStateConstraint
                (fun _ : Unit ↦ (ltiLeastSquaresEstimator D_Id).1)
                (fun _ : Unit ↦ (ltiLeastSquaresEstimator D_Id).2)
                benchmarkInitialState z () (ηs i) ≤ 0} (πstar, σstar) ∧
            0 ≤ σstar ∧
            1 - 1 / 10 ≤ benchmarkDisturbanceHorizonLaw.real {η |
              slackTildef benchmarkStateConstraint
                (fun _ : Unit ↦ (ltiLeastSquaresEstimator D_Id).1)
                (fun _ : Unit ↦ (ltiLeastSquaresEstimator D_Id).2)
                benchmarkInitialState (πstar, σstar) () η ≤ 0}} :=
  slackKnownScenarioMPC_prob_ge convexOn_benchmarkStateConstraint
    (strictConvexOn_benchmarkExpectedCost _ _)
    (benchmarkExpectedCost_nonneg _ _)
    (exists_coercive_benchmarkExpectedCost _ _)
    benchmarkSlackWeight_pos (by norm_num) (by norm_num)
    scenarioBinomialTail_benchmark_known_523

/-- Exact ground-truth recovery for `LS-SMPC` on the persistently exciting noiseless dataset
`canonicalExcitationDataset benchmarkSystemA benchmarkSystemB`: the least-squares Scenario MPC
program coincides with `GT-SMPC` and satisfies the relaxed chance constraint on the true benchmark
plant `(benchmarkSystemA, benchmarkSystemB)` with probability at least $1 - 10^{-5}$. -/
theorem benchmarkLSSMPC_canonicalExcitation_prob_ge :
    ltiLeastSquaresEstimator (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB) =
        (benchmarkSystemA, benchmarkSystemB) ∧
      1 - (10 : ℝ)⁻¹ ^ 5 ≤
        (Measure.pi fun _ : Fin 523 ↦ benchmarkDisturbanceHorizonLaw).real
          {ηs : Fin 523 → Fin 5 → Fin 2 → ℝ |
            ∃ πstar σstar,
              (πstar, σstar) ∈ {z ∈ slackPolicyDomain 1 2 5 |
                ∀ i : Fin 523, slackTildef benchmarkStateConstraint
                  (fun _ : Unit ↦
                    (ltiLeastSquaresEstimator
                      (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)).1)
                  (fun _ : Unit ↦
                    (ltiLeastSquaresEstimator
                      (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)).2)
                  benchmarkInitialState z () (ηs i) ≤ 0} ∧
              IsMinOn (slackPenalizedObj
                  (expectedQuadraticPolicyCost 1 (1 / 10)
                    (ltiLeastSquaresEstimator
                      (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)).1
                    (ltiLeastSquaresEstimator
                      (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)).2
                    benchmarkInitialState benchmarkDisturbanceHorizonLaw)
                  benchmarkSlackWeight) {z ∈ slackPolicyDomain 1 2 5 |
                ∀ i : Fin 523, slackTildef benchmarkStateConstraint
                  (fun _ : Unit ↦
                    (ltiLeastSquaresEstimator
                      (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)).1)
                  (fun _ : Unit ↦
                    (ltiLeastSquaresEstimator
                      (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)).2)
                  benchmarkInitialState z () (ηs i) ≤ 0} (πstar, σstar) ∧
              0 ≤ σstar ∧
              1 - 1 / 10 ≤ benchmarkDisturbanceHorizonLaw.real {η |
                slackTildef benchmarkStateConstraint
                  (fun _ : Unit ↦ benchmarkSystemA) (fun _ : Unit ↦ benchmarkSystemB)
                  benchmarkInitialState (πstar, σstar) () η ≤ 0}} := by
  refine ⟨ltiLeastSquaresEstimator_benchmarkSystem, ?_⟩
  simpa only [ltiLeastSquaresEstimator_benchmarkSystem] using
    benchmarkLSSMPC_prob_ge (canonicalExcitationDataset benchmarkSystemA benchmarkSystemB)

/-- Bootstrap-expected quadratic policy cost $\mathbb{E}_{(A, B) \sim
\mathbb{P}_\vartheta^{\mathrm{BS}},\, \boldsymbol{\eta} \sim P_{\boldsymbol{\eta}}}
[\tilde{J}(J_{q, r}, \pi, (A, B), \boldsymbol{\eta})]$ integrating `expectedQuadraticPolicyCost`
against `bootstrapLTIParameterLaw D_Id`. -/
noncomputable def bootstrapExpectedQuadraticPolicyCost {n m T L : ℕ} [NeZero L]
    (qState rInput : ℝ) (x_τ : Fin n → ℝ) (P_η_seq : Measure (Fin T → Fin n → ℝ))
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (π : DisturbanceAffinePolicy m n T) : ℝ :=
  ∫ AB, expectedQuadraticPolicyCost qState rInput AB.1 AB.2 x_τ P_η_seq π
    ∂bootstrapLTIParameterLaw D_Id

/-- Definitional integral formula for
`Papers.arxiv_2207_12517.bootstrapExpectedQuadraticPolicyCost`. -/
theorem bootstrapExpectedQuadraticPolicyCost_def {n m T L : ℕ} [NeZero L]
    (qState rInput : ℝ) (x_τ : Fin n → ℝ) (P_η_seq : Measure (Fin T → Fin n → ℝ))
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (π : DisturbanceAffinePolicy m n T) :
    bootstrapExpectedQuadraticPolicyCost qState rInput x_τ P_η_seq D_Id π =
      ∫ AB, expectedQuadraticPolicyCost qState rInput AB.1 AB.2 x_τ P_η_seq π
        ∂bootstrapLTIParameterLaw D_Id := rfl

@[simp, grind =] lemma bootstrapExpectedQuadraticPolicyCost_apply {n m T L : ℕ} [NeZero L]
    (qState rInput : ℝ) (x_τ : Fin n → ℝ) (P_η_seq : Measure (Fin T → Fin n → ℝ))
    (D_Id : Fin L → (Fin n → ℝ) × (Fin m → ℝ) × (Fin n → ℝ))
    (π : DisturbanceAffinePolicy m n T) :
    bootstrapExpectedQuadraticPolicyCost qState rInput x_τ P_η_seq D_Id π =
      ∫ AB, expectedQuadraticPolicyCost qState rInput AB.1 AB.2 x_τ P_η_seq π
        ∂bootstrapLTIParameterLaw D_Id := rfl

private lemma stronglyMeasurable_expectedQuadraticPolicyCost_matrix
    (π : DisturbanceAffinePolicy 1 2 5) :
    StronglyMeasurable fun AB : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
      expectedQuadraticPolicyCost 1 (1 / 10) AB.1 AB.2 benchmarkInitialState
        benchmarkDisturbanceHorizonLaw π := by
  have heq : (fun AB : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ ↦
      expectedQuadraticPolicyCost 1 (1 / 10) AB.1 AB.2 benchmarkInitialState
        benchmarkDisturbanceHorizonLaw π) =
      fun AB ↦ ∫ η, tildef (quadraticTrajectoryCost 1 (1 / 10)) Prod.fst Prod.snd
        benchmarkInitialState π AB η ∂benchmarkDisturbanceHorizonLaw := by
    ext AB
    rw [expectedQuadraticPolicyCost_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [tildeJ_apply, tildef_apply]
  rw [heq]
  exact (measurable_tildef (continuous_quadraticTrajectoryCost 1 (1 / 10)).measurable
    measurable_fst measurable_snd benchmarkInitialState π).stronglyMeasurable.integral_prod_right

private lemma bootstrapExpectedQuadraticCost_eq_sum {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ))
    (π : DisturbanceAffinePolicy 1 2 5) :
    bootstrapExpectedQuadraticPolicyCost 1 (1 / 10) benchmarkInitialState
        benchmarkDisturbanceHorizonLaw D_Id π =
      ((L : ℝ) ^ L)⁻¹ * ∑ k : Fin L → Fin L,
        expectedQuadraticPolicyCost 1 (1 / 10)
          (ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))).1
          (ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))).2
          benchmarkInitialState benchmarkDisturbanceHorizonLaw π := by
  rw [bootstrapExpectedQuadraticPolicyCost_def, integral_bootstrapLTIParameterLaw D_Id
    (stronglyMeasurable_expectedQuadraticPolicyCost_matrix π), smul_eq_mul]

/-- Unconditional end-to-end finite-sample guarantee for Uncertain-Dynamics Scenario MPC
(`UD-SMPC`): for any nonempty identification dataset `D_Id : Fin L → ...` (`[NeZero L]`, e.g.
$L = 50$) inducing the empirical bootstrap parameter distribution `bootstrapLTIParameterLaw D_Id`
and any historical trajectory probability law `P_hist` inducing
`historicalResidualKernel measurable_fst measurable_snd P_hist`, drawing $N = 1776$ independent
parameter-trajectory pairs yields, with
$((P_\vartheta^{\mathrm{BS}} \times P_{\mathrm{hist}})^{1776})$-probability at least $1 - 10^{-5}$,
a unique slack-policy optimizer $(\pi^*, \sigma^*)$ with $\sigma^* \ge 0$ satisfying the nested
epistemic–stochastic chance constraint at inner violation budget $\varepsilon_1 = 0.1$ and outer
epistemic budget $\varepsilon_2 = 0.3$. -/
theorem benchmarkUDSMPC_prob_ge {L : ℕ} [NeZero L]
    (D_Id : Fin L → (Fin 2 → ℝ) × (Fin 1 → ℝ) × (Fin 2 → ℝ))
    (P_hist : Measure ((Fin 6 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ)))
    [IsProbabilityMeasure P_hist] :
    1 - (10 : ℝ)⁻¹ ^ 5 ≤
      (Measure.pi fun _ : Fin 1776 ↦ (bootstrapLTIParameterLaw D_Id).prod P_hist).real
        {samples : Fin 1776 →
            (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 1) ℝ) ×
              ((Fin 6 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ)) |
          ∃ πstar σstar,
            (πstar, σstar) ∈ {z ∈ slackPolicyDomain 1 2 5 |
              ∀ i : Fin 1776, slackTildef benchmarkStateConstraint Prod.fst Prod.snd
                benchmarkInitialState z
                (algo1SequentialSample Prod.fst Prod.snd samples i).1
                (algo1SequentialSample Prod.fst Prod.snd samples i).2 ≤ 0} ∧
            IsMinOn (slackPenalizedObj
                (bootstrapExpectedQuadraticPolicyCost 1 (1 / 10) benchmarkInitialState
                  benchmarkDisturbanceHorizonLaw D_Id)
                benchmarkSlackWeight) {z ∈ slackPolicyDomain 1 2 5 |
              ∀ i : Fin 1776, slackTildef benchmarkStateConstraint Prod.fst Prod.snd
                benchmarkInitialState z
                (algo1SequentialSample Prod.fst Prod.snd samples i).1
                (algo1SequentialSample Prod.fst Prod.snd samples i).2 ≤ 0} (πstar, σstar) ∧
            0 ≤ σstar ∧
            1 - 3 / 10 ≤ (bootstrapLTIParameterLaw D_Id).real {AB |
              1 - 1 / 10 ≤
                (historicalResidualKernel measurable_fst measurable_snd P_hist AB).real {η |
                  slackTildef benchmarkStateConstraint Prod.fst Prod.snd
                    benchmarkInitialState (πstar, σstar) AB η ≤ 0}}} := by
  let costK : (Fin L → Fin L) → DisturbanceAffinePolicy 1 2 5 → ℝ := fun k π ↦
    expectedQuadraticPolicyCost 1 (1 / 10)
      (ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))).1
      (ltiLeastSquaresEstimator (fun j ↦ D_Id (k j))).2
      benchmarkInitialState benchmarkDisturbanceHorizonLaw π
  have hJ₀_eq : ∀ π,
      bootstrapExpectedQuadraticPolicyCost 1 (1 / 10) benchmarkInitialState
        benchmarkDisturbanceHorizonLaw D_Id π =
      ((L : ℝ) ^ L)⁻¹ * ∑ k : Fin L → Fin L, costK k π :=
    bootstrapExpectedQuadraticCost_eq_sum D_Id
  have hL_pos : (0 : ℝ) < (L : ℝ) ^ L := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) L
  have hinv_pos : (0 : ℝ) < ((L : ℝ) ^ L)⁻¹ := inv_pos.mpr hL_pos
  let k₀ : Fin L → Fin L := id
  have hJ₀_sconv : StrictConvexOn ℝ Set.univ
      (bootstrapExpectedQuadraticPolicyCost 1 (1 / 10) benchmarkInitialState
        benchmarkDisturbanceHorizonLaw D_Id) := by
    refine ⟨convex_univ, fun π₁ _ π₂ _ hne a b ha hb hab ↦ ?_⟩
    simp only [hJ₀_eq, smul_eq_mul]
    have hlt_each : ∀ k : Fin L → Fin L,
        costK k (a • π₁ + b • π₂) < a * costK k π₁ + b * costK k π₂ := fun k ↦ by
      simpa only [smul_eq_mul] using
        (strictConvexOn_benchmarkExpectedCost _ _).2 trivial trivial hne ha hb hab
    have hsum_lt :=
      Finset.sum_lt_sum (fun k _ ↦ (hlt_each k).le) ⟨k₀, Finset.mem_univ k₀, hlt_each k₀⟩
    have hmul := mul_lt_mul_of_pos_left hsum_lt hinv_pos
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm] using hmul
  have hJ₀_nonneg : ∀ π, 0 ≤ bootstrapExpectedQuadraticPolicyCost 1 (1 / 10) benchmarkInitialState
      benchmarkDisturbanceHorizonLaw D_Id π := fun π ↦ by
    rw [hJ₀_eq]
    exact mul_nonneg hinv_pos.le
      (Finset.sum_nonneg fun k _ ↦ benchmarkExpectedCost_nonneg _ _ π)
  have hJ₀_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤
      bootstrapExpectedQuadraticPolicyCost 1 (1 / 10) benchmarkInitialState
        benchmarkDisturbanceHorizonLaw D_Id π := by
    obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_coercive_benchmarkExpectedCost
      (ltiLeastSquaresEstimator (fun j ↦ D_Id (k₀ j))).1
      (ltiLeastSquaresEstimator (fun j ↦ D_Id (k₀ j))).2
    refine ⟨((L : ℝ) ^ L)⁻¹ * c₀, mul_pos hinv_pos hc₀_pos, fun π ↦ ?_⟩
    rw [show (((L : ℝ) ^ L)⁻¹ * c₀) * ‖π‖ ^ 2 = ((L : ℝ) ^ L)⁻¹ * (c₀ * ‖π‖ ^ 2) by ring, hJ₀_eq]
    have hle_sum : costK k₀ π ≤ ∑ k : Fin L → Fin L, costK k π :=
      Finset.single_le_sum (f := fun k ↦ costK k π)
        (fun k _ ↦ benchmarkExpectedCost_nonneg _ _ π) (Finset.mem_univ k₀)
    exact mul_le_mul_of_nonneg_left ((hc₀ π).trans hle_sum) hinv_pos.le
  exact slackAlgo1SequentialSample_nested_prob_ge convexOn_benchmarkStateConstraint
    measurable_fst measurable_snd (bootstrapLTIParameterLaw D_Id) P_hist
    hJ₀_sconv hJ₀_nonneg hJ₀_coerc benchmarkSlackWeight_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    scenarioBinomialTail_benchmark_ud_1776

end SlackScenarioAndBenchmarks

end Papers.arxiv_2207_12517
