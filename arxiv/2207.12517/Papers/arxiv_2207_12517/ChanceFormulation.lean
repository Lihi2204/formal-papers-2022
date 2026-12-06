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

public import Papers.arxiv_2207_12517.PolicyEquivalence
public import PaperLib.Optimization.Stochastic.ScenarioOptimization.NestedChance
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Finite-Horizon Chance Constraints, Scenario Formulations, and Sample-Average Counterexamples

This module formalizes the finite-horizon optimal control (FHOC) chance-constraint hierarchy,
almost-everywhere policy convexity assumption, sampled deterministic Scenario Program (SP) and
epigraph formulations, explicit nested sample-complexity upper bound, and standing-assumption
compliant LTI MPC counterexamples for Sections II–IV of Francesco Micheli and John Lygeros,
*Scenario-based Stochastic MPC for systems with uncertain dynamics* (`arXiv:2207.12517v1`).

1. **Known-dynamics, joint, and nested epistemic–stochastic chance constraints**:
   `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible`,
   `Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible`, and
   `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible`, monotonicity in the violation budgets,
   closed-loop
   causal state-affine reformulation
   `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_iff_causalStateAffine`,
   Dirac ground-truth specialization
   `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_dirac_iff`, and the
   Markov-kernel joint-to-nested risk-splitting reductions
   `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible` and
   `Papers.arxiv_2207_12517.forall_isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`.
2. **Almost-everywhere policy convexity**:
   `Papers.arxiv_2207_12517.IsConvexMPCAssumption` and trajectory-space convexity sufficiency
   `Papers.arxiv_2207_12517.isConvexMPCAssumption_of_convexOn`.
3. **Sampled Scenario Programs, epigraph reformulation, and nested sample complexity**:
   `Papers.arxiv_2207_12517.knownScenarioFeasibleSet`,
   `Papers.arxiv_2207_12517.knownScenarioSampleObj`,
   `Papers.arxiv_2207_12517.uncertainScenarioFeasibleSet`,
   `Papers.arxiv_2207_12517.uncertainScenarioSampleObj`,
   `Papers.arxiv_2207_12517.epigraphScenarioFeasibleSet`, and
   `Papers.arxiv_2207_12517.nestedSampleComplexityBound` with
   `Papers.arxiv_2207_12517.scenarioBinomialTail_le_of_nestedSampleComplexityBound_le`.
4. **LTI MPC counterexamples under sample-average objectives**:
   concrete scalar LTI plant (`n = m = T = 1`, `d = 1`) with non-constant dynamics `counterexA`,
   strictly convex quadratic trajectory cost `counterexCost`, continuous convex state constraint
   `counterexConstraint`, universal multisample feasibility and optimizer uniqueness across the
   disturbance support (and with probability $1$ for every $M \ge 1$), and
   `Papers.arxiv_2207_12517.counterexample_theorem1_sampleAverage` and
   `Papers.arxiv_2207_12517.counterexample_theorem2_sampleAverage`.

## Main declarations

- `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_iff_causalStateAffine`,
  `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_dirac_iff`,
  `Papers.arxiv_2207_12517.measurable_tildef`,
  `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.forall_isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`.
- `Papers.arxiv_2207_12517.IsConvexMPCAssumption`,
  `Papers.arxiv_2207_12517.isConvexMPCAssumption_of_convexOn`.
- `Papers.arxiv_2207_12517.knownScenarioFeasibleSet`,
  `Papers.arxiv_2207_12517.knownScenarioSampleObj`,
  `Papers.arxiv_2207_12517.uncertainScenarioFeasibleSet`,
  `Papers.arxiv_2207_12517.uncertainScenarioSampleObj`,
  `Papers.arxiv_2207_12517.epigraphScenarioFeasibleSet`,
  `Papers.arxiv_2207_12517.nestedSampleComplexityBound`,
  `Papers.arxiv_2207_12517.scenarioBinomialTail_le_of_nestedSampleComplexityBound_le`.
- `Papers.arxiv_2207_12517.counterexA`, `Papers.arxiv_2207_12517.counterexB`,
  `Papers.arxiv_2207_12517.counterexX0`,
  `Papers.arxiv_2207_12517.counterexDisturbanceLaw`, `Papers.arxiv_2207_12517.counterexKernel`,
  `Papers.arxiv_2207_12517.counterexCost`,
  `Papers.arxiv_2207_12517.counterexConstraint`,
  `Papers.arxiv_2207_12517.counterex_knownSP_feasible_and_unique`,
  `Papers.arxiv_2207_12517.counterex_uncertainSP_feasible_and_unique`,
  `Papers.arxiv_2207_12517.measureReal_pi_counterex_knownSP_feasible_and_unique`,
  `Papers.arxiv_2207_12517.measureReal_pi_counterex_uncertainSP_feasible_and_unique`,
  `Papers.arxiv_2207_12517.counterexample_theorem1_sampleAverage`,
  `Papers.arxiv_2207_12517.counterexample_theorem2_sampleAverage`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section II, `\label{eq:MPC_problem_1}` and
  `\label{eq:MPC_problem_Matrix_form_short}`:
  `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_iff_causalStateAffine`.
- Section II, `\label{Assumption:Convexity}` and trajectory convexity remark:
  `Papers.arxiv_2207_12517.IsConvexMPCAssumption`,
  `Papers.arxiv_2207_12517.isConvexMPCAssumption_of_convexOn`.
- Section III, and epigraph remark:
  `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_dirac_iff`,
  `Papers.arxiv_2207_12517.knownScenarioFeasibleSet`,
  `Papers.arxiv_2207_12517.knownScenarioSampleObj`,
  `Papers.arxiv_2207_12517.epigraphScenarioFeasibleSet`.
- Section IV, and
  Section IV-C (`Computational complexity`):
  `Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.uncertainScenarioFeasibleSet`,
  `Papers.arxiv_2207_12517.uncertainScenarioSampleObj`,
  `Papers.arxiv_2207_12517.isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.forall_isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible`,
  `Papers.arxiv_2207_12517.nestedSampleComplexityBound`,
  `Papers.arxiv_2207_12517.scenarioBinomialTail_le_of_nestedSampleComplexityBound_le`.

## Formalization Notes

When the sampled deterministic Scenario Programs (`\label{eq:SP_AB_given}` and
`\label{eq:SP_eta_theta}`) minimize the empirical sample average
$\frac{1}{N} \sum_{i=1}^N \tilde{J}$ of a disturbance-dependent convex cost rather than a
deterministic convex objective or $(d + 1)$-dimensional epigraph objective, the active scenario
minimizer depends on all sampled cost realizations rather than at most $d$ supporting constraints,
so the $d$-dimensional binomial tail bound can be exceeded on LTI MPC instances satisfying all
standing assumptions (`Papers.arxiv_2207_12517.counterexample_theorem1_sampleAverage` and
`Papers.arxiv_2207_12517.counterexample_theorem2_sampleAverage`), whereas the $(d +
1)$-dimensional epigraph
binomial tail bound remains valid.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open Matrix MeasureTheory PaperLib ProbabilityTheory Set
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. FHOC chance constraints, bridges, and Markov risk splitting -/

section ChanceConstraints
variable {Θ : Type*} {n m T : ℕ}

/-- Known-dynamics finite-horizon chance-constraint feasibility at true parameter $\bar{\vartheta}$
and violation budget $\varepsilon_1$:
$1 - \varepsilon_1 \le P_{\boldsymbol{\eta}}(\tilde{f}(\pi, \bar{\vartheta}, \boldsymbol{\eta})
\le 0)$. -/
def IsKnownDynamicsCCFeasible (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (P_η : Measure (Fin T → Fin n → ℝ)) (ε₁ : ℝ)
    (π : DisturbanceAffinePolicy m n T) : Prop :=
  1 - ε₁ ≤ P_η.real {η | tildef f A B x_τ π θbar η ≤ 0}

/-- Definitional proposition for `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible`. -/
theorem isKnownDynamicsCCFeasible_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (P_η : Measure (Fin T → Fin n → ℝ)) (ε₁ : ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ π =
      (1 - ε₁ ≤ P_η.real {η | tildef f A B x_τ π θbar η ≤ 0}) := rfl
@[simp, grind =] lemma isKnownDynamicsCCFeasible_iff
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ} {P_η : Measure (Fin T → Fin n → ℝ)} {ε₁ : ℝ}
    {π : DisturbanceAffinePolicy m n T} :
    IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ π ↔
      1 - ε₁ ≤ P_η.real {η | tildef f A B x_τ π θbar η ≤ 0} := Iff.rfl

/-- Monotonicity of `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible` in the violation budget
$\varepsilon_1$. -/
theorem isKnownDynamicsCCFeasible_mono {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ} {P_η : Measure (Fin T → Fin n → ℝ)} {ε₁ ε₁' : ℝ}
    {π : DisturbanceAffinePolicy m n T} (hε : ε₁ ≤ ε₁')
    (hfeas : IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ π) :
    IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁' π := by
  rw [isKnownDynamicsCCFeasible_iff] at hfeas ⊢; linarith

/-- Equivalence between `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible` and the complementary
violation bound
$P_{\boldsymbol{\eta}}(\tilde{f}(\pi, \bar{\vartheta}, \boldsymbol{\eta}) > 0) \le \varepsilon_1$
for a probability measure $P_{\boldsymbol{\eta}}$. -/
theorem isKnownDynamicsCCFeasible_iff_violation_le
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ} {P_η : Measure (Fin T → Fin n → ℝ)} [IsProbabilityMeasure P_η]
    {ε₁ : ℝ} {π : DisturbanceAffinePolicy m n T}
    (hmeas : Measurable fun η : Fin T → Fin n → ℝ ↦ tildef f A B x_τ π θbar η) :
    IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ π ↔
      P_η.real {η | 0 < tildef f A B x_τ π θbar η} ≤ ε₁ := by
  have hS : MeasurableSet {η : Fin T → Fin n → ℝ | tildef f A B x_τ π θbar η ≤ 0} :=
    measurableSet_le hmeas measurable_const
  have hcompl : ({η : Fin T → Fin n → ℝ | tildef f A B x_τ π θbar η ≤ 0})ᶜ =
      {η | 0 < tildef f A B x_τ π θbar η} := by ext η; simp [not_le]
  have hsum := measureReal_add_measureReal_compl (μ := P_η) hS
  rw [probReal_univ, hcompl] at hsum; rw [isKnownDynamicsCCFeasible_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section MeasurableTheta
variable [MeasurableSpace Θ]

/-- Joint epistemic–stochastic chance-constraint feasibility under $P_\vartheta \otimes \kappa$ at
violation budget $\varepsilon$:
$1 - \varepsilon \le (P_\vartheta \otimes \kappa)(\tilde{f}(\pi, \vartheta, \boldsymbol{\eta})
\le 0)$. -/
def IsJointDynamicsCCFeasible (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_θ : Measure Θ)
    (κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)) (ε : ℝ)
    (π : DisturbanceAffinePolicy m n T) : Prop :=
  1 - ε ≤ (P_θ ⊗ₘ κ).real {ω : Θ × (Fin T → Fin n → ℝ) | tildef f A B x_τ π ω.1 ω.2 ≤ 0}

/-- Definitional proposition for `Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible`. -/
theorem isJointDynamicsCCFeasible_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_θ : Measure Θ)
    (κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)) (ε : ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    IsJointDynamicsCCFeasible f A B x_τ P_θ κ ε π =
      (1 - ε ≤ (P_θ ⊗ₘ κ).real
        {ω : Θ × (Fin T → Fin n → ℝ) | tildef f A B x_τ π ω.1 ω.2 ≤ 0}) := rfl
@[simp, grind =] lemma isJointDynamicsCCFeasible_iff
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ}
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} {ε : ℝ}
    {π : DisturbanceAffinePolicy m n T} :
    IsJointDynamicsCCFeasible f A B x_τ P_θ κ ε π ↔
      1 - ε ≤ (P_θ ⊗ₘ κ).real
        {ω : Θ × (Fin T → Fin n → ℝ) | tildef f A B x_τ π ω.1 ω.2 ≤ 0} := Iff.rfl

/-- Monotonicity of `Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible` in the joint violation
budget
$\varepsilon$. -/
theorem isJointDynamicsCCFeasible_mono {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ}
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} {ε ε' : ℝ}
    {π : DisturbanceAffinePolicy m n T} (hε : ε ≤ ε')
    (hfeas : IsJointDynamicsCCFeasible f A B x_τ P_θ κ ε π) :
    IsJointDynamicsCCFeasible f A B x_τ P_θ κ ε' π := by
  rw [isJointDynamicsCCFeasible_iff] at hfeas ⊢; linarith

/-- Equivalence between `Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible` and the joint
violation bound
$(P_\vartheta \otimes \kappa)(\tilde{f}(\pi, \vartheta, \boldsymbol{\eta}) > 0) \le \varepsilon$
for a probability measure $P_\vartheta$ and Markov kernel $\kappa$. -/
theorem isJointDynamicsCCFeasible_iff_violation_le
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ} [IsProbabilityMeasure P_θ]
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {ε : ℝ} {π : DisturbanceAffinePolicy m n T}
    (hmeas : Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2) :
    IsJointDynamicsCCFeasible f A B x_τ P_θ κ ε π ↔
      (P_θ ⊗ₘ κ).real {ω : Θ × (Fin T → Fin n → ℝ) | 0 < tildef f A B x_τ π ω.1 ω.2} ≤ ε := by
  have hS : MeasurableSet {ω : Θ × (Fin T → Fin n → ℝ) | tildef f A B x_τ π ω.1 ω.2 ≤ 0} :=
    measurableSet_le hmeas measurable_const
  have hcompl : ({ω : Θ × (Fin T → Fin n → ℝ) | tildef f A B x_τ π ω.1 ω.2 ≤ 0})ᶜ =
      {ω | 0 < tildef f A B x_τ π ω.1 ω.2} := by ext ω; simp [not_le]
  have hsum := measureReal_add_measureReal_compl (μ := P_θ ⊗ₘ κ) hS
  rw [probReal_univ, hcompl] at hsum; rw [isJointDynamicsCCFeasible_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Nested epistemic–stochastic chance-constraint feasibility requiring inner conditional
satisfaction probability at least $1 - \varepsilon_1$ with outer $P_\vartheta$-probability at least
$1 - \varepsilon_2$. -/
def IsNestedDynamicsCCFeasible (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_θ : Measure Θ)
    (κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)) (ε₁ ε₂ : ℝ)
    (π : DisturbanceAffinePolicy m n T) : Prop :=
  1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η | tildef f A B x_τ π θ η ≤ 0}}

/-- Definitional proposition for `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible`. -/
theorem isNestedDynamicsCCFeasible_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_θ : Measure Θ)
    (κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)) (ε₁ ε₂ : ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π =
      (1 - ε₂ ≤ P_θ.real
        {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η | tildef f A B x_τ π θ η ≤ 0}}) := rfl
@[simp, grind =] lemma isNestedDynamicsCCFeasible_iff
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ}
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} {ε₁ ε₂ : ℝ}
    {π : DisturbanceAffinePolicy m n T} :
    IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π ↔
      1 - ε₂ ≤ P_θ.real
        {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η | tildef f A B x_τ π θ η ≤ 0}} := Iff.rfl

/-- Monotonicity of `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible` in the outer epistemic
violation budget
$\varepsilon_2$. -/
theorem isNestedDynamicsCCFeasible_mono_right
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ}
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} {ε₁ ε₂ ε₂' : ℝ}
    {π : DisturbanceAffinePolicy m n T} (hε₂ : ε₂ ≤ ε₂')
    (hfeas : IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π) :
    IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂' π := by
  rw [isNestedDynamicsCCFeasible_iff] at hfeas ⊢; linarith

/-- Joint monotonicity of `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible` in both violation
budgets
$(\varepsilon_1, \varepsilon_2)$ under a probability measure $P_\vartheta$. -/
theorem isNestedDynamicsCCFeasible_mono
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ} [IsProbabilityMeasure P_θ]
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} {ε₁ ε₁' ε₂ ε₂' : ℝ}
    {π : DisturbanceAffinePolicy m n T} (hε₁ : ε₁ ≤ ε₁') (hε₂ : ε₂ ≤ ε₂')
    (hfeas : IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π) :
    IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁' ε₂' π := by
  rw [isNestedDynamicsCCFeasible_iff] at hfeas ⊢
  have hmono : P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η | tildef f A B x_τ π θ η ≤ 0}} ≤
      P_θ.real {θ : Θ | 1 - ε₁' ≤ (κ θ).real {η | tildef f A B x_τ π θ η ≤ 0}} :=
    measureReal_mono fun θ hθ ↦ by simp only [mem_ofPred_eq] at hθ ⊢; linarith
  linarith

/-- Equivalence between `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible` for a
disturbance-affine policy $\pi$
and the nested chance constraint evaluated along the unique closed-loop trajectory of the
associated causal state-affine feedback law
`disturbanceAffineEquivCausalStateAffine (A θ) (B θ) x_τ π`. -/
theorem isNestedDynamicsCCFeasible_iff_causalStateAffine
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_θ : Measure Θ)
    (κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)) (ε₁ ε₂ : ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π ↔
      1 - ε₂ ≤ P_θ.real {θ : Θ | 1 - ε₁ ≤ (κ θ).real {η : Fin T → Fin n → ℝ |
        ∃ xPlus u, xPlus = horizonRolloutState (A θ) (B θ) x_τ u η ∧
          u = (disturbanceAffineEquivCausalStateAffine (A θ) (B θ) x_τ π).evalState xPlus ∧
          f (xPlus, u) ≤ 0}} := by
  rw [isNestedDynamicsCCFeasible_iff]
  have hset : ∀ θ : Θ, {η : Fin T → Fin n → ℝ | tildef f A B x_τ π θ η ≤ 0} =
      {η : Fin T → Fin n → ℝ | ∃ xPlus u, xPlus = horizonRolloutState (A θ) (B θ) x_τ u η ∧
        u = (disturbanceAffineEquivCausalStateAffine (A θ) (B θ) x_τ π).evalState xPlus ∧
        f (xPlus, u) ≤ 0} := fun θ ↦ by
    ext η; simp only [mem_ofPred_eq, tildef_apply, policyStateTraj_eq_horizonRolloutState]
    refine ⟨fun hf ↦ ⟨horizonRolloutState (A θ) (B θ) x_τ (π.evalControl η) η,
      π.evalControl η, ?_⟩, fun ⟨xPlus, u, hx, hu, hf⟩ ↦ ?_⟩
    · obtain ⟨hx, hu⟩ :=
        (closedLoop_iff_eq_disturbanceAffineRollout (A θ) (B θ) x_τ π η _ _).mpr ⟨rfl, rfl⟩
      exact ⟨hx, hu, hf⟩
    · obtain ⟨rfl, rfl⟩ :=
        (closedLoop_iff_eq_disturbanceAffineRollout (A θ) (B θ) x_τ π η xPlus u).mp ⟨hx, hu⟩
      exact hf
  simp_rw [hset]

/-- Dirac specialization of `Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible`: when
$P_\vartheta =
\delta_{\bar{\vartheta}}$ on a measurable-singleton parameter space, $\kappa$ is the constant
kernel `Kernel.const Θ P_η`, and $\varepsilon_2 \in [0, 1)$, nested chance-constraint feasibility
coincides with `Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible`. -/
theorem isNestedDynamicsCCFeasible_dirac_iff [MeasurableSingletonClass Θ]
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (P_η : Measure (Fin T → Fin n → ℝ))
    {ε₁ ε₂ : ℝ} (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ < 1) (π : DisturbanceAffinePolicy m n T) :
    IsNestedDynamicsCCFeasible f A B x_τ (Measure.dirac θbar)
        (ProbabilityTheory.Kernel.const Θ P_η) ε₁ ε₂ π ↔
      IsKnownDynamicsCCFeasible f A B x_τ θbar P_η ε₁ π := by
  rw [isNestedDynamicsCCFeasible_iff, isKnownDynamicsCCFeasible_iff, measureReal_def,
    Measure.dirac_apply]
  by_cases hmem : 1 - ε₁ ≤ P_η.real {η | tildef f A B x_τ π θbar η ≤ 0}
  · have hθ : θbar ∈ {θ : Θ | 1 - ε₁ ≤ (ProbabilityTheory.Kernel.const Θ P_η θ).real
        {η | tildef f A B x_τ π θ η ≤ 0}} := by simpa using hmem
    simp only [indicator_of_mem hθ, Pi.one_apply, ENNReal.toReal_one, hmem, iff_true]; linarith
  · have hθ : θbar ∉ {θ : Θ | 1 - ε₁ ≤ (ProbabilityTheory.Kernel.const Θ P_η θ).real
        {η | tildef f A B x_τ π θ η ≤ 0}} := by simpa using hmem
    simp only [indicator_of_notMem hθ, ENNReal.toReal_zero, hmem, iff_false, not_le]; linarith

private lemma measurable_rollout_step
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Measurable A) (hB : Measurable B) (x_τ : Fin n → ℝ)
    (u : (Fin T → Fin n → ℝ) → ℕ → Fin m → ℝ)
    (hu : ∀ t : ℕ, Measurable fun η : Fin T → Fin n → ℝ ↦ u η t)
    (η_ext : (Fin T → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (hη : ∀ t : ℕ, Measurable fun η : Fin T → Fin n → ℝ ↦ η_ext η t) :
    ∀ k : ℕ, Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦
      ltiDisturbanceRollout (A ω.1) (B ω.1) x_τ (u ω.2) (η_ext ω.2) k
  | 0 => by simp only [ltiDisturbanceRollout_zero]; exact measurable_const
  | k + 1 => by
    refine Measurable.of_eval fun i ↦ ?_
    have hk := measurable_rollout_step hA hB x_τ u hu η_ext hη k
    have heq : (fun ω : Θ × (Fin T → Fin n → ℝ) ↦
        ltiDisturbanceRollout (A ω.1) (B ω.1) x_τ (u ω.2) (η_ext ω.2) (k + 1) i) =
        fun ω ↦ (∑ j : Fin n, A ω.1 i j *
          ltiDisturbanceRollout (A ω.1) (B ω.1) x_τ (u ω.2) (η_ext ω.2) k j) +
          (∑ r : Fin m, B ω.1 i r * u ω.2 k r) + η_ext ω.2 k i := by
      ext ω; simp [ltiDisturbanceRollout_succ, ltiDisturbanceStep_apply, mulVec, dotProduct]
    rw [heq]
    refine ((Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (hA.comp measurable_fst).eval_matrix.mul ((measurable_pi_apply j).comp hk)).add
      (Finset.measurable_fun_sum Finset.univ fun r _ ↦
        (hB.comp measurable_fst).eval_matrix.mul
          (((measurable_pi_apply r).comp (hu k)).comp measurable_snd))).add
      (((measurable_pi_apply i).comp (hη k)).comp measurable_snd)

/-- Joint measurability of $(\vartheta, \boldsymbol{\eta}) \mapsto
\tilde{f}(f, A, B, x_\tau, \pi, \vartheta, \boldsymbol{\eta})$ whenever $f$, $A$, and $B$ are
measurable. -/
theorem measurable_tildef
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : Measurable f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} (hA : Measurable A)
    {B : Θ → Matrix (Fin n) (Fin m) ℝ} (hB : Measurable B)
    (x_τ : Fin n → ℝ) (π : DisturbanceAffinePolicy m n T) :
    Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2 := by
  have hctrl : Measurable fun η : Fin T → Fin n → ℝ ↦ π.evalControl η :=
    (LinearMap.continuous_of_finiteDimensional π.evalGain).measurable.const_add π.gamma
  let uext : (Fin T → Fin n → ℝ) → ℕ → Fin m → ℝ := fun η t ↦
    if ht : t < T then π.evalControl η ⟨t, ht⟩ else 0
  let ηext : (Fin T → Fin n → ℝ) → ℕ → Fin n → ℝ := fun η t ↦
    if ht : t < T then η ⟨t, ht⟩ else 0
  have hu : ∀ t : ℕ, Measurable fun η ↦ uext η t := fun t ↦ by
    dsimp only [uext]; split_ifs with ht
    · exact (measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp hctrl
    · exact measurable_const
  have hη : ∀ t : ℕ, Measurable fun η ↦ ηext η t := fun t ↦ by
    dsimp only [ηext]; split_ifs with ht
    · exact measurable_pi_apply (⟨t, ht⟩ : Fin T)
    · exact measurable_const
  have hx : Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦
      policyStateTraj (A ω.1) (B ω.1) x_τ π ω.2 := Measurable.of_eval fun k ↦ by
    have heq : (fun ω : Θ × (Fin T → Fin n → ℝ) ↦ policyStateTraj (A ω.1) (B ω.1) x_τ π ω.2 k) =
        fun ω ↦ ltiDisturbanceRollout (A ω.1) (B ω.1) x_τ (uext ω.2) (ηext ω.2) ((k : ℕ) + 1) := by
      ext ω i; rw [policyStateTraj_eq_horizonRolloutState, horizonRolloutState_apply]
    rw [heq]; exact measurable_rollout_step hA hB x_τ uext hu ηext hη ((k : ℕ) + 1)
  have heq : (fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2) =
      fun ω ↦ f (policyStateTraj (A ω.1) (B ω.1) x_τ π ω.2, π.evalControl ω.2) := by
    ext ω; rw [tildef_apply]
  rw [heq]; exact hf.comp (hx.prodMk (hctrl.comp measurable_snd))

/-- Markov-inequality reduction from joint chance-constraint feasibility under
$P_\vartheta \otimes \kappa$ at product violation budget $\varepsilon_1 \varepsilon_2$ to nested
epistemic–stochastic chance-constraint feasibility at budgets $(\varepsilon_1, \varepsilon_2) \in
[0, 1]^2$. -/
theorem isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ} [IsProbabilityMeasure P_θ]
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ∈ Icc (0 : ℝ) 1) (hε₂ : ε₂ ∈ Icc (0 : ℝ) 1)
    {π : DisturbanceAffinePolicy m n T}
    (htildef : Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hjoint : IsJointDynamicsCCFeasible f A B x_τ P_θ κ (ε₁ * ε₂) π) :
    IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π :=
  ChanceConstrained.measureReal_nested_of_compProd_ge P_θ κ
    (measurableSet_le htildef measurable_const) hε₁.1 hε₁.2 hε₂.1 hε₂.2 hjoint

/-- Simultaneous epistemic–stochastic risk splitting: a policy satisfying
`Papers.arxiv_2207_12517.IsJointDynamicsCCFeasible` at budget $\bar{\varepsilon}$ satisfies
`Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible` simultaneously for every pair
$(\varepsilon_1, \varepsilon_2) \in [0, 1] \times [0, 1]$ with
$\bar{\varepsilon} \le \varepsilon_1 \varepsilon_2$. -/
theorem forall_isNestedDynamicsCCFeasible_of_isJointDynamicsCCFeasible
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_θ : Measure Θ} [IsProbabilityMeasure P_θ]
    {κ : ProbabilityTheory.Kernel Θ (Fin T → Fin n → ℝ)} [ProbabilityTheory.IsMarkovKernel κ]
    {εbar : ℝ} {π : DisturbanceAffinePolicy m n T}
    (htildef : Measurable fun ω : Θ × (Fin T → Fin n → ℝ) ↦ tildef f A B x_τ π ω.1 ω.2)
    (hjoint : IsJointDynamicsCCFeasible f A B x_τ P_θ κ εbar π) :
    ∀ ε₁ ∈ Icc (0 : ℝ) 1, ∀ ε₂ ∈ Icc (0 : ℝ) 1, εbar ≤ ε₁ * ε₂ →
      IsNestedDynamicsCCFeasible f A B x_τ P_θ κ ε₁ ε₂ π :=
  ChanceConstrained.forall_measureReal_nested_of_compProd_ge P_θ κ
    (measurableSet_le htildef measurable_const) hjoint

end MeasurableTheta

end ChanceConstraints

/-! ### 2. Almost-everywhere convexity assumption -/

section ConvexityAssumption
variable {Θ : Type*} [MeasurableSpace Θ] {n m T : ℕ}

/-- Almost-everywhere policy convexity of $\tilde{J}$ and $\tilde{f}$ on
`DisturbanceAffinePolicy m n T` with respect to a joint law $P_{\mathrm{joint}}$ on
$\Theta \times (\mathbb{R}^n)^T$. -/
def IsConvexMPCAssumption (J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_joint : Measure (Θ × (Fin T → Fin n → ℝ))) : Prop :=
  ∀ᵐ ω ∂P_joint,
    ConvexOn ℝ Set.univ (fun π ↦ tildeJ J A B x_τ π ω.1 ω.2) ∧
    ConvexOn ℝ Set.univ (fun π ↦ tildef f A B x_τ π ω.1 ω.2)

/-- Definitional proposition for `Papers.arxiv_2207_12517.IsConvexMPCAssumption`. -/
theorem isConvexMPCAssumption_def (J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_joint : Measure (Θ × (Fin T → Fin n → ℝ))) :
    IsConvexMPCAssumption J f A B x_τ P_joint =
      (∀ᵐ ω ∂P_joint, ConvexOn ℝ Set.univ (fun π ↦ tildeJ J A B x_τ π ω.1 ω.2) ∧
        ConvexOn ℝ Set.univ (fun π ↦ tildef f A B x_τ π ω.1 ω.2)) := rfl
@[simp, grind =] lemma isConvexMPCAssumption_iff
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {P_joint : Measure (Θ × (Fin T → Fin n → ℝ))} :
    IsConvexMPCAssumption J f A B x_τ P_joint ↔
      ∀ᵐ ω ∂P_joint, ConvexOn ℝ Set.univ (fun π ↦ tildeJ J A B x_τ π ω.1 ω.2) ∧
        ConvexOn ℝ Set.univ (fun π ↦ tildef f A B x_τ π ω.1 ω.2) := Iff.rfl

/-- Convexity of the trajectory cost $J$ and trajectory constraint $f$ on
$(\mathbb{R}^n)^T \times (\mathbb{R}^m)^T$ implies `Papers.arxiv_2207_12517.IsConvexMPCAssumption`
for every
joint measure $P_{\mathrm{joint}}$. -/
theorem isConvexMPCAssumption_of_convexOn
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hf : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (P_joint : Measure (Θ × (Fin T → Fin n → ℝ))) :
    IsConvexMPCAssumption J f A B x_τ P_joint :=
  Filter.Eventually.of_forall fun ω ↦
    ⟨convexOn_tildeJ_of_convexOn hJ A B x_τ ω.1 ω.2,
      convexOn_tildef_of_convexOn hf A B x_τ ω.1 ω.2⟩

end ConvexityAssumption

/-! ### 3. Deterministic Scenario Programs, epigraph reformulation, and nested sample bound -/

section ScenarioPrograms
variable {Θ : Type*} {n m T N : ℕ}

/-- Sampled feasible policy set for the known-dynamics Scenario Program at $\bar{\vartheta}$:
$\{\pi \mid \forall i \in \mathrm{Fin}\,N,\; \tilde{f}(\pi, \bar{\vartheta}, \boldsymbol{\eta}^i)
\le 0\}$. -/
def knownScenarioFeasibleSet (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ) :
    Set (DisturbanceAffinePolicy m n T) :=
  {π | ∀ i : Fin N, tildef f A B x_τ π θbar (ηs i) ≤ 0}

/-- Definitional formula for `Papers.arxiv_2207_12517.knownScenarioFeasibleSet`. -/
theorem knownScenarioFeasibleSet_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ) :
    knownScenarioFeasibleSet f A B x_τ θbar ηs =
      {π | ∀ i : Fin N, tildef f A B x_τ π θbar (ηs i) ≤ 0} := rfl
@[simp, grind =] lemma mem_knownScenarioFeasibleSet_iff
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {θbar : Θ} {ηs : Fin N → Fin T → Fin n → ℝ}
    {π : DisturbanceAffinePolicy m n T} :
    π ∈ knownScenarioFeasibleSet f A B x_τ θbar ηs ↔
      ∀ i : Fin N, tildef f A B x_τ π θbar (ηs i) ≤ 0 := Iff.rfl

/-- Sample-average objective $\frac{1}{N} \sum_{i=0}^{N-1}
\tilde{J}(\pi, \bar{\vartheta}, \boldsymbol{\eta}^i)$ of the known-dynamics Scenario Program. -/
noncomputable def knownScenarioSampleObj (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, tildeJ J A B x_τ π θbar (ηs i)

/-- Definitional formula for `Papers.arxiv_2207_12517.knownScenarioSampleObj`. -/
theorem knownScenarioSampleObj_def (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    knownScenarioSampleObj J A B x_τ θbar ηs π =
      (N : ℝ)⁻¹ * ∑ i : Fin N, tildeJ J A B x_τ π θbar (ηs i) := rfl
@[simp, grind =] lemma knownScenarioSampleObj_apply
    (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    knownScenarioSampleObj J A B x_τ θbar ηs π =
      (N : ℝ)⁻¹ * ∑ i : Fin N, tildeJ J A B x_τ π θbar (ηs i) := rfl

/-- Sampled feasible policy set for the uncertain-dynamics Scenario Program:
$\{\pi \mid \forall i \in \mathrm{Fin}\,N,\; \tilde{f}(\pi, \vartheta^i, \boldsymbol{\eta}^i)
\le 0\}$. -/
def uncertainScenarioFeasibleSet (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    Set (DisturbanceAffinePolicy m n T) :=
  {π | ∀ i : Fin N, tildef f A B x_τ π (ωs i).1 (ωs i).2 ≤ 0}

/-- Definitional formula for `Papers.arxiv_2207_12517.uncertainScenarioFeasibleSet`. -/
theorem uncertainScenarioFeasibleSet_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    uncertainScenarioFeasibleSet f A B x_τ ωs =
      {π | ∀ i : Fin N, tildef f A B x_τ π (ωs i).1 (ωs i).2 ≤ 0} := rfl
@[simp, grind =] lemma mem_uncertainScenarioFeasibleSet_iff
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {ωs : Fin N → Θ × (Fin T → Fin n → ℝ)}
    {π : DisturbanceAffinePolicy m n T} :
    π ∈ uncertainScenarioFeasibleSet f A B x_τ ωs ↔
      ∀ i : Fin N, tildef f A B x_τ π (ωs i).1 (ωs i).2 ≤ 0 := Iff.rfl
@[simp] lemma uncertainScenarioFeasibleSet_const_fst
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ) :
    uncertainScenarioFeasibleSet f A B x_τ (fun i ↦ (θbar, ηs i)) =
      knownScenarioFeasibleSet f A B x_τ θbar ηs := rfl

/-- Sample-average objective $\frac{1}{N} \sum_{i=0}^{N-1}
\tilde{J}(\pi, \vartheta^i, \boldsymbol{\eta}^i)$ of the uncertain-dynamics Scenario Program. -/
noncomputable def uncertainScenarioSampleObj (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ))
    (π : DisturbanceAffinePolicy m n T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, tildeJ J A B x_τ π (ωs i).1 (ωs i).2

/-- Definitional formula for `Papers.arxiv_2207_12517.uncertainScenarioSampleObj`. -/
theorem uncertainScenarioSampleObj_def (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ))
    (π : DisturbanceAffinePolicy m n T) :
    uncertainScenarioSampleObj J A B x_τ ωs π =
      (N : ℝ)⁻¹ * ∑ i : Fin N, tildeJ J A B x_τ π (ωs i).1 (ωs i).2 := rfl
@[simp, grind =] lemma uncertainScenarioSampleObj_apply
    (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ))
    (π : DisturbanceAffinePolicy m n T) :
    uncertainScenarioSampleObj J A B x_τ ωs π =
      (N : ℝ)⁻¹ * ∑ i : Fin N, tildeJ J A B x_τ π (ωs i).1 (ωs i).2 := rfl
@[simp] lemma uncertainScenarioSampleObj_const_fst
    (J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ) :
    uncertainScenarioSampleObj J A B x_τ (fun i ↦ (θbar, ηs i)) =
      knownScenarioSampleObj J A B x_τ θbar ηs := rfl

/-- Convexity of `Papers.arxiv_2207_12517.uncertainScenarioFeasibleSet` whenever the trajectory
constraint $f$ is
convex on $(\mathbb{R}^n)^T \times (\mathbb{R}^m)^T$. -/
theorem convex_uncertainScenarioFeasibleSet
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    Convex ℝ (uncertainScenarioFeasibleSet f A B x_τ ωs) := by
  have heq : uncertainScenarioFeasibleSet f A B x_τ ωs =
      ⋂ i : Fin N, {π ∈ Set.univ | tildef f A B x_τ π (ωs i).1 (ωs i).2 ≤ 0} := by
    ext π; simp [uncertainScenarioFeasibleSet_def]
  rw [heq]
  exact convex_iInter fun i ↦ (convexOn_tildef_of_convexOn hf A B x_τ (ωs i).1 (ωs i).2).convex_le 0

/-- Convexity of `Papers.arxiv_2207_12517.knownScenarioFeasibleSet` whenever $f$ is convex on
`Set.univ`. -/
theorem convex_knownScenarioFeasibleSet
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ) :
    Convex ℝ (knownScenarioFeasibleSet f A B x_τ θbar ηs) :=
  convex_uncertainScenarioFeasibleSet hf A B x_τ (fun i ↦ (θbar, ηs i))

/-- Convexity of `Papers.arxiv_2207_12517.uncertainScenarioSampleObj` on `Set.univ` whenever $J$
is convex on
`Set.univ`. -/
theorem convexOn_uncertainScenarioSampleObj
    {J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    ConvexOn ℝ Set.univ (uncertainScenarioSampleObj J A B x_τ ωs) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [uncertainScenarioSampleObj_apply, smul_eq_mul]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    @(convexOn_tildeJ_of_convexOn hJ A B x_τ (ωs i).1 (ωs i).2).2
      x trivial y trivial a b ha hb hab
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
  simpa only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add,
    mul_left_comm] using hmul

/-- Convexity of `Papers.arxiv_2207_12517.knownScenarioSampleObj` on `Set.univ` whenever $J$ is
convex on
`Set.univ`. -/
theorem convexOn_knownScenarioSampleObj
    {J : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (θbar : Θ) (ηs : Fin N → Fin T → Fin n → ℝ) :
    ConvexOn ℝ Set.univ (knownScenarioSampleObj J A B x_τ θbar ηs) :=
  convexOn_uncertainScenarioSampleObj hJ A B x_τ (fun i ↦ (θbar, ηs i))

/-- Epigraph feasible set in `DisturbanceAffinePolicy m n T × ℝ` encoding worst-case scenario cost
and state-input constraint satisfaction under a linear deterministic objective $(\pi, t) \mapsto t$:
$\{(\pi, t) \mid \forall i \in \mathrm{Fin}\,N,\; \tilde{J}(\pi, \vartheta^i, \boldsymbol{\eta}^i)
\le t \land \tilde{f}(\pi, \vartheta^i, \boldsymbol{\eta}^i) \le 0\}$. -/
def epigraphScenarioFeasibleSet (J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    Set (DisturbanceAffinePolicy m n T × ℝ) :=
  {p | ∀ i : Fin N, tildeJ J A B x_τ p.1 (ωs i).1 (ωs i).2 ≤ p.2 ∧
    tildef f A B x_τ p.1 (ωs i).1 (ωs i).2 ≤ 0}

/-- Definitional formula for `Papers.arxiv_2207_12517.epigraphScenarioFeasibleSet`. -/
theorem epigraphScenarioFeasibleSet_def (J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    epigraphScenarioFeasibleSet J f A B x_τ ωs =
      {p | ∀ i : Fin N, tildeJ J A B x_τ p.1 (ωs i).1 (ωs i).2 ≤ p.2 ∧
        tildef f A B x_τ p.1 (ωs i).1 (ωs i).2 ≤ 0} := rfl
@[simp, grind =] lemma mem_epigraphScenarioFeasibleSet_iff
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {ωs : Fin N → Θ × (Fin T → Fin n → ℝ)}
    {p : DisturbanceAffinePolicy m n T × ℝ} :
    p ∈ epigraphScenarioFeasibleSet J f A B x_τ ωs ↔
      ∀ i : Fin N, tildeJ J A B x_τ p.1 (ωs i).1 (ωs i).2 ≤ p.2 ∧
        tildef f A B x_τ p.1 (ωs i).1 (ωs i).2 ≤ 0 := Iff.rfl

/-- Projecting any epigraph-feasible pair $(\pi, t)$ onto its policy component yields a member of
`Papers.arxiv_2207_12517.uncertainScenarioFeasibleSet`. -/
theorem fst_mem_uncertainScenarioFeasibleSet_of_mem_epigraph
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    {x_τ : Fin n → ℝ} {ωs : Fin N → Θ × (Fin T → Fin n → ℝ)}
    {p : DisturbanceAffinePolicy m n T × ℝ}
    (hp : p ∈ epigraphScenarioFeasibleSet J f A B x_τ ωs) :
    p.1 ∈ uncertainScenarioFeasibleSet f A B x_τ ωs :=
  fun i ↦ (hp i).2

/-- Convexity of `Papers.arxiv_2207_12517.epigraphScenarioFeasibleSet` whenever $J$ and $f$ are
convex on
`Set.univ`. -/
theorem convex_epigraphScenarioFeasibleSet
    {J f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) (hf : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ωs : Fin N → Θ × (Fin T → Fin n → ℝ)) :
    Convex ℝ (epigraphScenarioFeasibleSet J f A B x_τ ωs) := by
  intro p hp q hq a b ha hb hab i
  have hconvJ := @(convexOn_tildeJ_of_convexOn hJ A B x_τ (ωs i).1 (ωs i).2).2
    p.1 trivial q.1 trivial a b ha hb hab
  have hconvf := @(convexOn_tildef_of_convexOn hf A B x_τ (ωs i).1 (ωs i).2).2
    p.1 trivial q.1 trivial a b ha hb hab
  have hfst : (a • p + b • q).1 = a • p.1 + b • q.1 := rfl
  have hsnd : (a • p + b • q).2 = a * p.2 + b * q.2 := rfl
  rw [hfst, hsnd]; simp only [smul_eq_mul] at hconvJ hconvf
  exact ⟨by linarith [(hp i).1, (hq i).1, mul_le_mul_of_nonneg_left (hp i).1 ha,
    mul_le_mul_of_nonneg_left (hq i).1 hb],
    by linarith [mul_nonpos_of_nonneg_of_nonpos ha (hp i).2,
      mul_nonpos_of_nonneg_of_nonpos hb (hq i).2]⟩

/-- Explicit Chernoff-type nested sample-complexity upper bound
$\tilde{N} = \frac{2}{\varepsilon_1 \varepsilon_2} \left(d + \ln \frac{1}{\beta}\right)$ for
decision-variable dimension $d$, violation budgets $\varepsilon_1, \varepsilon_2$, and confidence
parameter $\beta$. -/
noncomputable def nestedSampleComplexityBound (d : ℕ) (ε₁ ε₂ β : ℝ) : ℝ :=
  (2 / (ε₁ * ε₂)) * ((d : ℝ) + Real.log (1 / β))

/-- Definitional formula for `Papers.arxiv_2207_12517.nestedSampleComplexityBound`. -/
theorem nestedSampleComplexityBound_def (d : ℕ) (ε₁ ε₂ β : ℝ) :
    nestedSampleComplexityBound d ε₁ ε₂ β =
      (2 / (ε₁ * ε₂)) * ((d : ℝ) + Real.log (1 / β)) := rfl
@[simp, grind =] lemma nestedSampleComplexityBound_eq_scenarioSampleBound
    (d : ℕ) (ε₁ ε₂ β : ℝ) :
    nestedSampleComplexityBound d ε₁ ε₂ β =
      ChanceConstrained.scenarioSampleBound d (ε₁ * ε₂) β := by
  rw [nestedSampleComplexityBound_def, ChanceConstrained.scenarioSampleBound_def]

/-- Whenever $\varepsilon_1, \varepsilon_2, \beta \in (0, 1]$ and
`nestedSampleComplexityBound d ε₁ ε₂ β ≤ N`, the joint binomial scenario tail satisfies
`scenarioBinomialTail N d (ε₁ * ε₂) ≤ β`. -/
theorem scenarioBinomialTail_le_of_nestedSampleComplexityBound_le
    {N d : ℕ} {ε₁ ε₂ β : ℝ}
    (hε₁0 : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hN : nestedSampleComplexityBound d ε₁ ε₂ β ≤ (N : ℝ)) :
    ChanceConstrained.scenarioBinomialTail N d (ε₁ * ε₂) ≤ β := by
  rw [nestedSampleComplexityBound_eq_scenarioSampleBound] at hN
  exact ChanceConstrained.scenarioBinomialTail_le_of_scenarioSampleBound_le
    (mul_pos hε₁0 hε₂0) (by nlinarith) hβ0 hβ1 hN

end ScenarioPrograms

/-! ### 4. LTI MPC counterexamples under sample-average objectives -/

section SampleAverageCounterexamples

/-- Decision-variable dimension of the scalar one-step disturbance-affine policy space
`DisturbanceAffinePolicy 1 1 1` equals $1$. -/
theorem finrank_counterexPolicySpace :
    Module.finrank ℝ (DisturbanceAffinePolicy 1 1 1) = 1 := by
  rw [finrank_disturbanceAffinePolicy]

/-- Canonical scalar embedding $z \in \mathbb{R} \mapsto (\gamma_0 = z, \Lambda = 0)$ into
`DisturbanceAffinePolicy 1 1 1`. -/
def counterexPolicyOfReal (z : ℝ) : DisturbanceAffinePolicy 1 1 1 where
  gamma := fun _ _ ↦ z
  lambda := 0

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexPolicyOfReal`. -/
theorem counterexPolicyOfReal_def (z : ℝ) :
    counterexPolicyOfReal z = ⟨fun _ _ ↦ z, 0⟩ := rfl
@[simp, grind =] lemma counterexPolicyOfReal_gamma (z : ℝ) (k i : Fin 1) :
    (counterexPolicyOfReal z).gamma k i = z := rfl
@[simp, grind =] lemma counterexPolicyOfReal_zero :
    counterexPolicyOfReal 0 = (0 : DisturbanceAffinePolicy 1 1 1) := rfl
@[simp, grind =] lemma counterexPolicyOfReal_gamma_self (π : DisturbanceAffinePolicy 1 1 1) :
    counterexPolicyOfReal (π.gamma 0 0) = π := by
  ext k i
  · fin_cases k; fin_cases i; rfl
  · exact (Nat.lt_irrefl (k.1.1 : ℕ)
      (by have := k.1.1.isLt; have := k.1.2.isLt; have h3 : (k.1.2 : ℕ) < k.1.1 := k.2; omega)).elim

/-- Epistemic state matrix parametrization `counterexA θ = [[boolSign θ]]` on `Θ = Bool`. -/
def counterexA (θ : Bool) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ ChanceConstrained.boolSign θ

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexA`. -/
theorem counterexA_def (θ : Bool) :
    counterexA θ = Matrix.of (fun _ _ ↦ ChanceConstrained.boolSign θ) := rfl
@[simp, grind =] lemma counterexA_apply (θ : Bool) (i j : Fin 1) :
    counterexA θ i j = ChanceConstrained.boolSign θ := rfl

/-- `counterexA` is genuinely uncertain (`counterexA true ≠ counterexA false`). -/
theorem counterexA_true_ne_false : counterexA true ≠ counterexA false := by
  intro h; have h00 := congrFun (congrFun h 0) 0; simp at h00; norm_num at h00

/-- Input matrix parametrization `counterexB θ = [[1]]` on `Θ = Bool`. -/
def counterexB : Bool → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ ↦ Matrix.of fun _ _ ↦ 1

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexB`. -/
theorem counterexB_def (θ : Bool) : counterexB θ = Matrix.of (fun _ _ ↦ 1) := rfl
@[simp, grind =] lemma counterexB_apply (θ : Bool) (i j : Fin 1) :
    counterexB θ i j = 1 := rfl

/-- Realizability of the ground-truth plant `(counterexA true, counterexB true)` within
`(counterexA, counterexB)`. -/
theorem isRealizableDynamics_counterex :
    IsRealizableDynamics Set.univ counterexA counterexB (counterexA true) (counterexB true) :=
  IsRealizableDynamics.of_mem (mem_univ true)

/-- Equilibrium initial state $x_\tau = 0 \in \mathbb{R}^1$ for the scalar counterexample plant. -/
def counterexX0 : Fin 1 → ℝ := 0

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexX0`. -/
theorem counterexX0_def : counterexX0 = (0 : Fin 1 → ℝ) := rfl
@[simp, grind =] lemma counterexX0_apply (i : Fin 1) : counterexX0 i = 0 := rfl

/-- Binary disturbance realization `b ↦ [[boolSign b]]` in `Fin 1 → Fin 1 → ℝ`. -/
def counterexNoiseVec (b : Bool) : Fin 1 → Fin 1 → ℝ :=
  fun _ _ ↦ ChanceConstrained.boolSign b

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexNoiseVec`. -/
theorem counterexNoiseVec_def (b : Bool) :
    counterexNoiseVec b = fun _ _ ↦ ChanceConstrained.boolSign b := rfl
@[simp, grind =] lemma counterexNoiseVec_apply (b : Bool) (k i : Fin 1) :
    counterexNoiseVec b k i = ChanceConstrained.boolSign b := rfl

/-- Measurability of `Papers.arxiv_2207_12517.counterexNoiseVec`. -/
theorem measurable_counterexNoiseVec : Measurable counterexNoiseVec :=
  measurable_of_countable counterexNoiseVec

/-- Symmetric binary disturbance probability law on `Fin 1 → Fin 1 → ℝ` assigning mass $1 / 2$ to
$+1$ and $-1$. -/
noncomputable def counterexDisturbanceLaw : Measure (Fin 1 → Fin 1 → ℝ) :=
  ChanceConstrained.fairBoolProb.map counterexNoiseVec

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexDisturbanceLaw`. -/
theorem counterexDisturbanceLaw_def :
    counterexDisturbanceLaw = ChanceConstrained.fairBoolProb.map counterexNoiseVec := rfl

/-- `Papers.arxiv_2207_12517.counterexDisturbanceLaw` is a probability measure on `Fin 1 → Fin 1 →
ℝ`. -/
instance instIsProbabilityMeasureCounterexDisturbanceLaw :
    IsProbabilityMeasure counterexDisturbanceLaw := by
  constructor
  rw [counterexDisturbanceLaw_def,
    Measure.map_apply measurable_counterexNoiseVec MeasurableSet.univ, preimage_univ, measure_univ]

/-- Constant Markov transition kernel `θ ↦ counterexDisturbanceLaw` on `Bool`. -/
noncomputable def counterexKernel : ProbabilityTheory.Kernel Bool (Fin 1 → Fin 1 → ℝ) :=
  ProbabilityTheory.Kernel.const Bool counterexDisturbanceLaw

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexKernel`. -/
theorem counterexKernel_def :
    counterexKernel = ProbabilityTheory.Kernel.const Bool counterexDisturbanceLaw := rfl
@[simp, grind =] lemma counterexKernel_apply (θ : Bool) :
    counterexKernel θ = counterexDisturbanceLaw := rfl

/-- `Papers.arxiv_2207_12517.counterexKernel` is a Markov kernel from `Bool` to `Fin 1 → Fin 1 →
ℝ`. -/
instance instIsMarkovKernelCounterexKernel :
    ProbabilityTheory.IsMarkovKernel counterexKernel := by
  rw [counterexKernel_def]; infer_instance

/-- Strictly convex positive-definite quadratic trajectory cost
$J(x_+, u) = x_+^2 + \frac{1}{3} u^2$. -/
noncomputable def counterexCost (traj : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) : ℝ :=
  (traj.1 0 0) ^ 2 + (1 / 3) * (traj.2 0 0) ^ 2

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexCost`. -/
theorem counterexCost_def (traj : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    counterexCost traj = (traj.1 0 0) ^ 2 + (1 / 3) * (traj.2 0 0) ^ 2 := rfl
@[simp, grind =] lemma counterexCost_apply (traj : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    counterexCost traj = (traj.1 0 0) ^ 2 + (1 / 3) * (traj.2 0 0) ^ 2 := rfl

/-- Continuity of `Papers.arxiv_2207_12517.counterexCost`. -/
theorem continuous_counterexCost : Continuous counterexCost := by
  rw [funext counterexCost_def]; fun_prop

/-- Strict convexity of `Papers.arxiv_2207_12517.counterexCost` on the entire trajectory space. -/
theorem strictConvexOn_counterexCost : StrictConvexOn ℝ Set.univ counterexCost := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hx1_eq : (a • x + b • y).1 0 0 = a * x.1 0 0 + b * y.1 0 0 := rfl
  have hx2_eq : (a • x + b • y).2 0 0 = a * x.2 0 0 + b * y.2 0 0 := rfl
  rw [counterexCost_apply, counterexCost_apply, counterexCost_apply, hx1_eq, hx2_eq]
  simp only [smul_eq_mul]
  have hne : x.1 0 0 ≠ y.1 0 0 ∨ x.2 0 0 ≠ y.2 0 0 := by
    by_contra hnot; push Not at hnot; apply hxy; ext k i <;> fin_cases k <;> fin_cases i
    · exact hnot.1
    · exact hnot.2
  have hb_eq : b = 1 - a := by linarith
  have hdiff : a * ((x.1 0 0) ^ 2 + 1 / 3 * (x.2 0 0) ^ 2) +
        b * ((y.1 0 0) ^ 2 + 1 / 3 * (y.2 0 0) ^ 2) -
      ((a * x.1 0 0 + b * y.1 0 0) ^ 2 + 1 / 3 * (a * x.2 0 0 + b * y.2 0 0) ^ 2) =
      a * b * ((x.1 0 0 - y.1 0 0) ^ 2 + (1 / 3) * (x.2 0 0 - y.2 0 0) ^ 2) := by
    rw [hb_eq]; ring
  have hsq_pos : 0 < (x.1 0 0 - y.1 0 0) ^ 2 + (1 / 3) * (x.2 0 0 - y.2 0 0) ^ 2 := by
    rcases hne with hx1 | hx2
    · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx1), sq_nonneg (x.2 0 0 - y.2 0 0)]
    · linarith [sq_nonneg (x.1 0 0 - y.1 0 0), sq_pos_of_ne_zero (sub_ne_zero.mpr hx2)]
  have hprod : 0 < a * b * ((x.1 0 0 - y.1 0 0) ^ 2 + (1 / 3) * (x.2 0 0 - y.2 0 0) ^ 2) := by
    positivity
  linarith

/-- Convexity of `Papers.arxiv_2207_12517.counterexCost` on `Set.univ`. -/
theorem convexOn_counterexCost : ConvexOn ℝ Set.univ counterexCost :=
  strictConvexOn_counterexCost.convexOn

/-- Continuous piecewise-affine convex state constraint $f(x_+, u) = |x_+| - \frac{3}{2}$. -/
noncomputable def counterexConstraint (traj : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) : ℝ :=
  |traj.1 0 0| - 3 / 2

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexConstraint`. -/
theorem counterexConstraint_def (traj : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    counterexConstraint traj = |traj.1 0 0| - 3 / 2 := rfl
@[simp, grind =] lemma counterexConstraint_apply
    (traj : (Fin 1 → Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    counterexConstraint traj = |traj.1 0 0| - 3 / 2 := rfl

/-- Continuity of `Papers.arxiv_2207_12517.counterexConstraint`. -/
theorem continuous_counterexConstraint : Continuous counterexConstraint := by
  rw [funext counterexConstraint_def]; fun_prop

/-- Convexity of `Papers.arxiv_2207_12517.counterexConstraint` on `Set.univ`. -/
theorem convexOn_counterexConstraint : ConvexOn ℝ Set.univ counterexConstraint := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hx1_eq : (a • x + b • y).1 0 0 = a * x.1 0 0 + b * y.1 0 0 := rfl
  rw [counterexConstraint_apply, counterexConstraint_apply, counterexConstraint_apply, hx1_eq]
  simp only [smul_eq_mul]
  have htri : |a * x.1 0 0 + b * y.1 0 0| ≤ a * |x.1 0 0| + b * |y.1 0 0| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith

/-- The counterexample plant, quadratic cost, and state constraint satisfy
`Papers.arxiv_2207_12517.IsConvexMPCAssumption` for every joint measure on `Bool × (Fin 1 → Fin 1
→ ℝ)`. -/
theorem isConvexMPCAssumption_counterex (P_joint : Measure (Bool × (Fin 1 → Fin 1 → ℝ))) :
    IsConvexMPCAssumption counterexCost counterexConstraint counterexA counterexB counterexX0
      P_joint :=
  isConvexMPCAssumption_of_convexOn convexOn_counterexCost convexOn_counterexConstraint
    counterexA counterexB counterexX0 P_joint

private lemma counterex_policyStateTraj_apply (θ : Bool)
    (π : DisturbanceAffinePolicy 1 1 1) (η : Fin 1 → Fin 1 → ℝ) :
    policyStateTraj (counterexA θ) (counterexB θ) counterexX0 π η 0 0 = π.gamma 0 0 + η 0 0 := by
  rw [policyStateTraj_eq_horizonRolloutState, horizonRolloutState_zero]
  simp [mulVec, dotProduct]

private lemma counterex_tildeJ_eq (θ : Bool) (π : DisturbanceAffinePolicy 1 1 1)
    (η : Fin 1 → Fin 1 → ℝ) :
    tildeJ counterexCost counterexA counterexB counterexX0 π θ η =
      (π.gamma 0 0 + η 0 0) ^ 2 + (1 / 3) * (π.gamma 0 0) ^ 2 := by
  rw [tildeJ_apply, counterexCost_apply]; dsimp only
  rw [counterex_policyStateTraj_apply, DisturbanceAffinePolicy.evalControl_zero]

private lemma counterex_tildef_eq (θ : Bool) (π : DisturbanceAffinePolicy 1 1 1)
    (η : Fin 1 → Fin 1 → ℝ) :
    tildef counterexConstraint counterexA counterexB counterexX0 π θ η =
      |π.gamma 0 0 + η 0 0| - 3 / 2 := by
  rw [tildef_apply, counterexConstraint_apply]; dsimp only
  rw [counterex_policyStateTraj_apply]

/-- Universal multisample feasibility and optimizer uniqueness for the uncertain-dynamics Scenario
Program across the bounded disturbance support $\{(\vartheta, \boldsymbol{\eta}) \mid
|\eta_0| \le 1\}$: for every sample size $M \ge 1$, the zero policy is feasible and
`uncertainScenarioSampleObj` admits a unique minimizer on `uncertainScenarioFeasibleSet`. -/
theorem counterex_uncertainSP_feasible_and_unique {M : ℕ} (hM : 1 ≤ M)
    (ωs : Fin M → Bool × (Fin 1 → Fin 1 → ℝ)) (hsupp : ∀ i : Fin M, |(ωs i).2 0 0| ≤ 1) :
    (0 : DisturbanceAffinePolicy 1 1 1) ∈
      uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs ∧
    ∃! πstar : DisturbanceAffinePolicy 1 1 1,
      πstar ∈ uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB
        counterexX0 ωs ∧
      IsMinOn (uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs)
        (uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs)
        πstar := by
  have h0_feas : (0 : DisturbanceAffinePolicy 1 1 1) ∈
      uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs := by
    intro i; simp only [counterex_tildef_eq, DisturbanceAffinePolicy.zero_gamma, Pi.zero_apply,
      zero_add]; linarith [hsupp i]
  let Iz : Set ℝ := {z : ℝ | ∀ i : Fin M, |z + (ωs i).2 0 0| - 3 / 2 ≤ 0}
  let g : ℝ → ℝ := fun z ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, ((z + (ωs i).2 0 0) ^ 2 + (1 / 3) * z ^ 2)
  have hIz_sub : Iz ⊆ Icc (-5 / 2 : ℝ) (5 / 2) := fun z hz ↦ by
    have i0 : Fin M := ⟨0, hM⟩
    have hη0 := abs_le.mp (hsupp i0)
    have habs : |z + (ωs i0).2 0 0| ≤ 3 / 2 := by linarith [hz i0]
    rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
  have hIz_closed : IsClosed Iz := by
    have heq : Iz = ⋂ i : Fin M, {z : ℝ | |z + (ωs i).2 0 0| - 3 / 2 ≤ 0} := by ext z; simp [Iz]
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const
  have hg_cont : ContinuousOn g Iz := by dsimp only [g]; fun_prop
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    (isCompact_Icc.of_isClosed_subset hIz_closed hIz_sub).exists_isMinOn
      ⟨0, fun i ↦ by simp only [zero_add]; linarith [hsupp i]⟩ hg_cont
  have hmem_iff : ∀ π : DisturbanceAffinePolicy 1 1 1,
      π ∈ uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs ↔
        π.gamma 0 0 ∈ Iz := fun π ↦ by
    simp only [mem_uncertainScenarioFeasibleSet_iff, counterex_tildef_eq, Iz, mem_ofPred_eq]
  have hobj_eq : ∀ π : DisturbanceAffinePolicy 1 1 1,
      uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs π =
        g (π.gamma 0 0) := fun π ↦ by
    simp only [uncertainScenarioSampleObj_apply, counterex_tildeJ_eq, g]
  refine ⟨h0_feas, counterexPolicyOfReal z₀, ?_, ?_⟩
  · refine ⟨(hmem_iff (counterexPolicyOfReal z₀)).mpr hz₀_mem, fun π hπ ↦ ?_⟩
    change uncertainScenarioSampleObj _ _ _ _ _ (counterexPolicyOfReal z₀) ≤
      uncertainScenarioSampleObj _ _ _ _ _ π
    rw [hobj_eq, hobj_eq, counterexPolicyOfReal_gamma]; exact hz₀_min ((hmem_iff π).mp hπ)
  · rintro π₁ ⟨hπ₁_mem, hπ₁_min⟩
    have hz₁_mem : π₁.gamma 0 0 ∈ Iz := (hmem_iff π₁).mp hπ₁_mem
    have hmid_mem : (π₁.gamma 0 0 + z₀) / 2 ∈ Iz := fun i ↦ by
      have hmid_eq : (π₁.gamma 0 0 + z₀) / 2 + (ωs i).2 0 0 =
          (1 / 2) * (π₁.gamma 0 0 + (ωs i).2 0 0) + (1 / 2) * (z₀ + (ωs i).2 0 0) := by ring
      have htri : |(π₁.gamma 0 0 + z₀) / 2 + (ωs i).2 0 0| ≤ 3 / 2 := by
        rw [hmid_eq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]; norm_num; linarith [hz₁_mem i, hz₀_mem i]
      linarith
    have hle_mid : g z₀ ≤ g ((π₁.gamma 0 0 + z₀) / 2) := hz₀_min hmid_mem
    have hle_z0 : g (π₁.gamma 0 0) ≤ g z₀ := by
      have h : uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs π₁ ≤
          uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs
            (counterexPolicyOfReal z₀) :=
        hπ₁_min ((hmem_iff (counterexPolicyOfReal z₀)).mpr hz₀_mem)
      rwa [hobj_eq, hobj_eq, counterexPolicyOfReal_gamma] at h
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hquad : (1 / 2) * g (π₁.gamma 0 0) + (1 / 2) * g z₀ - g ((π₁.gamma 0 0 + z₀) / 2) =
        (1 / 3) * (π₁.gamma 0 0 - z₀) ^ 2 := by
      dsimp only [g]
      have hpt : ∀ i : Fin M,
          (1 / 2) * ((π₁.gamma 0 0 + (ωs i).2 0 0) ^ 2 + (1 / 3) * (π₁.gamma 0 0) ^ 2) +
            (1 / 2) * ((z₀ + (ωs i).2 0 0) ^ 2 + (1 / 3) * z₀ ^ 2) -
            (((π₁.gamma 0 0 + z₀) / 2 + (ωs i).2 0 0) ^ 2 +
              (1 / 3) * ((π₁.gamma 0 0 + z₀) / 2) ^ 2) =
            (1 / 3) * (π₁.gamma 0 0 - z₀) ^ 2 := fun _ ↦ by ring
      have hfactor :
          (1 / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M,
                ((π₁.gamma 0 0 + (ωs i).2 0 0) ^ 2 + (1 / 3) * (π₁.gamma 0 0) ^ 2)) +
              (1 / 2) * ((M : ℝ)⁻¹ * ∑ i : Fin M, ((z₀ + (ωs i).2 0 0) ^ 2 + (1 / 3) * z₀ ^ 2)) -
            (M : ℝ)⁻¹ * ∑ i : Fin M, (((π₁.gamma 0 0 + z₀) / 2 + (ωs i).2 0 0) ^ 2 +
              (1 / 3) * ((π₁.gamma 0 0 + z₀) / 2) ^ 2) =
            (M : ℝ)⁻¹ * ((1 / 2) * ∑ i : Fin M,
                ((π₁.gamma 0 0 + (ωs i).2 0 0) ^ 2 + (1 / 3) * (π₁.gamma 0 0) ^ 2) +
              (1 / 2) * ∑ i : Fin M, ((z₀ + (ωs i).2 0 0) ^ 2 + (1 / 3) * z₀ ^ 2) -
              ∑ i : Fin M, (((π₁.gamma 0 0 + z₀) / 2 + (ωs i).2 0 0) ^ 2 +
                (1 / 3) * ((π₁.gamma 0 0 + z₀) / 2) ^ 2)) := by ring
      rw [hfactor, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hM_ne, one_mul]
    have heq_z : π₁.gamma 0 0 = z₀ := by nlinarith [sq_nonneg (π₁.gamma 0 0 - z₀)]
    rw [← counterexPolicyOfReal_gamma_self π₁, heq_z]

/-- Universal multisample feasibility and optimizer uniqueness for the known-dynamics Scenario
Program across the bounded disturbance support $\{\boldsymbol{\eta} \mid |\eta_0| \le 1\}$ for
every sample size $M \ge 1$. -/
theorem counterex_knownSP_feasible_and_unique {M : ℕ} (hM : 1 ≤ M)
    (ηs : Fin M → Fin 1 → Fin 1 → ℝ) (hsupp : ∀ i : Fin M, |ηs i 0 0| ≤ 1) :
    (0 : DisturbanceAffinePolicy 1 1 1) ∈
      knownScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 true ηs ∧
    ∃! πstar : DisturbanceAffinePolicy 1 1 1,
      πstar ∈ knownScenarioFeasibleSet counterexConstraint counterexA counterexB
        counterexX0 true ηs ∧
      IsMinOn (knownScenarioSampleObj counterexCost counterexA counterexB counterexX0 true ηs)
        (knownScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 true ηs)
        πstar :=
  counterex_uncertainSP_feasible_and_unique hM (fun i ↦ (true, ηs i)) hsupp

private lemma finset_sum_measure_apply {ι Y : Type*} [MeasurableSpace Y]
    (S : Finset ι) (μ : ι → Measure Y) (E : Set Y) :
    (∑ i ∈ S, μ i) E = ∑ i ∈ S, μ i E := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma counterexDisturbanceLaw_eq_sum_dirac :
    counterexDisturbanceLaw = ∑ b : Bool, (2⁻¹ : ℝ≥0∞) • Measure.dirac (counterexNoiseVec b) := by
  ext s hs
  rw [counterexDisturbanceLaw_def, Measure.map_apply measurable_counterexNoiseVec hs,
    ChanceConstrained.fairBoolProb_apply, finset_sum_measure_apply]
  simp only [Fintype.sum_bool, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hf : (counterexNoiseVec ⁻¹' s).indicator 1 false =
      s.indicator (1 : (Fin 1 → Fin 1 → ℝ) → ℝ≥0∞) (counterexNoiseVec false) := rfl
  have ht : (counterexNoiseVec ⁻¹' s).indicator 1 true =
      s.indicator (1 : (Fin 1 → Fin 1 → ℝ) → ℝ≥0∞) (counterexNoiseVec true) := rfl
  rw [hf, ht, add_comm]

private lemma compProd_counterexKernel_eq_sum_dirac :
    ChanceConstrained.fairBoolProb ⊗ₘ counterexKernel =
      ∑ p : Bool × Bool, (4⁻¹ : ℝ≥0∞) • Measure.dirac (p.1, counterexNoiseVec p.2) := by
  ext s hs
  rw [counterexKernel_def, Measure.compProd_const, counterexDisturbanceLaw_eq_sum_dirac,
    ChanceConstrained.fairBoolProb_def, finset_sum_measure_apply]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs]
  rw [Measure.prod_apply hs]
  simp only [add_apply, smul_apply, smul_eq_mul, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac]
  have hsec : ∀ θ b : Bool, Measure.dirac (counterexNoiseVec b) (Prod.mk θ ⁻¹' s) =
      s.indicator 1 (θ, counterexNoiseVec b) := fun θ b ↦ by
    rw [Measure.dirac_apply' _ (measurable_prodMk_left hs)]; rfl
  have hquarter : (2⁻¹ : ℝ≥0∞) * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  simp only [hsec, mul_add, ← mul_assoc, hquarter]; abel

private lemma measure_pi_eq_sum_dirac {α Y : Type*} [Fintype α] [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {c : ℝ≥0∞} {f : α → Y}
    (hμ : μ = ∑ a : α, c • Measure.dirac (f a)) (N : ℕ) :
    Measure.pi (fun _ : Fin N ↦ μ) =
      ∑ ω : Fin N → α, (c ^ N) • Measure.dirac (fun i ↦ f (ω i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ ω : Fin N → α, (c ^ N) * (Set.univ.pi s).indicator 1 (fun i ↦ f (ω i)) =
      ∏ i : Fin N, c * (s i).indicator 1 (f (ω i)) := fun ω ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
    by_cases hmem : (fun i ↦ f (ω i)) ∈ Set.univ.pi s
    · rw [indicator_of_mem hmem, Pi.one_apply, Finset.prod_eq_one]
      exact fun i _ ↦ by rw [indicator_of_mem (hmem i trivial), Pi.one_apply]
    · rw [indicator_of_notMem hmem]; simp only [mem_univ_pi, not_forall] at hmem
      obtain ⟨i₀, hi₀⟩ := hmem
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [indicator_of_notMem hi₀])).symm
  simp_rw [hind]
  rw [← Fintype.prod_sum (fun i a ↦ c * (s i).indicator 1 (f a))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hμ, finset_sum_measure_apply]; simp [smul_apply, Measure.dirac_apply' _ (hs i)]

private lemma measureReal_pi_sum_dirac {α Y : Type*} [Fintype α]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {k : ℝ} (hk : 0 < k) {f : α → Y}
    (hμ : μ = ∑ a : α, ((ENNReal.ofReal k)⁻¹) • Measure.dirac (f a))
    (N : ℕ) (E : Set (Fin N → Y)) :
    (Measure.pi (fun _ : Fin N ↦ μ)).real E =
      (∑ ω : Fin N → α, E.indicator (1 : (Fin N → Y) → ℝ) (fun i ↦ f (ω i))) / k ^ N := by
  classical
  rw [measureReal_def, measure_pi_eq_sum_dirac hμ N, finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply]
  let S : Finset (Fin N → α) := Finset.univ.filter (fun ω ↦ (fun i ↦ f (ω i)) ∈ E)
  have hsum_enn :
      (∑ ω : Fin N → α, ((ENNReal.ofReal k)⁻¹ ^ N) * E.indicator 1 (fun i ↦ f (ω i))) =
        #S • ((ENNReal.ofReal k)⁻¹ ^ N) := by
    rw [← Finset.sum_const, Finset.sum_filter]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : (fun i ↦ f (ω i)) ∈ E <;> simp [hω]
  rw [hsum_enn, ENNReal.toReal_nsmul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hk.le, inv_pow, nsmul_eq_mul, div_eq_mul_inv]; congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : (fun i ↦ f (ω i)) ∈ E <;> simp [hω]

private lemma sum_indicator_eq_card_of_forall {Ω Y : Type*} [Fintype Ω] {E : Set Y}
    {g : Ω → Y} (h : ∀ ω : Ω, g ω ∈ E) :
    ∑ ω : Ω, E.indicator (1 : Y → ℝ) (g ω) = (Fintype.card Ω : ℝ) := by
  have h1 : ∀ ω : Ω, E.indicator (1 : Y → ℝ) (g ω) = 1 := fun ω ↦ indicator_of_mem (h ω) _
  simp [h1]

private lemma sum_indicator_eq_sum_ite {Ω Y : Type*} [Fintype Ω] {E : Set Y} {g : Ω → Y}
    {P : Ω → Prop} [DecidablePred P] (hiff : ∀ ω : Ω, g ω ∈ E ↔ P ω) :
    ∑ ω : Ω, E.indicator (1 : Y → ℝ) (g ω) = ∑ ω : Ω, if P ω then 1 else 0 := by
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : P ω
  · rw [indicator_of_mem ((hiff ω).mpr h), Pi.one_apply]; simp only [h, ↓reduceIte]
  · rw [indicator_of_notMem (mt (hiff ω).mp h)]; simp only [h, ↓reduceIte]

/-- With probability $1$ under the $M$-fold product of
`Papers.arxiv_2207_12517.counterexDisturbanceLaw` ($M \ge
1$), the known-dynamics Scenario Program is feasible at $0$ and admits a unique sample-average
minimizer. -/
theorem measureReal_pi_counterex_knownSP_feasible_and_unique {M : ℕ} (hM : 1 ≤ M) :
    (Measure.pi (fun _ : Fin M ↦ counterexDisturbanceLaw)).real
      {ηs | (0 : DisturbanceAffinePolicy 1 1 1) ∈
          knownScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 true ηs ∧
        ∃! πstar : DisturbanceAffinePolicy 1 1 1,
          πstar ∈ knownScenarioFeasibleSet counterexConstraint counterexA counterexB
            counterexX0 true ηs ∧
          IsMinOn (knownScenarioSampleObj counterexCost counterexA counterexB counterexX0 true ηs)
            (knownScenarioFeasibleSet counterexConstraint counterexA counterexB
              counterexX0 true ηs) πstar} = 1 := by
  have hlaw : counterexDisturbanceLaw =
      ∑ b : Bool, ((ENNReal.ofReal 2)⁻¹) • Measure.dirac (counterexNoiseVec b) := by
    simpa [ENNReal.ofReal_ofNat] using counterexDisturbanceLaw_eq_sum_dirac
  rw [measureReal_pi_sum_dirac (by norm_num : (0 : ℝ) < 2) hlaw M,
    sum_indicator_eq_card_of_forall fun bs ↦
      counterex_knownSP_feasible_and_unique hM _ fun i ↦ by cases bs i <;> simp]
  have hcard : (Fintype.card (Fin M → Bool) : ℝ) = (2 : ℝ) ^ M := by
    simp only [Fintype.card_pi, Finset.prod_const, Fintype.card_bool]
    norm_num
  rw [hcard, div_self (by positivity)]

/-- With probability $1$ under the $M$-fold product of `fairBoolProb ⊗ₘ counterexKernel` ($M \ge
1$), the uncertain-dynamics Scenario Program is feasible at $0$ and admits a unique sample-average
minimizer. -/
theorem measureReal_pi_counterex_uncertainSP_feasible_and_unique {M : ℕ} (hM : 1 ≤ M) :
    (Measure.pi (fun _ : Fin M ↦ (ChanceConstrained.fairBoolProb ⊗ₘ counterexKernel))).real
      {ωs | (0 : DisturbanceAffinePolicy 1 1 1) ∈
          uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs ∧
        ∃! πstar : DisturbanceAffinePolicy 1 1 1,
          πstar ∈ uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB
            counterexX0 ωs ∧
          IsMinOn (uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs)
            (uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB
              counterexX0 ωs) πstar} = 1 := by
  have hlaw : ChanceConstrained.fairBoolProb ⊗ₘ counterexKernel =
      ∑ p : Bool × Bool, ((ENNReal.ofReal 4)⁻¹) • Measure.dirac (p.1, counterexNoiseVec p.2) := by
    have h4 : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h4]; exact compProd_counterexKernel_eq_sum_dirac
  rw [measureReal_pi_sum_dirac (by norm_num : (0 : ℝ) < 4) hlaw M,
    sum_indicator_eq_card_of_forall fun ps ↦
      counterex_uncertainSP_feasible_and_unique hM _ fun i ↦ by cases (ps i).2 <;> simp]
  have hcard : (Fintype.card (Fin M → Bool × Bool) : ℝ) = (4 : ℝ) ^ M := by
    simp only [Fintype.card_pi, Finset.prod_const, Fintype.card_prod, Fintype.card_bool]
    norm_num
  rw [hcard, div_self (by positivity)]

/-- Closed-form unique two-sample optimizer $\pi^* = -\frac{3}{8}(\eta_0 + \eta_1)$ of the scalar
counterexample Scenario Program. -/
noncomputable def counterexTwoSamplePolicy (b₀ b₁ : Bool) : DisturbanceAffinePolicy 1 1 1 :=
  counterexPolicyOfReal
    (-(3 / 8) * (ChanceConstrained.boolSign b₀ + ChanceConstrained.boolSign b₁))

/-- Definitional formula for `Papers.arxiv_2207_12517.counterexTwoSamplePolicy`. -/
theorem counterexTwoSamplePolicy_def (b₀ b₁ : Bool) :
    counterexTwoSamplePolicy b₀ b₁ =
      counterexPolicyOfReal
        (-(3 / 8) * (ChanceConstrained.boolSign b₀ + ChanceConstrained.boolSign b₁)) := rfl

private lemma isMinOn_iff_eq_counterexTwoSamplePolicy
    (θ₀ θ₁ b₀ b₁ : Bool) (π : DisturbanceAffinePolicy 1 1 1) :
    let ωs : Fin 2 → Bool × (Fin 1 → Fin 1 → ℝ) :=
      fun i ↦ if i = 0 then (θ₀, counterexNoiseVec b₀) else (θ₁, counterexNoiseVec b₁)
    (π ∈ uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs ∧
      IsMinOn (uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs)
        (uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs)
        π) ↔
      π = counterexTwoSamplePolicy b₀ b₁ := by
  intro ωs
  have hω0 : ωs 0 = (θ₀, counterexNoiseVec b₀) := rfl
  have hω1 : ωs 1 = (θ₁, counterexNoiseVec b₁) := rfl
  have hfeas_star : counterexTwoSamplePolicy b₀ b₁ ∈
      uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs := by
    intro i; fin_cases i <;>
      simp only [ωs, Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, ↓reduceIte,
        counterex_tildef_eq, counterexTwoSamplePolicy_def, counterexPolicyOfReal_gamma,
        counterexNoiseVec_apply] <;>
      cases b₀ <;> cases b₁ <;> simp <;> norm_num
  have hdiff : ∀ q : DisturbanceAffinePolicy 1 1 1,
      uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs q -
        uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs
          (counterexTwoSamplePolicy b₀ b₁) =
        (4 / 3) * (q.gamma 0 0 - (counterexTwoSamplePolicy b₀ b₁).gamma 0 0) ^ 2 := fun q ↦ by
    rw [uncertainScenarioSampleObj_apply, uncertainScenarioSampleObj_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hω0, hω1]
    simp only [counterex_tildeJ_eq, counterexTwoSamplePolicy_def, counterexPolicyOfReal_gamma,
      counterexNoiseVec_apply]
    cases b₀ <;> cases b₁ <;> simp <;> ring
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, ?_⟩
  · have hle : uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs π ≤
        uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs
          (counterexTwoSamplePolicy b₀ b₁) := hmin hfeas_star
    have heq_z : π.gamma 0 0 = (counterexTwoSamplePolicy b₀ b₁).gamma 0 0 := by
      nlinarith [hdiff π, sq_nonneg (π.gamma 0 0 - (counterexTwoSamplePolicy b₀ b₁).gamma 0 0)]
    rw [← counterexPolicyOfReal_gamma_self π,
      ← counterexPolicyOfReal_gamma_self (counterexTwoSamplePolicy b₀ b₁), heq_z]
  · rintro rfl; refine ⟨hfeas_star, fun q _ ↦ ?_⟩
    change uncertainScenarioSampleObj _ _ _ _ _ (counterexTwoSamplePolicy b₀ b₁) ≤
      uncertainScenarioSampleObj _ _ _ _ _ q
    linarith [hdiff q, sq_nonneg (q.gamma 0 0 - (counterexTwoSamplePolicy b₀ b₁).gamma 0 0)]

private lemma counterexDisturbanceLaw_real_twoSamplePolicy (θ b₀ b₁ : Bool) :
    counterexDisturbanceLaw.real
        {η : Fin 1 → Fin 1 → ℝ | tildef counterexConstraint counterexA counterexB counterexX0
          (counterexTwoSamplePolicy b₀ b₁) θ η ≤ 0} =
      if b₀ = b₁ then 1 / 2 else 1 := by
  simp_rw [counterex_tildef_eq, counterexTwoSamplePolicy_def, counterexPolicyOfReal_gamma]
  rw [measureReal_def, counterexDisturbanceLaw_eq_sum_dirac, finset_sum_measure_apply]
  simp only [Fintype.sum_bool, smul_apply, smul_eq_mul, Measure.dirac_apply]
  have hhalf : (2⁻¹ : ℝ≥0∞).toReal = (1 : ℝ) / 2 := by rw [ENNReal.toReal_inv]; norm_num
  have hone : (2⁻¹ + 2⁻¹ : ℝ≥0∞).toReal = 1 := by
    rw [ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]
  cases b₀ <;> cases b₁
  · simp only [ChanceConstrained.boolSign_false, indicator_apply]
    norm_num [hhalf]
  · simp only [ChanceConstrained.boolSign_false, ChanceConstrained.boolSign_true, indicator_apply]
    norm_num [hone]
  · simp only [ChanceConstrained.boolSign_true, ChanceConstrained.boolSign_false, indicator_apply]
    norm_num [hone]
  · simp only [ChanceConstrained.boolSign_true, indicator_apply]
    norm_num [hhalf]

/-- **Sample-average counterexample for known-dynamics Scenario MPC** (`N = 2, d = 1,
\varepsilon_1 = 2 / 5, \beta = 9 / 25`): although every standing convexity and realizability
assumption as well as multisample feasibility and optimizer uniqueness hold across the disturbance
support and `scenarioBinomialTail 2 1 (2 / 5) = 9 / 25 ≤ β`, the probability that the unique
sample-average optimizer of `knownScenarioSampleObj` over `knownScenarioFeasibleSet` satisfies
`Papers.arxiv_2207_12517.IsKnownDynamicsCCFeasible` is `1 / 2 < 1 - 9 / 25`, whereas the `(d + 1)
= 2`-dimensional
epigraph binomial bound `1 - 21 / 25 ≤ 1 / 2` holds. -/
theorem counterexample_theorem1_sampleAverage :
    let P_sample := Measure.pi (fun _ : Fin 2 ↦ counterexDisturbanceLaw)
    let Good : Set (Fin 2 → Fin 1 → Fin 1 → ℝ) :=
      {ηs | ∃ πstar,
        πstar ∈ knownScenarioFeasibleSet counterexConstraint counterexA counterexB
          counterexX0 true ηs ∧
        IsMinOn (knownScenarioSampleObj counterexCost counterexA counterexB counterexX0 true ηs)
          (knownScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 true ηs)
          πstar ∧
        IsKnownDynamicsCCFeasible counterexConstraint counterexA counterexB counterexX0 true
          counterexDisturbanceLaw (2 / 5) πstar}
    Module.finrank ℝ (DisturbanceAffinePolicy 1 1 1) = 1 ∧
    ChanceConstrained.scenarioBinomialTail 2 1 (2 / 5) = 9 / 25 ∧
    ChanceConstrained.scenarioBinomialTail 2 1 (2 / 5) ≤ (9 / 25 : ℝ) ∧
    P_sample.real Good = 1 / 2 ∧
    P_sample.real Good < 1 - (9 / 25 : ℝ) ∧
    1 - ChanceConstrained.scenarioBinomialTail 2 2 (2 / 5) ≤ P_sample.real Good := by
  intro P_sample Good
  have hB21 : ChanceConstrained.scenarioBinomialTail 2 1 (2 / 5) = 9 / 25 := by
    simp only [ChanceConstrained.scenarioBinomialTail_def, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]; norm_num
  have hB22 : ChanceConstrained.scenarioBinomialTail 2 2 (2 / 5) = 21 / 25 := by
    rw [ChanceConstrained.scenarioBinomialTail_succ_right, hB21]; norm_num
  have hlaw : counterexDisturbanceLaw =
      ∑ b : Bool, ((ENNReal.ofReal 2)⁻¹) • Measure.dirac (counterexNoiseVec b) := by
    simpa [ENNReal.ofReal_ofNat] using counterexDisturbanceLaw_eq_sum_dirac
  have hprob : P_sample.real Good = 1 / 2 := by
    dsimp only [P_sample]
    rw [measureReal_pi_sum_dirac (by norm_num : (0 : ℝ) < 2) hlaw 2 Good]
    have hmem : ∀ bs : Fin 2 → Bool,
        (fun i ↦ counterexNoiseVec (bs i)) ∈ Good ↔ bs 0 ≠ bs 1 := fun bs ↦ by
      simp only [Good, mem_ofPred_eq, ← uncertainScenarioFeasibleSet_const_fst,
        ← uncertainScenarioSampleObj_const_fst]
      have hω : (fun i : Fin 2 ↦ (true, counterexNoiseVec (bs i))) =
          fun i : Fin 2 ↦ if i = 0 then (true, counterexNoiseVec (bs 0))
            else (true, counterexNoiseVec (bs 1)) := by ext i <;> fin_cases i <;> simp
      rw [hω]; simp_rw [← and_assoc,
        isMinOn_iff_eq_counterexTwoSamplePolicy true true (bs 0) (bs 1),
        exists_eq_left, isKnownDynamicsCCFeasible_iff,
        counterexDisturbanceLaw_real_twoSamplePolicy]
      by_cases heq : bs 0 = bs 1 <;> simp [heq] <;> norm_num
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2, invFun := fun bs ↦ (bs 0, bs 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun bs ↦ funext fun i ↦ by fin_cases i <;> simp }
    rw [sum_indicator_eq_sum_ite hmem, ← e.sum_comp]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
      Fin.one_eq_zero_iff, ne_eq]; norm_num
  refine ⟨finrank_counterexPolicySpace, hB21, by linarith, hprob, by linarith, ?_⟩
  rw [hB22, hprob]; norm_num

/-- **Sample-average counterexample for uncertain-dynamics Scenario MPC** (`N = 2, d = 1,
\varepsilon_1 = 9 / 20, \varepsilon_2 = 8 / 9, \beta = 9 / 25`): although `counterexA` is
non-constant on `Bool`, every standing assumption and multisample feasibility and optimizer
uniqueness hold, and `scenarioBinomialTail 2 1 ((9 / 20) * (8 / 9)) = 9 / 25 ≤ β`, the probability
under `(fairBoolProb ⊗ₘ counterexKernel)^2` that the unique sample-average optimizer of
`uncertainScenarioSampleObj` over `uncertainScenarioFeasibleSet` satisfies
`Papers.arxiv_2207_12517.IsNestedDynamicsCCFeasible` is `1 / 2 < 1 - 9 / 25`, whereas the `(d + 1)
=
2`-dimensional epigraph binomial bound holds. -/
theorem counterexample_theorem2_sampleAverage :
    let P_sample := Measure.pi (fun _ : Fin 2 ↦ (ChanceConstrained.fairBoolProb ⊗ₘ counterexKernel))
    let Good : Set (Fin 2 → Bool × (Fin 1 → Fin 1 → ℝ)) :=
      {ωs | ∃ πstar,
        πstar ∈ uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB
          counterexX0 ωs ∧
        IsMinOn (uncertainScenarioSampleObj counterexCost counterexA counterexB counterexX0 ωs)
          (uncertainScenarioFeasibleSet counterexConstraint counterexA counterexB counterexX0 ωs)
          πstar ∧
        IsNestedDynamicsCCFeasible counterexConstraint counterexA counterexB counterexX0
          ChanceConstrained.fairBoolProb counterexKernel (9 / 20) (8 / 9) πstar}
    counterexA true ≠ counterexA false ∧
    Module.finrank ℝ (DisturbanceAffinePolicy 1 1 1) = 1 ∧
    ChanceConstrained.scenarioBinomialTail 2 1 ((9 / 20) * (8 / 9)) = 9 / 25 ∧
    ChanceConstrained.scenarioBinomialTail 2 1 ((9 / 20) * (8 / 9)) ≤ (9 / 25 : ℝ) ∧
    P_sample.real Good = 1 / 2 ∧
    P_sample.real Good < 1 - (9 / 25 : ℝ) ∧
    1 - ChanceConstrained.scenarioBinomialTail 2 2 ((9 / 20) * (8 / 9)) ≤ P_sample.real Good := by
  intro P_sample Good
  have hprod_eps : (9 / 20 : ℝ) * (8 / 9) = 2 / 5 := by norm_num
  have hB21 : ChanceConstrained.scenarioBinomialTail 2 1 ((9 / 20) * (8 / 9)) = 9 / 25 := by
    rw [hprod_eps]
    simp only [ChanceConstrained.scenarioBinomialTail_def, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]; norm_num
  have hB22 : ChanceConstrained.scenarioBinomialTail 2 2 ((9 / 20) * (8 / 9)) = 21 / 25 := by
    rw [hprod_eps, ChanceConstrained.scenarioBinomialTail_succ_right]
    rw [hprod_eps] at hB21; rw [hB21]; norm_num
  have hlaw : ChanceConstrained.fairBoolProb ⊗ₘ counterexKernel =
      ∑ p : Bool × Bool, ((ENNReal.ofReal 4)⁻¹) • Measure.dirac (p.1, counterexNoiseVec p.2) := by
    have h4 : ENNReal.ofReal 4 = 4 := by norm_num
    rw [h4]; exact compProd_counterexKernel_eq_sum_dirac
  have hprob : P_sample.real Good = 1 / 2 := by
    dsimp only [P_sample]
    rw [measureReal_pi_sum_dirac (by norm_num : (0 : ℝ) < 4) hlaw 2 Good]
    have hmem : ∀ ps : Fin 2 → Bool × Bool,
        (fun i ↦ ((ps i).1, counterexNoiseVec (ps i).2)) ∈ Good ↔ (ps 0).2 ≠ (ps 1).2 := fun ps ↦ by
      simp only [Good, mem_ofPred_eq]
      have hω : (fun i : Fin 2 ↦ ((ps i).1, counterexNoiseVec (ps i).2)) =
          fun i : Fin 2 ↦ if i = 0 then ((ps 0).1, counterexNoiseVec (ps 0).2)
            else ((ps 1).1, counterexNoiseVec (ps 1).2) := by ext i <;> fin_cases i <;> simp
      rw [hω]; simp_rw [← and_assoc,
        isMinOn_iff_eq_counterexTwoSamplePolicy (ps 0).1 (ps 1).1 (ps 0).2 (ps 1).2,
        exists_eq_left, isNestedDynamicsCCFeasible_iff, counterexKernel_apply,
        counterexDisturbanceLaw_real_twoSamplePolicy, ChanceConstrained.fairBoolProb_real_apply]
      by_cases heq : (ps 0).2 = (ps 1).2 <;> simp [heq, indicator_apply] <;> norm_num
    let e : (Bool × Bool) × (Bool × Bool) ≃ (Fin 2 → Bool × Bool) :=
      { toFun := fun q i ↦ if i = 0 then q.1 else q.2, invFun := fun ps ↦ (ps 0, ps 1)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun ps ↦ funext fun i ↦ by fin_cases i <;> simp }
    rw [sum_indicator_eq_sum_ite hmem, ← e.sum_comp]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte,
      Fin.one_eq_zero_iff, ne_eq]; norm_num
  refine ⟨counterexA_true_ne_false, finrank_counterexPolicySpace, hB21, by linarith, hprob,
    by linarith, ?_⟩
  rw [hB22, hprob]; norm_num

end SampleAverageCounterexamples

end Papers.arxiv_2207_12517
