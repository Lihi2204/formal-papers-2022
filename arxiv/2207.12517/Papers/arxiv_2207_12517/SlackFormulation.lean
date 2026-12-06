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

public import Papers.arxiv_2207_12517.IdentificationBootstrap
public import Mathlib.Analysis.Convex.Mul

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Soft-Constrained Slack Scenario Formulation and Benchmark Plant Primitives

This module formalizes the soft-constrained slack scenario program together with the benchmark
plant state, trajectory cost, state constraints, and symmetric uniform disturbance law from
Section V of Francesco Micheli and John Lygeros, *Scenario-based Stochastic MPC for systems with
uncertain dynamics* (`arXiv:2207.12517v1`).

1. **Soft-constrained slack scenario formulation**:
   closed convex domain `Papers.arxiv_2207_12517.slackPolicyDomain`, exact decision-variable
   dimensions
   `Papers.arxiv_2207_12517.finrank_slackPolicySpace` ($m T + m n \frac{(T - 1) T}{2} + 1$),
   `Papers.arxiv_2207_12517.finrank_benchmarkPolicySpace` ($25$), and
   `Papers.arxiv_2207_12517.finrank_benchmarkSlackPolicySpace`
   ($26$), relaxed constraint `Papers.arxiv_2207_12517.slackTildef`, penalized objective
   `Papers.arxiv_2207_12517.slackPenalizedObj`, and universal multisample feasibility with unique
   global
   minimization `Papers.arxiv_2207_12517.existsUnique_isMinOn_slackPenalizedObj`.
2. **Concrete benchmark plant, trajectory cost, state constraints, and disturbance laws**:
   benchmark initial state `Papers.arxiv_2207_12517.benchmarkInitialState`, slack penalty weight
   `Papers.arxiv_2207_12517.benchmarkSlackWeight`, quadratic trajectory cost
   `Papers.arxiv_2207_12517.quadraticTrajectoryCost` and
   `Papers.arxiv_2207_12517.benchmarkQuadraticCost`, state constraint
   `Papers.arxiv_2207_12517.benchmarkStepViolation` and
   `Papers.arxiv_2207_12517.benchmarkStateConstraint`, symmetric uniform interval probability law
   `Papers.arxiv_2207_12517.symmIntervalProb` with zero mean and variance $a^2 / 3$, and benchmark
   disturbance laws
   `Papers.arxiv_2207_12517.benchmarkDisturbanceStepLaw` and
   `Papers.arxiv_2207_12517.benchmarkDisturbanceHorizonLaw`.

## Main declarations

- `Papers.arxiv_2207_12517.slackPolicyDomain`,
  `Papers.arxiv_2207_12517.isClosed_slackPolicyDomain`,
  `Papers.arxiv_2207_12517.convex_slackPolicyDomain`,
  `Papers.arxiv_2207_12517.finrank_slackPolicySpace`,
  `Papers.arxiv_2207_12517.finrank_benchmarkPolicySpace`,
  `Papers.arxiv_2207_12517.finrank_benchmarkSlackPolicySpace`.
- `Papers.arxiv_2207_12517.slackTildef`, `Papers.arxiv_2207_12517.continuous_slackTildef`,
  `Papers.arxiv_2207_12517.convexOn_slackTildef`,
  `Papers.arxiv_2207_12517.measurable_slackTildef`, `Papers.arxiv_2207_12517.slackPenalizedObj`,
  `Papers.arxiv_2207_12517.continuous_slackPenalizedObj`,
  `Papers.arxiv_2207_12517.convexOn_slackPenalizedObj`,
  `Papers.arxiv_2207_12517.existsUnique_isMinOn_slackPenalizedObj`.
- `Papers.arxiv_2207_12517.benchmarkInitialState`,
  `Papers.arxiv_2207_12517.benchmarkSlackWeight`,
  `Papers.arxiv_2207_12517.quadraticTrajectoryCost`,
  `Papers.arxiv_2207_12517.benchmarkQuadraticCost`,
  `Papers.arxiv_2207_12517.benchmarkStepViolation`,
  `Papers.arxiv_2207_12517.benchmarkStateConstraint`,
  `Papers.arxiv_2207_12517.benchmarkStateConstraint_le_zero_iff`.
- `Papers.arxiv_2207_12517.symmIntervalProb`,
  `Papers.arxiv_2207_12517.instIsProbabilityMeasureSymmIntervalProb`,
  `Papers.arxiv_2207_12517.integral_id_symmIntervalProb`,
  `Papers.arxiv_2207_12517.integral_sq_symmIntervalProb`,
  `Papers.arxiv_2207_12517.benchmarkDisturbanceStepLaw`,
  `Papers.arxiv_2207_12517.benchmarkDisturbanceHorizonLaw`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section V, soft-constrained slack reformulation $f(\boldsymbol{x}_+,
  \boldsymbol{u}) \le \sigma$ with linear penalty $10^5 \sigma$ and decision dimension
  $d = 26 = 25 + 1$:
  `Papers.arxiv_2207_12517.slackPolicyDomain`,
  `Papers.arxiv_2207_12517.finrank_slackPolicySpace`,
  `Papers.arxiv_2207_12517.finrank_benchmarkPolicySpace`,
  `Papers.arxiv_2207_12517.finrank_benchmarkSlackPolicySpace`,
  `Papers.arxiv_2207_12517.slackTildef`, `Papers.arxiv_2207_12517.slackPenalizedObj`,
  `Papers.arxiv_2207_12517.existsUnique_isMinOn_slackPenalizedObj`.
- Section V, initial state
  $x_0 = [0.6, 0]^\top$, horizon $T = 5$, disturbance $\eta_k \sim \mathcal{U}[-0.02, +0.02]$,
  weighting matrices $Q = I_{2T}$ and $R = 0.1 I_T$, and constraint
  $f(\boldsymbol{x}_+, \boldsymbol{u}) = \max([0.5 - \boldsymbol{x}_+^{(1)},
  -\boldsymbol{x}_+^{(2)}]^\top) \le 0$:
  `Papers.arxiv_2207_12517.benchmarkInitialState`,
  `Papers.arxiv_2207_12517.benchmarkSlackWeight`,
  `Papers.arxiv_2207_12517.quadraticTrajectoryCost`,
  `Papers.arxiv_2207_12517.benchmarkQuadraticCost`,
  `Papers.arxiv_2207_12517.benchmarkStepViolation`,
  `Papers.arxiv_2207_12517.benchmarkStateConstraint`,
  `Papers.arxiv_2207_12517.symmIntervalProb`,
  `Papers.arxiv_2207_12517.benchmarkDisturbanceStepLaw`,
  `Papers.arxiv_2207_12517.benchmarkDisturbanceHorizonLaw`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

/-! ### 1. Soft-constrained slack scenario formulation -/

section SlackFormulation

/-- Nonnegative-slack decision-variable domain $\mathcal{D}_{\mathrm{slack}} =
\mathrm{DisturbanceAffinePolicy}(m, n, T) \times [0, \infty)$ for the soft-constrained scenario
program. -/
def slackPolicyDomain (m n T : ℕ) : Set (DisturbanceAffinePolicy m n T × ℝ) :=
  Set.univ ×ˢ Set.Ici (0 : ℝ)

/-- Definitional formula for `Papers.arxiv_2207_12517.slackPolicyDomain`. -/
theorem slackPolicyDomain_def (m n T : ℕ) :
    slackPolicyDomain m n T = Set.univ ×ˢ Set.Ici (0 : ℝ) := rfl

@[simp, grind =] lemma mem_slackPolicyDomain_iff {m n T : ℕ}
    {z : DisturbanceAffinePolicy m n T × ℝ} :
    z ∈ slackPolicyDomain m n T ↔ 0 ≤ z.2 := by
  simp [slackPolicyDomain_def]

/-- `Papers.arxiv_2207_12517.slackPolicyDomain m n T` is a closed subset of
`DisturbanceAffinePolicy m n T × ℝ`. -/
theorem isClosed_slackPolicyDomain (m n T : ℕ) : IsClosed (slackPolicyDomain m n T) :=
  isClosed_univ.prod isClosed_Ici

/-- `Papers.arxiv_2207_12517.slackPolicyDomain m n T` is convex over $\mathbb{R}$. -/
theorem convex_slackPolicyDomain (m n T : ℕ) : Convex ℝ (slackPolicyDomain m n T) :=
  convex_univ.prod (convex_Ici (0 : ℝ))

/-- Exact real vector-space dimension of `DisturbanceAffinePolicy m n T × ℝ`, equal to
$m T + m n \frac{(T - 1) T}{2} + 1$. -/
theorem finrank_slackPolicySpace (m n T : ℕ) :
    Module.finrank ℝ (DisturbanceAffinePolicy m n T × ℝ) =
      m * T + m * n * ((T - 1) * T / 2) + 1 := by
  rw [Module.finrank_prod, finrank_disturbanceAffinePolicy, Module.finrank_self]

/-- Decision-variable dimension of the benchmark disturbance-affine policy space
`DisturbanceAffinePolicy 1 2 5` ($d_{\pi} = 25$). -/
theorem finrank_benchmarkPolicySpace :
    Module.finrank ℝ (DisturbanceAffinePolicy 1 2 5) = 25 := by
  rw [finrank_disturbanceAffinePolicy]

/-- Total decision-variable dimension of the benchmark slack policy space
`DisturbanceAffinePolicy 1 2 5 × ℝ` ($d = 25 + 1 = 26$). -/
theorem finrank_benchmarkSlackPolicySpace :
    Module.finrank ℝ (DisturbanceAffinePolicy 1 2 5 × ℝ) = 26 := by
  rw [finrank_slackPolicySpace]

variable {Θ : Type*} {m n T : ℕ}

/-- Soft-constrained policy-space constraint function
$\tilde{f}_{\mathrm{slack}}(f, A, B, x_\tau, (\pi, \sigma), \vartheta, \boldsymbol{\eta}) =
\tilde{f}(f, A, B, x_\tau, \pi, \vartheta, \boldsymbol{\eta}) - \sigma$. -/
def slackTildef (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (z : DisturbanceAffinePolicy m n T × ℝ) (θ : Θ)
    (η : Fin T → Fin n → ℝ) : ℝ :=
  tildef f A B x_τ z.1 θ η - z.2

/-- Definitional formula for `Papers.arxiv_2207_12517.slackTildef`. -/
theorem slackTildef_def (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (z : DisturbanceAffinePolicy m n T × ℝ) (θ : Θ)
    (η : Fin T → Fin n → ℝ) :
    slackTildef f A B x_τ z θ η = tildef f A B x_τ z.1 θ η - z.2 := rfl

@[simp, grind =] lemma slackTildef_apply (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (z : DisturbanceAffinePolicy m n T × ℝ) (θ : Θ)
    (η : Fin T → Fin n → ℝ) :
    slackTildef f A B x_τ z θ η = tildef f A B x_τ z.1 θ η - z.2 := rfl

/-- Continuity of `z ↦ slackTildef f A B x_τ z θ η` when `f` is continuous. -/
theorem continuous_slackTildef {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hf : Continuous f) (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    Continuous fun z : DisturbanceAffinePolicy m n T × ℝ ↦ slackTildef f A B x_τ z θ η := by
  have htildef : Continuous fun π : DisturbanceAffinePolicy m n T ↦ tildef f A B x_τ π θ η := by
    rw [tildef_eq_comp_policyTrajAffineMap]
    exact hf.comp (continuous_policyTrajAffineMap (A θ) (B θ) x_τ η)
  exact (htildef.comp continuous_fst).sub continuous_snd

/-- Convexity of `z ↦ slackTildef f A B x_τ z θ η` on `Set.univ` when `f` is convex on
`Set.univ`. -/
theorem convexOn_slackTildef {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (A : Θ → Matrix (Fin n) (Fin n) ℝ)
    (B : Θ → Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) (θ : Θ) (η : Fin T → Fin n → ℝ) :
    ConvexOn ℝ Set.univ
      fun z : DisturbanceAffinePolicy m n T × ℝ ↦ slackTildef f A B x_τ z θ η := by
  have h1 : ConvexOn ℝ Set.univ
      fun z : DisturbanceAffinePolicy m n T × ℝ ↦ tildef f A B x_τ z.1 θ η :=
    (convexOn_tildef_of_convexOn hf A B x_τ θ η).comp_linearMap
      (LinearMap.fst ℝ (DisturbanceAffinePolicy m n T) ℝ)
  have h2 : ConvexOn ℝ Set.univ fun z : DisturbanceAffinePolicy m n T × ℝ ↦ -z.2 :=
    (-LinearMap.snd ℝ (DisturbanceAffinePolicy m n T) ℝ).convexOn convex_univ
  refine (h1.add h2).congr fun z _ ↦ ?_
  change tildef f A B x_τ z.1 θ η + (-z.2) = slackTildef f A B x_τ z θ η
  rw [slackTildef_def, sub_eq_add_neg]

private lemma measurable_ltiDisturbanceRollout [MeasurableSpace Θ]
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Measurable A) (hB : Measurable B) (x_τ : Fin n → ℝ)
    (u : (Fin T → Fin n → ℝ) → ℕ → Fin m → ℝ)
    (hu : ∀ t : ℕ, Measurable fun η : Fin T → Fin n → ℝ ↦ u η t)
    (η_ext : (Fin T → Fin n → ℝ) → ℕ → Fin n → ℝ)
    (hη : ∀ t : ℕ, Measurable fun η : Fin T → Fin n → ℝ ↦ η_ext η t) :
    ∀ k : ℕ, Measurable fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
      ltiDisturbanceRollout (A ξ.1) (B ξ.1) x_τ (u ξ.2) (η_ext ξ.2) k
  | 0 => by simp only [ltiDisturbanceRollout_zero]; exact measurable_const
  | k + 1 => by
    refine Measurable.of_eval fun i ↦ ?_
    have hk := measurable_ltiDisturbanceRollout hA hB x_τ u hu η_ext hη k
    have heq : (fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
        ltiDisturbanceRollout (A ξ.1) (B ξ.1) x_τ (u ξ.2) (η_ext ξ.2) (k + 1) i) =
        fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
          (∑ j : Fin n, A ξ.1 i j *
            ltiDisturbanceRollout (A ξ.1) (B ξ.1) x_τ (u ξ.2) (η_ext ξ.2) k j) +
          (∑ r : Fin m, B ξ.1 i r * u ξ.2 k r) + η_ext ξ.2 k i := by
      ext ξ
      simp [ltiDisturbanceRollout_succ, ltiDisturbanceStep_apply, mulVec, dotProduct]
    rw [heq]
    have hAx : Measurable fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
        ∑ j : Fin n, A ξ.1 i j *
          ltiDisturbanceRollout (A ξ.1) (B ξ.1) x_τ (u ξ.2) (η_ext ξ.2) k j :=
      Finset.measurable_fun_sum Finset.univ fun j _ ↦
        (hA.comp measurable_fst).eval_matrix.mul ((measurable_pi_apply j).comp hk)
    have hBu : Measurable fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
        ∑ r : Fin m, B ξ.1 i r * u ξ.2 k r :=
      Finset.measurable_fun_sum Finset.univ fun r _ ↦
        (hB.comp measurable_fst).eval_matrix.mul
          (((measurable_pi_apply r).comp (hu k)).comp measurable_snd)
    have hw : Measurable fun ξ : Θ × (Fin T → Fin n → ℝ) ↦ η_ext ξ.2 k i :=
      ((measurable_pi_apply i).comp (hη k)).comp measurable_snd
    exact (hAx.add hBu).add hw

/-- Joint measurability of `(θ, η) ↦ slackTildef f A B x_τ z θ η` when `f`, `A`, and `B` are
measurable. -/
theorem measurable_slackTildef [MeasurableSpace Θ]
    {f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ} (hf : Measurable f)
    {A : Θ → Matrix (Fin n) (Fin n) ℝ} {B : Θ → Matrix (Fin n) (Fin m) ℝ}
    (hA : Measurable A) (hB : Measurable B) (x_τ : Fin n → ℝ)
    (z : DisturbanceAffinePolicy m n T × ℝ) :
    Measurable fun ξ : Θ × (Fin T → Fin n → ℝ) ↦ slackTildef f A B x_τ z ξ.1 ξ.2 := by
  have hctrl : Measurable fun η : Fin T → Fin n → ℝ ↦ z.1.evalControl η :=
    (LinearMap.continuous_of_finiteDimensional z.1.evalGain).measurable.const_add z.1.gamma
  let uext : (Fin T → Fin n → ℝ) → ℕ → Fin m → ℝ := fun η t ↦
    if ht : t < T then z.1.evalControl η ⟨t, ht⟩ else 0
  let ηext : (Fin T → Fin n → ℝ) → ℕ → Fin n → ℝ := fun η t ↦
    if ht : t < T then η ⟨t, ht⟩ else 0
  have hu : ∀ t : ℕ, Measurable fun η : Fin T → Fin n → ℝ ↦ uext η t := fun t ↦ by
    dsimp only [uext]
    split_ifs with ht
    · exact (measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp hctrl
    · exact measurable_const
  have hη : ∀ t : ℕ, Measurable fun η : Fin T → Fin n → ℝ ↦ ηext η t := fun t ↦ by
    dsimp only [ηext]
    split_ifs with ht
    · exact measurable_pi_apply (⟨t, ht⟩ : Fin T)
    · exact measurable_const
  have htraj : Measurable fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
      policyStateTraj (A ξ.1) (B ξ.1) x_τ z.1 ξ.2 := by
    refine Measurable.of_eval fun k ↦ ?_
    have heq : (fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
        policyStateTraj (A ξ.1) (B ξ.1) x_τ z.1 ξ.2 k) =
        fun ξ : Θ × (Fin T → Fin n → ℝ) ↦
          ltiDisturbanceRollout (A ξ.1) (B ξ.1) x_τ (uext ξ.2) (ηext ξ.2) ((k : ℕ) + 1) := by
      ext ξ i
      rw [policyStateTraj_eq_horizonRolloutState, horizonRolloutState_apply]
    rw [heq]
    exact measurable_ltiDisturbanceRollout hA hB x_τ uext hu ηext hη ((k : ℕ) + 1)
  exact (hf.comp (htraj.prodMk (hctrl.comp measurable_snd))).sub measurable_const

/-- Penalized slack objective $J_0(\pi) + \rho \sigma$ for $z = (\pi, \sigma)$. -/
def slackPenalizedObj (J₀ : DisturbanceAffinePolicy m n T → ℝ) (ρ : ℝ)
    (z : DisturbanceAffinePolicy m n T × ℝ) : ℝ :=
  J₀ z.1 + ρ * z.2

/-- Definitional formula for `Papers.arxiv_2207_12517.slackPenalizedObj`. -/
theorem slackPenalizedObj_def (J₀ : DisturbanceAffinePolicy m n T → ℝ) (ρ : ℝ)
    (z : DisturbanceAffinePolicy m n T × ℝ) :
    slackPenalizedObj J₀ ρ z = J₀ z.1 + ρ * z.2 := rfl

@[simp, grind =] lemma slackPenalizedObj_apply (J₀ : DisturbanceAffinePolicy m n T → ℝ) (ρ : ℝ)
    (z : DisturbanceAffinePolicy m n T × ℝ) :
    slackPenalizedObj J₀ ρ z = J₀ z.1 + ρ * z.2 := rfl

/-- Continuity of `Papers.arxiv_2207_12517.slackPenalizedObj J₀ ρ` when `J₀` is continuous. -/
theorem continuous_slackPenalizedObj {J₀ : DisturbanceAffinePolicy m n T → ℝ}
    (hJ₀ : Continuous J₀) (ρ : ℝ) : Continuous (slackPenalizedObj J₀ ρ) :=
  (hJ₀.comp continuous_fst).add (continuous_const.mul continuous_snd)

/-- Convexity of `Papers.arxiv_2207_12517.slackPenalizedObj J₀ ρ` on `Set.univ` when `J₀` is
convex on
`Set.univ`. -/
theorem convexOn_slackPenalizedObj {J₀ : DisturbanceAffinePolicy m n T → ℝ}
    (hJ₀ : ConvexOn ℝ Set.univ J₀) (ρ : ℝ) :
    ConvexOn ℝ Set.univ (slackPenalizedObj J₀ ρ) := by
  have h1 : ConvexOn ℝ Set.univ fun z : DisturbanceAffinePolicy m n T × ℝ ↦ J₀ z.1 :=
    hJ₀.comp_linearMap (LinearMap.fst ℝ (DisturbanceAffinePolicy m n T) ℝ)
  have h2 : ConvexOn ℝ Set.univ fun z : DisturbanceAffinePolicy m n T × ℝ ↦ ρ * z.2 :=
    (ρ • LinearMap.snd ℝ (DisturbanceAffinePolicy m n T) ℝ).convexOn convex_univ
  refine (h1.add h2).congr fun z _ ↦ ?_
  change J₀ z.1 + ρ * z.2 = slackPenalizedObj J₀ ρ z
  rfl

/-- **Universal multisample feasibility and unique global minimizer** for the soft-constrained
slack scenario program: for any sample size `M`, any scenarios
`ξ : Fin M → Θ × (Fin T → Fin n → ℝ)`, any continuous convex constraint `f`, any continuous,
strictly convex, nonnegative, quadratically coercive policy cost `J₀`, and any positive slack
penalty weight `ρ > 0`, the slack feasible set is nonempty and `slackPenalizedObj J₀ ρ` attains a
unique global minimum over it. -/
theorem existsUnique_isMinOn_slackPenalizedObj {M : ℕ}
    (f : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) → ℝ)
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    (A : Θ → Matrix (Fin n) (Fin n) ℝ) (B : Θ → Matrix (Fin n) (Fin m) ℝ)
    (x_τ : Fin n → ℝ) (ξ : Fin M → Θ × (Fin T → Fin n → ℝ))
    (J₀ : DisturbanceAffinePolicy m n T → ℝ)
    (hJ₀_cont : Continuous J₀) (hJ₀_sconv : StrictConvexOn ℝ Set.univ J₀)
    (hJ₀_nonneg : ∀ π, 0 ≤ J₀ π)
    (hJ₀_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤ J₀ π)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let Feas : Set (DisturbanceAffinePolicy m n T × ℝ) :=
      {z ∈ slackPolicyDomain m n T | ∀ i : Fin M, slackTildef f A B x_τ z (ξ i).1 (ξ i).2 ≤ 0}
    Feas.Nonempty ∧
      ∃! z, z ∈ Feas ∧ IsMinOn (slackPenalizedObj J₀ ρ) Feas z := by
  classical
  dsimp only
  let Feas : Set (DisturbanceAffinePolicy m n T × ℝ) :=
    {z ∈ slackPolicyDomain m n T | ∀ i : Fin M, slackTildef f A B x_τ z (ξ i).1 (ξ i).2 ≤ 0}
  let σ₀ : ℝ := Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ fun o : Option (Fin M) ↦
    match o with
    | none => 0
    | some i => tildef f A B x_τ 0 (ξ i).1 (ξ i).2
  have hσ₀_nonneg : 0 ≤ σ₀ :=
    Finset.le_sup' (f := fun o : Option (Fin M) ↦ match o with
      | none => (0 : ℝ)
      | some i => tildef f A B x_τ 0 (ξ i).1 (ξ i).2) (Finset.mem_univ none)
  have hz₀_mem : ((0 : DisturbanceAffinePolicy m n T), σ₀) ∈ Feas := by
    refine ⟨(mem_slackPolicyDomain_iff).mpr hσ₀_nonneg, fun i ↦ ?_⟩
    rw [slackTildef_apply, sub_nonpos]
    exact Finset.le_sup' (f := fun o : Option (Fin M) ↦ match o with
      | none => (0 : ℝ)
      | some j => tildef f A B x_τ 0 (ξ j).1 (ξ j).2) (Finset.mem_univ (some i))
  have hFeas_closed : IsClosed Feas := by
    rw [show Feas = slackPolicyDomain m n T ∩
        ⋂ i : Fin M, {z | slackTildef f A B x_τ z (ξ i).1 (ξ i).2 ≤ 0} from by ext z; simp [Feas]]
    exact (isClosed_slackPolicyDomain m n T).inter (isClosed_iInter fun i ↦
      isClosed_le (continuous_slackTildef hf_cont A B x_τ (ξ i).1 (ξ i).2) continuous_const)
  have hFeas_conv : Convex ℝ Feas := by
    rw [show Feas = slackPolicyDomain m n T ∩
        ⋂ i : Fin M, {z | slackTildef f A B x_τ z (ξ i).1 (ξ i).2 ≤ 0} from by ext z; simp [Feas]]
    exact (convex_slackPolicyDomain m n T).inter (convex_iInter fun i ↦ by
      simpa using (convexOn_slackTildef hf_conv A B x_τ (ξ i).1 (ξ i).2).convex_le 0)
  obtain ⟨c, hc_pos, hc_coerc⟩ := hJ₀_coerc
  let v₀ : ℝ := slackPenalizedObj J₀ ρ (0, σ₀)
  have hv₀_nonneg : 0 ≤ v₀ := add_nonneg (hJ₀_nonneg 0) (mul_nonneg hρ.le hσ₀_nonneg)
  let R : ℝ := max (Real.sqrt (v₀ / c)) (v₀ / ρ)
  let K : Set (DisturbanceAffinePolicy m n T × ℝ) := Feas ∩ Metric.closedBall 0 R
  have hz₀_K : ((0 : DisturbanceAffinePolicy m n T), σ₀) ∈ K := by
    refine ⟨hz₀_mem, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk, max_le_iff, norm_zero,
      Real.norm_eq_abs, abs_of_nonneg hσ₀_nonneg]
    refine ⟨le_trans (Real.sqrt_nonneg _) (le_max_left _ _), ?_⟩
    exact ((le_div_iff₀' hρ).mpr (by
      have : 0 ≤ J₀ 0 := hJ₀_nonneg 0; dsimp only [v₀, slackPenalizedObj_apply]; linarith)).trans
      (le_max_right _ _)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : DisturbanceAffinePolicy m n T × ℝ) R).inter_left hFeas_closed
  obtain ⟨zStar, hzStar_K, hzStar_minK⟩ := hK_compact.exists_isMinOn ⟨(0, σ₀), hz₀_K⟩
    (continuous_slackPenalizedObj hJ₀_cont ρ).continuousOn
  have hzStar_min : IsMinOn (slackPenalizedObj J₀ ρ) Feas zStar := by
    intro z hz
    by_cases hz_ball : z ∈ Metric.closedBall (0 : DisturbanceAffinePolicy m n T × ℝ) R
    · exact hzStar_minK ⟨hz, hz_ball⟩
    · have hR_lt : R < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz_ball; exact hz_ball
      have hz2_nonneg : 0 ≤ z.2 := (mem_slackPolicyDomain_iff).mp hz.1
      have hv₀_lt_obj : v₀ < slackPenalizedObj J₀ ρ z := by
        rw [Prod.norm_def, lt_max_iff] at hR_lt
        rcases hR_lt with hnorm1 | hnorm2
        · have h1 : Real.sqrt (v₀ / c) < ‖z.1‖ := lt_of_le_of_lt (le_max_left _ _) hnorm1
          have hsq : v₀ / c < ‖z.1‖ ^ 2 := by
            have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg (v₀ / c)]) h1
            rwa [Real.sq_sqrt (div_nonneg hv₀_nonneg hc_pos.le)] at h
          exact lt_of_lt_of_le ((div_lt_iff₀' hc_pos).mp hsq)
            (le_trans (hc_coerc z.1) (le_add_of_nonneg_right (mul_nonneg hρ.le hz2_nonneg)))
        · have h2 : v₀ / ρ < ‖z.2‖ := lt_of_le_of_lt (le_max_right _ _) hnorm2
          rw [Real.norm_eq_abs, abs_of_nonneg hz2_nonneg] at h2
          exact lt_of_lt_of_le ((div_lt_iff₀' hρ).mp h2) (le_add_of_nonneg_left (hJ₀_nonneg z.1))
      exact le_trans (hzStar_minK hz₀_K) hv₀_lt_obj.le
  refine ⟨⟨(0, σ₀), hz₀_mem⟩, zStar, ⟨hzStar_K.1, hzStar_min⟩, ?_⟩
  rintro z ⟨hz_Feas, hz_min⟩
  have hobj_eq : slackPenalizedObj J₀ ρ z = slackPenalizedObj J₀ ρ zStar :=
    le_antisymm (hz_min hzStar_K.1) (hzStar_min hz_Feas)
  have hz1_eq : z.1 = zStar.1 := by
    by_contra hne
    let zMid : DisturbanceAffinePolicy m n T × ℝ := (2⁻¹ : ℝ) • z + (2⁻¹ : ℝ) • zStar
    have hzMid_mem : zMid ∈ Feas :=
      hFeas_conv hz_Feas hzStar_K.1 (by norm_num) (by norm_num) (by norm_num)
    have hlt_J : J₀ zMid.1 < (2⁻¹ : ℝ) * J₀ z.1 + (2⁻¹ : ℝ) * J₀ zStar.1 := by
      simpa [zMid, smul_eq_mul] using
        hJ₀_sconv.2 (Set.mem_univ z.1) (Set.mem_univ zStar.1) hne
          (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    have hzMid_snd : ρ * zMid.2 = (2⁻¹ : ℝ) * (ρ * z.2) + (2⁻¹ : ℝ) * (ρ * zStar.2) := by
      change ρ * ((2⁻¹ : ℝ) * z.2 + (2⁻¹ : ℝ) * zStar.2) = _; ring
    have hmin_le : slackPenalizedObj J₀ ρ zStar ≤ slackPenalizedObj J₀ ρ zMid :=
      hzStar_min hzMid_mem
    have hmid_lt : slackPenalizedObj J₀ ρ zMid < slackPenalizedObj J₀ ρ zStar := by
      calc
        slackPenalizedObj J₀ ρ zMid = J₀ zMid.1 + ρ * zMid.2 := rfl
        _ < ((2⁻¹ : ℝ) * J₀ z.1 + (2⁻¹ : ℝ) * J₀ zStar.1) +
            ((2⁻¹ : ℝ) * (ρ * z.2) + (2⁻¹ : ℝ) * (ρ * zStar.2)) := by rw [hzMid_snd]; linarith
        _ = (2⁻¹ : ℝ) * slackPenalizedObj J₀ ρ z +
            (2⁻¹ : ℝ) * slackPenalizedObj J₀ ρ zStar := by
              simp only [slackPenalizedObj_apply]; ring
        _ = slackPenalizedObj J₀ ρ zStar := by rw [hobj_eq]; ring
    exact hmin_le.not_gt hmid_lt
  have hz2_eq : z.2 = zStar.2 := by
    simp only [slackPenalizedObj_apply, hz1_eq, add_right_inj] at hobj_eq
    exact mul_left_cancel₀ hρ.ne' hobj_eq
  exact Prod.ext hz1_eq hz2_eq

end SlackFormulation

/-! ### 2. Section V benchmark plant, trajectory cost, state constraints, and uniform noise -/

section BenchmarkPlant

/-- Initial state $x_0 = [0.6, 0]^\top \in \mathbb{R}^2$ of the Section V numerical example. -/
noncomputable def benchmarkInitialState : Fin 2 → ℝ := ![3 / 5, 0]

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkInitialState`. -/
theorem benchmarkInitialState_def : benchmarkInitialState = ![3 / 5, 0] := rfl

@[simp, grind =] lemma benchmarkInitialState_zero : benchmarkInitialState 0 = 3 / 5 := rfl
@[simp, grind =] lemma benchmarkInitialState_one : benchmarkInitialState 1 = 0 := rfl

/-- Linear penalty weight $\rho = 10^5$ on the slack variable $\sigma \ge 0$ in the Section V
numerical example. -/
def benchmarkSlackWeight : ℝ := 10 ^ 5

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkSlackWeight`. -/
theorem benchmarkSlackWeight_def : benchmarkSlackWeight = 10 ^ 5 := rfl

/-- Positivity of `Papers.arxiv_2207_12517.benchmarkSlackWeight`. -/
theorem benchmarkSlackWeight_pos : 0 < benchmarkSlackWeight := by
  rw [benchmarkSlackWeight_def]; positivity

/-- Weighted quadratic finite-horizon trajectory cost
$q \sum_{k, i} (x_{k, i})^2 + r \sum_{k, j} (u_{k, j})^2$. -/
def quadraticTrajectoryCost {n m T : ℕ} (qState rInput : ℝ)
    (traj : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ)) : ℝ :=
  qState * (∑ k : Fin T, ∑ i : Fin n, (traj.1 k i) ^ 2) +
    rInput * (∑ k : Fin T, ∑ j : Fin m, (traj.2 k j) ^ 2)

/-- Definitional formula for `Papers.arxiv_2207_12517.quadraticTrajectoryCost`. -/
theorem quadraticTrajectoryCost_def {n m T : ℕ} (qState rInput : ℝ)
    (traj : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ)) :
    quadraticTrajectoryCost qState rInput traj =
      qState * (∑ k : Fin T, ∑ i : Fin n, (traj.1 k i) ^ 2) +
        rInput * (∑ k : Fin T, ∑ j : Fin m, (traj.2 k j) ^ 2) := rfl

@[simp, grind =] lemma quadraticTrajectoryCost_apply {n m T : ℕ} (qState rInput : ℝ)
    (x : Fin T → Fin n → ℝ) (u : Fin T → Fin m → ℝ) :
    quadraticTrajectoryCost qState rInput (x, u) =
      qState * (∑ k : Fin T, ∑ i : Fin n, (x k i) ^ 2) +
        rInput * (∑ k : Fin T, ∑ j : Fin m, (u k j) ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2207_12517.quadraticTrajectoryCost` for nonnegative weights
`qState` and
`rInput`. -/
theorem quadraticTrajectoryCost_nonneg {n m T : ℕ} {qState rInput : ℝ}
    (hq : 0 ≤ qState) (hr : 0 ≤ rInput)
    (traj : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ)) :
    0 ≤ quadraticTrajectoryCost qState rInput traj := by
  rw [quadraticTrajectoryCost_def]
  exact add_nonneg
    (mul_nonneg hq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hr (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Continuity of `Papers.arxiv_2207_12517.quadraticTrajectoryCost qState rInput`. -/
theorem continuous_quadraticTrajectoryCost {n m T : ℕ} (qState rInput : ℝ) :
    Continuous (quadraticTrajectoryCost (n := n) (m := m) (T := T) qState rInput) := by
  refine (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
    continuous_finsetSum Finset.univ fun i _ ↦ ?_)).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_))
  · exact ((continuous_apply i).comp ((continuous_apply k).comp continuous_fst)).pow 2
  · exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd)).pow 2

private lemma convexOn_finsetSum {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {D : Set E} (hD : Convex ℝ D)
    (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hD
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        (fun x ↦ f a x) + (fun x ↦ ∑ i ∈ s, f i x) := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convexity of `Papers.arxiv_2207_12517.quadraticTrajectoryCost qState rInput` on `Set.univ`
when `0 ≤ qState`
and `0 ≤ rInput`. -/
theorem convexOn_quadraticTrajectoryCost {n m T : ℕ} {qState rInput : ℝ}
    (hq : 0 ≤ qState) (hr : 0 ≤ rInput) :
    ConvexOn ℝ Set.univ (quadraticTrajectoryCost (n := n) (m := m) (T := T) qState rInput) := by
  have hsq : ConvexOn ℝ Set.univ fun t : ℝ ↦ t ^ 2 := Even.convexOn_pow (by decide)
  have hx : ConvexOn ℝ Set.univ
      fun traj : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) ↦
        ∑ k : Fin T, ∑ i : Fin n, (traj.1 k i) ^ 2 :=
    convexOn_finsetSum Finset.univ convex_univ fun k _ ↦
      convexOn_finsetSum Finset.univ convex_univ fun i _ ↦
        ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
          simpa [smul_eq_mul] using hsq.2 (Set.mem_univ (x.1 k i)) (Set.mem_univ (y.1 k i))
            ha hb hab⟩
  have hu : ConvexOn ℝ Set.univ
      fun traj : (Fin T → Fin n → ℝ) × (Fin T → Fin m → ℝ) ↦
        ∑ k : Fin T, ∑ j : Fin m, (traj.2 k j) ^ 2 :=
    convexOn_finsetSum Finset.univ convex_univ fun k _ ↦
      convexOn_finsetSum Finset.univ convex_univ fun j _ ↦
        ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
          simpa [smul_eq_mul] using hsq.2 (Set.mem_univ (x.2 k j)) (Set.mem_univ (y.2 k j))
            ha hb hab⟩
  refine ((hx.smul hq).add (hu.smul hr)).congr fun traj _ ↦ ?_
  change qState • (∑ k : Fin T, ∑ i : Fin n, (traj.1 k i) ^ 2) +
      rInput • (∑ k : Fin T, ∑ j : Fin m, (traj.2 k j) ^ 2) =
    quadraticTrajectoryCost qState rInput traj
  simp [quadraticTrajectoryCost_def, smul_eq_mul]

/-- Concrete Section V quadratic trajectory cost with $Q = I_{2T}$ and $R = 0.1 I_T$ ($T = 5$,
$n = 2$, $m = 1$). -/
noncomputable def benchmarkQuadraticCost :
    (Fin 5 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ) → ℝ :=
  quadraticTrajectoryCost (n := 2) (m := 1) (T := 5) 1 (1 / 10)

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkQuadraticCost`. -/
theorem benchmarkQuadraticCost_def :
    benchmarkQuadraticCost =
      quadraticTrajectoryCost (n := 2) (m := 1) (T := 5) 1 (1 / 10) := rfl

/-- Continuity of `Papers.arxiv_2207_12517.benchmarkQuadraticCost`. -/
theorem continuous_benchmarkQuadraticCost : Continuous benchmarkQuadraticCost :=
  continuous_quadraticTrajectoryCost 1 (1 / 10)

/-- Convexity of `Papers.arxiv_2207_12517.benchmarkQuadraticCost` on `Set.univ`. -/
theorem convexOn_benchmarkQuadraticCost : ConvexOn ℝ Set.univ benchmarkQuadraticCost :=
  convexOn_quadraticTrajectoryCost zero_le_one (by norm_num)

/-- Single-step benchmark state-constraint violation
$\max(0.5 - x^{(1)}, -x^{(2)})$ on $\mathbb{R}^2$. -/
noncomputable def benchmarkStepViolation (x : Fin 2 → ℝ) : ℝ :=
  max (1 / 2 - x 0) (-x 1)

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkStepViolation`. -/
theorem benchmarkStepViolation_def (x : Fin 2 → ℝ) :
    benchmarkStepViolation x = max (1 / 2 - x 0) (-x 1) := rfl

@[simp, grind =] lemma benchmarkStepViolation_apply (x : Fin 2 → ℝ) :
    benchmarkStepViolation x = max (1 / 2 - x 0) (-x 1) := rfl

/-- Satisfaction equivalence for `Papers.arxiv_2207_12517.benchmarkStepViolation`. -/
@[grind =] theorem benchmarkStepViolation_le_zero_iff (x : Fin 2 → ℝ) :
    benchmarkStepViolation x ≤ 0 ↔ 1 / 2 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [benchmarkStepViolation_def, max_le_iff]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Continuity of `Papers.arxiv_2207_12517.benchmarkStepViolation`. -/
theorem continuous_benchmarkStepViolation : Continuous benchmarkStepViolation :=
  (continuous_const.sub (continuous_apply 0)).max (continuous_apply 1).neg

/-- Convexity of `Papers.arxiv_2207_12517.benchmarkStepViolation` on `Set.univ`. -/
theorem convexOn_benchmarkStepViolation : ConvexOn ℝ Set.univ benchmarkStepViolation := by
  have h1 : ConvexOn ℝ Set.univ fun x : Fin 2 → ℝ ↦ 1 / 2 - x 0 :=
    (convexOn_const (1 / 2 : ℝ) convex_univ).add
      ((-LinearMap.proj (R := ℝ) (0 : Fin 2)).convexOn convex_univ)
  have h2 : ConvexOn ℝ Set.univ fun x : Fin 2 → ℝ ↦ -x 1 :=
    (-LinearMap.proj (R := ℝ) (1 : Fin 2)).convexOn convex_univ
  refine (h1.sup h2).congr fun x _ ↦ ?_
  change max ((1 / 2 : ℝ) + (-x 0)) (-x 1) = benchmarkStepViolation x
  rw [benchmarkStepViolation_def, sub_eq_add_neg]

/-- Horizon-$5$ Section V benchmark state constraint
$f(\boldsymbol{x}_+, \boldsymbol{u}) = \max_{k \in \mathrm{Fin}\,5} \max(0.5 - x_{k}^{(1)},
-x_{k}^{(2)})$. -/
noncomputable def benchmarkStateConstraint
    (traj : (Fin 5 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin 5 ↦ benchmarkStepViolation (traj.1 k)

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkStateConstraint`. -/
theorem benchmarkStateConstraint_def (traj : (Fin 5 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ)) :
    benchmarkStateConstraint traj =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin 5 ↦ benchmarkStepViolation (traj.1 k) :=
  rfl

/-- Satisfaction equivalence: `benchmarkStateConstraint traj ≤ 0` if and only if
$0.5 \le x_k^{(1)}$ and $0 \le x_k^{(2)}$ for all $k \in \mathrm{Fin}\,5$. -/
theorem benchmarkStateConstraint_le_zero_iff
    (traj : (Fin 5 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ)) :
    benchmarkStateConstraint traj ≤ 0 ↔ ∀ k : Fin 5, 1 / 2 ≤ traj.1 k 0 ∧ 0 ≤ traj.1 k 1 := by
  rw [benchmarkStateConstraint_def, Finset.sup'_le_iff]
  simp

/-- Continuity of `Papers.arxiv_2207_12517.benchmarkStateConstraint`. -/
theorem continuous_benchmarkStateConstraint : Continuous benchmarkStateConstraint :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun k _ ↦
    continuous_benchmarkStepViolation.comp ((continuous_apply k).comp continuous_fst)

private lemma convexOn_finsetSup' {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (hs : s.Nonempty) {f : ι → E → ℝ} {D : Set E} (hD : Convex ℝ D)
    (hf : ∀ i ∈ s, ConvexOn ℝ D (f i)) :
    ConvexOn ℝ D (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  refine ⟨hD, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [Finset.sup'_le_iff]
  intro i hi
  have hfi := (hf i hi).2 hx hy ha hb hab
  have hle_x : f i x ≤ s.sup' hs fun j ↦ f j x := Finset.le_sup' (fun j ↦ f j x) hi
  have hle_y : f i y ≤ s.sup' hs fun j ↦ f j y := Finset.le_sup' (fun j ↦ f j y) hi
  calc
    f i (a • x + b • y) ≤ a • f i x + b • f i y := hfi
    _ ≤ a • (s.sup' hs fun j ↦ f j x) + b • (s.sup' hs fun j ↦ f j y) := by gcongr

/-- Convexity of `Papers.arxiv_2207_12517.benchmarkStateConstraint` on `Set.univ`. -/
theorem convexOn_benchmarkStateConstraint : ConvexOn ℝ Set.univ benchmarkStateConstraint := by
  refine convexOn_finsetSup' Finset.univ Finset.univ_nonempty convex_univ fun k _ ↦ ?_
  let L : ((Fin 5 → Fin 2 → ℝ) × (Fin 5 → Fin 1 → ℝ)) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.proj k).comp (LinearMap.fst ℝ (Fin 5 → Fin 2 → ℝ) (Fin 5 → Fin 1 → ℝ))
  exact convexOn_benchmarkStepViolation.comp_linearMap L

/-- Uniform probability measure on the symmetric closed interval $[-a, a]$ for $a > 0$, defined as
the normalized restriction of Lebesgue measure to `Set.Icc (-a) a`. -/
noncomputable def symmIntervalProb {a : ℝ} (_ha : 0 < a) : Measure ℝ :=
  ((2 * a).toNNReal : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-a) a)

/-- Definitional formula for `Papers.arxiv_2207_12517.symmIntervalProb`. -/
theorem symmIntervalProb_def {a : ℝ} (ha : 0 < a) :
    symmIntervalProb ha = ((2 * a).toNNReal : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-a) a) := rfl

/-- `Papers.arxiv_2207_12517.symmIntervalProb ha` is a probability measure for every $a > 0$. -/
instance instIsProbabilityMeasureSymmIntervalProb {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (symmIntervalProb ha) where
  measure_univ := by
    have hvol : volume (Set.Icc (-a) a) = ((2 * a).toNNReal : ℝ≥0∞) := by
      rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul, ENNReal.ofReal_eq_coe_nnreal (by linarith)]
      congr 1; ext; simp [Real.coe_toNNReal _ (by linarith : 0 ≤ 2 * a)]
    rw [symmIntervalProb_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hvol]
    exact ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr (by linarith)).ne')
      ENNReal.coe_ne_top

private lemma integral_symmIntervalProb_continuous {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ t, g t ∂symmIntervalProb ha) = (2 * a)⁻¹ * ∫ t in (-a)..a, g t := by
  rw [symmIntervalProb_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (by linarith), smul_eq_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- Integrability of any continuous function under `Papers.arxiv_2207_12517.symmIntervalProb ha`.
-/
theorem integrable_symmIntervalProb_continuous {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (symmIntervalProb ha) := by
  rw [symmIntervalProb_def]
  exact hg.integrableOn_Icc.smul_measure (ENNReal.inv_ne_top.mpr
    (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr (by linarith)).ne'))

/-- Zero mean of `Papers.arxiv_2207_12517.symmIntervalProb ha`: $\int
t\,\mathrm{d}\mathbb{P}_{[-a, a]}(t) = 0$. -/
theorem integral_id_symmIntervalProb {a : ℝ} (ha : 0 < a) :
    ∫ t, t ∂symmIntervalProb ha = 0 := by
  rw [integral_symmIntervalProb_continuous ha, show (∫ t in (-a)..a, t) = 0 by
    simp [integral_id]]
  ring

/-- Second moment (variance) of `Papers.arxiv_2207_12517.symmIntervalProb ha`:
$\int t^2\,\mathrm{d}\mathbb{P}_{[-a, a]}(t) = a^2 / 3$. -/
theorem integral_sq_symmIntervalProb {a : ℝ} (ha : 0 < a) :
    ∫ t, t ^ 2 ∂symmIntervalProb ha = a ^ 2 / 3 := by
  rw [integral_symmIntervalProb_continuous ha, integral_pow]
  field_simp [ha.ne']
  ring

/-- One-step additive disturbance law $\eta_k \sim \mathcal{U}[-0.02, +0.02]^2$ for the Section V
benchmark system. -/
noncomputable def benchmarkDisturbanceStepLaw : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ symmIntervalProb (a := 1 / 50) (by norm_num)

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkDisturbanceStepLaw`. -/
theorem benchmarkDisturbanceStepLaw_def :
    benchmarkDisturbanceStepLaw =
      Measure.pi fun _ : Fin 2 ↦ symmIntervalProb (a := 1 / 50) (by norm_num) := rfl

/-- Horizon-$5$ additive disturbance-sequence law
$\boldsymbol{\eta} \sim (\mathcal{U}[-0.02, +0.02]^2)^5$ for the Section V benchmark system. -/
noncomputable def benchmarkDisturbanceHorizonLaw : Measure (Fin 5 → Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 5 ↦ benchmarkDisturbanceStepLaw

/-- Definitional formula for `Papers.arxiv_2207_12517.benchmarkDisturbanceHorizonLaw`. -/
theorem benchmarkDisturbanceHorizonLaw_def :
    benchmarkDisturbanceHorizonLaw = Measure.pi fun _ : Fin 5 ↦ benchmarkDisturbanceStepLaw :=
  rfl

/-- `Papers.arxiv_2207_12517.benchmarkDisturbanceStepLaw` is a probability measure. -/
instance instIsProbabilityMeasureBenchmarkDisturbanceStepLaw :
    IsProbabilityMeasure benchmarkDisturbanceStepLaw := by
  rw [benchmarkDisturbanceStepLaw_def]; infer_instance

/-- `Papers.arxiv_2207_12517.benchmarkDisturbanceHorizonLaw` is a probability measure. -/
instance instIsProbabilityMeasureBenchmarkDisturbanceHorizonLaw :
    IsProbabilityMeasure benchmarkDisturbanceHorizonLaw := by
  rw [benchmarkDisturbanceHorizonLaw_def]; infer_instance

end BenchmarkPlant

end Papers.arxiv_2207_12517
