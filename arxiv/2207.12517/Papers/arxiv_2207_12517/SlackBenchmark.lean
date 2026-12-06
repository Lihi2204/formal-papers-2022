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

public import Papers.arxiv_2207_12517.SlackFormulation
public import Papers.arxiv_2207_12517.SampleCountBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Expected Quadratic Policy Cost and Benchmark Slack Scenario Program

This module completes the formalization of Section V of Francesco Micheli and John Lygeros,
*Scenario-based Stochastic MPC for systems with uncertain dynamics* (`arXiv:2207.12517v1`) by
proving the closed-form second-moment identity, continuity, nonnegativity, strict convexity, and
quadratic coercivity of the expected quadratic policy cost under i.i.d. uniform coordinate
disturbances, and combining these results with
`Papers.arxiv_2207_12517.existsUnique_isMinOn_slackPenalizedObj`
for the concrete benchmark soft-constrained scenario program.

## Main declarations

- `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost`.
- `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost`.
- `Papers.arxiv_2207_12517.continuous_meanSquareQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost_nonneg`,
  `Papers.arxiv_2207_12517.strictConvexOn_meanSquareQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.exists_coercive_meanSquareQuadraticPolicyCost`.
- `Papers.arxiv_2207_12517.continuous_expectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost_nonneg`,
  `Papers.arxiv_2207_12517.strictConvexOn_expectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.exists_coercive_expectedQuadraticPolicyCost`.
- `Papers.arxiv_2207_12517.existsUnique_isMinOn_benchmarkSlackScenarioProgram`.

## Source correspondence

In `arXiv:2207.12517v1`:
- Section V, expected quadratic MPC cost
  under $\eta_k \sim \mathcal{U}[-0.02, +0.02]$ and its unique soft-constrained scenario minimizer
  with $Q = I_{2T}$, $R = 0.1 I_T$, $x_0 = [0.6, 0]^\top$, $\rho = 10^5$:
  `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.strictConvexOn_expectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.exists_coercive_expectedQuadraticPolicyCost`,
  `Papers.arxiv_2207_12517.existsUnique_isMinOn_benchmarkSlackScenarioProgram`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12517

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset Topology

section ExpectedQuadraticPolicyCost

/-- Expected quadratic policy cost
$\mathbb{E}_{\boldsymbol{\eta} \sim P_{\boldsymbol{\eta}}}[\tilde{J}(J_{q,r}, A, B, x_\tau, \pi,
\boldsymbol{\eta})]$. -/
noncomputable def expectedQuadraticPolicyCost {n m T : ℕ} (qState rInput : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (P_η_seq : Measure (Fin T → Fin n → ℝ)) (π : DisturbanceAffinePolicy m n T) : ℝ :=
  ∫ η, tildeJ (quadraticTrajectoryCost qState rInput)
    (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) x_τ π () η ∂P_η_seq

/-- Definitional formula for `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost`. -/
theorem expectedQuadraticPolicyCost_def {n m T : ℕ} (qState rInput : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (P_η_seq : Measure (Fin T → Fin n → ℝ)) (π : DisturbanceAffinePolicy m n T) :
    expectedQuadraticPolicyCost qState rInput A B x_τ P_η_seq π =
      ∫ η, tildeJ (quadraticTrajectoryCost qState rInput)
        (fun _ : Unit ↦ A) (fun _ : Unit ↦ B) x_τ π () η ∂P_η_seq := rfl

/-- Closed-form second-moment quadratic policy cost under zero-mean i.i.d. coordinate disturbances
of variance $\sigma^2$:
$q (\|\mathbf{F} x_\tau + \mathbf{G} \Gamma\|^2 + \sigma^2 \|\mathbf{H} + \mathbf{G}
\Lambda\|_F^2) + r (\|\Gamma\|^2 + \sigma^2 \|\Lambda\|_F^2)$. -/
noncomputable def meanSquareQuadraticPolicyCost {n m T : ℕ} (qState rInput varCoord : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) : ℝ :=
  let nominalState : Fin T → Fin n → ℝ := predF A T x_τ + predG A B T π.gamma
  let stateFeedbackNoise : ℝ :=
    ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
      (predH A T (Pi.single j (Pi.single c 1)) k i +
        predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2
  let controlNoise : ℝ :=
    ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2
  qState * ((∑ k : Fin T, ∑ i : Fin n, (nominalState k i) ^ 2) +
      varCoord * stateFeedbackNoise) +
    rInput * ((∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) + varCoord * controlNoise)

/-- Definitional formula for `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost`. -/
theorem meanSquareQuadraticPolicyCost_def {n m T : ℕ} (qState rInput varCoord : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ π =
      qState * ((∑ k : Fin T, ∑ i : Fin n, ((predF A T x_τ + predG A B T π.gamma) k i) ^ 2) +
          varCoord * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
            (predH A T (Pi.single j (Pi.single c 1)) k i +
              predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2) +
        rInput * ((∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
          varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
            (π.lambda p r c) ^ 2) := rfl

section ProductCoordinateIntegration

private lemma linearMap_fin_matrix_apply {n T : ℕ} (L : (Fin T → Fin n → ℝ) →ₗ[ℝ] ℝ)
    (η : Fin T → Fin n → ℝ) :
    L η = ∑ j : Fin T, ∑ c : Fin n, L (Pi.single j (Pi.single c 1)) * η j c := by
  have hη : η = ∑ j : Fin T, ∑ c : Fin n, η j c • Pi.single j (Pi.single c (1 : ℝ)) := by
    ext j' c'
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j']
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single c']
      · simp
      · intro c'' _ hc''; simp [Ne.symm hc'']
      · intro hc'; exact (hc' (Finset.mem_univ c')).elim
    · intro j'' _ hj''; simp [Ne.symm hj'']
    · intro hj'; exact (hj' (Finset.mem_univ j')).elim
  conv_lhs => rw [hη, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma integrable_coord_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    (k : Fin T) (i : Fin n) :
    Integrable (fun η : Fin T → Fin n → ℝ ↦ η k i)
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) := by
  let μstep : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  exact integrable_comp_eval (μ := fun _ : Fin T ↦ μstep)
    (integrable_eval (integrable_symmIntervalProb_continuous ha continuous_id))

private lemma integrable_coord_sq_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    (k : Fin T) (i : Fin n) :
    Integrable (fun η : Fin T → Fin n → ℝ ↦ (η k i) ^ 2)
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) := by
  let μstep : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  exact integrable_comp_eval (μ := fun _ : Fin T ↦ μstep)
    (integrable_comp_eval (μ := fun _ : Fin n ↦ symmIntervalProb ha)
      (integrable_symmIntervalProb_continuous ha (continuous_pow 2)))

private lemma integral_coord_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    (k : Fin T) (i : Fin n) :
    (∫ η : Fin T → Fin n → ℝ, η k i ∂
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha)) = 0 := by
  let μstep : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  have h1 : (∫ η : Fin T → Fin n → ℝ, (η k) i ∂(Measure.pi fun _ : Fin T ↦ μstep)) =
      ∫ v : Fin n → ℝ, v i ∂μstep :=
    integral_comp_eval (μ := fun _ : Fin T ↦ μstep) (measurable_pi_apply i).aestronglyMeasurable
  have h2 : (∫ v : Fin n → ℝ, v i ∂μstep) = ∫ t : ℝ, t ∂symmIntervalProb ha :=
    integral_eval (μ := fun _ : Fin n ↦ symmIntervalProb ha) (i := i)
  rw [h1, h2, integral_id_symmIntervalProb ha]

private lemma integral_coord_sq_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    (k : Fin T) (i : Fin n) :
    (∫ η : Fin T → Fin n → ℝ, (η k i) ^ 2 ∂
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha)) = a ^ 2 / 3 := by
  let μstep : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  have h1 : (∫ η : Fin T → Fin n → ℝ, (η k i) ^ 2 ∂(Measure.pi fun _ : Fin T ↦ μstep)) =
      ∫ v : Fin n → ℝ, (v i) ^ 2 ∂μstep :=
    integral_comp_eval (μ := fun _ : Fin T ↦ μstep)
      ((continuous_pow 2).comp (continuous_apply i)).measurable.aestronglyMeasurable
  have h2 : (∫ v : Fin n → ℝ, (v i) ^ 2 ∂μstep) = ∫ t : ℝ, t ^ 2 ∂symmIntervalProb ha :=
    integral_comp_eval (μ := fun _ : Fin n ↦ symmIntervalProb ha)
      (continuous_pow 2).measurable.aestronglyMeasurable
  rw [h1, h2, integral_sq_symmIntervalProb ha]

private lemma integrable_coord_mul_coord_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    (k₁ k₂ : Fin T) (i₁ i₂ : Fin n) :
    Integrable (fun η : Fin T → Fin n → ℝ ↦ η k₁ i₁ * η k₂ i₂)
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) := by
  let μseq : Measure (Fin T → Fin n → ℝ) :=
    Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  have hm : AEStronglyMeasurable (fun η : Fin T → Fin n → ℝ ↦ η k₁ i₁ * η k₂ i₂) μseq :=
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
  have hbound : ∀ᵐ η ∂μseq, ‖η k₁ i₁ * η k₂ i₂‖ ≤ ((η k₁ i₁) ^ 2 + (η k₂ i₂) ^ 2) := by
    refine Filter.Eventually.of_forall fun η ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|η k₁ i₁| - |η k₂ i₂|), sq_abs (η k₁ i₁), sq_abs (η k₂ i₂)]
  exact ((integrable_coord_sq_symmIntervalProb ha k₁ i₁).add
    (integrable_coord_sq_symmIntervalProb ha k₂ i₂)).mono' hm hbound

private lemma integral_coord_mul_coord_ne_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    {k₁ k₂ : Fin T} {i₁ i₂ : Fin n} (hne : (k₁, i₁) ≠ (k₂, i₂)) :
    (∫ η : Fin T → Fin n → ℝ, η k₁ i₁ * η k₂ i₂ ∂
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha)) = 0 := by
  let μstep : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  let μseq : Measure (Fin T → Fin n → ℝ) := Measure.pi fun _ : Fin T ↦ μstep
  have hindep_T : iIndepFun (fun k (η : Fin T → Fin n → ℝ) ↦ η k) μseq :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  by_cases hk : k₁ = k₂
  · subst hk
    have hi : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext rfl h)
    have hindep_n : iIndepFun (fun i (v : Fin n → ℝ) ↦ v i) μstep :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hstep : (∫ v : Fin n → ℝ, v i₁ * v i₂ ∂μstep) =
        (∫ v : Fin n → ℝ, v i₁ ∂μstep) * (∫ v : Fin n → ℝ, v i₂ ∂μstep) :=
      (hindep_n.indepFun hi).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i₁).aestronglyMeasurable
        (measurable_pi_apply i₂).aestronglyMeasurable
    have heval : (∫ η : Fin T → Fin n → ℝ, η k₁ i₁ * η k₁ i₂ ∂μseq) =
        ∫ v : Fin n → ℝ, v i₁ * v i₂ ∂μstep :=
      integral_comp_eval (μ := fun _ : Fin T ↦ μstep)
        ((measurable_pi_apply i₁).mul (measurable_pi_apply i₂)).aestronglyMeasurable
    have hmean1 : (∫ v : Fin n → ℝ, v i₁ ∂μstep) = 0 := by
      rw [integral_eval (μ := fun _ : Fin n ↦ symmIntervalProb ha) (i := i₁),
        integral_id_symmIntervalProb ha]
    rw [heval, hstep, hmean1, zero_mul]
  · have hind_coord : IndepFun (fun η : Fin T → Fin n → ℝ ↦ η k₁ i₁)
        (fun η : Fin T → Fin n → ℝ ↦ η k₂ i₂) μseq :=
      (hindep_T.indepFun hk).comp (measurable_pi_apply i₁) (measurable_pi_apply i₂)
    have hm1 : AEStronglyMeasurable (fun η : Fin T → Fin n → ℝ ↦ η k₁ i₁) μseq :=
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun η : Fin T → Fin n → ℝ ↦ η k₂ i₂) μseq :=
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    have hmul := hind_coord.integral_fun_mul_eq_mul_integral hm1 hm2
    rw [hmul, integral_coord_symmIntervalProb ha k₁ i₁, zero_mul]

private lemma integral_affine_sq_symmIntervalProb {n T : ℕ} {a : ℝ} (ha : 0 < a)
    (b : ℝ) (L : (Fin T → Fin n → ℝ) →ₗ[ℝ] ℝ) :
    (∫ η : Fin T → Fin n → ℝ, (b + L η) ^ 2 ∂
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha)) =
      b ^ 2 + (a ^ 2 / 3) * ∑ j : Fin T, ∑ c : Fin n, (L (Pi.single j (Pi.single c 1))) ^ 2 := by
  let μseq : Measure (Fin T → Fin n → ℝ) :=
    Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  let w : Fin T → Fin n → ℝ := fun j c ↦ L (Pi.single j (Pi.single c 1))
  have hexpand : ∀ η : Fin T → Fin n → ℝ, (b + L η) ^ 2 =
      b ^ 2 + (∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c) +
        ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
          (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) := by
    intro η
    rw [linearMap_fin_matrix_apply L η, add_sq]
    have hlin : 2 * b * (∑ j : Fin T, ∑ c : Fin n, w j c * η j c) =
        ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ by ring
    have hquad : (∑ j : Fin T, ∑ c : Fin n, w j c * η j c) ^ 2 =
        ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
          (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) := by
      rw [sq, ← Fintype.sum_prod_type', Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hlin, hquad]
  simp_rw [hexpand]
  have hint_const : Integrable (fun _ : Fin T → Fin n → ℝ ↦ b ^ 2) μseq := integrable_const _
  have hint_lin : Integrable (fun η : Fin T → Fin n → ℝ ↦
      ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c) μseq :=
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        (integrable_coord_symmIntervalProb ha j c).const_mul _
  have hint_quad : Integrable (fun η : Fin T → Fin n → ℝ ↦
      ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
        (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2)) μseq :=
    integrable_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦
        (integrable_coord_mul_coord_symmIntervalProb ha p.1 q.1 p.2 q.2).const_mul _
  have hsplit : (∫ η : Fin T → Fin n → ℝ,
      b ^ 2 + (∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c) +
        ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
          (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) ∂μseq) =
      (∫ _ : Fin T → Fin n → ℝ, b ^ 2 ∂μseq) +
        (∫ η : Fin T → Fin n → ℝ, ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c ∂μseq) +
        ∫ η : Fin T → Fin n → ℝ, ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
          (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) ∂μseq := by
    have h12 : (∫ η : Fin T → Fin n → ℝ,
        (b ^ 2 + ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c) +
          ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
            (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) ∂μseq) =
        (∫ η : Fin T → Fin n → ℝ,
          b ^ 2 + ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c ∂μseq) +
          ∫ η : Fin T → Fin n → ℝ, ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
            (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) ∂μseq :=
      integral_add (hint_const.add hint_lin) hint_quad
    have h1 : (∫ η : Fin T → Fin n → ℝ,
        b ^ 2 + ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c ∂μseq) =
        (∫ _ : Fin T → Fin n → ℝ, b ^ 2 ∂μseq) +
          ∫ η : Fin T → Fin n → ℝ, ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c ∂μseq :=
      integral_add hint_const hint_lin
    rw [h12, h1]
  have hzero_lin : (∫ η : Fin T → Fin n → ℝ,
      ∑ j : Fin T, ∑ c : Fin n, (2 * b * w j c) * η j c ∂μseq) = 0 := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        (integrable_coord_symmIntervalProb ha j c).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun c _ ↦
      (integrable_coord_symmIntervalProb ha j c).const_mul _]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [integral_const_mul, integral_coord_symmIntervalProb ha j c, mul_zero]
  have hval_quad : (∫ η : Fin T → Fin n → ℝ,
      ∑ p : Fin T × Fin n, ∑ q : Fin T × Fin n,
        (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) ∂μseq) =
      (a ^ 2 / 3) * ∑ j : Fin T, ∑ c : Fin n, (w j c) ^ 2 := by
    rw [integral_finsetSum Finset.univ fun p _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦
        (integrable_coord_mul_coord_symmIntervalProb ha p.1 q.1 p.2 q.2).const_mul _]
    have hsum_p : (∑ p : Fin T × Fin n, ∫ η : Fin T → Fin n → ℝ,
        ∑ q : Fin T × Fin n, (w p.1 p.2 * w q.1 q.2) * (η p.1 p.2 * η q.1 q.2) ∂μseq) =
        ∑ p : Fin T × Fin n, (a ^ 2 / 3) * (w p.1 p.2) ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun q _ ↦
        (integrable_coord_mul_coord_symmIntervalProb ha p.1 q.1 p.2 q.2).const_mul _]
      rw [Finset.sum_eq_single p]
      · rw [integral_const_mul]
        have hsq_eq : (∫ η : Fin T → Fin n → ℝ, η p.1 p.2 * η p.1 p.2 ∂μseq) = a ^ 2 / 3 := by
          simpa [sq] using integral_coord_sq_symmIntervalProb ha p.1 p.2
        rw [hsq_eq]; ring
      · intro q _ hqp
        rw [integral_const_mul, integral_coord_mul_coord_ne_symmIntervalProb ha hqp.symm, mul_zero]
      · intro hp; exact (hp (Finset.mem_univ p)).elim
    rw [hsum_p, ← Finset.mul_sum, Fintype.sum_prod_type]
  have huniv : μseq.real Set.univ = 1 := by simp [Measure.real, μseq]
  rw [hsplit, integral_const, huniv, one_smul, hzero_lin, add_zero, hval_quad]

end ProductCoordinateIntegration

/-- **Exact expectation identity**: for any $(A, B, x_\tau)$ and any i.i.d. uniform coordinate
disturbance law `P_η_seq = Measure.pi fun _ ↦ Measure.pi fun _ ↦ symmIntervalProb ha`, the
expected quadratic policy cost `expectedQuadraticPolicyCost` equals
`meanSquareQuadraticPolicyCost` with coordinate variance $a^2 / 3$. -/
theorem expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost {n m T : ℕ}
    (qState rInput : ℝ) {a : ℝ} (ha : 0 < a)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    expectedQuadraticPolicyCost qState rInput A B x_τ
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) π =
      meanSquareQuadraticPolicyCost qState rInput (a ^ 2 / 3) A B x_τ π := by
  let μseq : Measure (Fin T → Fin n → ℝ) :=
    Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha
  have hstate_lin : ∀ k : Fin T, ∀ i : Fin n, ∃ L : (Fin T → Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ η : Fin T → Fin n → ℝ,
        policyStateTraj A B x_τ π η k i =
          (predF A T x_τ + predG A B T π.gamma) k i + L η) ∧
      (∀ η : Fin T → Fin n → ℝ,
        L η = predH A T η k i + predG A B T (π.evalGain η) k i) := by
    intro k i
    let L : (Fin T → Fin n → ℝ) →ₗ[ℝ] ℝ :=
      ((LinearMap.proj i).comp (LinearMap.proj k)).comp
        (predH A T + (predG A B T).comp π.evalGain)
    refine ⟨L, fun η ↦ ?_, fun η ↦ rfl⟩
    simp only [L, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.proj_apply, Pi.add_apply,
      policyStateTraj_def]
  have hctrl_lin : ∀ k : Fin T, ∀ r : Fin m, ∃ M : (Fin T → Fin n → ℝ) →ₗ[ℝ] ℝ,
      (∀ η : Fin T → Fin n → ℝ, π.evalControl η k r = π.gamma k r + M η) ∧
      (∀ η : Fin T → Fin n → ℝ, M η = π.evalGain η k r) := fun k r ↦
    ⟨((LinearMap.proj r).comp (LinearMap.proj k)).comp π.evalGain, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hint_sq_lin : ∀ (b : ℝ) (L : (Fin T → Fin n → ℝ) →ₗ[ℝ] ℝ),
      Integrable (fun η : Fin T → Fin n → ℝ ↦ (b + L η) ^ 2) μseq := fun b L ↦ by
    have hcont : Continuous fun η : Fin T → Fin n → ℝ ↦ (b + L η) ^ 2 :=
      (continuous_const.add (LinearMap.continuous_of_finiteDimensional L)).pow 2
    let w : Fin T → Fin n → ℝ := fun j c ↦ L (Pi.single j (Pi.single c 1))
    have hbound : ∀ᵐ η ∂μseq, ‖(b + L η) ^ 2‖ ≤
        2 * b ^ 2 + 2 * (Fintype.card (Fin T × Fin n) : ℝ) *
          ∑ p : Fin T × Fin n, (w p.1 p.2) ^ 2 * (η p.1 p.2) ^ 2 := by
      refine Filter.Eventually.of_forall fun η ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), linearMap_fin_matrix_apply L η]
      have hsum_prod : (∑ j : Fin T, ∑ c : Fin n, L (Pi.single j (Pi.single c 1)) * η j c) =
          ∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin T × Fin n ↦ w p.1 p.2 * η p.1 p.2)).symm
      rw [hsum_prod]
      have h1 : (b + ∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2) ^ 2 ≤
          2 * b ^ 2 + 2 * (∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2) ^ 2 := by
        nlinarith [sq_nonneg (b - ∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2)]
      have h2 : (∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2) ^ 2 ≤
          (Fintype.card (Fin T × Fin n) : ℝ) *
            ∑ p : Fin T × Fin n, (w p.1 p.2 * η p.1 p.2) ^ 2 := by
        simpa [Finset.card_univ] using sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset (Fin T × Fin n)))
          (f := fun p : Fin T × Fin n ↦ w p.1 p.2 * η p.1 p.2)
      have h3 : ∑ p : Fin T × Fin n, (w p.1 p.2 * η p.1 p.2) ^ 2 =
          ∑ p : Fin T × Fin n, (w p.1 p.2) ^ 2 * (η p.1 p.2) ^ 2 :=
        Finset.sum_congr rfl fun p _ ↦ by ring
      calc
        (b + ∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2) ^ 2
          ≤ 2 * b ^ 2 + 2 * (∑ p : Fin T × Fin n, w p.1 p.2 * η p.1 p.2) ^ 2 := h1
        _ ≤ 2 * b ^ 2 + 2 * ((Fintype.card (Fin T × Fin n) : ℝ) *
              ∑ p : Fin T × Fin n, (w p.1 p.2 * η p.1 p.2) ^ 2) := by gcongr
        _ = 2 * b ^ 2 + 2 * (Fintype.card (Fin T × Fin n) : ℝ) *
              ∑ p : Fin T × Fin n, (w p.1 p.2) ^ 2 * (η p.1 p.2) ^ 2 := by rw [h3]; ring
    have hint_dom : Integrable (fun η : Fin T → Fin n → ℝ ↦
        2 * b ^ 2 + 2 * (Fintype.card (Fin T × Fin n) : ℝ) *
          ∑ p : Fin T × Fin n, (w p.1 p.2) ^ 2 * (η p.1 p.2) ^ 2) μseq :=
      (integrable_const _).add ((integrable_finsetSum Finset.univ fun p _ ↦
        (integrable_coord_sq_symmIntervalProb ha p.1 p.2).const_mul _).const_mul _)
    exact hint_dom.mono' hcont.measurable.aestronglyMeasurable hbound
  have hint_state : ∀ k : Fin T, ∀ i : Fin n,
      Integrable (fun η : Fin T → Fin n → ℝ ↦ (policyStateTraj A B x_τ π η k i) ^ 2) μseq :=
    fun k i ↦ by
      obtain ⟨L, hL, _⟩ := hstate_lin k i
      simpa [hL] using hint_sq_lin ((predF A T x_τ + predG A B T π.gamma) k i) L
  have hint_ctrl : ∀ k : Fin T, ∀ r : Fin m,
      Integrable (fun η : Fin T → Fin n → ℝ ↦ (π.evalControl η k r) ^ 2) μseq :=
    fun k r ↦ by
      obtain ⟨M, hM, _⟩ := hctrl_lin k r
      simpa [hM] using hint_sq_lin (π.gamma k r) M
  rw [expectedQuadraticPolicyCost_def]
  simp only [tildeJ_apply, quadraticTrajectoryCost_apply]
  have hint_xsum : Integrable (fun η : Fin T → Fin n → ℝ ↦
      qState * ∑ k : Fin T, ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2) μseq :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun i _ ↦ hint_state k i).const_mul qState
  have hint_usum : Integrable (fun η : Fin T → Fin n → ℝ ↦
      rInput * ∑ k : Fin T, ∑ r : Fin m, (π.evalControl η k r) ^ 2) μseq :=
    (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun r _ ↦ hint_ctrl k r).const_mul rInput
  have hint_split : (∫ η : Fin T → Fin n → ℝ,
      qState * ∑ k : Fin T, ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2 +
        rInput * ∑ k : Fin T, ∑ r : Fin m, (π.evalControl η k r) ^ 2 ∂μseq) =
      qState * ∑ k : Fin T, ∫ η : Fin T → Fin n → ℝ,
          ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2 ∂μseq +
        rInput * ∑ k : Fin T, ∫ η : Fin T → Fin n → ℝ,
          ∑ r : Fin m, (π.evalControl η k r) ^ 2 ∂μseq := by
    have hadd := integral_add hint_xsum hint_usum
    have h1 : (∫ η : Fin T → Fin n → ℝ,
        qState * ∑ k : Fin T, ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2 ∂μseq) =
        qState * ∑ k : Fin T, ∫ η : Fin T → Fin n → ℝ,
          ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2 ∂μseq := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hint_state k i]
    have h2 : (∫ η : Fin T → Fin n → ℝ,
        rInput * ∑ k : Fin T, ∑ r : Fin m, (π.evalControl η k r) ^ 2 ∂μseq) =
        rInput * ∑ k : Fin T, ∫ η : Fin T → Fin n → ℝ,
          ∑ r : Fin m, (π.evalControl η k r) ^ 2 ∂μseq := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun r _ ↦ hint_ctrl k r]
    change (∫ η : Fin T → Fin n → ℝ,
        (fun η ↦ qState * ∑ k : Fin T, ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2) η +
        (fun η ↦ rInput * ∑ k : Fin T, ∑ r : Fin m, (π.evalControl η k r) ^ 2) η ∂μseq) = _
    rw [hadd, h1, h2]
  have hx_eq : (∑ k : Fin T, ∫ η : Fin T → Fin n → ℝ,
      ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2 ∂μseq) =
      (∑ k : Fin T, ∑ i : Fin n, ((predF A T x_τ + predG A B T π.gamma) k i) ^ 2) +
        (a ^ 2 / 3) * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
          (predH A T (Pi.single j (Pi.single c 1)) k i +
            predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2 := by
    have hinner : ∀ k : Fin T, (∫ η : Fin T → Fin n → ℝ,
        ∑ i : Fin n, (policyStateTraj A B x_τ π η k i) ^ 2 ∂μseq) =
        ∑ i : Fin n, (((predF A T x_τ + predG A B T π.gamma) k i) ^ 2 +
          (a ^ 2 / 3) * ∑ j : Fin T, ∑ c : Fin n,
            (predH A T (Pi.single j (Pi.single c 1)) k i +
              predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2) := by
      intro k
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_state k i]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨L, hL, hL_eval⟩ := hstate_lin k i
      have hsq_eq : (fun η : Fin T → Fin n → ℝ ↦ (policyStateTraj A B x_τ π η k i) ^ 2) =
          fun η ↦ ((predF A T x_τ + predG A B T π.gamma) k i + L η) ^ 2 := by
        ext η; rw [hL η]
      rw [hsq_eq, integral_affine_sq_symmIntervalProb ha]
      simp_rw [hL_eval]
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu_eq : (∑ k : Fin T, ∫ η : Fin T → Fin n → ℝ,
      ∑ r : Fin m, (π.evalControl η k r) ^ 2 ∂μseq) =
      (∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
        (a ^ 2 / 3) * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
          (π.lambda p r c) ^ 2 := by
    have hinner : ∀ k : Fin T, (∫ η : Fin T → Fin n → ℝ,
        ∑ r : Fin m, (π.evalControl η k r) ^ 2 ∂μseq) =
        ∑ r : Fin m, ((π.gamma k r) ^ 2 +
          (a ^ 2 / 3) * ∑ j : Fin T, ∑ c : Fin n,
            (π.evalGain (Pi.single j (Pi.single c 1)) k r) ^ 2) := by
      intro k
      rw [integral_finsetSum Finset.univ fun r _ ↦ hint_ctrl k r]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      obtain ⟨M, hM, hM_eval⟩ := hctrl_lin k r
      have hsq_eq : (fun η : Fin T → Fin n → ℝ ↦ (π.evalControl η k r) ^ 2) =
          fun η ↦ (π.gamma k r + M η) ^ 2 := by
        ext η; rw [hM η]
      rw [hsq_eq, integral_affine_sq_symmIntervalProb ha]
      simp_rw [hM_eval]
    have hlambda_sum : (∑ k : Fin T, ∑ r : Fin m, ∑ j : Fin T, ∑ c : Fin n,
        (π.evalGain (Pi.single j (Pi.single c 1)) k r) ^ 2) =
        ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2 := by
      have hterm : ∀ k j : Fin T, ∀ r : Fin m, ∀ c : Fin n,
          π.evalGain (Pi.single j (Pi.single c 1)) k r = π.lambdaBlock k j r c := by
        intro k j r c
        rw [DisturbanceAffinePolicy.evalGain_apply, Finset.sum_apply, Finset.sum_eq_single j]
        · simp [mulVec, dotProduct, Pi.single_apply]
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      simp_rw [hterm]
      rw [Finset.sum_comm]
      calc
        ∑ r : Fin m, ∑ k : Fin T, ∑ j : Fin T, ∑ c : Fin n, (π.lambdaBlock k j r c) ^ 2
          = ∑ r : Fin m, ∑ p : Fin T × Fin T, ∑ c : Fin n, (π.lambdaBlock p.1 p.2 r c) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Fintype.sum_prod_type]
        _ = ∑ r : Fin m, ∑ p : {p : Fin T × Fin T // p.2 < p.1},
              ∑ c : Fin n, (π.lambda p r c) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              fun p : Fin T × Fin T ↦ p.2 < p.1]
            have hzero : ∑ p ∈ Finset.univ.filter (fun p : Fin T × Fin T ↦ ¬p.2 < p.1),
                ∑ c : Fin n, (π.lambdaBlock p.1 p.2 r c) ^ 2 = 0 :=
              Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun c _ ↦ by
                rw [π.lambdaBlock_of_le (not_lt.mp (Finset.mem_filter.mp hp).2)]; simp
            rw [hzero, add_zero]
            refine Finset.sum_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, Subtype.ext rfl⟩)
              fun p hp ↦ Finset.sum_congr rfl fun c _ ↦ by
                rw [π.lambdaBlock_of_lt (Finset.mem_filter.mp hp).2]
        _ = ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
              (π.lambda p r c) ^ 2 := Finset.sum_comm
    have hsum_split : (∑ x : Fin T, ∑ r : Fin m, ((π.gamma x r) ^ 2 +
        (a ^ 2 / 3) * ∑ j : Fin T, ∑ c : Fin n,
          (π.evalGain (Pi.single j (Pi.single c 1)) x r) ^ 2)) =
        (∑ x : Fin T, ∑ r : Fin m, (π.gamma x r) ^ 2) +
          (a ^ 2 / 3) * ∑ x : Fin T, ∑ r : Fin m, ∑ j : Fin T, ∑ c : Fin n,
            (π.evalGain (Pi.single j (Pi.single c 1)) x r) ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hinner]
    rw [hsum_split, hlambda_sum]
  rw [hint_split, hx_eq, hu_eq, meanSquareQuadraticPolicyCost_def]

private def policyQuadPart {n m T : ℕ} (qState rInput varCoord : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (π : DisturbanceAffinePolicy m n T) : ℝ :=
  qState * ((∑ k : Fin T, ∑ i : Fin n, (predG A B T π.gamma k i) ^ 2) +
      varCoord * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
        (predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2) +
    rInput * ((∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
      varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
        (π.lambda p r c) ^ 2)

private lemma meanSquareQuadraticPolicyCost_add {n m T : ℕ} (qState rInput varCoord : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π Δ : DisturbanceAffinePolicy m n T) :
    ∃ linTerm : ℝ, ∀ s : ℝ,
      meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ (π + s • Δ) =
        meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ π +
          s * linTerm + s ^ 2 * policyQuadPart qState rInput varCoord A B Δ := by
  let f0 : Fin T → Fin n → ℝ := predF A T x_τ + predG A B T π.gamma
  let gΔ : Fin T → Fin n → ℝ := predG A B T Δ.gamma
  let h0 : Fin T → Fin n → Fin T → Fin n → ℝ := fun k i j c ↦
    predH A T (Pi.single j (Pi.single c 1)) k i +
      predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i
  let kΔ : Fin T → Fin n → Fin T → Fin n → ℝ := fun k i j c ↦
    predG A B T (Δ.evalGain (Pi.single j (Pi.single c 1))) k i
  let linTerm : ℝ :=
    qState * ((∑ k : Fin T, ∑ i : Fin n, 2 * f0 k i * gΔ k i) +
        varCoord * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
          2 * h0 k i j c * kΔ k i j c) +
      rInput * ((∑ k : Fin T, ∑ r : Fin m, 2 * π.gamma k r * Δ.gamma k r) +
        varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
          2 * π.lambda p r c * Δ.lambda p r c)
  refine ⟨linTerm, fun s ↦ ?_⟩
  have h1 : ∀ k i, ((predF A T x_τ + predG A B T (π + s • Δ).gamma) k i) ^ 2 =
      (f0 k i) ^ 2 + s * (2 * f0 k i * gΔ k i) + s ^ 2 * (gΔ k i) ^ 2 := fun k i ↦ by
    have heq : (predF A T x_τ + predG A B T (π + s • Δ).gamma) k i = f0 k i + s * gΔ k i := by
      simp [f0, gΔ, map_add, map_smul]; ring
    rw [heq]; ring
  have h2 : ∀ k i j c,
      (predH A T (Pi.single j (Pi.single c 1)) k i +
        predG A B T ((π + s • Δ).evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2 =
      (h0 k i j c) ^ 2 + s * (2 * h0 k i j c * kΔ k i j c) + s ^ 2 * (kΔ k i j c) ^ 2 :=
    fun k i j c ↦ by
      have heq : predH A T (Pi.single j (Pi.single c 1)) k i +
          predG A B T ((π + s • Δ).evalGain (Pi.single j (Pi.single c 1))) k i =
          h0 k i j c + s * kΔ k i j c := by
        have hg : (π + s • Δ).evalGain (Pi.single j (Pi.single c 1)) =
            π.evalGain (Pi.single j (Pi.single c 1)) +
              s • Δ.evalGain (Pi.single j (Pi.single c 1)) := by
          rw [DisturbanceAffinePolicy.add_evalGain, DisturbanceAffinePolicy.smul_evalGain]; rfl
        rw [hg, map_add, map_smul]; dsimp only [h0, kΔ]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]; ring
  have h3 : ∀ k r, ((π + s • Δ).gamma k r) ^ 2 =
      (π.gamma k r) ^ 2 + s * (2 * π.gamma k r * Δ.gamma k r) + s ^ 2 * (Δ.gamma k r) ^ 2 :=
    fun k r ↦ by
      simp only [DisturbanceAffinePolicy.add_gamma, DisturbanceAffinePolicy.smul_gamma,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h4 : ∀ p r c, ((π + s • Δ).lambda p r c) ^ 2 =
      (π.lambda p r c) ^ 2 + s * (2 * π.lambda p r c * Δ.lambda p r c) +
        s ^ 2 * (Δ.lambda p r c) ^ 2 := fun p r c ↦ by
    have heq : (π + s • Δ).lambda p r c = π.lambda p r c + s * Δ.lambda p r c := rfl
    rw [heq]; ring
  simp only [meanSquareQuadraticPolicyCost_def, h1, h2, h3, h4, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  dsimp only [linTerm, policyQuadPart, f0, gΔ, h0, kΔ]; ring

private lemma meanSquareQuadraticPolicyCost_combo {n m T : ℕ} (qState rInput varCoord : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π₁ π₂ : DisturbanceAffinePolicy m n T) {a b : ℝ} (hab : a + b = 1) :
    meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ (a • π₁ + b • π₂) =
      a * meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ π₁ +
        b * meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ π₂ -
        a * b * policyQuadPart qState rInput varCoord A B (π₁ - π₂) := by
  set U := a • π₁ + b • π₂
  set Δ := π₁ - π₂
  obtain ⟨L, hL⟩ := meanSquareQuadraticPolicyCost_add qState rInput varCoord A B x_τ U Δ
  have hb : b = 1 - a := by linarith
  have hU1 : U + b • Δ = π₁ := by ext <;> simp [U, Δ, hb] <;> ring
  have hU2 : U + (-a) • Δ = π₂ := by ext <;> simp [U, Δ, hb] <;> ring
  have e1 := hL b; have e2 := hL (-a)
  rw [hU1] at e1; rw [hU2] at e2; rw [e1, e2]
  have hlin : a * (meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ U + b * L +
      b ^ 2 * policyQuadPart qState rInput varCoord A B Δ) +
      b * (meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ U + -a * L +
      (-a) ^ 2 * policyQuadPart qState rInput varCoord A B Δ) -
      a * b * policyQuadPart qState rInput varCoord A B Δ =
      (a + b) * meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ U +
        a * b * (a + b - 1) * policyQuadPart qState rInput varCoord A B Δ := by ring
  rw [hlin, hab]; ring

/-- Continuity of `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost qState rInput varCoord A
B x_τ`. -/
theorem continuous_meanSquareQuadraticPolicyCost {n m T : ℕ} (qState rInput varCoord : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    Continuous (meanSquareQuadraticPolicyCost (m := m) (n := n) (T := T)
      qState rInput varCoord A B x_τ) := by
  have hgamma : Continuous fun π : DisturbanceAffinePolicy m n T ↦ π.gamma :=
    continuous_fst.comp DisturbanceAffinePolicy.continuousLinearEquivRaw.continuous
  have hlambda : ∀ p : {p : Fin T × Fin T // p.2 < p.1}, ∀ r : Fin m, ∀ c : Fin n,
      Continuous fun π : DisturbanceAffinePolicy m n T ↦ π.lambda p r c := fun p r c ↦
    (continuous_apply c).comp ((continuous_apply r).comp ((continuous_apply p).comp
      (continuous_snd.comp DisturbanceAffinePolicy.continuousLinearEquivRaw.continuous)))
  have hnom : Continuous fun π : DisturbanceAffinePolicy m n T ↦
      predF A T x_τ + predG A B T π.gamma :=
    continuous_const.add ((LinearMap.continuous_of_finiteDimensional (predG A B T)).comp hgamma)
  have hevalGain : ∀ j : Fin T, ∀ c : Fin n,
      Continuous fun π : DisturbanceAffinePolicy m n T ↦
        π.evalGain (Pi.single j (Pi.single c 1)) := fun j c ↦ by
    refine continuous_pi fun k ↦ continuous_pi fun r ↦ ?_
    simp only [DisturbanceAffinePolicy.evalGain_apply, Finset.sum_apply]
    refine continuous_finsetSum Finset.univ fun j' _ ↦ ?_
    by_cases hjk : j' < k
    · have heq : (fun π : DisturbanceAffinePolicy m n T ↦
          (π.lambdaBlock k j' *ᵥ
            (Pi.single (M := fun _ : Fin T ↦ Fin n → ℝ) j (Pi.single c 1) j')) r) =
          fun π ↦ ∑ c' : Fin n, π.lambda ⟨(k, j'), hjk⟩ r c' *
            (Pi.single (M := fun _ : Fin T ↦ Fin n → ℝ) j (Pi.single c 1) j' c') := by
        ext π; simp [DisturbanceAffinePolicy.lambdaBlock_of_lt _ hjk, mulVec, dotProduct]
      rw [heq]
      exact continuous_finsetSum Finset.univ fun c' _ ↦
        (hlambda ⟨(k, j'), hjk⟩ r c').mul continuous_const
    · have heq : (fun π : DisturbanceAffinePolicy m n T ↦
          (π.lambdaBlock k j' *ᵥ
            (Pi.single (M := fun _ : Fin T ↦ Fin n → ℝ) j (Pi.single c 1) j')) r) =
          fun _ ↦ 0 := by
        ext π; simp [DisturbanceAffinePolicy.lambdaBlock_of_le _ (not_lt.mp hjk)]
      rw [heq]; exact continuous_const
  rw [show meanSquareQuadraticPolicyCost (m := m) (n := n) (T := T) qState rInput varCoord A B x_τ =
      fun π ↦ qState * ((∑ k : Fin T, ∑ i : Fin n,
          ((predF A T x_τ + predG A B T π.gamma) k i) ^ 2) +
          varCoord * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
            (predH A T (Pi.single j (Pi.single c 1)) k i +
              predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2) +
        rInput * ((∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
          varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
            (π.lambda p r c) ^ 2) from
      funext (meanSquareQuadraticPolicyCost_def qState rInput varCoord A B x_τ)]
  refine (continuous_const.mul ((continuous_finsetSum Finset.univ fun k _ ↦
    continuous_finsetSum Finset.univ fun i _ ↦
      (((continuous_apply i).comp ((continuous_apply k).comp hnom)).pow 2)).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_finsetSum Finset.univ fun c _ ↦
            (continuous_const.add ((continuous_apply i).comp ((continuous_apply k).comp
              ((LinearMap.continuous_of_finiteDimensional (predG A B T)).comp
                (hevalGain j c))))).pow 2)))).add
    (continuous_const.mul ((continuous_finsetSum Finset.univ fun k _ ↦
      continuous_finsetSum Finset.univ fun r _ ↦
        (((continuous_apply r).comp ((continuous_apply k).comp hgamma)).pow 2)).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_finsetSum Finset.univ fun r _ ↦
          continuous_finsetSum Finset.univ fun c _ ↦ (hlambda p r c).pow 2))))

/-- Nonnegativity of `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost` whenever `0 ≤
qState`,
`0 ≤ rInput`, and `0 ≤ varCoord`. -/
theorem meanSquareQuadraticPolicyCost_nonneg {n m T : ℕ} {qState rInput varCoord : ℝ}
    (hq : 0 ≤ qState) (hr : 0 ≤ rInput) (hvar : 0 ≤ varCoord)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    0 ≤ meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ π := by
  rw [meanSquareQuadraticPolicyCost_def]
  refine add_nonneg (mul_nonneg hq (add_nonneg ?_ (mul_nonneg hvar ?_)))
    (mul_nonneg hr (add_nonneg ?_ (mul_nonneg hvar ?_)))
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_sq_disturbanceAffinePolicy_le {m n T : ℕ}
    (π : DisturbanceAffinePolicy m n T) :
    ‖π‖ ^ 2 ≤ (∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
      ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2 := by
  change ‖DisturbanceAffinePolicy.equivRaw π‖ ^ 2 ≤ _
  rw [Prod.norm_def]
  have h1 : ‖π.gamma‖ ^ 2 ≤ ∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2 := by
    let S := ∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm : ‖π.gamma‖ ≤ Real.sqrt S := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)]
      intro k
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)]
      intro r
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_trans
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r))
        (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k)))
    have hsq : ‖π.gamma‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [Real.sq_sqrt hS] at hsq
  have h2 : ‖(DisturbanceAffinePolicy.equivRaw π).2‖ ^ 2 ≤
      ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2 := by
    let S := ∑ p : {p : Fin T × Fin T // p.2 < p.1},
      ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm : ‖(DisturbanceAffinePolicy.equivRaw π).2‖ ≤ Real.sqrt S := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)]; intro p
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)]; intro r
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)]; intro c
      rw [DisturbanceAffinePolicy.equivRaw_apply_snd, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_trans
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c))
        (le_trans (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ r))
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p))))
    have hsq : ‖(DisturbanceAffinePolicy.equivRaw π).2‖ ^ 2 ≤ (Real.sqrt S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [Real.sq_sqrt hS] at hsq
  rcases le_total ‖(DisturbanceAffinePolicy.equivRaw π).1‖
      ‖(DisturbanceAffinePolicy.equivRaw π).2‖ with hmax | hmax
  · rw [max_eq_right hmax]
    exact h2.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · rw [max_eq_left hmax]
    exact h1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma policyQuadPart_pos_of_ne_zero {n m T : ℕ} {qState rInput varCoord : ℝ}
    (hq : 0 ≤ qState) (hr : 0 < rInput) (hvar : 0 < varCoord)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    {Δ : DisturbanceAffinePolicy m n T} (hΔ : Δ ≠ 0) :
    0 < policyQuadPart qState rInput varCoord A B Δ := by
  have hnorm_pos : 0 < ‖Δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hΔ)
  have hquad_ge : rInput * min 1 varCoord * ‖Δ‖ ^ 2 ≤
      policyQuadPart qState rInput varCoord A B Δ := by
    have hq_nonneg : 0 ≤ qState * ((∑ k : Fin T, ∑ i : Fin n, (predG A B T Δ.gamma k i) ^ 2) +
        varCoord * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
          (predG A B T (Δ.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2) :=
      mul_nonneg hq (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        sq_nonneg _) (mul_nonneg hvar.le (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
    have hmin_pos : 0 < min 1 varCoord := lt_min zero_lt_one hvar
    have hsum1 : min 1 varCoord * (∑ k : Fin T, ∑ r : Fin m, (Δ.gamma k r) ^ 2) ≤
        ∑ k : Fin T, ∑ r : Fin m, (Δ.gamma k r) ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (min_le_left _ _)
    have hsum2 : min 1 varCoord *
        (∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (Δ.lambda p r c) ^ 2) ≤
        varCoord *
          (∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
            (Δ.lambda p r c) ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hctrl : rInput * min 1 varCoord * ‖Δ‖ ^ 2 ≤
        rInput * ((∑ k : Fin T, ∑ r : Fin m, (Δ.gamma k r) ^ 2) +
          varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
            (Δ.lambda p r c) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (norm_sq_disturbanceAffinePolicy_le Δ)
        (mul_nonneg hr.le hmin_pos.le)
      have h2 := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hr.le
      linarith [show rInput * min 1 varCoord * ((∑ k : Fin T, ∑ r : Fin m, (Δ.gamma k r) ^ 2) +
        ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (Δ.lambda p r c) ^ 2) =
        rInput * (min 1 varCoord * (∑ k : Fin T, ∑ r : Fin m, (Δ.gamma k r) ^ 2) +
          min 1 varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
            (Δ.lambda p r c) ^ 2) by ring]
    dsimp only [policyQuadPart]; linarith
  exact lt_of_lt_of_le (mul_pos (mul_pos hr (lt_min zero_lt_one hvar)) hnorm_pos) hquad_ge

/-- Strict convexity of `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost` on `Set.univ`
whenever
`0 ≤ qState`, `0 < rInput`, and `0 < varCoord`. -/
theorem strictConvexOn_meanSquareQuadraticPolicyCost {n m T : ℕ} {qState rInput varCoord : ℝ}
    (hq : 0 ≤ qState) (hr : 0 < rInput) (hvar : 0 < varCoord)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ
      (meanSquareQuadraticPolicyCost (m := m) (n := n) (T := T) qState rInput varCoord A B x_τ) :=
  ⟨convex_univ, fun π₁ _ π₂ _ hne a b ha hb hab ↦ by
    rw [meanSquareQuadraticPolicyCost_combo qState rInput varCoord A B x_τ π₁ π₂ hab]
    have hpos := mul_pos (mul_pos ha hb)
      (policyQuadPart_pos_of_ne_zero hq hr hvar A B (sub_ne_zero.mpr hne))
    simp only [smul_eq_mul]; linarith⟩

/-- Quadratic coercivity of `Papers.arxiv_2207_12517.meanSquareQuadraticPolicyCost`: for `0 ≤
qState`,
`0 < rInput`, and `0 < varCoord`, there exists `c > 0` such that `c * ‖π‖^2` bounds the cost
from below for all `π`. -/
theorem exists_coercive_meanSquareQuadraticPolicyCost {n m T : ℕ} {qState rInput varCoord : ℝ}
    (hq : 0 ≤ qState) (hr : 0 < rInput) (hvar : 0 < varCoord)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    ∃ c > 0, ∀ π : DisturbanceAffinePolicy m n T,
      c * ‖π‖ ^ 2 ≤ meanSquareQuadraticPolicyCost qState rInput varCoord A B x_τ π := by
  refine ⟨rInput * min 1 varCoord, mul_pos hr (lt_min zero_lt_one hvar), fun π ↦ ?_⟩
  have hmin_pos : 0 < min 1 varCoord := lt_min zero_lt_one hvar
  have hq_nonneg : 0 ≤ qState * ((∑ k : Fin T, ∑ i : Fin n,
      ((predF A T x_τ + predG A B T π.gamma) k i) ^ 2) +
      varCoord * ∑ k : Fin T, ∑ i : Fin n, ∑ j : Fin T, ∑ c : Fin n,
        (predH A T (Pi.single j (Pi.single c 1)) k i +
          predG A B T (π.evalGain (Pi.single j (Pi.single c 1))) k i) ^ 2) :=
    mul_nonneg hq (add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _) (mul_nonneg hvar.le (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  have hsum1 : min 1 varCoord * (∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) ≤
      ∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2 :=
    mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (min_le_left _ _)
  have hsum2 : min 1 varCoord *
      (∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2) ≤
      varCoord *
        (∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
          (π.lambda p r c) ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (norm_sq_disturbanceAffinePolicy_le π)
    (mul_nonneg hr.le hmin_pos.le)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) hr.le
  rw [meanSquareQuadraticPolicyCost_def]
  linarith [show rInput * min 1 varCoord * ((∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
    ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n, (π.lambda p r c) ^ 2) =
    rInput * (min 1 varCoord * (∑ k : Fin T, ∑ r : Fin m, (π.gamma k r) ^ 2) +
      min 1 varCoord * ∑ p : {p : Fin T × Fin T // p.2 < p.1}, ∑ r : Fin m, ∑ c : Fin n,
        (π.lambda p r c) ^ 2) by ring]

/-- Continuity of `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost` under symmetric i.i.d.
uniform coordinate
disturbances on $[-a, a]$. -/
theorem continuous_expectedQuadraticPolicyCost {n m T : ℕ} {qState rInput a : ℝ} (ha : 0 < a)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    Continuous (expectedQuadraticPolicyCost (m := m) (n := n) (T := T) qState rInput A B x_τ
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha)) := by
  have heq : expectedQuadraticPolicyCost (m := m) (n := n) (T := T) qState rInput A B x_τ
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) =
      meanSquareQuadraticPolicyCost qState rInput (a ^ 2 / 3) A B x_τ :=
    funext (expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost qState rInput ha A B x_τ)
  rw [heq]; exact continuous_meanSquareQuadraticPolicyCost qState rInput (a ^ 2 / 3) A B x_τ

/-- Nonnegativity of `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost` under symmetric i.i.d.
uniform
coordinate disturbances on $[-a, a]$ when `0 ≤ qState` and `0 ≤ rInput`. -/
theorem expectedQuadraticPolicyCost_nonneg {n m T : ℕ} {qState rInput a : ℝ} (ha : 0 < a)
    (hq : 0 ≤ qState) (hr : 0 ≤ rInput)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ)
    (π : DisturbanceAffinePolicy m n T) :
    0 ≤ expectedQuadraticPolicyCost qState rInput A B x_τ
      (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) π := by
  rw [expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost qState rInput ha A B x_τ π]
  exact meanSquareQuadraticPolicyCost_nonneg hq hr (by positivity) A B x_τ π

/-- Strict convexity of `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost` under symmetric
i.i.d. uniform
coordinate disturbances on $[-a, a]$ whenever `0 ≤ qState` and `0 < rInput`. -/
theorem strictConvexOn_expectedQuadraticPolicyCost {n m T : ℕ} {qState rInput a : ℝ} (ha : 0 < a)
    (hq : 0 ≤ qState) (hr : 0 < rInput)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ
      (expectedQuadraticPolicyCost (m := m) (n := n) (T := T) qState rInput A B x_τ
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha)) := by
  have heq : expectedQuadraticPolicyCost (m := m) (n := n) (T := T) qState rInput A B x_τ
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) =
      meanSquareQuadraticPolicyCost qState rInput (a ^ 2 / 3) A B x_τ :=
    funext (expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost qState rInput ha A B x_τ)
  rw [heq]; exact strictConvexOn_meanSquareQuadraticPolicyCost hq hr (by positivity) A B x_τ

/-- Quadratic coercivity of `Papers.arxiv_2207_12517.expectedQuadraticPolicyCost` under symmetric
i.i.d. uniform
coordinate disturbances on $[-a, a]$ whenever `0 ≤ qState` and `0 < rInput`. -/
theorem exists_coercive_expectedQuadraticPolicyCost {n m T : ℕ} {qState rInput a : ℝ}
    (ha : 0 < a) (hq : 0 ≤ qState) (hr : 0 < rInput)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (x_τ : Fin n → ℝ) :
    ∃ c > 0, ∀ π : DisturbanceAffinePolicy m n T,
      c * ‖π‖ ^ 2 ≤ expectedQuadraticPolicyCost qState rInput A B x_τ
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : Fin n ↦ symmIntervalProb ha) π := by
  simp_rw [expectedQuadraticPolicyCost_eq_meanSquareQuadraticPolicyCost qState rInput ha A B x_τ]
  exact exists_coercive_meanSquareQuadraticPolicyCost hq hr (by positivity) A B x_τ

/-- Specialization to the Section V benchmark problem: for any sample size `M`, any scenarios
`ξ : Fin M → Θ × (Fin 5 → Fin 2 → ℝ)`, and any dynamics parametrization `(A, B)`, the
soft-constrained benchmark slack scenario program with objective `expectedQuadraticPolicyCost`
under `benchmarkDisturbanceHorizonLaw` and penalty `benchmarkSlackWeight` is always feasible and
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_benchmarkSlackScenarioProgram {Θ : Type*} {M : ℕ}
    (A : Θ → Matrix (Fin 2) (Fin 2) ℝ) (B : Θ → Matrix (Fin 2) (Fin 1) ℝ)
    (ξ : Fin M → Θ × (Fin 5 → Fin 2 → ℝ)) :
    let J₀ : DisturbanceAffinePolicy 1 2 5 → ℝ :=
      expectedQuadraticPolicyCost 1 (1 / 10) benchmarkSystemA benchmarkSystemB
        benchmarkInitialState benchmarkDisturbanceHorizonLaw
    let Feas : Set (DisturbanceAffinePolicy 1 2 5 × ℝ) :=
      {z ∈ slackPolicyDomain 1 2 5 |
        ∀ i : Fin M, slackTildef benchmarkStateConstraint A B benchmarkInitialState z
          (ξ i).1 (ξ i).2 ≤ 0}
    Feas.Nonempty ∧
      ∃! z, z ∈ Feas ∧ IsMinOn (slackPenalizedObj J₀ benchmarkSlackWeight) Feas z := by
  have hlaw : benchmarkDisturbanceHorizonLaw =
      Measure.pi fun _ : Fin 5 ↦ Measure.pi fun _ : Fin 2 ↦
        symmIntervalProb (a := 1 / 50) (by norm_num) := by
    simp [benchmarkDisturbanceHorizonLaw_def, benchmarkDisturbanceStepLaw_def]
  have hJ_cont : Continuous (expectedQuadraticPolicyCost 1 (1 / 10)
      benchmarkSystemA benchmarkSystemB benchmarkInitialState benchmarkDisturbanceHorizonLaw) := by
    rw [hlaw]; exact continuous_expectedQuadraticPolicyCost (by norm_num) benchmarkSystemA
      benchmarkSystemB benchmarkInitialState
  have hJ_sconv : StrictConvexOn ℝ Set.univ (expectedQuadraticPolicyCost 1 (1 / 10)
      benchmarkSystemA benchmarkSystemB benchmarkInitialState benchmarkDisturbanceHorizonLaw) := by
    rw [hlaw]; exact strictConvexOn_expectedQuadraticPolicyCost (by norm_num) zero_le_one
      (by norm_num) benchmarkSystemA benchmarkSystemB benchmarkInitialState
  have hJ_nonneg : ∀ π, 0 ≤ expectedQuadraticPolicyCost 1 (1 / 10)
      benchmarkSystemA benchmarkSystemB benchmarkInitialState benchmarkDisturbanceHorizonLaw π :=
    fun π ↦ by
      rw [hlaw]; exact expectedQuadraticPolicyCost_nonneg (by norm_num) zero_le_one (by norm_num)
        benchmarkSystemA benchmarkSystemB benchmarkInitialState π
  have hJ_coerc : ∃ c > 0, ∀ π, c * ‖π‖ ^ 2 ≤ expectedQuadraticPolicyCost 1 (1 / 10)
      benchmarkSystemA benchmarkSystemB benchmarkInitialState benchmarkDisturbanceHorizonLaw π := by
    simp_rw [hlaw]; exact exists_coercive_expectedQuadraticPolicyCost (by norm_num) zero_le_one
      (by norm_num) benchmarkSystemA benchmarkSystemB benchmarkInitialState
  exact existsUnique_isMinOn_slackPenalizedObj benchmarkStateConstraint
    continuous_benchmarkStateConstraint convexOn_benchmarkStateConstraint A B
    benchmarkInitialState ξ _ hJ_cont hJ_sconv hJ_nonneg hJ_coerc benchmarkSlackWeight_pos

end ExpectedQuadraticPolicyCost

end Papers.arxiv_2207_12517

