module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Edinburgh, Ari Ercole, Stephen J.
   Eglen, "Bayesian model selection for multilevel models using integrated likelihoods",
   arXiv:2207.02144 (v1), https://arxiv.org/abs/2207.02144. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_02144.LinearModel
public import Papers.arxiv_2207_02144.SimpleMultilevel
public import TauCeti.Probability.Distributions.Dirichlet.Moments
public import TauCeti.Probability.Distributions.InverseGamma.Moments

/-!
# Simulation Study and Minnesota Radon Model Parameterizations

Formalizes the mathematical definitions, exact algebraic reparameterizations, moment identities,
positive-definiteness verifications, and distance metrics in Sections 3 and 4 of Edinburgh,
Ercole, and Eglen (`arXiv:2207.02144v1`):

* **Section 3 (Simulation study)**: Prophet piecewise-linear and Fourier basis expansion
  $f_1(t) + f_2(t) = \langle \beta, g(t)\rangle$; Dirichlet group-weight distribution
  $\alpha = (2, \dots, J+1)$ with exact expectation $\mathbb{E}[p_j] = \frac{j+2}{J(J+3)/2}$ (and
  counterexample at $J = 15$ to the paper's printed $(j+1)/J^2$ expression); unit-interval
  centering of the group-varying covariate vector $z(t) \in \mathbb{R}^4$; positive definiteness of
  the simulation covariance matrices $S_1$, $S = \mathrm{diag}(S_1, \lambda I)$, $\Sigma_1$,
  $\Sigma = \mathrm{diag}(\Sigma_1, \lambda I)$, and the $4 \times 4$ tridiagonal random-effects
  covariance $S_h(\rho)$; inverse-gamma and normal-inverse-gamma variance expectations; and
  Mahalanobis posterior distance metrics.
* **Section 4 (Minnesota radon contamination)**: Binary indicator basis equivalence and exact
  linear/multilevel reparameterizations for all six candidate models $\mathcal{M}_0, \dots,
  \mathcal{M}_5$, including the intercept redundancy and county-level uranium collinearity in
  $\mathcal{M}_2$, empty-cell column pruning in $\mathcal{M}_3$ (reducing to dimension
  $|\gamma| + |\{j : \mathrm{hasFirstFloor}\,j\}|$), reduction of $\mathcal{M}_4$ and
  $\mathcal{M}_5$ to the multilevel models of Section 2, and positive definiteness of the
  $2 \times 2$ random-effects covariance in $\mathcal{M}_5$.

## Main declarations

* `Papers.arxiv_2207_02144.prophetTrend`, `Papers.arxiv_2207_02144.prophetFourier`,
  `Papers.arxiv_2207_02144.prophetBeta`, `Papers.arxiv_2207_02144.prophetFeatures`,
  `Papers.arxiv_2207_02144.prophetTrend_eq_indicator`,
  `Papers.arxiv_2207_02144.prophet_mean_eq_inner`: Prophet model linear basis identity.
* `Papers.arxiv_2207_02144.simDirichletAlpha`,
  `Papers.arxiv_2207_02144.integral_eval_simDirichlet`,
  `Papers.arxiv_2207_02144.erratum_simDirichlet_expectation`: Dirichlet group-probability mean
  and counterexample at $J = 15$.
* `Papers.arxiv_2207_02144.simGroupCovariates`,
  `Papers.arxiv_2207_02144.integral_simGroupCovariates_eq`: unit-interval centering of $z(t)$.
* `Papers.arxiv_2207_02144.posDef_simCovS1`, `Papers.arxiv_2207_02144.posDef_simCovS`,
  `Papers.arxiv_2207_02144.posDef_simPriorCov1`, `Papers.arxiv_2207_02144.posDef_simPriorCov`,
  `Papers.arxiv_2207_02144.posDef_blockDiagonal`,
  `Papers.arxiv_2207_02144.posDef_simGroupCov4`: positive definiteness of simulation covariances.
* `Papers.arxiv_2207_02144.mahalanobisDist`, `Papers.arxiv_2207_02144.sampleMean`,
  `Papers.arxiv_2207_02144.sampleCov`, `Papers.arxiv_2207_02144.marginalMahalanobisDist`,
  `Papers.arxiv_2207_02144.mahalanobisDist_eq_zero_iff`,
  `Papers.arxiv_2207_02144.posSemidef_sampleCov`,
  `Papers.arxiv_2207_02144.marginalMahalanobisDist_linearModel_sq`: posterior Mahalanobis
  distance properties and connection to `LinearModel`.
* `Papers.arxiv_2207_02144.radonM0_eq`, `Papers.arxiv_2207_02144.radonM1_eq`,
  `Papers.arxiv_2207_02144.radonM2_eq`, `Papers.arxiv_2207_02144.radonM2_uranium_collinear`,
  `Papers.arxiv_2207_02144.radonM2_intercept_collinear`,
  `Papers.arxiv_2207_02144.radonM3_eq`,
  `Papers.arxiv_2207_02144.radonM3_empty_firstFloor_invariance`,
  `Papers.arxiv_2207_02144.radonM3_pruned_eq`,
  `Papers.arxiv_2207_02144.radonM4_eq`, `Papers.arxiv_2207_02144.radonM5_eq`,
  `Papers.arxiv_2207_02144.posDef_radonM5GroupCov`: Minnesota radon model identities.

## Source correspondence

* `main.tex` (`arXiv:2207.02144v1`): Section 3 (lines 234–384) and
  Section 4 (lines 385–451).

## Formalization Notes

* Section 3 (line 249): for Dirichlet parameter $\alpha = (2, \dots, J+1)$, the component mean is
  $\mathbb{E}[p_j] = \frac{j+1}{J(J+3)/2}$ (1-based $j \in \{1, \dots, J\}$), rather than
  $(j+1)/J^2$ (formalized in `integral_eval_simDirichlet` and `erratum_simDirichlet_expectation`).
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_02144

section ProphetBasis

/-- Piecewise-linear trend component $f_1(t) = \lambda + \sum_{n=1}^{d_1} \delta_n \max(t - s_n, 0)$
of the Prophet model (Section 3, line 240). -/
def prophetTrend {d₁ : ℕ} (lam : ℝ) (delta s : Fin d₁ → ℝ) (t : ℝ) : ℝ :=
  lam + ∑ n : Fin d₁, delta n * max (t - s n) 0

/-- Definitional equation for `prophetTrend`. -/
theorem prophetTrend_def {d₁ : ℕ} (lam : ℝ) (delta s : Fin d₁ → ℝ) (t : ℝ) :
    prophetTrend lam delta s t = lam + ∑ n : Fin d₁, delta n * max (t - s n) 0 := by rfl

/-- Indicator-branch identity $(t - s_n) \mathbf{1}_{\{t > s_n\}} = \max(t - s_n, 0)$. -/
lemma sub_mul_indicator_Ioi_eq_max (t s₀ : ℝ) :
    (t - s₀) * Set.indicator (Set.Ioi s₀) (1 : ℝ → ℝ) t = max (t - s₀) 0 := by
  by_cases h : s₀ < t
  · simp [Set.mem_Ioi.mpr h, max_eq_left (sub_nonneg.mpr h.le)]
  · have hle : t ≤ s₀ := not_lt.mp h
    simp [Set.mem_Ioi.not.mpr h, max_eq_right (sub_nonpos.mpr hle)]

/-- `prophetTrend` agrees with the indicator formulation on line 240 of the source paper. -/
theorem prophetTrend_eq_indicator {d₁ : ℕ} (lam : ℝ) (delta s : Fin d₁ → ℝ) (t : ℝ) :
    lam + ∑ n : Fin d₁, delta n * ((t - s n) * Set.indicator (Set.Ioi (s n)) (1 : ℝ → ℝ) t) =
      prophetTrend lam delta s t := by
  simp_rw [sub_mul_indicator_Ioi_eq_max, prophetTrend_def]

/-- Truncated Fourier seasonality component
$f_2(t) = \sum_{n=1}^{d_2} (a_n \cos(2\pi n t / P) + b_n \sin(2\pi n t / P))$ (line 240). -/
noncomputable def prophetFourier {d₂ : ℕ} (a b : Fin d₂ → ℝ) (P t : ℝ) : ℝ :=
  ∑ n : Fin d₂,
    (a n * Real.cos (2 * Real.pi * ((n.val : ℝ) + 1) * t / P) +
      b n * Real.sin (2 * Real.pi * ((n.val : ℝ) + 1) * t / P))

/-- Definitional equation for `prophetFourier`. -/
theorem prophetFourier_def {d₂ : ℕ} (a b : Fin d₂ → ℝ) (P t : ℝ) :
    prophetFourier a b P t =
      ∑ n : Fin d₂,
        (a n * Real.cos (2 * Real.pi * ((n.val : ℝ) + 1) * t / P) +
          b n * Real.sin (2 * Real.pi * ((n.val : ℝ) + 1) * t / P)) := by rfl

/-- Stacked Prophet regression coefficient vector $\beta = (\lambda, \delta, a, b)$ in
`EuclideanSpace ℝ (Unit ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂)` (line 241). -/
noncomputable def prophetBeta {d₁ d₂ : ℕ} (lam : ℝ) (delta : Fin d₁ → ℝ)
    (a b : Fin d₂ → ℝ) :
    EuclideanSpace ℝ (Unit ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | .inl () => lam
    | .inr (.inl n) => delta n
    | .inr (.inr (.inl n)) => a n
    | .inr (.inr (.inr n)) => b n

/-- Definitional equation for `prophetBeta`. -/
theorem prophetBeta_def {d₁ d₂ : ℕ} (lam : ℝ) (delta : Fin d₁ → ℝ)
    (a b : Fin d₂ → ℝ) :
    prophetBeta lam delta a b =
      WithLp.toLp 2 fun idx ↦ match idx with
        | .inl () => lam
        | .inr (.inl n) => delta n
        | .inr (.inr (.inl n)) => a n
        | .inr (.inr (.inr n)) => b n := by rfl

/-- Stacked Prophet feature vector $g(t)$ in
`EuclideanSpace ℝ (Unit ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂)` (line 241). -/
noncomputable def prophetFeatures {d₁ d₂ : ℕ} (s : Fin d₁ → ℝ) (P t : ℝ) :
    EuclideanSpace ℝ (Unit ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂) :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | .inl () => 1
    | .inr (.inl n) => max (t - s n) 0
    | .inr (.inr (.inl n)) => Real.cos (2 * Real.pi * ((n.val : ℝ) + 1) * t / P)
    | .inr (.inr (.inr n)) => Real.sin (2 * Real.pi * ((n.val : ℝ) + 1) * t / P)

/-- Definitional equation for `prophetFeatures`. -/
theorem prophetFeatures_def {d₁ d₂ : ℕ} (s : Fin d₁ → ℝ) (P t : ℝ) :
    prophetFeatures s P t =
      WithLp.toLp 2 fun idx : Unit ⊕ Fin d₁ ⊕ Fin d₂ ⊕ Fin d₂ ↦ match idx with
        | .inl () => 1
        | .inr (.inl n) => max (t - s n) 0
        | .inr (.inr (.inl n)) => Real.cos (2 * Real.pi * ((n.val : ℝ) + 1) * t / P)
        | .inr (.inr (.inr n)) => Real.sin (2 * Real.pi * ((n.val : ℝ) + 1) * t / P) := by rfl

/-- **Prophet Model Linear Basis Expansion** (Section 3, line 238):
$f_1(t) + f_2(t) = \langle \beta, g(t)\rangle$. -/
theorem prophet_mean_eq_inner {d₁ d₂ : ℕ} (lam : ℝ) (delta s : Fin d₁ → ℝ)
    (a b : Fin d₂ → ℝ) (P t : ℝ) :
    prophetTrend lam delta s t + prophetFourier a b P t =
      ⟪prophetBeta lam delta a b, prophetFeatures s P t⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    prophetBeta, prophetFeatures, prophetTrend, prophetFourier, Finset.sum_add_distrib, one_mul]
  have h1 : (∑ n : Fin d₁, delta n * max (t - s n) 0) =
      ∑ n : Fin d₁, max (t - s n) 0 * delta n :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : (∑ n : Fin d₂, a n * Real.cos (2 * Real.pi * ((n.val : ℝ) + 1) * t / P)) =
      ∑ n : Fin d₂, Real.cos (2 * Real.pi * ((n.val : ℝ) + 1) * t / P) * a n :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h3 : (∑ n : Fin d₂, b n * Real.sin (2 * Real.pi * ((n.val : ℝ) + 1) * t / P)) =
      ∑ n : Fin d₂, Real.sin (2 * Real.pi * ((n.val : ℝ) + 1) * t / P) * b n :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2, h3, add_assoc]

end ProphetBasis

section SimulationDistributions

/-- Dirichlet concentration parameter vector $\alpha = (2, \dots, J+1)$ on `Fin J`
(0-indexed as $\alpha_j = j + 2$; Section 3, line 249). -/
def simDirichletAlpha (J : ℕ) (j : Fin J) : ℝ :=
  (j.val : ℝ) + 2

/-- Definitional equation for `simDirichletAlpha`. -/
theorem simDirichletAlpha_def (J : ℕ) (j : Fin J) :
    simDirichletAlpha J j = (j.val : ℝ) + 2 := by rfl

/-- Every entry of `simDirichletAlpha J` is strictly positive. -/
lemma simDirichletAlpha_pos (J : ℕ) (j : Fin J) : 0 < simDirichletAlpha J j := by
  dsimp [simDirichletAlpha]
  positivity

/-- For any positive number of groups `J ≠ 0`, `dirichletMeasure (simDirichletAlpha J)` is a
probability measure. -/
theorem isProbabilityMeasure_simDirichlet (J : ℕ) [NeZero J] :
    IsProbabilityMeasure (dirichletMeasure (simDirichletAlpha J)) :=
  TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (simDirichletAlpha_pos J)

/-- Sum of `simDirichletAlpha J` over `j : Fin J` equals $J(J + 3)/2$. -/
theorem sum_simDirichletAlpha (J : ℕ) :
    ∑ j : Fin J, simDirichletAlpha J j = (J : ℝ) * ((J : ℝ) + 3) / 2 := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [simDirichletAlpha, Fin.val_castSucc, Fin.val_last,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]
    ring

/-- Almost surely under `dirichletMeasure (simDirichletAlpha J)`, the group probabilities sum to
one (Section 3, line 249). -/
theorem ae_sum_eq_one_simDirichlet (J : ℕ) :
    ∀ᵐ p ∂dirichletMeasure (simDirichletAlpha J), ∑ j : Fin J, p j = 1 :=
  TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

/-- **Exact Dirichlet Group-Weight Expectation** (Section 3, line 249):
for $\alpha = (2, \dots, J+1)$, the expected value of the $j$-th group probability (0-indexed
$j \in \mathrm{Fin}\,J$, corresponding to 1-based $j+1$) is $\frac{j+2}{J(J+3)/2}$. -/
theorem integral_eval_simDirichlet (J : ℕ) (j : Fin J) :
    ∫ p, p j ∂dirichletMeasure (simDirichletAlpha J) =
      ((j.val : ℝ) + 2) / ((J : ℝ) * ((J : ℝ) + 3) / 2) := by
  rw [TauCeti.Probability.integral_eval_dirichletMeasure (simDirichletAlpha_pos J) j,
    simDirichletAlpha, sum_simDirichletAlpha]

/-- **Counterexample to Section 3 (line 249) Dirichlet Mean Formula**: at the paper's simulation
setting $J = 15$ and first group ($j = 0$, corresponding to 1-based $j = 1$ with $\alpha_1 = 2$),
`dirichletMeasure (simDirichletAlpha 15)` is a probability measure whose true expectation is
$2 / 135$, not $(1 + 1) / 15^2 = 2 / 225$. -/
theorem erratum_simDirichlet_expectation :
    IsProbabilityMeasure (dirichletMeasure (simDirichletAlpha 15)) ∧
      ∫ p, p (0 : Fin 15) ∂dirichletMeasure (simDirichletAlpha 15) ≠
        ((1 : ℝ) + 1) / (15 : ℝ) ^ 2 := by
  refine ⟨isProbabilityMeasure_simDirichlet 15, ?_⟩
  rw [integral_eval_simDirichlet]
  norm_num

/-- Centered group-varying covariate vector
$z(t) = (1, t - 0.5, \max(t - 0.4, 0) - 0.18, \max(t - 0.8, 0) - 0.02)$ in
`EuclideanSpace ℝ (Fin 4)` (Section 3, line 257). -/
noncomputable def simGroupCovariates (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, t - 1 / 2, max (t - 2 / 5) 0 - 9 / 50, max (t - 4 / 5) 0 - 1 / 50]

/-- Definitional equation for `simGroupCovariates`. -/
theorem simGroupCovariates_def (t : ℝ) :
    simGroupCovariates t =
      WithLp.toLp 2 ![1, t - 1 / 2, max (t - 2 / 5) 0 - 9 / 50, max (t - 4 / 5) 0 - 1 / 50] := by
  rfl

/-- Coordinate evaluation of `simGroupCovariates`. -/
@[simp]
lemma simGroupCovariates_apply (t : ℝ) (k : Fin 4) :
    simGroupCovariates t k =
      ![1, t - 1 / 2, max (t - 2 / 5) 0 - 9 / 50, max (t - 4 / 5) 0 - 1 / 50] k := by rfl

private lemma integral_max_sub_unit (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ t in (0 : ℝ)..1, max (t - c) 0 = (1 - c) ^ 2 / 2 := by
  have hint : Continuous fun t : ℝ ↦ max (t - c) 0 :=
    (continuous_id.sub continuous_const).max continuous_const
  have hsplit : ∫ t in (0 : ℝ)..1, max (t - c) 0 =
      (∫ t in (0 : ℝ)..c, max (t - c) 0) + (∫ t in c..1, max (t - c) 0) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable 0 c) (hint.intervalIntegrable c 1)).symm
  have hleft : ∫ t in (0 : ℝ)..c, max (t - c) 0 = 0 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ max (t - c) 0) (fun _ ↦ 0) (Set.uIcc 0 c) := by
      intro t ht
      rw [Set.uIcc_of_le hc0] at ht
      exact max_eq_right (by linarith [ht.2])
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hright : ∫ t in c..1, max (t - c) 0 = (1 - c) ^ 2 / 2 := by
    have hcongr : Set.EqOn (fun t : ℝ ↦ max (t - c) 0) (fun t ↦ t - c) (Set.uIcc c 1) := by
      intro t ht
      rw [Set.uIcc_of_le hc1] at ht
      exact max_eq_left (by linarith [ht.1])
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub
        (f := fun x : ℝ ↦ x) (g := fun _ ↦ c)
        ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable c 1)
        intervalIntegrable_const]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsplit, hleft, hright, zero_add]

/-- Unit-interval expectation of `simGroupCovariates` equals $(1, 0, 0, 0)$ (line 259). -/
theorem integral_simGroupCovariates_eq :
    (∫ t in (0 : ℝ)..1, simGroupCovariates t 0) = 1 ∧
      (∫ t in (0 : ℝ)..1, simGroupCovariates t 1) = 0 ∧
      (∫ t in (0 : ℝ)..1, simGroupCovariates t 2) = 0 ∧
      (∫ t in (0 : ℝ)..1, simGroupCovariates t 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [simGroupCovariates]
  · simp only [simGroupCovariates_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [intervalIntegral.integral_sub
      (f := fun x : ℝ ↦ x) (g := fun _ ↦ (1 / 2 : ℝ))
      ((by fun_prop : Continuous fun x : ℝ ↦ x).intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · simp only [simGroupCovariates_apply, Matrix.cons_val]
    have hint : Continuous fun t : ℝ ↦ max (t - 2 / 5) 0 :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [intervalIntegral.integral_sub (hint.intervalIntegrable 0 1) intervalIntegrable_const,
      integral_max_sub_unit (2 / 5) (by norm_num) (by norm_num)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · simp only [simGroupCovariates_apply, Matrix.cons_val]
    have hint : Continuous fun t : ℝ ↦ max (t - 4 / 5) 0 :=
      (continuous_id.sub continuous_const).max continuous_const
    rw [intervalIntegral.integral_sub (hint.intervalIntegrable 0 1) intervalIntegrable_const,
      integral_max_sub_unit (4 / 5) (by norm_num) (by norm_num)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    norm_num

/-- Inverse-gamma expected variance identities for the simulation priors $\mathcal{IG}(3, 0.4)$,
$\mathcal{IG}(3, 0.3)$, and $\mathcal{IG}(3, 0.1)$ (Section 3, lines 266–288). -/
theorem sim_inverseGamma_expectations :
    (∫ s2 : ℝ, s2 ∂inverseGammaMeasure 3 (2 / 5)) = 1 / 5 ∧
      (∫ s2 : ℝ, s2 ∂inverseGammaMeasure 3 (3 / 10)) +
        (∫ s2 : ℝ, s2 ∂inverseGammaMeasure 3 (1 / 10)) = 1 / 5 := by
  rw [TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) (by norm_num),
    TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- **NIG Variance Scaling Identity ($\mathcal{D}_3$, lines 282–285)**:
for $s^2 \sim \mathcal{IG}(3, 0.4)$ and $\gamma = 5 = 1/\mathbb{E}[s^2]$, we have
$\gamma\, \mathbb{E}[s^2] = 1$, so the marginal covariance of
$b \mid s^2 \sim \mathcal{N}(0, 5 s^2 S)$ is $S$. -/
theorem sim_nig_prior_variance_scale {κ : Type*} (S : Matrix κ κ ℝ) :
    IsProbabilityMeasure (inverseGammaMeasure 3 (2 / 5)) ∧
      (5 : ℝ) * (∫ s2 : ℝ, s2 ∂inverseGammaMeasure 3 (2 / 5)) = 1 ∧
      ((5 : ℝ) * (∫ s2 : ℝ, s2 ∂inverseGammaMeasure 3 (2 / 5))) • S = S := by
  have hprob : IsProbabilityMeasure (inverseGammaMeasure 3 (2 / 5)) :=
    TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure (by norm_num) (by norm_num)
  have hexp : (5 : ℝ) * (∫ s2 : ℝ, s2 ∂inverseGammaMeasure 3 (2 / 5)) = 1 := by
    rw [TauCeti.Probability.integral_id_inverseGammaMeasure (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hprob, hexp, by rw [hexp, one_smul]⟩

end SimulationDistributions

section CovariancePositiveDefiniteness

/-- The $6 \times 6$ simulation covariance block $S_1$ for the piece-wise linear Prophet
coefficients (Section 3, line 261). -/
def simCovS1 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => 1
    | 1, 1 => 4
    | 1, 2 | 2, 1 => -3
    | 1, 3 | 3, 1 => -1
    | 2, 2 => 5
    | 2, 3 | 3, 2 => -4
    | 2, 4 | 4, 2 => 2
    | 3, 3 => 10
    | 3, 4 | 4, 3 => -4
    | 4, 4 => 5
    | 4, 5 | 5, 4 => 2
    | 5, 5 => 6
    | _, _ => 0

/-- Definitional equation for `simCovS1`. -/
theorem simCovS1_def :
    simCovS1 = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => 4
      | 1, 2 | 2, 1 => -3
      | 1, 3 | 3, 1 => -1
      | 2, 2 => 5
      | 2, 3 | 3, 2 => -4
      | 2, 4 | 4, 2 => 2
      | 3, 3 => 10
      | 3, 4 | 4, 3 => -4
      | 4, 4 => 5
      | 4, 5 | 5, 4 => 2
      | 5, 5 => 6
      | _, _ => 0 := by rfl

/-- The $6 \times 6$ diagonal prior covariance block $\Sigma_1$ (Section 3, line 301). -/
def simPriorCov1 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.diagonal ![1, 4, 5, 10, 5, 6]

/-- Definitional equation for `simPriorCov1`. -/
theorem simPriorCov1_def :
    simPriorCov1 = Matrix.diagonal ![1, 4, 5, 10, 5, 6] := by rfl

/-- Full $46 \times 46$ simulation covariance matrix $S = \mathrm{diag}(S_1, \lambda I_{40})$
with $\lambda = 0.001$ (Section 3, lines 255 & 261). -/
noncomputable def simCovS : Matrix (Fin 6 ⊕ Fin 40) (Fin 6 ⊕ Fin 40) ℝ :=
  absorbedCov simCovS1 ((1 / 1000 : ℝ) • (1 : Matrix (Fin 40) (Fin 40) ℝ))

/-- Definitional equation for `simCovS`. -/
theorem simCovS_def :
    simCovS = absorbedCov simCovS1 ((1 / 1000 : ℝ) • (1 : Matrix (Fin 40) (Fin 40) ℝ)) := by rfl

/-- Full $46 \times 46$ diagonal prior covariance matrix
$\Sigma = \mathrm{diag}(\Sigma_1, \lambda I_{40})$ with $\lambda = 0.001$ (Section 3, line 301). -/
noncomputable def simPriorCov : Matrix (Fin 6 ⊕ Fin 40) (Fin 6 ⊕ Fin 40) ℝ :=
  absorbedCov simPriorCov1 ((1 / 1000 : ℝ) • (1 : Matrix (Fin 40) (Fin 40) ℝ))

/-- Definitional equation for `simPriorCov`. -/
theorem simPriorCov_def :
    simPriorCov =
      absorbedCov simPriorCov1 ((1 / 1000 : ℝ) • (1 : Matrix (Fin 40) (Fin 40) ℝ)) := by rfl

private lemma eq_zero_of_pos_mul_sq_nonpos (c : ℝ) {u : ℝ}
    (hc : 0 < c) (hle : c * u ^ 2 ≤ 0) : u = 0 := by
  have h2 : 0 ≤ c * u ^ 2 := mul_nonneg hc.le (sq_nonneg u)
  have h3 : c * u ^ 2 = 0 := le_antisymm hle h2
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left hc.ne')

/-- `simCovS1` is symmetric positive definite (`PosDef`). -/
theorem posDef_simCovS1 : simCovS1.PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * simCovS1 i j * xj) =
        1 * x 0 ^ 2 +
          4 * (x 1 - 3 / 4 * x 2 - 1 / 4 * x 3) ^ 2 +
          11 / 4 * (x 2 - 19 / 11 * x 3 + 8 / 11 * x 4) ^ 2 +
          17 / 11 * (x 3 - 6 / 17 * x 4) ^ 2 +
          57 / 17 * (x 4 + 34 / 57 * x 5) ^ 2 +
          274 / 57 * x 5 ^ 2 := by
      simp only [star_trivial]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner : ∀ i : Fin 6, (x.sum fun j xj ↦ x i * simCovS1 i j * xj) =
          ∑ j : Fin 6, x i * simCovS1 i j * x j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      simp_rw [hinner, Fin.sum_univ_six, simCovS1, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have hs0 : 0 ≤ 1 * x 0 ^ 2 := by positivity
    have hs1 : 0 ≤ 4 * (x 1 - 3 / 4 * x 2 - 1 / 4 * x 3) ^ 2 := by positivity
    have hs2 : 0 ≤ 11 / 4 * (x 2 - 19 / 11 * x 3 + 8 / 11 * x 4) ^ 2 := by positivity
    have hs3 : 0 ≤ 17 / 11 * (x 3 - 6 / 17 * x 4) ^ 2 := by positivity
    have hs4 : 0 ≤ 57 / 17 * (x 4 + 34 / 57 * x 5) ^ 2 := by positivity
    have hs5 : 0 ≤ 274 / 57 * x 5 ^ 2 := by positivity
    have h0 : x 0 = 0 := eq_zero_of_pos_mul_sq_nonpos 1 one_pos (by linarith)
    have h5 : x 5 = 0 := eq_zero_of_pos_mul_sq_nonpos (274 / 57) (by norm_num) (by linarith)
    have h4 : x 4 + 34 / 57 * x 5 = 0 :=
      eq_zero_of_pos_mul_sq_nonpos (57 / 17) (by norm_num) (by linarith)
    have h4' : x 4 = 0 := by linarith
    have h3 : x 3 - 6 / 17 * x 4 = 0 :=
      eq_zero_of_pos_mul_sq_nonpos (17 / 11) (by norm_num) (by linarith)
    have h3' : x 3 = 0 := by linarith
    have h2 : x 2 - 19 / 11 * x 3 + 8 / 11 * x 4 = 0 :=
      eq_zero_of_pos_mul_sq_nonpos (11 / 4) (by norm_num) (by linarith)
    have h2' : x 2 = 0 := by linarith
    have h1 : x 1 - 3 / 4 * x 2 - 1 / 4 * x 3 = 0 :=
      eq_zero_of_pos_mul_sq_nonpos 4 (by norm_num) (by linarith)
    have h1' : x 1 = 0 := by linarith
    apply hx
    ext i
    fin_cases i <;> simp [h0, h1', h2', h3', h4', h5]

/-- `simPriorCov1` is symmetric positive definite (`PosDef`). -/
theorem posDef_simPriorCov1 : simPriorCov1.PosDef := by
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Block-diagonal combination `Matrix.fromBlocks A 0 0 B` of two positive-definite matrices is
positive definite. -/
theorem posDef_blockDiagonal {ι₁ ι₂ : Type*} {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B).PosDef := by
  rw [← absorbedCov_def]
  exact posDef_absorbedCov hA hB

/-- Full $46 \times 46$ simulation covariance matrix `simCovS` is symmetric positive definite. -/
theorem posDef_simCovS : simCovS.PosDef :=
  posDef_absorbedCov posDef_simCovS1 (Matrix.PosDef.one.smul (by norm_num))

/-- Full $46 \times 46$ diagonal prior covariance matrix `simPriorCov` is symmetric positive
definite. -/
theorem posDef_simPriorCov : simPriorCov.PosDef :=
  posDef_absorbedCov posDef_simPriorCov1 (Matrix.PosDef.one.smul (by norm_num))

/-- The $4 \times 4$ tridiagonal group covariance matrix $S_h$ in $\mathcal{D}_2$ and
$\mathcal{M}_2$ (Section 3, lines 277 and 317). -/
def simGroupCov4 (s₁ s₂ s₃ s₄ rho : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => s₁ ^ 2
    | 1, 1 => s₂ ^ 2
    | 1, 2 | 2, 1 => rho * s₂ * s₃
    | 2, 2 => s₃ ^ 2
    | 2, 3 | 3, 2 => rho * s₃ * s₄
    | 3, 3 => s₄ ^ 2
    | _, _ => 0

/-- Definitional equation for `simGroupCov4`. -/
theorem simGroupCov4_def (s₁ s₂ s₃ s₄ rho : ℝ) :
    simGroupCov4 s₁ s₂ s₃ s₄ rho =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => s₁ ^ 2
        | 1, 1 => s₂ ^ 2
        | 1, 2 | 2, 1 => rho * s₂ * s₃
        | 2, 2 => s₃ ^ 2
        | 2, 3 | 3, 2 => rho * s₃ * s₄
        | 3, 3 => s₄ ^ 2
        | _, _ => 0 := by rfl

/-- `simGroupCov4` is symmetric positive definite whenever $s_1, s_2, s_3, s_4 > 0$ and
$\rho^2 < 1/4$ (in particular at the paper's $\rho = 0.2$). -/
theorem posDef_simGroupCov4 {s₁ s₂ s₃ s₄ rho : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₃ : 0 < s₃) (hs₄ : 0 < s₄)
    (hrho : rho ^ 2 < 1 / 4) :
    (simGroupCov4 s₁ s₂ s₃ s₄ rho).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [simGroupCov4]
  · have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * simGroupCov4 s₁ s₂ s₃ s₄ rho i j * xj) =
        1 * (s₁ * x 0) ^ 2 +
          1 / 2 * (s₂ * x 1) ^ 2 +
          1 / 2 * (s₂ * x 1 + 2 * rho * s₃ * x 2) ^ 2 +
          (1 / 2 - 2 * rho ^ 2) * (s₃ * x 2) ^ 2 +
          1 / 2 * (s₃ * x 2 + 2 * rho * s₄ * x 3) ^ 2 +
          (1 - 2 * rho ^ 2) * (s₄ * x 3) ^ 2 := by
      simp only [star_trivial]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner : ∀ i : Fin 4,
          (x.sum fun j xj ↦ x i * simGroupCov4 s₁ s₂ s₃ s₄ rho i j * xj) =
            ∑ j : Fin 4, x i * simGroupCov4 s₁ s₂ s₃ s₄ rho i j * x j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      simp_rw [hinner, Fin.sum_univ_four, simGroupCov4, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    have hc1 : 0 < 1 / 2 - 2 * rho ^ 2 := by linarith
    have hc2 : 0 < 1 - 2 * rho ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have hs0 : 0 ≤ 1 * (s₁ * x 0) ^ 2 := by positivity
    have hsq1 : 0 ≤ 1 / 2 * (s₂ * x 1) ^ 2 := by positivity
    have hsq12 : 0 ≤ 1 / 2 * (s₂ * x 1 + 2 * rho * s₃ * x 2) ^ 2 := by positivity
    have hsq2 : 0 ≤ (1 / 2 - 2 * rho ^ 2) * (s₃ * x 2) ^ 2 := by positivity
    have hsq23 : 0 ≤ 1 / 2 * (s₃ * x 2 + 2 * rho * s₄ * x 3) ^ 2 := by positivity
    have hsq3 : 0 ≤ (1 - 2 * rho ^ 2) * (s₄ * x 3) ^ 2 := by positivity
    have h0 : s₁ * x 0 = 0 := eq_zero_of_pos_mul_sq_nonpos 1 one_pos (by linarith)
    have h1 : s₂ * x 1 = 0 := eq_zero_of_pos_mul_sq_nonpos (1 / 2) (by norm_num) (by linarith)
    have h2 : s₃ * x 2 = 0 := eq_zero_of_pos_mul_sq_nonpos (1 / 2 - 2 * rho ^ 2) hc1 (by linarith)
    have h3 : s₄ * x 3 = 0 := eq_zero_of_pos_mul_sq_nonpos (1 - 2 * rho ^ 2) hc2 (by linarith)
    apply hx
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp h0).resolve_left hs₁.ne'
    · exact (mul_eq_zero.mp h1).resolve_left hs₂.ne'
    · exact (mul_eq_zero.mp h2).resolve_left hs₃.ne'
    · exact (mul_eq_zero.mp h3).resolve_left hs₄.ne'

end CovariancePositiveDefiniteness

section MahalanobisMetrics

section SampleMoments

variable {κ : Type*}

/-- Sample mean $\bar{\beta} = \frac{1}{N} \sum_{n=1}^N \beta_n$ of an MCMC posterior trace
(Section 3, line 362). -/
noncomputable def sampleMean {N : ℕ} (βs : Fin N → EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, βs n

/-- Definitional equation for `sampleMean`. -/
theorem sampleMean_def {N : ℕ} (βs : Fin N → EuclideanSpace ℝ κ) :
    sampleMean βs = (N : ℝ)⁻¹ • ∑ n : Fin N, βs n := by rfl

/-- Unbiased sample covariance matrix
$V = \frac{1}{N - 1} \sum_{n=1}^N (\beta_n - \bar{\beta})(\beta_n - \bar{\beta})^T$
(Section 3, line 362). -/
noncomputable def sampleCov {N : ℕ} (βs : Fin N → EuclideanSpace ℝ κ) :
    Matrix κ κ ℝ :=
  let m := sampleMean βs;
  ((N : ℝ) - 1)⁻¹ •
    ∑ n : Fin N, Matrix.vecMulVec (βs n - m).ofLp (βs n - m).ofLp

/-- Definitional equation for `sampleCov`. -/
theorem sampleCov_def {N : ℕ} (βs : Fin N → EuclideanSpace ℝ κ) :
    sampleCov βs =
      ((N : ℝ) - 1)⁻¹ •
        ∑ n : Fin N, Matrix.vecMulVec (βs n - sampleMean βs).ofLp
          (βs n - sampleMean βs).ofLp := by rfl

/-- `sampleMean` of a constant trace of length `N > 0` equals that constant vector. -/
theorem sampleMean_const {N : ℕ} (hN : 0 < N) (c : EuclideanSpace ℝ κ) :
    sampleMean (fun _ : Fin N ↦ c) = c := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sampleMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNr, one_smul]

/-- For `1 < N`, the unbiased sample covariance matrix `sampleCov βs` is symmetric positive
semidefinite. -/
theorem posSemidef_sampleCov {N : ℕ} (hN : 1 < N) (βs : Fin N → EuclideanSpace ℝ κ) :
    (sampleCov βs).PosSemidef := by
  have hsum : (∑ n : Fin N,
      Matrix.vecMulVec (βs n - sampleMean βs).ofLp
        (βs n - sampleMean βs).ofLp).PosSemidef :=
    Matrix.posSemidef_sum _ fun n _ ↦ posSemidef_vecMulVec_self _
  have hscale : 0 ≤ ((N : ℝ) - 1)⁻¹ := by
    have h1 : (1 : ℝ) < (N : ℝ) := Nat.one_lt_cast.mpr hN
    exact inv_nonneg.mpr (by linarith)
  rw [sampleCov_def]
  exact hsum.smul hscale

end SampleMoments

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Mahalanobis Distance** $d_M(b, \mu, \Sigma) = \sqrt{(b - \mu)^T \Sigma^{-1}(b - \mu)}$
between a vector `b` and a distribution with mean `μ` and covariance `cov` (Section 3, line 354). -/
noncomputable def mahalanobisDist (b μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) : ℝ :=
  Real.sqrt ⟪b - μ, cov⁻¹.toEuclideanLin (b - μ)⟫

/-- Definitional equation for `mahalanobisDist`. -/
theorem mahalanobisDist_def (b μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) :
    mahalanobisDist b μ cov = Real.sqrt ⟪b - μ, cov⁻¹.toEuclideanLin (b - μ)⟫ := by rfl

/-- Marginal-likelihood averaged Mahalanobis distance
$\sqrt{\frac{1}{N}\sum_{n=1}^N (b - \tilde{\mu}_n)^T \tilde{\Sigma}_n^{-1}(b - \tilde{\mu}_n)}$
(Section 3, line 360). -/
noncomputable def marginalMahalanobisDist {N : ℕ} (b : EuclideanSpace ℝ κ)
    (μ_tilde : Fin N → EuclideanSpace ℝ κ) (cov_tilde_inv : Fin N → Matrix κ κ ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ *
    ∑ n : Fin N, ⟪b - μ_tilde n, (cov_tilde_inv n).toEuclideanLin (b - μ_tilde n)⟫)

/-- Definitional equation for `marginalMahalanobisDist`. -/
theorem marginalMahalanobisDist_def {N : ℕ} (b : EuclideanSpace ℝ κ)
    (μ_tilde : Fin N → EuclideanSpace ℝ κ) (cov_tilde_inv : Fin N → Matrix κ κ ℝ) :
    marginalMahalanobisDist b μ_tilde cov_tilde_inv =
      Real.sqrt ((N : ℝ)⁻¹ *
        ∑ n : Fin N, ⟪b - μ_tilde n, (cov_tilde_inv n).toEuclideanLin (b - μ_tilde n)⟫) := by rfl

/-- `mahalanobisDist` is always nonnegative. -/
theorem mahalanobisDist_nonneg (b μ : EuclideanSpace ℝ κ) (cov : Matrix κ κ ℝ) :
    0 ≤ mahalanobisDist b μ cov :=
  Real.sqrt_nonneg _

/-- For symmetric positive-definite `cov`, `mahalanobisDist b μ cov = 0` iff `b = μ`. -/
theorem mahalanobisDist_eq_zero_iff (b μ : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef) :
    mahalanobisDist b μ cov = 0 ↔ b = μ := by
  have hnonneg : 0 ≤ ⟪b - μ, cov⁻¹.toEuclideanLin (b - μ)⟫ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hcov.inv.posSemidef).inner_nonneg_right _
  rw [mahalanobisDist_def, Real.sqrt_eq_zero hnonneg]
  constructor
  · intro hinner
    by_contra hne
    have hdiff : b - μ ≠ 0 := sub_ne_zero.mpr hne
    have hv : (Finsupp.equivFunOnFinite.symm (b - μ).ofLp) ≠ 0 := by
      intro h0
      apply hdiff
      ext a
      exact congr_fun (congr_arg DFunLike.coe h0) a
    have hpos := hcov.inv.2 hv
    have heq : (Finsupp.equivFunOnFinite.symm (b - μ).ofLp).sum
        (fun i x ↦ (Finsupp.equivFunOnFinite.symm (b - μ).ofLp).sum
          (fun j y ↦ star x * cov⁻¹ i j * y)) =
        ⟪b - μ, cov⁻¹.toEuclideanLin (b - μ)⟫ := by
      rw [inner_toEuclideanLin_eq_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    linarith
  · intro h
    subst h
    simp

/-- `marginalMahalanobisDist` is always nonnegative. -/
theorem marginalMahalanobisDist_nonneg {N : ℕ} (b : EuclideanSpace ℝ κ)
    (μ_tilde : Fin N → EuclideanSpace ℝ κ) (cov_tilde_inv : Fin N → Matrix κ κ ℝ) :
    0 ≤ marginalMahalanobisDist b μ_tilde cov_tilde_inv :=
  Real.sqrt_nonneg _

/-- **Marginal Mahalanobis Distance Identity for $\mathcal{M}_0$** (Section 3, line 360):
substituting `linearPostMean` ($\tilde{\mu}(\sigma^2_n)$) and `linearPostPrecision`
($\tilde{\Sigma}^{-1}(\sigma^2_n)$) into `marginalMahalanobisDist` equals the trace-averaged
squared `mahalanobisDist`. -/
theorem marginalMahalanobisDist_linearModel_sq {Ω : Type*} [Fintype Ω]
    {N : ℕ} (x : Ω → EuclideanSpace ℝ κ) (y : Ω → ℝ) (μ b : EuclideanSpace ℝ κ)
    {cov : Matrix κ κ ℝ} (hcov : cov.PosDef)
    (σ2s : Fin N → ℝ) (hσ : ∀ n : Fin N, 0 < σ2s n) :
    (marginalMahalanobisDist b
        (fun n ↦ linearPostMean x y μ cov (σ2s n))
        (fun n ↦ linearPostPrecision x cov (σ2s n))) ^ 2 =
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        (mahalanobisDist b (linearPostMean x y μ cov (σ2s n))
          (linearPostCov x cov (σ2s n))) ^ 2 := by
  have hterm : ∀ n : Fin N,
      0 ≤ ⟪b - linearPostMean x y μ cov (σ2s n),
        (linearPostPrecision x cov (σ2s n)).toEuclideanLin
          (b - linearPostMean x y μ cov (σ2s n))⟫ := fun n ↦
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (posDef_linearPostPrecision x hcov (hσ n)).posSemidef).inner_nonneg_right _
  have hsum_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
      ⟪b - linearPostMean x y μ cov (σ2s n),
        (linearPostPrecision x cov (σ2s n)).toEuclideanLin
          (b - linearPostMean x y μ cov (σ2s n))⟫ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ ↦ hterm n)
  rw [marginalMahalanobisDist_def, Real.sq_sqrt hsum_nonneg]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hinv : (linearPostCov x cov (σ2s n))⁻¹ = linearPostPrecision x cov (σ2s n) := by
    rw [linearPostCov_def]
    exact Matrix.nonsing_inv_nonsing_inv _
      (posDef_linearPostPrecision x hcov (hσ n)).det_pos.ne'.isUnit
  rw [mahalanobisDist_def, hinv, Real.sq_sqrt (hterm n)]

end MahalanobisMetrics

section MinnesotaRadonModels

/-- Binary floor indicator basis identity
$(1 - t, t) = (\mathbf{1}_{\{t=0\}}, \mathbf{1}_{\{t=1\}})$ for $t \in \{0, 1\}$ (Section 4,
line 389). -/
theorem binary_floor_indicator_eq {t : ℝ} (ht : t = 0 ∨ t = 1) :
    1 - t = Set.indicator ({0} : Set ℝ) 1 t ∧
      t = Set.indicator ({1} : Set ℝ) 1 t := by
  rcases ht with rfl | rfl <;> simp

/-- **Model $\mathcal{M}_0$ (Complete Pooling, line 394)**:
$a + b t_i = \langle (a, b + a), (1 - t_i, t_i)\rangle$. -/
theorem radonM0_eq (a b t : ℝ) :
    a + b * t =
      ⟪(WithLp.toLp 2 ![a, b + a] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1 - t, t] : EuclideanSpace ℝ (Fin 2))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- **Model $\mathcal{M}_1$ (Complete Pooling with County Uranium, line 398)**:
$a + b t_i + c v_{g(i)} = \langle (a, b + a, c), (1 - t_i, t_i, v_{g(i)})\rangle$. -/
theorem radonM1_eq (a b c t v : ℝ) :
    a + b * t + c * v =
      ⟪(WithLp.toLp 2 ![a, b + a, c] : EuclideanSpace ℝ (Fin 3)),
        (WithLp.toLp 2 ![1 - t, t, v] : EuclideanSpace ℝ (Fin 3))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  ring

/-- **Model $\mathcal{M}_2$ (Unpooled Intercept, line 403)**:
$a_{g(i)} + a + b t_i = \langle \beta_{\mathcal{M}_2}, x_{\mathcal{M}_2, i}\rangle$ on
`EuclideanSpace ℝ (γ ⊕ Fin 2)`. -/
theorem radonM2_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    (a_grp : γ → ℝ) (a b t : ℝ) (g_i : γ) :
    a_grp g_i + a + b * t =
      ⟪(WithLp.toLp 2 (Sum.elim a_grp ![a, a + b]) : EuclideanSpace ℝ (γ ⊕ Fin 2)),
        (WithLp.toLp 2 (Sum.elim (fun j ↦ if g_i = j then (1 : ℝ) else 0) ![1 - t, t]) :
          EuclideanSpace ℝ (γ ⊕ Fin 2))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [Finset.sum_ite_eq]
  ring

/-- **Model $\mathcal{M}_2$ Intercept Redundancy & County-Predictor Collinearity (lines 401, 444)**:
the group indicators sum to $1$, and any county-level covariate $v_{g(i)}$ is an exact linear
combination of the group indicators. -/
theorem radonM2_uranium_collinear {γ : Type*} [Fintype γ] [DecidableEq γ]
    (v : γ → ℝ) (g_i : γ) :
    (∑ j : γ, (if g_i = j then (1 : ℝ) else 0)) = 1 ∧
      v g_i = ∑ j : γ, v j * (if g_i = j then (1 : ℝ) else 0) := by
  simp [Finset.sum_ite_eq]

/-- **Model $\mathcal{M}_2$ Floor-Indicator Redundancy (line 403 & Table 2 line 444)**:
$(1 - t) + t = \sum_{j \in \gamma} \mathbf{1}_{\{g(i)=j\}}$, reducing the column rank from
$|\gamma| + 2$ to $|\gamma| + 1$ ($87 \to 86$ for $J = 85$). -/
theorem radonM2_intercept_collinear {γ : Type*} [Fintype γ] [DecidableEq γ]
    (t : ℝ) (g_i : γ) :
    (1 - t) + t = ∑ j : γ, (if g_i = j then (1 : ℝ) else 0) := by
  simp [Finset.sum_ite_eq]

/-- **Model $\mathcal{M}_3$ (No Pooling, line 408)**:
$a_{g(i)} + b_{g(i)} t_i = \langle \beta_{\mathcal{M}_3}, x_{\mathcal{M}_3, i}\rangle$ on
`EuclideanSpace ℝ (γ ⊕ γ)`. -/
theorem radonM3_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    (a_grp b_grp : γ → ℝ) (t : ℝ) (g_i : γ) :
    a_grp g_i + b_grp g_i * t =
      ⟪(WithLp.toLp 2 (Sum.elim a_grp (fun j ↦ b_grp j + a_grp j)) :
          EuclideanSpace ℝ (γ ⊕ γ)),
        (WithLp.toLp 2 (Sum.elim
            (fun j ↦ if g_i = j then 1 - t else 0)
            (fun j ↦ if g_i = j then t else 0)) :
          EuclideanSpace ℝ (γ ⊕ γ))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp [Finset.sum_ite_eq]
  ring

/-- **Model $\mathcal{M}_3$ Empty-Cell Pruning Invariance (line 406)**:
zeroing out first-floor slope coordinates for counties with zero first-floor measurements
($t_i = 0$ for all $i$ in group $j$) leaves the linear predictor unchanged. -/
theorem radonM3_empty_firstFloor_invariance {γ : Type*} [Fintype γ] [DecidableEq γ]
    (a_grp b_grp : γ → ℝ) (hasFirstFloor : γ → Bool) (t : ℝ) (g_i : γ)
    (hcell : hasFirstFloor g_i = false → t = 0) :
    a_grp g_i + b_grp g_i * t =
      ⟪(WithLp.toLp 2 (Sum.elim a_grp (fun j ↦ b_grp j + a_grp j)) :
          EuclideanSpace ℝ (γ ⊕ γ)),
        (WithLp.toLp 2 (Sum.elim
            (fun j ↦ if g_i = j then 1 - t else 0)
            (fun j ↦ if g_i = j ∧ hasFirstFloor j = true then t else 0)) :
          EuclideanSpace ℝ (γ ⊕ γ))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ j : γ, (if g_i = j then 1 - t else 0) * a_grp j) = (1 - t) * a_grp g_i := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ j : γ,
      (if g_i = j ∧ hasFirstFloor j = true then t else 0) * (b_grp j + a_grp j)) =
      if hasFirstFloor g_i = true then t * (b_grp g_i + a_grp g_i) else 0 := by
    by_cases hf : hasFirstFloor g_i = true
    · have hiff : ∀ j : γ, (g_i = j ∧ hasFirstFloor j = true) ↔ g_i = j := fun j ↦
        ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hf⟩⟩
      simp [hiff, hf, Finset.sum_ite_eq]
    · have hfalse : ∀ j : γ, ¬ (g_i = j ∧ hasFirstFloor j = true) := fun j h ↦ hf (h.1 ▸ h.2)
      simp [hfalse, hf]
  rw [h1, h2]
  by_cases hf : hasFirstFloor g_i = true
  · simp only [hf, ↓reduceIte]; ring
  · have hfb : hasFirstFloor g_i = false := Bool.eq_false_iff.mpr hf
    rw [hcell hfb]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    ring

/-- **Model $\mathcal{M}_3$ Dimension-Reduced Representation (line 406)**:
excluding the empty-cell first-floor columns embeds the linear predictor faithfully in
`EuclideanSpace ℝ (γ ⊕ {j : γ // hasFirstFloor j = true})` (dimension $85 + 60 = 145$ on the
Minnesota radon data). -/
theorem radonM3_pruned_eq {γ : Type*} [Fintype γ] [DecidableEq γ]
    (a_grp b_grp : γ → ℝ) (hasFirstFloor : γ → Bool) (t : ℝ) (g_i : γ)
    (hcell : hasFirstFloor g_i = false → t = 0) :
    a_grp g_i + b_grp g_i * t =
      ⟪(WithLp.toLp 2 (Sum.elim a_grp
          (fun j : {j : γ // hasFirstFloor j = true} ↦ b_grp j.1 + a_grp j.1)) :
          EuclideanSpace ℝ (γ ⊕ {j : γ // hasFirstFloor j = true})),
        (WithLp.toLp 2 (Sum.elim
            (fun j ↦ if g_i = j then 1 - t else 0)
            (fun j : {j : γ // hasFirstFloor j = true} ↦
              if g_i = j.1 then t else 0)) :
          EuclideanSpace ℝ (γ ⊕ {j : γ // hasFirstFloor j = true}))⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ j : γ, (if g_i = j then 1 - t else 0) * a_grp j) = (1 - t) * a_grp g_i := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ j : {j : γ // hasFirstFloor j = true},
      (if g_i = j.1 then t else 0) * (b_grp j.1 + a_grp j.1)) =
      if hf : hasFirstFloor g_i = true then t * (b_grp g_i + a_grp g_i) else 0 := by
    by_cases hf : hasFirstFloor g_i = true
    · simp only [hf, ↓reduceDIte]
      rw [Fintype.sum_eq_single ⟨g_i, hf⟩]
      · simp
      · intro j hj
        have hne : g_i ≠ j.1 := fun h ↦ hj (Subtype.ext h.symm)
        simp [hne]
    · simp only [hf]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : g_i ≠ j.1 := fun h ↦ hf (h ▸ j.2)
      simp [hne]
  rw [h1, h2]
  by_cases hf : hasFirstFloor g_i = true
  · simp only [hf, ↓reduceDIte]; ring
  · have hfb : hasFirstFloor g_i = false := Bool.eq_false_iff.mpr hf
    simp [hf, hcell hfb]

/-- **Model $\mathcal{M}_4$ (Partial Pooling, line 419)**:
reduces to the simple multilevel linear model `eq:mm1` with $d = 3$, $\beta = (a, b+a, c)$, and
$x_{ij} = (1 - t_{ij}, t_{ij}, v_j)$. -/
theorem radonM4_eq (a b c t v eta : ℝ) :
    a + b * t + c * v + eta =
      ⟪(WithLp.toLp 2 ![a, b + a, c] : EuclideanSpace ℝ (Fin 3)),
        (WithLp.toLp 2 ![1 - t, t, v] : EuclideanSpace ℝ (Fin 3))⟫ + eta := by
  linarith [radonM1_eq a b c t v]

/-- **Model $\mathcal{M}_5$ (Varying Slopes and Intercepts, line 425)**:
reduces to the general multilevel linear model `eq:mm2` with $d = 3$, $m = 2$,
$\beta = (a, b+a, c)$, $x_{ij} = (1 - t_{ij}, t_{ij}, v_j)$, and $z_{ij} = (1 - t_{ij}, t_{ij})$. -/
theorem radonM5_eq (a b c t v eta₁ eta₂ : ℝ) :
    a + b * t + c * v + eta₁ * (1 - t) + eta₂ * t =
      ⟪(WithLp.toLp 2 ![a, b + a, c] : EuclideanSpace ℝ (Fin 3)),
        (WithLp.toLp 2 ![1 - t, t, v] : EuclideanSpace ℝ (Fin 3))⟫ +
      ⟪(WithLp.toLp 2 ![eta₁, eta₂] : EuclideanSpace ℝ (Fin 2)),
        (WithLp.toLp 2 ![1 - t, t] : EuclideanSpace ℝ (Fin 2))⟫ := by
  have h1 := radonM1_eq a b c t v
  have h2 : ⟪(WithLp.toLp 2 ![eta₁, eta₂] : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![1 - t, t] : EuclideanSpace ℝ (Fin 2))⟫ =
      eta₁ * (1 - t) + eta₂ * t := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  linarith

/-- The $2 \times 2$ random-effects covariance matrix in $\mathcal{M}_5$ (line 433). -/
def radonM5GroupCov (s₁ s₂ rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => s₁ ^ 2
    | 0, 1 | 1, 0 => rho * s₁ * s₂
    | 1, 1 => s₂ ^ 2
    | _, _ => 0

/-- Definitional equation for `radonM5GroupCov`. -/
theorem radonM5GroupCov_def (s₁ s₂ rho : ℝ) :
    radonM5GroupCov s₁ s₂ rho =
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 0 => s₁ ^ 2
        | 0, 1 | 1, 0 => rho * s₁ * s₂
        | 1, 1 => s₂ ^ 2
        | _, _ => 0 := by rfl

/-- `radonM5GroupCov` is symmetric positive definite whenever $\sigma_1, \sigma_2 > 0$ and
$\rho^2 < 1$. -/
theorem posDef_radonM5GroupCov {s₁ s₂ rho : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hrho : rho ^ 2 < 1) :
    (radonM5GroupCov s₁ s₂ rho).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [radonM5GroupCov]
  · have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦
        star xi * radonM5GroupCov s₁ s₂ rho i j * xj) =
        1 * (s₁ * x 0 + rho * s₂ * x 1) ^ 2 + (1 - rho ^ 2) * (s₂ * x 1) ^ 2 := by
      simp only [star_trivial]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      have hinner : ∀ i : Fin 2,
          (x.sum fun j xj ↦ x i * radonM5GroupCov s₁ s₂ rho i j * xj) =
            ∑ j : Fin 2, x i * radonM5GroupCov s₁ s₂ rho i j * x j := fun i ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
      simp_rw [hinner, Fin.sum_univ_two, radonM5GroupCov, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    have hc : 0 < 1 - rho ^ 2 := by linarith
    by_contra hle
    push Not at hle
    have hsq0 : 0 ≤ 1 * (s₁ * x 0 + rho * s₂ * x 1) ^ 2 := by positivity
    have hsq1 : 0 ≤ (1 - rho ^ 2) * (s₂ * x 1) ^ 2 := by positivity
    have h1 : s₂ * x 1 = 0 := eq_zero_of_pos_mul_sq_nonpos (1 - rho ^ 2) hc (by linarith)
    have h0 : s₁ * x 0 + rho * s₂ * x 1 = 0 := eq_zero_of_pos_mul_sq_nonpos 1 one_pos (by linarith)
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left hs₂.ne'
    have hx0 : x 0 = 0 := by
      rw [hx1] at h0
      have : s₁ * x 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hs₁.ne'
    apply hx
    ext i
    fin_cases i <;> simp [hx0, hx1]

end MinnesotaRadonModels

end Papers.arxiv_2207_02144
