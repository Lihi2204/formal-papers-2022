module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitas Ray, Dmitriy Drusvyatskiy, Maryam
   Fazel, Lillian J. Ratliff, "Decision-Dependent Risk Minimization in Geometrically Decaying
   Dynamic Environments", arXiv:2204.08281 (v1), https://arxiv.org/abs/2204.08281. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08281.ZerothOrder

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Counterexamples for Section 3.1 Zeroth-Order Bounds

This module constructs explicit 1D smooth strongly convex instances satisfying all standing,
mixture-dominance, smoothness, and bounded-loss assumptions of `arXiv:2204.08281v1`, witnessing
discrepancies in the unamended statements of Lemma 2, Theorem 1, and Corollary 1, as well as the
sharpness of `1 ≤ r` under Algorithm 1's literal unscaled `(1 - δ) • X` projection, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.exists_counterexample_lemma_expected_bounded_gradient`: standing-
  assumption-compliant oscillatory 1D counterexample to the unamended dynamic gradient-bias
  bound of Lemma 2.
- `Papers.arxiv_2204_08281.exists_counterexample_thm_zo_convergence`: standing-assumption-
  compliant 1D counterexample to unamended Theorem 1 when `1 < δ < r`.
- `Papers.arxiv_2204_08281.exists_counterexample_cor_zo_bound`: standing-assumption-compliant
  1D counterexample showing Corollary 1's printed target-accuracy hypothesis `ε < 4 r^2 ...`
  permits `1 < δ`, `α / (2 G) < δ`, `α / (2 H) < δ`, and `(1 - δ) • X ⊈ X`.
- `Papers.arxiv_2204_08281.exists_counterexample_zo_dynamic_bias_small_r`: standing-assumption-
  compliant 1D counterexample with `0 < r < 1` (`r = 1 / 2`) and `0 < δ ≤ r` showing `1 ≤ r` is
  genuinely necessary under Algorithm 1's literal unscaled `(1 - δ) • X` projection (whereas
  `Papers.arxiv_2204_08281.ZerothOrderRescaled` removes `1 ≤ r` via `(1 - δ / r) • X`
  rescaling).

## Source correspondence

- Section 3.1 & Appendix B.2–B.4 (`results_empirical.tex:39–68`,
  `2022aaai_final.tex:255–318`, `390–454`): counterexamples to unamended Lemma 2, Theorem 1, and
  Corollary 1, and `0 < r < 1` counterexample for unscaled `(1 - δ) • X`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

section Counterexamples

/-- **Standing-assumption-compliant counterexample to Lemma 2 (`lemma:expected_bounded_gradient`)**:
on `E = Z = ℝ¹` with `X = oscDecisionSet = [-1, 1]` (`r = R = 1`), `ℓ = oscLoss`,
`D = oscDist 0` (`z ↦ dirac 0`), `δ = (π / 2) / 100000 ≤ min r (α / (2 H))`, `lam = 1 / 2`,
`n = 1`, `x₁ = 0 ∈ (1 - δ) • X`, and `p₀ = dirac (((π / 2) / 2e13) • ceUnit)`, `p₁(v)` is
independent of `v` so `smoothedEpochRisk` coincides identically with Lemma 2's
`E_{v ~ B}[E_{z ~ p₁}[ℓ(x + δ v, z)]]`, yet its gradient error at `x₁ = 0` exceeds Lemma 2's
printed RHS by more than `100×` (missing the spherical factor `d / δ`). -/
theorem exists_counterexample_lemma_expected_bounded_gradient :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (r R L β ξ γ G H ℓStar δ lam : ℝ) (n : ℕ)
      (p₀ : Measure (EuclideanSpace ℝ (Fin 1))) (x₁ : EuclideanSpace ℝ (Fin 1)),
      IsDecisionSet X r R ∧ 1 ≤ r ∧ StandingAssumptions X ℓ D L β ξ γ ∧
      IsMixtureDominant X ℓ D ∧ IsSmoothPerformativeRisk ℓ D G H ∧
      IsBoundedLossOn X ℓ ℓStar ∧ 0 < ξ - 2 * γ * β ∧ 0 < H ∧ 0 < δ ∧
      δ ≤ min r ((ξ - 2 * γ * β) / (2 * H)) ∧ δ ≤ 1 ∧ 0 < lam ∧ lam < 1 ∧ 1 ≤ n ∧
      x₁ ∈ (1 - δ) • X ∧ IsFiniteFirstMomentProb p₀ ∧
      (∀ v : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        transitionIter lam D n p₀ (x₁ + δ • (v : EuclideanSpace ℝ (Fin 1))) =
          transitionIter lam D n p₀ x₁) ∧
      L * (lam ^ n * maxWasserstein1On X D p₀ +
          lam ^ n * (4 * γ * (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) /
            ((ξ - 2 * γ * β) * δ)) * (lam * ℓStar / (1 - lam) ^ 2)) <
        ‖gradient (smoothedEpochRisk δ lam n p₀ ℓ D) x₁ -
          gradient (smoothedRisk δ ℓ D) x₁‖ := by
  set E₁ := EuclideanSpace ℝ (Fin 1)
  set α : ℝ := 1 / 1100 - 2 * (1 / 10 ^ 20) * 30000000000000
  have hα_pos : 0 < α := by dsimp [α]; norm_num
  have hα_ge : (1 / 1200 : ℝ) ≤ α := by dsimp [α]; norm_num
  set δ : ℝ := (Real.pi / 2) / 100000
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_one : δ ≤ 1 := by dsimp [δ]; linarith
  have hδ_ge : (3 / 200000 : ℝ) ≤ δ := by dsimp [δ]; linarith
  have hδ_min : δ ≤ min (1 : ℝ) (α / (2 * (3 / 40000 : ℝ))) :=
    le_min hδ_le_one (by
      have : (5 : ℝ) ≤ α / (2 * (3 / 40000 : ℝ)) := by dsimp [α]; norm_num
      linarith)
  set z₁ : E₁ := ((Real.pi / 2) / 20000000000000 : ℝ) • ceUnit
  let p₀ : Measure E₁ := Measure.dirac z₁
  have hp₀ : IsFiniteFirstMomentProb p₀ := isFiniteFirstMomentProb_dirac z₁
  have hx₁_mem : (0 : E₁) ∈ (1 - δ) • oscDecisionSet :=
    ⟨0, by simp [mem_oscDecisionSet_iff], smul_zero _⟩
  refine ⟨oscDecisionSet, oscLoss, oscDist 0, 1, 1, 3, 30000000000000, 1 / 1100, 1 / 10 ^ 20,
    1 / 200, 3 / 40000, 1, δ, 1 / 2, 1, p₀, 0,
    isDecisionSet_oscDecisionSet, le_rfl,
    standingAssumptions_oscLoss 0 (γ := 1 / 10 ^ 20) (by norm_num),
    isMixtureDominant_oscLoss 0, isSmoothPerformativeRisk_oscLoss_zero,
    isBoundedLossOn_oscLoss, hα_pos, by norm_num, hδ_pos, hδ_min, hδ_le_one,
    by norm_num, by norm_num, le_rfl, hx₁_mem, hp₀,
    fun v ↦ by
      rw [transitionIter_eq_closedForm (by norm_num) (by norm_num),
        transitionIter_eq_closedForm (by norm_num) (by norm_num), oscDist_apply, oscDist_apply],
    ?_⟩
  have hstand := standingAssumptions_oscLoss 0 (γ := 1 / 10 ^ 20) (by norm_num)
  have hW_nn : 0 ≤ maxWasserstein1On oscDecisionSet (oscDist 0) p₀ :=
    maxWasserstein1On_nonneg _ _ _
  have hz₁_norm : ‖z₁‖ ≤ 1 / 10 ^ 13 := by
    dsimp [z₁]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_ceUnit, mul_one]
    linarith
  have hW_le : maxWasserstein1On oscDecisionSet (oscDist 0) p₀ ≤ 1 / 10 ^ 13 := by
    rw [maxWasserstein1On_eq_maxWasserstein1, maxWasserstein1_def]
    refine csSup_le ⟨wasserstein1 p₀ (oscDist 0 0), 0, by simp [mem_oscDecisionSet_iff], rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    dsimp [p₀]
    rw [oscDist_apply, wasserstein1_dirac_dirac, dist_zero_right]
    exact hz₁_norm
  have hsecond_le :
      4 * (1 / 10 ^ 20 : ℝ) * (finrank ℝ E₁ : ℝ) / (α * δ) *
        ((1 / 2 : ℝ) * 1 / (1 - 1 / 2) ^ 2) ≤ 1 / 10 ^ 11 := by
    rw [show (finrank ℝ E₁ : ℝ) = 1 by simp [E₁]]
    have hαδ_ge : (1 / 80000000 : ℝ) ≤ α * δ := by
      nlinarith [mul_le_mul hα_ge hδ_ge (by norm_num) (by linarith)]
    have hdiv_le : 4 * (1 / 10 ^ 20 : ℝ) * 1 / (α * δ) ≤
        4 * (1 / 10 ^ 20 : ℝ) * 1 / (1 / 80000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hαδ_ge
    nlinarith
  have hrhs_lt :
      3 * ((1 / 2 : ℝ) ^ 1 * maxWasserstein1On oscDecisionSet (oscDist 0) p₀ +
        (1 / 2 : ℝ) ^ 1 * (4 * (1 / 10 ^ 20 : ℝ) * (finrank ℝ E₁ : ℝ) / (α * δ)) *
          ((1 / 2 : ℝ) * 1 / (1 - 1 / 2) ^ 2)) < 1 / 10 ^ 10 := by
    nlinarith
  have hcont_pr := isSmoothPerformativeRisk_oscLoss_zero.contDiff.continuous
  have hf_cont := continuous_expectedLoss_transitionIter hstand hcont_pr
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) 1 hp₀
  have hfun1 : smoothedEpochRisk δ (1 / 2) 1 p₀ oscLoss (oscDist 0) =
      NonsmoothOptimization.ballSmoothedFun δ
        (fun y ↦ expectedLoss oscLoss (transitionIter (1 / 2) (oscDist 0) 1 p₀ y) y) :=
    funext (smoothedEpochRisk_def δ (1 / 2) 1 p₀ oscLoss (oscDist 0))
  have hfun2 : smoothedRisk δ oscLoss (oscDist 0) =
      NonsmoothOptimization.ballSmoothedFun δ (performativeRisk oscLoss (oscDist 0)) :=
    funext (smoothedRisk_def δ oscLoss (oscDist 0))
  rw [hfun1, hfun2,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hf_cont hδ_pos 0,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hcont_pr hδ_pos 0,
    ← smul_sub]
  have _ : IsProbabilityMeasure (uniformSphereMeasure E₁) := inferInstance
  have hint_sphere (g : sphere (0 : E₁) 1 → E₁) (hg : Continuous g) :
      Integrable g (uniformSphereMeasure E₁) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable C (.of_forall fun v ↦ hC v (mem_univ v))
  have hv_val : Continuous (fun v : sphere (0 : E₁) 1 ↦ (v : E₁)) := continuous_subtype_val
  have hv_shift : Continuous (fun v : sphere (0 : E₁) 1 ↦ (0 : E₁) + δ • (v : E₁)) :=
    continuous_const.add (hv_val.const_smul δ)
  have hi1 := hint_sphere (fun v ↦ expectedLoss oscLoss
      (transitionIter (1 / 2) (oscDist 0) 1 p₀ ((0 : E₁) + δ • (v : E₁)))
      ((0 : E₁) + δ • (v : E₁)) • (v : E₁))
    ((hf_cont.comp hv_shift).smul hv_val)
  have hi2 := hint_sphere
    (fun v ↦ performativeRisk oscLoss (oscDist 0) ((0 : E₁) + δ • (v : E₁)) • (v : E₁))
    ((hcont_pr.comp hv_shift).smul hv_val)
  rw [← integral_sub hi1 hi2]
  have hpt (v : sphere (0 : E₁) 1) :
      expectedLoss oscLoss
          (transitionIter (1 / 2) (oscDist 0) 1 p₀ ((0 : E₁) + δ • (v : E₁)))
          ((0 : E₁) + δ • (v : E₁)) • (v : E₁) -
        performativeRisk oscLoss (oscDist 0) ((0 : E₁) + δ • (v : E₁)) • (v : E₁) =
      (1 / 40000000000000 : ℝ) • ceUnit := by
    set y : E₁ := (0 : E₁) + δ • (v : E₁)
    rw [← sub_smul]
    have hdiff : expectedLoss oscLoss (transitionIter (1 / 2) (oscDist 0) 1 p₀ y) y -
        performativeRisk oscLoss (oscDist 0) y =
        (1 / 2 : ℝ) ^ 1 * (expectedLoss oscLoss p₀ y - expectedLoss oscLoss (oscDist 0 y) y) := by
      have heq := expectedLoss_transitionIter_eq hstand (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) 1 hp₀ y
      rw [performativeRisk_eq_expectedLoss] at heq ⊢; linarith
    have hz₁0 : (20000000000000 : ℝ) * z₁.ofLp 0 = Real.pi / 2 := by
      simp [z₁, ceUnit_def]; ring
    have hexp_diff : expectedLoss oscLoss p₀ y - expectedLoss oscLoss (oscDist 0 y) y =
        (1 / 20000000000000 : ℝ) * Real.sin (100000 * y.ofLp 0) := by
      dsimp [p₀]
      rw [expectedLoss_def, expectedLoss_def, oscDist_apply, integral_dirac, integral_dirac,
        oscLoss_def, oscLoss_def, hz₁0, Real.sin_pi_div_two]
      simp [mul_zero, Real.sin_zero]
    rw [hdiff, hexp_diff, pow_one]
    have hv_abs : |(v : E₁).ofLp 0| = 1 := by
      have hv_n := norm_eq_of_mem_sphere v
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] at hv_n
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp hv_abs with hv1 | hv1
    · have hv_eq : (v : E₁) = ceUnit := by ext i; fin_cases i; simp [ceUnit_def, hv1]
      have hy0 : (100000 : ℝ) * y.ofLp 0 = Real.pi / 2 := by
        dsimp [y, δ]; rw [zero_add, PiLp.smul_apply, smul_eq_mul, hv1]; ring
      rw [hy0, Real.sin_pi_div_two, hv_eq]; norm_num
    · have hv_eq : (v : E₁) = -ceUnit := by ext i; fin_cases i; simp [ceUnit_def, hv1]
      have hy0 : (100000 : ℝ) * y.ofLp 0 = -(Real.pi / 2) := by
        dsimp [y, δ]; rw [zero_add, PiLp.smul_apply, smul_eq_mul, hv1]; ring
      rw [hy0, Real.sin_neg, Real.sin_pi_div_two, hv_eq, smul_neg, ← neg_smul]
      norm_num
  have hint_eq :
      (∫ v : sphere (0 : E₁) 1,
          (expectedLoss oscLoss
              (transitionIter (1 / 2) (oscDist 0) 1 p₀ ((0 : E₁) + δ • (v : E₁)))
              ((0 : E₁) + δ • (v : E₁)) • (v : E₁) -
            performativeRisk oscLoss (oscDist 0) ((0 : E₁) + δ • (v : E₁)) • (v : E₁))
          ∂uniformSphereMeasure E₁) =
        (1 / 40000000000000 : ℝ) • ceUnit := by
    simp_rw [hpt]; rw [integral_const, probReal_univ, one_smul]
  rw [hint_eq, smul_smul, norm_smul, norm_ceUnit,
    Real.norm_of_nonneg (by positivity)]
  have hexact : (finrank ℝ E₁ : ℝ) / δ * (1 / 40000000000000 : ℝ) = 5 / (Real.pi * 10 ^ 9) := by
    rw [show (finrank ℝ E₁ : ℝ) = 1 by simp [E₁]]
    dsimp [δ]; field_simp [hpi_pos.ne']; ring
  have hgt : (1 / 10 ^ 10 : ℝ) < 5 / (Real.pi * 10 ^ 9) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hnorm_eq :
      (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / δ * (1 / 40000000000000 : ℝ) =
        5 / (Real.pi * 10 ^ 9) := hexact
  rw [hnorm_eq]
  linarith [hrhs_lt, hgt]

/-- **Standing-assumption-compliant counterexample to Theorem 1 (`thm:zo_convergence_empirical`)**:
on `E = Z = ℝ¹` with `X = ceDecisionSet = [-100, 3]` (`r = 3, R = 100`),
`δ = 5 / 2 ≤ min r (α / (2 H))` (`0 < H`), `x₁ = x̄^δ = 100 • ceUnit ∈ (1 - δ) • X`, and epoch
lengths `n_t ≥ 1` satisfying Theorem 1's stated lower bound, all standing, mixture-dominance,
smoothness, and bounded-loss assumptions hold yet `E[‖x_t - x*‖^2]` exceeds Theorem 1's stated
upper bound. -/
theorem exists_counterexample_thm_zo_convergence :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (r R L β ξ γ G H ℓStar δ lam : ℝ)
      (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure (EuclideanSpace ℝ (Fin 1)))
      (x₁ : EuclideanSpace ℝ (Fin 1)),
      IsDecisionSet X r R ∧ StandingAssumptions X ℓ D L β ξ γ ∧
      IsMixtureDominant X ℓ D ∧ IsSmoothPerformativeRisk ℓ D G H ∧
      IsBoundedLossOn X ℓ ℓStar ∧ 0 < ξ - 2 * γ * β ∧ 0 < H ∧ 0 < δ ∧
      δ ≤ min r ((ξ - 2 * γ * β) / (2 * H)) ∧ 0 < lam ∧ lam < 1 ∧
      x₁ ∈ (1 - δ) • X ∧ IsFiniteFirstMomentProb p₀ ∧
      (∀ t : ℕ, 1 ≤ t → η t = 4 / ((ξ - 2 * γ * β) * (t : ℝ))) ∧
      (∀ t : ℕ, 1 ≤ t → 1 ≤ n t) ∧
      (∀ t : ℕ, 1 ≤ t →
        Real.log ((maxWasserstein1On X D p₀ +
            4 * γ * (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / ((ξ - 2 * γ * β) * δ) *
              (lam * ℓStar / (1 - lam) ^ 2)) /
          Real.sqrt (η t * ((ξ - 2 * γ * β) / L ^ 2) *
            (ℓStar ^ 2 * (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) ^ 2 / (4 * δ ^ 2)))) /
          Real.log (1 / lam) ≤ (n t : ℝ)) ∧
      ∃ t : ℕ, 1 ≤ t ∧
        max ((ξ - 2 * γ * β) ^ 2 * δ ^ 2 * ‖x₁ - perturbedOpt X δ ℓ D‖ ^ 2)
            (16 * (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) ^ 2 * ℓStar ^ 2) /
          ((t : ℝ) * (ξ - 2 * γ * β) ^ 2 * δ ^ 2) +
        2 * δ ^ 2 * ((1 + G / (ξ - 2 * γ * β)) * ‖performativeOpt X ℓ D‖ +
          G / (ξ - 2 * γ * β)) ^ 2 <
        (∫ w, ‖zoIter X δ η ℓ x₁ t w - performativeOpt X ℓ D‖ ^ 2
          ∂zoPathLaw X δ lam n η p₀ ℓ D x₁ t) := by
  set E₁ := EuclideanSpace ℝ (Fin 1)
  set α : ℝ := 1 / 675 - 2 * (1 / 2700) * (1 / 200)
  have hα_pos : 0 < α := by dsimp [α]; norm_num
  let η : ℕ → ℝ := fun t ↦ 4 / (α * (t : ℝ))
  let p₀ : Measure E₁ := ceDist 0
  have hp₀ : IsFiniteFirstMomentProb p₀ := standingAssumptions_ceLoss.prob_D 0
  let logBnd : ℕ → ℝ := fun t ↦
    Real.log ((maxWasserstein1On ceDecisionSet ceDist p₀ +
        4 * (1 / 2700 : ℝ) * (finrank ℝ E₁ : ℝ) / (α * (5 / 2)) *
          ((1 / 2 : ℝ) * 300 / (1 - 1 / 2) ^ 2)) /
      Real.sqrt (η t * (α / 1 ^ 2) *
        (300 ^ 2 * (finrank ℝ E₁ : ℝ) ^ 2 / (4 * (5 / 2) ^ 2)))) /
      Real.log (1 / (1 / 2 : ℝ))
  let n : ℕ → ℕ := fun t ↦ max 1 (Nat.ceil (logBnd t))
  set x₁ : E₁ := (100 : ℝ) • ceUnit
  have hx₁_mem : x₁ ∈ (1 - (5 / 2 : ℝ)) • ceDecisionSet :=
    ⟨(-200 / 3 : ℝ) • ceUnit, by rw [mem_ceDecisionSet_iff]; simp [ceUnit_def]; norm_num,
      by ext i; fin_cases i; simp [x₁, ceUnit_def]; norm_num⟩
  refine ⟨ceDecisionSet, ceLoss, ceDist, 3, 100, 1, 1 / 200, 1 / 675, 1 / 2700,
    1 / 200, 3 / 40000, 300, 5 / 2, 1 / 2, n, η, p₀, x₁,
    isDecisionSet_ceDecisionSet, standingAssumptions_ceLoss, isMixtureDominant_ceLoss,
    isSmoothPerformativeRisk_ceLoss, isBoundedLossOn_ceLoss, hα_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hx₁_mem, hp₀,
    fun t _ ↦ rfl, fun t _ ↦ le_max_left 1 _,
    fun t _ ↦ (Nat.le_ceil (logBnd t)).trans (Nat.cast_le.mpr (le_max_right 1 _)), ?_⟩
  have hceDist_meas : Measurable ceDist := by
    rw [funext ceDist_def]; exact Measure.measurable_dirac.comp (by fun_prop)
  have hm := measurable_zoObsMeasureMap_of_measurable_D n η p₀ isDecisionSet_ceDecisionSet
    standingAssumptions_ceLoss (lam := 1 / 2) (δ := 5 / 2) (x₁ := x₁)
    (by norm_num) (by norm_num) hceDist_meas
  have hsc_S : StrongConvexOn ((1 - (5 / 2 : ℝ)) • ceDecisionSet) (α / 2)
      (smoothedRisk (5 / 2) ceLoss ceDist) :=
    ⟨isDecisionSet_ceDecisionSet.convex_one_sub_smul (5 / 2), fun u hu v hv a b ha hb hab ↦ by
      have h1 := strongConvexOn_smoothedRisk_ceLoss.2 hu hv ha hb hab
      dsimp only at h1 ⊢
      have hle : α / 2 ≤ 1 / 675 := by dsimp [α]; norm_num
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith : (α / 2) / 2 ≤ (1 / 675 : ℝ) / 2)
          (sq_nonneg ‖u - v‖))
        (mul_nonneg ha hb)
      linarith⟩
  have hopt_x₁ : Performative.IsFirstOrderOptimalOn ((1 - (5 / 2 : ℝ)) • ceDecisionSet)
      (gradient (smoothedRisk (5 / 2) ceLoss ceDist)) x₁ :=
    ⟨hx₁_mem, fun y _ ↦ by dsimp [x₁]; rw [gradient_smoothedRisk_ceLoss_at_100, inner_zero_left]⟩
  have hest_le (k : ℕ) (w₀ : zoHistSpace E₁ E₁ k) (v : sphere (0 : E₁) 1) (z : E₁) :
      ‖zoGradEst (finrank ℝ E₁) (5 / 2) ceLoss
        (zoPreIter ceDecisionSet (5 / 2) η ceLoss x₁ k w₀) (v : E₁) z‖ ≤ 120 := by
    rcases zoPreIter_mem isDecisionSet_ceDecisionSet η ceLoss hx₁_mem k w₀ with ⟨u', hu', hxu⟩
    rw [mem_ceDecisionSet_iff] at hu'
    have hv_abs : |(v : E₁).ofLp 0| ≤ 1 := by
      have hv_n : ‖(v : E₁)‖ = 1 := norm_eq_of_mem_sphere v
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] at hv_n; linarith
    rw [abs_le] at hv_abs
    set y := zoPreIter ceDecisionSet (5 / 2) η ceLoss x₁ k w₀ + (5 / 2 : ℝ) • (v : E₁)
    have hy0 : y.ofLp 0 = -(3 / 2 : ℝ) * u'.ofLp 0 + (5 / 2 : ℝ) * (v : E₁).ofLp 0 := by
      have h1 : y = (1 - (5 / 2 : ℝ)) • u' + (5 / 2 : ℝ) • (v : E₁) := by dsimp [y]; rw [← hxu]
      rw [h1, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hloss_le : |ceLoss y z| ≤ 300 := by
      rw [ceLoss_def, ceScalarLoss_def, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_sqrt (by rw [hy0]; nlinarith [hu'.1, hu'.2, hv_abs.1, hv_abs.2])).trans_eq
        (Real.sqrt_sq (by norm_num))
    rw [zoGradEst_def, norm_smul, norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, show (finrank ℝ E₁ : ℝ) = 1 by simp [E₁],
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / (5 / 2))]
    linarith
  have hbias_zero (k : ℕ) (w₀ : zoHistSpace E₁ E₁ k) :
      ‖gradient (smoothedEpochRisk (5 / 2) (1 / 2) (n (k + 1))
          (zoDist ceDecisionSet (5 / 2) (1 / 2) n η p₀ ceLoss ceDist x₁ k w₀) ceLoss ceDist)
          (zoPreIter ceDecisionSet (5 / 2) η ceLoss x₁ k w₀) -
        gradient (smoothedRisk (5 / 2) ceLoss ceDist)
          (zoPreIter ceDecisionSet (5 / 2) η ceLoss x₁ k w₀)‖ ^ 2 ≤
      η (k + 1) * (α / 2) * 120 ^ 2 := by
    have heq : smoothedEpochRisk (5 / 2) (1 / 2) (n (k + 1))
        (zoDist ceDecisionSet (5 / 2) (1 / 2) n η p₀ ceLoss ceDist x₁ k w₀) ceLoss ceDist =
        smoothedRisk (5 / 2) ceLoss ceDist := by
      funext u; rw [smoothedEpochRisk_def, smoothedRisk_def]; congr 1; funext y
      have _ : IsProbabilityMeasure (transitionIter (1 / 2) ceDist (n (k + 1))
          (zoDist ceDecisionSet (5 / 2) (1 / 2) n η p₀ ceLoss ceDist x₁ k w₀) y) :=
        (isFiniteFirstMomentProb_transitionIter (lam := 1 / 2) (by norm_num) (by norm_num)
          (n (k + 1))
          (isFiniteFirstMomentProb_zoDist (lam := 1 / 2) (5 / 2) n η
            standingAssumptions_ceLoss (by norm_num) (by norm_num) hp₀ x₁ k w₀)
          (standingAssumptions_ceLoss.prob_D y)).isProbabilityMeasure
      rw [expectedLoss_def, performativeRisk_ceLoss_eq]
      simp_rw [ceLoss_def]
      rw [integral_const, probReal_univ, one_smul]
    rw [heq, sub_self, norm_zero, sq]; simp only [mul_zero]
    have : 0 < η (k + 1) := by dsimp [η]; positivity
    positivity
  have hcontr := zo_expected_sq_dist_le isDecisionSet_ceDecisionSet standingAssumptions_ceLoss
    isSmoothPerformativeRisk_ceLoss (by norm_num) (by norm_num) (by norm_num) hx₁_mem hp₀ hm
    (half_pos hα_pos) (by norm_num) hsc_S hopt_x₁ (fun s _ ↦ by dsimp [η]; ring)
    hest_le hbias_zero
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  have h_t := hcontr (10 ^ 12) (by norm_num)
  rw [sub_self, norm_zero, sq, mul_zero] at h_t
  have h_t_le_one : (∫ w, ‖zoIter ceDecisionSet (5 / 2) η ceLoss x₁ (10 ^ 12) w - x₁‖ ^ 2
      ∂zoPathLaw ceDecisionSet (5 / 2) (1 / 2) n η p₀ ceLoss ceDist x₁ (10 ^ 12)) ≤ 1 :=
    h_t.trans (by dsimp [α]; norm_num)
  set xStar := performativeOpt ceDecisionSet ceLoss ceDist
  have _ := isProbabilityMeasure_zoPathLaw standingAssumptions_ceLoss (by norm_num) (by norm_num)
    hp₀ hm (10 ^ 12)
  have hint_y := integrable_sq_zoIter isDecisionSet_ceDecisionSet standingAssumptions_ceLoss
    (by norm_num) (by norm_num) hx₁_mem hp₀ hm (10 ^ 12)
  have hn_ceUnit : ‖ceUnit‖ = 1 := by simp [ceUnit_def]
  have hn_diff : ‖x₁ - xStar‖ = 97 := by
    dsimp [xStar, x₁]; rw [performativeOpt_ceLoss_eq, ← sub_smul, norm_smul, Real.norm_eq_abs,
      hn_ceUnit]; norm_num
  have hpt_lb (w : zoHistSpace E₁ E₁ (10 ^ 12)) :
      (97 : ℝ) ^ 2 ≤
        2 * ‖zoIter ceDecisionSet (5 / 2) η ceLoss x₁ (10 ^ 12) w - x₁‖ ^ 2 +
          2 * ‖zoIter ceDecisionSet (5 / 2) η ceLoss x₁ (10 ^ 12) w - xStar‖ ^ 2 := by
    set u := zoIter ceDecisionSet (5 / 2) η ceLoss x₁ (10 ^ 12) w
    have h1 : 97 ≤ ‖u - x₁‖ + ‖u - xStar‖ := by
      rw [← hn_diff, norm_sub_rev u x₁]; exact norm_sub_le_norm_sub_add_norm_sub x₁ u xStar
    have h2 := pow_le_pow_left₀ (by norm_num) h1 2
    nlinarith [sq_nonneg (‖u - x₁‖ - ‖u - xStar‖)]
  have hint_lb := integral_mono_ae (integrable_const ((97 : ℝ) ^ 2))
    (((hint_y x₁).const_mul 2).add ((hint_y xStar).const_mul 2)) (.of_forall hpt_lb)
  rw [integral_const, probReal_univ, one_smul,
    integral_add' ((hint_y x₁).const_mul 2) ((hint_y xStar).const_mul 2),
    integral_const_mul, integral_const_mul] at hint_lb
  have hn_xStar : ‖xStar‖ = 3 := by
    dsimp [xStar]; rw [performativeOpt_ceLoss_eq, norm_smul, Real.norm_of_nonneg (by norm_num),
      hn_ceUnit, mul_one]
  rw [perturbedOpt_ceLoss_eq, sub_self, norm_zero, hn_xStar,
    show (finrank ℝ E₁ : ℝ) = 1 by simp [E₁]]
  have hrhs_val : max ((1 / 675 - 2 * (1 / 2700) * (1 / 200)) ^ 2 * (5 / 2 : ℝ) ^ 2 * 0 ^ 2)
      (16 * 1 ^ 2 * 300 ^ 2) /
      (((10 ^ 12 : ℕ) : ℝ) * (1 / 675 - 2 * (1 / 2700) * (1 / 200)) ^ 2 * (5 / 2) ^ 2) +
      2 * (5 / 2) ^ 2 * ((1 + (1 / 200) / (1 / 675 - 2 * (1 / 2700) * (1 / 200))) * 3 +
        (1 / 200) / (1 / 675 - 2 * (1 / 2700) * (1 / 200))) ^ 2 < 4700 := by norm_num
  linarith

/-- **Standing-assumption-compliant counterexample to Corollary 1 (`cor:zo_convergence`)**:
under the exact target-accuracy inequality `ε < 4 r^2 ((1 + G / α) R + G / α)^2` and
smoothing formula `δ = α √(ε / 4) / ((α + G) R + G)` of Corollary 1, the paper's proof claims
that `δ ≤ α / (2 G)` and `δ < r` hold (and assumes Theorem 1 applies), whereas on
`ceDecisionSet` (`r = 3`, `R = 100`, `G = 1 / 200`, `H = 1`), `δ = 5 / 2` satisfies `1 < δ`
(violating `(1 - δ) • X ⊆ X`, Lemma 8, and `zo_convergence_repaired`), `α / (2 G) < δ`, and
`α / (2 H) < δ` (violating Theorem 1's own hypothesis `δ ≤ α / (2 H)`). -/
theorem exists_counterexample_cor_zo_bound :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (r R L β ξ γ G H ℓStar ε : ℝ),
      IsDecisionSet X r R ∧ StandingAssumptions X ℓ D L β ξ γ ∧
      IsMixtureDominant X ℓ D ∧ IsSmoothPerformativeRisk ℓ D G H ∧
      IsBoundedLossOn X ℓ ℓStar ∧ 0 < ξ - 2 * γ * β ∧ 0 < G ∧ 0 < H ∧ 0 < ε ∧
      ε < 4 * r ^ 2 * ((1 + G / (ξ - 2 * γ * β)) * R + G / (ξ - 2 * γ * β)) ^ 2 ∧
      (let α := ξ - 2 * γ * β
       let δ := α * Real.sqrt (ε / 4) / ((α + G) * R + G)
       1 < δ ∧ α / (2 * G) < δ ∧ α / (2 * H) < δ ∧ ∃ x ∈ (1 - δ) • X, x ∉ X) := by
  set α : ℝ := 1 / 675 - 2 * (1 / 2700) * (1 / 200)
  have hα_pos : 0 < α := by dsimp [α]; norm_num
  set D_den : ℝ := (α + 1 / 200) * 100 + 1 / 200
  have hD_pos : 0 < D_den := by dsimp [D_den]; positivity
  set ε : ℝ := 4 * ((5 / 2 : ℝ) * D_den / α) ^ 2
  have hSmooth_one : IsSmoothPerformativeRisk ceLoss ceDist (1 / 200) 1 := by
    rw [isSmoothPerformativeRisk_iff]
    have hs := isSmoothPerformativeRisk_ceLoss
    exact ⟨hs.contDiff, hs.G_nonneg, zero_le_one, hs.lip_gradient, fun x y ↦
      (hs.lip_hessian x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩
  have hε_pos : 0 < ε := by positivity
  have hδ_eq : α * Real.sqrt (ε / 4) / D_den = 5 / 2 := by
    have hsq : Real.sqrt (ε / 4) = (5 / 2 : ℝ) * D_den / α := by
      rw [show ε / 4 = ((5 / 2 : ℝ) * D_den / α) ^ 2 by dsimp [ε]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hsq]
    field_simp [hα_pos.ne', hD_pos.ne']
  have hD_div : (1 + (1 / 200 : ℝ) / α) * 100 + (1 / 200 : ℝ) / α = D_den / α := by
    dsimp [D_den]; field_simp [hα_pos.ne']
  refine ⟨ceDecisionSet, ceLoss, ceDist, 3, 100, 1, 1 / 200, 1 / 675, 1 / 2700,
    1 / 200, 1, 300, ε, isDecisionSet_ceDecisionSet, standingAssumptions_ceLoss,
    isMixtureDominant_ceLoss, hSmooth_one, isBoundedLossOn_ceLoss, hα_pos,
    by norm_num, by norm_num, hε_pos, ?_, ?_⟩
  · rw [hD_div]
    dsimp [ε]
    have hlt : (5 / 2 : ℝ) ^ 2 < 3 ^ 2 := by norm_num
    nlinarith [sq_pos_of_pos (div_pos hD_pos hα_pos)]
  · change 1 < α * Real.sqrt (ε / 4) / D_den ∧ α / (2 * (1 / 200 : ℝ)) < _ ∧
      α / (2 * 1) < _ ∧ _
    rw [hδ_eq]
    refine ⟨by norm_num, by dsimp [α]; norm_num, by dsimp [α]; norm_num, (100 : ℝ) • ceUnit, ?_, ?_⟩
    · refine ⟨(-200 / 3 : ℝ) • ceUnit, ?_, ?_⟩
      · rw [mem_ceDecisionSet_iff]; simp [ceUnit_def]; norm_num
      · ext i; fin_cases i; simp [ceUnit_def]; norm_num
    · rw [mem_ceDecisionSet_iff]; simp [ceUnit_def]; norm_num

end Counterexamples

section CounterexampleSmallR

private def srDecisionSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | -(1 / 2 : ℝ) ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 / 2 }

private lemma mem_srDecisionSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ srDecisionSet ↔ -(1 / 2 : ℝ) ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 / 2 := by rfl

private lemma srEucl1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma srEucl1_inner (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 := by simp [PiLp.inner_apply, mul_comm]

private lemma isDecisionSet_srDecisionSet : IsDecisionSet srDecisionSet (1 / 2) (1 / 2) := by
  rw [isDecisionSet_iff]
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    PiLp.continuous_apply 2 _ 0
  refine ⟨(isClosed_le continuous_const hproj).inter (isClosed_le hproj continuous_const),
    fun x hx y hy a b ha hb hab ↦ ?_, by norm_num, by norm_num, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_srDecisionSet_iff] at hx hy ⊢
    rw [show (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 by simp]
    constructor <;> nlinarith
  · rw [Metric.mem_closedBall, dist_zero_right, srEucl1_norm, abs_le] at hx; exact hx
  · rw [mem_srDecisionSet_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, srEucl1_norm, abs_le]; exact hx

private noncomputable def srScalarLoss (u : ℝ) : ℝ := 100000 * Real.sqrt (u ^ 2 + 100)

private lemma srScalarLoss_sq_pos (u : ℝ) : 0 < u ^ 2 + 100 := by positivity

private lemma srSqrt_ge_ten (u : ℝ) : 10 ≤ Real.sqrt (u ^ 2 + 100) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])

private lemma hasDerivAt_srScalarLoss (u : ℝ) :
    HasDerivAt srScalarLoss (100000 * u / Real.sqrt (u ^ 2 + 100)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 100) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const 100
  have h2 := (h1.sqrt (srScalarLoss_sq_pos u).ne').const_mul (100000 : ℝ)
  refine h2.congr_deriv ?_
  field_simp

private lemma hasDerivAt_srScalarLoss_deriv (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 100000 * t / Real.sqrt (t ^ 2 + 100))
      (10000000 / (Real.sqrt (u ^ 2 + 100)) ^ 3) u := by
  have hs_pos : 0 < Real.sqrt (u ^ 2 + 100) := lt_of_lt_of_le (by norm_num) (srSqrt_ge_ten u)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 100) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const 100
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 100))
      (u / Real.sqrt (u ^ 2 + 100)) u := by
    refine (h1.sqrt (srScalarLoss_sq_pos u).ne').congr_deriv ?_
    field_simp
  refine (((hasDerivAt_id u).const_mul (100000 : ℝ)).div hd hs_pos.ne').congr_deriv ?_
  have hsq : (Real.sqrt (u ^ 2 + 100)) ^ 2 = u ^ 2 + 100 :=
    Real.sq_sqrt (srScalarLoss_sq_pos u).le
  dsimp only [id]
  field_simp [hs_pos.ne']
  nlinarith [hsq]

private lemma hasDerivAt_srScalarLoss_deriv2 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 10000000 / (Real.sqrt (t ^ 2 + 100)) ^ 3)
      (-30000000 * u / (Real.sqrt (u ^ 2 + 100)) ^ 5) u := by
  have hs_pos : 0 < Real.sqrt (u ^ 2 + 100) := lt_of_lt_of_le (by norm_num) (srSqrt_ge_ten u)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 100) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const 100
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + 100))
      (u / Real.sqrt (u ^ 2 + 100)) u := by
    refine (h1.sqrt (srScalarLoss_sq_pos u).ne').congr_deriv ?_
    field_simp
  have hpow : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 100)) ^ 3)
      (3 * (Real.sqrt (u ^ 2 + 100)) ^ 2 * (u / Real.sqrt (u ^ 2 + 100))) u := by
    convert hd.pow 3 using 1
  exact ((hasDerivAt_const u (10000000 : ℝ)).div hpow (pow_ne_zero 3 hs_pos.ne')).congr_deriv
    (by field_simp [hs_pos.ne']; ring)

private noncomputable def srPhi (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then 0 else 1 - (1 + (u - 1 / 2) ^ 3)⁻¹

private noncomputable def srPhi1 (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then 0 else 3 * (u - 1 / 2) ^ 2 / (1 + (u - 1 / 2) ^ 3) ^ 2

private noncomputable def srPhi2 (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then 0 else 6 * (u - 1 / 2) * (1 - 2 * (u - 1 / 2) ^ 3) / (1 + (u - 1 / 2) ^ 3) ^ 3

private noncomputable def srPhi3 (u : ℝ) : ℝ :=
  if u ≤ 1 / 2 then 0 else
    6 * (1 - 16 * (u - 1 / 2) ^ 3 + 10 * (u - 1 / 2) ^ 6) / (1 + (u - 1 / 2) ^ 3) ^ 4

private lemma srPhi_poly_ge_one {u : ℝ} (hu : 1 / 2 ≤ u) : 1 ≤ 1 + (u - 1 / 2) ^ 3 := by
  have ht : 0 ≤ u - 1 / 2 := sub_nonneg.mpr hu
  linarith [pow_nonneg ht 3]

private lemma srPhi_sq_le_cube_add_one {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 1 + t ^ 3 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · nlinarith [pow_nonneg ht 3]
  · nlinarith

private lemma srPhi_le_cube_add_one {t : ℝ} (ht : 0 ≤ t) : t ≤ 1 + t ^ 3 := by
  rcases le_or_gt t 1 with ht1 | ht1
  · linarith [pow_nonneg ht 3]
  · have : 1 ≤ t ^ 2 := by nlinarith
    nlinarith

private lemma abs_srPhi1_le (u : ℝ) : |srPhi1 u| ≤ 3 := by
  dsimp [srPhi1]
  split_ifs with h
  · norm_num
  · have hu : 1 / 2 ≤ u := le_of_not_ge h
    set t := u - 1 / 2
    have ht : 0 ≤ t := sub_nonneg.mpr hu
    have hq : 1 ≤ 1 + t ^ 3 := srPhi_poly_ge_one hu
    rw [abs_of_nonneg (by positivity)]
    have hnum : 3 * t ^ 2 ≤ 3 * (1 + t ^ 3) := by linarith [srPhi_sq_le_cube_add_one ht]
    have hden : (1 + t ^ 3) ≤ (1 + t ^ 3) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith

private lemma abs_srPhi2_le (u : ℝ) : |srPhi2 u| ≤ 12 := by
  dsimp [srPhi2]
  split_ifs with h
  · norm_num
  · have hu : 1 / 2 ≤ u := le_of_not_ge h
    set t := u - 1 / 2
    have ht : 0 ≤ t := sub_nonneg.mpr hu
    have hq : 1 ≤ 1 + t ^ 3 := srPhi_poly_ge_one hu
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 3) ^ 3), div_le_iff₀ (by positivity)]
    have h1 : |6 * t * (1 - 2 * t ^ 3)| ≤ 6 * t * (1 + 2 * t ^ 3) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans_eq (by rw [abs_one, abs_of_nonneg (by positivity)])) (by linarith)
    have h2 : 6 * t * (1 + 2 * t ^ 3) ≤ 12 * (1 + t ^ 3) ^ 2 := by
      have htq := srPhi_le_cube_add_one ht
      nlinarith [pow_nonneg ht 3]
    have h3 : (1 + t ^ 3) ^ 2 ≤ (1 + t ^ 3) ^ 3 := by nlinarith
    nlinarith

private lemma abs_srPhi3_le (u : ℝ) : |srPhi3 u| ≤ 96 := by
  dsimp [srPhi3]
  split_ifs with h
  · norm_num
  · have hu : 1 / 2 ≤ u := le_of_not_ge h
    set t := u - 1 / 2
    have ht : 0 ≤ t := sub_nonneg.mpr hu
    have hq : 1 ≤ 1 + t ^ 3 := srPhi_poly_ge_one hu
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 3) ^ 4), div_le_iff₀ (by positivity)]
    have htri : |6 * (1 - 16 * t ^ 3 + 10 * t ^ 6)| ≤ 6 * (1 + 16 * t ^ 3 + 10 * t ^ 6) := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      have h1 : |1 - 16 * t ^ 3 + 10 * t ^ 6| ≤ |1 - 16 * t ^ 3| + |10 * t ^ 6| := abs_add_le _ _
      have h2 : |1 - 16 * t ^ 3| ≤ 1 + 16 * t ^ 3 :=
        (abs_sub (1 : ℝ) (16 * t ^ 3)).trans (by rw [abs_one, abs_of_nonneg (by positivity)])
      have h3 : |10 * t ^ 6| = 10 * t ^ 6 := abs_of_nonneg (by positivity)
      linarith
    have hpoly : 6 * (1 + 16 * t ^ 3 + 10 * t ^ 6) ≤ 96 * (1 + t ^ 3) ^ 2 := by
      nlinarith [pow_nonneg ht 3, pow_nonneg ht 6]
    have hden : (1 + t ^ 3) ^ 2 ≤ (1 + t ^ 3) ^ 4 := by
      have : (1 : ℝ) ≤ (1 + t ^ 3) ^ 2 := by nlinarith
      nlinarith
    nlinarith

private lemma hasDerivAt_piecewise_zero_left {f f' g g' : ℝ → ℝ} {c C : ℝ}
    (hf : ∀ u, f u = if u ≤ c then 0 else g u)
    (hf' : ∀ u, f' u = if u ≤ c then 0 else g' u)
    (hderiv : ∀ u, c < u → HasDerivAt g (g' u) u)
    (hquad : ∀ u, c < u → u < c + 1 → |g u| ≤ C * (u - c) ^ 2) :
    ∀ u, HasDerivAt f (f' u) u := by
  intro u
  rcases lt_trichotomy u c with hu | rfl | hu
  · have hev : f =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with x hx
      rw [hf x]; split_ifs with h
      · rfl
      · exact False.elim (h hx.le)
    rw [hf' u]; split_ifs with h
    · exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
    · exact False.elim (h hu.le)
  · rw [hf' u]; split_ifs with h
    · have hleft : HasDerivWithinAt f 0 (Iic u) u := by
        refine (hasDerivWithinAt_const u (Iic u) (0 : ℝ)).congr (fun x hx ↦ ?_) ?_
        · rw [hf x]; split_ifs with h1
          · rfl
          · exact False.elim (h1 hx)
        · rw [hf u]; split_ifs; rfl
      have hright : HasDerivWithinAt f 0 (Ici u) u := by
        have hdiff : Ici u \ {u} = Ioi u := by
          ext x; simp [lt_iff_le_and_ne]
        rw [hasDerivWithinAt_iff_tendsto_slope, hdiff]
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have h0 : Tendsto (fun x : ℝ ↦ C * |x - u|) (𝓝[>] u) (𝓝 (C * |u - u|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul C).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds
        rw [sub_self, abs_zero, mul_zero] at h0
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
        have hmem : Ioo u (u + 1) ∈ 𝓝[>] u := Ioo_mem_nhdsGT (by linarith)
        filter_upwards [hmem] with x hx
        have hfu : f u = 0 := by rw [hf u]; split_ifs; rfl
        have hfx : f x = g x := by
          rw [hf x]; split_ifs with h1
          · exact False.elim (not_le.mpr hx.1 h1)
          · rfl
        rw [slope_def_field, hfu, hfx, sub_zero, Real.norm_eq_abs, abs_div]
        have hxu_pos : 0 < x - u := sub_pos.mpr hx.1
        rw [div_le_iff₀ (abs_pos.mpr hxu_pos.ne'), abs_of_pos hxu_pos]
        simpa [sq, mul_assoc] using hquad x hx.1 hx.2
      have hU : Iic u ∪ Ici u = univ := Iic_union_Ici
      exact hasDerivWithinAt_univ.mp (hU ▸ hleft.union hright)
    · exact False.elim (h le_rfl)
  · have hev : f =ᶠ[𝓝 u] g := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
      rw [hf x]; split_ifs with h
      · exact False.elim (not_le.mpr hx h)
      · rfl
    rw [hf' u]; split_ifs with h
    · exact False.elim (not_le.mpr hu h)
    · exact (hderiv u hu).congr_of_eventuallyEq hev

private lemma hasDerivAt_srPhi (u : ℝ) : HasDerivAt srPhi (srPhi1 u) u := by
  refine hasDerivAt_piecewise_zero_left
    (g := fun x ↦ 1 - (1 + (x - 1 / 2) ^ 3)⁻¹)
    (g' := fun x ↦ 3 * (x - 1 / 2) ^ 2 / (1 + (x - 1 / 2) ^ 3) ^ 2)
    (c := 1 / 2) (C := 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x hx ↦ ?_) (fun x hx _ ↦ ?_) u
  · have hq : 0 < 1 + (x - 1 / 2) ^ 3 := lt_of_lt_of_le zero_lt_one (srPhi_poly_ge_one hx.le)
    have ht : HasDerivAt (fun y : ℝ ↦ 1 + (y - 1 / 2) ^ 3) (3 * (x - 1 / 2) ^ 2) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
      simpa using (hsub.pow 3).const_add 1
    have hinv := ht.inv hq.ne'
    refine ((hasDerivAt_const x (1 : ℝ)).sub hinv).congr_deriv ?_
    field_simp [hq.ne']; ring
  · have hq : 1 ≤ 1 + (x - 1 / 2) ^ 3 := srPhi_poly_ge_one hx.le
    have hq_ne : 1 + (x - 1 / 2) ^ 3 ≠ 0 := by linarith
    have hxt : 0 < x - 1 / 2 := sub_pos.mpr hx
    have heq : 1 - (1 + (x - 1 / 2) ^ 3)⁻¹ = (x - 1 / 2) ^ 3 / (1 + (x - 1 / 2) ^ 3) := by
      rw [eq_div_iff hq_ne, sub_mul, one_mul, inv_mul_cancel₀ hq_ne]; ring
    rw [heq, abs_of_nonneg (by positivity), one_mul]
    exact (div_le_self (by positivity) hq).trans (by nlinarith)

private lemma hasDerivAt_srPhi1 (u : ℝ) : HasDerivAt srPhi1 (srPhi2 u) u := by
  refine hasDerivAt_piecewise_zero_left
    (g := fun x ↦ 3 * (x - 1 / 2) ^ 2 / (1 + (x - 1 / 2) ^ 3) ^ 2)
    (g' := fun x ↦ 6 * (x - 1 / 2) * (1 - 2 * (x - 1 / 2) ^ 3) / (1 + (x - 1 / 2) ^ 3) ^ 3)
    (c := 1 / 2) (C := 3) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun x hx ↦ ?_) (fun x hx _ ↦ ?_) u
  · set t := x - 1 / 2
    have hq_pos : 0 < 1 + t ^ 3 := lt_of_lt_of_le zero_lt_one (srPhi_poly_ge_one hx.le)
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
    have hnum : HasDerivAt (fun y : ℝ ↦ 3 * (y - 1 / 2) ^ 2) (6 * t) x := by
      convert ((hsub.pow 2).const_mul 3) using 1; dsimp [t]; ring
    have hq : HasDerivAt (fun y : ℝ ↦ 1 + (y - 1 / 2) ^ 3) (3 * t ^ 2) x := by
      convert (hsub.pow 3).const_add 1 using 1; dsimp [t]; ring
    have hden : HasDerivAt (fun y : ℝ ↦ (1 + (y - 1 / 2) ^ 3) ^ 2)
        (2 * (1 + t ^ 3) * (3 * t ^ 2)) x := by
      convert (hq.pow 2) using 1; ring
    refine (hnum.div hden (pow_ne_zero 2 hq_pos.ne')).congr_deriv ?_
    have hq_ne : 1 + (x - 1 / 2) ^ 3 ≠ 0 := hq_pos.ne'
    dsimp only [t]
    field_simp [hq_ne]
    ring
  · have hq : 1 ≤ 1 + (x - 1 / 2) ^ 3 := srPhi_poly_ge_one hx.le
    rw [abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by nlinarith)

private lemma hasDerivAt_srPhi2_gt {u : ℝ} (hu : 1 / 2 < u) :
    HasDerivAt srPhi2 (srPhi3 u) u := by
  have hev : srPhi2 =ᶠ[𝓝 u] fun y ↦ 6 * (y - 1 / 2) * (1 - 2 * (y - 1 / 2) ^ 3) /
      (1 + (y - 1 / 2) ^ 3) ^ 3 := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
    dsimp [srPhi2]; split_ifs with h
    · exact False.elim (not_le.mpr hx h)
    · rfl
  apply HasDerivAt.congr_of_eventuallyEq _ hev
  have h3 : srPhi3 u =
      6 * (1 - 16 * (u - 1 / 2) ^ 3 + 10 * (u - 1 / 2) ^ 6) / (1 + (u - 1 / 2) ^ 3) ^ 4 := by
    dsimp [srPhi3]; split_ifs with h
    · exact False.elim (not_le.mpr hu h)
    · rfl
  rw [h3]
  set t := u - 1 / 2
  have hq_pos : 0 < 1 + t ^ 3 := lt_of_lt_of_le zero_lt_one (srPhi_poly_ge_one hu.le)
  have hsub : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
  have hp3 : HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) ^ 3) (3 * t ^ 2) u := by
    convert hsub.pow 3 using 1; dsimp [t]; ring
  have hnum : HasDerivAt (fun y : ℝ ↦ 6 * (y - 1 / 2) * (1 - 2 * (y - 1 / 2) ^ 3))
      (6 * (1 - 2 * t ^ 3) + 6 * t * (-6 * t ^ 2)) u := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 6 * (y - 1 / 2)) 6 u := by simpa using hsub.const_mul 6
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - 2 * (y - 1 / 2) ^ 3) (-6 * t ^ 2) u := by
      convert (hasDerivAt_const u (1 : ℝ)).sub (hp3.const_mul 2) using 1; ring
    exact h1.mul h2
  have hq : HasDerivAt (fun y : ℝ ↦ 1 + (y - 1 / 2) ^ 3) (3 * t ^ 2) u := by
    simpa using hp3.const_add 1
  have hden : HasDerivAt (fun y : ℝ ↦ (1 + (y - 1 / 2) ^ 3) ^ 3)
      (3 * (1 + t ^ 3) ^ 2 * (3 * t ^ 2)) u := hq.pow 3
  refine (hnum.div hden (pow_ne_zero 3 hq_pos.ne')).congr_deriv ?_
  have hq' : 1 + (u - 1 / 2) ^ 3 ≠ 0 := hq_pos.ne'
  dsimp only [t]
  field_simp [hq']
  ring

private lemma continuous_srPhi2 : Continuous srPhi2 := by
  have heq : srPhi2 = fun u ↦ if u ≤ 1 / 2 then 0 else
      6 * (u - 1 / 2) * (1 - 2 * (u - 1 / 2) ^ 3) / (1 + (u - 1 / 2) ^ 3) ^ 3 := rfl
  rw [heq]
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ?_
    exact pow_ne_zero 3 (lt_of_lt_of_le zero_lt_one (srPhi_poly_ge_one hx)).ne'
  · intro x hx
    rw [show x = 1 / 2 from hx, sub_self, mul_zero, zero_mul, zero_div]

private lemma srPhi2_lip (u v : ℝ) : |srPhi2 u - srPhi2 v| ≤ 96 * |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (srPhi2 u) (srPhi2 v), abs_sub_comm u v]
    exact this v u (le_of_not_ge huv)
  have hici (a b : ℝ) (ha : 1 / 2 ≤ a) (hab : a ≤ b) :
      |srPhi2 b - srPhi2 a| ≤ 96 * (b - a) := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope srPhi2 srPhi3 hlt
        continuous_srPhi2.continuousOn fun x hx ↦ hasDerivAt_srPhi2_gt (lt_of_le_of_lt ha hx.1)
      have hba : 0 < b - a := sub_pos.mpr hlt
      rw [eq_div_iff hba.ne'] at hslope
      rw [← hslope, abs_mul, abs_of_pos hba]
      exact mul_le_mul_of_nonneg_right (abs_srPhi3_le c) hba.le
  rcases le_or_gt v (1 / 2) with hv | hv
  · have hu : u ≤ 1 / 2 := huv.trans hv
    have h1 : srPhi2 u = 0 := by dsimp [srPhi2]; split_ifs <;> linarith
    have h2 : srPhi2 v = 0 := by dsimp [srPhi2]; split_ifs <;> linarith
    rw [h1, h2, sub_self, abs_zero]
    positivity
  · rcases le_or_gt (1 / 2) u with hu | hu
    · rw [abs_sub_comm (srPhi2 u) (srPhi2 v), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact hici u v hu huv
    · have hu_le : u ≤ 1 / 2 := hu.le
      have hsr : srPhi2 u = 0 := by dsimp [srPhi2]; split_ifs <;> linarith
      have h12 : srPhi2 (1 / 2) = 0 := by simp [srPhi2]
      rw [hsr, zero_sub, abs_neg, ← sub_zero (srPhi2 v), ← h12]
      have h1 := hici (1 / 2) v le_rfl hv.le
      rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))

private lemma srScalarLoss_deriv_abs_le (u : ℝ) :
    |100000 * u / Real.sqrt (u ^ 2 + 100)| ≤ 100000 := by
  have hs := srSqrt_ge_ten u
  have hs_pos : 0 < Real.sqrt (u ^ 2 + 100) := by linarith
  have h1 : |u| ≤ Real.sqrt (u ^ 2 + 100) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100000), abs_of_pos hs_pos,
    div_le_iff₀ hs_pos]
  nlinarith

private lemma srScalarLoss_lip (u v : ℝ) :
    |srScalarLoss u - srScalarLoss v| ≤ 100000 * |u - v| := by
  simp only [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_srScalarLoss t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs]; exact srScalarLoss_deriv_abs_le t)
    convex_univ (mem_univ v) (mem_univ u)

private lemma srScalarLoss_deriv_lip (u v : ℝ) :
    |100000 * u / Real.sqrt (u ^ 2 + 100) - 100000 * v / Real.sqrt (v ^ 2 + 100)| ≤
      10000 * |u - v| := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_srScalarLoss_deriv t).hasDerivWithinAt) (fun t _ ↦ ?_)
    convex_univ (mem_univ v) (mem_univ u)
  have hs := srSqrt_ge_ten t
  have hs_pos : 0 < Real.sqrt (t ^ 2 + 100) := by linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (pow_pos hs_pos 3)]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hs 3]

private lemma srScalarLoss_deriv2_lip (u v : ℝ) :
    |10000000 / (Real.sqrt (u ^ 2 + 100)) ^ 3 - 10000000 / (Real.sqrt (v ^ 2 + 100)) ^ 3| ≤
      3000 * |u - v| := by
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hasDerivAt_srScalarLoss_deriv2 t).hasDerivWithinAt) (fun t _ ↦ ?_)
    convex_univ (mem_univ v) (mem_univ u)
  have hs := srSqrt_ge_ten t
  have hs_pos : 0 < Real.sqrt (t ^ 2 + 100) := by linarith
  have habs : |t| ≤ Real.sqrt (t ^ 2 + 100) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (pow_pos hs_pos 5),
    show |(-30000000 : ℝ)| = 30000000 by norm_num, div_le_iff₀ (pow_pos hs_pos 5)]
  nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hs 4,
    show (Real.sqrt (t ^ 2 + 100)) ^ 5 = Real.sqrt (t ^ 2 + 100) * (Real.sqrt (t ^ 2 + 100)) ^ 4
      by ring]

private noncomputable def srLoss (x z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  srScalarLoss (x.ofLp 0) + Real.sin (z.ofLp 0)

private noncomputable def srDist (x : EuclideanSpace ℝ (Fin 1)) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.dirac (srPhi (x.ofLp 0) • ceUnit)

private lemma srWithLp_fst_abs_le
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    |p.fst.ofLp 0| ≤ ‖p‖ := by
  rw [← srEucl1_norm p.fst, ← Real.sqrt_sq (norm_nonneg p.fst), ← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖])

private lemma srWithLp_snd_abs_le
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    |p.snd.ofLp 0| ≤ ‖p‖ := by
  rw [← srEucl1_norm p.snd, ← Real.sqrt_sq (norm_nonneg p.snd), ← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖])

private lemma srWithLp_norm_pair_le (a₁ b₁ a₂ b₂ : ℝ) :
    ‖(WithLp.toLp 2 (a₁ • ceUnit, b₁ • ceUnit) :
        WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) -
      WithLp.toLp 2 (a₂ • ceUnit, b₂ • ceUnit)‖ ≤ |a₁ - a₂| + |b₁ - b₂| := by
  set δp : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    WithLp.toLp 2 (a₁ • ceUnit, b₁ • ceUnit) - WithLp.toLp 2 (a₂ • ceUnit, b₂ • ceUnit)
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (x := δp)
  have hfst_n : ‖δp.fst‖ = |a₁ - a₂| := by
    change ‖a₁ • ceUnit - a₂ • ceUnit‖ = _; rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      norm_ceUnit, mul_one]
  have hsnd_n : ‖δp.snd‖ = |b₁ - b₂| := by
    change ‖b₁ • ceUnit - b₂ • ceUnit‖ = _; rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      norm_ceUnit, mul_one]
  rw [hfst_n, hsnd_n] at hsq
  have : ‖δp‖ ^ 2 ≤ (|a₁ - a₂| + |b₁ - b₂|) ^ 2 := by
    nlinarith [abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]
  nlinarith [norm_nonneg δp, abs_nonneg (a₁ - a₂), abs_nonneg (b₁ - b₂)]

private lemma standingAssumptions_srLoss :
    StandingAssumptions srDecisionSet srLoss srDist 100001 10001 7500 (1 / 10 ^ 14) := by
  rw [standingAssumptions_iff]
  let equiv := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp equiv.toContinuousLinearMap)
  let π₂ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp equiv.toContinuousLinearMap)
  have hjl_eq : jointLoss srLoss = fun p ↦ srScalarLoss (π₁ p) + Real.sin (π₂ p) := by
    funext p; rw [jointLoss_def]; rfl
  have hc2_scalar : ContDiff ℝ 2 srScalarLoss :=
    contDiff_const.mul ((contDiff_id.pow 2 |>.add contDiff_const).sqrt
      fun u ↦ (srScalarLoss_sq_pos u).ne')
  have hgrad_jl (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
      gradient (jointLoss srLoss) p =
        WithLp.toLp 2 ((100000 * p.fst.ofLp 0 / Real.sqrt (p.fst.ofLp 0 ^ 2 + 100)) • ceUnit,
          Real.cos (p.snd.ofLp 0) • ceUnit) := by
    apply HasGradientAt.gradient
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL, hjl_eq]
    have hd1 := (hasDerivAt_srScalarLoss (π₁ p)).hasFDerivAt.comp p π₁.hasFDerivAt
    have hd2 := (Real.hasDerivAt_sin (π₂ p)).hasFDerivAt.comp p π₂.hasFDerivAt
    refine (hd1.add hd2).congr_fderiv ?_
    ext q; simp [π₁, π₂, equiv, ceUnit_def, WithLp.prod_inner_apply, srEucl1_inner]; ring
  refine ⟨hjl_eq ▸ ((hc2_scalar.comp π₁.contDiff).add
      (Real.contDiff_sin.comp π₂.contDiff)).of_le (by norm_num),
    ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩, ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩,
    ⟨by norm_num, fun z ↦ ?_⟩, ⟨by positivity, fun x ↦ ?_, fun x hx x' hx' ↦ ?_⟩⟩
  · rw [jointLoss_def, jointLoss_def, srLoss, srLoss]
    have h1 := srScalarLoss_lip (p₁.fst.ofLp 0) (p₂.fst.ofLp 0)
    have h2 : |Real.sin (p₁.snd.ofLp 0) - Real.sin (p₂.snd.ofLp 0)| ≤
        1 * |p₁.snd.ofLp 0 - p₂.snd.ofLp 0| := by
      simpa using Real.abs_sin_sub_sin_le (p₁.snd.ofLp 0) (p₂.snd.ofLp 0)
    have htri : |(srScalarLoss (p₁.fst.ofLp 0) + Real.sin (p₁.snd.ofLp 0)) -
        (srScalarLoss (p₂.fst.ofLp 0) + Real.sin (p₂.snd.ofLp 0))| ≤
        |srScalarLoss (p₁.fst.ofLp 0) - srScalarLoss (p₂.fst.ofLp 0)| +
          |Real.sin (p₁.snd.ofLp 0) - Real.sin (p₂.snd.ofLp 0)| := by
      rw [show (srScalarLoss (p₁.fst.ofLp 0) + Real.sin (p₁.snd.ofLp 0)) -
          (srScalarLoss (p₂.fst.ofLp 0) + Real.sin (p₂.snd.ofLp 0)) =
          (srScalarLoss (p₁.fst.ofLp 0) - srScalarLoss (p₂.fst.ofLp 0)) +
            (Real.sin (p₁.snd.ofLp 0) - Real.sin (p₂.snd.ofLp 0)) by ring]
      exact abs_add_le _ _
    have hf : |p₁.fst.ofLp 0 - p₂.fst.ofLp 0| ≤ ‖p₁ - p₂‖ := by
      simpa [PiLp.sub_apply] using srWithLp_fst_abs_le (p₁ - p₂)
    have hs : |p₁.snd.ofLp 0 - p₂.snd.ofLp 0| ≤ ‖p₁ - p₂‖ := by
      simpa [PiLp.sub_apply] using srWithLp_snd_abs_le (p₁ - p₂)
    change |(srScalarLoss (p₁.fst.ofLp 0) + Real.sin (p₁.snd.ofLp 0)) -
        (srScalarLoss (p₂.fst.ofLp 0) + Real.sin (p₂.snd.ofLp 0))| ≤ 100001 * ‖p₁ - p₂‖
    nlinarith
  · rw [hgrad_jl p₁, hgrad_jl p₂]
    refine (srWithLp_norm_pair_le _ _ _ _).trans ?_
    have h1 := srScalarLoss_deriv_lip (p₁.fst.ofLp 0) (p₂.fst.ofLp 0)
    have h2 : |Real.cos (p₁.snd.ofLp 0) - Real.cos (p₂.snd.ofLp 0)| ≤
        |p₁.snd.ofLp 0 - p₂.snd.ofLp 0| := Real.abs_cos_sub_cos_le _ _
    have hf : |p₁.fst.ofLp 0 - p₂.fst.ofLp 0| ≤ ‖p₁ - p₂‖ := by
      simpa [PiLp.sub_apply] using srWithLp_fst_abs_le (p₁ - p₂)
    have hs : |p₁.snd.ofLp 0 - p₂.snd.ofLp 0| ≤ ‖p₁ - p₂‖ := by
      simpa [PiLp.sub_apply] using srWithLp_snd_abs_le (p₁ - p₂)
    nlinarith
  · refine ⟨isDecisionSet_srDecisionSet.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [mem_srDecisionSet_iff] at hx hy
    have hsc_icc : StrongConvexOn (Icc (-1 / 2 : ℝ) (1 / 2)) 7500 srScalarLoss := by
      rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_monotoneOn_deriv_sub (convex_Icc _ _)
        (fun u _ ↦ hasDerivAt_srScalarLoss u)]
      have hd (u : ℝ) : HasDerivAt (fun t ↦ 100000 * t / Real.sqrt (t ^ 2 + 100) - 7500 * t)
          (10000000 / (Real.sqrt (u ^ 2 + 100)) ^ 3 - 7500 * 1) u :=
        (hasDerivAt_srScalarLoss_deriv u).sub ((hasDerivAt_id u).const_mul 7500)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (Differentiable.continuous fun u ↦ (hd u).differentiableAt).continuousOn
        (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
      rw [(hd u).deriv, mul_one, sub_nonneg]
      rw [interior_Icc] at hu
      have hs_le : Real.sqrt (u ^ 2 + 100) ≤ 11 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
        exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
      have hs_pos : 0 < Real.sqrt (u ^ 2 + 100) := lt_of_lt_of_le (by norm_num) (srSqrt_ge_ten u)
      rw [le_div_iff₀ (pow_pos hs_pos 3)]
      nlinarith [pow_le_pow_left₀ hs_pos.le hs_le 3]
    have hsc := hsc_icc.2 ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ ha hb hab
    rw [Real.norm_eq_abs] at hsc
    dsimp only at hsc
    simp only [smul_eq_mul] at hsc
    dsimp [srLoss]
    rw [srEucl1_norm (x - y), PiLp.sub_apply]
    have hsin : Real.sin (z.ofLp 0) = a * Real.sin (z.ofLp 0) + b * Real.sin (z.ofLp 0) := by
      linear_combination (Real.sin (z.ofLp 0)) * hab.symm
    linarith
  · rw [srDist]; exact isFiniteFirstMomentProb_dirac _
  · rw [mem_srDecisionSet_iff] at hx hx'
    have h1 : srPhi (x.ofLp 0) = 0 := by dsimp [srPhi]; split_ifs <;> linarith
    have h2 : srPhi (x'.ofLp 0) = 0 := by dsimp [srPhi]; split_ifs <;> linarith
    rw [srDist, srDist, h1, h2, wasserstein1_self]
    positivity

private lemma srPhi_of_le {u : ℝ} (hu : u ≤ 1 / 2) : srPhi u = 0 := by
  dsimp [srPhi]; split_ifs with h
  · rfl
  · exact absurd hu h

private lemma isMixtureDominant_srLoss : IsMixtureDominant srDecisionSet srLoss srDist := by
  rw [isMixtureDominant_iff_linear (fun x _ y _ ↦ standingAssumptions_srLoss.integrable_loss x
    (standingAssumptions_srLoss.prob_D y))]
  intro x _ v hv w hw s hs₀ hs₁
  rw [mem_srDecisionSet_iff] at hv hw
  have hsvw : (s • v + (1 - s) • w).ofLp 0 ≤ 1 / 2 := by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith [hv.2, hw.2]
  have h0 : srPhi ((s • v + (1 - s) • w).ofLp 0) = 0 := srPhi_of_le hsvw
  have h1 : srPhi (v.ofLp 0) = 0 := srPhi_of_le hv.2
  have h2 : srPhi (w.ofLp 0) = 0 := srPhi_of_le hw.2
  simp only [srDist, h0, h1, h2, zero_smul, integral_dirac]
  linarith

private lemma isSmoothPerformativeRisk_srLoss :
    IsSmoothPerformativeRisk srLoss srDist 10021 3231 := by
  let f (u : ℝ) : ℝ := srScalarLoss u + Real.sin (srPhi u)
  let f1 (u : ℝ) : ℝ := 100000 * u / Real.sqrt (u ^ 2 + 100) + Real.cos (srPhi u) * srPhi1 u
  let f2 (u : ℝ) : ℝ := 10000000 / (Real.sqrt (u ^ 2 + 100)) ^ 3 +
    (-Real.sin (srPhi u) * (srPhi1 u) ^ 2 + Real.cos (srPhi u) * srPhi2 u)
  have hd1 (u : ℝ) : HasDerivAt f (f1 u) u :=
    (hasDerivAt_srScalarLoss u).add
      (((Real.hasDerivAt_sin (srPhi u)).comp u (hasDerivAt_srPhi u)))
  have hd2 (u : ℝ) : HasDerivAt f1 (f2 u) u := by
    have hcos : HasDerivAt (fun y ↦ Real.cos (srPhi y)) (-Real.sin (srPhi u) * srPhi1 u) u :=
      (Real.hasDerivAt_cos (srPhi u)).comp u (hasDerivAt_srPhi u)
    have hmul : HasDerivAt (fun y ↦ Real.cos (srPhi y) * srPhi1 y)
        (-Real.sin (srPhi u) * srPhi1 u * srPhi1 u + Real.cos (srPhi u) * srPhi2 u) u :=
      hcos.mul (hasDerivAt_srPhi1 u)
    convert (hasDerivAt_srScalarLoss_deriv u).add hmul using 1
    dsimp [f2]; ring
  have hcont2 : Continuous f2 := by
    have hphi_cont : Continuous srPhi :=
      Differentiable.continuous fun u ↦ (hasDerivAt_srPhi u).differentiableAt
    have hphi1_cont : Continuous srPhi1 :=
      Differentiable.continuous fun u ↦ (hasDerivAt_srPhi1 u).differentiableAt
    have hsq_cont : Continuous (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 100)) := by fun_prop
    refine (Continuous.div continuous_const (hsq_cont.pow 3) fun u ↦
      pow_ne_zero 3 (lt_of_lt_of_le (by norm_num) (srSqrt_ge_ten u)).ne').add ?_
    exact (((Real.continuous_sin.comp hphi_cont).neg).mul (hphi1_cont.pow 2)).add
      ((Real.continuous_cos.comp hphi_cont).mul continuous_srPhi2)
  have hc2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
    refine ⟨fun u ↦ (hd1 u).differentiableAt, by simp, ?_⟩
    have hfderiv1 : fderiv ℝ f = fun u ↦
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (f1 u) := by
      funext u; rw [(hd1 u).hasFDerivAt.fderiv]; rfl
    rw [hfderiv1]
    refine (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).contDiff.comp ?_
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun u ↦ (hd2 u).differentiableAt, ?_⟩
    have hfderiv2 : fderiv ℝ f1 = fun u ↦
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (f2 u) := by
      funext u; rw [(hd2 u).hasFDerivAt.fderiv]; rfl
    rw [hfderiv2]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hcont2
  have hphi_lip (u v : ℝ) : |srPhi u - srPhi v| ≤ 3 * |u - v| :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_srPhi t).hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using abs_srPhi1_le t)
      convex_univ (mem_univ v) (mem_univ u)
  have hphi1_lip (u v : ℝ) : |srPhi1 u - srPhi1 v| ≤ 12 * |u - v| :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_srPhi1 t).hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using abs_srPhi2_le t)
      convex_univ (mem_univ v) (mem_univ u)
  have hlip1 (u v : ℝ) : |f1 u - f1 v| ≤ 10021 * |u - v| := by
    have h1 := srScalarLoss_deriv_lip u v
    have hcos_lip : |Real.cos (srPhi u) * srPhi1 u - Real.cos (srPhi v) * srPhi1 v| ≤
        21 * |u - v| := by
      have hsc : Real.cos (srPhi u) * srPhi1 u - Real.cos (srPhi v) * srPhi1 v =
          (Real.cos (srPhi u) - Real.cos (srPhi v)) * srPhi1 u +
            Real.cos (srPhi v) * (srPhi1 u - srPhi1 v) := by ring
      rw [hsc]
      have ha : |Real.cos (srPhi u) - Real.cos (srPhi v)| ≤ |srPhi u - srPhi v| :=
        Real.abs_cos_sub_cos_le _ _
      have hb1 := abs_srPhi1_le u
      have hb2 := Real.abs_cos_le_one (srPhi v)
      have hc1 := hphi_lip u v
      have hc2' := hphi1_lip u v
      calc |(Real.cos (srPhi u) - Real.cos (srPhi v)) * srPhi1 u +
            Real.cos (srPhi v) * (srPhi1 u - srPhi1 v)|
          ≤ |Real.cos (srPhi u) - Real.cos (srPhi v)| * |srPhi1 u| +
            |Real.cos (srPhi v)| * |srPhi1 u - srPhi1 v| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (3 * |u - v|) * 3 + 1 * (12 * |u - v|) :=
            add_le_add
              (mul_le_mul (ha.trans hc1) hb1 (abs_nonneg _) (by positivity))
              (mul_le_mul hb2 hc2' (abs_nonneg _) zero_le_one)
        _ = 21 * |u - v| := by ring
    dsimp [f1]
    rw [show (100000 * u / Real.sqrt (u ^ 2 + 100) + Real.cos (srPhi u) * srPhi1 u) -
        (100000 * v / Real.sqrt (v ^ 2 + 100) + Real.cos (srPhi v) * srPhi1 v) =
        (100000 * u / Real.sqrt (u ^ 2 + 100) - 100000 * v / Real.sqrt (v ^ 2 + 100)) +
          (Real.cos (srPhi u) * srPhi1 u - Real.cos (srPhi v) * srPhi1 v) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hlip2 (u v : ℝ) : |f2 u - f2 v| ≤ 3231 * |u - v| := by
    have h1 := srScalarLoss_deriv2_lip u v
    have hA : |(-Real.sin (srPhi u) * (srPhi1 u) ^ 2) -
        (-Real.sin (srPhi v) * (srPhi1 v) ^ 2)| ≤ 99 * |u - v| := by
      have heq : (-Real.sin (srPhi u) * (srPhi1 u) ^ 2) -
          (-Real.sin (srPhi v) * (srPhi1 v) ^ 2) =
          (Real.sin (srPhi v) - Real.sin (srPhi u)) * (srPhi1 u) ^ 2 -
            Real.sin (srPhi v) * ((srPhi1 u + srPhi1 v) * (srPhi1 u - srPhi1 v)) := by ring
      rw [heq]
      have ha : |Real.sin (srPhi v) - Real.sin (srPhi u)| ≤ 3 * |u - v| :=
        (Real.abs_sin_sub_sin_le _ _).trans (by rw [abs_sub_comm]; exact hphi_lip u v)
      have hb1 : |(srPhi1 u) ^ 2| ≤ 9 := by
        rw [abs_pow]; nlinarith [abs_srPhi1_le u, abs_nonneg (srPhi1 u)]
      have hb2 : |srPhi1 u + srPhi1 v| ≤ 6 :=
        (abs_add_le _ _).trans (by linarith [abs_srPhi1_le u, abs_srPhi1_le v])
      have hs := Real.abs_sin_le_one (srPhi v)
      have hterm1 : |(Real.sin (srPhi v) - Real.sin (srPhi u)) * (srPhi1 u) ^ 2| ≤
          27 * |u - v| := by
        rw [abs_mul]
        exact (mul_le_mul ha hb1 (abs_nonneg _) (by positivity)).trans_eq (by ring)
      have hterm2 : |Real.sin (srPhi v) * ((srPhi1 u + srPhi1 v) * (srPhi1 u - srPhi1 v))| ≤
          72 * |u - v| := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul hs
          (mul_le_mul hb2 (hphi1_lip u v) (abs_nonneg _) (by positivity))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (by ring)
      exact (abs_sub _ _).trans (by linarith)
    have hAB : |(-Real.sin (srPhi u) * (srPhi1 u) ^ 2 + Real.cos (srPhi u) * srPhi2 u) -
        (-Real.sin (srPhi v) * (srPhi1 v) ^ 2 + Real.cos (srPhi v) * srPhi2 v)| ≤
        (99 + 132) * |u - v| := by
      have htermB : |Real.cos (srPhi u) * srPhi2 u - Real.cos (srPhi v) * srPhi2 v| ≤
          132 * |u - v| := by
        have heq : Real.cos (srPhi u) * srPhi2 u - Real.cos (srPhi v) * srPhi2 v =
            (Real.cos (srPhi u) - Real.cos (srPhi v)) * srPhi2 u +
              Real.cos (srPhi v) * (srPhi2 u - srPhi2 v) := by ring
        rw [heq]
        have ha : |Real.cos (srPhi u) - Real.cos (srPhi v)| ≤ 3 * |u - v| :=
          (Real.abs_cos_sub_cos_le _ _).trans (hphi_lip u v)
        have ht1 : |(Real.cos (srPhi u) - Real.cos (srPhi v)) * srPhi2 u| ≤ 36 * |u - v| := by
          rw [abs_mul]
          exact (mul_le_mul ha (abs_srPhi2_le u) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have ht2 : |Real.cos (srPhi v) * (srPhi2 u - srPhi2 v)| ≤ 96 * |u - v| := by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one (srPhi v)) (srPhi2_lip u v)
            (abs_nonneg _) zero_le_one).trans_eq (by ring)
        exact (abs_add_le _ _).trans (by linarith)
      rw [show (-Real.sin (srPhi u) * (srPhi1 u) ^ 2 + Real.cos (srPhi u) * srPhi2 u) -
          (-Real.sin (srPhi v) * (srPhi1 v) ^ 2 + Real.cos (srPhi v) * srPhi2 v) =
          ((-Real.sin (srPhi u) * (srPhi1 u) ^ 2) - (-Real.sin (srPhi v) * (srPhi1 v) ^ 2)) +
            (Real.cos (srPhi u) * srPhi2 u - Real.cos (srPhi v) * srPhi2 v) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    dsimp [f2]
    rw [show (10000000 / Real.sqrt (u ^ 2 + 100) ^ 3 +
          (-Real.sin (srPhi u) * srPhi1 u ^ 2 + Real.cos (srPhi u) * srPhi2 u)) -
        (10000000 / Real.sqrt (v ^ 2 + 100) ^ 3 +
          (-Real.sin (srPhi v) * srPhi1 v ^ 2 + Real.cos (srPhi v) * srPhi2 v)) =
        (10000000 / Real.sqrt (u ^ 2 + 100) ^ 3 - 10000000 / Real.sqrt (v ^ 2 + 100) ^ 3) +
          ((-Real.sin (srPhi u) * srPhi1 u ^ 2 + Real.cos (srPhi u) * srPhi2 u) -
            (-Real.sin (srPhi v) * srPhi1 v ^ 2 + Real.cos (srPhi v) * srPhi2 v)) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  refine isSmoothPerformativeRisk_of_scalar1D (f := f) (f' := f1) (f'' := f2) ?_
    hc2 hd1 hd2 (by norm_num) (by norm_num) hlip1 hlip2
  intro x
  simp [performativeRisk_def, srDist, srLoss, f, ceUnit_def]

private lemma isBoundedLossOn_srLoss : IsBoundedLossOn srDecisionSet srLoss 1100001 := by
  rw [isBoundedLossOn_iff]
  refine ⟨by norm_num, fun x hx z ↦ ?_⟩
  rw [mem_srDecisionSet_iff] at hx
  have hsqrt_le : Real.sqrt (x.ofLp 0 ^ 2 + 100) ≤ 11 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  have h1 : |srScalarLoss (x.ofLp 0)| ≤ 1100000 := by
    rw [srScalarLoss, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  have h2 := Real.abs_sin_le_one (z.ofLp 0)
  rw [srLoss]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Sharpness of `1 ≤ r` under Algorithm 1's literal `(1 - δ) • X` projection**:
there exists a 1D smooth strongly convex instance satisfying all standing, mixture-dominance,
smoothness, and bounded-loss assumptions with `0 < r < 1` (`r = 1 / 2`) and
`0 < δ ≤ min r (α / (2 H))` (`δ = 1 / 4 ≤ 1`), where Algorithm 1's unscaled query
`x₁ + δ • e₀ = (5 / 8) • e₀` exits `X` and violates the dynamic bias conclusion of
`zo_dynamic_bias_repaired`. By contrast,
`Papers.arxiv_2204_08281.ZerothOrderRescaled.zo_dynamic_bias_rescaled` holds for every `r > 0`. -/
theorem exists_counterexample_zo_dynamic_bias_small_r :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (r R L β ξ γ G H ℓStar δ lam : ℝ)
      (n : ℕ → ℕ) (η : ℕ → ℝ) (p₀ : Measure (EuclideanSpace ℝ (Fin 1)))
      (x₁ : EuclideanSpace ℝ (Fin 1)) (k : ℕ)
      (w : zoHistSpace (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) k),
      IsDecisionSet X r R ∧ r < 1 ∧ StandingAssumptions X ℓ D L β ξ γ ∧
      IsMixtureDominant X ℓ D ∧ IsSmoothPerformativeRisk ℓ D G H ∧
      IsBoundedLossOn X ℓ ℓStar ∧ 0 < ξ - 2 * γ * β ∧ 0 < H ∧ 0 < δ ∧
      δ ≤ min r ((ξ - 2 * γ * β) / (2 * H)) ∧ δ ≤ 1 ∧ 0 < lam ∧ lam < 1 ∧
      x₁ ∈ (1 - δ) • X ∧ IsFiniteFirstMomentProb p₀ ∧
      (∀ s : ℕ, 1 ≤ s → η s = 4 / ((ξ - 2 * γ * β) * (s : ℝ))) ∧
      (∀ s : ℕ, 1 ≤ s → 1 ≤ n s) ∧
      ((finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) / δ) * L * lam ^ n (k + 1) *
        (maxWasserstein1On X D p₀ +
          (γ / (1 - lam)) *
            (4 * (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) * ℓStar /
              ((ξ - 2 * γ * β) * δ) + 2 * δ)) <
        ‖gradient (smoothedEpochRisk δ lam (n (k + 1))
            (zoDist X δ lam n η p₀ ℓ D x₁ k w) ℓ D)
            (zoPreIter X δ η ℓ x₁ k w) -
          gradient (smoothedRisk δ ℓ D) (zoPreIter X δ η ℓ x₁ k w)‖ := by
  set E₁ := EuclideanSpace ℝ (Fin 1)
  set α : ℝ := 7500 - 2 * (1 / 10 ^ 14 : ℝ) * 10001
  have hα_pos : 0 < α := by dsimp [α]; norm_num
  have hα_ge : (7499 : ℝ) ≤ α := by dsimp [α]; norm_num
  set δ : ℝ := 1 / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hδ_le_one : δ ≤ 1 := by dsimp [δ]; norm_num
  have hδ_min : δ ≤ min (1 / 2 : ℝ) (α / (2 * (3231 : ℝ))) :=
    le_min (by dsimp [δ]; norm_num) (by
      have : (1 : ℝ) ≤ α / (2 * (3231 : ℝ)) := by dsimp [α]; norm_num
      linarith)
  set x₁ : E₁ := (3 / 8 : ℝ) • ceUnit
  let p₀ : Measure E₁ := Measure.dirac 0
  have hp₀ : IsFiniteFirstMomentProb p₀ := isFiniteFirstMomentProb_dirac 0
  have hx₁_mem : x₁ ∈ (1 - δ) • srDecisionSet := by
    refine ⟨(1 / 2 : ℝ) • ceUnit, ?_, ?_⟩
    · rw [mem_srDecisionSet_iff]; simp [ceUnit_def]
    · ext i; fin_cases i; simp [x₁, δ, ceUnit_def]; norm_num
  let η : ℕ → ℝ := fun s ↦ 4 / (α * (s : ℝ))
  let n : ℕ → ℕ := fun _ ↦ 1
  refine ⟨srDecisionSet, srLoss, srDist, 1 / 2, 1 / 2, 100001, 10001, 7500, 1 / 10 ^ 14,
    10021, 3231, 1100001, δ, 1 / 2, n, η, p₀, x₁, 0, PUnit.unit,
    isDecisionSet_srDecisionSet, by norm_num, standingAssumptions_srLoss,
    isMixtureDominant_srLoss, isSmoothPerformativeRisk_srLoss, isBoundedLossOn_srLoss,
    hα_pos, by norm_num, hδ_pos, hδ_min, hδ_le_one, by norm_num, by norm_num, hx₁_mem, hp₀,
    fun s _ ↦ rfl, fun s _ ↦ le_rfl, ?_⟩
  have hW_zero : maxWasserstein1On srDecisionSet srDist p₀ = 0 := by
    rw [maxWasserstein1On_eq_maxWasserstein1, maxWasserstein1_def]
    have hset : (fun x ↦ wasserstein1 p₀ (srDist x)) '' srDecisionSet = {0} := by
      ext d; simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_srDecisionSet_iff] at hx
        have hphi : srPhi (x.ofLp 0) = 0 := by dsimp [srPhi]; split_ifs <;> linarith
        dsimp [p₀, srDist]
        rw [hphi, zero_smul, wasserstein1_self]
      · rintro rfl
        refine ⟨0, by rw [mem_srDecisionSet_iff]; simp, ?_⟩
        have hphi : srPhi (0 : ℝ) = 0 := srPhi_of_le (by norm_num)
        dsimp [p₀, srDist]
        rw [hphi, zero_smul, wasserstein1_self]
    rw [hset, csSup_singleton]
  have hrhs_lt :
      ((finrank ℝ E₁ : ℝ) / δ) * 100001 * (1 / 2 : ℝ) ^ n (0 + 1) *
        (maxWasserstein1On srDecisionSet srDist p₀ +
          ((1 / 10 ^ 14 : ℝ) / (1 - 1 / 2)) *
            (4 * (finrank ℝ E₁ : ℝ) * 1100001 / (α * δ) + 2 * δ)) < 1 / 10000 := by
    rw [show (finrank ℝ E₁ : ℝ) = 1 by simp [E₁], hW_zero, zero_add]
    have hdiv_le : 4 * 1 * 1100001 / (α * δ) ≤ 4 * 1 * 1100001 / (7499 * (1 / 4 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [hα_ge])
    dsimp [δ, n]
    nlinarith
  have hcont_pr := isSmoothPerformativeRisk_srLoss.contDiff.continuous
  have hf_cont := continuous_expectedLoss_transitionIter standingAssumptions_srLoss hcont_pr
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) 1 hp₀
  let g : E₁ → ℝ := fun y ↦
    expectedLoss srLoss (transitionIter (1 / 2) srDist 1 p₀ y) y -
      performativeRisk srLoss srDist y
  have hg_cont : Continuous g := hf_cont.sub hcont_pr
  have hn1 : n (0 + 1) = 1 := rfl
  have hzd : zoDist srDecisionSet δ (1 / 2) n η p₀ srLoss srDist x₁ 0 PUnit.unit = p₀ :=
    zoDist_zero _ _ _ _ _ _ _ _ _ _
  have hfun1 : smoothedEpochRisk δ (1 / 2) (n (0 + 1))
      (zoDist srDecisionSet δ (1 / 2) n η p₀ srLoss srDist x₁ 0 PUnit.unit) srLoss srDist =
      NonsmoothOptimization.ballSmoothedFun δ
        (fun y ↦ expectedLoss srLoss (transitionIter (1 / 2) srDist 1 p₀ y) y) := by
    rw [hn1, hzd]
    exact funext (smoothedEpochRisk_def δ (1 / 2) 1 p₀ srLoss srDist)
  have hfun2 : smoothedRisk δ srLoss srDist =
      NonsmoothOptimization.ballSmoothedFun δ (performativeRisk srLoss srDist) :=
    funext (smoothedRisk_def δ srLoss srDist)
  have hzo_pre : zoPreIter srDecisionSet δ η srLoss x₁ 0 PUnit.unit = x₁ :=
    zoPreIter_zero _ _ _ _ _ _
  rw [hzo_pre, hfun1, hfun2,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hf_cont hδ_pos x₁,
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hcont_pr hδ_pos x₁,
    ← smul_sub]
  have _ : IsProbabilityMeasure (uniformSphereMeasure E₁) := inferInstance
  have hint_sphere (h : sphere (0 : E₁) 1 → E₁) (hh : Continuous h) :
      Integrable h (uniformSphereMeasure E₁) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
    exact Integrable.of_bound hh.aestronglyMeasurable C (.of_forall fun v ↦ hC v (mem_univ v))
  have hv_val : Continuous (fun v : sphere (0 : E₁) 1 ↦ (v : E₁)) := continuous_subtype_val
  have hv_shift : Continuous (fun v : sphere (0 : E₁) 1 ↦ x₁ + δ • (v : E₁)) :=
    continuous_const.add (hv_val.const_smul δ)
  have hi1 := hint_sphere (fun v ↦ expectedLoss srLoss
      (transitionIter (1 / 2) srDist 1 p₀ (x₁ + δ • (v : E₁)))
      (x₁ + δ • (v : E₁)) • (v : E₁))
    ((hf_cont.comp hv_shift).smul hv_val)
  have hi2 := hint_sphere
    (fun v ↦ performativeRisk srLoss srDist (x₁ + δ • (v : E₁)) • (v : E₁))
    ((hcont_pr.comp hv_shift).smul hv_val)
  rw [← integral_sub hi1 hi2]
  have hsub_eq :
      ((finrank ℝ E₁ : ℝ) / δ) • ∫ v : sphere (0 : E₁) 1,
          (expectedLoss srLoss
              (transitionIter (1 / 2) srDist 1 p₀ (x₁ + δ • (v : E₁)))
              (x₁ + δ • (v : E₁)) • (v : E₁) -
            performativeRisk srLoss srDist (x₁ + δ • (v : E₁)) • (v : E₁))
          ∂uniformSphereMeasure E₁ =
        ((finrank ℝ E₁ : ℝ) / δ) • ∫ v : sphere (0 : E₁) 1,
          g (x₁ + δ • (v : E₁)) • (v : E₁) ∂uniformSphereMeasure E₁ := by
    congr 2; ext v; dsimp [g]; rw [sub_smul]
  rw [hsub_eq, NonsmoothOptimization.integral_onePointEstimator_eq_integral_twoPointEstimator
    hg_cont δ x₁]
  have hg_eval (y : E₁) : g y = -(1 / 2 : ℝ) * Real.sin (srPhi (y.ofLp 0)) := by
    dsimp [g]
    have heq := expectedLoss_transitionIter_eq standingAssumptions_srLoss
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) 1 hp₀ y
    rw [performativeRisk_eq_expectedLoss] at heq ⊢
    have h1 : expectedLoss srLoss p₀ y - expectedLoss srLoss (srDist y) y =
        -Real.sin (srPhi (y.ofLp 0)) := by
      dsimp [p₀, srDist]
      rw [expectedLoss_def, expectedLoss_def, integral_dirac, integral_dirac, srLoss, srLoss]
      simp [ceUnit_def]
    rw [heq]; linarith [pow_one (1 / 2 : ℝ)]
  have hy_pos : (x₁ + δ • ceUnit).ofLp 0 = 5 / 8 := by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp [δ, ceUnit_def]
    norm_num
  have hy_neg : (x₁ - δ • ceUnit).ofLp 0 = 1 / 8 := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp [δ, ceUnit_def]
    norm_num
  have hphi_pos : srPhi (5 / 8 : ℝ) = 1 / 513 := by
    dsimp [srPhi]; split_ifs with h
    · norm_num at h
    · norm_num
  have hphi_neg : srPhi (1 / 8 : ℝ) = 0 := srPhi_of_le (by norm_num)
  have h2pt_const (v : sphere (0 : E₁) 1) :
      NonsmoothOptimization.twoPointEstimator g δ x₁ (v : E₁) =
        (-(Real.sin (1 / 513))) • ceUnit := by
    have hv_abs : |(v : E₁).ofLp 0| = 1 := by
      have hv_n := norm_eq_of_mem_sphere v
      rwa [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] at hv_n
    have hce : NonsmoothOptimization.twoPointEstimator g δ x₁ ceUnit =
        (-(Real.sin (1 / 513))) • ceUnit := by
      rw [NonsmoothOptimization.twoPointEstimator_def, hg_eval (x₁ + δ • ceUnit),
        hg_eval (x₁ - δ • ceUnit), hy_pos, hy_neg, hphi_pos, hphi_neg, Real.sin_zero,
        show (finrank ℝ E₁ : ℝ) = 1 by simp [E₁], smul_smul]
      dsimp [δ]
      congr 1
      ring
    rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp hv_abs with hv1 | hv1
    · have hv_eq : (v : E₁) = ceUnit := by ext i; fin_cases i; simp [ceUnit_def, hv1]
      rw [hv_eq, hce]
    · have hv_eq : (v : E₁) = -ceUnit := by ext i; fin_cases i; simp [ceUnit_def, hv1]
      rw [hv_eq, NonsmoothOptimization.twoPointEstimator_neg_dir, hce]
  simp_rw [h2pt_const]
  rw [integral_const, probReal_univ, one_smul, norm_smul, norm_ceUnit, mul_one,
    Real.norm_eq_abs, abs_neg]
  have hsin_lb : (1 / 1026 : ℝ) ≤ Real.sin (1 / 513) := by
    have hcos_lb : ∀ t ∈ Icc (0 : ℝ) (1 / 513 : ℝ), (1 / 2 : ℝ) ≤ Real.cos t := by
      intro t ht
      have ht_le : t ≤ Real.pi / 3 := by linarith [ht.2, Real.pi_gt_three]
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨ht.1, by linarith [ht.2, Real.pi_gt_three]⟩
        ⟨by positivity, by linarith [Real.pi_gt_three]⟩ ht_le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
      (by norm_num : (0 : ℝ) < 1 / 513) Real.continuous_sin.continuousOn
      fun t _ ↦ Real.hasDerivAt_sin t
    have hcos_c : (1 / 2 : ℝ) ≤ Real.cos c := hcos_lb c ⟨hc.1.le, hc.2.le⟩
    rw [Real.sin_zero, sub_zero, sub_zero, eq_div_iff (by norm_num)] at hslope
    nlinarith
  rw [abs_of_pos (by linarith)]
  linarith [hrhs_lt, hsin_lb]

end CounterexampleSmallR

end Papers.arxiv_2204_08281
