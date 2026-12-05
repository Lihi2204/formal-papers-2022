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

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Section 3.1 Zeroth-Order Bounds

This module constructs explicit 1D smooth strongly convex instances satisfying all standing,
mixture-dominance, smoothness, and bounded-loss assumptions of `arXiv:2204.08281v1`, witnessing
discrepancies in the unamended statements of Lemma 4, Theorem 1, and Corollary 1, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.exists_counterexample_lemma_expected_bounded_gradient`: standing-
  assumption-compliant oscillatory 1D counterexample to the unamended dynamic gradient-bias
  bound of Lemma 4.
- `Papers.arxiv_2204_08281.exists_counterexample_thm_zo_convergence`: standing-assumption-
  compliant 1D counterexample to unamended Theorem 1 when `1 < δ < r`.
- `Papers.arxiv_2204_08281.exists_counterexample_cor_zo_bound`: standing-assumption-compliant
  1D counterexample showing Corollary 1's printed target-accuracy hypothesis `ε < 4 r^2 ...`
  permits `1 < δ`, `α / (2 G) < δ`, `α / (2 H) < δ`, and `(1 - δ) • X ⊈ X`.

## Source correspondence

- Section 3.1 & Appendix B.2–B.4 (`results_empirical.tex:39–68`,
  `2022aaai_final.tex:255–318`, `390–454`): counterexamples to unamended Lemma 4, Theorem 1, and
  Corollary 1.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

section Counterexamples

/-- **Standing-assumption-compliant counterexample to Lemma 4 (`lemma:expected_bounded_gradient`)**:
on `E = Z = ℝ¹` with `X = oscDecisionSet = [-1, 1]` (`r = R = 1`), `ℓ = oscLoss`,
`D = oscDist 0` (`z ↦ dirac 0`), `δ = (π / 2) / 100000 ≤ min r (α / (2 H))`, `lam = 1 / 2`,
`n = 1`, `x₁ = 0 ∈ (1 - δ) • X`, and `p₀ = dirac (((π / 2) / 2e13) • ceUnit)`, `p₁(v)` is
independent of `v` so `smoothedEpochRisk` coincides identically with Lemma 4's
`E_{v ~ B}[E_{z ~ p₁}[ℓ(x + δ v, z)]]`, yet its gradient error at `x₁ = 0` exceeds Lemma 4's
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
(violating `(1 - δ) • X ⊆ X`, Lemma 6, and `zo_convergence_repaired`), `α / (2 G) < δ`, and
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

end Papers.arxiv_2204_08281
