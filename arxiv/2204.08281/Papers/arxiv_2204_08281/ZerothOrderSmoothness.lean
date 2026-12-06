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

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2204_08281.Preliminaries

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Randomized Ball Smoothing, Perturbed Optimality, and Zeroth-Order Recurrence

Randomized ball-smoothing regularity, one-point spherical gradient unbiasedness, bounded-loss
oracle properties, strong convexity and smoothness of `smoothedRisk`, convex normal cone scaling,
perturbed minimizer stability, step-size recurrences, and counterexample models, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_08281.smoothedRisk`, `Papers.arxiv_2204_08281.smoothedEpochRisk`,
  `Papers.arxiv_2204_08281.zoGradEst`, `Papers.arxiv_2204_08281.IsBoundedLossOn`.
- `Papers.arxiv_2204_08281.strongConvexOn_smoothedRisk`,
  `Papers.arxiv_2204_08281.norm_gradient_smoothedRisk_sub_le`,
  `Papers.arxiv_2204_08281.norm_gradient_performativeRisk_sub_smoothedRisk_le`.
- `Papers.arxiv_2204_08281.convexNormalCone`, `Papers.arxiv_2204_08281.perturbedOpt`,
  `Papers.arxiv_2204_08281.norm_performativeOpt_sub_perturbedOpt_le`,
  `Papers.arxiv_2204_08281.exists_counterexample_lemma_distance_between_opt`.
- `Papers.arxiv_2204_08281.technical_convergence_of_one_le`,
  `Papers.arxiv_2204_08281.technical_convergence_repaired`,
  `Papers.arxiv_2204_08281.exists_counterexample_lemma_technical_converge`.
- `Papers.arxiv_2204_08281.oscDecisionSet`, `Papers.arxiv_2204_08281.oscLoss`,
  `Papers.arxiv_2204_08281.oscDist`, `Papers.arxiv_2204_08281.standingAssumptions_oscLoss`.

## Source correspondence

- Section 3.1 (`results_empirical.tex:15–36`): `zoGradEst`, `smoothedEpochRisk`, `smoothedRisk`,
  `integral_zoGradEst_eq_gradient_smoothedEpochRisk`, `IsBoundedLossOn`.
- Appendix B.1 (`2022aaai_final.tex:235–251`, `322–387`): `strongConvexOn_smoothedRisk`,
  `norm_gradient_smoothedRisk_sub_le`, `norm_gradient_performativeRisk_sub_smoothedRisk_le`,
  `convexNormalCone`, `perturbedOpt`, `norm_performativeOpt_sub_perturbedOpt_le`,
  `technical_convergence_of_one_le`, `technical_convergence_repaired`.

## Formalization Notes

- Appendix B.1, Lemma 8 (`2022aaai_final.tex:341–379`): when `1 < δ < min r (α / H)`,
  `τ = 1 - δ < 0` reverses `N_{τ X}(τ x*)` (`exists_counterexample_lemma_distance_between_opt`);
  requiring `δ ≤ 1` restores the exact bound (`norm_performativeOpt_sub_perturbedOpt_le`).
- Appendix B.1, Lemma 9 (`2022aaai_final.tex:382–387`): at `t₀ = 0`, `t = 1 → 2` gives `D_2 ≤ a`
  rather than `a / 2` (`exists_counterexample_lemma_technical_converge`); `1 ≤ t₀` holds verbatim
  (`technical_convergence_of_one_le`) and `2 * a` holds for all `0 ≤ t₀`
  (`technical_convergence_repaired`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module PaperLib.Optimization.FirstOrder Set TauCeti.Probability
  Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2204_08281

/-! ### 1. Smoothed performative and epoch risks and one-point spherical estimator -/

section SmoothedRisksAndEstimator
section Definitions
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

/-- Ball-smoothed performative risk `L^δ(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def smoothedRisk (δ : ℝ) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) : ℝ :=
  NonsmoothOptimization.ballSmoothedFun δ (performativeRisk ℓ D) x

/-- Definitional unfolding of `smoothedRisk`. -/
theorem smoothedRisk_def (δ : ℝ) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) :
    smoothedRisk δ ℓ D x = NonsmoothOptimization.ballSmoothedFun δ (performativeRisk ℓ D) x := by
  rfl

/-- At radius `0`, `smoothedRisk 0 ℓ D x = performativeRisk ℓ D x`. -/
@[simp]
theorem smoothedRisk_zero_radius (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) :
    smoothedRisk 0 ℓ D x = performativeRisk ℓ D x := by
  rw [smoothedRisk_def, NonsmoothOptimization.ballSmoothedFun_zero_radius]

/-- Ball-smoothed dynamic epoch risk `L_t^δ(x)`. -/
@[nolint defsWithUnderscore] noncomputable def smoothedEpochRisk (δ lam : ℝ) (n : ℕ)
    (pPrev : Measure Z) (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) : ℝ :=
  NonsmoothOptimization.ballSmoothedFun δ
    (fun y ↦ expectedLoss ℓ (transitionIter lam D n pPrev y) y) x

/-- Definitional unfolding of `smoothedEpochRisk`. -/
theorem smoothedEpochRisk_def (δ lam : ℝ) (n : ℕ) (pPrev : Measure Z)
    (ℓ : E → Z → ℝ) (D : E → Measure Z) (x : E) :
    smoothedEpochRisk δ lam n pPrev ℓ D x = NonsmoothOptimization.ballSmoothedFun δ
      (fun y ↦ expectedLoss ℓ (transitionIter lam D n pPrev y) y) x := by rfl
end Definitions

section Estimator
/-- One-point spherical zeroth-order gradient estimator `((d : ℝ) / δ) • (ℓ (x + δ • v) z • v)`. -/
@[nolint defsWithUnderscore] noncomputable def zoGradEst {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : ℕ) (δ : ℝ) (ℓ : E → Z → ℝ) (x v : E) (z : Z) : E :=
  ((d : ℝ) / δ) • (ℓ (x + δ • v) z • v)

/-- Definitional unfolding of `zoGradEst`. -/
theorem zoGradEst_def {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (δ : ℝ) (ℓ : E → Z → ℝ) (x v : E) (z : Z) :
    zoGradEst d δ ℓ x v z = ((d : ℝ) / δ) • (ℓ (x + δ • v) z • v) := by rfl

/-- Norm identity for `zoGradEst` when `0 ≤ δ`. -/
theorem norm_zoGradEst {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : E → Z → ℝ) (x v : E) (z : Z) :
    ‖zoGradEst d δ ℓ x v z‖ = ((d : ℝ) / δ) * (|ℓ (x + δ • v) z| * ‖v‖) := by
  rw [zoGradEst_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ)]

/-- Norm identity for `zoGradEst` at a unit-sphere direction `v : sphere (0 : E) 1`. -/
theorem norm_zoGradEst_sphere {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : E → Z → ℝ) (x : E) (v : sphere (0 : E) 1) (z : Z) :
    ‖zoGradEst d δ ℓ x (v : E) z‖ = ((d : ℝ) / δ) * |ℓ (x + δ • (v : E)) z| := by
  rw [norm_zoGradEst d hδ, norm_eq_of_mem_sphere v, mul_one]
end Estimator

section Unbiasedness
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

/-- **Unbiasedness of `zoGradEst` for `smoothedRisk`** (continuous `performativeRisk` form). -/
theorem integral_zoGradEst_eq_gradient_smoothedRisk_of_continuous {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {δ : ℝ} (hcont : Continuous (performativeRisk ℓ D)) (hδ : 0 < δ)
    (x : E) :
    (∫ v : sphere (0 : E) 1, (∫ z, zoGradEst (finrank ℝ E) δ ℓ x (v : E) z ∂(D (x + δ • (v : E))))
        ∂uniformSphereMeasure E) = gradient (smoothedRisk δ ℓ D) x := by
  have dinner (v : sphere (0 : E) 1) :
      (∫ z, zoGradEst (finrank ℝ E) δ ℓ x (v : E) z ∂(D (x + δ • (v : E)))) =
        ((finrank ℝ E : ℝ) / δ) • (performativeRisk ℓ D (x + δ • (v : E)) • (v : E)) := by
    simp_rw [zoGradEst_def]; rw [integral_smul, integral_smul_const, ← performativeRisk_def]
  simp_rw [dinner, integral_smul]
  rw [funext (smoothedRisk_def δ ℓ D),
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous hcont hδ x]

/-- **Unbiasedness of `zoGradEst` for `smoothedRisk`** under `IsSmoothPerformativeRisk`. -/
theorem integral_zoGradEst_eq_gradient_smoothedRisk {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {G H δ : ℝ} (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hδ : 0 < δ)
    (x : E) :
    (∫ v : sphere (0 : E) 1, (∫ z, zoGradEst (finrank ℝ E) δ ℓ x (v : E) z ∂(D (x + δ • (v : E))))
        ∂uniformSphereMeasure E) = gradient (smoothedRisk δ ℓ D) x :=
  integral_zoGradEst_eq_gradient_smoothedRisk_of_continuous hSmooth.contDiff.continuous hδ x

section EpochUnbiasedness

variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] [OpensMeasurableSpace Z]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Decomposition of the dynamic expected loss along `transitionIter`. -/
theorem expectedLoss_transitionIter_eq {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {L β ξ γ lam : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (n : ℕ) {pPrev : Measure Z}
    (hpPrev : IsFiniteFirstMomentProb pPrev) (y : E) :
    expectedLoss ℓ (transitionIter lam D n pPrev y) y =
      lam ^ n * expectedLoss ℓ pPrev y + (1 - lam ^ n) * performativeRisk ℓ D y := by
  rw [expectedLoss_def, expectedLoss_def, performativeRisk_def,
    integral_transitionIter hlam₀ hlam₁ n (hStand.integrable_loss y hpPrev)
      (hStand.integrable_loss y (hStand.prob_D y)), smul_eq_mul, smul_eq_mul]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `y ↦ expectedLoss ℓ (transitionIter lam D n pPrev y) y` when
`performativeRisk ℓ D` is continuous. -/
theorem continuous_expectedLoss_transitionIter {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {L β ξ γ lam : ℝ} (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hcont : Continuous (performativeRisk ℓ D)) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (n : ℕ)
    {pPrev : Measure Z} (hpPrev : IsFiniteFirstMomentProb pPrev) :
    Continuous (fun y ↦ expectedLoss ℓ (transitionIter lam D n pPrev y) y) := by
  rw [funext (expectedLoss_transitionIter_eq hStand hlam₀ hlam₁ n hpPrev)]
  have hlip : LipschitzWith ⟨L, hStand.L_nonneg⟩ (expectedLoss ℓ pPrev) :=
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact hStand.abs_expectedLoss_sub_le hpPrev x₁ x₂
  exact (continuous_const.mul hlip.continuous).add (continuous_const.mul hcont)

/-- **Unbiasedness of `zoGradEst` for `smoothedEpochRisk`** (continuous `performativeRisk` form). -/
theorem integral_zoGradEst_eq_gradient_smoothedEpochRisk_of_continuous {X : Set E}
    {ℓ : E → Z → ℝ} {D : E → Measure Z} {L β ξ γ δ lam : ℝ} (n : ℕ) {pPrev : Measure Z}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hcont : Continuous (performativeRisk ℓ D))
    (hδ : 0 < δ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hpPrev : IsFiniteFirstMomentProb pPrev)
    (x : E) :
    (∫ v : sphere (0 : E) 1,
        (∫ z, zoGradEst (finrank ℝ E) δ ℓ x (v : E) z
          ∂(transitionIter lam D n pPrev (x + δ • (v : E))))
        ∂uniformSphereMeasure E) = gradient (smoothedEpochRisk δ lam n pPrev ℓ D) x := by
  have dinner (v : sphere (0 : E) 1) :
      (∫ z, zoGradEst (finrank ℝ E) δ ℓ x (v : E) z
          ∂(transitionIter lam D n pPrev (x + δ • (v : E)))) =
        ((finrank ℝ E : ℝ) / δ) • (expectedLoss ℓ
          (transitionIter lam D n pPrev (x + δ • (v : E))) (x + δ • (v : E)) • (v : E)) := by
    simp_rw [zoGradEst_def]; rw [integral_smul, integral_smul_const, ← expectedLoss_def]
  simp_rw [dinner, integral_smul]
  rw [funext (smoothedEpochRisk_def δ lam n pPrev ℓ D),
    NonsmoothOptimization.gradient_ballSmoothedFun_onePoint_of_continuous
      (continuous_expectedLoss_transitionIter hStand hcont hlam₀ hlam₁ n hpPrev) hδ x]

/-- **Unbiasedness of `zoGradEst` for `smoothedEpochRisk`** under `IsSmoothPerformativeRisk`. -/
theorem integral_zoGradEst_eq_gradient_smoothedEpochRisk {X : Set E} {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {L β ξ γ G H δ lam : ℝ} (n : ℕ) {pPrev : Measure Z}
    (hStand : StandingAssumptions X ℓ D L β ξ γ) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ : 0 < δ) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1) (hpPrev : IsFiniteFirstMomentProb pPrev)
    (x : E) :
    (∫ v : sphere (0 : E) 1,
        (∫ z, zoGradEst (finrank ℝ E) δ ℓ x (v : E) z
          ∂(transitionIter lam D n pPrev (x + δ • (v : E))))
        ∂uniformSphereMeasure E) = gradient (smoothedEpochRisk δ lam n pPrev ℓ D) x :=
  integral_zoGradEst_eq_gradient_smoothedEpochRisk_of_continuous n hStand
    hSmooth.contDiff.continuous hδ hlam₀ hlam₁ hpPrev x

end EpochUnbiasedness
end Unbiasedness
end SmoothedRisksAndEstimator

/-! ### 2. Uniform loss bound `IsBoundedLossOn` -/

section BoundedLoss
/-- Uniform boundedness of `|ℓ x z| ≤ ℓStar` over `x ∈ X` and `z : Z`. -/
@[nolint defsWithUnderscore]
def IsBoundedLossOn {E Z : Type*} (X : Set E) (ℓ : E → Z → ℝ) (ℓStar : ℝ) : Prop :=
  0 ≤ ℓStar ∧ ∀ x ∈ X, ∀ z : Z, |ℓ x z| ≤ ℓStar

/-- Definitional unfolding of `IsBoundedLossOn`. -/
theorem isBoundedLossOn_def {E Z : Type*} (X : Set E) (ℓ : E → Z → ℝ) (ℓStar : ℝ) :
    IsBoundedLossOn X ℓ ℓStar = (0 ≤ ℓStar ∧ ∀ x ∈ X, ∀ z : Z, |ℓ x z| ≤ ℓStar) := by rfl

/-- Equivalence characterization of `IsBoundedLossOn`. -/
@[simp, grind =]
theorem isBoundedLossOn_iff {E Z : Type*} {X : Set E} {ℓ : E → Z → ℝ} {ℓStar : ℝ} :
    IsBoundedLossOn X ℓ ℓStar ↔ 0 ≤ ℓStar ∧ ∀ x ∈ X, ∀ z : Z, |ℓ x z| ≤ ℓStar := by rfl

/-- Nonnegativity extractor `0 ≤ ℓStar`. -/
theorem IsBoundedLossOn.nonneg {E Z : Type*} {X : Set E} {ℓ : E → Z → ℝ} {ℓStar : ℝ}
    (h : IsBoundedLossOn X ℓ ℓStar) : 0 ≤ ℓStar := h.1

/-- Pointwise bound `|ℓ x z| ≤ ℓStar` for `x ∈ X` and `z : Z`. -/
theorem IsBoundedLossOn.abs_le {E Z : Type*} {X : Set E} {ℓ : E → Z → ℝ} {ℓStar : ℝ}
    (h : IsBoundedLossOn X ℓ ℓStar) {x : E} (hx : x ∈ X) (z : Z) : |ℓ x z| ≤ ℓStar := h.2 x hx z

/-- Equivalence between `BddAbove { |ℓ x z| | x ∈ X, z : Z }` and `∃ ℓStar, IsBoundedLossOn`. -/
theorem bddAbove_abs_loss_iff_exists_isBoundedLossOn {E Z : Type*} {X : Set E} (hX : X.Nonempty)
    [Nonempty Z] (ℓ : E → Z → ℝ) : BddAbove { r : ℝ | ∃ x ∈ X, ∃ z : Z, r = |ℓ x z| } ↔
      ∃ ℓStar : ℝ, IsBoundedLossOn X ℓ ℓStar := by
  refine ⟨fun hbdd ↦ ⟨sSup { r : ℝ | ∃ x ∈ X, ∃ z : Z, r = |ℓ x z| }, ?_,
    fun x hx z ↦ le_csSup hbdd ⟨x, hx, z, rfl⟩⟩,
    fun ⟨ℓStar, h⟩ ↦ ⟨ℓStar, fun _ ⟨x, hx, z, hr⟩ ↦ hr ▸ h.abs_le hx z⟩⟩
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨z₀⟩ := ‹Nonempty Z›
  exact (abs_nonneg (ℓ x₀ z₀)).trans (le_csSup hbdd ⟨x₀, hx₀, z₀, rfl⟩)

/-- `sSup` attainment of `IsBoundedLossOn` when `{ |ℓ x z| | x ∈ X, z : Z }` is bounded above. -/
theorem isBoundedLossOn_sSup {E Z : Type*} {X : Set E} {ℓ : E → Z → ℝ}
    (hbdd : BddAbove { r : ℝ | ∃ x ∈ X, ∃ z : Z, r = |ℓ x z| }) :
    IsBoundedLossOn X ℓ (sSup { r : ℝ | ∃ x ∈ X, ∃ z : Z, r = |ℓ x z| }) :=
  ⟨Real.sSup_nonneg fun _ ⟨x, _, z, hr⟩ ↦ hr ▸ abs_nonneg (ℓ x z),
    fun x hx z ↦ le_csSup hbdd ⟨x, hx, z, rfl⟩⟩

/-- Shifted query bound `|ℓ (x + δ • v) z| ≤ ℓStar + L * δ` under `StandingAssumptions`. -/
theorem IsBoundedLossOn.abs_add_smul_le_add {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] [MeasurableSpace Z] {X : Set E} {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {L β ξ γ ℓStar δ : ℝ} (hBdd : IsBoundedLossOn X ℓ ℓStar)
    (hStand : StandingAssumptions X ℓ D L β ξ γ) {x v : E} (hx : x ∈ X) (hv : ‖v‖ ≤ 1)
    (hδ : 0 ≤ δ) (z : Z) : |ℓ (x + δ • v) z| ≤ ℓStar + L * δ := by
  have hdiff := hStand.abs_loss_sub_left (x + δ • v) x z
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ] at hdiff
  nlinarith [mul_le_of_le_one_right (mul_nonneg hStand.L_nonneg hδ) hv,
    abs_sub_abs_le_abs_sub (ℓ (x + δ • v) z) (ℓ x z), hBdd.abs_le hx z]

/-- Exact feasible query bound `|ℓ (x + δ • v) z| ≤ ℓStar` when `1 ≤ r` and `0 ≤ δ ≤ 1`. -/
theorem IsBoundedLossOn.abs_add_smul_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r R ℓStar δ : ℝ} {ℓ : E → Z → ℝ} (hX : IsDecisionSet X r R) (hr : 1 ≤ r)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    {x v : E} (hx : x ∈ (1 - δ) • X) (hv : v ∈ Metric.closedBall (0 : E) 1) (z : Z) :
    |ℓ (x + δ • v) z| ≤ ℓStar := hBdd.abs_le (hX.add_smul_mem_of_one_le_r hr hδ₀ hδ₁ hx hv) z

/-- Norm bound `‖zoGradEst d δ ℓ x (v : E) z‖ ≤ ((d : ℝ) / δ) * ℓStar` for `x ∈ (1 - δ) • X`. -/
theorem IsBoundedLossOn.norm_zoGradEst_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {r R ℓStar δ : ℝ} {ℓ : E → Z → ℝ} (d : ℕ) (hX : IsDecisionSet X r R) (hr : 1 ≤ r)
    (hBdd : IsBoundedLossOn X ℓ ℓStar) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {x : E} (hx : x ∈ (1 - δ) • X) (v : sphere (0 : E) 1) (z : Z) :
    ‖zoGradEst d δ ℓ x (v : E) z‖ ≤ ((d : ℝ) / δ) * ℓStar := by
  rw [norm_zoGradEst_sphere d hδ₀.le]
  exact mul_le_mul_of_nonneg_left
    (hBdd.abs_add_smul_le hX hr hδ₀.le hδ₁ hx (sphere_subset_closedBall v.2) z)
    (div_nonneg (Nat.cast_nonneg d) hδ₀.le)
end BoundedLoss
/-! ### 3. Smoothness and strong convexity of `smoothedRisk` (Lemmas 6 and 7) -/
section SmoothnessAndStrongConvexity
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

/-- Integrability of any continuous map over `uniformBallMeasure (0 : E) 1`. -/
theorem integrable_ball_of_continuous' {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : Continuous f) : Integrable f (uniformBallMeasure (0 : E) 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C <| by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu; exact hC u hu

omit [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `gradient (performativeRisk ℓ D)` under `IsSmoothPerformativeRisk`. -/
theorem continuous_gradient_of_isSmoothPerformativeRisk {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {G H : ℝ} (hSmooth : IsSmoothPerformativeRisk ℓ D G H) :
    Continuous (gradient (performativeRisk ℓ D)) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨G, hSmooth.G_nonneg⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hSmooth.lip_gradient x y).continuous

omit [MeasurableSpace E] [BorelSpace E] in
private lemma differentiable_gradient_of_isSmoothPerformativeRisk {ℓ : E → Z → ℝ}
    {D : E → Measure Z} {G H : ℝ} (hSmooth : IsSmoothPerformativeRisk ℓ D G H) :
    Differentiable ℝ (gradient (performativeRisk ℓ D)) := by
  have hc1 := hSmooth.contDiff.fderiv_right (m := 1) (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.differentiable.comp (hc1.differentiable one_ne_zero)

/-- Ball-integral gradient representation
`HasGradientAt (smoothedRisk δ ℓ D) (∫ w, gradient (performativeRisk ℓ D) (x + δ • w) ∂μ_B) x`
valid for every `δ : ℝ` under `IsSmoothPerformativeRisk`. -/
theorem hasGradientAt_smoothedRisk {ℓ : E → Z → ℝ} {D : E → Measure Z} {G H : ℝ}
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (δ : ℝ) (x₀ : E) :
    HasGradientAt (smoothedRisk δ ℓ D)
      (∫ w, gradient (performativeRisk ℓ D) (x₀ + δ • w) ∂uniformBallMeasure (0 : E) 1) x₀ := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  set g := gradient (performativeRisk ℓ D)
  have hg_cont : Continuous g := continuous_gradient_of_isSmoothPerformativeRisk hSmooth
  have hf_eq : smoothedRisk δ ℓ D =
      fun x ↦ ∫ w, performativeRisk ℓ D (x + δ • w) ∂uniformBallMeasure (0 : E) 1 :=
    funext fun x ↦ by rw [smoothedRisk_def, NonsmoothOptimization.ballSmoothedFun_def]
  rw [hf_eq, hasGradientAt_iff_hasFDerivAt_innerSL]
  let F' : E → E → E →L[ℝ] ℝ := fun x w ↦ innerSL ℝ (g (x + δ • w))
  have hg_int : Integrable (fun w ↦ g (x₀ + δ • w)) (uniformBallMeasure (0 : E) 1) :=
    integrable_ball_of_continuous' (hg_cont.comp (by fun_prop))
  let B : ℝ := ‖g x₀‖ + G * (1 + |δ|)
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun x w ↦ performativeRisk ℓ D (x + δ • w)) (F' := F') (x₀ := x₀)
    (s := Metric.ball x₀ 1) (bound := fun _ ↦ B)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
    (.of_forall fun x ↦ (integrable_ball_of_continuous'
      (hSmooth.contDiff.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (integrable_ball_of_continuous' (hSmooth.contDiff.continuous.comp (by fun_prop)))
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hg_int.aestronglyMeasurable)
    (by
      filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with w hw x hx
      rw [innerSL_apply_norm]
      have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
      have hx1 : ‖x - x₀‖ ≤ 1 := by simpa [dist_eq_norm] using (Metric.mem_ball.mp hx).le
      have hdist : ‖(x + δ • w) - x₀‖ ≤ 1 + |δ| := by
        calc ‖(x + δ • w) - x₀‖ = ‖(x - x₀) + δ • w‖ := by abel_nf
          _ ≤ ‖x - x₀‖ + ‖δ • w‖ := norm_add_le _ _
          _ ≤ 1 + |δ| := by
              rw [norm_smul, Real.norm_eq_abs]
              nlinarith [mul_le_of_le_one_right (abs_nonneg δ) hw1]
      linarith [hSmooth.lip_gradient (x + δ • w) x₀, norm_le_insert' (g (x + δ • w)) (g x₀),
        mul_le_mul_of_nonneg_left hdist hSmooth.G_nonneg])
    (integrable_const B)
    (.of_forall fun w x _ ↦ by
      simpa [F', Function.comp_def] using (hasGradientAt_iff_hasFDerivAt_innerSL.mp
        (hSmooth.differentiable (x + δ • w)).hasGradientAt).comp x
          ((hasFDerivAt_id x).add_const (δ • w)))
  have hcomm : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
      (∫ w, g (x₀ + δ • w) ∂uniformBallMeasure (0 : E) 1) =
      ∫ w, F' x₀ w ∂uniformBallMeasure (0 : E) 1 :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm hg_int).symm
  rwa [← hcomm] at hderiv

/-- Explicit gradient identity `gradient (smoothedRisk δ ℓ D) x = ∫ w, ∇ L(x + δ • w) ∂μ_B`. -/
theorem gradient_smoothedRisk_eq_integral {ℓ : E → Z → ℝ} {D : E → Measure Z} {G H : ℝ}
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (δ : ℝ) (x : E) :
    gradient (smoothedRisk δ ℓ D) x =
      ∫ w, gradient (performativeRisk ℓ D) (x + δ • w) ∂uniformBallMeasure (0 : E) 1 :=
  (hasGradientAt_smoothedRisk hSmooth δ x).gradient

/-- Differentiability of `smoothedRisk δ ℓ D` for every `δ : ℝ` under `IsSmoothPerformativeRisk`. -/
theorem differentiable_smoothedRisk {ℓ : E → Z → ℝ} {D : E → Measure Z} {G H : ℝ}
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (δ : ℝ) :
    Differentiable ℝ (smoothedRisk δ ℓ D) :=
  fun x ↦ (hasGradientAt_smoothedRisk hSmooth δ x).differentiableAt

/-- `G`-Lipschitz continuity of `gradient (smoothedRisk δ ℓ D)`. -/
theorem norm_gradient_smoothedRisk_sub_le {ℓ : E → Z → ℝ} {D : E → Measure Z} {G H : ℝ}
    (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (δ : ℝ) (x x' : E) :
    ‖gradient (smoothedRisk δ ℓ D) x - gradient (smoothedRisk δ ℓ D) x'‖ ≤ G * ‖x - x'‖ := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hint (z : E) : Integrable (fun w ↦ gradient (performativeRisk ℓ D) (z + δ • w))
      (uniformBallMeasure (0 : E) 1) :=
    integrable_ball_of_continuous'
      ((continuous_gradient_of_isSmoothPerformativeRisk hSmooth).comp (by fun_prop))
  rw [gradient_smoothedRisk_eq_integral hSmooth δ x,
    gradient_smoothedRisk_eq_integral hSmooth δ x', ← integral_sub (hint x) (hint x')]
  refine (norm_integral_le_of_norm_le (integrable_const (G * ‖x - x'‖))
    (.of_forall fun w ↦ ?_)).trans_eq (by simp)
  simpa only [add_sub_add_right_eq_sub] using hSmooth.lip_gradient (x + δ • w) (x' + δ • w)

/-- Gradient approximation bound
`‖gradient (performativeRisk ℓ D) x - gradient (smoothedRisk δ ℓ D) x‖ ≤ G * δ` for `0 ≤ δ`. -/
theorem norm_gradient_performativeRisk_sub_smoothedRisk_le {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {G H δ : ℝ} (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hδ : 0 ≤ δ) (x : E) :
    ‖gradient (performativeRisk ℓ D) x - gradient (smoothedRisk δ ℓ D) x‖ ≤ G * δ := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hint : Integrable (fun w ↦ gradient (performativeRisk ℓ D) (x + δ • w))
      (uniformBallMeasure (0 : E) 1) :=
    integrable_ball_of_continuous'
      ((continuous_gradient_of_isSmoothPerformativeRisk hSmooth).comp (by fun_prop))
  rw [gradient_smoothedRisk_eq_integral hSmooth δ x,
    show gradient (performativeRisk ℓ D) x =
      ∫ _ : E, gradient (performativeRisk ℓ D) x ∂uniformBallMeasure (0 : E) 1 by simp,
    ← integral_sub (integrable_const _) hint]
  refine (norm_integral_le_of_norm_le (integrable_const (G * δ)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with w hw
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  refine (hSmooth.lip_gradient x (x + δ • w)).trans ?_
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ]
  nlinarith [mul_le_of_le_one_right hδ hw1, hSmooth.G_nonneg]

/-- `(H * δ)`-Lipschitz bound on the gradient perturbation
`x ↦ gradient (smoothedRisk δ ℓ D) x - gradient (performativeRisk ℓ D) x`. -/
theorem norm_gradient_smoothedRisk_sub_performativeRisk_lip {ℓ : E → Z → ℝ} {D : E → Measure Z}
    {G H δ : ℝ} (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hδ : 0 ≤ δ) (x x' : E) :
    ‖(gradient (smoothedRisk δ ℓ D) x - gradient (performativeRisk ℓ D) x) -
        (gradient (smoothedRisk δ ℓ D) x' - gradient (performativeRisk ℓ D) x')‖ ≤
      H * δ * ‖x - x'‖ := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  set g := gradient (performativeRisk ℓ D)
  have hg_cont := continuous_gradient_of_isSmoothPerformativeRisk hSmooth
  have hg_diff := differentiable_gradient_of_isSmoothPerformativeRisk hSmooth
  let φ : E → E → E := fun w y ↦ g (y + δ • w) - g y
  have hint_φ (y : E) : Integrable (fun w ↦ φ w y) (uniformBallMeasure (0 : E) 1) :=
    (integrable_ball_of_continuous' (hg_cont.comp (by fun_prop))).sub (integrable_const (g y))
  have hrep (y : E) : gradient (smoothedRisk δ ℓ D) y - g y =
      ∫ w, φ w y ∂uniformBallMeasure (0 : E) 1 := by
    rw [gradient_smoothedRisk_eq_integral hSmooth δ y,
      show g y = ∫ _ : E, g y ∂uniformBallMeasure (0 : E) 1 by simp,
      ← integral_sub _ (integrable_const (g y))]
    exact integrable_ball_of_continuous'
      (hg_cont.comp (continuous_const.add (continuous_const.smul continuous_id)))
  rw [hrep x, hrep x', ← integral_sub (hint_φ x) (hint_φ x')]
  refine (norm_integral_le_of_norm_le (integrable_const (H * δ * ‖x - x'‖)) ?_).trans_eq (by simp)
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with w hw
  have hw1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hw
  refine (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun y ↦ fderiv ℝ g (y + δ • w) - fderiv ℝ g y)
    (fun y _ ↦ (((hg_diff (y + δ • w)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).add_const (δ • w))).sub (hg_diff y).hasFDerivAt).hasFDerivWithinAt)
    (fun y _ ↦ (hSmooth.lip_hessian (y + δ • w) y).trans_eq
      (by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ]))
    convex_univ (mem_univ x') (mem_univ x)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [mul_le_of_le_one_right hδ hw1, hSmooth.H_nonneg]) (norm_nonneg _)

/-- Exact `(ξ - 2 * γ * β - H * δ)`-strong convexity of `smoothedRisk δ ℓ D` on `X`. -/
theorem strongConvexOn_smoothedRisk_sub {Z' : Type*} [NormedAddCommGroup Z']
    [InnerProductSpace ℝ Z'] [CompleteSpace Z'] [MeasurableSpace Z'] [OpensMeasurableSpace Z']
    [SecondCountableTopology Z'] {X : Set E} {ℓ : E → Z' → ℝ} {D : E → Measure Z'}
    {L β ξ γ G H δ : ℝ} (hX : Convex ℝ X) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H) (hδ : 0 ≤ δ) :
    StrongConvexOn X (ξ - 2 * γ * β - H * δ) (smoothedRisk δ ℓ D) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hX
    (fun x _ ↦ (differentiable_smoothedRisk hSmooth δ x).hasGradientAt)]
  intro x hx y hy
  have hsc := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt hX
    (fun z _ ↦ (hSmooth.differentiable z).hasGradientAt)).mp
    (strongConvexOn_performativeRisk hX hStand hMix) x hx y hy
  set h : E → E := fun z ↦ gradient (smoothedRisk δ ℓ D) z - gradient (performativeRisk ℓ D) z
  have hcs : -⟪h y - h x, y - x⟫_ℝ ≤ H * δ * ‖y - x‖ ^ 2 := by
    rw [← inner_neg_left, neg_sub]
    exact (real_inner_le_norm _ _).trans (by
      rw [norm_sub_rev]
      nlinarith [mul_le_mul_of_nonneg_right
        (norm_gradient_smoothedRisk_sub_performativeRisk_lip hSmooth hδ y x) (norm_nonneg (y - x))])
  rw [show gradient (smoothedRisk δ ℓ D) y - gradient (smoothedRisk δ ℓ D) x =
      (gradient (performativeRisk ℓ D) y - gradient (performativeRisk ℓ D) x) + (h y - h x) by
    dsimp [h]; abel, inner_add_left]
  linarith

/-- **Strong convexity of smoothed performative risk** (`lem:strong_convex_mu`): when `0 ≤ δ` and
`H * δ ≤ c * (ξ - 2 * γ * β)`, `smoothedRisk δ ℓ D` is `((1 - c) * (ξ - 2 * γ * β))`-strongly
convex on `X`. -/
theorem strongConvexOn_smoothedRisk {Z' : Type*} [NormedAddCommGroup Z']
    [InnerProductSpace ℝ Z'] [CompleteSpace Z'] [MeasurableSpace Z'] [OpensMeasurableSpace Z']
    [SecondCountableTopology Z'] {X : Set E} {ℓ : E → Z' → ℝ} {D : E → Measure Z'}
    {L β ξ γ G H c δ : ℝ} (hX : Convex ℝ X) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ : 0 ≤ δ) (hδH : H * δ ≤ c * (ξ - 2 * γ * β)) :
    StrongConvexOn X ((1 - c) * (ξ - 2 * γ * β)) (smoothedRisk δ ℓ D) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt hX
    (fun x _ ↦ (differentiable_smoothedRisk hSmooth δ x).hasGradientAt)]
  intro x hx y hy
  exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖y - x‖)).trans
    ((strongConvexOn_iff_inner_sub_le_of_hasGradientAt hX
      (fun z _ ↦ (differentiable_smoothedRisk hSmooth δ z).hasGradientAt)).mp
      (strongConvexOn_smoothedRisk_sub hX hStand hMix hSmooth hδ) x hx y hy)

end SmoothnessAndStrongConvexity

/-! ### 4. Convex normal cone, `perturbedOpt`, and Lemma 8 (sharp repair) -/

section NormalConeAndPerturbedOpt

section NormalCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex normal cone `N_X(x) = { v : E | x ∈ X ∧ ∀ y ∈ X, ⟪v, y - x⟫_ℝ ≤ 0 }`. -/
@[nolint defsWithUnderscore] def convexNormalCone (X : Set E) (x : E) : Set E :=
  { v : E | x ∈ X ∧ ∀ y ∈ X, ⟪v, y - x⟫_ℝ ≤ 0 }

/-- Definitional unfolding of `convexNormalCone`. -/
theorem convexNormalCone_def (X : Set E) (x : E) :
    convexNormalCone X x = { v : E | x ∈ X ∧ ∀ y ∈ X, ⟪v, y - x⟫_ℝ ≤ 0 } := by rfl

/-- Membership characterization for `convexNormalCone`. -/
@[simp, grind =]
theorem mem_convexNormalCone_iff {X : Set E} {x v : E} :
    v ∈ convexNormalCone X x ↔ x ∈ X ∧ ∀ y ∈ X, ⟪v, y - x⟫_ℝ ≤ 0 := by rfl

/-- Equivalence between `convexNormalCone` and `VariationalAnalysis.frechetNormalCone`. -/
theorem mem_convexNormalCone_iff_innerSL_mem_frechetNormalCone {X : Set E} (hX : Convex ℝ X)
    {x v : E} :
    v ∈ convexNormalCone X x ↔ innerSL ℝ v ∈ VariationalAnalysis.frechetNormalCone X x := by
  by_cases hx : x ∈ X
  · rw [mem_convexNormalCone_iff, VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hX hx]
    simp [hx]
  · simp [hx]

/-- Equivalence between `-g x ∈ convexNormalCone X x` and `Performative.IsFirstOrderOptimalOn`. -/
theorem neg_mem_convexNormalCone_iff_isFirstOrderOptimalOn {X : Set E} {g : E → E} {x : E} :
    -g x ∈ convexNormalCone X x ↔ Performative.IsFirstOrderOptimalOn X g x := by
  rw [mem_convexNormalCone_iff, Performative.isFirstOrderOptimalOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_neg_left]; constructor <;> intro h <;> linarith

/-- Positive scaling invariance `convexNormalCone (τ • X) (τ • x) = convexNormalCone X x`. -/
theorem convexNormalCone_smul_pos {τ : ℝ} (hτ : 0 < τ) (X : Set E) (x : E) :
    convexNormalCone (τ • X) (τ • x) = convexNormalCone X x := by
  ext v; simp only [mem_convexNormalCone_iff, mem_smul_set_iff_inv_smul_mem₀ hτ.ne',
    inv_smul_smul₀ hτ.ne']
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h y' hy' ↦ ?_⟩
  · have hτy := h (τ • y) (by rwa [inv_smul_smul₀ hτ.ne'])
    rw [← smul_sub, real_inner_smul_right] at hτy; exact nonpos_of_mul_nonpos_right hτy hτ
  · rw [show y' - τ • x = τ • (τ⁻¹ • y' - x) by rw [smul_sub, smul_inv_smul₀ hτ.ne'],
      real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hτ.le (h (τ⁻¹ • y') hy')

end NormalCone

section PerturbedOpt

/-- Selected minimizer `x̄^δ` of `smoothedRisk δ ℓ D` over `(1 - δ) • X`, or `0` if none exists. -/
@[nolint defsWithUnderscore]
noncomputable def perturbedOpt {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    (X : Set E) (δ : ℝ) (ℓ : E → Z → ℝ) (D : E → Measure Z) : E :=
  @dite _ (∃ x : E, x ∈ (1 - δ) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ) • X) x)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `perturbedOpt`. -/
theorem perturbedOpt_def {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    (X : Set E) (δ : ℝ) (ℓ : E → Z → ℝ) (D : E → Measure Z) :
    perturbedOpt X δ ℓ D =
      @dite _ (∃ x : E, x ∈ (1 - δ) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ) • X) x)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [SecondCountableTopology Z]
  {ℓ : E → Z → ℝ} {D : E → Measure Z}

/-- Existence and uniqueness of the minimizer of `smoothedRisk δ ℓ D` on `(1 - δ) • X`. -/
theorem existsUnique_isMinOn_smoothedRisk {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδH : H * δ < ξ - 2 * γ * β) :
    ∃! x : E, x ∈ (1 - δ) • X ∧ IsMinOn (smoothedRisk δ ℓ D) ((1 - δ) • X) x := by
  obtain ⟨x₀, hx₀, hmin₀⟩ :=
    (hX.isCompact.image (continuous_const.smul continuous_id)).exists_isMinOn
      (hX.one_sub_smul_nonempty δ) (differentiable_smoothedRisk hSmooth δ).continuous.continuousOn
  have hscX := strongConvexOn_smoothedRisk_sub hX.convex hStand hMix hSmooth hδ₀
  have hsc : StrongConvexOn ((1 - δ) • X) (ξ - 2 * γ * β - H * δ) (smoothedRisk δ ℓ D) :=
    ⟨hX.convex_one_sub_smul δ, fun u hu v hv a b ha hb hab ↦
      hscX.2 (hX.one_sub_smul_subset hδ₀ hδ₁ hu) (hX.one_sub_smul_subset hδ₀ hδ₁ hv) ha hb hab⟩
  exact ⟨x₀, ⟨hx₀, hmin₀⟩, fun y hy ↦
    Performative.eq_of_isMinOn_of_strongConvexOn (sub_pos.mpr hδH) hsc hy.1 hx₀ hy.2 hmin₀⟩

/-- Membership `perturbedOpt X δ ℓ D ∈ (1 - δ) • X`. -/
theorem perturbedOpt_mem {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδH : H * δ < ξ - 2 * γ * β) :
    perturbedOpt X δ ℓ D ∈ (1 - δ) • X := by
  have hex := (existsUnique_isMinOn_smoothedRisk hX hStand hMix hSmooth hδ₀ hδ₁ hδH).exists
  rw [perturbedOpt_def, dite_eq_left hex]; exact hex.choose_spec.1

/-- Minimality `IsMinOn (smoothedRisk δ ℓ D) ((1 - δ) • X) (perturbedOpt X δ ℓ D)`. -/
theorem perturbedOpt_isMinOn {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδH : H * δ < ξ - 2 * γ * β) :
    IsMinOn (smoothedRisk δ ℓ D) ((1 - δ) • X) (perturbedOpt X δ ℓ D) := by
  have hex := (existsUnique_isMinOn_smoothedRisk hX hStand hMix hSmooth hδ₀ hδ₁ hδH).exists
  rw [perturbedOpt_def, dite_eq_left hex]; exact hex.choose_spec.2

/-- Uniqueness characterization of `perturbedOpt X δ ℓ D`. -/
theorem eq_perturbedOpt_of_isMinOn {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδH : H * δ < ξ - 2 * γ * β)
    {x : E} (hx : x ∈ (1 - δ) • X) (hmin : IsMinOn (smoothedRisk δ ℓ D) ((1 - δ) • X) x) :
    x = perturbedOpt X δ ℓ D :=
  (existsUnique_isMinOn_smoothedRisk hX hStand hMix hSmooth hδ₀ hδ₁ hδH).unique ⟨hx, hmin⟩
    ⟨perturbedOpt_mem hX hStand hMix hSmooth hδ₀ hδ₁ hδH,
      perturbedOpt_isMinOn hX hStand hMix hSmooth hδ₀ hδ₁ hδH⟩

/-- First-order variational optimality of `perturbedOpt X δ ℓ D` on `(1 - δ) • X`. -/
theorem isFirstOrderOptimalOn_perturbedOpt {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδH : H * δ < ξ - 2 * γ * β) :
    Performative.IsFirstOrderOptimalOn ((1 - δ) • X) (gradient (smoothedRisk δ ℓ D))
      (perturbedOpt X δ ℓ D) :=
  Performative.isFirstOrderOptimalOn_of_isMinOn (hX.convex_one_sub_smul δ)
    (perturbedOpt_mem hX hStand hMix hSmooth hδ₀ hδ₁ hδH)
    (perturbedOpt_isMinOn hX hStand hMix hSmooth hδ₀ hδ₁ hδH)
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (differentiable_smoothedRisk hSmooth δ (perturbedOpt X δ ℓ D)).hasGradientAt)

/-- **Sharp repaired distance bound between `performativeOpt` and `perturbedOpt`**
(`lem:distance_between_opt` repaired with `δ ≤ 1`): for `0 ≤ δ ≤ 1` and `H * δ < ξ - 2 * γ * β`,
`‖x* - x̄^δ‖ ≤ δ * ((1 + G / α) * ‖x*‖ + G / α)` where `α = ξ - 2 * γ * β`. -/
theorem norm_performativeOpt_sub_perturbedOpt_le {X : Set E} {r R L β ξ γ G H δ : ℝ}
    (hX : IsDecisionSet X r R) (hStand : StandingAssumptions X ℓ D L β ξ γ)
    (hMix : IsMixtureDominant X ℓ D) (hSmooth : IsSmoothPerformativeRisk ℓ D G H)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδH : H * δ < ξ - 2 * γ * β) :
    ‖performativeOpt X ℓ D - perturbedOpt X δ ℓ D‖ ≤
      δ * ((1 + G / (ξ - 2 * γ * β)) * ‖performativeOpt X ℓ D‖ + G / (ξ - 2 * γ * β)) := by
  set α := ξ - 2 * γ * β
  have hα : 0 < α := lt_of_le_of_lt (mul_nonneg hSmooth.H_nonneg hδ₀) hδH
  set xStar := performativeOpt X ℓ D; set xBar := perturbedOpt X δ ℓ D
  have hxStar_opt := performativeOpt_isPerformativelyOptimal hX hStand hMix hα
  have hxBar_mem := perturbedOpt_mem hX hStand hMix hSmooth hδ₀ hδ₁ hδH
  rcases eq_or_lt_of_le hδ₁ with rfl | hδ_lt_one
  · rw [show xBar = 0 by rwa [sub_self, zero_smul_set hX.nonempty] at hxBar_mem, sub_zero, one_mul]
    nlinarith [div_nonneg hSmooth.G_nonneg hα.le, norm_nonneg xStar]
  · set τ := 1 - δ; have hτ : 0 < τ := sub_pos.mpr hδ_lt_one
    obtain ⟨xTilde, hxTilde_mem, hxTilde_min⟩ :=
      (hX.isCompact.image (continuous_const.smul continuous_id)).exists_isMinOn
        (hX.one_sub_smul_nonempty δ) hSmooth.contDiff.continuous.continuousOn
    have hscX := strongConvexOn_performativeRisk hX.convex hStand hMix
    have hscτ : StrongConvexOn (τ • X) α (performativeRisk ℓ D) :=
      ⟨hX.convex_one_sub_smul δ, fun u hu v hv a b ha hb hab ↦
        hscX.2 (hX.one_sub_smul_subset hδ₀ hδ₁ hu) (hX.one_sub_smul_subset hδ₀ hδ₁ hv) ha hb hab⟩
    have hfo_τxStar : Performative.IsFirstOrderOptimalOn (τ • X)
        (fun _ ↦ gradient (performativeRisk ℓ D) xStar) (τ • xStar) := by
      rw [← neg_mem_convexNormalCone_iff_isFirstOrderOptimalOn, convexNormalCone_smul_pos hτ,
        neg_mem_convexNormalCone_iff_isFirstOrderOptimalOn]
      exact Performative.isFirstOrderOptimalOn_of_isMinOn hX.convex hxStar_opt.mem
        hxStar_opt.isMinOn (hasGradientAt_iff_hasFDerivAt_innerSL.mp
          (hSmooth.differentiable xStar).hasGradientAt)
    have hfo_xTilde : Performative.IsFirstOrderOptimalOn (τ • X)
        (gradient (performativeRisk ℓ D)) xTilde :=
      Performative.isFirstOrderOptimalOn_of_isMinOn (hX.convex_one_sub_smul δ) hxTilde_mem
        hxTilde_min (hasGradientAt_iff_hasFDerivAt_innerSL.mp
          (hSmooth.differentiable xTilde).hasGradientAt)
    have hgrad_shift : ‖gradient (performativeRisk ℓ D) (τ • xStar) -
        gradient (performativeRisk ℓ D) xStar‖ ≤ G * (δ * ‖xStar‖) :=
      (hSmooth.lip_gradient _ _).trans_eq (by
        rw [show τ • xStar - xStar = -(δ • xStar) by dsimp [τ]; module, norm_neg, norm_smul,
          Real.norm_of_nonneg hδ₀])
    have h1 := Performative.norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hα hscτ
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable xTilde).hasGradientAt)
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable (τ • xStar)).hasGradientAt)
      hfo_xTilde hfo_τxStar hgrad_shift
    have hpart1 : ‖xStar - xTilde‖ ≤ δ * (1 + G / α) * ‖xStar‖ := by
      calc ‖xStar - xTilde‖ = ‖(xStar - τ • xStar) - (xTilde - τ • xStar)‖ := by abel_nf
        _ ≤ ‖xStar - τ • xStar‖ + ‖xTilde - τ • xStar‖ := norm_sub_le _ _
        _ ≤ δ * ‖xStar‖ + (G * (δ * ‖xStar‖)) / α := by
            rw [show xStar - τ • xStar = δ • xStar by dsimp [τ]; module, norm_smul,
              Real.norm_of_nonneg hδ₀]; linarith [h1]
        _ = δ * (1 + G / α) * ‖xStar‖ := by ring
    have hpart2 := Performative.norm_sub_le_of_isFirstOrderOptimalOn_strongConvex hα hscτ
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable xTilde).hasGradientAt)
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hSmooth.differentiable xBar).hasGradientAt)
      hfo_xTilde (isFirstOrderOptimalOn_perturbedOpt hX hStand hMix hSmooth hδ₀ hδ₁ hδH)
      (norm_gradient_performativeRisk_sub_smoothedRisk_le hSmooth hδ₀ xBar)
    calc ‖xStar - xBar‖ ≤ ‖xStar - xTilde‖ + ‖xTilde - xBar‖ :=
          norm_sub_le_norm_sub_add_norm_sub xStar xTilde xBar
      _ ≤ δ * (1 + G / α) * ‖xStar‖ + (G * δ) / α := add_le_add hpart1 hpart2
      _ = δ * ((1 + G / α) * ‖xStar‖ + G / α) := by ring

end PerturbedOpt
end NormalConeAndPerturbedOpt

/-! ### 5. Inductive step-size recurrence (Lemma 9, sharp repair, and counterexample) -/

section TechnicalRecurrence

/-- **Verbatim Lemma 9 recurrence bound for `1 ≤ t₀`** (`lem:technicalconverge` with `1 ≤ t₀`). -/
theorem technical_convergence_of_one_le {Dseq : ℕ → ℝ} {t₀ a : ℝ}
    (hD : ∀ t : ℕ, 1 ≤ t → 0 ≤ Dseq t) (ht₀ : 1 ≤ t₀) (ha : 0 < a)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      Dseq (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * Dseq t + a / ((t : ℝ) + t₀) ^ 2) :
    ∀ t : ℕ, 1 ≤ t → Dseq t ≤ max ((1 + t₀) * Dseq 1) a / ((t : ℝ) + t₀) := by
  set M := max ((1 + t₀) * Dseq 1) a
  have hM_pos : 0 < M := ha.trans_le (le_max_right _ _)
  intro t ht; induction t, ht using Nat.le_induction with
  | base => rw [Nat.cast_one, le_div_iff₀ (by linarith), mul_comm]; exact le_max_left _ _
  | succ k hk ih =>
    set s : ℝ := (k : ℝ) + t₀
    have hk_pos : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hs_ge_two : 2 ≤ s := by dsimp [s]; linarith
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s + 1 := by linarith
    have h1_nonneg : 0 ≤ 1 - 2 / s := by rw [sub_nonneg, div_le_one hs_pos]; exact hs_ge_two
    have _ := hD k hk
    rw [show ((k + 1 : ℕ) : ℝ) + t₀ = s + 1 by dsimp [s]; push_cast; ring]
    calc Dseq (k + 1) ≤ (1 - 2 / s) * (M / s) + M / s ^ 2 :=
          (hrec k hk).trans (add_le_add (mul_le_mul_of_nonneg_left ih h1_nonneg)
            (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg s)))
      _ = M * (s - 1) / s ^ 2 := by field_simp [hs_pos.ne']; ring
      _ ≤ M / (s + 1) := by rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs1_pos]; nlinarith [hM_pos]

/-- **Repaired Lemma 9 recurrence bound for all `0 ≤ t₀`**. -/
theorem technical_convergence_repaired {Dseq : ℕ → ℝ} {t₀ a : ℝ}
    (hD : ∀ t : ℕ, 1 ≤ t → 0 ≤ Dseq t) (ht₀ : 0 ≤ t₀) (ha : 0 < a)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      Dseq (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * Dseq t + a / ((t : ℝ) + t₀) ^ 2) :
    ∀ t : ℕ, 1 ≤ t → Dseq t ≤ max ((1 + t₀) * Dseq 1) (2 * a) / ((t : ℝ) + t₀) := by
  set M := max ((1 + t₀) * Dseq 1) (2 * a)
  have hM_pos : 0 < M := (by positivity : 0 < 2 * a).trans_le (le_max_right _ _)
  intro t ht; induction t, ht using Nat.le_induction with
  | base => rw [Nat.cast_one, le_div_iff₀ (by linarith), mul_comm]; exact le_max_left _ _
  | succ k hk ih =>
    set s : ℝ := (k : ℝ) + t₀
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs1_pos : 0 < s + 1 := by linarith
    rw [show ((k + 1 : ℕ) : ℝ) + t₀ = s + 1 by dsimp [s]; push_cast; ring]
    rcases le_or_gt 2 s with hs2 | hs2
    · have h1_nn : 0 ≤ 1 - 2 / s := by rw [sub_nonneg, div_le_one hs_pos]; exact hs2
      have haM : a ≤ M := by linarith [le_max_right ((1 + t₀) * Dseq 1) (2 * a)]
      calc Dseq (k + 1) ≤ (1 - 2 / s) * (M / s) + M / s ^ 2 :=
            (hrec k hk).trans (add_le_add (mul_le_mul_of_nonneg_left ih h1_nn)
              (div_le_div_of_nonneg_right haM (sq_nonneg s)))
        _ = M * (s - 1) / s ^ 2 := by field_simp [hs_pos.ne']; ring
        _ ≤ M / (s + 1) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs1_pos]; nlinarith [hM_pos]
    · obtain rfl : k = 1 := by
        by_contra hne; have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        dsimp [s] at hs2; linarith
      have h1_np : 1 - 2 / s ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hs_pos]; linarith
      have hdrop := mul_nonpos_of_nonpos_of_nonneg h1_np (hD 1 le_rfl)
      have hstep1 : Dseq 2 ≤ (1 - 2 / s) * Dseq 1 + a / s ^ 2 := by simpa [s] using hrec 1 le_rfl
      calc Dseq 2 ≤ a / s ^ 2 := by linarith
        _ ≤ (2 * a) / (s + 1) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs1_pos]; nlinarith [sq_nonneg (s - 1)]
        _ ≤ M / (s + 1) := div_le_div_of_nonneg_right (le_max_right _ _) hs1_pos.le

/-- **Counterexample to Lemma 9 at `t₀ = 0`**: `D 1 = 0`, `D 2 = 1`, `D t = 0` (`t ≥ 3`) with
`t₀ = 0` and `a = 1` satisfies all hypotheses of Lemma 9 yet `D 2 = 1 > 1 / 2`. -/
theorem exists_counterexample_lemma_technical_converge :
    ∃ (Dseq : ℕ → ℝ) (t₀ a : ℝ),
      (∀ t : ℕ, 1 ≤ t → 0 ≤ Dseq t) ∧ 0 ≤ t₀ ∧ 0 < a ∧
      (∀ t : ℕ, 1 ≤ t →
        Dseq (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * Dseq t + a / ((t : ℝ) + t₀) ^ 2) ∧
      ∃ t : ℕ, 1 ≤ t ∧ max ((1 + t₀) * Dseq 1) a / ((t : ℝ) + t₀) < Dseq t := by
  let Dseq : ℕ → ℝ := fun t ↦ if t = 2 then 1 else 0
  refine ⟨Dseq, 0, 1, fun t _ ↦ by dsimp [Dseq]; split_ifs <;> norm_num, le_rfl, one_pos, ?_, 2,
    by decide, by norm_num [Dseq]⟩
  intro t ht; rcases eq_or_lt_of_le ht with rfl | ht2
  · norm_num [Dseq]
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht2) with rfl | ht3
    · norm_num [Dseq]
    · simp only [Dseq, show t ≠ 2 by omega, show t + 1 ≠ 2 by omega, ↓reduceIte, mul_zero,
        zero_add, add_zero]; positivity

end TechnicalRecurrence

/-! ### 6. Standing-assumption-compliant counterexample to Lemma 8 when `1 < δ < r` -/

section CounterexampleLemma6

/-- Asymmetric 1D decision interval `[-100, 3]` in `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore] def ceDecisionSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | -100 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 3 }

/-- Definitional unfolding of `ceDecisionSet`. -/
theorem ceDecisionSet_def :
    ceDecisionSet = { x : EuclideanSpace ℝ (Fin 1) | -100 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 3 } := by rfl

/-- Membership characterization for `ceDecisionSet`. -/
@[simp, grind =]
theorem mem_ceDecisionSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ ceDecisionSet ↔ -100 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 3 := by rfl

/-- Pseudo-Huber scalar loss `u ↦ √((u - 100)^2 + 40000)` centered at `100`. -/
@[nolint defsWithUnderscore] noncomputable def ceScalarLoss (u : ℝ) : ℝ :=
  Real.sqrt ((u - 100) ^ 2 + 40000)

/-- Definitional unfolding of `ceScalarLoss`. -/
theorem ceScalarLoss_def (u : ℝ) : ceScalarLoss u = Real.sqrt ((u - 100) ^ 2 + 40000) := by rfl

/-- 1D smooth loss `ℓ(x, z) = √((x_0 - 100)^2 + 40000)` on `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore] noncomputable def ceLoss (x _z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ceScalarLoss (x.ofLp 0)

/-- Definitional unfolding of `ceLoss`. -/
theorem ceLoss_def (x z : EuclideanSpace ℝ (Fin 1)) : ceLoss x z = ceScalarLoss (x.ofLp 0) := by rfl

/-- Sensitivity-`(1 / 2700)` Dirac map `x ↦ dirac ((1 / 2700) • x)`. -/
@[nolint defsWithUnderscore] noncomputable def ceDist (x : EuclideanSpace ℝ (Fin 1)) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  Measure.dirac ((1 / 2700 : ℝ) • x)

/-- Definitional unfolding of `ceDist`. -/
theorem ceDist_def (x : EuclideanSpace ℝ (Fin 1)) :
    ceDist x = Measure.dirac ((1 / 2700 : ℝ) • x) := by rfl

/-- Basis vector `e₀ = EuclideanSpace.single (0 : Fin 1) 1` on `EuclideanSpace ℝ (Fin 1)`. -/
@[nolint defsWithUnderscore] noncomputable def ceUnit : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- Definitional unfolding of `ceUnit`. -/
theorem ceUnit_def : ceUnit = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

private lemma eucl1_norm (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Unit norm `‖ceUnit‖ = 1`. -/
theorem norm_ceUnit : ‖ceUnit‖ = 1 := by rw [eucl1_norm, ceUnit_def]; simp

private lemma eucl1_inner (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 := by simp [PiLp.inner_apply, mul_comm]

/-- `ceDecisionSet` satisfies `IsDecisionSet ceDecisionSet 3 100`. -/
theorem isDecisionSet_ceDecisionSet : IsDecisionSet ceDecisionSet 3 100 := by
  rw [isDecisionSet_iff]
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    PiLp.continuous_apply 2 _ 0
  refine ⟨(isClosed_le continuous_const hproj).inter (isClosed_le hproj continuous_const),
    fun x hx y hy a b ha hb hab ↦ ?_, by norm_num, by norm_num, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_ceDecisionSet_iff] at hx hy ⊢
    rw [show (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 by simp]
    constructor <;> nlinarith
  · rw [Metric.mem_closedBall, dist_zero_right, eucl1_norm, abs_le] at hx; constructor <;> linarith
  · rw [mem_ceDecisionSet_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, eucl1_norm, abs_le]; constructor <;> linarith

private lemma ceScalarLoss_sq_pos (u : ℝ) : 0 < (u - 100) ^ 2 + 40000 := by positivity

private lemma sqrt_40000 : Real.sqrt 40000 = 200 := by
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num

private lemma sqrt_90000 : Real.sqrt (300 ^ 2) = 300 := Real.sqrt_sq (by norm_num)

/-- Lower bound `200 ≤ ceScalarLoss u`. -/
theorem ceScalarLoss_ge_200 (u : ℝ) : 200 ≤ ceScalarLoss u := by
  rw [ceScalarLoss_def, ← sqrt_40000]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u - 100)])

/-- First derivative of `ceScalarLoss`. -/
theorem hasDerivAt_ceScalarLoss (u : ℝ) :
    HasDerivAt ceScalarLoss ((u - 100) / ceScalarLoss u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - 100) ^ 2 + 40000) (2 * (u - 100)) u := by
    simpa using (((hasDerivAt_id u).sub_const 100).pow 2).add_const 40000
  rw [funext ceScalarLoss_def]
  exact (h1.sqrt (ceScalarLoss_sq_pos u).ne').congr_deriv
    (by dsimp; rw [mul_div_mul_left _ _ (two_ne_zero' ℝ)])

private lemma hasDerivAt_ceScalarLoss_deriv (u : ℝ) :
    HasDerivAt (fun t ↦ (t - 100) / ceScalarLoss t) (40000 / (ceScalarLoss u) ^ 3) u := by
  have hs_pos : 0 < ceScalarLoss u := lt_of_lt_of_le (by norm_num) (ceScalarLoss_ge_200 u)
  refine (((hasDerivAt_id u).sub_const 100).div (hasDerivAt_ceScalarLoss u)
    hs_pos.ne').congr_deriv ?_
  have hsq : (ceScalarLoss u) ^ 2 = (u - 100) ^ 2 + 40000 := by
    rw [ceScalarLoss_def, Real.sq_sqrt (ceScalarLoss_sq_pos u).le]
  dsimp only [id]; field_simp [hs_pos.ne']; nlinarith [hsq]

private lemma hasDerivAt_ceScalarLoss_deriv2 (u : ℝ) :
    HasDerivAt (fun t ↦ 40000 / (ceScalarLoss t) ^ 3)
      (-120000 * (u - 100) / (ceScalarLoss u) ^ 5) u := by
  have hs_pos : 0 < ceScalarLoss u := lt_of_lt_of_le (by norm_num) (ceScalarLoss_ge_200 u)
  have hpow : HasDerivAt (fun t ↦ (ceScalarLoss t) ^ 3)
      (3 * (ceScalarLoss u) ^ 2 * ((u - 100) / ceScalarLoss u)) u := by
    convert (hasDerivAt_ceScalarLoss u).pow 3 using 1
  exact ((hasDerivAt_const u (40000 : ℝ)).div hpow (pow_ne_zero 3 hs_pos.ne')).congr_deriv
    (by field_simp [hs_pos.ne']; ring)

private lemma mvt_lip1D {f f' : ℝ → ℝ} {K : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ K) (u v : ℝ) : |f u - f v| ≤ K * |u - v| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ by simpa [Real.norm_eq_abs] using hb t)
    convex_univ (mem_univ v) (mem_univ u)

private lemma strongConvexOn_Icc_of_deriv2_ge {a b ξ : ℝ} {f f' f'' : ℝ → ℝ}
    (hd1 : ∀ t, HasDerivAt f (f' t) t) (hd2 : ∀ t, HasDerivAt f' (f'' t) t)
    (hge : ∀ u ∈ interior (Icc a b), ξ ≤ f'' u) : StrongConvexOn (Icc a b) ξ f := by
  rw [strongConvexOn_iff_monotoneOn_deriv_sub (convex_Icc a b) (fun u _ ↦ hd1 u)]
  have hd (u : ℝ) : HasDerivAt (fun x ↦ f' x - ξ * x) (f'' u - ξ * 1) u :=
    (hd2 u).sub ((hasDerivAt_id u).const_mul ξ)
  exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (Differentiable.continuous fun u ↦ (hd u).differentiableAt).continuousOn
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    fun u hu ↦ by rw [(hd u).deriv, mul_one, sub_nonneg]; exact hge u hu

/-- Gradient of a 1D scalar lift `y ↦ f (y.ofLp 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasGradientAt_scalar1D {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y.ofLp 0)) (f' (x.ofLp 0) • ceUnit) x := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ((hd (x.ofLp 0)).hasFDerivAt.comp x proj0.hasFDerivAt).congr_fderiv ?_
  ext v; simp [proj0, ceUnit_def, eucl1_inner, mul_comm]

/-- Criterion for `IsSmoothPerformativeRisk` of a 1D scalar performative risk. -/
theorem isSmoothPerformativeRisk_of_scalar1D
    {ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    {D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1))}
    {f f' f'' : ℝ → ℝ} {G H : ℝ} (hpr : ∀ x, performativeRisk ℓ D x = f (x.ofLp 0))
    (hc2 : ContDiff ℝ 2 f) (hd1 : ∀ u, HasDerivAt f (f' u) u)
    (hd2 : ∀ u, HasDerivAt f' (f'' u) u) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hlip1 : ∀ u v, |f' u - f' v| ≤ G * |u - v|)
    (hlip2 : ∀ u v, |f'' u - f'' v| ≤ H * |u - v|) : IsSmoothPerformativeRisk ℓ D G H := by
  rw [isSmoothPerformativeRisk_iff]
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hpr' : performativeRisk ℓ D = fun x ↦ f (x.ofLp 0) := funext hpr
  have hgrad (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (performativeRisk ℓ D) x = f' (x.ofLp 0) • ceUnit := by
    rw [hpr']; exact (hasGradientAt_scalar1D hd1 x).gradient
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (gradient (performativeRisk ℓ D)) x =
        f'' (x.ofLp 0) • ContinuousLinearMap.smulRight proj0 ceUnit := by
    apply HasFDerivAt.fderiv; rw [funext hgrad]
    refine (((hd2 (x.ofLp 0)).hasFDerivAt.comp x proj0.hasFDerivAt).smul_const ceUnit).congr_fderiv
      ?_
    ext v i; fin_cases i; simp [proj0, ceUnit_def, mul_comm]
  have hop : ‖ContinuousLinearMap.smulRight proj0 ceUnit‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_ceUnit, mul_one, Real.norm_eq_abs,
        show proj0 v = v.ofLp 0 from rfl, ← eucl1_norm v, one_mul]
  refine ⟨hpr' ▸ hc2.comp proj0.contDiff, hG, hH, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs, norm_ceUnit, mul_one,
      eucl1_norm (x - y)]
    exact hlip1 _ _
  · rw [hfderiv x, hfderiv y, ← sub_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hop (abs_nonneg _)).trans
      (by rw [mul_one, eucl1_norm]; exact hlip2 _ _)

/-- Integral over `uniformBallMeasure 0 1` of a continuous odd map on `ℝ¹` vanishes. -/
theorem integral_ball_odd_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 1) → F} (hg : Continuous g) (hodd : ∀ w, g (-w) = -g w) :
    ∫ w, g w ∂uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 = 0 := by
  let negE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := LinearIsometryEquiv.neg ℝ
  have hmap := integral_map (μ := uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1)
    negE.continuous.measurable.aemeasurable hg.aestronglyMeasurable
  rw [negE.map_uniformBallMeasure, map_zero] at hmap
  have hneg_eq : (∫ w, g w ∂uniformBallMeasure 0 1) = -(∫ w, g w ∂uniformBallMeasure 0 1) :=
    hmap.trans ((by simp_rw [show ∀ w, g (negE w) = -g w from hodd] :
      (∫ w, g (negE w) ∂uniformBallMeasure 0 1) = ∫ w, -g w ∂uniformBallMeasure 0 1).trans
      (integral_neg g))
  have h2 : (2 : ℝ) • ∫ w, g w ∂uniformBallMeasure 0 1 = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg_eq
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma withLp_fst_abs_le
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    |p.fst.ofLp 0| ≤ ‖p‖ := by
  rw [← eucl1_norm p.fst, ← Real.sqrt_sq (norm_nonneg p.fst), ← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.snd‖])

private lemma withLp_snd_abs_le
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    |p.snd.ofLp 0| ≤ ‖p‖ := by
  rw [← eucl1_norm p.snd, ← Real.sqrt_sq (norm_nonneg p.snd), ← Real.sqrt_sq (norm_nonneg p)]
  exact Real.sqrt_le_sqrt (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖p.fst‖])

private lemma withLp_norm_pair_le (a₁ b₁ a₂ b₂ : ℝ) :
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

private lemma ceScalarLoss_lip (u v : ℝ) : |ceScalarLoss u - ceScalarLoss v| ≤ 1 * |u - v| :=
  mvt_lip1D hasDerivAt_ceScalarLoss (fun t ↦ by
    have hs_pos : 0 < ceScalarLoss t := lt_of_lt_of_le (by norm_num) (ceScalarLoss_ge_200 t)
    rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos, ← Real.sqrt_sq_eq_abs, ceScalarLoss_def]
    exact Real.sqrt_le_sqrt (by linarith)) u v

/-- `(1 / 200)`-Lipschitz bound on the derivative of `ceScalarLoss`. -/
theorem ceScalarLoss_deriv_lip (u v : ℝ) :
    |(u - 100) / ceScalarLoss u - (v - 100) / ceScalarLoss v| ≤ (1 / 200 : ℝ) * |u - v| :=
  mvt_lip1D hasDerivAt_ceScalarLoss_deriv (fun t ↦ by
    have hs := ceScalarLoss_ge_200 t; have hs_pos : 0 < ceScalarLoss t := by linarith
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (pow_pos hs_pos 3) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hs 3]) u v

/-- `(3 / 40000)`-Lipschitz bound on the second derivative of `ceScalarLoss`. -/
theorem ceScalarLoss_deriv2_lip (u v : ℝ) :
    |40000 / (ceScalarLoss u) ^ 3 - 40000 / (ceScalarLoss v) ^ 3| ≤
      (3 / 40000 : ℝ) * |u - v| :=
  mvt_lip1D hasDerivAt_ceScalarLoss_deriv2 (fun t ↦ by
    have hs := ceScalarLoss_ge_200 t; have hs_pos : 0 < ceScalarLoss t := by linarith
    have habs : |t - 100| ≤ ceScalarLoss t := by
      rw [← Real.sqrt_sq_eq_abs, ceScalarLoss_def]; exact Real.sqrt_le_sqrt (by linarith)
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hs_pos 5), show |(-120000 : ℝ)| = 120000 by norm_num,
      div_le_div_iff₀ (pow_pos hs_pos 5) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 200) hs 4,
      show (ceScalarLoss t) ^ 5 = ceScalarLoss t * (ceScalarLoss t) ^ 4 by ring]) u v

private lemma strongConvexOn_ceScalarLoss_Icc :
    StrongConvexOn (Icc (-100 : ℝ) 160) (1 / 675 : ℝ) ceScalarLoss :=
  strongConvexOn_Icc_of_deriv2_ge hasDerivAt_ceScalarLoss hasDerivAt_ceScalarLoss_deriv
    fun u hu ↦ by
      rw [interior_Icc] at hu
      have hs_le : ceScalarLoss u ≤ 300 := by
        rw [ceScalarLoss_def, ← sqrt_90000]; exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
      have hs_pos : 0 < ceScalarLoss u := lt_of_lt_of_le (by norm_num) (ceScalarLoss_ge_200 u)
      rw [div_le_div_iff₀ (by norm_num) (pow_pos hs_pos 3)]
      nlinarith [pow_le_pow_left₀ hs_pos.le hs_le 3]

/-- `performativeRisk ceLoss ceDist x` equals `ceScalarLoss (x.ofLp 0)`. -/
theorem performativeRisk_ceLoss_eq (x : EuclideanSpace ℝ (Fin 1)) :
    performativeRisk ceLoss ceDist x = ceScalarLoss (x.ofLp 0) := by
  simp [performativeRisk_def, ceDist_def, ceLoss_def]

/-- Standing assumptions for `(ceDecisionSet, ceLoss, ceDist)` with explicit rational constants. -/
theorem standingAssumptions_ceLoss :
    StandingAssumptions ceDecisionSet ceLoss ceDist 1 (1 / 200) (1 / 675) (1 / 2700) := by
  rw [standingAssumptions_iff]
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)
  have hjl_eq : jointLoss ceLoss = fun p ↦ ceScalarLoss (π₁ p) := by
    funext p; rw [jointLoss_def, ceLoss_def]; rfl
  have hc2_scalar : ContDiff ℝ 2 ceScalarLoss :=
    (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
      fun u ↦ (ceScalarLoss_sq_pos u).ne'
  have hgrad_jl (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
      gradient (jointLoss ceLoss) p =
        WithLp.toLp 2 (((p.fst.ofLp 0 - 100) / ceScalarLoss (p.fst.ofLp 0)) • ceUnit,
          (0 : ℝ) • ceUnit) := by
    apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt_innerSL, hjl_eq]
    refine ((hasDerivAt_ceScalarLoss (π₁ p)).hasFDerivAt.comp p π₁.hasFDerivAt).congr_fderiv ?_
    ext q; simp [π₁, ceUnit_def, WithLp.prod_inner_apply, eucl1_inner, mul_comm]
  refine ⟨hjl_eq ▸ (hc2_scalar.of_le (by norm_num)).comp π₁.contDiff,
    ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩, ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩,
    ⟨by norm_num, fun z ↦ ?_⟩, ⟨by norm_num, fun x ↦ ?_, fun x _ x' _ ↦ ?_⟩⟩
  · rw [jointLoss_def, jointLoss_def, ceLoss_def, ceLoss_def]
    exact (ceScalarLoss_lip (p₁.fst.ofLp 0) (p₂.fst.ofLp 0)).trans
      (mul_le_mul_of_nonneg_left (withLp_fst_abs_le (p₁ - p₂)) zero_le_one)
  · rw [hgrad_jl p₁, hgrad_jl p₂]
    refine (withLp_norm_pair_le _ _ _ _).trans ?_
    rw [sub_self, abs_zero, add_zero]
    exact (ceScalarLoss_deriv_lip _ _).trans
      (mul_le_mul_of_nonneg_left (withLp_fst_abs_le (p₁ - p₂)) (by norm_num))
  · refine ⟨isDecisionSet_ceDecisionSet.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [mem_ceDecisionSet_iff] at hx hy
    simpa [ceLoss_def, smul_eq_mul, eucl1_norm (x - y)] using
      strongConvexOn_ceScalarLoss_Icc.2 ⟨hx.1, by linarith⟩ ⟨hy.1, by linarith⟩ ha hb hab
  · rw [ceDist_def]; exact isFiniteFirstMomentProb_dirac _
  · rw [ceDist_def, ceDist_def, wasserstein1_dirac_dirac, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]

/-- Mixture dominance of `(ceDecisionSet, ceLoss, ceDist)`. -/
theorem isMixtureDominant_ceLoss : IsMixtureDominant ceDecisionSet ceLoss ceDist := by
  rw [isMixtureDominant_iff_linear (fun x _ y _ ↦ standingAssumptions_ceLoss.integrable_loss x
    (standingAssumptions_ceLoss.prob_D y))]
  intro x _ v _ w _ s _ _; simp [ceDist_def, ceLoss_def]; linarith

/-- `C^2` smoothness of `(ceLoss, ceDist)` with `G = 1 / 200` and `H = 3 / 40000 > 0`. -/
theorem isSmoothPerformativeRisk_ceLoss :
    IsSmoothPerformativeRisk ceLoss ceDist (1 / 200) (3 / 40000) :=
  isSmoothPerformativeRisk_of_scalar1D performativeRisk_ceLoss_eq
    ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
      fun u ↦ (ceScalarLoss_sq_pos u).ne')
    hasDerivAt_ceScalarLoss hasDerivAt_ceScalarLoss_deriv (by norm_num) (by norm_num)
    ceScalarLoss_deriv_lip ceScalarLoss_deriv2_lip

/-- Uniform bound `|ceLoss x z| ≤ 300` on `ceDecisionSet`. -/
theorem isBoundedLossOn_ceLoss : IsBoundedLossOn ceDecisionSet ceLoss 300 := by
  refine ⟨by norm_num, fun x hx _ ↦ ?_⟩
  rw [mem_ceDecisionSet_iff] at hx
  rw [ceLoss_def, ceScalarLoss_def, abs_of_pos (Real.sqrt_pos.mpr (ceScalarLoss_sq_pos _)),
    ← sqrt_90000]
  exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])

/-- Exact performative optimum `performativeOpt ceDecisionSet ceLoss ceDist = 3 • ceUnit`. -/
theorem performativeOpt_ceLoss_eq :
    performativeOpt ceDecisionSet ceLoss ceDist = (3 : ℝ) • ceUnit := by
  symm
  refine eq_performativeOpt_of_isPerformativelyOptimal isDecisionSet_ceDecisionSet
    standingAssumptions_ceLoss isMixtureDominant_ceLoss (by norm_num)
    (isPerformativelyOptimal_iff.mpr ⟨?_, fun y hy ↦ ?_⟩)
  · rw [mem_ceDecisionSet_iff]; simp [ceUnit_def]; norm_num
  · rw [mem_ceDecisionSet_iff] at hy
    change performativeRisk ceLoss ceDist _ ≤ performativeRisk ceLoss ceDist y
    rw [performativeRisk_ceLoss_eq, performativeRisk_ceLoss_eq, ceScalarLoss_def, ceScalarLoss_def]
    exact Real.sqrt_le_sqrt (by simp [ceUnit_def]; nlinarith [hy.1, hy.2])

/-- Vanishing gradient of `smoothedRisk (5 / 2) ceLoss ceDist` at `100 • ceUnit`. -/
theorem gradient_smoothedRisk_ceLoss_at_100 :
    gradient (smoothedRisk (5 / 2) ceLoss ceDist) ((100 : ℝ) • ceUnit) = 0 := by
  set x₁₀₀ : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • ceUnit
  rw [gradient_smoothedRisk_eq_integral isSmoothPerformativeRisk_ceLoss]
  refine integral_ball_odd_eq_zero ((continuous_gradient_of_isSmoothPerformativeRisk
    isSmoothPerformativeRisk_ceLoss).comp (by fun_prop)) fun w ↦ ?_
  have hgrad (z : EuclideanSpace ℝ (Fin 1)) :
      gradient (performativeRisk ceLoss ceDist) z =
        ((z.ofLp 0 - 100) / ceScalarLoss (z.ofLp 0)) • ceUnit := by
    rw [funext performativeRisk_ceLoss_eq]
    exact (hasGradientAt_scalar1D hasDerivAt_ceScalarLoss z).gradient
  rw [hgrad, hgrad]
  have h1 : (x₁₀₀ + (5 / 2 : ℝ) • (-w)).ofLp 0 - 100 = -(5 / 2 * w.ofLp 0) := by
    simp [x₁₀₀, ceUnit_def]
  have h2 : (x₁₀₀ + (5 / 2 : ℝ) • w).ofLp 0 - 100 = 5 / 2 * w.ofLp 0 := by simp [x₁₀₀, ceUnit_def]
  rw [show ceScalarLoss ((x₁₀₀ + (5 / 2 : ℝ) • (-w)).ofLp 0) =
      ceScalarLoss ((x₁₀₀ + (5 / 2 : ℝ) • w).ofLp 0) by
    rw [ceScalarLoss_def, ceScalarLoss_def, h1, h2, neg_sq], h1, h2, neg_div, neg_smul]

/-- Strong convexity of `smoothedRisk (5 / 2) ceLoss ceDist` on `(1 - 5 / 2) • ceDecisionSet`. -/
theorem strongConvexOn_smoothedRisk_ceLoss :
    StrongConvexOn ((1 - (5 / 2 : ℝ)) • ceDecisionSet) (1 / 675 : ℝ)
      (smoothedRisk (5 / 2) ceLoss ceDist) := by
  have _ : IsProbabilityMeasure (uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  refine ⟨isDecisionSet_ceDecisionSet.convex_one_sub_smul (5 / 2), fun u hu v hv a b ha hb hab ↦ ?_⟩
  rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
  set u₁ : EuclideanSpace ℝ (Fin 1) := (1 - (5 / 2 : ℝ)) • u'
  set v₁ : EuclideanSpace ℝ (Fin 1) := (1 - (5 / 2 : ℝ)) • v'
  rw [mem_ceDecisionSet_iff] at hu' hv'
  rw [smoothedRisk_def, smoothedRisk_def, smoothedRisk_def,
    NonsmoothOptimization.ballSmoothedFun_def, NonsmoothOptimization.ballSmoothedFun_def,
    NonsmoothOptimization.ballSmoothedFun_def]
  have hint (z : EuclideanSpace ℝ (Fin 1)) : Integrable (fun w ↦
      performativeRisk ceLoss ceDist (z + (5 / 2 : ℝ) • w)) (uniformBallMeasure 0 1) :=
    integrable_ball_of_continuous' (isSmoothPerformativeRisk_ceLoss.contDiff.continuous.comp
      (by fun_prop))
  set C := a * b * ((1 / 675 : ℝ) / 2 * ‖u₁ - v₁‖ ^ 2)
  have hmono := integral_mono_ae (hint (a • u₁ + b • v₁))
    ((((hint u₁).const_mul a).add ((hint v₁).const_mul b)).sub (integrable_const C)) ?_
  · rw [integral_sub' (((hint u₁).const_mul a).add ((hint v₁).const_mul b)) (integrable_const C),
      integral_add' ((hint u₁).const_mul a) ((hint v₁).const_mul b),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
    simpa only [smul_eq_mul, C, u₁, v₁] using hmono
  · filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1]
      with w hw
    rw [Metric.mem_closedBall, dist_zero_right, eucl1_norm, abs_le] at hw
    have hu_mem : (u₁ + (5 / 2 : ℝ) • w).ofLp 0 ∈ Icc (-100 : ℝ) 160 := by
      simp [u₁]; constructor <;> nlinarith [hu'.1, hu'.2, hw.1, hw.2]
    have hv_mem : (v₁ + (5 / 2 : ℝ) • w).ofLp 0 ∈ Icc (-100 : ℝ) 160 := by
      simp [v₁]; constructor <;> nlinarith [hv'.1, hv'.2, hw.1, hw.2]
    have hpt := strongConvexOn_ceScalarLoss_Icc.2 hu_mem hv_mem ha hb hab
    simp only [Pi.sub_apply, Pi.add_apply, performativeRisk_ceLoss_eq, smul_eq_mul] at hpt ⊢
    rw [show (a • u₁ + b • v₁ + (5 / 2 : ℝ) • w).ofLp 0 =
      a * (u₁ + (5 / 2 : ℝ) • w).ofLp 0 + b * (v₁ + (5 / 2 : ℝ) • w).ofLp 0 by
        simp; linear_combination -(5 / 2 : ℝ) * w.ofLp 0 * hab]
    rwa [Real.norm_eq_abs, show |(u₁ + (5 / 2 : ℝ) • w).ofLp 0 -
      (v₁ + (5 / 2 : ℝ) • w).ofLp 0| = ‖u₁ - v₁‖ by rw [eucl1_norm]; congr 1; simp] at hpt

/-- Exact perturbed optimum `perturbedOpt ceDecisionSet (5 / 2) ceLoss ceDist = 100 • ceUnit`. -/
theorem perturbedOpt_ceLoss_eq :
    perturbedOpt ceDecisionSet (5 / 2) ceLoss ceDist = (100 : ℝ) • ceUnit := by
  set x₁₀₀ : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • ceUnit
  set S := (1 - (5 / 2 : ℝ)) • ceDecisionSet
  have hx₁₀₀_mem : x₁₀₀ ∈ S := ⟨(-200 / 3 : ℝ) • ceUnit,
    by rw [mem_ceDecisionSet_iff]; simp [ceUnit_def]; norm_num,
    by ext i; fin_cases i; simp [x₁₀₀, ceUnit_def]; norm_num⟩
  have hmin_x₁₀₀ := Performative.isMinOn_of_isFirstOrderOptimalOn (by norm_num)
    strongConvexOn_smoothedRisk_ceLoss (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (differentiable_smoothedRisk isSmoothPerformativeRisk_ceLoss (5 / 2) x₁₀₀).hasGradientAt)
    ⟨hx₁₀₀_mem, fun y _ ↦ by rw [gradient_smoothedRisk_ceLoss_at_100, inner_zero_left]⟩
  have hex : ∃ x, x ∈ S ∧ IsMinOn (smoothedRisk (5 / 2) ceLoss ceDist) S x :=
    ⟨x₁₀₀, hx₁₀₀_mem, hmin_x₁₀₀⟩
  rw [perturbedOpt_def, dite_eq_left hex]
  exact Performative.eq_of_isMinOn_of_strongConvexOn (by norm_num)
    strongConvexOn_smoothedRisk_ceLoss hex.choose_spec.1 hx₁₀₀_mem hex.choose_spec.2 hmin_x₁₀₀

/-- **Standing-assumption-compliant counterexample to Lemma 8** when `1 < δ < min r (α / H)`. -/
theorem exists_counterexample_lemma_distance_between_opt :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (D : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)))
      (r R L β ξ γ G H ℓStar δ : ℝ),
      IsDecisionSet X r R ∧ StandingAssumptions X ℓ D L β ξ γ ∧
      IsMixtureDominant X ℓ D ∧ IsSmoothPerformativeRisk ℓ D G H ∧
      IsBoundedLossOn X ℓ ℓStar ∧ 0 < ξ - 2 * γ * β ∧ 0 < H ∧ 0 < δ ∧
      δ < min r ((ξ - 2 * γ * β) / H) ∧
      δ * ((1 + G / (ξ - 2 * γ * β)) * ‖performativeOpt X ℓ D‖ + G / (ξ - 2 * γ * β)) <
        ‖performativeOpt X ℓ D - perturbedOpt X δ ℓ D‖ := by
  refine ⟨ceDecisionSet, ceLoss, ceDist, 3, 100, 1, 1 / 200, 1 / 675, 1 / 2700,
    1 / 200, 3 / 40000, 300, 5 / 2, isDecisionSet_ceDecisionSet, standingAssumptions_ceLoss,
    isMixtureDominant_ceLoss, isSmoothPerformativeRisk_ceLoss, isBoundedLossOn_ceLoss,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [performativeOpt_ceLoss_eq, perturbedOpt_ceLoss_eq, ← sub_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_ceUnit]; norm_num

/-! ### 7. Oscillatory counterexample model for Lemma 2 and Corollary 1 -/

/-- Unit interval decision set `[-1, 1] ⊆ ℝ¹` (`r = 1, R = 1`). -/
@[nolint defsWithUnderscore] def oscDecisionSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  { x | -1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 }

/-- Membership characterization of `oscDecisionSet`. -/
@[simp, grind =]
theorem mem_oscDecisionSet_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ oscDecisionSet ↔ -1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 1 := by rfl

/-- Coupled smooth loss `(ceScalarLoss (x_0 + 100) - 200) + (1 / 20000000000000) *
sin (100000 * x_0) * sin (20000000000000 * z_0)` on `ℝ¹ × ℝ¹`. -/
@[nolint defsWithUnderscore] noncomputable def oscLoss (x z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (ceScalarLoss (x.ofLp 0 + 100) - 200) +
    (1 / 20000000000000 : ℝ) * Real.sin (100000 * x.ofLp 0) * Real.sin (20000000000000 * z.ofLp 0)

/-- Definitional unfolding of `oscLoss`. -/
theorem oscLoss_def (x z : EuclideanSpace ℝ (Fin 1)) :
    oscLoss x z = (ceScalarLoss (x.ofLp 0 + 100) - 200) + (1 / 20000000000000 : ℝ) *
      Real.sin (100000 * x.ofLp 0) * Real.sin (20000000000000 * z.ofLp 0) := by rfl

/-- Constant Dirac family `oscDist z₀ _ = Measure.dirac z₀` on `ℝ¹`. -/
@[nolint defsWithUnderscore] noncomputable def oscDist (z₀ : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac z₀

/-- Definitional unfolding of `oscDist`. -/
@[simp, grind =]
theorem oscDist_apply (z₀ x : EuclideanSpace ℝ (Fin 1)) :
    oscDist z₀ x = Measure.dirac z₀ := by rfl

/-- `oscDecisionSet` satisfies `IsDecisionSet oscDecisionSet 1 1`. -/
theorem isDecisionSet_oscDecisionSet : IsDecisionSet oscDecisionSet 1 1 := by
  rw [isDecisionSet_iff]
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    PiLp.continuous_apply 2 _ 0
  refine ⟨(isClosed_le continuous_const hproj).inter (isClosed_le hproj continuous_const),
    fun x hx y hy a b ha hb hab ↦ ?_, by norm_num, by norm_num, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_oscDecisionSet_iff] at hx hy ⊢
    rw [show (a • x + b • y).ofLp 0 = a * x.ofLp 0 + b * y.ofLp 0 by simp]
    constructor <;> nlinarith
  · rw [Metric.mem_closedBall, dist_zero_right, eucl1_norm, abs_le] at hx; exact hx
  · rwa [Metric.mem_closedBall, dist_zero_right, eucl1_norm, abs_le]

/-- Derivative of `u ↦ Real.sin (a * u)`. -/
theorem hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun u ↦ Real.sin (a * u)) (a * Real.cos (a * t)) t :=
  ((Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)

/-- Derivative of `u ↦ Real.cos (a * u)`. -/
theorem hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun u ↦ Real.cos (a * u)) (-a * Real.sin (a * t)) t :=
  ((Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)).congr_deriv (by ring)

/-- `a`-Lipschitz bound for `u ↦ Real.sin (a * u)` when `0 ≤ a`. -/
theorem abs_sin_mul_sub_le {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    |Real.sin (a * u) - Real.sin (a * v)| ≤ a * |u - v| :=
  mvt_lip1D (hasDerivAt_sin_mul a) (fun t ↦ by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_of_le_one_right ha (Real.abs_cos_le_one _)) u v

/-- `a`-Lipschitz bound for `u ↦ Real.cos (a * u)` when `0 ≤ a`. -/
theorem abs_cos_mul_sub_le {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    |Real.cos (a * u) - Real.cos (a * v)| ≤ a * |u - v| :=
  mvt_lip1D (hasDerivAt_cos_mul a) (fun t ↦ by
    rw [abs_mul, abs_neg, abs_of_nonneg ha]
    exact mul_le_of_le_one_right ha (Real.abs_sin_le_one _)) u v

private lemma abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ : ℝ} (ha : |a₂| ≤ 1) (hb : |b₁| ≤ 1) :
    |a₁ * b₁ - a₂ * b₂| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  calc |a₁ * b₁ - a₂ * b₂| = |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| := by ring_nf
    _ ≤ |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ ≤ |a₁ - a₂| + |b₁ - b₂| := by
        rw [abs_mul, abs_mul]
        nlinarith [mul_le_of_le_one_right (abs_nonneg (a₁ - a₂)) hb,
          mul_le_of_le_one_left (abs_nonneg (b₁ - b₂)) ha]

/-- First derivative of `t ↦ ceScalarLoss (t + 100) - 200`. -/
theorem hasDerivAt_ceShift (u : ℝ) :
    HasDerivAt (fun t ↦ ceScalarLoss (t + 100) - 200) (u / ceScalarLoss (u + 100)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + 100 - 100) ^ 2 + 40000) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const 40000
  have h2 := (h1.sqrt (ceScalarLoss_sq_pos (u + 100)).ne').sub_const 200
  exact (h2.congr_of_eventuallyEq (.of_forall fun t ↦ by simp [ceScalarLoss_def])).congr_deriv
    (by rw [ceScalarLoss_def, mul_div_mul_left _ _ (two_ne_zero' ℝ)])
/-- Second derivative of `t ↦ ceScalarLoss (t + 100) - 200`. -/
theorem hasDerivAt_ceShift_deriv (u : ℝ) :
    HasDerivAt (fun t ↦ t / ceScalarLoss (t + 100)) (40000 / (ceScalarLoss (u + 100)) ^ 3) u := by
  have hs_pos : 0 < ceScalarLoss (u + 100) := lt_of_lt_of_le (by norm_num) (ceScalarLoss_ge_200 _)
  have hd : HasDerivAt (fun t ↦ ceScalarLoss (t + 100)) (u / ceScalarLoss (u + 100)) u := by
    simpa using (hasDerivAt_ceShift u).add_const 200
  refine ((hasDerivAt_id u).div hd hs_pos.ne').congr_deriv ?_
  have hsq : (ceScalarLoss (u + 100)) ^ 2 = u ^ 2 + 40000 := by
    simpa [ceScalarLoss_def] using Real.sq_sqrt (ceScalarLoss_sq_pos (u + 100)).le
  dsimp only [id]; field_simp [hs_pos.ne']; nlinarith [hsq]

/-- Standing assumptions for `(oscDecisionSet, oscLoss, oscDist z₀)` for any `z₀` and `0 < γ`. -/
theorem standingAssumptions_oscLoss (z₀ : EuclideanSpace ℝ (Fin 1)) {γ : ℝ} (hγ : 0 < γ) :
    StandingAssumptions oscDecisionSet oscLoss (oscDist z₀) 3 30000000000000 (1 / 1100) γ := by
  rw [standingAssumptions_iff]
  let π₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)
  let π₂ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj 0).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap)
  have hc_ce : ContDiff ℝ 1 ceScalarLoss :=
    ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
      fun u ↦ (ceScalarLoss_sq_pos u).ne')
  have hjl_eq : jointLoss oscLoss = fun p ↦ (ceScalarLoss (π₁ p + 100) - 200) +
      (1 / 20000000000000 : ℝ) * Real.sin (100000 * π₁ p) * Real.sin (20000000000000 * π₂ p) := by
    funext p; rw [jointLoss_def, oscLoss_def]; rfl
  have hc1_jl : ContDiff ℝ 1 (jointLoss oscLoss) := by
    rw [hjl_eq]
    exact ((hc_ce.comp (π₁.contDiff.add contDiff_const)).sub contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul π₁.contDiff))).mul
        (Real.contDiff_sin.comp (contDiff_const.mul π₂.contDiff)))
  let g₁ : ℝ → ℝ → ℝ := fun u w ↦ u / ceScalarLoss (u + 100) +
    (1 / 200000000 : ℝ) * Real.cos (100000 * u) * Real.sin (20000000000000 * w)
  let g₂ : ℝ → ℝ → ℝ := fun u w ↦ Real.sin (100000 * u) * Real.cos (20000000000000 * w)
  have hgrad_jl (p : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
      gradient (jointLoss oscLoss) p =
        WithLp.toLp 2 (g₁ (π₁ p) (π₂ p) • ceUnit, g₂ (π₁ p) (π₂ p) • ceUnit) := by
    apply HasGradientAt.gradient; rw [hasGradientAt_iff_hasFDerivAt_innerSL, hjl_eq]
    have hf1 := (hasDerivAt_ceShift (π₁ p)).hasFDerivAt.comp p π₁.hasFDerivAt
    have hf2 := (hasDerivAt_sin_mul 100000 (π₁ p)).hasFDerivAt.comp p π₁.hasFDerivAt
    have hf3 := (hasDerivAt_sin_mul 20000000000000 (π₂ p)).hasFDerivAt.comp p π₂.hasFDerivAt
    refine (hf1.add ((hf2.const_mul (1 / 20000000000000 : ℝ)).mul hf3)).congr_fderiv ?_
    ext q; simp [π₁, π₂, g₁, g₂, ceUnit_def, WithLp.prod_inner_apply, eucl1_inner]; ring
  refine ⟨hc1_jl, ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩, ⟨by norm_num, fun p₁ p₂ ↦ ?_⟩,
    ⟨by norm_num, fun z ↦ ?_⟩, ⟨hγ, fun x ↦ isFiniteFirstMomentProb_dirac _, fun x _ x' _ ↦ ?_⟩⟩
  · set u₁ := π₁ p₁; set w₁ := π₂ p₁; set u₂ := π₁ p₂; set w₂ := π₂ p₂
    have hdu : |u₁ - u₂| ≤ ‖p₁ - p₂‖ := withLp_fst_abs_le (p₁ - p₂)
    have hdw : |w₁ - w₂| ≤ ‖p₁ - p₂‖ := withLp_snd_abs_le (p₁ - p₂)
    have h1 : |ceScalarLoss (u₁ + 100) - ceScalarLoss (u₂ + 100)| ≤ |u₁ - u₂| := by
      simpa using ceScalarLoss_lip (u₁ + 100) (u₂ + 100)
    have hcross := (abs_mul_sub_mul_le (Real.abs_sin_le_one (100000 * u₂))
      (Real.abs_sin_le_one (20000000000000 * w₁))).trans (add_le_add
        (abs_sin_mul_sub_le (by norm_num) u₁ u₂) (abs_sin_mul_sub_le (by norm_num) w₁ w₂))
    rw [hjl_eq]; dsimp only
    rw [show ((ceScalarLoss (u₁ + 100) - 200) + (1 / 20000000000000 : ℝ) *
        Real.sin (100000 * u₁) * Real.sin (20000000000000 * w₁)) -
        ((ceScalarLoss (u₂ + 100) - 200) + (1 / 20000000000000 : ℝ) *
        Real.sin (100000 * u₂) * Real.sin (20000000000000 * w₂)) =
        (ceScalarLoss (u₁ + 100) - ceScalarLoss (u₂ + 100)) + (1 / 20000000000000 : ℝ) *
        (Real.sin (100000 * u₁) * Real.sin (20000000000000 * w₁) -
        Real.sin (100000 * u₂) * Real.sin (20000000000000 * w₂)) by ring]
    have habs := abs_add_le (ceScalarLoss (u₁ + 100) - ceScalarLoss (u₂ + 100))
      ((1 / 20000000000000 : ℝ) * (Real.sin (100000 * u₁) * Real.sin (20000000000000 * w₁) -
        Real.sin (100000 * u₂) * Real.sin (20000000000000 * w₂)))
    rw [abs_mul, show |(1 / 20000000000000 : ℝ)| = 1 / 20000000000000 by norm_num] at habs
    linarith [norm_nonneg (p₁ - p₂)]
  · rw [hgrad_jl p₁, hgrad_jl p₂]
    set u₁ := π₁ p₁; set w₁ := π₂ p₁; set u₂ := π₁ p₂; set w₂ := π₂ p₂
    have hdu : |u₁ - u₂| ≤ ‖p₁ - p₂‖ := withLp_fst_abs_le (p₁ - p₂)
    have hdw : |w₁ - w₂| ≤ ‖p₁ - p₂‖ := withLp_snd_abs_le (p₁ - p₂)
    have hce_d : |u₁ / ceScalarLoss (u₁ + 100) - u₂ / ceScalarLoss (u₂ + 100)| ≤
        (1 / 200 : ℝ) * |u₁ - u₂| := by simpa using ceScalarLoss_deriv_lip (u₁ + 100) (u₂ + 100)
    have hp1 := (abs_mul_sub_mul_le (Real.abs_cos_le_one (100000 * u₂))
      (Real.abs_sin_le_one (20000000000000 * w₁))).trans (add_le_add
        (abs_cos_mul_sub_le (by norm_num) u₁ u₂) (abs_sin_mul_sub_le (by norm_num) w₁ w₂))
    have hp2 : |g₂ u₁ w₁ - g₂ u₂ w₂| ≤ 100000 * |u₁ - u₂| + 20000000000000 * |w₁ - w₂| :=
      (abs_mul_sub_mul_le (Real.abs_sin_le_one (100000 * u₂))
        (Real.abs_cos_le_one (20000000000000 * w₁))).trans (add_le_add
          (abs_sin_mul_sub_le (by norm_num) u₁ u₂) (abs_cos_mul_sub_le (by norm_num) w₁ w₂))
    have hg1 : |g₁ u₁ w₁ - g₁ u₂ w₂| ≤ 100001 * ‖p₁ - p₂‖ := by
      have hsp : g₁ u₁ w₁ - g₁ u₂ w₂ = (u₁ / ceScalarLoss (u₁ + 100) -
          u₂ / ceScalarLoss (u₂ + 100)) + (1 / 200000000 : ℝ) *
          (Real.cos (100000 * u₁) * Real.sin (20000000000000 * w₁) -
            Real.cos (100000 * u₂) * Real.sin (20000000000000 * w₂)) := by dsimp [g₁]; ring
      rw [hsp]
      have ha := abs_add_le (u₁ / ceScalarLoss (u₁ + 100) - u₂ / ceScalarLoss (u₂ + 100))
        ((1 / 200000000 : ℝ) * (Real.cos (100000 * u₁) * Real.sin (20000000000000 * w₁) -
          Real.cos (100000 * u₂) * Real.sin (20000000000000 * w₂)))
      rw [abs_mul, show |(1 / 200000000 : ℝ)| = 1 / 200000000 by norm_num] at ha
      linarith [norm_nonneg (p₁ - p₂)]
    exact (withLp_norm_pair_le _ _ _ _).trans (by linarith [norm_nonneg (p₁ - p₂)])
  · refine ⟨isDecisionSet_oscDecisionSet.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    rw [mem_oscDecisionSet_iff] at hx hy
    set c := Real.sin (20000000000000 * z.ofLp 0)
    have hc_abs : |c| ≤ 1 := Real.abs_sin_le_one (20000000000000 * z.ofLp 0)
    have hd1 (u : ℝ) : HasDerivAt (fun t ↦ (ceScalarLoss (t + 100) - 200) +
        (1 / 20000000000000 : ℝ) * Real.sin (100000 * t) * c)
        (u / ceScalarLoss (u + 100) + (1 / 200000000 : ℝ) * Real.cos (100000 * u) * c) u :=
      ((hasDerivAt_ceShift u).add (((hasDerivAt_sin_mul 100000 u).const_mul
        (1 / 20000000000000 : ℝ)).mul_const c)).congr_deriv (by ring)
    have hd2 (u : ℝ) : HasDerivAt (fun t ↦ t / ceScalarLoss (t + 100) +
        (1 / 200000000 : ℝ) * Real.cos (100000 * t) * c)
        (40000 / (ceScalarLoss (u + 100)) ^ 3 -
          (1 / 2000 : ℝ) * Real.sin (100000 * u) * c) u :=
      ((hasDerivAt_ceShift_deriv u).add (((hasDerivAt_cos_mul 100000 u).const_mul
        (1 / 200000000 : ℝ)).mul_const c)).congr_deriv (by ring)
    have hsc := strongConvexOn_Icc_of_deriv2_ge (a := -1) (b := 1) (ξ := 1 / 1100) hd1 hd2
      (fun u hu ↦ by
        rw [interior_Icc] at hu
        have hs_le : ceScalarLoss (u + 100) ≤ 300 := by
          rw [ceScalarLoss_def, ← sqrt_90000]; exact Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])
        have hs_pos : 0 < ceScalarLoss (u + 100) :=
          lt_of_lt_of_le (by norm_num) (ceScalarLoss_ge_200 _)
        have h1 : (1 / 675 : ℝ) ≤ 40000 / (ceScalarLoss (u + 100)) ^ 3 := by
          rw [div_le_div_iff₀ (by norm_num) (pow_pos hs_pos 3)]
          nlinarith [pow_le_pow_left₀ hs_pos.le hs_le 3]
        have h2 : |(1 / 2000 : ℝ) * Real.sin (100000 * u) * c| ≤ 1 / 2000 := by
          rw [abs_mul, abs_mul, show |(1 / 2000 : ℝ)| = 1 / 2000 by norm_num]
          nlinarith [mul_le_mul (Real.abs_sin_le_one (100000 * u)) hc_abs
            (abs_nonneg c) zero_le_one]
        linarith [(abs_le.mp h2).2])
    have hpt := hsc.2 hx hy ha hb hab
    simpa [oscLoss_def, c, smul_eq_mul, eucl1_norm (x - y)] using hpt
  · rw [oscDist_apply, oscDist_apply, wasserstein1_dirac_dirac, dist_self]
    exact mul_nonneg hγ.le (norm_nonneg _)

/-- Mixture dominance of `(oscDecisionSet, oscLoss, oscDist z₀)`. -/
theorem isMixtureDominant_oscLoss (z₀ : EuclideanSpace ℝ (Fin 1)) :
    IsMixtureDominant oscDecisionSet oscLoss (oscDist z₀) := by
  have hst := standingAssumptions_oscLoss z₀ one_pos
  rw [isMixtureDominant_iff_linear (fun x _ y _ ↦ hst.integrable_loss x (hst.prob_D y))]
  intro x _ v _ w _ s _ _; simp [oscLoss_def]; linarith

/-- `performativeRisk oscLoss (oscDist z₀) x = oscLoss x z₀`. -/
@[simp, grind =]
theorem performativeRisk_oscLoss_eq (z₀ x : EuclideanSpace ℝ (Fin 1)) :
    performativeRisk oscLoss (oscDist z₀) x = oscLoss x z₀ := by simp [performativeRisk_def]

/-- `C^2` smoothness of `(oscLoss, oscDist 0)` with `G = 1 / 200` and `H = 3 / 40000`. -/
theorem isSmoothPerformativeRisk_oscLoss_zero :
    IsSmoothPerformativeRisk oscLoss (oscDist 0) (1 / 200) (3 / 40000) := by
  have hc2 : ContDiff ℝ 2 ceScalarLoss :=
    ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
      fun u ↦ (ceScalarLoss_sq_pos u).ne')
  exact isSmoothPerformativeRisk_of_scalar1D
    (fun x ↦ by simp [performativeRisk_oscLoss_eq, oscLoss_def])
    ((hc2.comp (contDiff_id.add contDiff_const)).sub contDiff_const)
    hasDerivAt_ceShift hasDerivAt_ceShift_deriv (by norm_num) (by norm_num)
    (fun u v ↦ by simpa using ceScalarLoss_deriv_lip (u + 100) (v + 100))
    (fun u v ↦ by simpa using ceScalarLoss_deriv2_lip (u + 100) (v + 100))

/-- Uniform bound `|oscLoss x z| ≤ 1` on `oscDecisionSet`. -/
theorem isBoundedLossOn_oscLoss : IsBoundedLossOn oscDecisionSet oscLoss 1 := by
  refine ⟨zero_le_one, fun x hx z ↦ ?_⟩
  rw [mem_oscDecisionSet_iff] at hx
  have hge := ceScalarLoss_ge_200 (x.ofLp 0 + 100)
  have hle : ceScalarLoss (x.ofLp 0 + 100) ≤ 401 / 2 := by
    rw [ceScalarLoss_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 401 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
  have hc : |(1 / 20000000000000 : ℝ) * Real.sin (100000 * x.ofLp 0) *
      Real.sin (20000000000000 * z.ofLp 0)| ≤ 1 / 20000000000000 := by
    rw [abs_mul, abs_mul, show |(1 / 20000000000000 : ℝ)| = 1 / 20000000000000 by norm_num]
    nlinarith [mul_le_mul (Real.abs_sin_le_one (100000 * x.ofLp 0))
      (Real.abs_sin_le_one (20000000000000 * z.ofLp 0)) (abs_nonneg _) zero_le_one]
  rw [oscLoss_def, abs_le]; constructor <;> linarith [(abs_le.mp hc).1, (abs_le.mp hc).2]

/-- Exact performative optimum `performativeOpt oscDecisionSet oscLoss (oscDist 0) = 0`. -/
theorem performativeOpt_oscLoss_zero :
    performativeOpt oscDecisionSet oscLoss (oscDist 0) = 0 := by
  symm
  refine eq_performativeOpt_of_isPerformativelyOptimal isDecisionSet_oscDecisionSet
    (standingAssumptions_oscLoss 0 (γ := 1 / 10 ^ 20) (by norm_num))
    (isMixtureDominant_oscLoss 0) (by norm_num)
    (isPerformativelyOptimal_iff.mpr ⟨by simp [mem_oscDecisionSet_iff], fun y _ ↦ ?_⟩)
  change performativeRisk oscLoss (oscDist 0) 0 ≤ performativeRisk oscLoss (oscDist 0) y
  simp only [performativeRisk_oscLoss_eq, oscLoss_def, PiLp.zero_apply, zero_add, mul_zero,
    Real.sin_zero]
  have h200 : ceScalarLoss 100 = 200 := by rw [ceScalarLoss_def]; simpa using sqrt_40000
  linarith [ceScalarLoss_ge_200 (y.ofLp 0 + 100)]

end CounterexampleLemma6

end Papers.arxiv_2204_08281
