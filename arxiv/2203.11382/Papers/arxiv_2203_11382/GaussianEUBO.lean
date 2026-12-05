module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyuan Jerry Lin, Raul Astudillo, Peter I.
   Frazier, Eytan Bakshy, "Preference Exploration for Efficient Bayesian Optimization with
   Multiple Outcomes", arXiv:2203.11382 (v1), https://arxiv.org/abs/2203.11382. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11382.Defs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Closed-Form Gaussian EUBO and Posterior Continuity

This module establishes the closed-form analytic formula for Expected Utility of the Best Option
`EUBO_0(y₁, y₂)` under a Gaussian posterior and the joint and marginal continuity properties
required for existence of optimal preference exploration queries (`arXiv:2203.11382v1`):
- closed-form evaluation `analyticEUBO_of_pos` for positive difference standard deviation `σ > 0`
  and deterministic reduction `analyticEUBO_zero` at `σ = 0`,
- joint continuity `continuousOn_analyticEUBO` of `analyticEUBO` on `ℝ × ℝ × [0, ∞)` (including
  across the boundary `σ = 0`),
- exact Gaussian process identity `eubo_zero_eq_analyticEUBO` expressing `eubo P g 0 y₁ y₂` via
  `analyticEUBO` evaluated at the posterior mean and difference standard deviation,
- joint continuity `continuous_eubo_zero_of_isGaussianProcess` of `(y₁, y₂) ↦ eubo P g 0 y₁ y₂`
  and continuity `continuous_condExpectedUtility_of_isGaussianProcess` of posterior conditional
  expected utility `y ↦ condExpectedUtility P g lam y₁ y₂ b y`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_11382.analyticEUBO_of_pos`: closed-form Gaussian `EUBO_0` for `σ > 0`.
- `Papers.arxiv_2203_11382.analyticEUBO_of_nonpos`: deterministic reduction of `analyticEUBO`
  for `σ ≤ 0`.
- `Papers.arxiv_2203_11382.analyticEUBO_zero`: evaluation of `analyticEUBO` at `σ = 0`.
- `Papers.arxiv_2203_11382.continuousOn_analyticEUBO`: joint continuity of `analyticEUBO` on
  `{p : ℝ × ℝ × ℝ | 0 ≤ p.2.2}`.
- `Papers.arxiv_2203_11382.cov_sub_diag_nonneg`: nonnegativity of the difference variance
  `cov[g y₁, g y₁; P] + cov[g y₂, g y₂; P] - 2 * cov[g y₁, g y₂; P]`.
- `Papers.arxiv_2203_11382.eubo_zero_eq_analyticEUBO`: equality of `eubo P g 0 y₁ y₂` and
  `analyticEUBO` for a Gaussian process `g`.
- `Papers.arxiv_2203_11382.continuous_eubo_zero_of_isGaussianProcess`: joint continuity of
  `(y₁, y₂) ↦ eubo P g 0 y₁ y₂` when the GP mean and covariance are continuous.
- `Papers.arxiv_2203_11382.continuous_condExpectedUtility_of_isGaussianProcess`: continuity of
  `y ↦ condExpectedUtility P g lam y₁ y₂ b y` when the GP mean and covariance are continuous.

## Source correspondence

- `sm.tex` Section 2.1 (, Proof of Theorem 1, line 96): joint continuity of
  `\Delta \Phi(\Delta / \sigma) + \sigma \varphi(\Delta / \sigma)` at `\sigma = 0` and continuity
  of `\mathrm{EUBO}_0(y_1, y_2)` when `\mu_m^g` and `K_m^g` are continuous.
- `sm.tex` Section 2.2.1 (, `\eqref{eq:EUBO-analytic}`): closed-form
  expression of `\mathrm{EUBO}_0(y_1, y_2)` under a Gaussian posterior.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_11382

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

section AnalyticEUBO

/-- Closed-form expression for `analyticEUBO μ₁ μ₂ σ` when `σ > 0` (`sm.tex`,
`\eqref{eq:EUBO-analytic}`):
`analyticEUBO μ₁ μ₂ σ = (μ₁ - μ₂) * Φ((μ₁ - μ₂) / σ) + σ * φ((μ₁ - μ₂) / σ) + μ₂`. -/
theorem analyticEUBO_of_pos (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    analyticEUBO μ₁ μ₂ σ =
      (μ₁ - μ₂) * cdf (gaussianReal 0 1) ((μ₁ - μ₂) / σ) +
        σ * gaussianPDFReal 0 1 ((μ₁ - μ₂) / σ) + μ₂ := by
  have harg : (0 - -(μ₁ - μ₂)) / σ = (μ₁ - μ₂) / σ := by ring
  rw [analyticEUBO_def, expectedImprovement_of_pos hσ, standardizedImprovement_def, harg]
  ring

/-- When `σ ≤ 0`, `analyticEUBO μ₁ μ₂ σ` reduces to `max μ₁ μ₂`. -/
theorem analyticEUBO_of_nonpos (μ₁ μ₂ : ℝ) {σ : ℝ} (hσ : σ ≤ 0) :
    analyticEUBO μ₁ μ₂ σ = max μ₁ μ₂ := by
  rw [analyticEUBO_def, expectedImprovement_of_nonpos hσ]
  have h1 : 0 - -(μ₁ - μ₂) = μ₁ - μ₂ := by ring
  rw [h1]
  rcases le_total μ₁ μ₂ with h | h
  · rw [max_eq_right h, max_eq_right (by linarith), add_zero]
  · rw [max_eq_left h, max_eq_left (by linarith)]
    ring

/-- At zero difference standard deviation `σ = 0`, `analyticEUBO μ₁ μ₂ 0 = max μ₁ μ₂`. -/
@[simp]
theorem analyticEUBO_zero (μ₁ μ₂ : ℝ) :
    analyticEUBO μ₁ μ₂ 0 = max μ₁ μ₂ :=
  analyticEUBO_of_nonpos μ₁ μ₂ le_rfl

private lemma integrable_abs_mul_gaussianPDFReal_zero_one :
    Integrable (fun z : ℝ ↦ |z| * gaussianPDFReal 0 1 z) := by
  have h1 := integrable_improvement_mul_gaussianPDFReal 0 0 (-1)
  have h2 := integrable_improvement_mul_gaussianPDFReal 0 0 1
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply]
  have hpos : 0 - (0 + (-1) * z) = z := by ring
  have hneg : 0 - (0 + 1 * z) = -z := by ring
  rw [hpos, hneg, ← add_mul]
  congr 1
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz, max_eq_left hz, max_eq_right (by linarith), add_zero]
  · rw [abs_of_nonpos hz, max_eq_right hz, max_eq_left (by linarith), zero_add]

private lemma continuous_integral_max_gaussianPDFReal :
    Continuous fun p : ℝ × ℝ × ℝ ↦
      ∫ z : ℝ, max ((p.1 - p.2.1) - p.2.2 * z) 0 * gaussianPDFReal 0 1 z := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let B := Metric.ball p₀ 1
  let bound : ℝ → ℝ := fun z ↦
    (|p₀.1 - p₀.2.1| + 2) * gaussianPDFReal 0 1 z +
      (|p₀.2.2| + 1) * (|z| * gaussianPDFReal 0 1 z)
  have hcont_ball : Continuous fun x : B ↦
      ∫ z : ℝ, max ((x.1.1 - x.1.2.1) - x.1.2.2 * z) 0 * gaussianPDFReal 0 1 z := by
    refine MeasureTheory.continuous_of_dominated
      (bound := bound)
      (fun x ↦ (integrable_improvement_mul_gaussianPDFReal (x.1.1 - x.1.2.1) 0
        x.1.2.2).aestronglyMeasurable.congr (Filter.Eventually.of_forall fun z ↦ by
          simp only [zero_add]))
      (fun x ↦ Filter.Eventually.of_forall fun z ↦ ?_)
      (((integrable_gaussianPDFReal 0 1).const_mul _).add
        (integrable_abs_mul_gaussianPDFReal_zero_one.const_mul _))
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hx : dist x.1 p₀ < 1 := Metric.mem_ball.mp x.2
      simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hx
      rcases hx with ⟨hx1, hx21, hx22⟩
      have hΔ : |x.1.1 - x.1.2.1| ≤ |p₀.1 - p₀.2.1| + 2 := by
        calc
          |x.1.1 - x.1.2.1|
              = |(p₀.1 - p₀.2.1) + (x.1.1 - p₀.1) - (x.1.2.1 - p₀.2.1)| := by ring_nf
          _ ≤ |(p₀.1 - p₀.2.1) + (x.1.1 - p₀.1)| + |x.1.2.1 - p₀.2.1| := abs_sub _ _
          _ ≤ |p₀.1 - p₀.2.1| + |x.1.1 - p₀.1| + |x.1.2.1 - p₀.2.1| := by
                gcongr; exact abs_add_le _ _
          _ ≤ |p₀.1 - p₀.2.1| + 2 := by linarith
      have hσ : |x.1.2.2| ≤ |p₀.2.2| + 1 := by
        calc
          |x.1.2.2| = |p₀.2.2 + (x.1.2.2 - p₀.2.2)| := by ring_nf
          _ ≤ |p₀.2.2| + |x.1.2.2 - p₀.2.2| := abs_add_le _ _
          _ ≤ |p₀.2.2| + 1 := by linarith
      have hmax : max ((x.1.1 - x.1.2.1) - x.1.2.2 * z) 0 ≤
          (|p₀.1 - p₀.2.1| + 2) + (|p₀.2.2| + 1) * |z| := by
        refine max_le ?_ (by positivity)
        have hsub : (x.1.1 - x.1.2.1) - x.1.2.2 * z ≤ |x.1.1 - x.1.2.1| + |x.1.2.2| * |z| := by
          have h1 := le_abs_self (x.1.1 - x.1.2.1)
          have h2 := neg_le_abs (x.1.2.2 * z)
          rw [abs_mul] at h2
          linarith
        have hmul : |x.1.2.2| * |z| ≤ (|p₀.2.2| + 1) * |z| :=
          mul_le_mul_of_nonneg_right hσ (abs_nonneg z)
        linarith
      have hnonneg : 0 ≤ max ((x.1.1 - x.1.2.1) - x.1.2.2 * z) 0 * gaussianPDFReal 0 1 z :=
        mul_nonneg (le_max_right _ _) (gaussianPDFReal_nonneg 0 1 z)
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      calc
        max ((x.1.1 - x.1.2.1) - x.1.2.2 * z) 0 * gaussianPDFReal 0 1 z
            ≤ ((|p₀.1 - p₀.2.1| + 2) + (|p₀.2.2| + 1) * |z|) * gaussianPDFReal 0 1 z :=
              mul_le_mul_of_nonneg_right hmax (gaussianPDFReal_nonneg 0 1 z)
        _ = bound z := by dsimp only [bound]; ring
    · fun_prop
  have hopen : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦
      ∫ z : ℝ, max ((p.1 - p.2.1) - p.2.2 * z) 0 * gaussianPDFReal 0 1 z) B :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_ball
  exact hopen.continuousAt (Metric.ball_mem_nhds p₀ zero_lt_one)

/-- Joint continuity of `(μ₁, μ₂, σ) ↦ analyticEUBO μ₁ μ₂ σ` on `ℝ × ℝ × [0, ∞)`, including across
the deterministic boundary `σ = 0` (`sm.tex`, line 96). -/
theorem continuousOn_analyticEUBO :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ analyticEUBO p.1 p.2.1 p.2.2) {p | 0 ≤ p.2.2} := by
  have heq : EqOn (fun p : ℝ × ℝ × ℝ ↦ analyticEUBO p.1 p.2.1 p.2.2)
      (fun p : ℝ × ℝ × ℝ ↦
        p.2.1 + ∫ z : ℝ, max ((p.1 - p.2.1) - p.2.2 * z) 0 * gaussianPDFReal 0 1 z)
      {p | 0 ≤ p.2.2} := by
    intro p hp
    dsimp only
    rw [analyticEUBO_def, expectedImprovement_eq_integral_of_nonneg 0 (-(p.1 - p.2.1)) hp]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hsub : 0 - (-(p.1 - p.2.1) + p.2.2 * z) = (p.1 - p.2.1) - p.2.2 * z := by ring
    rw [hsub]
  have hcont : Continuous fun p : ℝ × ℝ × ℝ ↦
      p.2.1 + ∫ z : ℝ, max ((p.1 - p.2.1) - p.2.2 * z) 0 * gaussianPDFReal 0 1 z :=
    continuous_snd.fst.add continuous_integral_max_gaussianPDFReal
  exact hcont.continuousOn.congr heq

end AnalyticEUBO

section GaussianProcessEUBO

variable {Ω Y : Type*} [MeasurableSpace Ω]

private lemma variance_sub_eq_cov {P : Measure Ω} {g : Y → Ω → ℝ}
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P) (y₁ y₂ : Y) :
    Var[fun ω ↦ g y₁ ω - g y₂ ω; P] =
      cov[g y₁, g y₁; P] + cov[g y₂, g y₂; P] - 2 * cov[g y₁, g y₂; P] := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hmem₁ : MemLp (g y₁) 2 P := (hGP.hasGaussianLaw_eval y₁).memLp_two
  have hmem₂ : MemLp (g y₂) 2 P := (hGP.hasGaussianLaw_eval y₂).memLp_two
  have hc₁ : cov[g y₁, g y₁; P] = Var[g y₁; P] := covariance_self (hg_meas y₁).aemeasurable
  have hc₂ : cov[g y₂, g y₂; P] = Var[g y₂; P] := covariance_self (hg_meas y₂).aemeasurable
  change Var[g y₁ - g y₂; P] = _
  rw [variance_sub hmem₁ hmem₂, hc₁, hc₂]
  ring

/-- Nonnegativity of the difference variance
`Var[g(y₁) - g(y₂)] = K(y₁, y₁) + K(y₂, y₂) - 2 K(y₁, y₂)` for a Gaussian process `g`. -/
theorem cov_sub_diag_nonneg {P : Measure Ω} {g : Y → Ω → ℝ}
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P) (y₁ y₂ : Y) :
    0 ≤ cov[g y₁, g y₁; P] + cov[g y₂, g y₂; P] - 2 * cov[g y₁, g y₂; P] := by
  rw [← variance_sub_eq_cov hg_meas hGP y₁ y₂]
  exact variance_nonneg _ P

/-- Closed-form analytic evaluation of noiseless `EUBO_0(y₁, y₂)` for a Gaussian process `g`
(`sm.tex`, Section 2.2.1, `\eqref{eq:EUBO-analytic}`):
`eubo P g 0 y₁ y₂ = analyticEUBO (μg y₁) (μg y₂) (√(Kg y₁ y₁ + Kg y₂ y₂ - 2 * Kg y₁ y₂))`. -/
theorem eubo_zero_eq_analyticEUBO {P : Measure Ω} {g : Y → Ω → ℝ}
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P) (y₁ y₂ : Y) :
    eubo P g 0 y₁ y₂ =
      analyticEUBO (∫ ω, g y₁ ω ∂P) (∫ ω, g y₂ ω ∂P)
        (Real.sqrt (cov[g y₁, g y₁; P] + cov[g y₂, g y₂; P] - 2 * cov[g y₁, g y₂; P])) := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  have hint₁ : Integrable (g y₁) P := (hGP.hasGaussianLaw_eval y₁).integrable
  have hint₂ : Integrable (g y₂) P := (hGP.hasGaussianLaw_eval y₂).integrable
  have hdiff_law : HasGaussianLaw (fun ω ↦ g y₁ ω - g y₂ ω) P := hGP.hasGaussianLaw_fun_sub
  have hdiff_int : Integrable (fun ω ↦ g y₁ ω - g y₂ ω) P := hdiff_law.integrable
  rw [eubo_zero_eq P (hg_meas y₁).aestronglyMeasurable (hg_meas y₂).aestronglyMeasurable]
  have hsplit_fun : (fun ω ↦ max (g y₁ ω) (g y₂ ω)) =
      fun ω ↦ max (g y₁ ω - g y₂ ω) 0 + g y₂ ω := by
    ext ω
    rcases le_total (g y₁ ω) (g y₂ ω) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith), zero_add]
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  rw [hsplit_fun,
    integral_add (f := fun ω ↦ max (g y₁ ω - g y₂ ω) 0) (g := g y₂)
      (hdiff_int.sup (integrable_const 0)) hint₂]
  set Δ : ℝ := (∫ ω, g y₁ ω ∂P) - ∫ ω, g y₂ ω ∂P
  set σSq : ℝ := cov[g y₁, g y₁; P] + cov[g y₂, g y₂; P] - 2 * cov[g y₁, g y₂; P]
  set σ : ℝ := Real.sqrt σSq
  have hσSq_nn : 0 ≤ σSq := cov_sub_diag_nonneg hg_meas hGP y₁ y₂
  have hmean_diff : ∫ ω, (g y₁ ω - g y₂ ω) ∂P = Δ := integral_sub hint₁ hint₂
  have hvar_diff : Var[fun ω ↦ g y₁ ω - g y₂ ω; P] = σSq :=
    variance_sub_eq_cov hg_meas hGP y₁ y₂
  have hmap_diff : P.map (fun ω ↦ g y₁ ω - g y₂ ω) = gaussianReal Δ σSq.toNNReal := by
    rw [hdiff_law.map_eq_gaussianReal, hmean_diff, hvar_diff]
  have hpush1 : ∫ ω, max (g y₁ ω - g y₂ ω) 0 ∂P =
      ∫ x : ℝ, max x 0 ∂(gaussianReal Δ σSq.toNNReal) := by
    rw [← hmap_diff]
    exact (integral_map ((hg_meas y₁).sub (hg_meas y₂)).aemeasurable
      (continuous_id.max continuous_const).aestronglyMeasurable).symm
  have hnn_eq : NNReal.mk ((-σ) ^ 2) (sq_nonneg (-σ)) * 1 = σSq.toNNReal := by
    ext
    dsimp only [σ]
    simp [Real.coe_toNNReal σSq hσSq_nn, Real.sq_sqrt hσSq_nn]
  have hgauss_aff : gaussianReal Δ σSq.toNNReal =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (-σ) * z + Δ) := by
    have hm1 : Measurable (fun z : ℝ ↦ (-σ) * z) := measurable_const.mul measurable_id
    have hm2 : Measurable (fun z : ℝ ↦ z + Δ) := measurable_id.add measurable_const
    have hcomp : (fun z : ℝ ↦ (-σ) * z + Δ) = (fun z : ℝ ↦ z + Δ) ∘ (fun z : ℝ ↦ (-σ) * z) := rfl
    rw [hcomp, ← Measure.map_map hm2 hm1, gaussianReal_map_const_mul (-σ),
      gaussianReal_map_add_const Δ, mul_zero, zero_add, hnn_eq]
  have hpush2 : ∫ x : ℝ, max x 0 ∂(gaussianReal Δ σSq.toNNReal) =
      ∫ z : ℝ, max (0 - (-Δ + σ * z)) 0 * gaussianPDFReal 0 1 z := by
    have hm_aff : Measurable (fun z : ℝ ↦ (-σ) * z + Δ) :=
      (measurable_const.mul measurable_id).add measurable_const
    rw [hgauss_aff,
      integral_map hm_aff.aemeasurable (f := fun x : ℝ ↦ max x 0)
        (continuous_id.max continuous_const).aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    have hlin : (-σ) * z + Δ = 0 - (-Δ + σ * z) := by ring
    dsimp only
    rw [hlin]
    simp only [smul_eq_mul, mul_comm]
  rw [hpush1, hpush2,
    ← expectedImprovement_eq_integral_of_nonneg 0 (-Δ) (Real.sqrt_nonneg σSq),
    analyticEUBO_def]
  dsimp only [Δ, σ]
  ring

/-- Joint continuity of `(y₁, y₂) ↦ eubo P g 0 y₁ y₂` for a Gaussian process `g` whose mean
`μg` and covariance `Kg` are continuous (`sm.tex`, Section 2.1, line 96). -/
theorem continuous_eubo_zero_of_isGaussianProcess [TopologicalSpace Y]
    {P : Measure Ω} {g : Y → Ω → ℝ}
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P)
    (hμ : Continuous fun y ↦ ∫ ω, g y ω ∂P)
    (hK : Continuous fun p : Y × Y ↦ cov[g p.1, g p.2; P]) :
    Continuous fun p : Y × Y ↦ eubo P g 0 p.1 p.2 := by
  let Φ : Y × Y → ℝ × ℝ × ℝ := fun p ↦
    (∫ ω, g p.1 ω ∂P, ∫ ω, g p.2 ω ∂P,
      Real.sqrt (cov[g p.1, g p.1; P] + cov[g p.2, g p.2; P] - 2 * cov[g p.1, g p.2; P]))
  have hΦ_cont : Continuous Φ := by
    refine (hμ.comp continuous_fst).prodMk ((hμ.comp continuous_snd).prodMk ?_)
    refine Real.continuous_sqrt.comp ?_
    have hk11 : Continuous fun p : Y × Y ↦ cov[g p.1, g p.1; P] :=
      hK.comp (continuous_fst.prodMk continuous_fst)
    have hk22 : Continuous fun p : Y × Y ↦ cov[g p.2, g p.2; P] :=
      hK.comp (continuous_snd.prodMk continuous_snd)
    exact (hk11.add hk22).sub (continuous_const.mul hK)
  have hcomp : Continuous fun p : Y × Y ↦ analyticEUBO (Φ p).1 (Φ p).2.1 (Φ p).2.2 :=
    continuousOn_analyticEUBO.comp_continuous hΦ_cont fun p ↦ Real.sqrt_nonneg _
  refine hcomp.congr fun p ↦ ?_
  exact (eubo_zero_eq_analyticEUBO hg_meas hGP p.1 p.2).symm

private lemma integral_abs_le_sqrt_integral_sq {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  set m : ℝ := ∫ ω, |f ω| ∂P
  have hm_nn : 0 ≤ m := integral_nonneg fun _ ↦ abs_nonneg _
  have hint_abs : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).abs
  have hint_sq : Integrable (fun ω ↦ (f ω) ^ 2) P := hf.integrable_sq
  have hint_lin : Integrable (fun ω ↦ 2 * m * |f ω|) P := hint_abs.const_mul (2 * m)
  have hquad_nn : (0 : ℝ) ≤ ∫ ω, ((f ω) ^ 2 - 2 * m * |f ω| + m ^ 2) ∂P := by
    refine integral_nonneg fun ω ↦ ?_
    simp only [Pi.zero_apply]
    have hsq : (0 : ℝ) ≤ (|f ω| - m) ^ 2 := sq_nonneg _
    have hid : (|f ω| - m) ^ 2 = (f ω) ^ 2 - 2 * m * |f ω| + m ^ 2 := by
      rw [sub_sq, sq_abs]
      ring
    linarith
  rw [integral_add (f := fun ω ↦ (f ω) ^ 2 - 2 * m * |f ω|) (g := fun _ ↦ m ^ 2)
      (hint_sq.sub hint_lin) (integrable_const (m ^ 2)),
    integral_sub (f := fun ω ↦ (f ω) ^ 2) (g := fun ω ↦ 2 * m * |f ω|) hint_sq hint_lin,
    integral_const_mul, integral_const] at hquad_nn
  simp only [probReal_univ, one_smul] at hquad_nn
  have hm_sq : m ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by
    dsimp only [m] at hquad_nn ⊢
    nlinarith
  exact Real.le_sqrt_of_sq_le hm_sq

/-- Continuity of the posterior conditional expected utility
`y ↦ condExpectedUtility P g lam y₁ y₂ b y` for a Gaussian process `g` whose mean and covariance
are continuous. -/
theorem continuous_condExpectedUtility_of_isGaussianProcess [TopologicalSpace Y]
    {P : Measure Ω} {g : Y → Ω → ℝ}
    (hg_meas : ∀ y, Measurable (g y)) (hGP : IsGaussianProcess g P)
    (hμ : Continuous fun y ↦ ∫ ω, g y ω ∂P)
    (hK : Continuous fun p : Y × Y ↦ cov[g p.1, g p.2; P])
    (lam : ℝ) (y₁ y₂ : Y) (b : Bool) :
    Continuous fun y : Y ↦ condExpectedUtility P g lam y₁ y₂ b y := by
  have : IsProbabilityMeasure P := hGP.isProbabilityMeasure
  let P' : Measure (Ω × ℝ) := P.prod (gaussianReal 0 1)
  let E : Set (Ω × ℝ) := {ωz | probitResponse g lam y₁ y₂ ωz = b}
  have hmap_fst : P'.map Prod.fst = P := by
    dsimp only [P']
    rw [← Measure.fst, Measure.fst_prod]
  have hint_prod : ∀ y : Y, Integrable (fun ωz : Ω × ℝ ↦ g y ωz.1) P' := by
    intro y
    have hy : Integrable (g y) (P'.map Prod.fst) := by
      rw [hmap_fst]
      exact (hGP.hasGaussianLaw_eval y).integrable
    exact (integrable_map_measure (hg_meas y).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hy
  have hcont_int : Continuous fun y : Y ↦ ∫ ωz in E, g y ωz.1 ∂P' := by
    rw [continuous_iff_continuousAt]
    intro y₀
    let rhs : Y → ℝ := fun y ↦
      (cov[g y, g y; P] + cov[g y₀, g y₀; P] - 2 * cov[g y, g y₀; P]) +
        ((∫ ω, g y ω ∂P) - ∫ ω, g y₀ ω ∂P) ^ 2
    have hrhs_cont : Continuous rhs := by
      have hk11 : Continuous fun y : Y ↦ cov[g y, g y; P] :=
        hK.comp (continuous_id.prodMk continuous_id)
      have hk10 : Continuous fun y : Y ↦ cov[g y, g y₀; P] :=
        hK.comp (continuous_id.prodMk continuous_const)
      exact ((hk11.add continuous_const).sub (continuous_const.mul hk10)).add
        ((hμ.sub continuous_const).pow 2)
    have hrhs_zero : rhs y₀ = 0 := by
      dsimp only [rhs]
      ring
    have htend_bound : Tendsto (fun y : Y ↦ Real.sqrt (rhs y)) (𝓝 y₀) (𝓝 0) := by
      rw [← Real.sqrt_zero, ← hrhs_zero]
      exact (Real.continuous_sqrt.comp hrhs_cont).continuousAt
    change Tendsto (fun y : Y ↦ ∫ ωz in E, g y ωz.1 ∂P') (𝓝 y₀) (𝓝 (∫ ωz in E, g y₀ ωz.1 ∂P'))
    refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun y ↦ ?_) htend_bound)
    have hsub_int : (∫ ωz in E, g y ωz.1 ∂P') - (∫ ωz in E, g y₀ ωz.1 ∂P') =
        ∫ ωz in E, (g y ωz.1 - g y₀ ωz.1) ∂P' :=
      (integral_sub (hint_prod y).integrableOn (hint_prod y₀).integrableOn).symm
    rw [hsub_int]
    have hnorm1 : ‖∫ ωz in E, (g y ωz.1 - g y₀ ωz.1) ∂P'‖ ≤
        ∫ ωz in E, ‖g y ωz.1 - g y₀ ωz.1‖ ∂P' :=
      norm_integral_le_integral_norm _
    have hnorm2 : ∫ ωz in E, ‖g y ωz.1 - g y₀ ωz.1‖ ∂P' ≤
        ∫ ωz, ‖g y ωz.1 - g y₀ ωz.1‖ ∂P' :=
      setIntegral_le_integral ((hint_prod y).sub (hint_prod y₀)).norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hnorm3 : ∫ ωz, ‖g y ωz.1 - g y₀ ωz.1‖ ∂P' = ∫ ω, |g y ω - g y₀ ω| ∂P := by
      have hmeas_abs : AEStronglyMeasurable (fun ω ↦ |g y ω - g y₀ ω|) (P'.map Prod.fst) := by
        rw [hmap_fst]
        exact (continuous_abs.measurable.comp ((hg_meas y).sub (hg_meas y₀))).aestronglyMeasurable
      have hmap_eq := integral_map measurable_fst.aemeasurable hmeas_abs
      rw [hmap_fst] at hmap_eq
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hmap_eq.symm
    have hdiff_law : HasGaussianLaw (fun ω ↦ g y ω - g y₀ ω) P := hGP.hasGaussianLaw_fun_sub
    have hcs : ∫ ω, |g y ω - g y₀ ω| ∂P ≤ Real.sqrt (∫ ω, (g y ω - g y₀ ω) ^ 2 ∂P) :=
      integral_abs_le_sqrt_integral_sq hdiff_law.memLp_two
    have hsq_eq : ∫ ω, (g y ω - g y₀ ω) ^ 2 ∂P = rhs y := by
      have hvar_sub := variance_eq_sub hdiff_law.memLp_two
      simp only [Pi.pow_apply] at hvar_sub
      have hvar_cov : Var[fun ω ↦ g y ω - g y₀ ω; P] =
          cov[g y, g y; P] + cov[g y₀, g y₀; P] - 2 * cov[g y, g y₀; P] :=
        variance_sub_eq_cov hg_meas hGP y y₀
      have hmean_sub : ∫ ω, (g y ω - g y₀ ω) ∂P = (∫ ω, g y ω ∂P) - ∫ ω, g y₀ ω ∂P :=
        integral_sub (hGP.hasGaussianLaw_eval y).integrable (hGP.hasGaussianLaw_eval y₀).integrable
      rw [hmean_sub] at hvar_sub
      dsimp only [rhs]
      linarith
    calc
      ‖∫ ωz in E, (g y ωz.1 - g y₀ ωz.1) ∂P'‖
          ≤ ∫ ωz in E, ‖g y ωz.1 - g y₀ ωz.1‖ ∂P' := hnorm1
      _ ≤ ∫ ωz, ‖g y ωz.1 - g y₀ ωz.1‖ ∂P' := hnorm2
      _ = ∫ ω, |g y ω - g y₀ ω| ∂P := hnorm3
      _ ≤ Real.sqrt (∫ ω, (g y ω - g y₀ ω) ^ 2 ∂P) := hcs
      _ = Real.sqrt (rhs y) := by rw [hsq_eq]
  have hmul : Continuous fun y : Y ↦
      ((P.prod (gaussianReal 0 1)).real {ωz | probitResponse g lam y₁ y₂ ωz = b})⁻¹ *
        ∫ ωz in E, g y ωz.1 ∂P' :=
    continuous_const.mul hcont_int
  simpa only [condExpectedUtility_def] using hmul

end GaussianProcessEUBO

end Papers.arxiv_2203_11382
