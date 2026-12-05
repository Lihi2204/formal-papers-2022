module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2212_10968.SwitchingCurve

/-!
# Switching Curve Asymptotics, Example 1, Affine $L^2$ Projections, and Algorithm 1

This module formalizes the asymptotic slope and non-linearity characterization of the non-diffuse
best-response switching curve (Section VI, Figure 4), the concrete 10-agent 4-regular network
benchmark (`Example 1`), the population and empirical $L^2$ affine projections (Section VI-A,
Equations (52)–(53)), and the Algorithm 1 iterative update (built directly on
`PaperLib.Statistics.LinearModel.SimpleOLS`) for Yi Wei and Marcos M. Vasconcelos, *Strategic
multi-task coordination over regular networks of robots with limited computation and communication
capabilities* (`arXiv:2212.10968v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10968.GaussianGameParams.abs_posteriorShrinkage_switchingCurve_sub_lt`,
  `abs_switchingCurve_sub_asymptotic_lt`, `tendsto_switchingCurve_div_atTop`,
  `tendsto_switchingCurve_div_atBot`, `exists_affine_switchingCurve_iff`: Universal asymptotic
  strip bound, asymptotic slope `d_2 / d_1`, and affine linearity iff `a_1 + a_2 = 0`.
* `Papers.arxiv_2212_10968.example1Params`, `example1Weights`, `example1Threshold`,
  `example1Density`, `example1_asymptotic_slope`, `example1_switchingCurve_zero`,
  `example1_switchingCurve_strictMono`, `example1_switchingCurve_not_affine`,
  `example1_switchingCurve_of_isRegularOfDegree`, `example1_switchingCurve_fig1RegularGraph`:
  Example 1 non-linearity benchmark for arbitrary 4-regular `Fin 10` networks and connected
  concrete witness `fig1RegularGraph`.
* `Papers.arxiv_2212_10968.GaussianGameParams.obs2Var`, `obs2Measure`,
  `obsMarginalMeasure_map_snd`, `memLp_obs2Measure_of_linear_growth`,
  `memLp_switchingCurve_obs2Measure`, `populationProjError`, `populationAffineProj`,
  `populationProjError_eq_add_sq`, `populationProjError_populationAffineProj_le`,
  `populationProjError_eq_iff`, `populationProjError_switchingCurve_le`,
  `populationAffineProj_fst_pos_of_strictMono`, `populationAffineProj_switchingCurve_fst_pos`:
  Population $L^2$ affine projection `P(g)` bridged to `P.obsMarginalMeasure`, unique optimality,
  and strict positivity of the fitted slope on strictly increasing curves.
* `Papers.arxiv_2212_10968.empiricalProjError`, `empiricalAffineProj`,
  `empiricalProjError_eq_olsRSS`, `empiricalProjError_empiricalAffineProj_le`,
  `empiricalProjError_eq_iff`, `empiricalAffineProj_fst_pos_of_strictMono`,
  `empiricalAffineProj_switchingCurve_fst_pos`, `printedAlgorithm1Step`,
  `printedAlgorithm1Step_sign_counterexample`, `algorithm1Step`, `algorithm1Iter`,
  `algorithm1Step_invariant`, `algorithm1Iter_invariant`,
  `empiricalProjError_neg_algorithm1Step_le`: Empirical OLS projection via `SimpleOLS`, Algorithm 1
  sign analysis (Equations (52)–(53)), and sign-consistent iterative updates preserving `a_2 < 0`.

## Source correspondence

* Section VI, Figure 4 (`MTGG.tex` lines 532–610): `abs_switchingCurve_sub_asymptotic_lt`,
  `tendsto_switchingCurve_div_atTop`, `tendsto_switchingCurve_div_atBot`,
  `exists_affine_switchingCurve_iff`, `example1Params`,
  `example1_switchingCurve_of_isRegularOfDegree`, `example1_switchingCurve_fig1RegularGraph`.
* Section VI-A, Equations (52)–(53), Algorithm 1 (`MTGG.tex` lines 612–647): `obs2Measure`,
  `populationProjError`, `populationAffineProj`, `empiricalProjError`, `empiricalAffineProj`,
  `printedAlgorithm1Step`, `algorithm1Step`, `algorithm1Iter`.

## Formalization Notes

* Equations (52)–(53) and Algorithm 1 (`MTGG.tex`, lines 615–647) parameterize affine strategies by
  `a_1 y_1 + a_2 y_2 ≤ τ` (so `y_1 ≤ (-a_2) y_2 + τ` when `a_1 = 1`) and initialize `a_2 < 0` in
  Algorithm 1, while Equations (52)–(53) minimize `E[(a_2 Y_2 + τ - g(Y_2))^2]` and its empirical
  sum directly over `(a_2, τ)`. When `0 < a_1`, `a_2 < 0`, and `0 < ρ`, `g` is strictly increasing
  by Theorem 2, so literal `printedAlgorithm1Step` produces `0 < a_2'` in one step
  (`printedAlgorithm1Step_sign_counterexample`). The sign-consistent update `algorithm1Step` negates
  the fitted slope (`a_2' = - (empiricalAffineProj y_2 g).1`), preserving `a_2 < 0`
  (`algorithm1Iter_invariant`) and matching the negative converged slopes reported in Table 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

namespace GaussianGameParams

/-! ### Section 1: Asymptotic Strip Bound, Slope, and Linearity Characterization -/

/-- Universal strip bound for the best-response switching curve:
`|d_1 g(y_2) - d_2 y_2| < 1 / ρ` for all `y_2 : ℝ` when `0 < a 0` and `0 < ρ`. -/
theorem abs_posteriorShrinkage_switchingCurve_sub_lt (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y₂ : ℝ) :
    |P.posteriorShrinkage 0 * P.switchingCurve a τ ρ y₂ - P.posteriorShrinkage 1 * y₂| <
      1 / ρ := by
  have hG1_eq : P.switchingFunG2 ρ (P.switchingCurve a τ ρ y₂) y₂ =
      P.switchingFunG1 a τ (P.switchingCurve a τ ρ y₂) y₂ :=
    (P.switchingFunG1_switchingCurve_eq_switchingFunG2 τ ha₀ hρ y₂).symm
  have hpos : 0 < P.switchingFunG2 ρ (P.switchingCurve a τ ρ y₂) y₂ := by
    rw [hG1_eq]
    exact P.switchingFunG1_pos a τ _ y₂
  have hlt1 : P.switchingFunG2 ρ (P.switchingCurve a τ ρ y₂) y₂ < 1 := by
    rw [hG1_eq]
    exact P.switchingFunG1_lt_one a τ _ y₂
  rw [P.switchingFunG2_def] at hpos hlt1
  let Δ : ℝ := P.posteriorShrinkage 0 * P.switchingCurve a τ ρ y₂ - P.posteriorShrinkage 1 * y₂
  have habs : |ρ * Δ| < 1 := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hρ, mul_comm] at habs
  exact (lt_div_iff₀ hρ).mpr habs

/-- Universal asymptotic strip bound for the best-response switching curve `g(y_2)`:
`|g(y_2) - (d_2 / d_1) * y_2| < 1 / (ρ * d_1)` for all `y_2 : ℝ` when `0 < a 0` and `0 < ρ`. -/
theorem abs_switchingCurve_sub_asymptotic_lt (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (y₂ : ℝ) :
    |P.switchingCurve a τ ρ y₂ -
      (P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * y₂| <
      1 / (ρ * P.posteriorShrinkage 0) := by
  have hd₀ : 0 < P.posteriorShrinkage 0 := P.posteriorShrinkage_pos 0
  have hd₀_ne : P.posteriorShrinkage 0 ≠ 0 := hd₀.ne'
  have hstrip := P.abs_posteriorShrinkage_switchingCurve_sub_lt ha₀ τ hρ y₂
  have hfactor :
      P.posteriorShrinkage 0 * P.switchingCurve a τ ρ y₂ - P.posteriorShrinkage 1 * y₂ =
        P.posteriorShrinkage 0 *
          (P.switchingCurve a τ ρ y₂ -
            (P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * y₂) := by
    field_simp
  rw [hfactor, abs_mul, abs_of_pos hd₀, mul_comm] at hstrip
  have hdiv := (lt_div_iff₀ hd₀).mpr hstrip
  rwa [div_div] at hdiv

private theorem tendsto_div_atTop_of_abs_sub_mul_lt {g : ℝ → ℝ} {m C : ℝ}
    (h : ∀ y, |g y - m * y| < C) :
    Tendsto (fun y ↦ g y / y) atTop (𝓝 m) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (C / ε), fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := (le_max_left 1 (C / ε)).trans hy
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hyC : C / ε ≤ y := (le_max_right 1 (C / ε)).trans hy
  have hCεy : C ≤ ε * y := mul_comm y ε ▸ (div_le_iff₀ hε).mp hyC
  have hdiff : g y / y - m = (g y - m * y) / y := by
    field_simp
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hy_pos, div_lt_iff₀ hy_pos]
  exact (h y).trans_le hCεy

/-- As `y_2 → +∞`, `g(y_2) / y_2 → d_2 / d_1` when `0 < a 0` and `0 < ρ`. -/
theorem tendsto_switchingCurve_div_atTop (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun y₂ ↦ P.switchingCurve a τ ρ y₂ / y₂) atTop
      (𝓝 (P.posteriorShrinkage 1 / P.posteriorShrinkage 0)) :=
  tendsto_div_atTop_of_abs_sub_mul_lt (P.abs_switchingCurve_sub_asymptotic_lt ha₀ τ hρ)

/-- As `y_2 → -∞`, `g(y_2) / y_2 → d_2 / d_1` when `0 < a 0` and `0 < ρ`. -/
theorem tendsto_switchingCurve_div_atBot (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun y₂ ↦ P.switchingCurve a τ ρ y₂ / y₂) atBot
      (𝓝 (P.posteriorShrinkage 1 / P.posteriorShrinkage 0)) := by
  have htop : Tendsto (fun u : ℝ ↦ (-P.switchingCurve a τ ρ (-u)) / u) atTop
      (𝓝 (P.posteriorShrinkage 1 / P.posteriorShrinkage 0)) := by
    refine tendsto_div_atTop_of_abs_sub_mul_lt
      (C := 1 / (ρ * P.posteriorShrinkage 0)) fun u ↦ ?_
    have h1 := P.abs_switchingCurve_sub_asymptotic_lt ha₀ τ hρ (-u)
    have heq : -P.switchingCurve a τ ρ (-u) -
        (P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * u =
        -(P.switchingCurve a τ ρ (-u) -
          (P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * (-u)) := by ring
    rwa [heq, abs_neg]
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun y₂ ↦ ?_
  dsimp
  rw [neg_neg, neg_div_neg_eq]

/-- Necessary and sufficient condition for the best-response switching curve `g(y_2)` to be an
affine function: when `0 < a 0` and `0 < ρ`, `g` is affine if and only if `a 0 + a 1 = 0`. -/
theorem exists_affine_switchingCurve_iff (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ m b : ℝ, ∀ y₂ : ℝ, P.switchingCurve a τ ρ y₂ = m * y₂ + b) ↔ a 0 + a 1 = 0 := by
  have hd₀ : 0 < P.posteriorShrinkage 0 := P.posteriorShrinkage_pos 0
  have hd₁ : 0 < P.posteriorShrinkage 1 := P.posteriorShrinkage_pos 1
  have hd₀_ne : P.posteriorShrinkage 0 ≠ 0 := hd₀.ne'
  have hd₁_ne : P.posteriorShrinkage 1 ≠ 0 := hd₁.ne'
  have hs : 0 < P.homogNoiseScale a := P.homogNoiseScale_pos_of_pos ha₀
  have hv : 0 < √(1 + (P.homogPosteriorVar a : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · rintro ⟨m, b, hmb⟩
    have hm_eq : m = P.posteriorShrinkage 1 / P.posteriorShrinkage 0 := by
      have h1 : Tendsto (fun y₂ : ℝ ↦ P.switchingCurve a τ ρ y₂ / y₂) atTop (𝓝 m) := by
        have h2 : Tendsto (fun y₂ : ℝ ↦ m + b * y₂⁻¹) atTop (𝓝 (m + b * 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul b)
        rw [mul_zero, add_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y₂ hy₂
        rw [hmb y₂, add_div, mul_div_cancel_right₀ m hy₂.ne', div_eq_mul_inv]
      exact tendsto_nhds_unique h1 (P.tendsto_switchingCurve_div_atTop ha₀ τ hρ)
    subst hm_eq
    have hG2_const : ∀ y₂ : ℝ,
        P.switchingFunG2 ρ (P.switchingCurve a τ ρ y₂) y₂ =
          1 / 2 + (ρ / 2) * (P.posteriorShrinkage 0 * b) := fun y₂ ↦ by
      rw [hmb y₂, P.switchingFunG2_def]
      field_simp
      ring
    have hG1_eq :
        P.switchingFunG1 a τ (P.switchingCurve a τ ρ 1) 1 =
          P.switchingFunG1 a τ (P.switchingCurve a τ ρ 0) 0 := by
      rw [P.switchingFunG1_switchingCurve_eq_switchingFunG2 τ ha₀ hρ 1,
        P.switchingFunG1_switchingCurve_eq_switchingFunG2 τ ha₀ hρ 0,
        hG2_const 1, hG2_const 0]
    simp only [switchingFunG1_eq_stdNormalCdf] at hG1_eq
    have hinj := strictMono_stdNormalCdf.injective hG1_eq
    have hnum_eq :
        τ - a 0 * P.posteriorShrinkage 0 * P.switchingCurve a τ ρ 1 -
            a 1 * P.posteriorShrinkage 1 * 1 =
          τ - a 0 * P.posteriorShrinkage 0 * P.switchingCurve a τ ρ 0 -
            a 1 * P.posteriorShrinkage 1 * 0 := by
      have hdiv1 := (div_left_inj₀ hv.ne').mp hinj
      exact (div_left_inj₀ hs.ne').mp hdiv1
    rw [hmb 1, hmb 0] at hnum_eq
    have hlin : (a 0 + a 1) * P.posteriorShrinkage 1 = 0 := by
      have h0 : a 0 * P.posteriorShrinkage 0 *
          (P.posteriorShrinkage 1 / P.posteriorShrinkage 0 * 1 + b) =
          a 0 * P.posteriorShrinkage 1 + a 0 * P.posteriorShrinkage 0 * b := by
        field_simp
      have h00 : a 0 * P.posteriorShrinkage 0 *
          (P.posteriorShrinkage 1 / P.posteriorShrinkage 0 * 0 + b) =
          a 0 * P.posteriorShrinkage 0 * b := by
        ring
      rw [h0, h00] at hnum_eq
      linarith
    exact (mul_eq_zero.mp hlin).resolve_right hd₁_ne
  · intro ha_sum
    have ha₁_eq : a 1 = -a 0 := by linarith
    let m : ℝ := P.posteriorShrinkage 1 / P.posteriorShrinkage 0
    let b : ℝ := P.switchingCurve a τ ρ 0
    refine ⟨m, b, fun y₂ ↦ ?_⟩
    symm
    rw [← P.switchingFunG_eq_zero_iff τ ha₀ hρ (m * y₂ + b) y₂]
    have hG1 : P.switchingFunG1 a τ (m * y₂ + b) y₂ = P.switchingFunG1 a τ b 0 := by
      simp only [switchingFunG1_eq_stdNormalCdf]
      congr 3
      dsimp [m]
      rw [ha₁_eq]
      field_simp
      ring
    have hG2 : P.switchingFunG2 ρ (m * y₂ + b) y₂ = P.switchingFunG2 ρ b 0 := by
      rw [P.switchingFunG2_def, P.switchingFunG2_def]
      dsimp [m]
      field_simp
      ring
    rw [P.switchingFunG_def, hG1, hG2, ← P.switchingFunG_def]
    exact P.switchingFunG_switchingCurve τ ha₀ hρ 0

end GaussianGameParams

/-! ### Section 2: Example 1 (10-Agent 4-Regular Network Benchmark) -/

/-- Concrete Gaussian game parameters for Example 1 (`N = 10`, `K = 4`):
`σ_1 = 1`, `σ_2 = √2` (so `σ_1^2 = 1`, `σ_2^2 = 2`) and `α_1 = α_2 = 1`
(so `α_1^2 = α_2^2 = 1`). -/
def example1Params : GaussianGameParams where
  σ := ![1, √2]
  α := ![1, 1]
  hσ := fun t ↦ by fin_cases t <;> simp
  hα := fun t ↦ by fin_cases t <;> simp

/-- Homogeneous affine weights `a = [1, -2]^T` for Example 1. -/
def example1Weights : Fin 2 → ℝ := ![1, -2]

theorem example1Weights_def : example1Weights = ![1, -2] := (rfl)

/-- Homogeneous affine threshold `τ = 0` for Example 1. -/
def example1Threshold : ℝ := 0

theorem example1Threshold_def : example1Threshold = 0 := (rfl)

/-- Graph density `ρ = K / N = 4 / 10` of a 4-regular 10-agent network. -/
def example1Density : ℝ := (4 : ℝ) / 10

theorem example1Density_def : example1Density = (4 : ℝ) / 10 := (rfl)

theorem example1Density_pos : 0 < example1Density := by
  rw [example1Density_def]; norm_num

/-- `example1Density` equals the degree density of `fig1RegularGraph`. -/
theorem example1_density_eq_fig1RegularGraph (i : Fin 10) :
    example1Density = graphDensity 10 (fig1RegularGraph.degree i) := by
  rw [example1Density_def, graphDensity_def, fig1RegularGraph_isRegularOfDegree i]
  norm_num

theorem example1Params_priorVar_zero : (example1Params.priorVar 0 : ℝ) = 1 := by
  rw [GaussianGameParams.coe_priorVar]
  norm_num [example1Params]

theorem example1Params_priorVar_one : (example1Params.priorVar 1 : ℝ) = 2 := by
  rw [GaussianGameParams.coe_priorVar]
  norm_num [example1Params]

theorem example1Params_noiseVar_zero : (example1Params.noiseVar 0 : ℝ) = 1 := by
  rw [GaussianGameParams.coe_noiseVar]
  norm_num [example1Params]

theorem example1Params_noiseVar_one : (example1Params.noiseVar 1 : ℝ) = 1 := by
  rw [GaussianGameParams.coe_noiseVar]
  norm_num [example1Params]

/-- First-task posterior shrinkage factor `d_1 = 1 / 2` in Example 1. -/
theorem example1Params_posteriorShrinkage_zero :
    example1Params.posteriorShrinkage 0 = 1 / 2 := by
  rw [GaussianGameParams.posteriorShrinkage_def]
  norm_num [example1Params]

/-- Second-task posterior shrinkage factor `d_2 = 2 / 3` in Example 1. -/
theorem example1Params_posteriorShrinkage_one :
    example1Params.posteriorShrinkage 1 = 2 / 3 := by
  rw [GaussianGameParams.posteriorShrinkage_def]
  norm_num [example1Params]

/-- Asymptotic slope `d_2 / d_1 = 4 / 3` of the Example 1 switching curve. -/
theorem example1_asymptotic_slope :
    example1Params.posteriorShrinkage 1 / example1Params.posteriorShrinkage 0 = 4 / 3 := by
  rw [example1Params_posteriorShrinkage_zero, example1Params_posteriorShrinkage_one]
  norm_num

/-- At any positive density `ρ > 0`, the Example 1 switching curve passes through `(0, 0)`. -/
theorem example1_switchingCurve_zero_of_pos {ρ : ℝ} (hρ : 0 < ρ) :
    example1Params.switchingCurve example1Weights example1Threshold ρ 0 = 0 := by
  have ha₀ : 0 < example1Weights 0 := by simp [example1Weights_def]
  symm
  rw [← example1Params.switchingFunG_eq_zero_iff example1Threshold ha₀ hρ 0 0,
    example1Params.switchingFunG_def, example1Params.switchingFunG1_eq_stdNormalCdf,
    example1Params.switchingFunG2_def, example1Threshold_def]
  simp

/-- The Example 1 switching curve passes through the origin: `g(0) = 0`. -/
theorem example1_switchingCurve_zero :
    example1Params.switchingCurve example1Weights example1Threshold example1Density 0 = 0 :=
  example1_switchingCurve_zero_of_pos example1Density_pos

/-- The Example 1 switching curve is strictly increasing on `ℝ`. -/
theorem example1_switchingCurve_strictMono :
    StrictMono
      (example1Params.switchingCurve example1Weights example1Threshold example1Density) := by
  refine example1Params.strictMono_switchingCurve ?_ ?_ example1Threshold example1Density_pos <;>
    simp [example1Weights_def]

/-- The Example 1 switching curve is genuinely non-linear (not affine on `ℝ`). -/
theorem example1_switchingCurve_not_affine :
    ¬ ∃ m b : ℝ, ∀ y₂ : ℝ,
      example1Params.switchingCurve example1Weights example1Threshold example1Density y₂ =
        m * y₂ + b := by
  have ha₀ : 0 < example1Weights 0 := by simp [example1Weights_def]
  rw [example1Params.exists_affine_switchingCurve_iff ha₀ example1Threshold example1Density_pos]
  norm_num [example1Weights_def]

/-- **Example 1 (General 10-Agent 4-Regular Network Theorem)**: for any 4-regular simple graph `G`
on `Fin 10`, the Example 1 switching curve at density `ρ = graphDensity 10 (G.degree 0)` has
`ρ = 4 / 10`, `g(0) = 0`, is strictly increasing and nonlinear on `ℝ`, approaches asymptotic slope
`4 / 3` as `y_2 → ±∞`, and defines an optimal `expectedPayoff` best response against
`fun _ ↦ affineStrategy example1Weights 0`. -/
theorem example1_switchingCurve_of_isRegularOfDegree (G : SimpleGraph (Fin 10))
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) :
    let ρ : ℝ := graphDensity 10 (G.degree 0)
    let g : ℝ → ℝ := example1Params.switchingCurve example1Weights example1Threshold ρ
    ρ = example1Density ∧
      g 0 = 0 ∧
      StrictMono g ∧
      (¬ ∃ m b : ℝ, ∀ y₂ : ℝ, g y₂ = m * y₂ + b) ∧
      Tendsto (fun y₂ ↦ g y₂ / y₂) atTop (𝓝 (4 / 3)) ∧
      Tendsto (fun y₂ ↦ g y₂ / y₂) atBot (𝓝 (4 / 3)) ∧
      (∀ i (γ_i : Policy), Measurable γ_i →
        expectedPayoff G example1Params i γ_i
          (fun _ ↦ affineStrategy example1Weights example1Threshold) ≤
          expectedPayoff G example1Params i
            (fun y ↦ if y 0 ≤ g (y 1) then task1 else task2)
            (fun _ ↦ affineStrategy example1Weights example1Threshold)) := by
  have hρ : graphDensity 10 (G.degree 0) = example1Density := by
    rw [graphDensity_def, hreg 0, example1Density_def]
    norm_num
  have ha₀ : 0 < example1Weights 0 := by simp [example1Weights_def]
  dsimp only
  refine ⟨hρ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ]; exact example1_switchingCurve_zero
  · rw [hρ]; exact example1_switchingCurve_strictMono
  · rw [hρ]; exact example1_switchingCurve_not_affine
  · rw [hρ, ← example1_asymptotic_slope]
    exact example1Params.tendsto_switchingCurve_div_atTop ha₀ example1Threshold example1Density_pos
  · rw [hρ, ← example1_asymptotic_slope]
    exact example1Params.tendsto_switchingCurve_div_atBot ha₀ example1Threshold example1Density_pos
  · intro i γ_i hγ
    rw [hρ, ← show graphDensity 10 4 = example1Density by
      rw [graphDensity_def, example1Density_def]; norm_num]
    exact expectedPayoff_le_switchingCurve G hreg (by decide : 0 < 4) example1Params i ha₀
      example1Threshold hγ

/-- Concrete non-vacuity witness of Example 1 instantiated on the connected 4-regular graph
`fig1RegularGraph`. -/
theorem example1_switchingCurve_fig1RegularGraph :
    let g : ℝ → ℝ :=
      example1Params.switchingCurve example1Weights example1Threshold example1Density
    g 0 = 0 ∧
      StrictMono g ∧
      (¬ ∃ m b : ℝ, ∀ y₂ : ℝ, g y₂ = m * y₂ + b) ∧
      Tendsto (fun y₂ ↦ g y₂ / y₂) atTop (𝓝 (4 / 3)) ∧
      (∀ i (γ_i : Policy), Measurable γ_i →
        expectedPayoff fig1RegularGraph example1Params i γ_i
          (fun _ ↦ affineStrategy example1Weights example1Threshold) ≤
          expectedPayoff fig1RegularGraph example1Params i
            (fun y ↦ if y 0 ≤ g (y 1) then task1 else task2)
            (fun _ ↦ affineStrategy example1Weights example1Threshold)) := by
  have h := example1_switchingCurve_of_isRegularOfDegree fig1RegularGraph
    fig1RegularGraph_isRegularOfDegree
  rcases h with ⟨hρ, h0, hsm, hna, htop, _, hopt⟩
  rw [hρ] at h0 hsm hna htop hopt
  exact ⟨h0, hsm, hna, htop, hopt⟩

/-! ### Section 3: Population $L^2$ Affine Projection Operator $\mathcal{P}(g)$ -/

namespace GaussianGameParams

/-- Marginal variance `σ_2^2 + α_2^2` of the second-task observation `Y_2^{(i)}`. -/
def obs2Var (P : GaussianGameParams) : ℝ≥0 :=
  P.priorVar 1 + P.noiseVar 1

theorem obs2Var_def (P : GaussianGameParams) : P.obs2Var = P.priorVar 1 + P.noiseVar 1 := (rfl)

@[simp]
theorem coe_obs2Var (P : GaussianGameParams) :
    (P.obs2Var : ℝ) = P.σ 1 ^ 2 + P.α 1 ^ 2 := by
  rw [obs2Var_def, NNReal.coe_add, coe_priorVar, coe_noiseVar]

theorem obs2Var_pos (P : GaussianGameParams) : 0 < P.obs2Var :=
  add_pos (P.priorVar_pos 1) (P.noiseVar_pos 1)

theorem obs2Var_ne_zero (P : GaussianGameParams) : P.obs2Var ≠ 0 := P.obs2Var_pos.ne'

theorem coe_obs2Var_pos (P : GaussianGameParams) : (0 : ℝ) < (P.obs2Var : ℝ) :=
  NNReal.coe_pos.mpr P.obs2Var_pos

theorem coe_obs2Var_ne_zero (P : GaussianGameParams) : (P.obs2Var : ℝ) ≠ 0 :=
  P.coe_obs2Var_pos.ne'

/-- Marginal Gaussian law `N(0, σ_2^2 + α_2^2)` of the second-task observation `Y_2^{(i)}`. -/
def obs2Measure (P : GaussianGameParams) : Measure ℝ :=
  gaussianReal 0 P.obs2Var

theorem obs2Measure_def (P : GaussianGameParams) :
    P.obs2Measure = gaussianReal 0 P.obs2Var := (rfl)

instance instIsProbabilityMeasureObs2Measure (P : GaussianGameParams) :
    IsProbabilityMeasure P.obs2Measure := by
  rw [obs2Measure_def]
  infer_instance

/-- Bridge showing `P.obs2Measure` is the second-coordinate marginal of `P.obsMarginalMeasure`. -/
theorem obsMarginalMeasure_map_snd (P : GaussianGameParams) :
    P.obsMarginalMeasure.map (fun y : Fin 2 → ℝ ↦ y 1) = P.obs2Measure := by
  rw [obsMarginalMeasure_def, obs2Measure_def, obs2Var_def]
  exact (measurePreserving_eval (fun s ↦ gaussianReal 0 (P.priorVar s + P.noiseVar s)) 1).map_eq

@[simp]
theorem integral_id_obs2Measure (P : GaussianGameParams) :
    ∫ y₂, y₂ ∂P.obs2Measure = 0 := by
  rw [obs2Measure_def]
  exact integral_id_gaussianReal (μ := (0 : ℝ)) (v := P.obs2Var)

@[simp]
theorem integral_sq_obs2Measure (P : GaussianGameParams) :
    ∫ y₂, y₂ ^ 2 ∂P.obs2Measure = (P.obs2Var : ℝ) := by
  rw [obs2Measure_def]
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := P.obs2Var)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa only [sub_zero] using hvar

/-- Every measurable function `g : ℝ → ℝ` with linear growth `|g y| ≤ C_1 * |y| + C_2` belongs to
`L^2(P.obs2Measure)`. -/
theorem memLp_obs2Measure_of_linear_growth (P : GaussianGameParams) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g P.obs2Measure)
    (hlin : ∃ C₁ C₂ : ℝ, ∀ y : ℝ, |g y| ≤ C₁ * |y| + C₂) :
    MemLp g 2 P.obs2Measure := by
  rcases hlin with ⟨C₁, C₂, hC⟩
  have hid : MemLp (fun y : ℝ ↦ y) 2 P.obs2Measure := by
    rw [obs2Measure_def]
    exact memLp_id_gaussianReal 2
  have hbound : MemLp (fun y : ℝ ↦ |C₁| * |y| + |C₂|) 2 P.obs2Measure :=
    (hid.abs.const_mul |C₁|).add (memLp_const |C₂|)
  refine hbound.mono' hg_meas (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |g y| ≤ C₁ * |y| + C₂ := hC y
    _ ≤ |C₁| * |y| + |C₂| :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self C₁) (abs_nonneg y)) (le_abs_self C₂)

/-- When `0 < a 0` and `0 < ρ`, `P.switchingCurve a τ ρ` belongs to `L^2(P.obs2Measure)`. -/
theorem memLp_switchingCurve_obs2Measure (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    MemLp (P.switchingCurve a τ ρ) 2 P.obs2Measure := by
  refine P.memLp_obs2Measure_of_linear_growth
    (P.continuous_switchingCurve ha₀ τ hρ).aestronglyMeasurable
    ⟨|P.posteriorShrinkage 1 / P.posteriorShrinkage 0|,
      1 / (ρ * P.posteriorShrinkage 0), fun y₂ ↦ ?_⟩
  have hstrip := (P.abs_switchingCurve_sub_asymptotic_lt ha₀ τ hρ y₂).le
  have htri : |P.switchingCurve a τ ρ y₂| ≤
      |(P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * y₂| +
        |P.switchingCurve a τ ρ y₂ -
          (P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * y₂| := by
    simpa using abs_add_le
      ((P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * y₂)
      (P.switchingCurve a τ ρ y₂ -
        (P.posteriorShrinkage 1 / P.posteriorShrinkage 0) * y₂)
  rw [abs_mul] at htri
  linarith

/-- Population mean-squared affine approximation error
`E[(a_2 Y_2 + τ - g(Y_2))^2]` under `Y_2 ∼ N(0, σ_2^2 + α_2^2)`. -/
def populationProjError (P : GaussianGameParams) (g : ℝ → ℝ) (a₂ τ : ℝ) : ℝ :=
  ∫ y₂, (a₂ * y₂ + τ - g y₂) ^ 2 ∂P.obs2Measure

theorem populationProjError_def (P : GaussianGameParams) (g : ℝ → ℝ) (a₂ τ : ℝ) :
    P.populationProjError g a₂ τ =
      ∫ y₂, (a₂ * y₂ + τ - g y₂) ^ 2 ∂P.obs2Measure := (rfl)

/-- Bridge expressing `P.populationProjError g a₂ τ` directly as an expectation over
`P.obsMarginalMeasure` for `a.e.`-strongly measurable `g`. -/
theorem populationProjError_eq_integral_obsMarginalMeasure (P : GaussianGameParams) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g P.obs2Measure) (a₂ τ : ℝ) :
    P.populationProjError g a₂ τ =
      ∫ y : Fin 2 → ℝ, (a₂ * y 1 + τ - g (y 1)) ^ 2 ∂P.obsMarginalMeasure := by
  have hmeas : AEStronglyMeasurable (fun y₂ : ℝ ↦ (a₂ * y₂ + τ - g y₂) ^ 2)
      (P.obsMarginalMeasure.map (fun y : Fin 2 → ℝ ↦ y 1)) := by
    rw [P.obsMarginalMeasure_map_snd]
    exact (((aestronglyMeasurable_id.const_mul a₂).add
      aestronglyMeasurable_const).sub hg).pow 2
  rw [populationProjError_def, ← P.obsMarginalMeasure_map_snd,
    integral_map (measurable_pi_apply (1 : Fin 2)).aemeasurable hmeas]

/-- Population $L^2$ affine projection operator
`P(g) = (E[Y_2 g(Y_2)] / (σ_2^2 + α_2^2), E[g(Y_2)])`. -/
def populationAffineProj (P : GaussianGameParams) (g : ℝ → ℝ) : ℝ × ℝ :=
  ((∫ y₂, y₂ * g y₂ ∂P.obs2Measure) / (P.obs2Var : ℝ), ∫ y₂, g y₂ ∂P.obs2Measure)

theorem populationAffineProj_def (P : GaussianGameParams) (g : ℝ → ℝ) :
    P.populationAffineProj g =
      ((∫ y₂, y₂ * g y₂ ∂P.obs2Measure) / (P.obs2Var : ℝ), ∫ y₂, g y₂ ∂P.obs2Measure) := (rfl)

theorem populationAffineProj_fst (P : GaussianGameParams) (g : ℝ → ℝ) :
    (P.populationAffineProj g).1 =
      (∫ y₂, y₂ * g y₂ ∂P.obs2Measure) / (P.obs2Var : ℝ) := (rfl)

theorem populationAffineProj_snd (P : GaussianGameParams) (g : ℝ → ℝ) :
    (P.populationAffineProj g).2 = ∫ y₂, g y₂ ∂P.obs2Measure := (rfl)

/-- Exact Pythagorean decomposition of the population $L^2$ projection error for `g ∈ L^2`. -/
theorem populationProjError_eq_add_sq (P : GaussianGameParams) {g : ℝ → ℝ}
    (hg : MemLp g 2 P.obs2Measure) (a₂ τ : ℝ) :
    P.populationProjError g a₂ τ =
      P.populationProjError g (P.populationAffineProj g).1 (P.populationAffineProj g).2 +
        (P.obs2Var : ℝ) * (a₂ - (P.populationAffineProj g).1) ^ 2 +
        (τ - (P.populationAffineProj g).2) ^ 2 := by
  let a₂_star : ℝ := (P.populationAffineProj g).1
  let τ_star : ℝ := (P.populationAffineProj g).2
  have hid2 : MemLp (fun y : ℝ ↦ y) 2 P.obs2Measure := by
    rw [obs2Measure_def]
    exact memLp_id_gaussianReal 2
  have hint_g : Integrable g P.obs2Measure := hg.integrable one_le_two
  have hint_yg : Integrable (fun y : ℝ ↦ y * g y) P.obs2Measure := hid2.integrable_mul hg
  have hint_y : Integrable (fun y : ℝ ↦ y) P.obs2Measure := hid2.integrable one_le_two
  have hint_y2 : Integrable (fun y : ℝ ↦ y ^ 2) P.obs2Measure := hid2.integrable_sq
  have hint_star : Integrable (fun y : ℝ ↦ (a₂_star * y + τ_star - g y) ^ 2) P.obs2Measure :=
    (((hid2.const_mul a₂_star).add (memLp_const τ_star)).sub hg).integrable_sq
  have hpoint : (fun y : ℝ ↦ (a₂ * y + τ - g y) ^ 2) =
      fun y : ℝ ↦ (a₂_star * y + τ_star - g y) ^ 2 +
        (((a₂ ^ 2 - a₂_star ^ 2) * y ^ 2 + (τ ^ 2 - τ_star ^ 2)) +
          ((2 * (a₂ * τ - a₂_star * τ_star) * y - 2 * (a₂ - a₂_star) * (y * g y)) -
            2 * (τ - τ_star) * g y)) := by
    ext y; ring
  have hint_part1 : Integrable
      (fun y : ℝ ↦ (a₂ ^ 2 - a₂_star ^ 2) * y ^ 2 + (τ ^ 2 - τ_star ^ 2)) P.obs2Measure :=
    (hint_y2.const_mul _).add (integrable_const _)
  have hint_sub1 : Integrable
      (fun y : ℝ ↦ 2 * (a₂ * τ - a₂_star * τ_star) * y - 2 * (a₂ - a₂_star) * (y * g y))
      P.obs2Measure :=
    (hint_y.const_mul _).sub (hint_yg.const_mul _)
  have hint_part2 : Integrable
      (fun y : ℝ ↦ (2 * (a₂ * τ - a₂_star * τ_star) * y - 2 * (a₂ - a₂_star) * (y * g y)) -
        2 * (τ - τ_star) * g y) P.obs2Measure :=
    hint_sub1.sub (hint_g.const_mul _)
  have hint_part12 : Integrable
      (fun y : ℝ ↦ ((a₂ ^ 2 - a₂_star ^ 2) * y ^ 2 + (τ ^ 2 - τ_star ^ 2)) +
        ((2 * (a₂ * τ - a₂_star * τ_star) * y - 2 * (a₂ - a₂_star) * (y * g y)) -
          2 * (τ - τ_star) * g y)) P.obs2Measure :=
    hint_part1.add hint_part2
  rw [populationProjError_def, hpoint, integral_add hint_star hint_part12,
    integral_add hint_part1 hint_part2,
    integral_add (hint_y2.const_mul _) (integrable_const _),
    integral_sub hint_sub1 (hint_g.const_mul _),
    integral_sub (hint_y.const_mul _) (hint_yg.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul,
    P.integral_sq_obs2Measure, P.integral_id_obs2Measure]
  have hy_g_eq : ∫ y₂, y₂ * g y₂ ∂P.obs2Measure = a₂_star * (P.obs2Var : ℝ) := by
    dsimp [a₂_star]
    rw [populationAffineProj_fst]
    exact (div_mul_cancel₀ _ P.coe_obs2Var_ne_zero).symm
  have hg_eq : ∫ y₂, g y₂ ∂P.obs2Measure = τ_star := rfl
  rw [hy_g_eq, hg_eq]
  change P.populationProjError g a₂_star τ_star + _ = _
  ring

/-- Global optimality of `P.populationAffineProj g` for `P.populationProjError g a₂ τ`. -/
theorem populationProjError_populationAffineProj_le (P : GaussianGameParams) {g : ℝ → ℝ}
    (hg : MemLp g 2 P.obs2Measure) (a₂ τ : ℝ) :
    P.populationProjError g (P.populationAffineProj g).1 (P.populationAffineProj g).2 ≤
      P.populationProjError g a₂ τ := by
  rw [P.populationProjError_eq_add_sq hg a₂ τ]
  have h1 : 0 ≤ (P.obs2Var : ℝ) * (a₂ - (P.populationAffineProj g).1) ^ 2 := by positivity
  have h2 : 0 ≤ (τ - (P.populationAffineProj g).2) ^ 2 := sq_nonneg _
  linarith

/-- Uniqueness of the population $L^2$ affine projection `P.populationAffineProj g`. -/
theorem populationProjError_eq_iff (P : GaussianGameParams) {g : ℝ → ℝ}
    (hg : MemLp g 2 P.obs2Measure) (a₂ τ : ℝ) :
    P.populationProjError g a₂ τ =
      P.populationProjError g (P.populationAffineProj g).1 (P.populationAffineProj g).2 ↔
      (a₂, τ) = P.populationAffineProj g := by
  rw [P.populationProjError_eq_add_sq hg a₂ τ]
  have hv : 0 < (P.obs2Var : ℝ) := P.coe_obs2Var_pos
  constructor
  · intro h
    have hsum : (P.obs2Var : ℝ) * (a₂ - (P.populationAffineProj g).1) ^ 2 +
        (τ - (P.populationAffineProj g).2) ^ 2 = 0 := by linarith
    have h1_nonneg : 0 ≤ (P.obs2Var : ℝ) * (a₂ - (P.populationAffineProj g).1) ^ 2 := by positivity
    have h2_nonneg : 0 ≤ (τ - (P.populationAffineProj g).2) ^ 2 := sq_nonneg _
    have ha₂ : a₂ = (P.populationAffineProj g).1 := by
      have hsq : (a₂ - (P.populationAffineProj g).1) ^ 2 = 0 := by nlinarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hτ : τ = (P.populationAffineProj g).2 := by
      have hsq : (τ - (P.populationAffineProj g).2) ^ 2 = 0 := by linarith
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact Prod.ext ha₂ hτ
  · intro h
    rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    ring

/-- The population $L^2$ affine projection minimizes `populationProjError` for `switchingCurve`. -/
theorem populationProjError_switchingCurve_le (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (τ₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (a₂ τ : ℝ) :
    P.populationProjError (P.switchingCurve a τ₀ ρ)
      (P.populationAffineProj (P.switchingCurve a τ₀ ρ)).1
      (P.populationAffineProj (P.switchingCurve a τ₀ ρ)).2 ≤
      P.populationProjError (P.switchingCurve a τ₀ ρ) a₂ τ :=
  P.populationProjError_populationAffineProj_le
    (P.memLp_switchingCurve_obs2Measure ha₀ τ₀ hρ) a₂ τ

/-- For any strictly increasing `g ∈ L^2(P.obs2Measure)`, the population $L^2$ fitted slope
`(P.populationAffineProj g).1` is strictly positive. -/
theorem populationAffineProj_fst_pos_of_strictMono (P : GaussianGameParams) {g : ℝ → ℝ}
    (hg : MemLp g 2 P.obs2Measure) (hg_mono : StrictMono g) :
    0 < (P.populationAffineProj g).1 := by
  have hid2 : MemLp (fun y : ℝ ↦ y) 2 P.obs2Measure := by
    rw [obs2Measure_def]
    exact memLp_id_gaussianReal 2
  have hint_yg : Integrable (fun y : ℝ ↦ y * g y) P.obs2Measure := hid2.integrable_mul hg
  have hint_yg0 : Integrable (fun y : ℝ ↦ g 0 * y) P.obs2Measure :=
    (hid2.integrable one_le_two).const_mul (g 0)
  have hint_sub : Integrable (fun y : ℝ ↦ y * (g y - g 0)) P.obs2Measure := by
    rw [show (fun y : ℝ ↦ y * (g y - g 0)) = fun y ↦ y * g y - g 0 * y from funext fun y ↦ by
      ring]
    exact hint_yg.sub hint_yg0
  have hint_ind : Integrable ((Ioc (1 : ℝ) 2).indicator fun _ ↦ g 1 - g 0) P.obs2Measure :=
    (integrable_const _).indicator measurableSet_Ioc
  have hle_pt : ∀ y : ℝ, (Ioc (1 : ℝ) 2).indicator (fun _ ↦ g 1 - g 0) y ≤ y * (g y - g 0) := by
    intro y
    by_cases hy : y ∈ Ioc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hy]
      have hy1 : 1 < y := hy.1
      have h01 : 0 < g 1 - g 0 := sub_pos.mpr (hg_mono zero_lt_one)
      have hgy : g 1 - g 0 ≤ g y - g 0 := sub_le_sub_right (hg_mono.monotone hy1.le) (g 0)
      nlinarith
    · rw [Set.indicator_of_notMem hy]
      rcases le_total y 0 with hy0 | hy0
      · exact mul_nonneg_of_nonpos_of_nonpos hy0 (sub_nonpos.mpr (hg_mono.monotone hy0))
      · exact mul_nonneg hy0 (sub_nonneg.mpr (hg_mono.monotone hy0))
  have hm_pos : 0 < P.obs2Measure.real (Ioc (1 : ℝ) 2) := by
    have hunion : Iic (1 : ℝ) ∪ Ioc 1 2 = Iic 2 := Iic_union_Ioc_eq_Iic (by norm_num)
    have hdisj : Disjoint (Iic (1 : ℝ)) (Ioc (1 : ℝ) 2) :=
      Set.disjoint_iff.mpr fun x ⟨h1, h2, _⟩ ↦ not_lt_of_ge h1 h2
    have hadd := measureReal_union (μ := P.obs2Measure) hdisj measurableSet_Ioc
    rw [hunion, ← cdf_eq_real, ← cdf_eq_real] at hadd
    have hlt : cdf P.obs2Measure 1 < cdf P.obs2Measure 2 := by
      rw [obs2Measure_def]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 P.obs2Var_ne_zero
        (by norm_num : (1 : ℝ) < 2)
    linarith
  have hind_val :
      ∫ y, (Ioc (1 : ℝ) 2).indicator (fun _ ↦ g 1 - g 0) y ∂P.obs2Measure =
        (g 1 - g 0) * P.obs2Measure.real (Ioc (1 : ℝ) 2) := by
    rw [integral_indicator measurableSet_Ioc, integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply' measurableSet_Ioc, Set.univ_inter, ← Measure.real_def, mul_comm]
  have hpos_int : 0 < ∫ y, y * g y ∂P.obs2Measure := by
    have heq : ∫ y, y * (g y - g 0) ∂P.obs2Measure = ∫ y, y * g y ∂P.obs2Measure := by
      rw [show (fun y : ℝ ↦ y * (g y - g 0)) = fun y ↦ y * g y - g 0 * y from funext fun y ↦ by
        ring, integral_sub hint_yg hint_yg0, integral_const_mul, P.integral_id_obs2Measure,
        mul_zero, sub_zero]
    rw [← heq]
    have hmono := integral_mono hint_ind hint_sub hle_pt
    rw [hind_val] at hmono
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr (hg_mono zero_lt_one)) hm_pos) hmono
  rw [populationAffineProj_fst]
  exact div_pos hpos_int P.coe_obs2Var_pos

/-- Under the Theorem 2 hypotheses (`0 < a 0`, `a 1 < 0`, `0 < ρ`), the population $L^2$ fitted
slope `(P.populationAffineProj (P.switchingCurve a τ ρ)).1` is strictly positive. -/
theorem populationAffineProj_switchingCurve_fst_pos (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (P.populationAffineProj (P.switchingCurve a τ ρ)).1 :=
  P.populationAffineProj_fst_pos_of_strictMono (P.memLp_switchingCurve_obs2Measure ha₀ τ hρ)
    (P.strictMono_switchingCurve ha₀ ha₁ τ hρ)

end GaussianGameParams

/-! ### Section 4: Empirical $L^2$ Projection Built on `SimpleOLS` and Algorithm 1 -/

/-- Empirical mean-squared affine approximation error
`(1 / M) * ∑_{m=1}^M (a_2 y_2(m) + τ - g(y_2(m)))^2` over a dataset `y₂ : Fin M → ℝ`. -/
def empiricalProjError {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) (a₂ τ : ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (a₂ * y₂ m + τ - g (y₂ m)) ^ 2

theorem empiricalProjError_def {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) (a₂ τ : ℝ) :
    empiricalProjError y₂ g a₂ τ =
      (1 / (M : ℝ)) * ∑ m : Fin M, (a₂ * y₂ m + τ - g (y₂ m)) ^ 2 := (rfl)

/-- Empirical $L^2$ affine projection operator `P̂(g) = (â_2, τ̂)` defined directly via
`ProbabilityTheory.olsSlope` and `ProbabilityTheory.olsIntercept` from `SimpleOLS`. -/
def empiricalAffineProj {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) : ℝ × ℝ :=
  (olsSlope y₂ (g ∘ y₂), olsIntercept y₂ (g ∘ y₂))

theorem empiricalAffineProj_def {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) :
    empiricalAffineProj y₂ g = (olsSlope y₂ (g ∘ y₂), olsIntercept y₂ (g ∘ y₂)) := (rfl)

theorem empiricalAffineProj_fst {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) :
    (empiricalAffineProj y₂ g).1 = olsSlope y₂ (g ∘ y₂) := (rfl)

theorem empiricalAffineProj_snd {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) :
    (empiricalAffineProj y₂ g).2 = olsIntercept y₂ (g ∘ y₂) := (rfl)

/-- Exact bridge relating `empiricalProjError` at `empiricalAffineProj y₂ g` to `olsRSS`. -/
theorem empiricalProjError_eq_olsRSS {M : ℕ} (y₂ : Fin M → ℝ) (g : ℝ → ℝ) :
    empiricalProjError y₂ g (empiricalAffineProj y₂ g).1 (empiricalAffineProj y₂ g).2 =
      (1 / (M : ℝ)) * olsRSS y₂ (g ∘ y₂) := by
  rw [empiricalProjError_def, olsRSS_def]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [olsResidual_apply, olsFitted_apply, olsPredict_apply, empiricalAffineProj_fst,
    empiricalAffineProj_snd]
  dsimp only [Function.comp_apply]
  ring

/-- Global optimality of `empiricalAffineProj y₂ g` for `empiricalProjError y₂ g a₂ τ` over any
dataset `y₂ : Fin M → ℝ` with `0 < M`, using `olsRSS_le_sum_sq_affine`. -/
theorem empiricalProjError_empiricalAffineProj_le {M : ℕ} (hM : 0 < M)
    (y₂ : Fin M → ℝ) (g : ℝ → ℝ) (a₂ τ : ℝ) :
    empiricalProjError y₂ g (empiricalAffineProj y₂ g).1 (empiricalAffineProj y₂ g).2 ≤
      empiricalProjError y₂ g a₂ τ := by
  rcases eq_or_lt_of_le (sampleVariance_nonneg y₂) with hvar0 | hvar
  · have hconst : ∀ m n : Fin M, y₂ m = y₂ n := (sampleVariance_eq_zero_iff y₂).mp hvar0.symm
    let m₀ : Fin M := ⟨0, hM⟩
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hmean_g : sampleMean (g ∘ y₂) = g (y₂ m₀) := by
      rw [sampleMean_apply, Fintype.card_fin]
      have hsum : ∑ m : Fin M, (g ∘ y₂) m = (M : ℝ) * g (y₂ m₀) := by
        simp_rw [Function.comp_apply, fun m ↦ hconst m m₀]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hsum, mul_div_cancel_left₀ _ hMR]
    have hf1 : (empiricalAffineProj y₂ g).1 = 0 := by
      rw [empiricalAffineProj_fst, olsSlope_def, ← hvar0, div_zero]
    have hf2 : (empiricalAffineProj y₂ g).2 = g (y₂ m₀) := by
      rw [empiricalAffineProj_snd, olsIntercept_def, olsSlope_def, ← hvar0, div_zero, zero_mul,
        sub_zero, hmean_g]
    have hzero :
        empiricalProjError y₂ g (empiricalAffineProj y₂ g).1 (empiricalAffineProj y₂ g).2 = 0 := by
      rw [empiricalProjError_def, hf1, hf2]
      have hs : ∑ m : Fin M, (0 * y₂ m + g (y₂ m₀) - g (y₂ m)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by rw [hconst m m₀]; ring
      rw [hs, mul_zero]
    rw [hzero, empiricalProjError_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [empiricalProjError_eq_olsRSS, empiricalProjError_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hrhs : ∑ m : Fin M, (a₂ * y₂ m + τ - g (y₂ m)) ^ 2 =
        ∑ m : Fin M, ((g ∘ y₂) m - (τ + a₂ * y₂ m)) ^ 2 :=
      Finset.sum_congr rfl fun m _ ↦ by dsimp only [Function.comp_apply]; ring
    rw [hrhs]
    exact olsRSS_le_sum_sq_affine hvar (g ∘ y₂) τ a₂

/-- Exact uniqueness of `empiricalAffineProj y₂ g` whenever `0 < sampleVariance y₂`. -/
theorem empiricalProjError_eq_iff {M : ℕ} {y₂ : Fin M → ℝ} (hy₂ : 0 < sampleVariance y₂)
    (g : ℝ → ℝ) (a₂ τ : ℝ) :
    empiricalProjError y₂ g a₂ τ =
      empiricalProjError y₂ g (empiricalAffineProj y₂ g).1 (empiricalAffineProj y₂ g).2 ↔
      (a₂, τ) = empiricalAffineProj y₂ g := by
  have hM : 0 < M := by
    obtain ⟨m, _, _⟩ := (sampleVariance_pos_iff y₂).mp hy₂
    exact Fin.pos m
  have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  rw [empiricalProjError_eq_olsRSS, empiricalProjError_def,
    mul_eq_mul_left_iff, or_iff_left hinv_pos.ne']
  have hlhs : ∑ m : Fin M, (a₂ * y₂ m + τ - g (y₂ m)) ^ 2 =
      ∑ m : Fin M, ((g ∘ y₂) m - (τ + a₂ * y₂ m)) ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by dsimp only [Function.comp_apply]; ring
  rw [hlhs, eq_comm, olsRSS_eq_sum_sq_affine_iff hy₂ (g ∘ y₂) τ a₂,
    Prod.ext_iff, empiricalAffineProj_fst, empiricalAffineProj_snd, and_comm]

/-- For any strictly increasing `g` and dataset `y₂` with `0 < sampleVariance y₂`, the OLS fitted
slope `(empiricalAffineProj y₂ g).1 = olsSlope y₂ (g ∘ y₂)` is strictly positive. -/
theorem empiricalAffineProj_fst_pos_of_strictMono {M : ℕ} {y₂ : Fin M → ℝ}
    (hy₂ : 0 < sampleVariance y₂) {g : ℝ → ℝ} (hg_mono : StrictMono g) :
    0 < (empiricalAffineProj y₂ g).1 := by
  obtain ⟨i, j, hij⟩ := (sampleVariance_pos_iff y₂).mp hy₂
  have hM : 0 < M := Fin.pos i
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnonneg : ∀ m n : Fin M, 0 ≤ (y₂ m - y₂ n) * (g (y₂ m) - g (y₂ n)) := fun m n ↦ by
    rcases le_total (y₂ m) (y₂ n) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (hg_mono.monotone h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hg_mono.monotone h))
  have hij_pos : 0 < (y₂ i - y₂ j) * (g (y₂ i) - g (y₂ j)) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (hg_mono h))
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (hg_mono h))
  have hinner_pos : 0 < ∑ n : Fin M, (y₂ i - y₂ n) * (g (y₂ i) - g (y₂ n)) :=
    lt_of_lt_of_le hij_pos (Finset.single_le_sum (fun n _ ↦ hnonneg i n) (Finset.mem_univ j))
  have hdouble_pos : 0 < ∑ m : Fin M, ∑ n : Fin M, (y₂ m - y₂ n) * (g (y₂ m) - g (y₂ n)) :=
    lt_of_lt_of_le hinner_pos
      (Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun n _ ↦ hnonneg m n) (Finset.mem_univ i))
  have hid : ∑ m : Fin M, ∑ n : Fin M, (y₂ m - y₂ n) * (g (y₂ m) - g (y₂ n)) =
      2 * (M : ℝ) * ∑ m : Fin M, centerVec y₂ m * centerVec (g ∘ y₂) m := by
    have hpt : ∀ m n : Fin M, (y₂ m - y₂ n) * (g (y₂ m) - g (y₂ n)) =
        centerVec y₂ m * centerVec (g ∘ y₂) m + centerVec y₂ n * centerVec (g ∘ y₂) n -
          centerVec y₂ m * centerVec (g ∘ y₂) n - centerVec y₂ n * centerVec (g ∘ y₂) m :=
      fun m n ↦ by
        rw [centerVec_apply, centerVec_apply, centerVec_apply, centerVec_apply]
        dsimp only [Function.comp_apply]
        ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_centerVec, mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, sub_zero]
    ring
  rw [hid] at hdouble_pos
  have hcov_pos : 0 < ∑ m : Fin M, centerVec y₂ m * centerVec (g ∘ y₂) m :=
    pos_of_mul_pos_right hdouble_pos (by positivity)
  have hvar_pos : 0 < ∑ m : Fin M, centerVec y₂ m ^ 2 := by
    have h := mul_pos hMR hy₂
    rw [sampleVariance_def, sampleCentralMoment_eq_sum_centerVec, Fintype.card_fin,
      mul_div_cancel₀ _ hMR.ne'] at h
    exact h
  rw [empiricalAffineProj_fst, olsSlope_eq_sum_centerVec_div]
  exact div_pos hcov_pos hvar_pos

/-- Under the Theorem 2 hypotheses (`0 < a 0`, `a 1 < 0`, `0 < ρ`) and `0 < sampleVariance y₂`,
the empirical OLS slope `(empiricalAffineProj y₂ (P.switchingCurve a τ ρ)).1` is strictly
positive. -/
theorem empiricalAffineProj_switchingCurve_fst_pos (P : GaussianGameParams)
    {a : Fin 2 → ℝ} (ha₀ : 0 < a 0) (ha₁ : a 1 < 0) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {M : ℕ} {y₂ : Fin M → ℝ} (hy₂ : 0 < sampleVariance y₂) :
    0 < (empiricalAffineProj y₂ (P.switchingCurve a τ ρ)).1 :=
  empiricalAffineProj_fst_pos_of_strictMono hy₂ (P.strictMono_switchingCurve ha₀ ha₁ τ hρ)

/-- Literal Equation (53) step `(a_2, τ) ↦ P̂(g_{(a_2, τ)})` of Algorithm 1. -/
def printedAlgorithm1Step {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  empiricalAffineProj y₂ (P.switchingCurve ![1, p.1] p.2 ρ)

theorem printedAlgorithm1Step_def {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p : ℝ × ℝ) :
    printedAlgorithm1Step P ρ y₂ p =
      empiricalAffineProj y₂ (P.switchingCurve ![1, p.1] p.2 ρ) := (rfl)

/-- Every step of `printedAlgorithm1Step` minimizes the literal Equation (53) squared error. -/
theorem empiricalProjError_printedAlgorithm1Step_le {M : ℕ} (hM : 0 < M)
    (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ) (p : ℝ × ℝ) (a₂ τ : ℝ) :
    empiricalProjError y₂ (P.switchingCurve ![1, p.1] p.2 ρ)
      (printedAlgorithm1Step P ρ y₂ p).1 (printedAlgorithm1Step P ρ y₂ p).2 ≤
      empiricalProjError y₂ (P.switchingCurve ![1, p.1] p.2 ρ) a₂ τ :=
  empiricalProjError_empiricalAffineProj_le hM y₂ (P.switchingCurve ![1, p.1] p.2 ρ) a₂ τ

/-- Counterexample showing the Algorithm 1 / Equation (53) sign discrepancy: starting from a valid
negative slope `p = (-2, 0)` on Example 1 with dataset `y₂ = ![0, 1]`, the literal Equation (53)
update `printedAlgorithm1Step` immediately produces a strictly positive slope `a_2' > 0`, whereas
Algorithm 1 initializes and maintains `a_2 < 0` in `affineStrategy ![1, a_2] τ`. -/
theorem printedAlgorithm1Step_sign_counterexample :
    let y₂ : Fin 2 → ℝ := ![0, 1]
    (-2 : ℝ) < 0 ∧
      0 < sampleVariance y₂ ∧
      0 < (printedAlgorithm1Step example1Params example1Density y₂ (-2, 0)).1 := by
  intro y₂
  have hvar : 0 < sampleVariance y₂ :=
    (sampleVariance_pos_iff y₂).mpr ⟨0, 1, by simp [y₂]⟩
  refine ⟨by norm_num, hvar, ?_⟩
  rw [printedAlgorithm1Step_def]
  exact empiricalAffineProj_switchingCurve_fst_pos example1Params
    (by simp : (0 : ℝ) < (![1, -2] : Fin 2 → ℝ) 0)
    (by simp : (![1, -2] : Fin 2 → ℝ) 1 < 0)
    0 example1Density_pos hvar

/-- Sign-consistent iterative Algorithm 1 update: since `affineStrategy ![1, a_2'] τ'` selects
`task1` iff `y_1 ≤ (-a_2') y_2 + τ'`, matching `(-a_2') y_2 + τ' ≈ g(y_2)` negates the fitted OLS
slope so `a_2' < 0` is preserved across iterations. -/
def algorithm1Step {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  let fit := empiricalAffineProj y₂ (P.switchingCurve ![1, p.1] p.2 ρ)
  (-fit.1, fit.2)

theorem algorithm1Step_def {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p : ℝ × ℝ) :
    algorithm1Step P ρ y₂ p =
      (-(empiricalAffineProj y₂ (P.switchingCurve ![1, p.1] p.2 ρ)).1,
        (empiricalAffineProj y₂ (P.switchingCurve ![1, p.1] p.2 ρ)).2) := (rfl)

/-- `k`-step trajectory of the sign-consistent Algorithm 1 iteration starting from `p₀`. -/
def algorithm1Iter {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p₀ : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  (algorithm1Step P ρ y₂)^[k] p₀

@[simp]
theorem algorithm1Iter_zero {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p₀ : ℝ × ℝ) : algorithm1Iter P ρ y₂ p₀ 0 = p₀ := (rfl)

theorem algorithm1Iter_succ {M : ℕ} (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ)
    (p₀ : ℝ × ℝ) (k : ℕ) :
    algorithm1Iter P ρ y₂ p₀ (k + 1) = algorithm1Step P ρ y₂ (algorithm1Iter P ρ y₂ p₀ k) :=
  Function.iterate_succ_apply' (algorithm1Step P ρ y₂) k p₀

/-- One-step sign invariance of `algorithm1Step`: whenever `p.1 < 0`, `0 < ρ`, and
`0 < sampleVariance y₂`, the updated slope `(algorithm1Step P ρ y₂ p).1` stays strictly
negative. -/
theorem algorithm1Step_invariant (P : GaussianGameParams) {ρ : ℝ} (hρ : 0 < ρ)
    {M : ℕ} {y₂ : Fin M → ℝ} (hy₂ : 0 < sampleVariance y₂) {p : ℝ × ℝ} (hp : p.1 < 0) :
    (algorithm1Step P ρ y₂ p).1 < 0 := by
  rw [algorithm1Step_def]
  exact neg_lt_zero.mpr (empiricalAffineProj_switchingCurve_fst_pos P
    (by simp : (0 : ℝ) < (![1, p.1] : Fin 2 → ℝ) 0)
    (by simpa using hp : (![1, p.1] : Fin 2 → ℝ) 1 < 0) p.2 hρ hy₂)

/-- Multi-step sign invariance of Algorithm 1: starting from `p₀.1 < 0` with `0 < ρ` and
`0 < sampleVariance y₂`, every iterate `(algorithm1Iter P ρ y₂ p₀ k).1` satisfies `< 0`. -/
theorem algorithm1Iter_invariant (P : GaussianGameParams) {ρ : ℝ} (hρ : 0 < ρ)
    {M : ℕ} {y₂ : Fin M → ℝ} (hy₂ : 0 < sampleVariance y₂) {p₀ : ℝ × ℝ} (hp₀ : p₀.1 < 0)
    (k : ℕ) : (algorithm1Iter P ρ y₂ p₀ k).1 < 0 := by
  induction k with
  | zero => exact hp₀
  | succ k ih =>
    rw [algorithm1Iter_succ]
    exact algorithm1Step_invariant P hρ hy₂ ih

/-- Optimality of the sign-consistent update `algorithm1Step` for the affine boundary
`y_1 + a_2' y_2 ≤ τ'` (i.e. `y_1 ≤ (-a_2') y_2 + τ' ≈ g_p(y_2)`). -/
theorem empiricalProjError_neg_algorithm1Step_le {M : ℕ} (hM : 0 < M)
    (P : GaussianGameParams) (ρ : ℝ) (y₂ : Fin M → ℝ) (p : ℝ × ℝ) (a₂ τ : ℝ) :
    empiricalProjError y₂ (P.switchingCurve ![1, p.1] p.2 ρ)
      (-(algorithm1Step P ρ y₂ p).1) (algorithm1Step P ρ y₂ p).2 ≤
      empiricalProjError y₂ (P.switchingCurve ![1, p.1] p.2 ρ) (-a₂) τ := by
  rw [algorithm1Step_def, neg_neg]
  exact empiricalProjError_empiricalAffineProj_le hM y₂
    (P.switchingCurve ![1, p.1] p.2 ρ) (-a₂) τ

end Papers.arxiv_2212_10968
