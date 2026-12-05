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

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2212_10968.AffineBeliefs
public import Papers.arxiv_2212_10968.BimatrixGame
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Diffuse Gaussian Prior Limits and Theorem 1 Bayesian Nash Equilibrium

This module formalizes the diffuse Gaussian prior asymptotic regime (`σ_1, σ_2 → ∞`), the diffuse
best-response margin `diffuseMargin` together with its 2D Fréchet derivative (Equation (35)),
strict directional monotonicity and sign characterizations, diffuse BNE optimality bridged to
`GameTheory.IsNashEquilibriumOn`, and finite-variance `expectedPayoff` Theorem 1 equilibrium and
asymptotic `ε`-BNE theorems for Yi Wei and Marcos M. Vasconcelos, *Strategic multi-task
coordination over regular networks of robots with limited computation and communication
capabilities* (`arXiv:2212.10968v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10968.posteriorShrinkage_tendsto_one`, `posteriorVarReal_tendsto_noiseVar`,
  `affinePosteriorVarReal_tendsto_one`, `diffuseMinBelief`, `diffuseMinBelief_eq_stdNormalCdf`,
  `affineBelief_minStrategy_tendsto_diffuseMinBelief`: Diffuse limits (`σ_t → +∞`, Eq. (28)).
* `Papers.arxiv_2212_10968.diffuseMargin`, `printedDiffuseMargin`,
  `printedDiffuseMargin_neg_of_pos_density`, `diffuseBestResponse`, `diagonalObsSet`,
  `diffuseMargin_eq_zero_of_mem_diagonalObsSet`: Diffuse margin, Eq. (32) comparison, and locus `L`.
* `Papers.arxiv_2212_10968.diffuseMarginSlope`, `diffuseMarginSlope_eq_stdNormalPdf`,
  `diffuseMarginSlope_pos`, `hasFDerivAt_diffuseMargin`, `hasDerivAt_diffuseMargin_coord0`,
  `hasDerivAt_diffuseMargin_coord1`: 2D Fréchet derivative and partial derivatives (Eq. (35)).
* `Papers.arxiv_2212_10968.diffuseMargin_gt_of_sub_lt`, `diffuseMargin_eq_of_sub_eq`,
  `diffuseMargin_pos_iff`, `diffuseMargin_nonneg_iff`, `diffuseMargin_neg_iff`,
  `diffuseMargin_nonpos_iff`, `diffuseMargin_eq_zero_iff`, `diffuseBestResponse_eq_minStrategy`,
  `diffuseCondPayoff`, `diffuseCondPayoff_le_minStrategy`, `diffuseExpectedPayoffGain`,
  `IsDiffuseBayesianNashEquilibrium`, `isDiffuseBayesianNashEquilibrium_iff_isNashEquilibriumOn`,
  `isDiffuseBayesianNashEquilibrium_minProfile`: Sign laws and diffuse BNE of `minProfile N`.
* `Papers.arxiv_2212_10968.isBayesianNashEquilibrium_minProfile_of_eq`,
  `fig1RegularGraph_isBayesianNashEquilibrium_minProfile`,
  `isEpsBayesianNashEquilibrium_minProfile_tendsto_zero`: Exact `expectedPayoff` BNE under equal
  shrinkage, `fig1RegularGraph` witness, and asymptotic `ε`-BNE as `σ_0, σ_1 → +∞` (Theorem 1).

## Source correspondence

* Section III-B, Theorem 1 (`MTGG.tex` lines 322–331) & Section V, Equations (28), (32)–(40)
  (`MTGG.tex` lines 430–505): all declarations above.

## Formalization Notes

* Equation (32) (`MTGG.tex` lines 463–465) prints `-(ρ / 2) * (y_2 - y_1)` instead of
  `-(ρ / 2) * (y_1 - y_2)`; `printedDiffuseMargin_neg_of_pos_density` gives a counterexample for
  all `ρ > 0`, while `diffuseMargin` matches Equations (27) and (35).
* `MTGG.tex` line 504 writes `F(y) < 0` on `{y | y_1 ≥ y_2}`; `diffuseMargin_neg_iff` and
  `diffuseMargin_eq_zero_iff` record strict negativity on `y_2 < y_1` and vanishing on `y_1 = y_2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

/-! ### Section 1: Diffuse Gaussian Prior Limits (Equation (28)) -/

/-- In the diffuse Gaussian prior limit `σ_t → +∞` with fixed observation noise `α_t`, the
posterior shrinkage factor `d_t = σ_t^2 / (α_t^2 + σ_t^2)` converges to `1`. -/
theorem posteriorShrinkage_tendsto_one {ι : Type*} {l : Filter ι}
    (P : ι → GaussianGameParams) {α : Fin 2 → ℝ} (t : Fin 2)
    (hα : ∀ k, (P k).α t = α t)
    (hσ : Tendsto (fun k ↦ (P k).σ t) l atTop) :
    Tendsto (fun k ↦ (P k).posteriorShrinkage t) l (𝓝 1) := by
  have hσ2 : Tendsto (fun k ↦ (P k).σ t ^ 2) l atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hσ
  have hdiv : Tendsto (fun k ↦ α t ^ 2 / (α t ^ 2 + (P k).σ t ^ 2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left l (α t ^ 2) hσ2)
  have hsub : Tendsto (fun k ↦ 1 - α t ^ 2 / (α t ^ 2 + (P k).σ t ^ 2)) l (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  refine hsub.congr fun k ↦ ?_
  have hpos : 0 < α t ^ 2 + (P k).σ t ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ((P k).hσ t))
  rw [GaussianGameParams.posteriorShrinkage_def, hα k, one_sub_div hpos.ne']
  ring

/-- In the diffuse Gaussian prior limit `σ_t → +∞` with fixed observation noise `α_t`, the
posterior variance `σ̃_t^2 = (α_t^2 * σ_t^2) / (α_t^2 + σ_t^2)` converges to `α_t^2`. -/
theorem posteriorVarReal_tendsto_noiseVar {ι : Type*} {l : Filter ι}
    (P : ι → GaussianGameParams) {α : Fin 2 → ℝ} (t : Fin 2)
    (hα : ∀ k, (P k).α t = α t)
    (hσ : Tendsto (fun k ↦ (P k).σ t) l atTop) :
    Tendsto (fun k ↦ (P k).posteriorVarReal t) l (𝓝 (α t ^ 2)) := by
  have hmul := (posteriorShrinkage_tendsto_one P t hα hσ).const_mul (α t ^ 2)
  rw [mul_one] at hmul
  refine hmul.congr fun k ↦ ?_
  rw [GaussianGameParams.posteriorVarReal_def, GaussianGameParams.posteriorShrinkage_def, hα k,
    mul_div_assoc]

/-- In the diffuse Gaussian prior limit `σ_1, σ_2 → +∞` with fixed observation noise `α_1, α_2 > 0`,
the variance `affinePosteriorVarReal lam` of `W_j` converges to `1` for every nonzero weight vector
`lam ≠ 0`. -/
theorem affinePosteriorVarReal_tendsto_one {ι : Type*} {l : Filter ι}
    (P : ι → GaussianGameParams) {α : Fin 2 → ℝ} (hα_pos : ∀ t, 0 < α t)
    (hα : ∀ k t, (P k).α t = α t)
    (hσ : ∀ t, Tendsto (fun k ↦ (P k).σ t) l atTop)
    {lam : Fin 2 → ℝ} (hlam : lam ≠ 0) :
    Tendsto (fun k ↦ (P k).affinePosteriorVarReal lam) l (𝓝 1) := by
  have hden_pos : 0 < (lam 0 * α 0) ^ 2 + (lam 1 * α 1) ^ 2 := by
    have hne : lam 0 ≠ 0 ∨ lam 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hlam (funext fun t ↦ by fin_cases t <;> simp [h])
    rcases hne with h0 | h1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero h0 (hα_pos 0).ne'))
        (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (mul_ne_zero h1 (hα_pos 1).ne'))
  have hv0 := (posteriorVarReal_tendsto_noiseVar P 0 (fun k ↦ hα k 0) (hσ 0)).const_mul (lam 0 ^ 2)
  have hv1 := (posteriorVarReal_tendsto_noiseVar P 1 (fun k ↦ hα k 1) (hσ 1)).const_mul (lam 1 ^ 2)
  have hnum := (hv0.add hv1).div_const ((lam 0 * α 0) ^ 2 + (lam 1 * α 1) ^ 2)
  have hlim : (lam 0 ^ 2 * α 0 ^ 2 + lam 1 ^ 2 * α 1 ^ 2) /
      ((lam 0 * α 0) ^ 2 + (lam 1 * α 1) ^ 2) = 1 := by
    rw [show lam 0 ^ 2 * α 0 ^ 2 + lam 1 ^ 2 * α 1 ^ 2 =
        (lam 0 * α 0) ^ 2 + (lam 1 * α 1) ^ 2 by ring, div_self hden_pos.ne']
  rw [hlim] at hnum
  refine hnum.congr fun k ↦ ?_
  rw [GaussianGameParams.affinePosteriorVarReal_def]
  simp_rw [hα k 0, hα k 1, mul_pow, (P k).sq_posteriorStdDev]

/-- Diffuse belief `E[Φ((y_2 - y_1) / √(α_1^2 + α_2^2) - W)]` with `W ∼ N(0, 1)` on the action of
a neighbor using `minStrategy` (`a_1 = 1, a_2 = -1, τ = 0`) in the diffuse Gaussian prior limit. -/
def diffuseMinBelief (α : Fin 2 → ℝ) (y : Fin 2 → ℝ) : ℝ :=
  ∫ w, stdNormalCdf ((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2) - w) ∂gaussianReal 0 1

theorem diffuseMinBelief_def (α : Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    diffuseMinBelief α y =
      ∫ w, stdNormalCdf ((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2) - w) ∂gaussianReal 0 1 := (rfl)

/-- Closed-form Gaussian CDF evaluation of `diffuseMinBelief`:
`diffuseMinBelief α y = Φ((y_2 - y_1) / √(2 * (α_1^2 + α_2^2)))`. -/
theorem diffuseMinBelief_eq_stdNormalCdf (α : Fin 2 → ℝ) (y : Fin 2 → ℝ) :
    diffuseMinBelief α y = stdNormalCdf ((y 1 - y 0) / √(2 * (α 0 ^ 2 + α 1 ^ 2))) := by
  rw [diffuseMinBelief_def, integral_stdNormalCdf_sub_gaussianReal]
  simp only [NNReal.coe_one, div_div,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ α 0 ^ 2 + α 1 ^ 2)]
  ring_nf

/-- In the diffuse Gaussian prior limit `σ_1, σ_2 → +∞`, the belief
`(P k).affineBelief ![1, -1] 0 y` under `minStrategy` converges to `diffuseMinBelief α y`. -/
theorem affineBelief_minStrategy_tendsto_diffuseMinBelief {ι : Type*} {l : Filter ι}
    (P : ι → GaussianGameParams) {α : Fin 2 → ℝ} (hα_pos : ∀ t, 0 < α t)
    (hα : ∀ k t, (P k).α t = α t)
    (hσ : ∀ t, Tendsto (fun k ↦ (P k).σ t) l atTop) (y : Fin 2 → ℝ) :
    Tendsto (fun k ↦ (P k).affineBelief ![1, -1] 0 y) l (𝓝 (diffuseMinBelief α y)) := by
  have hlam : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have : (![1, -1] : Fin 2 → ℝ) 0 = 0 := congrFun h 0
    norm_num at this
  have hd0 := posteriorShrinkage_tendsto_one P 0 (fun k ↦ hα k 0) (hσ 0)
  have hd1 := posteriorShrinkage_tendsto_one P 1 (fun k ↦ hα k 1) (hσ 1)
  have hvar := affinePosteriorVarReal_tendsto_one P hα_pos hα hσ hlam
  have harg : Tendsto (fun k ↦ (P k).affineBeliefArg ![1, -1] 0 y) l
      (𝓝 ((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2))) := by
    have hnum : Tendsto
        (fun k ↦ (0 - (P k).posteriorShrinkage 0 * 1 * y 0 -
          (P k).posteriorShrinkage 1 * (-1) * y 1)) l
        (𝓝 (0 - 1 * 1 * y 0 - 1 * (-1) * y 1)) :=
      (tendsto_const_nhds.sub ((hd0.mul_const 1).mul_const (y 0))).sub
        ((hd1.mul_const (-1)).mul_const (y 1))
    have h1 := hnum.div_const (√(α 0 ^ 2 + α 1 ^ 2))
    rw [show 0 - 1 * 1 * y 0 - 1 * (-1) * y 1 = y 1 - y 0 by ring] at h1
    refine h1.congr fun k ↦ ?_
    simp [GaussianGameParams.affineBeliefArg_def, GaussianGameParams.affineNoiseScale_def,
      hα k 0, hα k 1]
  have hrad : Tendsto (fun k ↦ √(1 + (P k).affinePosteriorVarReal ![1, -1])) l (𝓝 (√(1 + 1))) :=
    (tendsto_const_nhds.add hvar).sqrt
  have hcdf := (continuous_stdNormalCdf.tendsto _).comp (harg.div hrad (by positivity))
  have hlim_eq :
      stdNormalCdf (((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2)) / √(1 + 1)) = diffuseMinBelief α y := by
    rw [diffuseMinBelief_eq_stdNormalCdf]
    congr 1
    rw [div_div, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ α 0 ^ 2 + α 1 ^ 2)]
    ring_nf
  rw [← hlim_eq]
  exact hcdf.congr fun k ↦ (affineBelief_eq_stdNormalCdf (P k) ![1, -1] 0 y).symm

/-! ### Section 2: Diffuse Margin Function, Equation (32) Comparison, and Diagonal Locus -/

/-- Diffuse best-response margin function
`F(y) = E[Φ((y_2 - y_1) / √(α_1^2 + α_2^2) - W)] - 1 / 2 - (ρ / 2) * (y_1 - y_2)`,
obtained by taking the diffuse prior limit `d_1, d_2 → 1` of the regular-graph homogeneous
best-response inequality. -/
def diffuseMargin (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  diffuseMinBelief α y - 1 / 2 - (ρ / 2) * (y 0 - y 1)

theorem diffuseMargin_def (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) :
    diffuseMargin α ρ y = diffuseMinBelief α y - 1 / 2 - (ρ / 2) * (y 0 - y 1) := (rfl)

/-- Closed-form expression for `diffuseMargin` in terms of `stdNormalCdf`:
`F(y) = Φ((y_2 - y_1) / √(2 * (α_1^2 + α_2^2))) - 1 / 2 + (ρ / 2) * (y_2 - y_1)`. -/
theorem diffuseMargin_eq_stdNormalCdf (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) :
    diffuseMargin α ρ y =
      stdNormalCdf ((y 1 - y 0) / √(2 * (α 0 ^ 2 + α 1 ^ 2))) - 1 / 2 +
        (ρ / 2) * (y 1 - y 0) := by
  rw [diffuseMargin_def, diffuseMinBelief_eq_stdNormalCdf]
  ring

/-- Literal printed Equation (32) variant of the diffuse margin function where the linear bias
term has the opposite sign `-(ρ / 2) * (y_2 - y_1)` instead of `-(ρ / 2) * (y_1 - y_2)`. -/
def printedDiffuseMargin (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  diffuseMinBelief α y - 1 / 2 - (ρ / 2) * (y 1 - y 0)

theorem printedDiffuseMargin_def (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) :
    printedDiffuseMargin α ρ y =
      diffuseMinBelief α y - 1 / 2 - (ρ / 2) * (y 1 - y 0) := (rfl)

/-- Counterexample demonstrating the sign discrepancy for `printedDiffuseMargin`: for any positive
graph density `ρ > 0`, at `y = [0, 2 / ρ]^T` we have `y_1 = 0 < 2 / ρ = y_2`, yet
`printedDiffuseMargin α ρ ![0, 2 / ρ] < 0`. -/
theorem printedDiffuseMargin_neg_of_pos_density (α : Fin 2 → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    (![0, 2 / ρ] : Fin 2 → ℝ) 0 < (![0, 2 / ρ] : Fin 2 → ℝ) 1 ∧
      printedDiffuseMargin α ρ ![0, 2 / ρ] < 0 := by
  refine ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; positivity, ?_⟩
  rw [printedDiffuseMargin_def, diffuseMinBelief_eq_stdNormalCdf]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  have h1 : (ρ / 2) * (2 / ρ) = 1 := by field_simp [hρ.ne']
  linarith [stdNormalCdf_lt_one ((2 / ρ) / √(2 * (α 0 ^ 2 + α 1 ^ 2)))]

/-- Diffuse best-response policy `BR_i(y)`: chooses `task1` if `0 ≤ diffuseMargin α ρ y`, and
`task2` otherwise. -/
def diffuseBestResponse (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) : TaskId :=
  if 0 ≤ diffuseMargin α ρ y then task1 else task2

theorem diffuseBestResponse_def (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) :
    diffuseBestResponse α ρ y = if 0 ≤ diffuseMargin α ρ y then task1 else task2 := (rfl)

/-- The diagonal observation locus `L = {y ∈ ℝ^2 | y_1 = y_2}`. -/
def diagonalObsSet : Set (Fin 2 → ℝ) := {y | y 0 = y 1}

theorem diagonalObsSet_def : diagonalObsSet = {y : Fin 2 → ℝ | y 0 = y 1} := (rfl)

@[simp]
theorem mem_diagonalObsSet_iff (y : Fin 2 → ℝ) : y ∈ diagonalObsSet ↔ y 0 = y 1 := Iff.rfl

/-- On the diagonal `L = {y ∈ ℝ^2 | y_1 = y_2}`, `diffuseMargin α ρ y = 0` because
`E[Φ(-W)] = E[Φ(W)] = 1 / 2`. -/
theorem diffuseMargin_eq_zero_of_mem_diagonalObsSet (α : Fin 2 → ℝ) (ρ : ℝ) {y : Fin 2 → ℝ}
    (hy : y ∈ diagonalObsSet) : diffuseMargin α ρ y = 0 := by
  have hy01 : y 0 = y 1 := hy
  simp only [diffuseMargin_def, diffuseMinBelief_def, hy01, sub_self, zero_div, zero_sub,
    integral_stdNormalCdf_neg_gaussianReal, mul_zero]

/-- On the diagonal `L`, `printedDiffuseMargin` also vanishes and agrees with `diffuseMargin`. -/
theorem printedDiffuseMargin_eq_zero_of_mem_diagonalObsSet (α : Fin 2 → ℝ) (ρ : ℝ)
    {y : Fin 2 → ℝ} (hy : y ∈ diagonalObsSet) : printedDiffuseMargin α ρ y = 0 := by
  have hy01 : y 0 = y 1 := hy
  simp only [printedDiffuseMargin_def, diffuseMinBelief_def, hy01, sub_self, zero_div, zero_sub,
    integral_stdNormalCdf_neg_gaussianReal, mul_zero]

/-! ### Section 3: Gradient of `diffuseMargin` (Equation (35)) -/

/-- Positive gradient scalar
`δ(y) = E[exp(-((y_2 - y_1) / √(α_1^2 + α_2^2) - W)^2 / 2) / √(2π(α_1^2 + α_2^2))] + ρ / 2`
of `diffuseMargin`. -/
def diffuseMarginSlope (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) : ℝ :=
  (∫ w, Real.exp (-((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2) - w) ^ 2 / 2) /
      √(2 * π * (α 0 ^ 2 + α 1 ^ 2)) ∂gaussianReal 0 1) + ρ / 2

theorem diffuseMarginSlope_def (α : Fin 2 → ℝ) (ρ : ℝ) (y : Fin 2 → ℝ) :
    diffuseMarginSlope α ρ y =
      (∫ w, Real.exp (-((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2) - w) ^ 2 / 2) /
          √(2 * π * (α 0 ^ 2 + α 1 ^ 2)) ∂gaussianReal 0 1) + ρ / 2 := (rfl)

/-- Standard Gaussian density convolution integral:
`∫ w, φ(x - w) ∂N(0, 1) = φ(x / √2) / √2`. -/
theorem integral_stdNormalPdf_sub_gaussianReal_zero_one (x : ℝ) :
    ∫ w, stdNormalPdf (x - w) ∂gaussianReal 0 1 = stdNormalPdf (x / √2) / √2 := by
  simpa [one_add_one_eq_two] using integral_stdNormalPdf_sub_gaussianReal x 1

/-- Closed-form evaluation of `diffuseMarginSlope` in terms of `stdNormalPdf`:
`δ(y) = φ((y_2 - y_1) / √(2 * (α_1^2 + α_2^2))) / √(2 * (α_1^2 + α_2^2)) + ρ / 2`. -/
theorem diffuseMarginSlope_eq_stdNormalPdf {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    (ρ : ℝ) (y : Fin 2 → ℝ) :
    diffuseMarginSlope α ρ y =
      stdNormalPdf ((y 1 - y 0) / √(2 * (α 0 ^ 2 + α 1 ^ 2))) /
        √(2 * (α 0 ^ 2 + α 1 ^ 2)) + ρ / 2 := by
  have hsum : 0 < α 0 ^ 2 + α 1 ^ 2 := by have := sq_pos_of_pos (hα 0); positivity
  rw [diffuseMarginSlope_def]
  congr 1
  have hrewrite :
      (fun w : ℝ ↦ Real.exp (-((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2) - w) ^ 2 / 2) /
          √(2 * π * (α 0 ^ 2 + α 1 ^ 2))) =
        fun w : ℝ ↦ (√(α 0 ^ 2 + α 1 ^ 2))⁻¹ *
          stdNormalPdf ((y 1 - y 0) / √(α 0 ^ 2 + α 1 ^ 2) - w) := by
    funext w
    rw [stdNormalPdf_eq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
      div_eq_inv_mul, mul_inv, mul_comm (√(2 * π))⁻¹, mul_assoc, neg_div]
  have hsqrt : √(α 0 ^ 2 + α 1 ^ 2) * √2 = √(2 * (α 0 ^ 2 + α 1 ^ 2)) := by
    rw [← Real.sqrt_mul hsum.le, mul_comm]
  have hsqrt' : √2 * √(α 0 ^ 2 + α 1 ^ 2) = √(2 * (α 0 ^ 2 + α 1 ^ 2)) := by rw [mul_comm, hsqrt]
  rw [hrewrite, integral_const_mul, integral_stdNormalPdf_sub_gaussianReal_zero_one,
    div_div, hsqrt, inv_mul_eq_div, div_div, hsqrt']

/-- The gradient scalar `δ(y) = diffuseMarginSlope α ρ y` is strictly positive for all `y ∈ ℝ^2`
whenever `α_1, α_2 > 0` and `0 ≤ ρ`. -/
theorem diffuseMarginSlope_pos {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : Fin 2 → ℝ) : 0 < diffuseMarginSlope α ρ y := by
  rw [diffuseMarginSlope_eq_stdNormalPdf hα ρ y]
  have hsum : 0 < 2 * (α 0 ^ 2 + α 1 ^ 2) := by have := sq_pos_of_pos (hα 0); positivity
  have hpdf : 0 < stdNormalPdf ((y 1 - y 0) / √(2 * (α 0 ^ 2 + α 1 ^ 2))) := stdNormalPdf_pos _
  positivity

/-- Full 2D Fréchet derivative of `diffuseMargin` (Equation (35)):
`D(diffuseMargin α ρ)(y) = δ(y) • (-proj 0 + proj 1)`. -/
theorem hasFDerivAt_diffuseMargin {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    (ρ : ℝ) (y : Fin 2 → ℝ) :
    HasFDerivAt (diffuseMargin α ρ)
      (diffuseMarginSlope α ρ y •
        ((-ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) +
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)) y := by
  let c : ℝ := √(2 * (α 0 ^ 2 + α 1 ^ 2))
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ :=
    (-ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) +
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
  let g : ℝ → ℝ := fun u ↦ stdNormalCdf (u / c) - 1 / 2 + (ρ / 2) * u
  have hcomp : diffuseMargin α ρ = g ∘ L := by
    funext x
    rw [diffuseMargin_eq_stdNormalCdf]
    simp [L, g, c, sub_eq_neg_add]
  have hcdf : HasDerivAt (fun u : ℝ ↦ stdNormalCdf (u / c))
      (stdNormalPdf (L y / c) * (1 / c)) (L y) :=
    (hasDerivAt_stdNormalCdf (L y / c)).comp (L y) ((hasDerivAt_id' (L y)).div_const c)
  have hlin : HasDerivAt (fun u : ℝ ↦ (ρ / 2) * u) (ρ / 2) (L y) := by
    simpa only [mul_one] using (hasDerivAt_id' (L y)).const_mul (ρ / 2)
  have hg : HasDerivAt g (stdNormalPdf (L y / c) / c + ρ / 2) (L y) := by
    convert (hcdf.sub_const (1 / 2)).add hlin using 1; ring
  have hslope : stdNormalPdf (L y / c) / c + ρ / 2 = diffuseMarginSlope α ρ y := by
    rw [diffuseMarginSlope_eq_stdNormalPdf hα ρ y]
    simp [L, c, sub_eq_neg_add]
  rw [hcomp, ← hslope]
  exact hg.comp_hasFDerivAt y L.hasFDerivAt

/-- Partial derivative of `diffuseMargin` with respect to the first coordinate `y_1`:
`∂F/∂y_1 (y) = -δ(y)`, derived from `hasFDerivAt_diffuseMargin`. -/
theorem hasDerivAt_diffuseMargin_coord0 {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    (ρ : ℝ) (y : Fin 2 → ℝ) :
    HasDerivAt (fun y₀ ↦ diffuseMargin α ρ ![y₀, y 1]) (-diffuseMarginSlope α ρ y) (y 0) := by
  let γ : ℝ → Fin 2 → ℝ := fun y₀ ↦ ![y₀, y 1]
  have hγ_eq : y = γ (y 0) := by ext t; fin_cases t <;> rfl
  have hγ : HasDerivAt γ ![1, 0] (y 0) := by
    rw [hasDerivAt_pi]; intro t; fin_cases t
    · simpa [γ] using hasDerivAt_id' (y 0)
    · simpa [γ] using hasDerivAt_const (y 0) (y 1)
  have hval :
      (diffuseMarginSlope α ρ y •
        ((-ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) +
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)) ![1, 0] =
        -diffuseMarginSlope α ρ y := by
    simp only [smul_apply, add_apply, neg_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, smul_eq_mul, mul_neg, mul_one]
  exact hval ▸ (hasFDerivAt_diffuseMargin hα ρ y).comp_hasDerivAt_of_eq (y 0) hγ hγ_eq

/-- Partial derivative of `diffuseMargin` with respect to the second coordinate `y_2`:
`∂F/∂y_2 (y) = +δ(y)`, derived from `hasFDerivAt_diffuseMargin`. -/
theorem hasDerivAt_diffuseMargin_coord1 {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    (ρ : ℝ) (y : Fin 2 → ℝ) :
    HasDerivAt (fun y₁ ↦ diffuseMargin α ρ ![y 0, y₁]) (diffuseMarginSlope α ρ y) (y 1) := by
  let γ : ℝ → Fin 2 → ℝ := fun y₁ ↦ ![y 0, y₁]
  have hγ_eq : y = γ (y 1) := by ext t; fin_cases t <;> rfl
  have hγ : HasDerivAt γ ![0, 1] (y 1) := by
    rw [hasDerivAt_pi]; intro t; fin_cases t
    · simpa [γ] using hasDerivAt_const (y 1) (y 0)
    · simpa [γ] using hasDerivAt_id' (y 1)
  have hval :
      (diffuseMarginSlope α ρ y •
        ((-ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) +
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1)) ![0, 1] =
        diffuseMarginSlope α ρ y := by
    simp only [smul_apply, add_apply, neg_apply, ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_add, smul_eq_mul, mul_one]
  exact hval ▸ (hasFDerivAt_diffuseMargin hα ρ y).comp_hasDerivAt_of_eq (y 1) hγ hγ_eq

/-! ### Section 4: Directional Monotonicity, Sign Characterizations, and Diffuse BNE -/

private theorem strictMono_diffuseMargin1D {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    StrictMono (fun u : ℝ ↦ stdNormalCdf (u / √(2 * (α 0 ^ 2 + α 1 ^ 2))) - 1 / 2 +
      (ρ / 2) * u) := by
  have hc : 0 < √(2 * (α 0 ^ 2 + α 1 ^ 2)) :=
    Real.sqrt_pos.mpr (by have := sq_pos_of_pos (hα 0); positivity)
  have h1 : StrictMono (fun u : ℝ ↦ stdNormalCdf (u / √(2 * (α 0 ^ 2 + α 1 ^ 2))) - 1 / 2) :=
    fun a b hab ↦ sub_lt_sub_right (strictMono_stdNormalCdf (div_lt_div_of_pos_right hab hc)) _
  exact h1.add_monotone (monotone_id.const_mul (by positivity))

/-- Strict monotonicity of `diffuseMargin` across lines parallel to the diagonal `L`: if
`y_1 - ȳ_1 < y_2 - ȳ_2`, then `F(ȳ) < F(y)`. -/
theorem diffuseMargin_gt_of_sub_lt {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {y y_bar : Fin 2 → ℝ} (h : y 0 - y_bar 0 < y 1 - y_bar 1) :
    diffuseMargin α ρ y_bar < diffuseMargin α ρ y := by
  rw [diffuseMargin_eq_stdNormalCdf, diffuseMargin_eq_stdNormalCdf]
  exact strictMono_diffuseMargin1D hα hρ (by linarith)

/-- Level-set invariance of `diffuseMargin` along lines parallel to the diagonal `L`: if
`y_2 - ȳ_2 = y_1 - ȳ_1`, then `F(y) = F(ȳ)`. -/
theorem diffuseMargin_eq_of_sub_eq (α : Fin 2 → ℝ) (ρ : ℝ) {y y_bar : Fin 2 → ℝ}
    (h : y 1 - y_bar 1 = y 0 - y_bar 0) : diffuseMargin α ρ y = diffuseMargin α ρ y_bar := by
  have hsub : y 1 - y 0 = y_bar 1 - y_bar 0 := by linarith
  rw [diffuseMargin_eq_stdNormalCdf, diffuseMargin_eq_stdNormalCdf, hsub]

/-- Global sign characterization of `diffuseMargin`: `0 < F(y) ↔ y_1 < y_2`. -/
theorem diffuseMargin_pos_iff {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : Fin 2 → ℝ) : 0 < diffuseMargin α ρ y ↔ y 0 < y 1 := by
  have h0 : diffuseMargin α ρ 0 = 0 := diffuseMargin_eq_zero_of_mem_diagonalObsSet α ρ rfl
  rw [← h0, diffuseMargin_eq_stdNormalCdf α ρ 0, diffuseMargin_eq_stdNormalCdf α ρ y,
    (strictMono_diffuseMargin1D hα hρ).lt_iff_lt]
  simp [sub_pos]

/-- Global sign characterization of `diffuseMargin`: `0 ≤ F(y) ↔ y_1 ≤ y_2`. -/
theorem diffuseMargin_nonneg_iff {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : Fin 2 → ℝ) : 0 ≤ diffuseMargin α ρ y ↔ y 0 ≤ y 1 := by
  have h0 : diffuseMargin α ρ 0 = 0 := diffuseMargin_eq_zero_of_mem_diagonalObsSet α ρ rfl
  rw [← h0, diffuseMargin_eq_stdNormalCdf α ρ 0, diffuseMargin_eq_stdNormalCdf α ρ y,
    (strictMono_diffuseMargin1D hα hρ).le_iff_le]
  simp [sub_nonneg]

/-- Global strict negative sign characterization of `diffuseMargin`: `F(y) < 0 ↔ y_2 < y_1`
(clarifying `MTGG.tex` line 504: strict `< 0` holds off the diagonal for `y_2 < y_1`, while
`F(y) = 0` on `y_1 = y_2`). -/
theorem diffuseMargin_neg_iff {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : Fin 2 → ℝ) : diffuseMargin α ρ y < 0 ↔ y 1 < y 0 := by
  rw [← not_le, diffuseMargin_nonneg_iff hα hρ, not_le]

/-- Global nonpositive sign characterization of `diffuseMargin`: `F(y) ≤ 0 ↔ y_2 ≤ y_1`. -/
theorem diffuseMargin_nonpos_iff {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : Fin 2 → ℝ) : diffuseMargin α ρ y ≤ 0 ↔ y 1 ≤ y 0 := by
  rw [← not_lt, diffuseMargin_pos_iff hα hρ, not_lt]

/-- Global zero locus characterization of `diffuseMargin`: `F(y) = 0 ↔ y_1 = y_2`. -/
theorem diffuseMargin_eq_zero_iff {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (y : Fin 2 → ℝ) : diffuseMargin α ρ y = 0 ↔ y 0 = y 1 := by
  rw [le_antisymm_iff, diffuseMargin_nonpos_iff hα hρ, diffuseMargin_nonneg_iff hα hρ,
    ← le_antisymm_iff, eq_comm]

/-- In the diffuse Gaussian prior limit (`α_1, α_2 > 0`, `0 ≤ ρ`), the diffuse best-response
policy `diffuseBestResponse α ρ` coincides identically with `minStrategy`. -/
theorem diffuseBestResponse_eq_minStrategy {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : diffuseBestResponse α ρ = minStrategy := by
  funext y
  rw [diffuseBestResponse_def, minStrategy_def]
  exact if_congr (diffuseMargin_nonneg_iff hα hρ y) rfl rfl

/-- Diffuse conditional expected utility of agent `i` for choosing action `a_i : TaskId` given
observation `y` when every opponent uses `minStrategy` in the diffuse Gaussian prior limit
(`d_1 = d_2 = 1`, `W ∼ N(0, 1)`). -/
def diffuseCondPayoff {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin 2 → ℝ) (i : Fin N) (a_i : TaskId) (y : Fin 2 → ℝ) : ℝ :=
  if a_i = task1 then
    condExpectedUtilityTask1 G i (fun _ ↦ diffuseMinBelief α y) y
  else
    condExpectedUtilityTask2 G i (fun _ ↦ diffuseMinBelief α y) y

theorem diffuseCondPayoff_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin 2 → ℝ) (i : Fin N) (a_i : TaskId) (y : Fin 2 → ℝ) :
    diffuseCondPayoff G α i a_i y =
      if a_i = task1 then
        condExpectedUtilityTask1 G i (fun _ ↦ diffuseMinBelief α y) y
      else
        condExpectedUtilityTask2 G i (fun _ ↦ diffuseMinBelief α y) y := (rfl)

/-- Exact difference between `task1` and `task2` diffuse conditional payoffs:
`diffuseCondPayoff G α i task1 y - diffuseCondPayoff G α i task2 y = 2 * F(y)` with
`ρ = |N_i| / N`. -/
theorem diffuseCondPayoff_task1_sub_task2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin 2 → ℝ) {i : Fin N} (hdeg : 0 < G.degree i) (y : Fin 2 → ℝ) :
    diffuseCondPayoff G α i task1 y - diffuseCondPayoff G α i task2 y =
      2 * diffuseMargin α ((G.degree i : ℝ) / (N : ℝ)) y := by
  have hd : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  simp only [diffuseCondPayoff_def, ↓reduceIte, task2_ne_task1,
    condExpectedUtilityTask1_sub_task2 G hdeg, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, diffuseMargin_def]
  field_simp

/-- Pointwise optimality of `minStrategy` in the diffuse Gaussian prior game: for every agent `i`
with `0 < G.degree i`, every observation `y ∈ ℝ^2`, and every action `a_i : TaskId`,
`diffuseCondPayoff G α i a_i y ≤ diffuseCondPayoff G α i (minStrategy y) y`. -/
theorem diffuseCondPayoff_le_minStrategy {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) {i : Fin N} (hdeg : 0 < G.degree i)
    (a_i : TaskId) (y : Fin 2 → ℝ) :
    diffuseCondPayoff G α i a_i y ≤ diffuseCondPayoff G α i (minStrategy y) y := by
  have hρ : 0 ≤ (G.degree i : ℝ) / (N : ℝ) := by positivity
  have hdiff := diffuseCondPayoff_task1_sub_task2 G α hdeg y
  by_cases hy : y 0 ≤ y 1
  · have hF := (diffuseMargin_nonneg_iff hα hρ y).mpr hy
    rw [(minStrategy_eq_task1_iff y).mpr hy]
    rcases eq_task1_or_eq_task2 a_i with rfl | rfl <;> linarith
  · have hy' : y 1 < y 0 := not_le.mp hy
    have hF := (diffuseMargin_neg_iff hα hρ y).mpr hy'
    rw [(minStrategy_eq_task2_iff y).mpr hy']
    rcases eq_task1_or_eq_task2 a_i with rfl | rfl <;> linarith

/-- Diffuse expected payoff gain of agent `i` using policy `γ_i` relative to `task2` under an
observation measure `μ_Y` when all neighbors follow `minStrategy`. -/
def diffuseExpectedPayoffGain {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin 2 → ℝ) (μ_Y : Measure (Fin 2 → ℝ)) (i : Fin N) (γ_i : Policy) : ℝ :=
  ∫ y, (diffuseCondPayoff G α i (γ_i y) y - diffuseCondPayoff G α i task2 y) ∂μ_Y

theorem diffuseExpectedPayoffGain_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin 2 → ℝ) (μ_Y : Measure (Fin 2 → ℝ)) (i : Fin N) (γ_i : Policy) :
    diffuseExpectedPayoffGain G α μ_Y i γ_i =
      ∫ y, (diffuseCondPayoff G α i (γ_i y) y - diffuseCondPayoff G α i task2 y) ∂μ_Y := (rfl)

/-- A strategy profile `Γ` is a diffuse Bayesian Nash Equilibrium against `minProfile N` under an
observation distribution `μ_Y` if every policy `Γ i` is measurable and no agent `i` can strictly
increase its diffuse expected payoff gain `diffuseExpectedPayoffGain G α μ_Y i ·` by unilaterally
deviating to another measurable policy `γ_i`. -/
def IsDiffuseBayesianNashEquilibrium {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (α : Fin 2 → ℝ) (μ_Y : Measure (Fin 2 → ℝ)) (Γ : StrategyProfile N) : Prop :=
  (∀ i, Measurable (Γ i)) ∧
    ∀ (i : Fin N) (γ_i : Policy), Measurable γ_i →
      diffuseExpectedPayoffGain G α μ_Y i γ_i ≤ diffuseExpectedPayoffGain G α μ_Y i (Γ i)

theorem isDiffuseBayesianNashEquilibrium_def {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (α : Fin 2 → ℝ) (μ_Y : Measure (Fin 2 → ℝ)) (Γ : StrategyProfile N) :
    IsDiffuseBayesianNashEquilibrium G α μ_Y Γ ↔
      (∀ i, Measurable (Γ i)) ∧
        ∀ (i : Fin N) (γ_i : Policy), Measurable γ_i →
          diffuseExpectedPayoffGain G α μ_Y i γ_i ≤
            diffuseExpectedPayoffGain G α μ_Y i (Γ i) := Iff.rfl

/-- Bridge identifying `IsDiffuseBayesianNashEquilibrium` with `GameTheory.IsNashEquilibriumOn`
over measurable coordination policies with payoff functional `diffuseExpectedPayoffGain`. -/
theorem isDiffuseBayesianNashEquilibrium_iff_isNashEquilibriumOn {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (α : Fin 2 → ℝ)
    (μ_Y : Measure (Fin 2 → ℝ)) (Γ : StrategyProfile N) :
    IsDiffuseBayesianNashEquilibrium G α μ_Y Γ ↔
      GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ {γ : Policy | Measurable γ})
        (fun i Γ' ↦ diffuseExpectedPayoffGain G α μ_Y i (Γ' i)) Γ := by
  rw [isDiffuseBayesianNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff]
  refine and_congr Iff.rfl ⟨fun h i γ hγ ↦ ?_, fun h i γ hγ ↦ ?_⟩
  · simpa only [Function.update_self] using h i γ hγ
  · simpa only [Function.update_self] using h i γ hγ

private theorem integrable_diffuseCondPayoff_sub_task2 {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (α : Fin 2 → ℝ)
    {μ_Y : Measure (Fin 2 → ℝ)} [IsFiniteMeasure μ_Y]
    (hμ : ∀ t, Integrable (fun y : Fin 2 → ℝ ↦ y t) μ_Y)
    {i : Fin N} (hdeg : 0 < G.degree i) {γ_i : Policy} (hγ : Measurable γ_i) :
    Integrable (fun y ↦ diffuseCondPayoff G α i (γ_i y) y -
      diffuseCondPayoff G α i task2 y) μ_Y := by
  have hcdf_int :
      Integrable (fun y : Fin 2 → ℝ ↦
        stdNormalCdf ((y 1 - y 0) / √(2 * (α 0 ^ 2 + α 1 ^ 2)))) μ_Y :=
    Integrable.of_mem_Icc 0 1 (measurable_stdNormalCdf.comp (by fun_prop)).aemeasurable
      (ae_of_all _ fun y ↦ ⟨stdNormalCdf_nonneg _, stdNormalCdf_le_one _⟩)
  have hdiff_int :
      Integrable (fun y : Fin 2 → ℝ ↦
        diffuseCondPayoff G α i task1 y - diffuseCondPayoff G α i task2 y) μ_Y := by
    simp_rw [diffuseCondPayoff_task1_sub_task2 G α hdeg, diffuseMargin_eq_stdNormalCdf]
    exact (((hcdf_int.sub (integrable_const (1 / 2))).add
      (((hμ 1).sub (hμ 0)).const_mul (((G.degree i : ℝ) / (N : ℝ)) / 2))).const_mul 2)
  have hind_eq :
      (fun y ↦ diffuseCondPayoff G α i (γ_i y) y - diffuseCondPayoff G α i task2 y) =
        {y : Fin 2 → ℝ | γ_i y = task1}.indicator
          (fun y ↦ diffuseCondPayoff G α i task1 y - diffuseCondPayoff G α i task2 y) := by
    funext y
    rcases eq_task1_or_eq_task2 (γ_i y) with h | h <;> simp [h]
  rw [hind_eq]
  exact hdiff_int.indicator (hγ (measurableSet_singleton task1))

/-- **Diffuse Gaussian Prior Bayesian Nash Equilibrium**: on any connected network with `1 < N`,
and any finite observation measure `μ_Y` with integrable coordinates, the minimum-measurement
strategy profile `γ^{min} = minProfile N` is a diffuse Bayesian Nash equilibrium. -/
theorem isDiffuseBayesianNashEquilibrium_minProfile {N : ℕ} (hN : 1 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t)
    {μ_Y : Measure (Fin 2 → ℝ)} [IsFiniteMeasure μ_Y]
    (hμ : ∀ t, Integrable (fun y : Fin 2 → ℝ ↦ y t) μ_Y) :
    IsDiffuseBayesianNashEquilibrium G α μ_Y (minProfile N) := by
  rw [isDiffuseBayesianNashEquilibrium_def]
  refine ⟨fun i ↦ by rw [minProfile_apply]; exact measurable_minStrategy, fun i γ_i hγ ↦ ?_⟩
  have hdeg : 0 < G.degree i := degree_pos_of_connected hN hG i
  rw [diffuseExpectedPayoffGain_def, diffuseExpectedPayoffGain_def, minProfile_apply]
  exact integral_mono (integrable_diffuseCondPayoff_sub_task2 G α hμ hdeg hγ)
    (integrable_diffuseCondPayoff_sub_task2 G α hμ hdeg measurable_minStrategy)
    fun y ↦ sub_le_sub_right (diffuseCondPayoff_le_minStrategy G hα hdeg (γ_i y) y) _

/-- Specialization of `isDiffuseBayesianNashEquilibrium_minProfile` to the Gaussian observation
marginal `P.obsMarginalMeasure`. -/
theorem isDiffuseBayesianNashEquilibrium_minProfile_obsMarginalMeasure {N : ℕ} (hN : 1 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    {α : Fin 2 → ℝ} (hα : ∀ t, 0 < α t) (P : GaussianGameParams) :
    IsDiffuseBayesianNashEquilibrium G α P.obsMarginalMeasure (minProfile N) :=
  isDiffuseBayesianNashEquilibrium_minProfile hN G hG hα (integrable_eval_obsMarginalMeasure P)

/-! ### Section 5: Finite-Variance `expectedPayoff` Theorem 1 Equilibrium Theorems -/

/-- **Exact BNE under Equal Posterior Shrinkage** (Theorem 1, finite-variance `expectedPayoff`):
for any `1 < N`, connected `K`-regular `G`, and `P : GaussianGameParams` with
`P.posteriorShrinkage 0 = P.posteriorShrinkage 1`, `minProfile N` is an exact Bayesian Nash
equilibrium of the true finite-variance game `expectedPayoff G P`. -/
theorem isBayesianNashEquilibrium_minProfile_of_eq {N K : ℕ} (hN : 1 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    (hreg : G.IsRegularOfDegree K) (P : GaussianGameParams)
    (hshrink : P.posteriorShrinkage 0 = P.posteriorShrinkage 1) :
    IsBayesianNashEquilibrium G P (minProfile N) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have hK : 0 < K := by
    rw [← hreg ⟨0, hN0⟩]
    exact degree_pos_of_connected hN hG ⟨0, hN0⟩
  have hlam0 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have : (![1, -1] : Fin 2 → ℝ) 0 = 0 := congrFun h 0
    norm_num at this
  have hc_pos :
      0 < P.affineNoiseScale ![1, -1] * √(1 + P.affinePosteriorVarReal ![1, -1]) := by
    have hs := P.affineNoiseScale_pos_of_ne_zero hlam0
    have hr : 0 < √(1 + P.affinePosteriorVarReal ![1, -1]) :=
      Real.sqrt_pos.mpr (by linarith [P.affinePosteriorVarReal_nonneg ![1, -1]])
    positivity
  have hbr_eq (i : Fin N) :
      affineBestResponse G P i (fun _ ↦ ![1, -1]) (fun _ ↦ 0) = minStrategy := by
    funext y
    rw [affineBestResponse_def, minStrategy_def]
    refine if_congr ?_ rfl rfl
    rw [bestResponse_regular_homogeneous_iff G hreg hK P i ![1, -1] 0 y,
      affineBelief_eq_stdNormalCdf, GaussianGameParams.affineBeliefArg_def]
    have harg :
        (0 - P.posteriorShrinkage 0 * (![1, -1] : Fin 2 → ℝ) 0 * y 0 -
            P.posteriorShrinkage 1 * (![1, -1] : Fin 2 → ℝ) 1 * y 1) /
            P.affineNoiseScale ![1, -1] / √(1 + P.affinePosteriorVarReal ![1, -1]) =
          P.posteriorShrinkage 0 * (y 1 - y 0) /
            (P.affineNoiseScale ![1, -1] * √(1 + P.affinePosteriorVarReal ![1, -1])) := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg, neg_mul]
      rw [← hshrink, div_div]; ring
    have hdiff : P.posteriorShrinkage 0 * y 0 - P.posteriorShrinkage 1 * y 1 =
        -(P.posteriorShrinkage 0 * (y 1 - y 0)) := by rw [← hshrink]; ring
    rw [harg, hdiff]
    have hd : 0 < P.posteriorShrinkage 0 := P.posteriorShrinkage_pos 0
    have hρ : 0 < graphDensity N K := graphDensity_pos hN0 hK
    constructor
    · intro hle
      by_contra hlt
      have hy : y 1 - y 0 < 0 := sub_neg.mpr (not_le.mp hlt)
      have hcdf_lt :
          stdNormalCdf (P.posteriorShrinkage 0 * (y 1 - y 0) /
            (P.affineNoiseScale ![1, -1] * √(1 + P.affinePosteriorVarReal ![1, -1]))) < 1 / 2 := by
        simpa only [stdNormalCdf_zero] using
          strictMono_stdNormalCdf (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd hy) hc_pos)
      have hlhs_gt :
          1 / 2 < 1 / 2 + (graphDensity N K / 2) * -(P.posteriorShrinkage 0 * (y 1 - y 0)) := by
        linarith [mul_pos (half_pos hρ) (neg_pos.mpr (mul_neg_of_pos_of_neg hd hy))]
      linarith
    · intro hy
      have hy0 : 0 ≤ y 1 - y 0 := sub_nonneg.mpr hy
      have hcdf_ge :
          1 / 2 ≤ stdNormalCdf (P.posteriorShrinkage 0 * (y 1 - y 0) /
            (P.affineNoiseScale ![1, -1] * √(1 + P.affinePosteriorVarReal ![1, -1]))) := by
        simpa only [stdNormalCdf_zero] using
          monotone_stdNormalCdf (div_nonneg (mul_nonneg hd.le hy0) hc_pos.le)
      have hlhs_le :
          1 / 2 + (graphDensity N K / 2) * -(P.posteriorShrinkage 0 * (y 1 - y 0)) ≤ 1 / 2 := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (half_pos hρ).le
          (neg_nonpos.mpr (mul_nonneg hd.le hy0))]
      linarith
  rw [isBayesianNashEquilibrium_def]
  refine ⟨fun j ↦ by rw [minProfile_apply]; exact measurable_minStrategy, fun i γ_i hγ ↦ ?_⟩
  have hprof : minProfile N = fun _ : Fin N ↦ affineStrategy (![1, -1] : Fin 2 → ℝ) 0 :=
    funext fun j ↦ by rw [minProfile_apply, minStrategy_eq_affineStrategy]
  have hlam : ∀ j ∈ G.neighborFinset i, (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun _ _ ↦ hlam0
  rw [minProfile_apply, hprof, ← hbr_eq i]
  exact expectedPayoff_le_affineBestResponse G P i hlam (fun _ ↦ 0) hγ

/-- Non-vacuity witness of `isBayesianNashEquilibrium_minProfile_of_eq` on `fig1RegularGraph`
(`N = 10`, `K = 4`) with `σ = ![1, 1]` and `α = ![1, 1]`. -/
theorem fig1RegularGraph_isBayesianNashEquilibrium_minProfile :
    IsBayesianNashEquilibrium fig1RegularGraph
      { σ := ![1, 1]
        α := ![1, 1]
        hσ := fun t ↦ by fin_cases t <;> norm_num
        hα := fun t ↦ by fin_cases t <;> norm_num } (minProfile 10) := by
  refine isBayesianNashEquilibrium_minProfile_of_eq (by decide : 1 < 10)
    fig1RegularGraph fig1RegularGraph_connected fig1RegularGraph_isRegularOfDegree _ ?_
  simp [GaussianGameParams.posteriorShrinkage_def]

private theorem abs_wedge_sub_le {d₀ d₁ y₀ y₁ : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁)
    (h : (y₁ < y₀ ∧ 0 ≤ d₁ * y₁ - d₀ * y₀) ∨ (y₀ ≤ y₁ ∧ d₁ * y₁ - d₀ * y₀ ≤ 0)) :
    |d₁ * y₁ - d₀ * y₀| ≤ |d₁ - d₀| * |y₀| ∧ |d₁ * y₁ - d₀ * y₀| ≤ |d₁ - d₀| * |y₁| := by
  rcases h with ⟨hy, hs⟩ | ⟨hy, hs⟩
  · have h0 : d₁ * y₁ - d₀ * y₀ ≤ (d₁ - d₀) * y₀ := by nlinarith
    have h1 : d₁ * y₁ - d₀ * y₀ ≤ (d₁ - d₀) * y₁ := by nlinarith
    rw [abs_of_nonneg hs]
    exact ⟨h0.trans ((le_abs_self _).trans_eq (abs_mul _ _)),
      h1.trans ((le_abs_self _).trans_eq (abs_mul _ _))⟩
  · have h0 : (d₁ - d₀) * y₀ ≤ d₁ * y₁ - d₀ * y₀ := by nlinarith
    have h1 : (d₁ - d₀) * y₁ ≤ d₁ * y₁ - d₀ * y₀ := by nlinarith
    rw [abs_of_nonpos hs]
    exact ⟨(neg_le_neg h0).trans ((neg_le_abs _).trans_eq (abs_mul _ _)),
      (neg_le_neg h1).trans ((neg_le_abs _).trans_eq (abs_mul _ _))⟩

private theorem integral_abs_gaussianReal_le_sqrt {v : ℝ≥0} (hv : 0 < (v : ℝ)) :
    ∫ x : ℝ, |x| ∂gaussianReal 0 v ≤ √(v : ℝ) := by
  have hsq_eq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ ↦ x) (by fun_prop),
      integral_id_gaussianReal] at hvar
    simpa only [sub_zero] using hvar
  have hint_abs : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hmono : ∫ x : ℝ, 2 * √(v : ℝ) * |x| ∂gaussianReal 0 v ≤
      ∫ x : ℝ, (x ^ 2 + (v : ℝ)) ∂gaussianReal 0 v := by
    refine integral_mono (hint_abs.const_mul _) (hint_sq.add (integrable_const _)) fun x ↦ ?_
    linarith [sq_nonneg (|x| - √(v : ℝ)), sq_abs x, Real.sq_sqrt hv.le]
  rw [integral_const_mul, integral_add hint_sq (integrable_const _), hsq_eq,
    integral_const, probReal_univ, one_smul] at hmono
  have hsqrt_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv
  have hdiv : ∫ x : ℝ, |x| ∂gaussianReal 0 v ≤ (v : ℝ) / √(v : ℝ) := by
    rw [le_div_iff₀ hsqrt_pos]; linarith
  exact hdiv.trans_eq (by rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hv.le])

private theorem integral_abs_eval_obsMarginalMeasure_le (P : GaussianGameParams) (t : Fin 2) :
    ∫ y : Fin 2 → ℝ, |y t| ∂P.obsMarginalMeasure ≤ √(P.α t ^ 2 + P.σ t ^ 2) := by
  have hmp : MeasurePreserving (fun y : Fin 2 → ℝ ↦ y t) P.obsMarginalMeasure
      (gaussianReal 0 (P.priorVar t + P.noiseVar t)) := by
    rw [GaussianGameParams.obsMarginalMeasure_def]
    exact measurePreserving_eval (fun s ↦ gaussianReal 0 (P.priorVar s + P.noiseVar s)) t
  have hmap_int : ∫ y : Fin 2 → ℝ, |y t| ∂P.obsMarginalMeasure =
      ∫ x : ℝ, |x| ∂gaussianReal 0 (P.priorVar t + P.noiseVar t) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
  rw [hmap_int]
  have hv_pos : 0 < ((P.priorVar t + P.noiseVar t : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_add, GaussianGameParams.coe_priorVar, GaussianGameParams.coe_noiseVar]
    have := sq_pos_of_pos (P.hα t); positivity
  simpa only [NNReal.coe_add, GaussianGameParams.coe_priorVar, GaussianGameParams.coe_noiseVar,
    add_comm (P.σ t ^ 2) (P.α t ^ 2)] using integral_abs_gaussianReal_le_sqrt hv_pos

private theorem expectedPayoff_sub_minStrategy_le {N K : ℕ} (hN : 1 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.Connected)
    (hreg : G.IsRegularOfDegree K) (P : GaussianGameParams) {α : Fin 2 → ℝ}
    (hα_pos : ∀ t, 0 < α t) (hα : ∀ t, P.α t = α t)
    (i : Fin N) {γ_i : Policy} (hγ : Measurable γ_i) :
    expectedPayoff G P i γ_i (minProfile N) - expectedPayoff G P i minStrategy (minProfile N) ≤
      (2 * (√(2 * π * (α 0 ^ 2 + α 1 ^ 2)))⁻¹ + graphDensity N K) *
        (α 0 ^ 2 / √(α 0 ^ 2 + P.σ 0 ^ 2) + α 1 ^ 2 / √(α 1 ^ 2 + P.σ 1 ^ 2)) := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have hK : 0 < K := by rw [← hreg ⟨0, hN0⟩]; exact degree_pos_of_connected hN hG ⟨0, hN0⟩
  have hlam0 : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have : (![1, -1] : Fin 2 → ℝ) 0 = 0 := congrFun h 0; norm_num at this
  let ρ : ℝ := graphDensity N K
  have hρ : 0 ≤ ρ := graphDensity_nonneg N K
  let a01 : ℝ := √(α 0 ^ 2 + α 1 ^ 2)
  have ha01 : 0 < a01 := Real.sqrt_pos.mpr (by have := sq_pos_of_pos (hα_pos 0); positivity)
  let C : ℝ := 2 * (√(2 * π * (α 0 ^ 2 + α 1 ^ 2)))⁻¹ + ρ
  have hC : 0 ≤ C := by positivity
  have hΓ : ∀ j ∈ G.neighborFinset i, Measurable (minProfile N j) := fun _ _ ↦ by
    rw [minProfile_apply]; exact measurable_minStrategy
  rw [expectedPayoff_eq_integral_obsMarginalMeasure G P i hγ hΓ,
    expectedPayoff_eq_integral_obsMarginalMeasure G P i measurable_minStrategy hΓ]
  let u1 (y : Fin 2 → ℝ) := condExpectedUtilityTask1 G i
    (fun j ↦ neighborBelief P (minProfile N j) y) (fun t ↦ P.posteriorMean t (y t))
  let u2 (y : Fin 2 → ℝ) := condExpectedUtilityTask2 G i
    (fun j ↦ neighborBelief P (minProfile N j) y) (fun t ↦ P.posteriorMean t (y t))
  have hint_branch (ψ : Policy) (hψ : Measurable ψ) :
      Integrable (fun y ↦ if ψ y = task1 then u1 y else u2 y) P.obsMarginalMeasure := by
    change Integrable ({y : Fin 2 → ℝ | ψ y = task1}.piecewise u1 u2) P.obsMarginalMeasure
    exact Integrable.piecewise (hψ (measurableSet_singleton task1)).nullMeasurableSet
      (integrable_condExpectedUtilityTask1 G P i hΓ).integrableOn
      (integrable_condExpectedUtilityTask2 G P i hΓ).integrableOn
  have hbranch1 := hint_branch γ_i hγ
  have hbranch2 := hint_branch minStrategy measurable_minStrategy
  rw [← integral_sub hbranch1 hbranch2]
  let d0 : ℝ := P.posteriorShrinkage 0
  let d1 : ℝ := P.posteriorShrinkage 1
  let c_P : ℝ := P.affineNoiseScale ![1, -1] * √(1 + P.affinePosteriorVarReal ![1, -1])
  have ha_eq : P.affineNoiseScale ![1, -1] = a01 := by
    rw [GaussianGameParams.affineNoiseScale_def, hα 0, hα 1]; simp [a01]
  have hc_ge : a01 ≤ c_P := by
    have hr_ge : 1 ≤ √(1 + P.affinePosteriorVarReal ![1, -1]) := by
      rw [Real.one_le_sqrt]; linarith [P.affinePosteriorVarReal_nonneg ![1, -1]]
    simpa only [c_P, ha_eq, mul_one] using mul_le_mul_of_nonneg_left hr_ge ha01.le
  have hc_pos : 0 < c_P := lt_of_lt_of_le ha01 hc_ge
  have hbel (j : Fin N) (y : Fin 2 → ℝ) :
      neighborBelief P (minProfile N j) y = stdNormalCdf ((d1 * y 1 - d0 * y 0) / c_P) := by
    rw [minProfile_apply, minStrategy_eq_affineStrategy,
      neighborBelief_affineStrategy_eq P hlam0 0 y, affineBelief_eq_stdNormalCdf,
      GaussianGameParams.affineBeliefArg_def]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg, neg_mul,
      c_P, d0, d1, div_div]
    ring
  have hu_diff (y : Fin 2 → ℝ) :
      u1 y - u2 y = 2 * (stdNormalCdf ((d1 * y 1 - d0 * y 0) / c_P) - 1 / 2 +
        (ρ / 2) * (d1 * y 1 - d0 * y 0)) := by
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    simp only [u1, u2, condExpectedUtilityTask1_sub_task2 G (degree_pos_of_connected hN hG i),
      hbel, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg i, nsmul_eq_mul,
      GaussianGameParams.posteriorMean_def, ρ, graphDensity_def]
    field_simp [hKR.ne']; ring
  have hc_const : (√(2 * π))⁻¹ / a01 = (√(2 * π * (α 0 ^ 2 + α 1 ^ 2)))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]; dsimp only [a01]; rw [← Real.sqrt_mul (by positivity)]
  have hs_bound (s : ℝ) : 2 * |stdNormalCdf (s / c_P) - 1 / 2| + ρ * |s| ≤ C * |s| := by
    have hcdf_lip : |stdNormalCdf (s / c_P) - 1 / 2| ≤ (√(2 * π))⁻¹ * (|s| / c_P) := by
      have h := abs_cdf_gaussianReal_sub_le (0 : ℝ) one_ne_zero (s / c_P) 0
      simpa only [← stdNormalCdf_def, stdNormalCdf_zero, NNReal.coe_one, mul_one,
        sub_zero, abs_div, abs_of_pos hc_pos] using h
    have h1 : |stdNormalCdf (s / c_P) - 1 / 2| ≤ (√(2 * π * (α 0 ^ 2 + α 1 ^ 2)))⁻¹ * |s| :=
      hcdf_lip.trans ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg s) ha01 hc_ge) (by positivity)).trans_eq
          (by rw [← hc_const]; ring))
    linarith [show C = 2 * (√(2 * π * (α 0 ^ 2 + α 1 ^ 2)))⁻¹ + ρ from rfl]
  have h_pt_bound (t : Fin 2) (y : Fin 2 → ℝ) :
      (if γ_i y = task1 then u1 y else u2 y) -
        (if minStrategy y = task1 then u1 y else u2 y) ≤ C * |d1 - d0| * |y t| := by
    have hrhs_nonneg : 0 ≤ C * |d1 - d0| * |y t| := by positivity
    set s : ℝ := d1 * y 1 - d0 * y 0
    have hwedge_le (hw : (y 1 < y 0 ∧ 0 ≤ s) ∨ (y 0 ≤ y 1 ∧ s ≤ 0)) :
        C * |s| ≤ C * |d1 - d0| * |y t| := by
      have hW := abs_wedge_sub_le (P.posteriorShrinkage_pos 0).le
        (P.posteriorShrinkage_pos 1).le hw
      have ht : |s| ≤ |d1 - d0| * |y t| := by fin_cases t <;> [exact hW.1; exact hW.2]
      exact (mul_le_mul_of_nonneg_left ht hC).trans_eq (by ring)
    rcases eq_task1_or_eq_task2 (γ_i y) with hγ1 | hγ2 <;> by_cases hy : y 0 ≤ y 1
    · simp [hγ1, (minStrategy_eq_task1_iff y).mpr hy, hrhs_nonneg]
    · have hy' : y 1 < y 0 := not_le.mp hy
      simp only [hγ1, (minStrategy_eq_task2_iff y).mpr hy', ↓reduceIte, task2_ne_task1, hu_diff y]
      by_cases hs : s ≤ 0
      · have hcdf : stdNormalCdf (s / c_P) ≤ 1 / 2 := by
          simpa only [stdNormalCdf_zero] using
            monotone_stdNormalCdf (div_nonpos_of_nonpos_of_nonneg hs hc_pos.le)
        have hlin : (ρ / 2) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
        linarith
      · have hlin : ρ * s ≤ ρ * |s| := mul_le_mul_of_nonneg_left (le_abs_self s) hρ
        have h1 : 2 * (stdNormalCdf (s / c_P) - 1 / 2 + (ρ / 2) * s) ≤
            2 * |stdNormalCdf (s / c_P) - 1 / 2| + ρ * |s| := by
          linarith [le_abs_self (stdNormalCdf (s / c_P) - 1 / 2)]
        exact h1.trans ((hs_bound s).trans (hwedge_le (Or.inl ⟨hy', (not_le.mp hs).le⟩)))
    · simp only [hγ2, (minStrategy_eq_task1_iff y).mpr hy, ↓reduceIte, task2_ne_task1,
        show u2 y - u1 y = -(u1 y - u2 y) by ring, hu_diff y]
      by_cases hs : 0 ≤ s
      · have hcdf : 1 / 2 ≤ stdNormalCdf (s / c_P) := by
          simpa only [stdNormalCdf_zero] using monotone_stdNormalCdf (div_nonneg hs hc_pos.le)
        have hlin : 0 ≤ (ρ / 2) * s := mul_nonneg (by positivity) hs
        linarith
      · have hlin : -(ρ * s) ≤ ρ * |s| := by
          simpa only [mul_neg] using mul_le_mul_of_nonneg_left (neg_le_abs s) hρ
        have h1 : -(2 * (stdNormalCdf (s / c_P) - 1 / 2 + (ρ / 2) * s)) ≤
            2 * |stdNormalCdf (s / c_P) - 1 / 2| + ρ * |s| := by
          linarith [neg_le_abs (stdNormalCdf (s / c_P) - 1 / 2)]
        exact h1.trans ((hs_bound s).trans (hwedge_le (Or.inr ⟨hy, (not_le.mp hs).le⟩)))
    · simp [hγ2, (minStrategy_eq_task2_iff y).mpr (not_le.mp hy), hrhs_nonneg]
  have hint_t (t : Fin 2) :
      (∫ y, ((if γ_i y = task1 then u1 y else u2 y) -
          (if minStrategy y = task1 then u1 y else u2 y)) ∂P.obsMarginalMeasure) ≤
        C * |d1 - d0| * √(α t ^ 2 + P.σ t ^ 2) := by
    have hmono := integral_mono (hbranch1.sub hbranch2)
      ((integrable_abs_eval_obsMarginalMeasure P t).const_mul _) (h_pt_bound t)
    rw [integral_const_mul] at hmono
    have hmoment := integral_abs_eval_obsMarginalMeasure_le P t
    rw [hα t] at hmoment
    exact hmono.trans (mul_le_mul_of_nonneg_left hmoment (by positivity))
  let v0 : ℝ := α 0 ^ 2 + P.σ 0 ^ 2
  let v1 : ℝ := α 1 ^ 2 + P.σ 1 ^ 2
  have hv0 : 0 < v0 := by have := sq_pos_of_pos (hα_pos 0); positivity
  have hv1 : 0 < v1 := by have := sq_pos_of_pos (hα_pos 1); positivity
  have hd_diff : |d1 - d0| ≤ α 0 ^ 2 / v0 + α 1 ^ 2 / v1 := by
    have h0 : 1 - d0 = α 0 ^ 2 / v0 := by
      dsimp only [d0, v0]
      rw [GaussianGameParams.posteriorShrinkage_def, hα 0, one_sub_div hv0.ne']; ring
    have h1 : 1 - d1 = α 1 ^ 2 / v1 := by
      dsimp only [d1, v1]
      rw [GaussianGameParams.posteriorShrinkage_def, hα 1, one_sub_div hv1.ne']; ring
    rw [show d1 - d0 = (1 - d0) - (1 - d1) by ring, h0, h1]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  have hmin_le : (∫ y, ((if γ_i y = task1 then u1 y else u2 y) -
        (if minStrategy y = task1 then u1 y else u2 y)) ∂P.obsMarginalMeasure) ≤
      C * (|d1 - d0| * min (√v0) (√v1)) := by
    rw [← mul_assoc]
    rcases le_total (√v0) (√v1) with hle | hle
    · simpa only [min_eq_left hle] using hint_t 0
    · simpa only [min_eq_right hle] using hint_t 1
  have hdiv_sqrt (a v : ℝ) (hv : 0 < v) : a / v * √v = a / √v := by
    have hs : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    rw [div_mul_eq_mul_div, div_eq_div_iff hv.ne' hs, mul_assoc, Real.mul_self_sqrt hv.le]
  have hmul : |d1 - d0| * min (√v0) (√v1) ≤ α 0 ^ 2 / √v0 + α 1 ^ 2 / √v1 := by
    calc |d1 - d0| * min (√v0) (√v1)
        ≤ (α 0 ^ 2 / v0 + α 1 ^ 2 / v1) * min (√v0) (√v1) :=
          mul_le_mul_of_nonneg_right hd_diff (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = α 0 ^ 2 / v0 * min (√v0) (√v1) + α 1 ^ 2 / v1 * min (√v0) (√v1) := by ring
      _ ≤ α 0 ^ 2 / v0 * √v0 + α 1 ^ 2 / v1 * √v1 := by
          gcongr <;> [exact min_le_left _ _; exact min_le_right _ _]
      _ = α 0 ^ 2 / √v0 + α 1 ^ 2 / √v1 := by rw [hdiv_sqrt _ _ hv0, hdiv_sqrt _ _ hv1]
  exact hmin_le.trans (mul_le_mul_of_nonneg_left hmul hC)

/-- **Theorem 1 (Diffuse Gaussian Prior Asymptotic `ε`-BNE on Finite-Variance `expectedPayoff`)**:
for any fixed noise parameters `α : Fin 2 → ℝ` (`∀ t, 0 < α t`), any `1 < N`, any connected
`K`-regular graph `G`, and any family `P : ι → GaussianGameParams` along a filter `l` with
`(P k).α t = α t` and `(P k).σ t → +∞`, `minProfile N` is eventually an `ε`-Bayesian Nash
equilibrium of the true finite-variance game `expectedPayoff G (P k)` for every `ε > 0`. -/
theorem isEpsBayesianNashEquilibrium_minProfile_tendsto_zero {ι : Type*} {l : Filter ι}
    {N K : ℕ} (hN : 1 < N) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.Connected) (hreg : G.IsRegularOfDegree K) (P : ι → GaussianGameParams)
    {α : Fin 2 → ℝ} (hα_pos : ∀ t, 0 < α t) (hα : ∀ k t, (P k).α t = α t)
    (hσ : ∀ t, Tendsto (fun k ↦ (P k).σ t) l atTop) :
    ∀ ε > 0, ∀ᶠ k in l, IsEpsBayesianNashEquilibrium G (P k) ε (minProfile N) := by
  let C : ℝ := 2 * (√(2 * π * (α 0 ^ 2 + α 1 ^ 2)))⁻¹ + graphDensity N K
  let B : ι → ℝ := fun k ↦
    C * (α 0 ^ 2 / √(α 0 ^ 2 + (P k).σ 0 ^ 2) + α 1 ^ 2 / √(α 1 ^ 2 + (P k).σ 1 ^ 2))
  have hB_lim : Tendsto B l (𝓝 0) := by
    have hsqrt_atTop (t : Fin 2) : Tendsto (fun k ↦ √(α t ^ 2 + (P k).σ t ^ 2)) l atTop := by
      refine tendsto_atTop_mono (fun k ↦ ?_) (hσ t)
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg (α t)])))
    have ht0 := tendsto_const_nhds.div_atTop (hsqrt_atTop 0) (a := α 0 ^ 2)
    have ht1 := tendsto_const_nhds.div_atTop (hsqrt_atTop 1) (a := α 1 ^ 2)
    simpa only [mul_zero, add_zero] using (ht0.add ht1).const_mul C
  intro ε hε
  filter_upwards [hB_lim.eventually (gt_mem_nhds hε)] with k hk
  rw [isEpsBayesianNashEquilibrium_def]
  refine ⟨fun j ↦ by rw [minProfile_apply]; exact measurable_minStrategy, fun i γ_i hγ ↦ ?_⟩
  have hbound := expectedPayoff_sub_minStrategy_le hN G hG hreg (P k) hα_pos (hα k) i hγ
  rw [minProfile_apply]; linarith

end Papers.arxiv_2212_10968
