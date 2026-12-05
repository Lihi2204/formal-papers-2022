module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03839.Defs

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Radial Truncation and Global Strong $L^2$ Existence via Picard Iteration

This module formalizes the radial truncation operators used in Section 4.1 (`main.tex`,
lines 349–362) of Luca Di Persio, Yuri Kondratiev, and Viktorya Vardanyan, *Diffusion
Approximation for Transport Equations with Dissipative Drifts for Time Dependent Coefficients*
(`arXiv:2211.03839v1`), proves that radial truncation preserves global sum-Lipschitz continuity,
linear growth, and dissipativity, and establishes global strong $L^2$ existence via Picard
iteration for time-dependent multi-Brownian vector SDEs (`\eqref{perturbed sde}`,
`\eqref{approximate-diffusion}`) and unperturbed ODEs (`\eqref{ode}`).

## Main declarations

* `Papers.arxiv_2211_03839.radialTrunc`, `Papers.arxiv_2211_03839.norm_radialTrunc_le`,
  `Papers.arxiv_2211_03839.norm_radialTrunc_sub_le`,
  `Papers.arxiv_2211_03839.continuous_radialTrunc`,
  `Papers.arxiv_2211_03839.measurable_radialTrunc`:
  radial projection onto the closed ball $\overline{B}(0, N)$ in $\mathbb{R}^r$, shown to be
  1-Lipschitz, continuous for $N \ge 0$, and Borel measurable.
* `Papers.arxiv_2211_03839.truncDrift`, `Papers.arxiv_2211_03839.truncDiffusion`:
  truncated coefficients $b_N(t, x)$ and $\sigma_N(t, x)$ from `main.tex`, lines 349–356.
* `Papers.arxiv_2211_03839.HasLocalLipschitzCoeff.trunc_hasSumLipschitzCoeff`,
  `Papers.arxiv_2211_03839.HasDissipativeCoeff.norm_drift_zero_le_of_localLipschitz`,
  `Papers.arxiv_2211_03839.HasDissipativeCoeff.trunc_hasLinearGrowthCoeff`,
  `Papers.arxiv_2211_03839.HasDissipativeCoeff.trunc_hasDissipativeCoeff`:
  preservation of global Lipschitz, linear growth, and dissipativity under radial truncation.
* `Papers.arxiv_2211_03839.brownianIntegrable_drift_comp`,
  `Papers.arxiv_2211_03839.brownianIntegrable_diff_comp`:
  `BrownianIntegrable` closure under composition with measurable linear-growth coefficients.
* `Papers.arxiv_2211_03839.exists_isPerturbedSDESolution_of_uniformLipschitz_linearGrowth`,
  `Papers.arxiv_2211_03839.exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth`,
  `Papers.arxiv_2211_03839.exists_isODESolution_of_sumLipschitz_linearGrowth`:
  global strong $L^2$ existence via Picard iteration for perturbed SDEs and unperturbed ODEs.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Radial Truncation and Coefficient Preservation -/

section RadialTruncation

variable {n ι : Type*} [Fintype n]

/-- Radial projection onto the closed ball $\overline{B}(0, N)$ in $\mathbb{R}^r$
(`main.tex`, lines 349–355): `x` if `‖x‖ ≤ N`, and `(N / ‖x‖) • x` if `‖x‖ > N`. -/
def radialTrunc (N : ℝ) (x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  if ‖x‖ ≤ N then x else (N / ‖x‖) • x

/-- Definitional unfolding of `radialTrunc`. -/
theorem radialTrunc_def (N : ℝ) :
    radialTrunc (n := n) N = fun x ↦ if ‖x‖ ≤ N then x else (N / ‖x‖) • x := by rfl

/-- `radialTrunc N` is the identity on the closed ball `‖x‖ ≤ N`. -/
@[simp, grind =]
theorem radialTrunc_of_norm_le {N : ℝ} {x : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ N) :
    radialTrunc N x = x := by
  simp [radialTrunc, hx]

/-- Outside the closed ball `‖x‖ ≤ N`, `radialTrunc N x = (N / ‖x‖) • x`. -/
theorem radialTrunc_eq_smul {N : ℝ} {x : EuclideanSpace ℝ n} (hx : N < ‖x‖) :
    radialTrunc N x = (N / ‖x‖) • x := by
  simp [radialTrunc, not_le.mpr hx]

/-- For `0 ≤ N`, `radialTrunc N x` lies in the closed ball of radius `N`. -/
theorem norm_radialTrunc_le {N : ℝ} (hN : 0 ≤ N) (x : EuclideanSpace ℝ n) :
    ‖radialTrunc N x‖ ≤ N := by
  by_cases hx : ‖x‖ ≤ N
  · rwa [radialTrunc_of_norm_le hx]
  · have hlt : N < ‖x‖ := not_le.mp hx
    have hpos : 0 < ‖x‖ := hN.trans_lt hlt
    rw [radialTrunc_eq_smul hlt, norm_smul, Real.norm_of_nonneg (div_nonneg hN hpos.le),
      div_mul_cancel₀ N hpos.ne']

/-- For `0 ≤ N` and `N < ‖x‖`, `‖radialTrunc N x‖ = N`. -/
theorem norm_radialTrunc_eq_of_lt {N : ℝ} (hN : 0 ≤ N) {x : EuclideanSpace ℝ n} (hx : N < ‖x‖) :
    ‖radialTrunc N x‖ = N := by
  have hpos : 0 < ‖x‖ := hN.trans_lt hx
  rw [radialTrunc_eq_smul hx, norm_smul, Real.norm_of_nonneg (div_nonneg hN hpos.le),
    div_mul_cancel₀ N hpos.ne']

/-- For `0 ≤ N`, the radial projection `radialTrunc N` is 1-Lipschitz on `EuclideanSpace ℝ n`. -/
theorem norm_radialTrunc_sub_le {N : ℝ} (hN : 0 ≤ N) (x y : EuclideanSpace ℝ n) :
    ‖radialTrunc N x - radialTrunc N y‖ ≤ ‖x - y‖ := by
  let a : ℝ := if ‖x‖ ≤ N then 1 else N / ‖x‖
  let b : ℝ := if ‖y‖ ≤ N then 1 else N / ‖y‖
  have hax : radialTrunc N x = a • x := by
    by_cases hx : ‖x‖ ≤ N <;> simp [radialTrunc, a, hx]
  have hby : radialTrunc N y = b • y := by
    by_cases hy : ‖y‖ ≤ N <;> simp [radialTrunc, b, hy]
  have ha0 : 0 ≤ a := by
    by_cases hx : ‖x‖ ≤ N
    · simp [a, hx]
    · simp only [a, hx, ↓reduceIte]
      exact div_nonneg hN (norm_nonneg x)
  have hb0 : 0 ≤ b := by
    by_cases hy : ‖y‖ ≤ N
    · simp [b, hy]
    · simp only [b, hy, ↓reduceIte]
      exact div_nonneg hN (norm_nonneg y)
  have ha1 : a ≤ 1 := by
    by_cases hx : ‖x‖ ≤ N
    · simp [a, hx]
    · simp only [a, hx, ↓reduceIte]
      have hpos : 0 < ‖x‖ := hN.trans_lt (not_le.mp hx)
      exact (div_le_one hpos).mpr (not_le.mp hx).le
  have hb1 : b ≤ 1 := by
    by_cases hy : ‖y‖ ≤ N
    · simp [b, hy]
    · simp only [b, hy, ↓reduceIte]
      have hpos : 0 < ‖y‖ := hN.trans_lt (not_le.mp hy)
      exact (div_le_one hpos).mpr (not_le.mp hy).le
  have hab : a * b ≤ 1 := by nlinarith
  have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsq : ‖a • x - b • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real (a • x) (b • y), norm_sub_sq_real x y, norm_smul, norm_smul,
      Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have hdiff : ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 -
        ((a * ‖x‖) ^ 2 - 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2) =
        (‖x‖ ^ 2 - (a * ‖x‖) ^ 2) + (‖y‖ ^ 2 - (b * ‖y‖) ^ 2) -
          2 * (1 - a * b) * ⟪x, y⟫_ℝ := by ring
    have hstep : 0 ≤ (‖x‖ ^ 2 - (a * ‖x‖) ^ 2) + (‖y‖ ^ 2 - (b * ‖y‖) ^ 2) -
        2 * (1 - a * b) * (‖x‖ * ‖y‖) := by
      by_cases hx : ‖x‖ ≤ N <;> by_cases hy : ‖y‖ ≤ N
      · simp [a, b, hx, hy]
      · have hpos : 0 < ‖y‖ := hN.trans_lt (not_le.mp hy)
        have hby' : b * ‖y‖ = N := by simp [b, hy, div_mul_cancel₀ N hpos.ne']
        have hax' : a = 1 := by simp [a, hx]
        have hlt : N < ‖y‖ := not_le.mp hy
        rw [hax', one_mul, one_mul, hby']
        have hmul : 2 * (1 - b) * (‖x‖ * ‖y‖) = 2 * ‖x‖ * (‖y‖ - N) := by
          have : b * ‖y‖ = N := hby'
          nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (show 0 ≤ ‖y‖ + N - 2 * ‖x‖ by linarith)]
      · have hpos : 0 < ‖x‖ := hN.trans_lt (not_le.mp hx)
        have hax' : a * ‖x‖ = N := by simp [a, hx, div_mul_cancel₀ N hpos.ne']
        have hby' : b = 1 := by simp [b, hy]
        have hlt : N < ‖x‖ := not_le.mp hx
        rw [hby', one_mul, mul_one, hax']
        have hmul : 2 * (1 - a) * (‖x‖ * ‖y‖) = 2 * ‖y‖ * (‖x‖ - N) := by
          have : a * ‖x‖ = N := hax'
          nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (show 0 ≤ ‖x‖ + N - 2 * ‖y‖ by linarith)]
      · have hpx : 0 < ‖x‖ := hN.trans_lt (not_le.mp hx)
        have hpy : 0 < ‖y‖ := hN.trans_lt (not_le.mp hy)
        have hax' : a * ‖x‖ = N := by simp [a, hx, div_mul_cancel₀ N hpx.ne']
        have hby' : b * ‖y‖ = N := by simp [b, hy, div_mul_cancel₀ N hpy.ne']
        have hmul : (a * b) * (‖x‖ * ‖y‖) = N ^ 2 := by
          calc (a * b) * (‖x‖ * ‖y‖) = (a * ‖x‖) * (b * ‖y‖) := by ring
            _ = N ^ 2 := by rw [hax', hby']; ring
        rw [hax', hby']
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    nlinarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * (1 - a * b) by linarith)]
  rw [hax, hby, ← Real.sqrt_sq (norm_nonneg (a • x - b • y)),
    ← Real.sqrt_sq (norm_nonneg (x - y))]
  exact Real.sqrt_le_sqrt hsq

/-- For `0 ≤ N`, `radialTrunc N` is continuous on `EuclideanSpace ℝ n`. -/
theorem continuous_radialTrunc {N : ℝ} (hN : 0 ≤ N) :
    Continuous (radialTrunc (n := n) N) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
  simpa [dist_eq_norm] using norm_radialTrunc_sub_le hN x y

/-- `radialTrunc N` is Borel measurable for every `N : ℝ`. -/
theorem measurable_radialTrunc (N : ℝ) : Measurable (radialTrunc (n := n) N) := by
  rw [radialTrunc_def]
  exact Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id ((measurable_const.div continuous_norm.measurable).smul measurable_id)

/-- Radially truncated drift coefficient $b_N(t, x) = b(t, \pi_N(x))$ (`main.tex`, lines 349–355).
-/
def truncDrift (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (N : ℝ) :
    ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun t x ↦ b t (radialTrunc N x)

/-- Definitional unfolding of `truncDrift`. -/
theorem truncDrift_def (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (N : ℝ) :
    truncDrift b N = fun t x ↦ b t (radialTrunc N x) := by rfl

/-- Pointwise evaluation of `truncDrift`. -/
@[simp, grind =]
theorem truncDrift_apply (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (N : ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    truncDrift b N t x = b t (radialTrunc N x) := by rfl

/-- `truncDrift b N` agrees with `b` on the closed ball `‖x‖ ≤ N`. -/
theorem truncDrift_of_norm_le (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) {N : ℝ}
    (t : ℝ≥0) {x : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ N) :
    truncDrift b N t x = b t x := by
  simp [hx]

/-- Joint Borel measurability of `truncDrift b N`. -/
theorem measurable_uncurry_truncDrift {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb : Measurable (Function.uncurry b)) (N : ℝ) :
    Measurable (Function.uncurry (truncDrift b N)) :=
  hb.comp (measurable_fst.prodMk ((measurable_radialTrunc N).comp measurable_snd))

/-- Radially truncated diffusion coefficient $\sigma_{N,k}(t, x) = \sigma_k(t, \pi_N(x))$
(`main.tex`, line 356). -/
def truncDiffusion (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (N : ℝ) :
    ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
  fun k t x ↦ σ k t (radialTrunc N x)

/-- Definitional unfolding of `truncDiffusion`. -/
theorem truncDiffusion_def (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (N : ℝ) :
    truncDiffusion σ N = fun k t x ↦ σ k t (radialTrunc N x) := by rfl

/-- Pointwise evaluation of `truncDiffusion`. -/
@[simp, grind =]
theorem truncDiffusion_apply (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (N : ℝ)
    (k : ι) (t : ℝ≥0) (x : EuclideanSpace ℝ n) :
    truncDiffusion σ N k t x = σ k t (radialTrunc N x) := by rfl

/-- `truncDiffusion σ N` agrees with `σ` on the closed ball `‖x‖ ≤ N`. -/
theorem truncDiffusion_of_norm_le (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n) {N : ℝ}
    (k : ι) (t : ℝ≥0) {x : EuclideanSpace ℝ n} (hx : ‖x‖ ≤ N) :
    truncDiffusion σ N k t x = σ k t x := by
  simp [hx]

/-- Joint Borel measurability of each column of `truncDiffusion σ N`. -/
theorem measurable_uncurry_truncDiffusion {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {k : ι} (hσ : Measurable (Function.uncurry (σ k))) (N : ℝ) :
    Measurable (Function.uncurry (truncDiffusion σ N k)) :=
  hσ.comp (measurable_fst.prodMk ((measurable_radialTrunc N).comp measurable_snd))

variable [Fintype ι]

/-- Radial truncation turns local Lipschitz continuity on `‖x‖ ≤ N` into global sum-Lipschitz
continuity on $\mathbb{R}^r$ with the same constant $L_{N, T}$ (`main.tex`, line 362). -/
theorem HasLocalLipschitzCoeff.trunc_hasSumLipschitzCoeff {T : ℝ≥0} {N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (h : HasLocalLipschitzCoeff T N L_NT b σ) (hN : 0 ≤ N) :
    HasSumLipschitzCoeff T L_NT (truncDrift b N) (truncDiffusion σ N) := by
  rw [hasSumLipschitzCoeff_iff]
  rw [hasLocalLipschitzCoeff_iff] at h
  refine ⟨h.1, fun t ht x y ↦ ?_⟩
  have hloc := h.2 t ht (radialTrunc N x) (radialTrunc N y)
    (norm_radialTrunc_le hN x) (norm_radialTrunc_le hN y)
  simpa only [truncDrift_apply, truncDiffusion_apply, diffusionDistSq_apply] using
    hloc.trans (mul_le_mul_of_nonneg_left (norm_radialTrunc_sub_le hN x y) h.1)

/-- Under dissipativity and local Lipschitz continuity on the unit ball, $\|b(t, 0)\|$ is
uniformly bounded on $[0, T]$ by $\sqrt{\mathrm{card}(n)} (2 K_T^2 + L_{1,T})$. -/
theorem HasDissipativeCoeff.norm_drift_zero_le_of_localLipschitz {T : ℝ≥0} {K_T L_1T : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ) (hlip1 : HasLocalLipschitzCoeff T 1 L_1T b σ)
    {t : ℝ≥0} (ht : t ≤ T) :
    ‖b t 0‖ ≤ Real.sqrt (Fintype.card n) * (2 * K_T ^ 2 + L_1T) := by
  classical
  have hcoord (i : n) : |(b t 0).ofLp i| ≤ 2 * K_T ^ 2 + L_1T := by
    have hunit_bound : ∀ v : EuclideanSpace ℝ n, ‖v‖ = 1 →
        ⟪v, b t 0⟫_ℝ ≤ 2 * K_T ^ 2 + L_1T := by
      intro v hv
      have hsplit : ⟪v, b t 0⟫_ℝ = ⟪v, b t v⟫_ℝ + ⟪v, b t 0 - b t v⟫_ℝ := by
        rw [inner_sub_right]; ring
      have h1 : ⟪v, b t v⟫_ℝ ≤ 2 * K_T ^ 2 := by
        have := hdiss.inner_drift_le ht v
        rw [hv] at this
        linarith
      have h2 : ⟪v, b t 0 - b t v⟫_ℝ ≤ L_1T := by
        have hcs := real_inner_le_norm v (b t 0 - b t v)
        have hlip := hlip1.norm_drift_sub_le ht (x := 0) (y := v) (by simp) (by rw [hv])
        rw [hv, one_mul] at hcs
        rw [zero_sub, norm_neg, hv, mul_one] at hlip
        exact hcs.trans hlip
      linarith
    let e : EuclideanSpace ℝ n := EuclideanSpace.single i 1
    have he_norm : ‖e‖ = 1 := by simp [e]
    have hpos_i : (b t 0).ofLp i ≤ 2 * K_T ^ 2 + L_1T := by
      have h := hunit_bound e he_norm
      have hin : ⟪e, b t 0⟫_ℝ = (b t 0).ofLp i := by
        simp [e, EuclideanSpace.inner_single_left]
      rwa [hin] at h
    have hneg_i : -((b t 0).ofLp i) ≤ 2 * K_T ^ 2 + L_1T := by
      have h := hunit_bound (-e) (by rw [norm_neg, he_norm])
      have hin : ⟪-e, b t 0⟫_ℝ = -((b t 0).ofLp i) := by
        rw [inner_neg_left]
        simp [e, EuclideanSpace.inner_single_left]
      rwa [hin] at h
    exact abs_le.mpr ⟨by linarith, hpos_i⟩
  have hC_nn : 0 ≤ 2 * K_T ^ 2 + L_1T := by
    have := (hasLocalLipschitzCoeff_iff.mp hlip1).1; positivity
  have hsq : ‖b t 0‖ ^ 2 ≤ (Fintype.card n : ℝ) * (2 * K_T ^ 2 + L_1T) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : n, ‖(b t 0).ofLp i‖ ^ 2
        ≤ ∑ _i : n, (2 * K_T ^ 2 + L_1T) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (Fintype.card n : ℝ) * (2 * K_T ^ 2 + L_1T) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [← Real.sqrt_sq (norm_nonneg (b t 0))]
  calc Real.sqrt (‖b t 0‖ ^ 2)
      ≤ Real.sqrt ((Fintype.card n : ℝ) * (2 * K_T ^ 2 + L_1T) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card n) * (2 * K_T ^ 2 + L_1T) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC_nn]

/-- Under dissipativity and local Lipschitz continuity on radii `1` and `N ≥ 0`, the truncated
coefficients `(truncDrift b N, truncDiffusion σ N)` are uniformly bounded on `[0, T] × ℝ^r` and
hence satisfy `HasLinearGrowthCoeff` (`main.tex`, line 362). -/
theorem HasDissipativeCoeff.trunc_hasLinearGrowthCoeff {T : ℝ≥0} {K_T L_1T N L_NT : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ) (hlip1 : HasLocalLipschitzCoeff T 1 L_1T b σ)
    (hlipN : HasLocalLipschitzCoeff T N L_NT b σ) (hN : 0 ≤ N) :
    ∃ K_N : ℝ, HasLinearGrowthCoeff T K_N (truncDrift b N) (truncDiffusion σ N) := by
  let B₀ : ℝ := Real.sqrt (Fintype.card n) * (2 * K_T ^ 2 + L_1T)
  let C_N : ℝ := (B₀ + L_NT * N) ^ 2 + 2 * K_T ^ 2 + 2 * L_NT ^ 2 * N ^ 2
  have hC_nn : 0 ≤ C_N := by positivity
  refine ⟨Real.sqrt C_N, hasLinearGrowthCoeff_iff.mpr ⟨Real.sqrt_nonneg C_N, fun t ht x ↦ ?_⟩⟩
  let y : EuclideanSpace ℝ n := radialTrunc N x
  have hy_norm : ‖y‖ ≤ N := norm_radialTrunc_le hN x
  have h0_norm : ‖(0 : EuclideanSpace ℝ n)‖ ≤ N := by simpa using hN
  have hb_norm : ‖b t y‖ ≤ B₀ + L_NT * N := by
    have htri : ‖b t y‖ ≤ ‖b t 0‖ + ‖b t y - b t 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (b t 0) (b t y - b t 0)
    have h0 := hdiss.norm_drift_zero_le_of_localLipschitz hlip1 ht
    have hdiff := hlipN.norm_drift_sub_le ht hy_norm h0_norm
    rw [sub_zero] at hdiff
    have hmul : L_NT * ‖y‖ ≤ L_NT * N :=
      mul_le_mul_of_nonneg_left hy_norm (hasLocalLipschitzCoeff_iff.mp hlipN).1
    linarith
  have hb_sq : ‖b t y‖ ^ 2 ≤ (B₀ + L_NT * N) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb_norm 2
  have hσ0 : diffusionNormSq σ t 0 ≤ K_T ^ 2 := by
    have h := (hasDissipativeCoeff_iff.mp hdiss).2 t ht 0
    simp only [inner_zero_left, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one] at h
    exact h
  have hσ_dist : diffusionDistSq σ σ t y 0 ≤ L_NT ^ 2 * N ^ 2 := by
    have h := hlipN.diffusionDistSq_le ht hy_norm h0_norm
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2)
      (sq_nonneg L_NT))
  have hσ_sq : diffusionNormSq σ t y ≤ 2 * K_T ^ 2 + 2 * L_NT ^ 2 * N ^ 2 := by
    have hpw : diffusionNormSq σ t y ≤
        2 * diffusionNormSq σ t 0 + 2 * diffusionDistSq σ σ t y 0 := by
      rw [diffusionNormSq_apply, diffusionNormSq_apply, diffusionDistSq_apply,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have htri : ‖σ k t y‖ ≤ ‖σ k t 0‖ + ‖σ k t y - σ k t 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (σ k t 0) (σ k t y - σ k t 0)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖σ k t 0‖ - ‖σ k t y - σ k t 0‖)]
    linarith
  have hsum_le : ‖b t y‖ ^ 2 + diffusionNormSq σ t y ≤ C_N := by
    dsimp only [C_N]; linarith
  have h1 : C_N ≤ (Real.sqrt C_N) ^ 2 * (1 + ‖x‖ ^ 2) := by
    rw [Real.sq_sqrt hC_nn]
    nlinarith [sq_nonneg ‖x‖]
  simpa only [truncDrift_apply, truncDiffusion_apply, diffusionNormSq_apply, y] using
    hsum_le.trans h1

/-- For truncation radius `1 ≤ N`, radial truncation preserves `HasDissipativeCoeff` with the
exact same constant $K_T$ (`main.tex`, line 384). -/
theorem HasDissipativeCoeff.trunc_hasDissipativeCoeff {T : ℝ≥0} {K_T N : ℝ}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hdiss : HasDissipativeCoeff T K_T b σ) (hN : 1 ≤ N) :
    HasDissipativeCoeff T K_T (truncDrift b N) (truncDiffusion σ N) := by
  rw [hasDissipativeCoeff_iff] at hdiss ⊢
  refine ⟨hdiss.1, fun t ht x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ N
  · simpa only [truncDrift_apply, truncDiffusion_apply, diffusionNormSq_apply,
      radialTrunc_of_norm_le hx] using hdiss.2 t ht x
  · have hlt : N < ‖x‖ := not_le.mp hx
    have hN_pos : 0 < N := by linarith
    have hx_pos : 0 < ‖x‖ := hN_pos.trans hlt
    let y : EuclideanSpace ℝ n := radialTrunc N x
    have hy_norm : ‖y‖ = N := norm_radialTrunc_eq_of_lt hN_pos.le hlt
    have hx_eq : x = (‖x‖ / N) • y := by
      dsimp only [y]
      rw [radialTrunc_eq_smul hlt, smul_smul]
      have h1 : ‖x‖ / N * (N / ‖x‖) = 1 := by field_simp
      rw [h1, one_smul]
    have hc_ge : 1 ≤ ‖x‖ / N := (one_le_div hN_pos).mpr hlt.le
    have hc_nn : 0 ≤ ‖x‖ / N := by positivity
    have hinner : ⟪x, b t y⟫_ℝ = (‖x‖ / N) * ⟪y, b t y⟫_ℝ := by
      conv_lhs => rw [hx_eq]
      rw [inner_smul_left]
      simp only [conj_trivial]
    have hσ_nn : 0 ≤ diffusionNormSq σ t y := diffusionNormSq_nonneg σ t y
    have hstep1 : ⟪x, b t y⟫_ℝ + diffusionNormSq σ t y ≤
        (‖x‖ / N) * (⟪y, b t y⟫_ℝ + diffusionNormSq σ t y) := by
      rw [hinner, mul_add]
      nlinarith
    have hstep2 : (‖x‖ / N) * (⟪y, b t y⟫_ℝ + diffusionNormSq σ t y) ≤
        K_T ^ 2 * ((‖x‖ / N) * (1 + N ^ 2)) := by
      have hd := hdiss.2 t ht y
      rw [hy_norm] at hd
      calc (‖x‖ / N) * (⟪y, b t y⟫_ℝ + diffusionNormSq σ t y)
          ≤ (‖x‖ / N) * (K_T ^ 2 * (1 + N ^ 2)) := mul_le_mul_of_nonneg_left hd hc_nn
        _ = K_T ^ 2 * ((‖x‖ / N) * (1 + N ^ 2)) := by ring
    have hpoly : (‖x‖ / N) * (1 + N ^ 2) ≤ 1 + ‖x‖ ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      nlinarith [mul_nonneg (sub_nonneg.mpr hlt.le) (show 0 ≤ N * ‖x‖ - 1 by nlinarith)]
    have hstep3 : K_T ^ 2 * ((‖x‖ / N) * (1 + N ^ 2)) ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hpoly (sq_nonneg K_T)
    simpa only [truncDrift_apply, truncDiffusion_apply, diffusionNormSq_apply, y] using
      (hstep1.trans hstep2).trans hstep3

end RadialTruncation

/-! ### 2. `BrownianIntegrable` Closure under Linear-Growth Coefficient Composition -/

section CompositionBrownianIntegrable

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma memLp_comp_of_linear_growth {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {g : ℝ≥0 → EuclideanSpace ℝ n → ℝ}
    (hg_meas : Measurable (Function.uncurry g))
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX_pred : IsStronglyPredictable ℱ X)
    (hX_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P))
    (hbound : ∀ T : ℝ≥0, ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
      |g t x| ≤ C_T * (1 + ‖x‖)) :
    BrownianIntegrable ℱ P (fun s ω ↦ g s (X s ω)) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ g s (X s ω)) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hpair : Measurable (fun p : ℝ≥0 × Ω ↦ (p.1, X p.1 p.2)) :=
      ℱ.measurable_fst_predictable.prodMk hX_pred.measurable
    exact (hg_meas.comp hpair).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  obtain ⟨C_T, hC_nn, hC_le⟩ := hbound T
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ g p.1 (X p.1 p.2))
      ((timeMeasure T).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hdom : MemLp (fun p : ℝ≥0 × Ω ↦ C_T * (1 + ‖X p.1 p.2‖)) 2 ((timeMeasure T).prod P) :=
    ((memLp_const (1 : ℝ)).add (hX_lp T).norm).const_mul C_T
  have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
    rw [timeMeasure_eq_nnvolume_restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
  refine hdom.mono hm ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae] with ⟨s, ω⟩ hp
  have hnn : 0 ≤ C_T * (1 + ‖X s ω‖) := mul_nonneg hC_nn (by positivity)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact hC_le s hp (X s ω)

/-- Composing a jointly measurable drift coefficient `b` satisfying `HasLinearGrowthCoeff` with a
strongly predictable, time-$L^2$ process `X` produces `BrownianIntegrable` coordinates. -/
theorem brownianIntegrable_drift_comp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX_pred : IsStronglyPredictable ℱ X)
    (hX_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P)) (i : n) :
    BrownianIntegrable ℱ P (fun s ω ↦ (b s (X s ω)).ofLp i) := by
  refine memLp_comp_of_linear_growth
    (g := fun s x ↦ (b s x).ofLp i)
    ((PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).measurable.comp hb_meas)
    hX_pred hX_lp fun T ↦ ?_
  obtain ⟨K_T, hK⟩ := hgrow T
  have hK_nn : 0 ≤ K_T := (hasLinearGrowthCoeff_iff.mp hK).1
  refine ⟨K_T, hK_nn, fun t ht x ↦ ?_⟩
  have hcoord : |(b t x).ofLp i| ≤ ‖b t x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b t x) i
  have hnorm : ‖b t x‖ ≤ K_T * (1 + ‖x‖) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg hK_nn (by positivity : 0 ≤ 1 + ‖x‖))]
    refine Real.sqrt_le_sqrt ?_
    have hsq := hK.norm_drift_sq_le ht x
    nlinarith [sq_nonneg K_T, norm_nonneg x]
  exact hcoord.trans hnorm

/-- Composing a jointly measurable diffusion column `σ k` satisfying `HasLinearGrowthCoeff` with a
strongly predictable, time-$L^2$ process `X` (and scaling by `ε`) produces `BrownianIntegrable`
coordinates. -/
theorem brownianIntegrable_diff_comp {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hX_pred : IsStronglyPredictable ℱ X)
    (hX_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P))
    (ε : ℝ) (k : ι) (i : n) :
    BrownianIntegrable ℱ P (fun s ω ↦ ε * (σ k s (X s ω)).ofLp i) := by
  refine memLp_comp_of_linear_growth
    (g := fun s x ↦ ε * (σ k s x).ofLp i)
    (measurable_const.mul ((PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) i).measurable.comp (hσ_meas k)))
    hX_pred hX_lp fun T ↦ ?_
  obtain ⟨K_T, hK⟩ := hgrow T
  have hK_nn : 0 ≤ K_T := (hasLinearGrowthCoeff_iff.mp hK).1
  refine ⟨|ε| * K_T, mul_nonneg (abs_nonneg ε) hK_nn, fun t ht x ↦ ?_⟩
  have hcoord : |(σ k t x).ofLp i| ≤ ‖σ k t x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (σ k t x) i
  have hcol : ‖σ k t x‖ ^ 2 ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2) := by
    have hle : ‖σ k t x‖ ^ 2 ≤ diffusionNormSq σ t x := by
      rw [diffusionNormSq_apply]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖σ j t x‖) (Finset.mem_univ k)
    exact hle.trans (hK.diffusionNormSq_le ht x)
  have hnorm : ‖σ k t x‖ ≤ K_T * (1 + ‖x‖) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg hK_nn (by positivity : 0 ≤ 1 + ‖x‖))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_nonneg K_T, norm_nonneg x]
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcoord.trans hnorm) (abs_nonneg ε)

end CompositionBrownianIntegrable

/-! ### 3. Picard Iteration and Global Strong $L^2$ Existence -/

section PicardExistence

variable {Ω n ι : Type*} [Fintype n] [Fintype ι] {mΩ : MeasurableSpace Ω}

private lemma ae_continuous_setIntegral_Ioc {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) := by
  have hnat (k : ℕ) :
      ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 (k : ℝ≥0)) nnvolume := by
    filter_upwards [((hH.memLp_timeMeasure (k : ℝ≥0)).integrable one_le_two).prod_left_ae]
      with ω hω
    simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
      Function.uncurry_apply_pair] using hω
  filter_upwards [ae_all_iff.mpr hnat] with ω hω
  refine continuous_integral_Ioc_of_forall_integrable fun T ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge T
  exact (hω k).mono_set (Set.Ioc_subset_Ioc_right hk)

private lemma memLp_setIntegral_Ioc {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, H s ω ∂nnvolume) 2 P := by
  have hsq_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
    (hH.memLp_timeMeasure t).integrable_sq
  have hsq_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) P := by
    simpa only [timeMeasure_eq_nnvolume_restrict] using hsq_prod.integral_prod_right
  have habs_meas : AEStronglyMeasurable (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) P := by
    have habs_prod : Integrable (fun p : ℝ≥0 × Ω ↦ |H p.1 p.2|) ((timeMeasure t).prod P) :=
      ((hH.memLp_timeMeasure t).integrable one_le_two).abs
    simpa only [timeMeasure_eq_nnvolume_restrict] using
      habs_prod.integral_prod_right.aestronglyMeasurable
  have hae_cs : ∀ᵐ ω ∂P,
      (∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) ^ 2 ≤
        (t : ℝ) * ∫ s in Set.Ioc 0 t, (H s ω) ^ 2 ∂nnvolume := by
    filter_upwards [hsq_prod.prod_left_ae,
      ((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hωsq hωm
    exact sq_setIntegral_Ioc_abs_le
      ((memLp_two_iff_integrable_sq hωm.aestronglyMeasurable).mpr hωsq)
  have habs_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, |H s ω| ∂nnvolume) 2 P :=
    (memLp_two_iff_integrable_sq habs_meas).mpr
      ((hsq_int.const_mul (t : ℝ)).mono' (habs_meas.pow 2) (hae_cs.mono fun _ hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω))
  refine habs_lp.mono
    ((((isStronglyPredictable_integral_Ioc hH.isStronglyPredictable).stronglyAdapted t).mono
      (ℱ.le t)).aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ H s ω)

private lemma summable_sqrt_mul_pow_div_factorial (C₀ R : ℝ) (hC₀ : 0 ≤ C₀) (hR : 0 ≤ R) :
    Summable (fun m : ℕ ↦ Real.sqrt (C₀ * R ^ m / (m.factorial : ℝ))) := by
  have hdom : Summable (fun m : ℕ ↦ C₀ * (4 * R) ^ m / (m.factorial : ℝ) + (2⁻¹ : ℝ) ^ m) :=
    (((Real.summable_pow_div_factorial (4 * R)).mul_left C₀).congr fun _ ↦ by ring).add
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun m ↦ ?_) hdom
  set x := C₀ * R ^ m / (m.factorial : ℝ)
  have hx : 0 ≤ x := by positivity
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h4m : (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) = C₀ * (4 * R) ^ m / (m.factorial : ℝ) := by
    dsimp only [x]; rw [← mul_assoc, ← mul_pow]; norm_num; ring
  have h1 : 2 * (2 : ℝ) ^ m * Real.sqrt x ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) + 1 := by
    have hnn : 0 ≤ ((2 : ℝ) ^ m * Real.sqrt x - 1) ^ 2 := sq_nonneg _
    have hexp : ((2 : ℝ) ^ m * Real.sqrt x - 1) ^ 2 =
        (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) - 2 * (2 : ℝ) ^ m * Real.sqrt x + 1 := by
      calc ((2 : ℝ) ^ m * Real.sqrt x - 1) ^ 2
          = ((2 : ℝ) ^ m) ^ 2 * (Real.sqrt x) ^ 2 - 2 * (2 : ℝ) ^ m * Real.sqrt x + 1 := by ring
        _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) - 2 * (2 : ℝ) ^ m * Real.sqrt x + 1 := by
            rw [hsq]; ring
    linarith
  have h2 : Real.sqrt x ≤ ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * x) + 1) / (2 * (2 : ℝ) ^ m) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine h2.trans ?_
  rw [add_div, h4m]
  have h3 : (C₀ * (4 * R) ^ m / (m.factorial : ℝ)) / (2 * (2 : ℝ) ^ m) ≤
      C₀ * (4 * R) ^ m / (m.factorial : ℝ) :=
    div_le_self (by positivity) (by linarith)
  have h4 : 1 / (2 * (2 : ℝ) ^ m) ≤ (2⁻¹ : ℝ) ^ m := by
    rw [inv_pow, one_div]
    exact inv_anti₀ h2m (by linarith)
  linarith

private lemma eLpNorm_two_le_ofReal_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∫ x, (f x) ^ 2 ∂μ ≤ B) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt B) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
  have hlint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    change ‖f x‖ₑ ^ ((2 : ℕ) : ℝ) = ENNReal.ofReal (f x ^ 2)
    rw [ENNReal.rpow_natCast, ← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hlint]
  calc (ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ)) ^ (2⁻¹ : ℝ)
      ≤ (ENNReal.ofReal B) ^ (2⁻¹ : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt B) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity), Real.sqrt_eq_rpow, one_div]

private def sdePicardStep (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) (Y : ℝ≥0 → Ω → EuclideanSpace ℝ n) :
    ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦ WithLp.toLp 2 fun i : n ↦
    (x₀ ω).ofLp i +
      (∫ s in Set.Ioc 0 t, (b s (Y s ω)).ofLp i ∂nnvolume) +
      ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i) t ω

private def sdePicardIter (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ n
  | 0 => fun _ ω ↦ x₀ ω
  | m + 1 =>
      sdePicardStep ℱ W P hW b σ ε x₀ (sdePicardIter ℱ W P hW b σ ε x₀ m)

private def sdePicardLimit (ℱ : Filtration ℝ≥0 mΩ) (W : ι → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (ε : ℝ) (x₀ : Ω → EuclideanSpace ℝ n) : ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun t ω ↦
    x₀ ω + ∑' m : ℕ,
      (sdePicardIter ℱ W P hW b σ ε x₀ (m + 1) t ω -
        sdePicardIter ℱ W P hW b σ ε x₀ m t ω)

omit [Fintype n] in
private lemma sdePicardIter_eq_init_add_sum {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {ε : ℝ} {x₀ : Ω → EuclideanSpace ℝ n} (N : ℕ) (t : ℝ≥0) (ω : Ω) :
    sdePicardIter ℱ W P hW b σ ε x₀ N t ω =
      x₀ ω + ∑ m ∈ Finset.range N,
        (sdePicardIter ℱ W P hW b σ ε x₀ (m + 1) t ω -
          sdePicardIter ℱ W P hW b σ ε x₀ m t ω) := by
  induction N with
  | zero => simp [sdePicardIter]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    abel

private lemma isVectorMultiItoProcess_const_init {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp x₀ 2 P) :
    IsVectorMultiItoProcess ℱ W P hW (fun _ ω ↦ x₀ ω) x₀ 0 0 := by
  intro i
  rw [isMultiItoProcess_iff]
  have hm : StronglyMeasurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i) :=
    (stronglyMeasurable_euclidean_iff.mp hx₀_meas) i
  have hlp : MemLp (fun ω ↦ (x₀ ω).ofLp i) 2 P := (memLp_two_euclidean_iff.mp hx₀_lp) i
  have hbi0 : BrownianIntegrable ℱ P (fun _ _ ↦ (0 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_zero, memLp_const 0⟩
  refine ⟨hm, hlp,
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨hm, hlp⟩).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ hlp,
    by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hbi0,
    fun _ ↦ by simpa only [Pi.zero_apply, WithLp.ofLp_zero] using hbi0, fun t ↦ ?_⟩
  have hito0 (k : ι) : (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t =ᵐ[P] 0 :=
    ((hW k).itoIntegral_zero_indist (hW_cont k)).ae_eq_eval t
  filter_upwards [ae_all_iff.mpr hito0] with ω hω
  simp only [Pi.zero_apply, WithLp.ofLp_zero, integral_zero, add_zero]
  have hsum0 : (∑ k : ι, (hW k).itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hω k
  rw [hsum0, add_zero]

private lemma isVectorMultiItoProcess_sdePicardStep {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp x₀ 2 P) {Y : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY_pred : IsStronglyPredictable ℱ Y)
    (hY_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry Y) 2 ((timeMeasure T).prod P)) :
    IsVectorMultiItoProcess ℱ W P hW
      (sdePicardStep ℱ W P hW b σ ε x₀ Y) x₀
      (fun s ω ↦ b s (Y s ω)) (fun k s ω ↦ ε • σ k s (Y s ω)) := by
  intro i
  rw [isMultiItoProcess_iff]
  have hx₀_i_m : StronglyMeasurable[ℱ 0] (fun ω ↦ (x₀ ω).ofLp i) :=
    (stronglyMeasurable_euclidean_iff.mp hx₀_meas) i
  have hx₀_i_lp : MemLp (fun ω ↦ (x₀ ω).ofLp i) 2 P :=
    (memLp_two_euclidean_iff.mp hx₀_lp) i
  have hdr : BrownianIntegrable ℱ P (fun s ω ↦ (b s (Y s ω)).ofLp i) :=
    brownianIntegrable_drift_comp hb_meas hgrow hY_pred hY_lp i
  have hdf (k : ι) : BrownianIntegrable ℱ P (fun s ω ↦ (ε • σ k s (Y s ω)).ofLp i) := by
    simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using
      brownianIntegrable_diff_comp hσ_meas hgrow hY_pred hY_lp ε k i
  have hpred_init : IsStronglyPredictable ℱ (fun _ ω ↦ (x₀ ω).ofLp i) :=
    ((brownianIntegrable_const_iff (P := P)).mpr ⟨hx₀_i_m, hx₀_i_lp⟩).isStronglyPredictable
  have hpred_ito : IsStronglyPredictable ℱ (fun t ω ↦
      ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i) t ω) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hfn : (Function.uncurry fun t ω ↦
        ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i) t ω) =
        ∑ k : ι, Function.uncurry ((hW k).itoIntegral
          (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i)) := by
      ext ⟨t, ω⟩; simp
    change StronglyMeasurable _
    rw [hfn]
    refine Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦ ?_
    have hk : IsStronglyPredictable ℱ
        ((hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i)) :=
      (hW k).isStronglyPredictable_itoIntegral (hW_cont k)
        (by simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hdf k)
    exact hk
  have hpred_dr : IsStronglyPredictable ℱ
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, (b s (Y s ω)).ofLp i ∂nnvolume) :=
    isStronglyPredictable_integral_Ioc hdr.isStronglyPredictable
  refine ⟨hx₀_i_m, hx₀_i_lp, (hpred_init.add hpred_dr).add hpred_ito, ?_, ?_, hdr, hdf,
    fun t ↦ .of_forall fun ω ↦ by
      simp only [sdePicardStep, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]⟩
  · have hc_dr := ae_continuous_setIntegral_Ioc hdr
    have hc_ito (k : ι) : ∀ᵐ ω ∂P, Continuous (fun t ↦
        (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i) t ω) :=
      (hW k).ae_continuous_itoIntegral (hW_cont k)
        (by simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hdf k)
    filter_upwards [hc_dr, ae_all_iff.mpr hc_ito] with ω h1 h2
    exact (continuous_const.add h1).add (continuous_finsetSum Finset.univ fun k _ ↦ h2 k)
  · intro t
    have hlp_dr := memLp_setIntegral_Ioc hdr t
    have hlp_ito : MemLp (fun ω ↦
        ∑ k : ι, (hW k).itoIntegral (fun s ω' ↦ ε * (σ k s (Y s ω')).ofLp i) t ω) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦
        (hW k).memLp_itoIntegral (hW_cont k)
          (by simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hdf k) t
    exact (hx₀_i_lp.add hlp_dr).add hlp_ito

private lemma isVectorMultiItoProcess_sdePicardIter {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp x₀ 2 P) (m : ℕ) :
    ∃ (a_m : ℝ≥0 → Ω → EuclideanSpace ℝ n) (d_m : ι → ℝ≥0 → Ω → EuclideanSpace ℝ n),
      IsVectorMultiItoProcess ℱ W P hW
        (sdePicardIter ℱ W P hW b σ ε x₀ m) x₀ a_m d_m := by
  induction m with
  | zero =>
    exact ⟨0, 0, isVectorMultiItoProcess_const_init hW_cont hx₀_meas hx₀_lp⟩
  | succ m ih =>
    obtain ⟨a_m, d_m, hm⟩ := ih
    exact ⟨_, _, isVectorMultiItoProcess_sdePicardStep hW_cont hb_meas hσ_meas hgrow ε
      hx₀_meas hx₀_lp hm.isStronglyPredictable (hm.memLp_timeMeasure hW_cont)⟩

private lemma coeff_diff_sq_bounds {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (ε : ℝ) {Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY₁_pred : IsStronglyPredictable ℱ Y₁)
    (hY₁_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry Y₁) 2 ((timeMeasure T).prod P))
    (hY₂_pred : IsStronglyPredictable ℱ Y₂)
    (hY₂_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry Y₂) 2 ((timeMeasure T).prod P))
    {T : ℝ≥0} {L_T : ℝ} (hlip : HasUniformLipschitzCoeff T L_T b σ)
    {s : ℝ≥0} (hsT : s ≤ T) :
    (∑ i : n, ∫ p, ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
        ∂((timeMeasure s).prod P) ≤
      L_T ^ 2 * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
    (∑ i : n, ∑ k : ι,
        ∫ p, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
          ∂((timeMeasure s).prod P) ≤
      ε ^ 2 * L_T ^ 2 * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) := by
  have hD_lp : MemLp (fun p : ℝ≥0 × Ω ↦ Y₁ p.1 p.2 - Y₂ p.1 p.2) 2 ((timeMeasure s).prod P) :=
    (hY₁_lp s).sub (hY₂_lp s)
  have hD_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2)
      ((timeMeasure s).prod P) :=
    (memLp_two_iff_integrable_sq_norm hD_lp.aestronglyMeasurable).mp hD_lp
  have hfst_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure s).prod P), p.1 ≤ T := by
    have hs_ae : ∀ᵐ u ∂(timeMeasure s), u ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu using hu.2.trans hsT
    exact Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae
  have hb_int (i : n) :
      Integrable (fun p : ℝ≥0 × Ω ↦ ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2)
        ((timeMeasure s).prod P) := by
    have hbi := (brownianIntegrable_drift_comp hb_meas hgrow hY₁_pred hY₁_lp i).sub
      (brownianIntegrable_drift_comp hb_meas hgrow hY₂_pred hY₂_lp i)
    simpa only [Function.uncurry_def, Pi.sub_apply, WithLp.ofLp_sub] using
      (hbi.memLp_timeMeasure s).integrable_sq
  have hσ_int (k : ι) (i : n) :
      Integrable (fun p : ℝ≥0 × Ω ↦
          (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2)
        ((timeMeasure s).prod P) := by
    have hbi := (brownianIntegrable_diff_comp hσ_meas hgrow hY₁_pred hY₁_lp ε k i).sub
      (brownianIntegrable_diff_comp hσ_meas hgrow hY₂_pred hY₂_lp ε k i)
    simpa only [Function.uncurry_def, Pi.sub_apply, WithLp.ofLp_sub, mul_sub] using
      (hbi.memLp_timeMeasure s).integrable_sq
  refine ⟨?_, ?_⟩
  · rw [← integral_finsetSum Finset.univ fun i _ ↦ hb_int i, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hb_int i)
      (hD_tm.const_mul (L_T ^ 2)) (hfst_ae.mono fun p hp ↦ ?_)
    dsimp only
    have hsum_eq : ∑ i : n, ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2 =
        ‖b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hsum_eq]
    exact hlip.norm_drift_sub_sq_le hp (Y₁ p.1 p.2) (Y₂ p.1 p.2)
  · rw [Finset.sum_comm]
    have hk_eq (k : ι) :
        ∑ i : n, ∫ p, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
            ∂((timeMeasure s).prod P) =
          ∫ p, ∑ i : n, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
            ∂((timeMeasure s).prod P) :=
      (integral_finsetSum Finset.univ fun i _ ↦ hσ_int k i).symm
    simp_rw [hk_eq]
    rw [← integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hσ_int k i, ← integral_const_mul]
    refine integral_mono_ae
      (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun i _ ↦ hσ_int k i)
      (hD_tm.const_mul (ε ^ 2 * L_T ^ 2)) (hfst_ae.mono fun p hp ↦ ?_)
    dsimp only
    have hsum_eq : ∑ k : ι, ∑ i : n,
        (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2 =
        ε ^ 2 * diffusionDistSq σ σ p.1 (Y₁ p.1 p.2) (Y₂ p.1 p.2) := by
      rw [diffusionDistSq_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hsum_eq, mul_assoc]
    have hdist : diffusionDistSq σ σ p.1 (Y₁ p.1 p.2) (Y₂ p.1 p.2) ≤
        L_T ^ 2 * ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 :=
      le_trans (le_add_of_nonneg_left (sq_nonneg _))
        ((hasUniformLipschitzCoeff_iff.mp hlip).2 p.1 hp (Y₁ p.1 p.2) (Y₂ p.1 p.2))
    exact mul_le_mul_of_nonneg_left hdist (sq_nonneg ε)

private lemma sdePicardStep_sub_bounds {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp x₀ 2 P) {Y₁ Y₂ : ℝ≥0 → Ω → EuclideanSpace ℝ n}
    (hY₁_pred : IsStronglyPredictable ℱ Y₁)
    (hY₁_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry Y₁) 2 ((timeMeasure T).prod P))
    (hY₂_pred : IsStronglyPredictable ℱ Y₂)
    (hY₂_lp : ∀ T : ℝ≥0, MemLp (Function.uncurry Y₂) 2 ((timeMeasure T).prod P))
    {T : ℝ≥0} {L_T : ℝ} (hlip : HasUniformLipschitzCoeff T L_T b σ) :
    let Z₁ := sdePicardStep ℱ W P hW b σ ε x₀ Y₁
    let Z₂ := sdePicardStep ℱ W P hW b σ ε x₀ Y₂
    let L : ℝ := 3 * (T : ℝ) * L_T ^ 2 + 12 * (Fintype.card ι : ℝ) * ε ^ 2 * L_T ^ 2
    (∀ s ≤ T, ∫ ω, ‖Z₁ s ω - Z₂ s ω‖ ^ 2 ∂P ≤
        L * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ∧
      ∫ ω, (sSup ((fun s ↦ ‖Z₁ s ω - Z₂ s ω‖) '' Set.Icc 0 T)) ^ 2 ∂P ≤
        L * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
  intro Z₁ Z₂ L
  have hZ₁ := isVectorMultiItoProcess_sdePicardStep (hW := hW) hW_cont hb_meas hσ_meas hgrow ε
    hx₀_meas hx₀_lp hY₁_pred hY₁_lp
  have hZ₂ := isVectorMultiItoProcess_sdePicardStep (hW := hW) hW_cont hb_meas hσ_meas hgrow ε
    hx₀_meas hx₀_lp hY₂_pred hY₂_lp
  have hZ_diff : IsVectorMultiItoProcess ℱ W P hW (Z₁ - Z₂) 0
      (fun s ω ↦ b s (Y₁ s ω) - b s (Y₂ s ω))
      (fun k s ω ↦ ε • (σ k s (Y₁ s ω) - σ k s (Y₂ s ω))) := by
    convert hZ₁.sub hW_cont hZ₂ using 1
    · exact (sub_self x₀).symm
    · ext k s ω i; simp [mul_sub]
  refine ⟨fun s hsT ↦ ?_, ?_⟩
  · obtain ⟨hdr_s, hdf_s⟩ :=
      coeff_diff_sq_bounds hb_meas hσ_meas hgrow ε hY₁_pred hY₁_lp hY₂_pred hY₂_lp hlip hsT
    have h1 : ∫ ω, ‖(Z₁ - Z₂) s ω‖ ^ 2 ∂P ≤
        3 * (s : ℝ) * (∑ i : n,
          ∫ p, ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
            ∂((timeMeasure s).prod P)) +
        3 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι,
          ∫ p, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
            ∂((timeMeasure s).prod P)) := by
      rw [integral_norm_sq_euclidean_eq (hZ_diff.memLp s)]
      calc ∑ i : n, ∫ ω, (((Z₁ - Z₂) s ω).ofLp i) ^ 2 ∂P
          ≤ ∑ i : n, (3 * (∫ _ω, ((0 : EuclideanSpace ℝ n).ofLp i) ^ 2 ∂P) +
              3 * (s : ℝ) * (∫ p, ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
                ∂((timeMeasure s).prod P)) +
              3 * (Fintype.card ι : ℝ) * ∑ k : ι,
                ∫ p, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
                  ∂((timeMeasure s).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Pi.zero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using
                (hZ_diff i).integral_sq_le_of_le hW_cont le_rfl
        _ = _ := by
            simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_add,
              Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
    have hD_nn : 0 ≤ ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have hm1 := mul_le_mul_of_nonneg_left hdr_s (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hdf_s
      (by positivity : (0 : ℝ) ≤ 3 * (Fintype.card ι : ℝ))
    have hmulA : 3 * (s : ℝ) * (L_T ^ 2 * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2
          ∂((timeMeasure s).prod P)) ≤
        3 * (T : ℝ) * L_T ^ 2 * ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2
          ∂((timeMeasure s).prod P) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hD_nn
    have hmulC : 3 * (Fintype.card ι : ℝ) * (ε ^ 2 * L_T ^ 2 *
          ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P)) ≤
        12 * (Fintype.card ι : ℝ) * ε ^ 2 * L_T ^ 2 *
          ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by
      have hcoef : 3 * (Fintype.card ι : ℝ) * (ε ^ 2 * L_T ^ 2) ≤
          12 * (Fintype.card ι : ℝ) * ε ^ 2 * L_T ^ 2 := by
        nlinarith [mul_nonneg hcard_nn (mul_nonneg (sq_nonneg ε) (sq_nonneg L_T))]
      calc 3 * (Fintype.card ι : ℝ) * (ε ^ 2 * L_T ^ 2 *
              ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P))
          = (3 * (Fintype.card ι : ℝ) * (ε ^ 2 * L_T ^ 2)) *
              ∫ p, ‖Y₁ p.1 p.2 - Y₂ p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hD_nn
    dsimp only [L, Pi.sub_apply] at h1 hm1 hm2 hmulA hmulC ⊢
    linarith
  · obtain ⟨hdr_T, hdf_T⟩ :=
      coeff_diff_sq_bounds hb_meas hσ_meas hgrow ε hY₁_pred hY₁_lp hY₂_pred hY₂_lp hlip le_rfl
    let S_vec (ω : Ω) : ℝ := sSup ((fun s ↦ ‖(Z₁ - Z₂) s ω‖) '' Set.Icc 0 T)
    let S_coord (i : n) (ω : Ω) : ℝ := sSup ((fun s ↦ |((Z₁ - Z₂) s ω).ofLp i|) '' Set.Icc 0 T)
    have hpw_le : ∀ᵐ ω ∂P, (S_vec ω) ^ 2 ≤ ∑ i : n, (S_coord i ω) ^ 2 := by
      filter_upwards [hZ_diff.ae_continuous,
        ae_all_iff.mpr fun i : n ↦ (hZ_diff i).ae_continuous_X] with ω hω hωi
      have hnn : 0 ≤ ∑ i : n, (S_coord i ω) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsup_le : S_vec ω ≤ Real.sqrt (∑ i : n, (S_coord i ω) ^ 2) := by
        refine csSup_le ⟨‖(Z₁ - Z₂) 0 ω‖, 0, ⟨le_rfl, zero_le⟩, rfl⟩ ?_
        rintro _ ⟨s, hs, rfl⟩
        change ‖(Z₁ - Z₂) s ω‖ ≤ _
        rw [← Real.sqrt_sq (norm_nonneg ((Z₁ - Z₂) s ω)), EuclideanSpace.norm_sq_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (le_csSup (isCompact_Icc.image (hωi i).abs).bddAbove ⟨s, hs, rfl⟩) 2
      have hnn_vec : 0 ≤ S_vec ω :=
        (norm_nonneg ((Z₁ - Z₂) 0 ω)).trans
          (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
      exact (pow_le_pow_left₀ hnn_vec hsup_le 2).trans_eq (Real.sq_sqrt hnn)
    have h1 : ∫ ω, (S_vec ω) ^ 2 ∂P ≤ ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P :=
      (integral_mono_ae (hZ_diff.memLp_sSup_norm_Icc hW_cont T).integrable_sq
        (integrable_finsetSum Finset.univ fun i _ ↦
          ((hZ_diff i).memLp_sSup_abs_Icc hW_cont T).integrable_sq) hpw_le).trans_eq
        (integral_finsetSum Finset.univ fun i _ ↦
          ((hZ_diff i).memLp_sSup_abs_Icc hW_cont T).integrable_sq)
    have h2 : ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P ≤
        3 * (T : ℝ) * (∑ i : n,
          ∫ p, ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
            ∂((timeMeasure T).prod P)) +
        12 * (Fintype.card ι : ℝ) * (∑ i : n, ∑ k : ι,
          ∫ p, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
            ∂((timeMeasure T).prod P)) := by
      calc ∑ i : n, ∫ ω, (S_coord i ω) ^ 2 ∂P
          ≤ ∑ i : n, (3 * (∫ _ω, ((0 : EuclideanSpace ℝ n).ofLp i) ^ 2 ∂P) +
              3 * (T : ℝ) * (∫ p, ((b p.1 (Y₁ p.1 p.2) - b p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
                ∂((timeMeasure T).prod P)) +
              12 * (Fintype.card ι : ℝ) * ∑ k : ι,
                ∫ p, (ε * (σ k p.1 (Y₁ p.1 p.2) - σ k p.1 (Y₂ p.1 p.2)).ofLp i) ^ 2
                  ∂((timeMeasure T).prod P)) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa only [Pi.zero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using
                (hZ_diff i).integral_sq_sSup_abs_le hW_cont T
        _ = _ := by
            simp only [WithLp.ofLp_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, integral_zero, mul_zero, zero_add,
              Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm1 := mul_le_mul_of_nonneg_left hdr_T (by positivity : (0 : ℝ) ≤ 3 * (T : ℝ))
    have hm2 := mul_le_mul_of_nonneg_left hdf_T
      (by positivity : (0 : ℝ) ≤ 12 * (Fintype.card ι : ℝ))
    dsimp only [S_vec, L, Pi.sub_apply] at h1 h2 hm1 hm2 ⊢
    linarith

private lemma picard_horizon_envelope {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasUniformLipschitzCoeff T L_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp x₀ 2 P) (T : ℝ≥0) :
    let Y := sdePicardIter ℱ W P hW b σ ε x₀
    let Δ (m : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y (m + 1) - Y m
    let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun s ↦ ‖Δ m s ω‖) '' Set.Icc 0 T)
    (∀ m : ℕ, MemLp (S m) 2 P) ∧
      MemLp (fun ω ↦ ∑' m : ℕ, S m ω) 2 P ∧
      ∀ᵐ ω ∂P,
        (∀ m : ℕ, Continuous (fun t ↦ Δ m t ω)) ∧
        (∀ m : ℕ, 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ m s ω‖ ≤ S m ω) ∧
        Summable (fun m : ℕ ↦ S m ω) := by
  intro Y Δ S
  choose a_m d_m hY using isVectorMultiItoProcess_sdePicardIter (hW := hW) hW_cont
    hb_meas hσ_meas hgrow ε hx₀_meas hx₀_lp
  have hΔ (m : ℕ) : IsVectorMultiItoProcess ℱ W P hW (Δ m) 0 (a_m (m + 1) - a_m m)
      (d_m (m + 1) - d_m m) := by
    simpa only [Δ, sub_self] using (hY (m + 1)).sub hW_cont (hY m)
  have hSm_lp (m : ℕ) : MemLp (S m) 2 P := (hΔ m).memLp_sSup_norm_Icc hW_cont T
  obtain ⟨L_T, hlip_T⟩ := hlip T
  let L : ℝ := 3 * (T : ℝ) * L_T ^ 2 + 12 * (Fintype.card ι : ℝ) * ε ^ 2 * L_T ^ 2
  have hL_nn : 0 ≤ L := by positivity
  let C₀ : ℝ := ∫ ω, (S 0 ω) ^ 2 ∂P
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep (m : ℕ) := sdePicardStep_sub_bounds (hW := hW) hW_cont hb_meas hσ_meas hgrow ε
    hx₀_meas hx₀_lp (hY (m + 1)).isStronglyPredictable ((hY (m + 1)).memLp_timeMeasure hW_cont)
    (hY m).isStronglyPredictable ((hY m).memLp_timeMeasure hW_cont) hlip_T
  have hdecay : ∀ m : ℕ,
      (∀ s ≤ T, ∫ ω, ‖Δ m s ω‖ ^ 2 ∂P ≤ C₀ * (L * (s : ℝ)) ^ m / (m.factorial : ℝ)) ∧
        ∫ ω, (S m ω) ^ 2 ∂P ≤ C₀ * (L * (T : ℝ)) ^ m / (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      refine ⟨fun s hsT ↦ ?_, le_rfl⟩
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm ((hΔ 0).memLp s).aestronglyMeasurable).mp
          ((hΔ 0).memLp s))
        (hSm_lp 0).integrable_sq ((hΔ 0).ae_continuous.mono fun ω hω ↦ ?_)
      dsimp only
      exact pow_le_pow_left₀ (norm_nonneg _)
        (le_csSup (isCompact_Icc.image hω.norm).bddAbove ⟨s, ⟨zero_le, hsT⟩, rfl⟩) 2
    | succ m ih =>
      have hprod_le : ∀ s ≤ T,
          ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) ≤
            C₀ * L ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
        intro s hsT
        have hΔ_tm : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Δ m p.1 p.2‖ ^ 2)
            ((timeMeasure s).prod P) :=
          (memLp_two_iff_integrable_sq_norm
            ((hΔ m).memLp_timeMeasure hW_cont s).aestronglyMeasurable).mp
              ((hΔ m).memLp_timeMeasure hW_cont s)
        rw [integral_prod _ hΔ_tm, timeMeasure_eq_nnvolume_restrict]
        have hpow_int : IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) (Set.Ioc 0 s) nnvolume := by
          rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
          have hmem : MemLp (fun u : ℝ≥0 ↦ (u : ℝ) ^ m) 2 (timeMeasure s) := by
            refine MemLp.of_bound
              (NNReal.continuous_coe.measurable.pow_const m).aestronglyMeasurable ((s : ℝ) ^ m) ?_
            rw [timeMeasure_eq_nnvolume_restrict]
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
            rw [Real.norm_of_nonneg (pow_nonneg u.coe_nonneg m)]
            exact pow_le_pow_left₀ u.coe_nonneg (NNReal.coe_le_coe.mpr hu.2) m
          exact hmem.integrable one_le_two
        have hrhs_int : IntegrableOn
            (fun u : ℝ≥0 ↦ (C₀ * L ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m)
            (Set.Ioc 0 s) nnvolume := hpow_int.const_mul _
        have hae_le : ∀ᵐ u ∂(nnvolume.restrict (Set.Ioc 0 s)),
            (∫ ω, ‖Δ m u ω‖ ^ 2 ∂P) ≤
              (C₀ * L ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          refine (ih.1 u (hu.2.trans hsT)).trans_eq ?_
          rw [mul_pow]; ring
        calc ∫ u in Set.Ioc 0 s, (∫ ω, ‖Δ m u ω‖ ^ 2 ∂P) ∂nnvolume
            ≤ ∫ u in Set.Ioc 0 s,
                ((C₀ * L ^ m / (m.factorial : ℝ)) * (u : ℝ) ^ m) ∂nnvolume := by
              refine integral_mono_ae ?_ hrhs_int hae_le
              simpa only [← timeMeasure_eq_nnvolume_restrict] using hΔ_tm.integral_prod_left
          _ = (C₀ * L ^ m / (m.factorial : ℝ)) *
                ((s : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
              rw [integral_const_mul, setIntegral_Ioc_coe_pow_nnvolume]
          _ = C₀ * L ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [Nat.factorial_succ, Nat.cast_mul]; ring
      refine ⟨fun s hsT ↦ ?_, ?_⟩
      · calc ∫ ω, ‖Δ (m + 1) s ω‖ ^ 2 ∂P
            ≤ L * ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure s).prod P) := (hstep m).1 s hsT
          _ ≤ L * (C₀ * L ^ m * (s : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hprod_le s hsT) hL_nn
          _ = C₀ * (L * (s : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [mul_pow, pow_succ']; ring
      · calc ∫ ω, (S (m + 1) ω) ^ 2 ∂P
            ≤ L * ∫ p, ‖Δ m p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := (hstep m).2
          _ ≤ L * (C₀ * L ^ m * (T : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hprod_le T le_rfl) hL_nn
          _ = C₀ * (L * (T : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
              rw [mul_pow, pow_succ']; ring
  let bnd (m : ℕ) : ℝ := Real.sqrt (C₀ * (L * (T : ℝ)) ^ m / (m.factorial : ℝ))
  have hbnd_sum : Summable bnd :=
    summable_sqrt_mul_pow_div_factorial C₀ (L * (T : ℝ)) hC₀_nn (by positivity)
  have heLp_le (m : ℕ) : eLpNorm (S m) 2 P ≤ ENNReal.ofReal (bnd m) :=
    eLpNorm_two_le_ofReal_sqrt (hSm_lp m) (by positivity) (hdecay m).2
  have htsum_ne_top : (∑' m : ℕ, eLpNorm (S m) 2 P) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum heLp_le) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _) hbnd_sum]
    exact ENNReal.ofReal_lt_top
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let g (m : ℕ) : Lp ℝ 2 P := (hSm_lp m).toLp (S m)
  have hg_ne_top : (∑' m : ℕ, ‖g m‖ₑ) ≠ ⊤ := by
    simpa only [g, Lp.eNorm_toLp] using htsum_ne_top
  have hStot_lp : MemLp (fun ω ↦ ∑' m : ℕ, S m ω) 2 P := by
    have hae_g : ∀ᵐ ω ∂P, ∀ m : ℕ, g m ω = S m ω :=
      ae_all_iff.mpr fun m ↦ (hSm_lp m).coeFn_toLp
    have hae_eq : ⇑(∑' m : ℕ, g m) =ᵐ[P] fun ω ↦ ∑' m : ℕ, S m ω := by
      filter_upwards [Lp.coeFn_tsum hg_ne_top, hae_g] with ω h1 h2
      exact h1.trans (tsum_congr h2)
    exact (Lp.memLp (∑' m : ℕ, g m)).ae_eq hae_eq
  have hae_sum_norm := summable_norm_of_tsum_eLpNorm_ne_top one_le_two htsum_ne_top
  refine ⟨hSm_lp, hStot_lp, ?_⟩
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ (hΔ m).ae_continuous, hae_sum_norm] with ω hc hsum_n
  have hS_props (m : ℕ) : 0 ≤ S m ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Δ m s ω‖ ≤ S m ω := by
    have hbdd : BddAbove ((fun s ↦ ‖Δ m s ω‖) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (hc m).norm).bddAbove
    exact ⟨(norm_nonneg (Δ m 0 ω)).trans (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩),
      fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩⟩
  refine ⟨hc, hS_props, hsum_n.congr fun m ↦ Real.norm_of_nonneg (hS_props m).1⟩

private lemma picard_horizon_remainder {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasUniformLipschitzCoeff T L_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n} (hx₀_meas : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_lp : MemLp x₀ 2 P)
    (hX_pred : IsStronglyPredictable ℱ (sdePicardLimit ℱ W P hW b σ ε x₀)) (T : ℝ≥0) :
    let Y := sdePicardIter ℱ W P hW b σ ε x₀
    let X := sdePicardLimit ℱ W P hW b σ ε x₀
    ∃ rem : ℕ → Ω → ℝ,
      (∀ N, MemLp (rem N) 2 P) ∧
      MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) ∧
      MemLp (X T) 2 P ∧
      (∀ᵐ ω ∂P, ∀ N : ℕ, 0 ≤ rem N ω ∧ ∀ s ∈ Set.Icc 0 T, ‖Y N s ω - X s ω‖ ≤ rem N ω) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
  intro Y X
  let Δ (m : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y (m + 1) - Y m
  obtain ⟨hSm_lp, hStot_lp, hae_env⟩ := picard_horizon_envelope hW hW_cont hb_meas hσ_meas
    hgrow hlip ε hx₀_meas hx₀_lp T
  let S (m : ℕ) (ω : Ω) : ℝ := sSup ((fun s ↦ ‖Δ m s ω‖) '' Set.Icc 0 T)
  let Stot (ω : Ω) : ℝ := ∑' m : ℕ, S m ω
  let rem (N : ℕ) (ω : Ω) : ℝ := Stot ω - ∑ m ∈ Finset.range N, S m ω
  have hrem_lp (N : ℕ) : MemLp (rem N) 2 P :=
    hStot_lp.sub (memLp_finsetSum (Finset.range N) fun m _ ↦ hSm_lp m)
  have hae_rem : ∀ᵐ ω ∂P, ∀ N : ℕ,
      0 ≤ rem N ω ∧ rem N ω ≤ Stot ω ∧
      ∀ s ∈ Set.Icc 0 T, ‖X s ω‖ ≤ ‖x₀ ω‖ + Stot ω ∧ ‖Y N s ω - X s ω‖ ≤ rem N ω := by
    filter_upwards [hae_env] with ω ⟨_, hS_bds, hS_sum⟩ N
    have hS_nn (m : ℕ) : 0 ≤ S m ω := (hS_bds m).1
    have hrem_nn : 0 ≤ rem N ω :=
      sub_nonneg.mpr (hS_sum.sum_le_tsum (Finset.range N) fun m _ ↦ hS_nn m)
    have hrem_le : rem N ω ≤ Stot ω :=
      sub_le_self _ (Finset.sum_nonneg fun m _ ↦ hS_nn m)
    refine ⟨hrem_nn, hrem_le, fun s hs ↦ ?_⟩
    have hΔ_le (m : ℕ) : ‖Δ m s ω‖ ≤ S m ω := (hS_bds m).2 s hs
    have hΔ_sum_n : Summable (fun m : ℕ ↦ ‖Δ m s ω‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hΔ_le hS_sum
    have hΔ_sum : Summable (fun m : ℕ ↦ Δ m s ω) := hΔ_sum_n.of_norm
    have hX_le : ‖X s ω‖ ≤ ‖x₀ ω‖ + Stot ω := by
      have hts : ‖∑' m : ℕ, Δ m s ω‖ ≤ Stot ω :=
        (norm_tsum_le_tsum_norm hΔ_sum_n).trans (hΔ_sum_n.tsum_le_tsum hΔ_le hS_sum)
      have hX_def : X s ω = x₀ ω + ∑' m : ℕ, Δ m s ω := rfl
      rw [hX_def]
      exact (norm_add_le (x₀ ω) _).trans (add_le_add_right hts ‖x₀ ω‖)
    have hdiff_eq : X s ω - Y N s ω = ∑' k : ℕ, Δ (k + N) s ω := by
      have hX_def : X s ω = x₀ ω + ∑' m : ℕ, Δ m s ω := rfl
      have hYN : Y N s ω = x₀ ω + ∑ m ∈ Finset.range N, Δ m s ω :=
        sdePicardIter_eq_init_add_sum (hW := hW) N s ω
      rw [hX_def, hYN, ← hΔ_sum.sum_add_tsum_nat_add N]
      abel
    have htail_S : ∑' k : ℕ, S (k + N) ω = rem N ω := by
      dsimp only [rem, Stot]
      linarith [hS_sum.sum_add_tsum_nat_add N]
    have hdiff_le : ‖Y N s ω - X s ω‖ ≤ rem N ω := by
      rw [norm_sub_rev, hdiff_eq, ← htail_S]
      have hshift_n : Summable (fun k : ℕ ↦ ‖Δ (k + N) s ω‖) :=
        (summable_nat_add_iff N).mpr hΔ_sum_n
      have hshift_S : Summable (fun k : ℕ ↦ S (k + N) ω) :=
        (summable_nat_add_iff N).mpr hS_sum
      exact (norm_tsum_le_tsum_norm hshift_n).trans
        (hshift_n.tsum_le_tsum (fun k ↦ hΔ_le (k + N)) hshift_S)
    exact ⟨hX_le, hdiff_le⟩
  have hdom_lp : MemLp (fun ω ↦ ‖x₀ ω‖ + Stot ω) 2 P := hx₀_lp.norm.add hStot_lp
  have hXT_lp : MemLp (X T) 2 P := by
    have hm : AEStronglyMeasurable (X T) P :=
      ((hX_pred.stronglyAdapted T).mono (ℱ.le T)).aestronglyMeasurable
    refine hdom_lp.mono hm (hae_rem.mono fun ω hω ↦ ?_)
    have hb0 := (hω 0).2.2 T ⟨zero_le, le_rfl⟩
    rw [Real.norm_of_nonneg ((norm_nonneg (X T ω)).trans hb0.1)]
    exact hb0.1
  have hX_tm_lp : MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) := by
    have hm : AEStronglyMeasurable (Function.uncurry X) ((timeMeasure T).prod P) :=
      (hX_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hs_ae : ∀ᵐ s ∂(timeMeasure T), s ≤ T := by
      rw [timeMeasure_eq_nnvolume_restrict]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
    refine (hdom_lp.comp_snd (timeMeasure T)).mono hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
    have hb0 := (hp2 0).2.2 p.1 ⟨zero_le, hp1⟩
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg ((norm_nonneg _).trans hb0.1)]
    exact hb0.1
  have hrem_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, (rem N ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (bound := fun ω ↦ (Stot ω) ^ 2)
      (fun N ↦ (hrem_lp N).integrable_sq.aestronglyMeasurable)
      hStot_lp.integrable_sq
      (fun N ↦ hae_rem.mono fun ω hω ↦ by
        obtain ⟨hnn, hle, _⟩ := hω N
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ hnn hle 2)
      (hae_env.mono fun ω ⟨_, _, hS_sum⟩ ↦ by
        have ht0 : Tendsto (fun N ↦ Stot ω - ∑ m ∈ Finset.range N, S m ω)
            atTop (𝓝 (Stot ω - Stot ω)) :=
          tendsto_const_nhds.sub hS_sum.hasSum.tendsto_sum_nat
        have ht : Tendsto (fun N ↦ rem N ω) atTop (𝓝 0) := by
          simpa only [rem, sub_self] using ht0
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using ht.pow 2)
    rwa [integral_const, smul_zero] at hlim
  exact ⟨rem, hrem_lp, hX_tm_lp, hXT_lp,
    hae_rem.mono fun ω hω N ↦ ⟨(hω N).1, fun s hs ↦ ((hω N).2.2 s hs).2⟩, hrem_tendsto⟩

/-- **Global strong $L^2$ existence via Picard iteration** under uniform quadratic Lipschitz
continuity (`HasUniformLipschitzCoeff`) and linear growth (`HasLinearGrowthCoeff`) on every
compact horizon $[0, T]$, without requiring cross-orthogonality of the driving Brownian motions. -/
theorem exists_isPerturbedSDESolution_of_uniformLipschitz_linearGrowth
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasUniformLipschitzCoeff T L_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_lp : MemLp x₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ n, IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X := by
  let Y := sdePicardIter ℱ W P hW b σ ε x₀
  let Δ (m : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ n := Y (m + 1) - Y m
  let X := sdePicardLimit ℱ W P hW b σ ε x₀
  refine ⟨X, ?_⟩
  choose a_m d_m hY using isVectorMultiItoProcess_sdePicardIter (hW := hW) hW_cont
    hb_meas hσ_meas hgrow ε hx₀_meas hx₀_lp
  have hΔ (m : ℕ) : IsVectorMultiItoProcess ℱ W P hW (Δ m) 0 (a_m (m + 1) - a_m m)
      (d_m (m + 1) - d_m m) := by
    simpa only [Δ, sub_self] using (hY (m + 1)).sub hW_cont (hY m)
  have hX_pred : IsStronglyPredictable ℱ X := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hinit_p : IsStronglyPredictable ℱ (fun _ ω ↦ x₀ ω) :=
      (isVectorMultiItoProcess_const_init (W := W) (hW := hW) hW_cont
        hx₀_meas hx₀_lp).isStronglyPredictable
    have htsum_p : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ ∑' m : ℕ, Δ m p.1 p.2) :=
      StronglyMeasurable.tsum fun m ↦ (hΔ m).isStronglyPredictable
    exact hinit_p.add htsum_p
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := by
    have hK (K : ℕ) := (picard_horizon_envelope hW hW_cont hb_meas hσ_meas hgrow hlip ε
      hx₀_meas hx₀_lp (K : ℝ≥0)).2.2
    filter_upwards [ae_all_iff.mpr hK] with ω hω
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨K, hK_gt⟩ := exists_nat_gt t
    have hcontOn : ContinuousOn (fun s ↦ X s ω) (Set.Icc 0 (K : ℝ≥0)) :=
      continuousOn_const.add (continuousOn_tsum
        (fun m ↦ ((hω K).1 m).continuousOn) (hω K).2.2
        (fun m s hs ↦ ((hω K).2.1 m).2 s hs))
    exact hcontOn.continuousAt
      (Filter.mem_of_superset (Iic_mem_nhds hK_gt) fun s hs ↦ ⟨zero_le, hs⟩)
  have hhorizon (T : ℝ≥0) := picard_horizon_remainder hW hW_cont hb_meas hσ_meas hgrow hlip ε
    hx₀_meas hx₀_lp hX_pred T
  have hX_tm_lp (T : ℝ≥0) : MemLp (Function.uncurry X) 2 ((timeMeasure T).prod P) :=
    (hhorizon T).choose_spec.2.1
  let Z := sdePicardStep ℱ W P hW b σ ε x₀ X
  have hXZ_ae (t : ℝ≥0) : X t =ᵐ[P] Z t := by
    obtain ⟨rem, hrem_lp, hX_tm_t, hXt_lp, hae_rem, hrem_lim⟩ := hhorizon t
    obtain ⟨L_t, hlip_t⟩ := hlip t
    let L : ℝ := 3 * (t : ℝ) * L_t ^ 2 + 12 * (Fintype.card ι : ℝ) * ε ^ 2 * L_t ^ 2
    have hL_nn : 0 ≤ L := by positivity
    have hZ_proc := isVectorMultiItoProcess_sdePicardStep (hW := hW) hW_cont hb_meas hσ_meas
      hgrow ε hx₀_meas hx₀_lp hX_pred hX_tm_lp
    have hZt_lp : MemLp (Z t) 2 P := hZ_proc.memLp t
    have hXZ_int : Integrable (fun ω ↦ ‖X t ω - Z t ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hXt_lp.sub hZt_lp).aestronglyMeasurable).mp
        (hXt_lp.sub hZt_lp)
    have hle_seq (N : ℕ) : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤
        2 * (∫ ω, (rem (N + 1) ω) ^ 2 ∂P) +
          2 * L * (t : ℝ) * (∫ ω, (rem N ω) ^ 2 ∂P) := by
      have hstepN := (sdePicardStep_sub_bounds (hW := hW) hW_cont hb_meas hσ_meas hgrow ε
        hx₀_meas hx₀_lp (hY N).isStronglyPredictable ((hY N).memLp_timeMeasure hW_cont)
        hX_pred hX_tm_lp hlip_t).1 t le_rfl
      have hYN1_int : Integrable (fun ω ↦ ‖X t ω - Y (N + 1) t ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          (hXt_lp.sub ((hY (N + 1)).memLp t)).aestronglyMeasurable).mp
            (hXt_lp.sub ((hY (N + 1)).memLp t))
      have hY1Z_int : Integrable (fun ω ↦ ‖Y (N + 1) t ω - Z t ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          (((hY (N + 1)).memLp t).sub hZt_lp).aestronglyMeasurable).mp
            (((hY (N + 1)).memLp t).sub hZt_lp)
      have htri_sq : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤
          2 * (∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P) +
            2 * (∫ ω, ‖Y (N + 1) t ω - Z t ω‖ ^ 2 ∂P) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hYN1_int.const_mul 2) (hY1Z_int.const_mul 2)]
        refine integral_mono_ae hXZ_int ((hYN1_int.const_mul 2).add (hY1Z_int.const_mul 2))
          (.of_forall fun ω ↦ ?_)
        dsimp only
        have htr : ‖X t ω - Z t ω‖ ≤ ‖X t ω - Y (N + 1) t ω‖ + ‖Y (N + 1) t ω - Z t ω‖ :=
          norm_sub_le_norm_sub_add_norm_sub (X t ω) (Y (N + 1) t ω) (Z t ω)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
        nlinarith [sq_nonneg (‖X t ω - Y (N + 1) t ω‖ - ‖Y (N + 1) t ω - Z t ω‖)]
      have h1_le : ∫ ω, ‖X t ω - Y (N + 1) t ω‖ ^ 2 ∂P ≤ ∫ ω, (rem (N + 1) ω) ^ 2 ∂P := by
        refine integral_mono_ae hYN1_int (hrem_lp (N + 1)).integrable_sq
          (hae_rem.mono fun ω hω ↦ ?_)
        dsimp only; rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hω (N + 1)).2 t ⟨zero_le, le_rfl⟩) 2
      have h2_prod : ∫ p, ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P) ≤
          (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P := by
        have hdiff_lp := ((hY N).memLp_timeMeasure hW_cont t).sub hX_tm_t
        have hdiff_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2)
            ((timeMeasure t).prod P) :=
          (memLp_two_iff_integrable_sq_norm hdiff_lp.aestronglyMeasurable).mp hdiff_lp
        have hs_ae : ∀ᵐ s ∂(timeMeasure t), s ≤ t := by
          rw [timeMeasure_eq_nnvolume_restrict]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hs.2
        have hrem_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (rem N p.2) ^ 2)
            ((timeMeasure t).prod P) :=
          ((hrem_lp N).comp_snd (timeMeasure t)).integrable_sq
        calc ∫ p, ‖Y N p.1 p.2 - X p.1 p.2‖ ^ 2 ∂((timeMeasure t).prod P)
            ≤ ∫ p, (rem N p.2) ^ 2 ∂((timeMeasure t).prod P) := by
              refine integral_mono_ae hdiff_int hrem_prod ?_
              filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hs_ae,
                Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hae_rem] with p hp1 hp2
              exact pow_le_pow_left₀ (norm_nonneg _) ((hp2 N).2 p.1 ⟨zero_le, hp1⟩) 2
          _ = (t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P := by
              rw [integral_prod _ hrem_prod]; dsimp only
              rw [integral_const, smul_eq_mul, Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
      have hstepN' : ∫ ω, ‖Y (N + 1) t ω - Z t ω‖ ^ 2 ∂P ≤
          L * ((t : ℝ) * ∫ ω, (rem N ω) ^ 2 ∂P) :=
        hstepN.trans (mul_le_mul_of_nonneg_left h2_prod hL_nn)
      nlinarith
    have hrhs_lim : Tendsto (fun N : ℕ ↦
        2 * (∫ ω, (rem (N + 1) ω) ^ 2 ∂P) +
          2 * L * (t : ℝ) * (∫ ω, (rem N ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using
        ((hrem_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).add
          (hrem_lim.const_mul (2 * L * (t : ℝ)))
    have hle0 : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (.of_forall hle_seq)
    have heq0 : ∫ ω, ‖X t ω - Z t ω‖ ^ 2 ∂P = 0 :=
      le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hXZ_int).mp heq0]
      with ω hω
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))
  rw [isPerturbedSDESolution_iff]
  intro i
  rw [isMultiItoProcess_iff]
  refine ⟨(stronglyMeasurable_euclidean_iff.mp hx₀_meas) i,
    (memLp_two_euclidean_iff.mp hx₀_lp) i,
    (isStronglyPredictable_euclidean_iff.mp hX_pred) i,
    (ae_continuous_euclidean_iff.mp hX_cont) i,
    fun t ↦ (memLp_two_euclidean_iff.mp (hhorizon t).choose_spec.2.2.1) i,
    brownianIntegrable_drift_comp hb_meas hgrow hX_pred hX_tm_lp i,
    fun k ↦ by
      simpa only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using
        brownianIntegrable_diff_comp hσ_meas hgrow hX_pred hX_tm_lp ε k i,
    fun t ↦ (hXZ_ae t).mono fun ω hω ↦ by
      dsimp only
      rw [hω]
      simp only [Z, sdePicardStep, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]⟩

/-- **Global strong $L^2$ existence via Picard iteration** for the perturbed SDE
`\eqref{perturbed sde}` (and truncated SDE `\eqref{approximate-diffusion}`, `main.tex`,
line 362) under global sum-Lipschitz (`HasSumLipschitzCoeff`) and linear growth
(`HasLinearGrowthCoeff`) conditions on every compact horizon $[0, T]$. -/
theorem exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : ∀ k : ι, IsFilteredPreBrownianReal ℱ (W k) P)
    (hW_cont : ∀ k : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    {σ : ι → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hσ_meas : ∀ k : ι, Measurable (Function.uncurry (σ k)))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ)
    (hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasSumLipschitzCoeff T L_T b σ)
    (ε : ℝ) {x₀ : Ω → EuclideanSpace ℝ n}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_lp : MemLp x₀ 2 P) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ n, IsPerturbedSDESolution ℱ W P hW b σ ε x₀ X :=
  exists_isPerturbedSDESolution_of_uniformLipschitz_linearGrowth hW hW_cont hb_meas hσ_meas hgrow
    (fun T ↦ let ⟨L_T, hL⟩ := hlip T; ⟨L_T, hL.hasUniformLipschitzCoeff⟩) ε hx₀_meas hx₀_lp

/-- **Global strong $L^2$ existence via Picard iteration** for the unperturbed differential
equation `\eqref{ode}` (`main.tex`, lines 110–113) under global Lipschitz and linear growth
conditions on every compact horizon $[0, T]$, requiring no driving Brownian motion. -/
theorem exists_isODESolution_of_sumLipschitz_linearGrowth
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {b : ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hb_meas : Measurable (Function.uncurry b))
    (hgrow : ∀ T : ℝ≥0, ∃ K_T : ℝ, 0 ≤ K_T ∧ ∀ t ≤ T, ∀ x : EuclideanSpace ℝ n,
      ‖b t x‖ ^ 2 ≤ K_T ^ 2 * (1 + ‖x‖ ^ 2))
    (hlip : ∀ T : ℝ≥0, ∃ L_T : ℝ, 0 ≤ L_T ∧ ∀ t ≤ T, ∀ x y : EuclideanSpace ℝ n,
      ‖b t x - b t y‖ ≤ L_T * ‖x - y‖)
    {x₀ : Ω → EuclideanSpace ℝ n}
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hx₀_lp : MemLp x₀ 2 P) :
    ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ n, IsODESolution ℱ P b x₀ x := by
  let W0 : Empty → ℝ≥0 → Ω → ℝ := Empty.elim
  let σ0 : Empty → ℝ≥0 → EuclideanSpace ℝ n → EuclideanSpace ℝ n := Empty.elim
  have hgrow0 : ∀ T : ℝ≥0, ∃ K_T : ℝ, HasLinearGrowthCoeff T K_T b σ0 := fun T ↦ by
    obtain ⟨K_T, hK_nn, hK⟩ := hgrow T
    refine ⟨K_T, hasLinearGrowthCoeff_iff.mpr ⟨hK_nn, fun t ht x ↦ ?_⟩⟩
    simpa [diffusionNormSq_apply] using hK t ht x
  have hlip0 : ∀ T : ℝ≥0, ∃ L_T : ℝ, HasSumLipschitzCoeff T L_T b σ0 := fun T ↦ by
    obtain ⟨L_T, hL_nn, hL⟩ := hlip T
    refine ⟨L_T, hasSumLipschitzCoeff_iff.mpr ⟨hL_nn, fun t ht x y ↦ ?_⟩⟩
    simpa [diffusionDistSq_apply] using hL t ht x y
  obtain ⟨x, hx⟩ := exists_isPerturbedSDESolution_of_sumLipschitz_linearGrowth
    (W := W0) (σ := σ0) (fun k ↦ k.elim) (fun k ↦ k.elim) hb_meas (fun k ↦ k.elim)
    hgrow0 hlip0 0 hx₀_meas hx₀_lp
  refine ⟨x, isODESolution_iff.mpr fun i ↦ ?_⟩
  have hi := hx.coord i
  rw [isMultiItoProcess_iff] at hi
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := hi
  refine ⟨h1, h2, h3, h4, h5, h6, fun t ↦ ?_⟩
  filter_upwards [h8 t] with ω hω
  simpa using hω

end PicardExistence

end Papers.arxiv_2211_03839

end
end
