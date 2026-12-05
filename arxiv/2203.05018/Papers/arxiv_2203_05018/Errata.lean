module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chentong Li, Changsheng Zhou, Junmin Liu,
   Yao Rong, "Application of neural-network hybrid models in estimating the infection functions
   of nonlinear epidemic models", arXiv:2203.05018 (v1), https://arxiv.org/abs/2203.05018.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2203_05018.EpidemicModels

/-!
# Source Discrepancy Counterexamples for `arXiv:2203.05018v1`

This module provides concrete, self-contained counterexamples illustrating the three mathematical
discrepancies in `main.tex` (`arXiv:2203.05018v1`) documented in
`README.md#formalization-notes`:

1. **Erratum 1 (Squared $L^2$ integral vs. $L^2$ norm, Section 3, line 107)**: the un-rooted
   squared $L^2$ integral `l2SqIntegral T u = ∫ t in 0..T, ‖u t‖ ^ 2` violates the triangle
   inequality and reverse triangle inequality (whereas `l2Norm T u = Real.sqrt (l2SqIntegral T u)`
   satisfies both).
2. **Erratum 2 (Small oscillation vs. small derivative in Theorem 1, lines 124 and 140)**:
   `|L θ₁ - L θ₀| < ε` for all `θ₁ ∈ Metric.ball θ₀ a` does not imply `|deriv L θ₀| < ε` when
   `0 < a < 2`.
3. **Erratum 3 (Disease-free identifiability collapse in Theorem 2, line 161)**: at the
   disease-free equilibrium `x₀ = (S*, 0)`, `targetLoss` vanishes identically for every parameter
   `θ` with `1 ≤ R₀ (f_θ)` even when `‖f_θ - f*‖ ≥ 1`, confirming the necessity of the
   non-vanishing infected trajectory hypothesis in Theorem 2.

## Main declarations

- `erratum1_l2SqIntegral_not_triangle`: explicit counterexample showing `l2SqIntegral` violates
  the triangle inequality and reverse triangle inequality.
- `erratum2_small_oscillation_large_deriv`: explicit sinusoidal counterexample showing oscillation
  `< ε` on `Metric.ball 0 a` (`0 < a < 2`) does not bound `|deriv L 0|` by `ε`.
- `erratum3_dfe_loss_zero_despite_distinct_control`: explicit counterexample on
  `saturatedWitnessSys` showing `targetLoss = 0` at `x₀ = xDFE` despite `|f₁ t - f₂ t| = 1`.

## Source correspondence

From `main.tex` (`arXiv:2203.05018v1`, Section 3):

- Line 107 & lines 133–136: `erratum1_l2SqIntegral_not_triangle`.
- Theorem 1 (`\label{th:gradient}`, lines 124 & 140): `erratum2_small_oscillation_large_deriv`.
- Theorem 2 (`\label{th:existence}`, line 161): `erratum3_dfe_loss_zero_despite_distinct_control`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2203_05018

/-- **Erratum 1 counterexample**: on `[0, 1]`, the un-rooted squared $L^2$ integral
`l2SqIntegral 1 u = ∫ t in 0..1, ‖u t‖ ^ 2` violates both the triangle inequality
(`l2SqIntegral 1 (u + v) > l2SqIntegral 1 u + l2SqIntegral 1 v`) and the reverse triangle
inequality (`|l2SqIntegral 1 (u - D) - l2SqIntegral 1 (v - D)| > l2SqIntegral 1 (u - v)`). -/
theorem erratum1_l2SqIntegral_not_triangle :
    let u : ℝ → ℝ := fun _ ↦ 2
    let v : ℝ → ℝ := fun _ ↦ 0
    let D : ℝ → ℝ := fun _ ↦ 3
    l2SqIntegral 1 (u - v) < |l2SqIntegral 1 (u - D) - l2SqIntegral 1 (v - D)| := by
  intro u v D
  have huv : l2SqIntegral 1 (u - v) = 4 := by
    simp [l2SqIntegral_def, u, v]
    norm_num
  have huD : l2SqIntegral 1 (u - D) = 1 := by
    simp [l2SqIntegral_def, u, D]
    norm_num
  have hvD : l2SqIntegral 1 (v - D) = 9 := by
    simp [l2SqIntegral_def, v, D]
    norm_num
  rw [huv, huD, hvD]
  norm_num

/-- **Erratum 2 counterexample**: for any `ε > 0` and radius `0 < a < 2`, the smooth function
$L(\theta) = \frac{\varepsilon}{3} \sin(6 \theta / a)$ satisfies $|L(\theta) - L(0)| < \varepsilon$
for all $\theta \in (-a, a)$, yet $|L'(0)| = \frac{2\varepsilon}{a} > \varepsilon$. -/
theorem erratum2_small_oscillation_large_deriv {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a) (ha2 : a < 2) :
    let lossFn : ℝ → ℝ := fun θ ↦ (ε / 3) * Real.sin (6 * θ / a)
    (∀ θ ∈ Metric.ball (0 : ℝ) a, |lossFn θ - lossFn 0| < ε) ∧ ε < |deriv lossFn 0| := by
  intro lossFn
  refine ⟨fun θ _ ↦ ?_, ?_⟩
  · have hsin : |Real.sin (6 * θ / a)| ≤ 1 := Real.abs_sin_le_one _
    simp only [lossFn, mul_zero, zero_div, Real.sin_zero, sub_zero, abs_mul,
      abs_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 3))]
    nlinarith
  · have hd : HasDerivAt lossFn ((ε / 3) * (Real.cos (6 * 0 / a) * (6 / a))) 0 := by
      have hlin : HasDerivAt (fun θ : ℝ ↦ 6 * θ / a) (6 / a) 0 := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using
          ((hasDerivAt_id (0 : ℝ)).const_mul (6 / a))
      exact ((Real.hasDerivAt_sin (6 * (0 : ℝ) / a)).comp (0 : ℝ) hlin).const_mul (ε / 3)
    rw [hd.deriv]
    simp only [mul_zero, zero_div, Real.cos_zero, one_mul]
    have hval : (ε / 3) * (6 / a) = 2 * ε / a := by ring
    rw [hval, abs_of_pos (div_pos (by linarith) ha0), lt_div_iff₀ ha0]
    nlinarith

/-- **Erratum 3 counterexample**: on the nontrivial hybrid epidemic system `saturatedWitnessSys`
started at the disease-free equilibrium $x_0 = (1, 0)$, the distinct continuous functions
$f_1(t) = 0$ and $f_2(t) = 1$ have identical infected trajectories ($x_I \equiv 0$) and zero
`targetLoss` (with $\alpha = 0$), even though $|f_1(t) - f_2(t)| = 1$ everywhere on $[0, 1]$. -/
theorem erratum3_dfe_loss_zero_despite_distinct_control :
    let f₁ : ℝ → ℝ := fun _ ↦ 0
    let f₂ : ℝ → ℝ := fun _ ↦ 1
    targetLoss saturatedWitnessConditions zero_le_one
        (HybridEpidemicSystem.dfe saturatedWitnessConditions.SStar) f₁
        saturatedWitnessConditions.hC6.R₀ 0 f₂ = 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |f₁ t - f₂ t| = 1 := by
  intro f₁ f₂
  refine ⟨?_, fun _ _ ↦ by simp [f₁, f₂]⟩
  have hint : l2SqIntegral 1 (fun t ↦
      (hybridSol saturatedWitnessConditions zero_le_one
        (HybridEpidemicSystem.dfe saturatedWitnessConditions.SStar) f₂ t).2 -
      (hybridSol saturatedWitnessConditions zero_le_one
        (HybridEpidemicSystem.dfe saturatedWitnessConditions.SStar) f₁ t).2) = 0 := by
    have heq : l2SqIntegral 1 (fun t ↦
        (hybridSol saturatedWitnessConditions zero_le_one
          (HybridEpidemicSystem.dfe saturatedWitnessConditions.SStar) f₂ t).2 -
        (hybridSol saturatedWitnessConditions zero_le_one
          (HybridEpidemicSystem.dfe saturatedWitnessConditions.SStar) f₁ t).2) =
        ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      refine integral_congr fun t ht ↦ ?_
      dsimp only
      rw [uIcc_of_le zero_le_one] at ht
      rw [infected_hybridSol_dfe saturatedWitnessConditions zero_le_one continuous_const ht,
        infected_hybridSol_dfe saturatedWitnessConditions zero_le_one continuous_const ht]
      simp
    rw [heq, intervalIntegral.integral_zero]
  simp [targetLoss_def, bifurcationLoss_def, standardLoss_def, l2Norm_eq_sqrt_l2SqIntegral,
    hint, bifurcationPenalty_def]

end Papers.arxiv_2203_05018
