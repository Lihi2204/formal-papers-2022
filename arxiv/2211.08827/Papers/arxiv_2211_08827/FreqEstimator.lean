module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kozachek, Alexey Bobtsov, and
   Nikolay Nikolaev, "Adaptive observer for a nonlinear system with partially unknown state
   matrix and delayed measurements", arXiv:2211.08827, https://arxiv.org/abs/2211.08827.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ExtremumDemodulation
public import Papers.arxiv_2211_08827.Plant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Papers.arxiv_2211_08827.DampingODE

/-!
# Frequency Estimator via 3-Stage LTI Filtering (Section 3.2)

Formalization of the frequency estimation scheme for $\omega_j$ ($v_j = \omega_j^2$) in
Kozachek, Bobtsov, and Nikolaev (`arXiv:2211.08827`, Section 3.2):

1. **Causal 3-stage LTI filter realization on `Set.Ici t₀`**:
   realizing $\frac{\lambda_1^3}{(p+\lambda_1)^3}$ on $\xi_j$ and $\beta_j$ via cascaded
   `ODE.IsLowPassFilterSolOn` stages (`z₁, z₂, z₃` and `w₁, w₂, w₃`), yielding algebraic
   expressions `Papers.arxiv_2211_08827.threeStageRegressor` ($\varphi_j$) and
   `Papers.arxiv_2211_08827.threeStageOutput` ($q_j$) without differentiating $\beta_j$ or
   taking higher derivatives of $\xi_j$.
2. **Steady-state harmonic response and filter transient**:
   exact algebraic harmonic filter step (`Papers.arxiv_2211_08827.harmonicFilterStepSin`,
   `Papers.arxiv_2211_08827.harmonicFilterStepCos`), 3-stage steady-state harmonic solution, and
   exponential decay of the initial-condition mismatch `q_j - \varphi_j \omega_j^2` via
   `Papers.arxiv_2211_08827.threeStageHomSol`.
3. **Gradient frequency estimator**:
   exponential convergence of $\hat{v}_j(t) \to \omega_j^2$,
   $\hat{\omega}_j(t) = \sqrt{|\hat{v}_j(t)|} \to \omega_j$, and
   $t |\hat{\omega}_j(t) - \omega_j| \to 0$ when $\theta_j \not\equiv 0$ (`a₁^2 + a₂^2 > 0`).
4. **Source discrepancy counterexamples and repairs**:
   - Line 295 (`+` instead of `-` in $q_j$);
   - Lines 289, 329–344 (filter initial-condition transient in $q_j = \varphi_j v_j + \delta_j$ and
     $\int_d^t$ vs $\int_0^t$).

## Main declarations

- `Papers.arxiv_2211_08827.threeStageRegressor`, `Papers.arxiv_2211_08827.threeStageOutput`,
  `Papers.arxiv_2211_08827.threeStageOutputPlus`, `Papers.arxiv_2211_08827.threeStageDiff₁`,
  `Papers.arxiv_2211_08827.threeStageDiff₂`, `Papers.arxiv_2211_08827.threeStageDiff₃`.
- `Papers.arxiv_2211_08827.harmonicFilterStepSin`,
  `Papers.arxiv_2211_08827.harmonicFilterStepCos`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_threeStageDiff_of_plant`.
- `Papers.arxiv_2211_08827.threeStageRegressor_exp_decay_to_harmonic`,
  `Papers.arxiv_2211_08827.threeStageOutput_sub_mul_sq_exp_decay`.
- `Papers.arxiv_2211_08827.freqSqEstError_exact_of_zero_transient`,
  `Papers.arxiv_2211_08827.omegaEst`, `Papers.arxiv_2211_08827.abs_omegaEst_sub_le`,
  `Papers.arxiv_2211_08827.freqEstimator_exp_convergence`,
  `Papers.arxiv_2211_08827.freqEstimator_tendsto`,
  `Papers.arxiv_2211_08827.exists_freqEstimator_convergence_witness`.
- Counterexamples and sharpness witnesses:
  `Papers.arxiv_2211_08827.exists_counterexample_threeStageOutputPlus`,
  `Papers.arxiv_2211_08827.exists_counterexample_zero_transient_linear_regression`,
  `Papers.arxiv_2211_08827.exists_counterexample_zero_amplitude_freqEstimator`.

## Source correspondence

`ifacconf.tex`, Section 3.2 (lines 264–348):
- Filtered operator equations (23), (24), (25):
  `Papers.arxiv_2211_08827.hasDerivWithinAt_threeStageDiff_of_plant`.
- Linear regression $q_j = \varphi_j v_j$ (lines 289–304):
  `Papers.arxiv_2211_08827.threeStageRegressor`, `Papers.arxiv_2211_08827.threeStageOutput`,
  `Papers.arxiv_2211_08827.threeStageOutput_sub_mul_sq_exp_decay`.
- Gradient estimator $\dot{\hat{v}}_j = \gamma_{1j} \varphi_j (q_j - \varphi_j \hat{v}_j)$ and
  (31): `Papers.arxiv_2211_08827.omegaEst`,
  `Papers.arxiv_2211_08827.freqEstimator_exp_convergence`,
  `Papers.arxiv_2211_08827.freqEstimator_tendsto`.

## Formalization Notes

- In `ifacconf.tex` line 295, $q_j$ is printed with `+` on the $\beta_j$ term instead of `-`,
  disproved on a genuine delayed plant in
  `Papers.arxiv_2211_08827.exists_counterexample_threeStageOutputPlus`.
- In `ifacconf.tex` lines 310 and 330, $\hat{v}_j$ is misprinted as $\hat{k}_j$; line 329
  misprints $\hat{v}_j$ as $\tilde{v}_j$; lines 289 and 335–344 omit the exponentially decaying
  filter initial-condition transient $\delta_j$ and integrate from $0$ rather than $d$
  (counterexample in
  `Papers.arxiv_2211_08827.exists_counterexample_zero_transient_linear_regression`).
- Frequency identifiability requires nonvanishing harmonic amplitude $a_1^2 + a_2^2 > 0$
  (necessity counterexample in
  `Papers.arxiv_2211_08827.exists_counterexample_zero_amplitude_freqEstimator`).
-/

public section

namespace Papers.arxiv_2211_08827

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### 1. Causal 3-Stage LTI Filter Realization -/

section ThreeStageFilterRealization

/-- Causal realization of the linear regression regressor
`\varphi_j = \frac{\lambda_1^3}{(p+\lambda_1)^3}\beta_j`
`- \frac{\lambda_1^3 p}{(p+\lambda_1)^3}\xi_j`
using the third-stage low-pass filter outputs `(z₂, z₃)` of `\xi_j` and `w₃` of `\beta_j`:
`threeStageRegressor lam₁ z₂ z₃ w₃ t = w₃ t - lam₁ * (z₂ t - z₃ t)`. -/
@[expose] def threeStageRegressor (lam₁ : ℝ) (z₂ z₃ w₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  w₃ t - lam₁ * (z₂ t - z₃ t)

theorem threeStageRegressor_def (lam₁ : ℝ) (z₂ z₃ w₃ : ℝ → ℝ) :
    threeStageRegressor lam₁ z₂ z₃ w₃ = fun t ↦ w₃ t - lam₁ * (z₂ t - z₃ t) := rfl

@[simp, grind =]
theorem threeStageRegressor_apply (lam₁ : ℝ) (z₂ z₃ w₃ : ℝ → ℝ) (t : ℝ) :
    threeStageRegressor lam₁ z₂ z₃ w₃ t = w₃ t - lam₁ * (z₂ t - z₃ t) := rfl

/-- Repaired causal realization of the linear regression target
`q_j = \frac{\lambda_1^3 p^3}{(p+\lambda_1)^3}\xi_j`
`- \frac{\lambda_1^3 p^2}{(p+\lambda_1)^3}\beta_j`
(correcting the `+` misprint in `ifacconf.tex` line 295 to `-`):
`lam₁^3 * (\xi t - 3 z₁ t + 3 z₂ t - z₃ t) - lam₁^2 * (w₁ t - 2 w₂ t + w₃ t)`. -/
@[expose] def threeStageOutput (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam₁ ^ 3 * (ξ t - 3 * z₁ t + 3 * z₂ t - z₃ t) - lam₁ ^ 2 * (w₁ t - 2 * w₂ t + w₃ t)

theorem threeStageOutput_def (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) :
    threeStageOutput lam₁ ξ z₁ z₂ z₃ w₁ w₂ w₃ =
      fun t ↦ lam₁ ^ 3 * (ξ t - 3 * z₁ t + 3 * z₂ t - z₃ t) -
        lam₁ ^ 2 * (w₁ t - 2 * w₂ t + w₃ t) := rfl

@[simp, grind =]
theorem threeStageOutput_apply (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) (t : ℝ) :
    threeStageOutput lam₁ ξ z₁ z₂ z₃ w₁ w₂ w₃ t =
      lam₁ ^ 3 * (ξ t - 3 * z₁ t + 3 * z₂ t - z₃ t) -
        lam₁ ^ 2 * (w₁ t - 2 * w₂ t + w₃ t) := rfl

/-- Literal expression from `ifacconf.tex` line 295 with `+` on the `\beta_j` term (kept for
the erratum counterexample). -/
@[expose] def threeStageOutputPlus (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam₁ ^ 3 * (ξ t - 3 * z₁ t + 3 * z₂ t - z₃ t) + lam₁ ^ 2 * (w₁ t - 2 * w₂ t + w₃ t)

theorem threeStageOutputPlus_def (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) :
    threeStageOutputPlus lam₁ ξ z₁ z₂ z₃ w₁ w₂ w₃ =
      fun t ↦ lam₁ ^ 3 * (ξ t - 3 * z₁ t + 3 * z₂ t - z₃ t) +
        lam₁ ^ 2 * (w₁ t - 2 * w₂ t + w₃ t) := rfl

@[simp, grind =]
theorem threeStageOutputPlus_apply (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) (t : ℝ) :
    threeStageOutputPlus lam₁ ξ z₁ z₂ z₃ w₁ w₂ w₃ t =
      lam₁ ^ 3 * (ξ t - 3 * z₁ t + 3 * z₂ t - z₃ t) +
        lam₁ ^ 2 * (w₁ t - 2 * w₂ t + w₃ t) := rfl

/-- First-stage filtered difference `r₁ = \dot{z}_1 - w₁ = \lambda_1(\xi - z_1) - w_1`. -/
@[expose] def threeStageDiff₁ (lam₁ : ℝ) (ξ z₁ w₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam₁ * (ξ t - z₁ t) - w₁ t

@[simp, grind =]
theorem threeStageDiff₁_apply (lam₁ : ℝ) (ξ z₁ w₁ : ℝ → ℝ) (t : ℝ) :
    threeStageDiff₁ lam₁ ξ z₁ w₁ t = lam₁ * (ξ t - z₁ t) - w₁ t := rfl

/-- Second-stage filtered difference `r₂ = \dot{z}_2 - w₂ = \lambda_1(z_1 - z_2) - w_2`. -/
@[expose] def threeStageDiff₂ (lam₁ : ℝ) (z₁ z₂ w₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam₁ * (z₁ t - z₂ t) - w₂ t

@[simp, grind =]
theorem threeStageDiff₂_apply (lam₁ : ℝ) (z₁ z₂ w₂ : ℝ → ℝ) (t : ℝ) :
    threeStageDiff₂ lam₁ z₁ z₂ w₂ t = lam₁ * (z₁ t - z₂ t) - w₂ t := rfl

/-- Third-stage filtered difference `r₃ = \dot{z}_3 - w₃ = \lambda_1(z_2 - z_3) - w_3`. -/
@[expose] def threeStageDiff₃ (lam₁ : ℝ) (z₂ z₃ w₃ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lam₁ * (z₂ t - z₃ t) - w₃ t

@[simp, grind =]
theorem threeStageDiff₃_apply (lam₁ : ℝ) (z₂ z₃ w₃ : ℝ → ℝ) (t : ℝ) :
    threeStageDiff₃ lam₁ z₂ z₃ w₃ t = lam₁ * (z₂ t - z₃ t) - w₃ t := rfl

/-- The regressor `\varphi_j` equals `-r₃`. -/
theorem threeStageRegressor_eq_neg_threeStageDiff₃ (lam₁ : ℝ) (z₂ z₃ w₃ : ℝ → ℝ) (t : ℝ) :
    threeStageRegressor lam₁ z₂ z₃ w₃ t = -threeStageDiff₃ lam₁ z₂ z₃ w₃ t := by
  simp only [threeStageRegressor_apply, threeStageDiff₃_apply]
  ring

/-- The repaired output `q_j` equals `\lambda_1^2 (r_1 - 2 r_2 + r_3)`. -/
theorem threeStageOutput_eq_lam_sq_mul_diffs (lam₁ : ℝ) (ξ z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ) (t : ℝ) :
    threeStageOutput lam₁ ξ z₁ z₂ z₃ w₁ w₂ w₃ t =
      lam₁ ^ 2 * (threeStageDiff₁ lam₁ ξ z₁ w₁ t - 2 * threeStageDiff₂ lam₁ z₁ z₂ w₂ t +
        threeStageDiff₃ lam₁ z₂ z₃ w₃ t) := by
  simp only [threeStageOutput_apply, threeStageDiff₁_apply, threeStageDiff₂_apply,
    threeStageDiff₃_apply]
  ring

/-- When `\xi` satisfies `\dot{\xi} = \beta + u_η` on `Set.Ici t₀` and `(z₁, z₂, z₃)` and
`(w₁, w₂, w₃)` are 3-stage low-pass filter cascades driven by `\xi` and `\beta` respectively,
the differences `(r₁, r₂, r₃)` form a 3-stage low-pass filter cascade driven by `u_η` alone. -/
theorem hasDerivWithinAt_threeStageDiff_of_deriv {lam₁ t₀ : ℝ}
    {ξ β u_η z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ}
    (hξ : ∀ t ∈ Ici t₀, HasDerivWithinAt ξ (β t + u_η t) (Ici t₀) t)
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ ξ z₁ (Ici t₀))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici t₀))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici t₀))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ β w₁ (Ici t₀))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici t₀))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici t₀)) :
    (∀ t ∈ Ici t₀, HasDerivWithinAt (threeStageDiff₁ lam₁ ξ z₁ w₁)
      (-lam₁ * threeStageDiff₁ lam₁ ξ z₁ w₁ t + lam₁ * u_η t) (Ici t₀) t) ∧
    (∀ t ∈ Ici t₀, HasDerivWithinAt (threeStageDiff₂ lam₁ z₁ z₂ w₂)
      (-lam₁ * threeStageDiff₂ lam₁ z₁ z₂ w₂ t + lam₁ * threeStageDiff₁ lam₁ ξ z₁ w₁ t)
      (Ici t₀) t) ∧
    (∀ t ∈ Ici t₀, HasDerivWithinAt (threeStageDiff₃ lam₁ z₂ z₃ w₃)
      (-lam₁ * threeStageDiff₃ lam₁ z₂ z₃ w₃ t + lam₁ * threeStageDiff₂ lam₁ z₁ z₂ w₂ t)
      (Ici t₀) t) := by
  rw [ODE.isLowPassFilterSolOn_iff] at hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := ((((hξ t ht).sub (hz₁ t ht)).const_mul lam₁).sub (hw₁ t ht))
    refine hd.congr_deriv ?_
    simp only [threeStageDiff₁_apply]
    ring
  · have hd := ((((hz₁ t ht).sub (hz₂ t ht)).const_mul lam₁).sub (hw₂ t ht))
    refine hd.congr_deriv ?_
    simp only [threeStageDiff₁_apply, threeStageDiff₂_apply]
    ring
  · have hd := ((((hz₂ t ht).sub (hz₃ t ht)).const_mul lam₁).sub (hw₃ t ht))
    refine hd.congr_deriv ?_
    simp only [threeStageDiff₂_apply, threeStageDiff₃_apply]
    ring

/-- Plant-level specialization of `hasDerivWithinAt_threeStageDiff_of_deriv` on `Set.Ici d` under
Assumptions 1–3 (`\dot{\xi}_j = \beta_j + 2 k \eta_j`). -/
theorem hasDerivWithinAt_threeStageDiff_of_plant {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₁ : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Ici d))
    (j : Fin n) {z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ}
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y j) z₁ (Ici d))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y j) w₁ (Ici d))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d)) :
    (∀ t ∈ Ici d, HasDerivWithinAt (threeStageDiff₁ lam₁ (logQuadEnergy Q y j) z₁ w₁)
      (-lam₁ * threeStageDiff₁ lam₁ (logQuadEnergy Q y j) z₁ w₁ t +
        lam₁ * (2 * (k : ℝ) * delayedParam θ d j t)) (Ici d) t) ∧
    (∀ t ∈ Ici d, HasDerivWithinAt (threeStageDiff₂ lam₁ z₁ z₂ w₂)
      (-lam₁ * threeStageDiff₂ lam₁ z₁ z₂ w₂ t +
        lam₁ * threeStageDiff₁ lam₁ (logQuadEnergy Q y j) z₁ w₁ t) (Ici d) t) ∧
    (∀ t ∈ Ici d, HasDerivWithinAt (threeStageDiff₃ lam₁ z₂ z₃ w₃)
      (-lam₁ * threeStageDiff₃ lam₁ z₂ z₃ w₃ t +
        lam₁ * threeStageDiff₂ lam₁ z₁ z₂ w₂ t) (Ici d) t) :=
  hasDerivWithinAt_threeStageDiff_of_deriv
    (fun _ ht ↦ hasDerivWithinAt_logQuadEnergy hsol hC hQ hpos j ht)
    hz₁ hz₂ hz₃ hw₁ hw₂ hw₃

end ThreeStageFilterRealization

/-! ### 2. Steady-State Harmonic Response and Exponential Transient Decay -/

section HarmonicFilterResponse

/-- Sine coefficient of the steady-state response of
`\dot{s} + \lambda s = \lambda (c_1 \sin(\omega t) + c_2 \cos(\omega t))`. -/
@[expose] def harmonicFilterStepSin (lam ω c₁ c₂ : ℝ) : ℝ :=
  lam * (lam * c₁ + ω * c₂) / (lam ^ 2 + ω ^ 2)

theorem harmonicFilterStepSin_def (lam ω c₁ c₂ : ℝ) :
    harmonicFilterStepSin lam ω c₁ c₂ = lam * (lam * c₁ + ω * c₂) / (lam ^ 2 + ω ^ 2) := rfl

/-- Cosine coefficient of the steady-state response of
`\dot{s} + \lambda s = \lambda (c_1 \sin(\omega t) + c_2 \cos(\omega t))`. -/
@[expose] def harmonicFilterStepCos (lam ω c₁ c₂ : ℝ) : ℝ :=
  lam * (lam * c₂ - ω * c₁) / (lam ^ 2 + ω ^ 2)

theorem harmonicFilterStepCos_def (lam ω c₁ c₂ : ℝ) :
    harmonicFilterStepCos lam ω c₁ c₂ = lam * (lam * c₂ - ω * c₁) / (lam ^ 2 + ω ^ 2) := rfl

private lemma hasDerivAt_harmonic_comb (ω a b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ a * Real.sin (ω * τ) + b * Real.cos (ω * τ))
      (a * ω * Real.cos (ω * t) - b * ω * Real.sin (ω * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ ω * τ) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hs := ((Real.hasDerivAt_sin (ω * t)).comp t hlin).const_mul a
  have hc := ((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul b
  refine (hs.add hc).congr_deriv ?_
  ring

/-- The harmonic curve with coefficients `(harmonicFilterStepSin, harmonicFilterStepCos)` solves
the first-order low-pass filter ODE driven by `c₁ sin(ω t) + c₂ cos(ω t)` globally on `ℝ`. -/
theorem hasDerivAt_harmonicFilterStep {lam ω : ℝ} (hden : lam ^ 2 + ω ^ 2 ≠ 0) (c₁ c₂ t : ℝ) :
    HasDerivAt
      (fun τ ↦ harmonicFilterStepSin lam ω c₁ c₂ * Real.sin (ω * τ) +
        harmonicFilterStepCos lam ω c₁ c₂ * Real.cos (ω * τ))
      (-lam * (harmonicFilterStepSin lam ω c₁ c₂ * Real.sin (ω * t) +
          harmonicFilterStepCos lam ω c₁ c₂ * Real.cos (ω * t)) +
        lam * (c₁ * Real.sin (ω * t) + c₂ * Real.cos (ω * t))) t := by
  refine (hasDerivAt_harmonic_comb ω (harmonicFilterStepSin lam ω c₁ c₂)
    (harmonicFilterStepCos lam ω c₁ c₂) t).congr_deriv ?_
  simp only [harmonicFilterStepSin_def, harmonicFilterStepCos_def]
  field_simp [hden]
  ring

/-- Squared-amplitude scaling identity for one low-pass filter stage at frequency `\omega`. -/
theorem harmonicFilterStep_sq_add_sq {lam ω : ℝ} (hden : lam ^ 2 + ω ^ 2 ≠ 0) (c₁ c₂ : ℝ) :
    (harmonicFilterStepSin lam ω c₁ c₂) ^ 2 + (harmonicFilterStepCos lam ω c₁ c₂) ^ 2 =
      (lam ^ 2 / (lam ^ 2 + ω ^ 2)) * (c₁ ^ 2 + c₂ ^ 2) := by
  simp only [harmonicFilterStepSin_def, harmonicFilterStepCos_def]
  field_simp [hden]
  ring

private lemma threeStage_harmonic_coeffs {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    {b₁ b₂ : ℝ} (hb : 0 < b₁ ^ 2 + b₂ ^ 2) :
    let A₁ := harmonicFilterStepSin lam ω b₁ b₂
    let B₁ := harmonicFilterStepCos lam ω b₁ b₂
    let A₂ := harmonicFilterStepSin lam ω A₁ B₁
    let B₂ := harmonicFilterStepCos lam ω A₁ B₁
    let A₃ := harmonicFilterStepSin lam ω A₂ B₂
    let B₃ := harmonicFilterStepCos lam ω A₂ B₂
    0 < A₃ ^ 2 + B₃ ^ 2 := by
  have hden : lam ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hfac : 0 < lam ^ 2 / (lam ^ 2 + ω ^ 2) := by positivity
  dsimp only
  rw [harmonicFilterStep_sq_add_sq hden, harmonicFilterStep_sq_add_sq hden,
    harmonicFilterStep_sq_add_sq hden]
  positivity

private lemma eq_threeStageHomSol_zero_left {lam t₀ : ℝ} {e₁ e₂ : ℝ → ℝ}
    (he₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₁ (-lam * e₁ t) (Ici t₀) t)
    (he₂ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₂ (-lam * e₂ t + lam * e₁ t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    e₂ t = threeStageHomSol lam 0 (e₁ t₀) (e₂ t₀) t₀ t := by
  exact eq_threeStageHomSol_of_hasDerivWithinAt (e₁ := fun _ ↦ 0)
    (fun s _ ↦ by simpa using hasDerivWithinAt_const s (Ici t₀) (0 : ℝ))
    (fun s hs ↦ by simpa using he₁ s hs) he₂ ht

private lemma eq_threeStageHomSol_zero_zero {lam t₀ : ℝ} {e₁ : ℝ → ℝ}
    (he₁ : ∀ t ∈ Ici t₀, HasDerivWithinAt e₁ (-lam * e₁ t) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    e₁ t = threeStageHomSol lam 0 0 (e₁ t₀) t₀ t :=
  eq_threeStageHomSol_zero_left (e₁ := fun _ ↦ 0)
    (fun s _ ↦ by simpa using hasDerivWithinAt_const s (Ici t₀) (0 : ℝ))
    (fun s hs ↦ by simpa using he₁ s hs) ht

/-- Exponential convergence of the 3-stage filter regressor `\varphi_j` to a nonvanishing
single-frequency harmonic signal `-(A₃ sin(\omega_j t) + B₃ cos(\omega_j t))` on `Set.Ici d`. -/
theorem threeStageRegressor_exp_decay_to_harmonic {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₁ : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    {ω : Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Ici d))
    (hθ : IsHarmonicParam ω θ) (hlam₁ : 0 < lam₁)
    (j : Fin n) {a₁ a₂ : ℝ}
    (ha_rep : ∀ t : ℝ, θ j t = a₁ * Real.sin (ω j * t) + a₂ * Real.cos (ω j * t))
    (ha_nz : 0 < a₁ ^ 2 + a₂ ^ 2)
    {z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ}
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y j) z₁ (Ici d))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y j) w₁ (Ici d))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d)) :
    ∃ A₃ B₃ M : ℝ, 0 < A₃ ^ 2 + B₃ ^ 2 ∧ 0 ≤ M ∧ ∀ t ≥ d,
      |threeStageRegressor lam₁ z₂ z₃ w₃ t -
          (A₃ * Real.sin (ω j * t) + B₃ * Real.cos (ω j * t))| ≤
        M * Real.exp (-(lam₁ / 2) * (t - d)) := by
  have hk_pos : (0 : ℤ) < k :=
    @pos_of_isOrthogonalScaledProjFamily_of_isQuadFormPositiveOn n
      ⟨fun h ↦ by subst h; exact Fin.elim0 j⟩ k Q y (Ici d) hQ hpos ⟨d, self_mem_Ici⟩
  have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_pos.ne'
  have hωj : 0 < ω j := ((isHarmonicParam_iff ω θ).mp hθ j).1
  have hden : lam₁ ^ 2 + (ω j) ^ 2 ≠ 0 := by positivity
  let b₁ : ℝ := 2 * (k : ℝ) * (a₁ * Real.cos (ω j * d) + a₂ * Real.sin (ω j * d))
  let b₂ : ℝ := 2 * (k : ℝ) * (a₂ * Real.cos (ω j * d) - a₁ * Real.sin (ω j * d))
  have hb_eq : ∀ t : ℝ, 2 * (k : ℝ) * delayedParam θ d j t =
      b₁ * Real.sin (ω j * t) + b₂ * Real.cos (ω j * t) := fun t ↦ by
    rw [delayedParam_apply, ha_rep (t - d), mul_sub, Real.sin_sub, Real.cos_sub]
    dsimp [b₁, b₂]
    ring
  have hb_sq : b₁ ^ 2 + b₂ ^ 2 = (2 * (k : ℝ)) ^ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
    dsimp [b₁, b₂]
    have htrig := Real.sin_sq_add_cos_sq (ω j * d)
    calc
      (2 * (k : ℝ) * (a₁ * Real.cos (ω j * d) + a₂ * Real.sin (ω j * d))) ^ 2 +
          (2 * (k : ℝ) * (a₂ * Real.cos (ω j * d) - a₁ * Real.sin (ω j * d))) ^ 2
          = (2 * (k : ℝ)) ^ 2 * (a₁ ^ 2 + a₂ ^ 2) *
              (Real.sin (ω j * d) ^ 2 + Real.cos (ω j * d) ^ 2) := by ring
      _ = (2 * (k : ℝ)) ^ 2 * (a₁ ^ 2 + a₂ ^ 2) := by rw [htrig, mul_one]
  have hb_nz : 0 < b₁ ^ 2 + b₂ ^ 2 := by
    rw [hb_sq]
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero two_ne_zero hk_ne)) ha_nz
  let A₁ := harmonicFilterStepSin lam₁ (ω j) b₁ b₂
  let B₁ := harmonicFilterStepCos lam₁ (ω j) b₁ b₂
  let A₂ := harmonicFilterStepSin lam₁ (ω j) A₁ B₁
  let B₂ := harmonicFilterStepCos lam₁ (ω j) A₁ B₁
  let A₃ := harmonicFilterStepSin lam₁ (ω j) A₂ B₂
  let B₃ := harmonicFilterStepCos lam₁ (ω j) A₂ B₂
  let s₁ : ℝ → ℝ := fun t ↦ A₁ * Real.sin (ω j * t) + B₁ * Real.cos (ω j * t)
  let s₂ : ℝ → ℝ := fun t ↦ A₂ * Real.sin (ω j * t) + B₂ * Real.cos (ω j * t)
  let s₃ : ℝ → ℝ := fun t ↦ A₃ * Real.sin (ω j * t) + B₃ * Real.cos (ω j * t)
  have hs₁ : ∀ t ∈ Ici d, HasDerivWithinAt s₁
      (-lam₁ * s₁ t + lam₁ * (2 * (k : ℝ) * delayedParam θ d j t)) (Ici d) t := fun t _ ↦ by
    have hd := (hasDerivAt_harmonicFilterStep hden b₁ b₂ t).hasDerivWithinAt (s := Ici d)
    simpa only [s₁, hb_eq t] using hd
  have hs₂ : ∀ t ∈ Ici d, HasDerivWithinAt s₂ (-lam₁ * s₂ t + lam₁ * s₁ t) (Ici d) t :=
    fun t _ ↦ (hasDerivAt_harmonicFilterStep hden A₁ B₁ t).hasDerivWithinAt (s := Ici d)
  have hs₃ : ∀ t ∈ Ici d, HasDerivWithinAt s₃ (-lam₁ * s₃ t + lam₁ * s₂ t) (Ici d) t :=
    fun t _ ↦ (hasDerivAt_harmonicFilterStep hden A₂ B₂ t).hasDerivWithinAt (s := Ici d)
  obtain ⟨hr₁, hr₂, hr₃⟩ :=
    hasDerivWithinAt_threeStageDiff_of_plant hsol hC hQ hpos j hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
  let e₁ : ℝ → ℝ := fun t ↦ threeStageDiff₁ lam₁ (logQuadEnergy Q y j) z₁ w₁ t - s₁ t
  let e₂ : ℝ → ℝ := fun t ↦ threeStageDiff₂ lam₁ z₁ z₂ w₂ t - s₂ t
  let e₃ : ℝ → ℝ := fun t ↦ threeStageDiff₃ lam₁ z₂ z₃ w₃ t - s₃ t
  have he₁ : ∀ t ∈ Ici d, HasDerivWithinAt e₁ (-lam₁ * e₁ t) (Ici d) t := fun t ht ↦ by
    refine ((hr₁ t ht).sub (hs₁ t ht)).congr_deriv ?_
    dsimp [e₁]
    ring
  have he₂ : ∀ t ∈ Ici d, HasDerivWithinAt e₂ (-lam₁ * e₂ t + lam₁ * e₁ t) (Ici d) t :=
    fun t ht ↦ by
      refine ((hr₂ t ht).sub (hs₂ t ht)).congr_deriv ?_
      dsimp [e₁, e₂]
      ring
  have he₃ : ∀ t ∈ Ici d, HasDerivWithinAt e₃ (-lam₁ * e₃ t + lam₁ * e₂ t) (Ici d) t :=
    fun t ht ↦ by
      refine ((hr₃ t ht).sub (hs₃ t ht)).congr_deriv ?_
      dsimp [e₂, e₃]
      ring
  obtain ⟨M, hM, hbound⟩ := abs_threeStageHomSol_le_exp hlam₁ (e₁ d) (e₂ d) (e₃ d) d
  have hA₃B₃ : 0 < (-A₃) ^ 2 + (-B₃) ^ 2 := by
    have hpos3 := threeStage_harmonic_coeffs hlam₁ hωj hb_nz
    simpa [A₁, B₁, A₂, B₂, A₃, B₃] using hpos3
  refine ⟨-A₃, -B₃, M, hA₃B₃, hM, fun t ht ↦ ?_⟩
  have he₃_eq := eq_threeStageHomSol_of_hasDerivWithinAt he₁ he₂ he₃ ht
  have hdiff : threeStageRegressor lam₁ z₂ z₃ w₃ t -
      ((-A₃) * Real.sin (ω j * t) + (-B₃) * Real.cos (ω j * t)) = -e₃ t := by
    rw [threeStageRegressor_eq_neg_threeStageDiff₃]
    dsimp [e₃, s₃]
    ring
  rw [hdiff, abs_neg, he₃_eq]
  exact hbound t ht

/-- Exponential decay of the linear regression mismatch `q_j - \varphi_j \omega_j^2` on
`Set.Ici d` for any 3-stage filter solution, showing the exact filter initial-condition transient
omitted in `ifacconf.tex` lines 289 and 329–344. -/
theorem threeStageOutput_sub_mul_sq_exp_decay {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₁ : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    {ω : Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Ici d))
    (hθ : IsHarmonicParam ω θ) (hlam₁ : 0 < lam₁)
    (j : Fin n) {z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ}
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y j) z₁ (Ici d))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y j) w₁ (Ici d))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d)) :
    ∃ M ≥ 0, ∀ t ≥ d,
      |threeStageOutput lam₁ (logQuadEnergy Q y j) z₁ z₂ z₃ w₁ w₂ w₃ t -
          threeStageRegressor lam₁ z₂ z₃ w₃ t * (ω j) ^ 2| ≤
        M * Real.exp (-(lam₁ / 2) * (t - d)) := by
  obtain ⟨hωj, a₁, a₂, ha_rep⟩ := (isHarmonicParam_iff_exists_sin_cos.mp hθ) j
  have hden : lam₁ ^ 2 + (ω j) ^ 2 ≠ 0 := by positivity
  let b₁ : ℝ := 2 * (k : ℝ) * (a₁ * Real.cos (ω j * d) + a₂ * Real.sin (ω j * d))
  let b₂ : ℝ := 2 * (k : ℝ) * (a₂ * Real.cos (ω j * d) - a₁ * Real.sin (ω j * d))
  have hb_eq : ∀ t : ℝ, 2 * (k : ℝ) * delayedParam θ d j t =
      b₁ * Real.sin (ω j * t) + b₂ * Real.cos (ω j * t) := fun t ↦ by
    rw [delayedParam_apply, ha_rep (t - d), mul_sub, Real.sin_sub, Real.cos_sub]
    dsimp [b₁, b₂]
    ring
  let A₁ := harmonicFilterStepSin lam₁ (ω j) b₁ b₂
  let B₁ := harmonicFilterStepCos lam₁ (ω j) b₁ b₂
  let A₂ := harmonicFilterStepSin lam₁ (ω j) A₁ B₁
  let B₂ := harmonicFilterStepCos lam₁ (ω j) A₁ B₁
  let A₃ := harmonicFilterStepSin lam₁ (ω j) A₂ B₂
  let B₃ := harmonicFilterStepCos lam₁ (ω j) A₂ B₂
  let s₁ : ℝ → ℝ := fun t ↦ A₁ * Real.sin (ω j * t) + B₁ * Real.cos (ω j * t)
  let s₂ : ℝ → ℝ := fun t ↦ A₂ * Real.sin (ω j * t) + B₂ * Real.cos (ω j * t)
  let s₃ : ℝ → ℝ := fun t ↦ A₃ * Real.sin (ω j * t) + B₃ * Real.cos (ω j * t)
  have hs₁ : ∀ t ∈ Ici d, HasDerivWithinAt s₁
      (-lam₁ * s₁ t + lam₁ * (2 * (k : ℝ) * delayedParam θ d j t)) (Ici d) t := fun t _ ↦ by
    have hd := (hasDerivAt_harmonicFilterStep hden b₁ b₂ t).hasDerivWithinAt (s := Ici d)
    simpa only [s₁, hb_eq t] using hd
  have hs₂ : ∀ t ∈ Ici d, HasDerivWithinAt s₂ (-lam₁ * s₂ t + lam₁ * s₁ t) (Ici d) t :=
    fun t _ ↦ (hasDerivAt_harmonicFilterStep hden A₁ B₁ t).hasDerivWithinAt (s := Ici d)
  have hs₃ : ∀ t ∈ Ici d, HasDerivWithinAt s₃ (-lam₁ * s₃ t + lam₁ * s₂ t) (Ici d) t :=
    fun t _ ↦ (hasDerivAt_harmonicFilterStep hden A₂ B₂ t).hasDerivWithinAt (s := Ici d)
  have hs₃_alg : ∀ t : ℝ, lam₁ ^ 2 * (s₁ t - 2 * s₂ t + s₃ t) + s₃ t * (ω j) ^ 2 = 0 := by
    intro t
    have hs₃_deriv : ∀ τ : ℝ, HasDerivAt s₃ (-lam₁ * s₃ τ + lam₁ * s₂ τ) τ :=
      fun τ ↦ hasDerivAt_harmonicFilterStep hden A₂ B₂ τ
    have hs₂_deriv : ∀ τ : ℝ, HasDerivAt s₂ (-lam₁ * s₂ τ + lam₁ * s₁ τ) τ :=
      fun τ ↦ hasDerivAt_harmonicFilterStep hden A₁ B₁ τ
    have hs₃_sin : ∀ τ : ℝ, HasDerivAt (fun u ↦ -lam₁ * s₃ u + lam₁ * s₂ u)
        (lam₁ ^ 2 * (s₁ τ - 2 * s₂ τ + s₃ τ)) τ := fun τ ↦ by
      have hcomb := ((hs₃_deriv τ).const_mul (-lam₁)).add ((hs₂_deriv τ).const_mul lam₁)
      refine hcomb.congr_deriv ?_
      ring
    have hs₃_harm : ∀ τ : ℝ, HasDerivAt (fun u ↦ -lam₁ * s₃ u + lam₁ * s₂ u)
        (-(ω j) ^ 2 * s₃ τ) τ := fun τ ↦ by
      have hderiv_eq : (fun u ↦ -lam₁ * s₃ u + lam₁ * s₂ u) =
          fun u ↦ A₃ * (ω j) * Real.cos (ω j * u) - B₃ * (ω j) * Real.sin (ω j * u) := by
        funext u
        exact (hs₃_deriv u).unique (hasDerivAt_harmonic_comb (ω j) A₃ B₃ u)
      rw [hderiv_eq]
      have hlin : HasDerivAt (fun u : ℝ ↦ ω j * u) (ω j) τ := by
        simpa using (hasDerivAt_id τ).const_mul (ω j)
      have hc := ((Real.hasDerivAt_cos (ω j * τ)).comp τ hlin).const_mul (A₃ * ω j)
      have hs := ((Real.hasDerivAt_sin (ω j * τ)).comp τ hlin).const_mul (B₃ * ω j)
      refine (hc.sub hs).congr_deriv ?_
      dsimp [s₃]
      ring
    have heq := (hs₃_sin t).unique (hs₃_harm t)
    linarith
  obtain ⟨hr₁, hr₂, hr₃⟩ :=
    hasDerivWithinAt_threeStageDiff_of_plant hsol hC hQ hpos j hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
  let e₁ : ℝ → ℝ := fun t ↦ threeStageDiff₁ lam₁ (logQuadEnergy Q y j) z₁ w₁ t - s₁ t
  let e₂ : ℝ → ℝ := fun t ↦ threeStageDiff₂ lam₁ z₁ z₂ w₂ t - s₂ t
  let e₃ : ℝ → ℝ := fun t ↦ threeStageDiff₃ lam₁ z₂ z₃ w₃ t - s₃ t
  have he₁ : ∀ t ∈ Ici d, HasDerivWithinAt e₁ (-lam₁ * e₁ t) (Ici d) t := fun t ht ↦ by
    refine ((hr₁ t ht).sub (hs₁ t ht)).congr_deriv ?_
    dsimp [e₁]; ring
  have he₂ : ∀ t ∈ Ici d, HasDerivWithinAt e₂ (-lam₁ * e₂ t + lam₁ * e₁ t) (Ici d) t :=
    fun t ht ↦ by
      refine ((hr₂ t ht).sub (hs₂ t ht)).congr_deriv ?_
      dsimp [e₁, e₂]; ring
  have he₃ : ∀ t ∈ Ici d, HasDerivWithinAt e₃ (-lam₁ * e₃ t + lam₁ * e₂ t) (Ici d) t :=
    fun t ht ↦ by
      refine ((hr₃ t ht).sub (hs₃ t ht)).congr_deriv ?_
      dsimp [e₂, e₃]; ring
  obtain ⟨M₁, hM₁, hb₁_exp⟩ := abs_threeStageHomSol_le_exp hlam₁ 0 0 (e₁ d) d
  obtain ⟨M₂, hM₂, hb₂_exp⟩ := abs_threeStageHomSol_le_exp hlam₁ 0 (e₁ d) (e₂ d) d
  obtain ⟨M₃, hM₃, hb₃_exp⟩ := abs_threeStageHomSol_le_exp hlam₁ (e₁ d) (e₂ d) (e₃ d) d
  refine ⟨lam₁ ^ 2 * (M₁ + 2 * M₂ + M₃) + (ω j) ^ 2 * M₃, by positivity, fun t ht ↦ ?_⟩
  have he₁_eq := eq_threeStageHomSol_zero_zero he₁ ht
  have he₂_eq := eq_threeStageHomSol_zero_left he₁ he₂ ht
  have he₃_eq := eq_threeStageHomSol_of_hasDerivWithinAt he₁ he₂ he₃ ht
  have herr_id :
      threeStageOutput lam₁ (logQuadEnergy Q y j) z₁ z₂ z₃ w₁ w₂ w₃ t -
          threeStageRegressor lam₁ z₂ z₃ w₃ t * (ω j) ^ 2 =
        lam₁ ^ 2 * (e₁ t - 2 * e₂ t + e₃ t) + (ω j) ^ 2 * e₃ t := by
    rw [threeStageOutput_eq_lam_sq_mul_diffs, threeStageRegressor_eq_neg_threeStageDiff₃]
    have hs_zero := hs₃_alg t
    dsimp [e₁, e₂, e₃]
    linarith
  rw [herr_id]
  have hb1 : |e₁ t| ≤ M₁ * Real.exp (-(lam₁ / 2) * (t - d)) := by
    rw [he₁_eq]; exact hb₁_exp t ht
  have hb2 : |e₂ t| ≤ M₂ * Real.exp (-(lam₁ / 2) * (t - d)) := by
    rw [he₂_eq]; exact hb₂_exp t ht
  have hb3 : |e₃ t| ≤ M₃ * Real.exp (-(lam₁ / 2) * (t - d)) := by
    rw [he₃_eq]; exact hb₃_exp t ht
  calc
    |lam₁ ^ 2 * (e₁ t - 2 * e₂ t + e₃ t) + (ω j) ^ 2 * e₃ t|
        ≤ |lam₁ ^ 2 * (e₁ t - 2 * e₂ t + e₃ t)| + |(ω j) ^ 2 * e₃ t| := abs_add_le _ _
    _ = lam₁ ^ 2 * |e₁ t - 2 * e₂ t + e₃ t| + (ω j) ^ 2 * |e₃ t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam₁), abs_of_nonneg (sq_nonneg (ω j))]
    _ ≤ lam₁ ^ 2 * (|e₁ t| + 2 * |e₂ t| + |e₃ t|) + (ω j) ^ 2 * |e₃ t| := by
        have htri : |e₁ t - 2 * e₂ t + e₃ t| ≤ |e₁ t| + 2 * |e₂ t| + |e₃ t| := by
          calc
            |e₁ t - 2 * e₂ t + e₃ t| ≤ |e₁ t - 2 * e₂ t| + |e₃ t| := abs_add_le _ _
            _ ≤ (|e₁ t| + |2 * e₂ t|) + |e₃ t| := add_le_add (abs_sub _ _) le_rfl
            _ = |e₁ t| + 2 * |e₂ t| + |e₃ t| := by
                rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        gcongr
    _ ≤ lam₁ ^ 2 * (M₁ * Real.exp (-(lam₁ / 2) * (t - d)) +
          2 * (M₂ * Real.exp (-(lam₁ / 2) * (t - d))) +
          M₃ * Real.exp (-(lam₁ / 2) * (t - d))) +
          (ω j) ^ 2 * (M₃ * Real.exp (-(lam₁ / 2) * (t - d))) := by gcongr
    _ = (lam₁ ^ 2 * (M₁ + 2 * M₂ + M₃) + (ω j) ^ 2 * M₃) * Real.exp (-(lam₁ / 2) * (t - d)) := by
        ring

end HarmonicFilterResponse

/-! ### 3. Gradient Frequency Estimator and Exponential Convergence -/

section GradientFreqEstimator

/-- Estimated angular frequency `\hat{\omega}_j(t) = \sqrt{|\hat{v}_j(t)|}`. -/
@[expose] def omegaEst (v_hat : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt |v_hat t|

theorem omegaEst_def (v_hat : ℝ → ℝ) :
    omegaEst v_hat = fun t ↦ Real.sqrt |v_hat t| := rfl

@[simp, grind =]
theorem omegaEst_apply (v_hat : ℝ → ℝ) (t : ℝ) :
    omegaEst v_hat t = Real.sqrt |v_hat t| := rfl

/-- Unconditional algebraic error bound for `\hat{\omega} = \sqrt{|\hat{v}|}`:
for any `\omega > 0` and any `v : ℝ`, `|\sqrt{|v|} - \omega| \le |v - \omega^2| / \omega`. -/
theorem abs_omegaEst_sub_le {ω : ℝ} (hω : 0 < ω) (v : ℝ) :
    |Real.sqrt |v| - ω| ≤ |v - ω ^ 2| / ω := by
  have hden : 0 < Real.sqrt |v| + ω := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hω
  have hprod : (Real.sqrt |v| - ω) * (Real.sqrt |v| + ω) = |v| - ω ^ 2 := by
    calc
      (Real.sqrt |v| - ω) * (Real.sqrt |v| + ω) = (Real.sqrt |v|) ^ 2 - ω ^ 2 := by ring
      _ = |v| - ω ^ 2 := by rw [Real.sq_sqrt (abs_nonneg v)]
  have hle_prod : |Real.sqrt |v| - ω| * ω ≤ |Real.sqrt |v| - ω| * (Real.sqrt |v| + ω) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
  have habs_prod : |Real.sqrt |v| - ω| * (Real.sqrt |v| + ω) = abs (|v| - ω ^ 2) := by
    rw [← abs_of_pos hden, ← abs_mul, hprod]
  have htri : abs (|v| - ω ^ 2) ≤ |v - ω ^ 2| := by
    have h := abs_abs_sub_abs_le_abs_sub v (ω ^ 2)
    rwa [abs_of_pos (sq_pos_of_pos hω)] at h
  exact (le_div_iff₀ hω).mpr (hle_prod.trans (habs_prod ▸ htri))

/-- Exact homogeneous error solution on `Set.Ici t₀` in the steady-state case
`q_j = \varphi_j v_j` (repairing `ifacconf.tex` lines 335–340 by starting the integral at `t₀`
rather than `0`). -/
theorem freqSqEstError_exact_of_zero_transient {φ q v_hat : ℝ → ℝ} {γ₁ v_true t₀ : ℝ}
    (hφ : ContinuousOn φ (Ici t₀))
    (hreg : ∀ t ∈ Ici t₀, q t = φ t * v_true)
    (hv : ∀ t ∈ Ici t₀, HasDerivWithinAt v_hat (γ₁ * φ t * (q t - φ t * v_hat t)) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    v_hat t - v_true =
      Real.exp (-γ₁ * ∫ τ in t₀..t, (φ τ) ^ 2) * (v_hat t₀ - v_true) := by
  let v_tilde : ℝ → ℝ := fun s ↦ v_hat s - v_true
  have hode : ∀ s ∈ Ici t₀,
      HasDerivWithinAt v_tilde (-(γ₁ * (φ s) ^ 2) • v_tilde s) (Ici t₀) s := fun s hs ↦ by
    refine ((hv s hs).sub_const v_true).congr_deriv ?_
    rw [hreg s hs, smul_eq_mul]
    dsimp [v_tilde]
    ring
  have hc : ContinuousOn (fun s ↦ γ₁ * (φ s) ^ 2) (Ici t₀) :=
    continuousOn_const.mul (hφ.pow 2)
  have hsol := eq_exp_neg_integral_smul_of_damped_hom hc hode ht
  simpa only [v_tilde, smul_eq_mul, intervalIntegral.integral_const_mul, neg_mul] using hsol

private lemma norm_exp_decay_of_continuousOn_of_Ici_ge {E : Type*} [NormedAddCommGroup E]
    {z : ℝ → E} {d t₁ C ρ : ℝ} (hz : ContinuousOn z (Ici d))
    (hge : ∀ t ≥ t₁, ‖z t‖ ≤ C * Real.exp (-ρ * (t - t₁))) :
    ∃ C' ≥ 0, ∀ t ≥ d, ‖z t‖ ≤ C' * Real.exp (-ρ * (t - d)) := by
  have hcont : ContinuousOn (fun t ↦ ‖z t‖ * Real.exp (ρ * (t - d))) (Icc d t₁) :=
    (hz.mono Icc_subset_Ici_self).norm.mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C' : ℝ := max (max B 0) (C * Real.exp (ρ * (t₁ - d)))
  refine ⟨C', by positivity, fun t ht ↦ ?_⟩
  rcases le_total t t₁ with htt₁ | ht₁t
  · have hmem : t ∈ Icc d t₁ := ⟨ht, htt₁⟩
    have hnorm := hB t hmem
    have hnn : 0 ≤ ‖z t‖ * Real.exp (ρ * (t - d)) := by positivity
    rw [Real.norm_of_nonneg hnn] at hnorm
    have hle_C' : ‖z t‖ * Real.exp (ρ * (t - d)) ≤ C' :=
      hnorm.trans ((le_max_left B 0).trans (le_max_left _ _))
    calc
      ‖z t‖ = (‖z t‖ * Real.exp (ρ * (t - d))) * Real.exp (-ρ * (t - d)) := by
        rw [mul_assoc, ← Real.exp_add]
        have : ρ * (t - d) + -ρ * (t - d) = 0 := by ring
        rw [this, Real.exp_zero, mul_one]
      _ ≤ C' * Real.exp (-ρ * (t - d)) :=
        mul_le_mul_of_nonneg_right hle_C' (Real.exp_pos _).le
  · have hbound := hge t ht₁t
    have hexp : Real.exp (-ρ * (t - t₁)) = Real.exp (ρ * (t₁ - d)) * Real.exp (-ρ * (t - d)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp] at hbound
    have hle_C' : C * Real.exp (ρ * (t₁ - d)) ≤ C' := le_max_right _ _
    calc
      ‖z t‖ ≤ (C * Real.exp (ρ * (t₁ - d))) * Real.exp (-ρ * (t - d)) := by linarith
      _ ≤ C' * Real.exp (-ρ * (t - d)) :=
        mul_le_mul_of_nonneg_right hle_C' (Real.exp_pos _).le

/-- Main exponential convergence theorem for the Section 3.2 frequency estimator: under
Assumptions 1–3, `0 ≤ d`, `0 < lam₁`, `0 < γ₁`, and nonvanishing `j`-th harmonic amplitude
(`a₁^2 + a₂^2 > 0`), the gradient estimator `\hat{v}_j` and `\hat{\omega}_j = \sqrt{|\hat{v}_j|}`
converge exponentially to `\omega_j^2` and `\omega_j` on `Set.Ici d`, and
`t |\hat{\omega}_j(t) - \omega_j|` also decays exponentially. -/
theorem freqEstimator_exp_convergence {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₁ γ₁ : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    {ω : Fin n → ℝ}
    (hd : 0 ≤ d) (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Ici d))
    (hθ : IsHarmonicParam ω θ) (hlam₁ : 0 < lam₁) (hγ₁ : 0 < γ₁)
    (j : Fin n) {a₁ a₂ : ℝ}
    (ha_rep : ∀ t : ℝ, θ j t = a₁ * Real.sin (ω j * t) + a₂ * Real.cos (ω j * t))
    (ha_nz : 0 < a₁ ^ 2 + a₂ ^ 2)
    {z₁ z₂ z₃ w₁ w₂ w₃ v_hat : ℝ → ℝ}
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y j) z₁ (Ici d))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y j) w₁ (Ici d))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d))
    (hv : ∀ t ∈ Ici d,
      HasDerivWithinAt v_hat
        (γ₁ * threeStageRegressor lam₁ z₂ z₃ w₃ t *
          (threeStageOutput lam₁ (logQuadEnergy Q y j) z₁ z₂ z₃ w₁ w₂ w₃ t -
            threeStageRegressor lam₁ z₂ z₃ w₃ t * v_hat t))
        (Ici d) t) :
    (∃ Cv ≥ 0, ∃ ρv > 0, ∀ t ≥ d, |v_hat t - (ω j) ^ 2| ≤ Cv * Real.exp (-ρv * (t - d))) ∧
    (∃ Cω ≥ 0, ∃ ρω > 0, ∀ t ≥ d,
      |omegaEst v_hat t - ω j| ≤ Cω * Real.exp (-ρω * (t - d))) ∧
    (∃ Ct ≥ 0, ∃ ρt > 0, ∀ t ≥ d,
      t * |omegaEst v_hat t - ω j| ≤ Ct * Real.exp (-ρt * (t - d))) := by
  have hωj : 0 < ω j := ((isHarmonicParam_iff ω θ).mp hθ j).1
  set φ : ℝ → ℝ := threeStageRegressor lam₁ z₂ z₃ w₃
  set q : ℝ → ℝ := threeStageOutput lam₁ (logQuadEnergy Q y j) z₁ z₂ z₃ w₁ w₂ w₃
  have hz₂_cont : ContinuousOn z₂ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₂ t ht).continuousWithinAt
  have hz₃_cont : ContinuousOn z₃ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₃ t ht).continuousWithinAt
  have hw₃_cont : ContinuousOn w₃ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hw₃ t ht).continuousWithinAt
  have hφ_cont : ContinuousOn φ (Ici d) := by
    dsimp [φ, threeStageRegressor]
    exact hw₃_cont.sub (continuousOn_const.mul (hz₂_cont.sub hz₃_cont))
  obtain ⟨A₃, B₃, Mφ, hAB_pos, hMφ, hφ_bound⟩ :=
    threeStageRegressor_exp_decay_to_harmonic hsol hC hQ hpos hθ hlam₁ j ha_rep ha_nz
      hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
  obtain ⟨Mq, hMq, hq_bound⟩ :=
    threeStageOutput_sub_mul_sq_exp_decay hsol hC hQ hpos hθ hlam₁ j
      hz₁ hz₂ hz₃ hw₁ hw₂ hw₃
  obtain ⟨t₁, hdt₁, α₀, hα₀, hpe_sq⟩ :=
    eventually_isPersistentlyExcitingOn_of_tendsto_harmonic hφ_cont hωj hAB_pos
      (half_pos hlam₁) hφ_bound
  have hpe_scaled : IsPersistentlyExcitingOn (fun t ↦ γ₁ * (φ t) ^ 2) t₁ (2 * Real.pi / ω j)
      (γ₁ * α₀) := by
    refine ⟨hpe_sq.1, mul_pos hγ₁ hα₀, continuousOn_const.mul hpe_sq.2.2.1,
      fun t ht ↦ mul_nonneg hγ₁.le (hpe_sq.2.2.2.1 t ht), fun t ht ↦ ?_⟩
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hpe_sq.2.2.2.2 t ht) hγ₁.le
  let v_tilde : ℝ → ℝ := fun t ↦ v_hat t - (ω j) ^ 2
  let g : ℝ → ℝ := fun t ↦ γ₁ * φ t * (q t - φ t * (ω j) ^ 2)
  have hv_tilde_Ici : ∀ t ∈ Ici d,
      HasDerivWithinAt v_tilde (-(γ₁ * (φ t) ^ 2) • v_tilde t + g t) (Ici d) t := fun t ht ↦ by
    refine ((hv t ht).sub_const ((ω j) ^ 2)).congr_deriv ?_
    rw [smul_eq_mul]
    dsimp [v_tilde, g, φ, q]
    ring
  have hv_tilde_Ici₁ : ∀ t ∈ Ici t₁,
      HasDerivWithinAt v_tilde (-(γ₁ * (φ t) ^ 2) • v_tilde t + g t) (Ici t₁) t :=
    fun t ht ↦ (hv_tilde_Ici t (hdt₁.trans ht)).mono (Ici_subset_Ici.mpr hdt₁)
  have hξ_cont : ContinuousOn (logQuadEnergy Q y j) (Ici d) :=
    fun t ht ↦ (hasDerivWithinAt_logQuadEnergy hsol hC hQ hpos j ht).continuousWithinAt
  have hz₁_cont : ContinuousOn z₁ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₁ t ht).continuousWithinAt
  have hw₁_cont : ContinuousOn w₁ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hw₁ t ht).continuousWithinAt
  have hw₂_cont : ContinuousOn w₂ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hw₂ t ht).continuousWithinAt
  have hq_cont : ContinuousOn q (Ici d) := by
    dsimp [q, threeStageOutput]
    exact (continuousOn_const.mul
      (((hξ_cont.sub (continuousOn_const.mul hz₁_cont)).add
        (continuousOn_const.mul hz₂_cont)).sub hz₃_cont)).sub
      (continuousOn_const.mul ((hw₁_cont.sub (continuousOn_const.mul hw₂_cont)).add hw₃_cont))
  have hg_cont : ContinuousOn g (Ici t₁) := by
    dsimp [g]
    exact (continuousOn_const.mul (hφ_cont.mono (Ici_subset_Ici.mpr hdt₁))).mul
      ((hq_cont.mono (Ici_subset_Ici.mpr hdt₁)).sub
        ((hφ_cont.mono (Ici_subset_Ici.mpr hdt₁)).mul continuousOn_const))
  let Bφ : ℝ := |A₃| + |B₃| + Mφ
  have hBφ_nn : 0 ≤ Bφ := by positivity
  have hφ_abs : ∀ t ≥ d, |φ t| ≤ Bφ := fun t ht ↦ by
    have htri := hφ_bound t ht
    have hharm : |A₃ * Real.sin (ω j * t) + B₃ * Real.cos (ω j * t)| ≤ |A₃| + |B₃| := by
      calc
        |A₃ * Real.sin (ω j * t) + B₃ * Real.cos (ω j * t)|
            ≤ |A₃ * Real.sin (ω j * t)| + |B₃ * Real.cos (ω j * t)| := abs_add_le _ _
        _ = |A₃| * |Real.sin (ω j * t)| + |B₃| * |Real.cos (ω j * t)| := by rw [abs_mul, abs_mul]
        _ ≤ |A₃| * 1 + |B₃| * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
        _ = |A₃| + |B₃| := by ring
    have hexp_le : Real.exp (-(lam₁ / 2) * (t - d)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    have hsub : |φ t| - |A₃ * Real.sin (ω j * t) + B₃ * Real.cos (ω j * t)| ≤
        Mφ * Real.exp (-(lam₁ / 2) * (t - d)) :=
      (abs_sub_abs_le_abs_sub _ _).trans htri
    have hM_le : Mφ * Real.exp (-(lam₁ / 2) * (t - d)) ≤ Mφ := by
      simpa using mul_le_mul_of_nonneg_left hexp_le hMφ
    dsimp [Bφ]
    linarith
  set Mg : ℝ := γ₁ * Bφ * Mq * Real.exp (-(lam₁ / 2) * (t₁ - d))
  have hMg_nn : 0 ≤ Mg := by positivity
  have hg_bound : ∀ s ∈ Ici t₁, ‖g s‖ ≤ Mg * Real.exp (-(lam₁ / 2) * (s - t₁)) := fun s hs ↦ by
    have hds : d ≤ s := hdt₁.trans hs
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [abs_mul, abs_mul, abs_of_pos hγ₁]
    have h1 := hφ_abs s hds
    have h2 := hq_bound s hds
    have hexp_split : Real.exp (-(lam₁ / 2) * (s - d)) =
        Real.exp (-(lam₁ / 2) * (t₁ - d)) * Real.exp (-(lam₁ / 2) * (s - t₁)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      γ₁ * |φ s| * |q s - φ s * (ω j) ^ 2|
          ≤ γ₁ * Bφ * (Mq * Real.exp (-(lam₁ / 2) * (s - d))) := by gcongr
      _ = Mg * Real.exp (-(lam₁ / 2) * (s - t₁)) := by
          dsimp [Mg]
          rw [hexp_split]
          ring
  obtain ⟨C₁, hC₁, ρv, hρv, hdecay_t₁⟩ :=
    norm_damped_exp_perturbed_decay_of_pe hpe_scaled hg_cont hv_tilde_Ici₁ hMg_nn (half_pos hlam₁)
      hg_bound
  have hv_cont : ContinuousOn v_tilde (Ici d) :=
    fun t ht ↦ (hv_tilde_Ici t ht).continuousWithinAt
  obtain ⟨Cv, hCv, hv_decay⟩ :=
    norm_exp_decay_of_continuousOn_of_Ici_ge hv_cont hdecay_t₁
  have hv_decay' : ∀ t ≥ d, |v_hat t - (ω j) ^ 2| ≤ Cv * Real.exp (-ρv * (t - d)) := fun t ht ↦ by
    simpa only [v_tilde, Real.norm_eq_abs] using hv_decay t ht
  set Cω : ℝ := Cv / ω j
  have hCω : 0 ≤ Cω := div_nonneg hCv hωj.le
  have hω_decay : ∀ t ≥ d, |omegaEst v_hat t - ω j| ≤ Cω * Real.exp (-ρv * (t - d)) :=
    fun t ht ↦ by
      rw [omegaEst_apply]
      calc
        |Real.sqrt |v_hat t| - ω j| ≤ |v_hat t - (ω j) ^ 2| / ω j :=
          abs_omegaEst_sub_le hωj (v_hat t)
        _ ≤ (Cv * Real.exp (-ρv * (t - d))) / ω j := by gcongr; exact hv_decay' t ht
        _ = Cω * Real.exp (-ρv * (t - d)) := by dsimp [Cω]; ring
  set Ct : ℝ := Cω * (2 / (Real.exp 1 * ρv) + d)
  have hCt : 0 ≤ Ct := by positivity
  have ht_decay : ∀ t ≥ d, t * |omegaEst v_hat t - ω j| ≤ Ct * Real.exp (-(ρv / 2) * (t - d)) :=
    fun t ht ↦ by
      have ht_nn : 0 ≤ t := hd.trans ht
      have hsub_nn : 0 ≤ t - d := sub_nonneg.mpr ht
      have habsorb := mul_exp_neg_le_exp_neg_half hρv hsub_nn
      have hexp_half : Real.exp (-ρv * (t - d)) ≤ Real.exp (-(ρv / 2) * (t - d)) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      calc
        t * |omegaEst v_hat t - ω j| ≤ t * (Cω * Real.exp (-ρv * (t - d))) :=
          mul_le_mul_of_nonneg_left (hω_decay t ht) ht_nn
        _ = Cω * ((t - d) * Real.exp (-ρv * (t - d)) + d * Real.exp (-ρv * (t - d))) := by ring
        _ ≤ Cω * ((2 / (Real.exp 1 * ρv)) * Real.exp (-(ρv / 2) * (t - d)) +
              d * Real.exp (-(ρv / 2) * (t - d))) := by gcongr
        _ = Ct * Real.exp (-(ρv / 2) * (t - d)) := by dsimp [Ct]; ring
  exact ⟨⟨Cv, hCv, ρv, hρv, hv_decay'⟩, ⟨Cω, hCω, ρv, hρv, hω_decay⟩,
    ⟨Ct, hCt, ρv / 2, half_pos hρv, ht_decay⟩⟩

/-- Asymptotic convergence corollary of `freqEstimator_exp_convergence`:
`\hat{v}_j(t) \to \omega_j^2`, `\hat{\omega}_j(t) \to \omega_j`, and
`t |\hat{\omega}_j(t) - \omega_j| \to 0` as `t \to +\infty`. -/
theorem freqEstimator_tendsto {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₁ γ₁ : ℝ} {x y : ℝ → Fin n → ℝ} {k : ℤ}
    {ω : Fin n → ℝ}
    (hd : 0 ≤ d) (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Ici d))
    (hθ : IsHarmonicParam ω θ) (hlam₁ : 0 < lam₁) (hγ₁ : 0 < γ₁)
    (j : Fin n) {a₁ a₂ : ℝ}
    (ha_rep : ∀ t : ℝ, θ j t = a₁ * Real.sin (ω j * t) + a₂ * Real.cos (ω j * t))
    (ha_nz : 0 < a₁ ^ 2 + a₂ ^ 2)
    {z₁ z₂ z₃ w₁ w₂ w₃ v_hat : ℝ → ℝ}
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y j) z₁ (Ici d))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y j) w₁ (Ici d))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d))
    (hv : ∀ t ∈ Ici d,
      HasDerivWithinAt v_hat
        (γ₁ * threeStageRegressor lam₁ z₂ z₃ w₃ t *
          (threeStageOutput lam₁ (logQuadEnergy Q y j) z₁ z₂ z₃ w₁ w₂ w₃ t -
            threeStageRegressor lam₁ z₂ z₃ w₃ t * v_hat t))
        (Ici d) t) :
    Tendsto v_hat atTop (𝓝 ((ω j) ^ 2)) ∧
    Tendsto (omegaEst v_hat) atTop (𝓝 (ω j)) ∧
    Tendsto (fun t ↦ t * |omegaEst v_hat t - ω j|) atTop (𝓝 0) := by
  obtain ⟨⟨Cv, _, ρv, hρv, hbv⟩, ⟨Cω, _, ρω, hρω, hbω⟩, ⟨Ct, _, ρt, hρt, hbt⟩⟩ :=
    freqEstimator_exp_convergence hd hsol hC hQ hpos hθ hlam₁ hγ₁ j ha_rep ha_nz
      hz₁ hz₂ hz₃ hw₁ hw₂ hw₃ hv
  have hexp_lim : ∀ ρ > 0, ∀ K : ℝ,
      Tendsto (fun t : ℝ ↦ K * Real.exp (-ρ * (t - d))) atTop (𝓝 0) := fun ρ hρ K ↦ by
    have hneg : Tendsto (fun t : ℝ ↦ -ρ * (t - d)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-d) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hρ)
    simpa only [Function.comp_def, sub_eq_add_neg, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul K
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim ρv hρv Cv)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop d] with t ht
    simpa only [Real.norm_eq_abs] using hbv t ht
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim ρω hρω Cω)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop d] with t ht
    simpa only [Real.norm_eq_abs] using hbω t ht
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim ρt hρt Ct) ?_ ?_
    · filter_upwards [eventually_ge_atTop d] with t ht
      exact mul_nonneg (hd.trans ht) (abs_nonneg _)
    · filter_upwards [eventually_ge_atTop d] with t ht
      exact hbt t ht

end GradientFreqEstimator

/-! ### 4. Source Discrepancy Counterexamples (Section 3.2) -/

section ErrataCounterexamples

/-- Erratum counterexample for `ifacconf.tex` line 295 (`+` instead of `-` on the `\beta_j` term in
`q_j`): on a genuine `1`-dimensional delayed plant satisfying Assumptions 1–4 and `IsHarmonicParam`,
even with zero filter initial-condition transient
(`threeStageOutput = threeStageRegressor * \omega^2` everywhere), the printed
`threeStageOutputPlus` fails `q_0 = \varphi_0 \omega_0^2`. -/
theorem exists_counterexample_threeStageOutputPlus :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₁ : ℝ) (x y : ℝ → Fin 1 → ℝ)
      (ω : Fin 1 → ℝ) (k : ℤ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ),
      0 < d ∧ 0 < lam₁ ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y 0) z₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y 0) w₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d) ∧
      (∀ t ∈ Ici d,
        threeStageOutput lam₁ (logQuadEnergy Q y 0) z₁ z₂ z₃ w₁ w₂ w₃ t =
          threeStageRegressor lam₁ z₂ z₃ w₃ t * (ω 0) ^ 2) ∧
      (∃ t ∈ Ici d,
        threeStageOutputPlus lam₁ (logQuadEnergy Q y 0) z₁ z₂ z₃ w₁ w₂ w₃ t ≠
          threeStageRegressor lam₁ z₂ z₃ w₃ t * (ω 0) ^ 2) := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 5
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin (5 * t)
  let u : ℝ → ℝ := fun t ↦ Real.cos t
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun xv uv ↦ uv • xv
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (Real.sin t - Real.cos (5 * t) / 5)
  let d : ℝ := 2
  let y : ℝ → Fin 1 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ uv ↦ uv • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let lam₁ : ℝ := 1
  -- Steady-state harmonic responses for β₀(t) = 2 * cos (t - 2)
  let w₁ : ℝ → ℝ := fun t ↦ Real.sin (t - 2) + Real.cos (t - 2)
  let w₂ : ℝ → ℝ := fun t ↦ Real.sin (t - 2)
  let w₃ : ℝ → ℝ := fun t ↦ (Real.sin (t - 2) - Real.cos (t - 2)) / 2
  -- Steady-state harmonic responses for ξ₀(t) = 2 * sin (t - 2) - (2 / 5) * cos (5 * (t - 2))
  let a₁ : ℝ := harmonicFilterStepSin 1 1 2 0
  let b₁ : ℝ := harmonicFilterStepCos 1 1 2 0
  let a₂ : ℝ := harmonicFilterStepSin 1 1 a₁ b₁
  let b₂ : ℝ := harmonicFilterStepCos 1 1 a₁ b₁
  let a₃ : ℝ := harmonicFilterStepSin 1 1 a₂ b₂
  let b₃ : ℝ := harmonicFilterStepCos 1 1 a₂ b₂
  let c₁ : ℝ := harmonicFilterStepSin 1 5 0 (-(2 / 5))
  let d₁ : ℝ := harmonicFilterStepCos 1 5 0 (-(2 / 5))
  let c₂ : ℝ := harmonicFilterStepSin 1 5 c₁ d₁
  let d₂ : ℝ := harmonicFilterStepCos 1 5 c₁ d₁
  let c₃ : ℝ := harmonicFilterStepSin 1 5 c₂ d₂
  let d₃ : ℝ := harmonicFilterStepCos 1 5 c₂ d₂
  let z₁ : ℝ → ℝ := fun t ↦
    a₁ * Real.sin (1 * (t - 2)) + b₁ * Real.cos (1 * (t - 2)) +
      (c₁ * Real.sin (5 * (t - 2)) + d₁ * Real.cos (5 * (t - 2)))
  let z₂ : ℝ → ℝ := fun t ↦
    a₂ * Real.sin (1 * (t - 2)) + b₂ * Real.cos (1 * (t - 2)) +
      (c₂ * Real.sin (5 * (t - 2)) + d₂ * Real.cos (5 * (t - 2)))
  let z₃ : ℝ → ℝ := fun t ↦
    a₃ * Real.sin (1 * (t - 2)) + b₃ * Real.cos (1 * (t - 2)) +
      (c₃ * Real.sin (5 * (t - 2)) + d₃ * Real.cos (5 * (t - 2)))
  refine ⟨f, u, Q, θ, C, d, lam₁, x, y, ω, 1, A, B, z₁, z₂, z₃, w₁, w₂, w₃,
    by norm_num, by norm_num, ?_, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t _ ↦ ?_, fun t _ ↦ by simp [C, y]⟩
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    have hinner : HasDerivAt (fun s : ℝ ↦ Real.sin s - Real.cos (5 * s) / 5)
        (Real.cos t + Real.sin (5 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (5 : ℝ) * s) 5 t := by
        simpa using (hasDerivAt_id t).const_mul (5 : ℝ)
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (5 * s)) (-Real.sin (5 * t) * 5) t := by
        simpa using hlin.cos
      have hs := Real.hasDerivAt_sin t
      convert (hs.sub (hc.div_const 5)) using 1
      ring
    have hexp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (Real.sin s - Real.cos (5 * s) / 5))
        (Real.exp (Real.sin t - Real.cos (5 * t) / 5) * (Real.cos t + Real.sin (5 * t)))
        (Ici 0) t :=
      hinner.exp.hasDerivWithinAt
    have hsum : (f (x t) (u t) + ∑ i : Fin 1, θ i t • Matrix.mulVec (Q i) (x t)) j =
        Real.exp (Real.sin t - Real.cos (5 * t) / 5) * (Real.cos t + Real.sin (5 * t)) := by
      fin_cases j
      simp [f, u, θ, Q, x]
      ring
    rwa [hsum]
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i
    exact ⟨by norm_num, 1, 0, fun t ↦ by simp [θ, ω]⟩
  · refine ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ by simp [Q],
      fun _ ↦ by simp [Q]⟩
  · intro i t _
    fin_cases i
    simp [Q, y, x, Matrix.one_mulVec, dotProduct, Real.exp_pos]
  · intro t _
    simp [f, A, B, Matrix.smul_mulVec, Matrix.one_mulVec]
  · -- ξ₀(t) = 2 * sin(t - 2) - (2 / 5) * cos(5 * (t - 2))
    have hξ_eq : ∀ t : ℝ, logQuadEnergy Q y 0 t =
        2 * Real.sin (1 * (t - 2)) + (-(2 / 5)) * Real.cos (5 * (t - 2)) := fun t ↦ by
      simp only [logQuadEnergy_apply, quadEnergy_apply, Q, y, x, d, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, ← Real.exp_add, Real.log_exp]
      ring_nf
    rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    rw [hξ_eq t]
    have h1 := hasDerivAt_harmonicFilterStep (lam := 1) (ω := 1) (by norm_num) 2 0 (t - 2)
    have h2 := hasDerivAt_harmonicFilterStep (lam := 1) (ω := 5) (by norm_num) 0 (-(2 / 5)) (t - 2)
    have hcomp1 := h1.comp t ((hasDerivAt_id t).sub_const 2)
    have hcomp2 := h2.comp t ((hasDerivAt_id t).sub_const 2)
    refine ((hcomp1.add hcomp2).hasDerivWithinAt).congr_deriv ?_
    dsimp [z₁, lam₁, a₁, b₁, c₁, d₁]
    ring
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    have h1 := hasDerivAt_harmonicFilterStep (lam := 1) (ω := 1) (by norm_num) a₁ b₁ (t - 2)
    have h2 := hasDerivAt_harmonicFilterStep (lam := 1) (ω := 5) (by norm_num) c₁ d₁ (t - 2)
    refine (((h1.comp t ((hasDerivAt_id t).sub_const 2)).add
      (h2.comp t ((hasDerivAt_id t).sub_const 2))).hasDerivWithinAt).congr_deriv ?_
    dsimp [z₁, z₂, lam₁, a₂, b₂, c₂, d₂]
    ring
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    have h1 := hasDerivAt_harmonicFilterStep (lam := 1) (ω := 1) (by norm_num) a₂ b₂ (t - 2)
    have h2 := hasDerivAt_harmonicFilterStep (lam := 1) (ω := 5) (by norm_num) c₂ d₂ (t - 2)
    refine (((h1.comp t ((hasDerivAt_id t).sub_const 2)).add
      (h2.comp t ((hasDerivAt_id t).sub_const 2))).hasDerivWithinAt).congr_deriv ?_
    dsimp [z₂, z₃, lam₁, a₃, b₃, c₃, d₃]
    ring
  · have hβ_eq : ∀ t : ℝ, betaCoeff Q (delayedNonlin f x u d) y 0 t = 2 * Real.cos (t - 2) :=
      fun t ↦ by
        simp only [betaCoeff_apply, alphaCoeff_apply, quadEnergy_apply, delayedNonlin_apply,
          Q, f, u, y, d, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply,
          smul_eq_mul]
        dsimp [x]
        field_simp [Real.exp_ne_zero]
        ring
    rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    rw [hβ_eq t]
    have hs := (Real.hasDerivAt_sin (t - 2)).comp t ((hasDerivAt_id t).sub_const 2)
    have hc := (Real.hasDerivAt_cos (t - 2)).comp t ((hasDerivAt_id t).sub_const 2)
    refine ((hs.add hc).hasDerivWithinAt).congr_deriv ?_
    dsimp [w₁, lam₁]
    ring
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    have hs := (Real.hasDerivAt_sin (t - 2)).comp t ((hasDerivAt_id t).sub_const 2)
    refine (hs.hasDerivWithinAt).congr_deriv ?_
    dsimp [w₁, w₂, lam₁]
    ring
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    have hs := (Real.hasDerivAt_sin (t - 2)).comp t ((hasDerivAt_id t).sub_const 2)
    have hc := (Real.hasDerivAt_cos (t - 2)).comp t ((hasDerivAt_id t).sub_const 2)
    refine (((hs.sub hc).div_const 2).hasDerivWithinAt).congr_deriv ?_
    dsimp [w₂, w₃, lam₁]
    ring
  · -- Verify exact steady-state equality threeStageOutput = threeStageRegressor * 25 on Ici d
    intro t _
    have hξ_eq : logQuadEnergy Q y 0 t =
        2 * Real.sin (1 * (t - 2)) + (-(2 / 5)) * Real.cos (5 * (t - 2)) := by
      simp only [logQuadEnergy_apply, quadEnergy_apply, Q, y, x, d, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, ← Real.exp_add, Real.log_exp]
      ring_nf
    rw [threeStageOutput_apply, threeStageRegressor_apply, hξ_eq]
    dsimp [z₁, z₂, z₃, w₁, w₂, w₃, lam₁, ω,
      a₁, b₁, a₂, b₂, a₃, b₃, c₁, d₁, c₂, d₂, c₃, d₃,
      harmonicFilterStepSin, harmonicFilterStepCos]
    simp only [one_mul]
    ring
  · refine ⟨2, self_mem_Ici, ?_⟩
    have hξ_eq : logQuadEnergy Q y 0 2 =
        2 * Real.sin (1 * (2 - 2)) + (-(2 / 5)) * Real.cos (5 * (2 - 2)) := by
      simp only [logQuadEnergy_apply, quadEnergy_apply, Q, y, x, d, Matrix.one_mulVec, dotProduct,
        Fin.sum_univ_one, ← Real.exp_add, Real.log_exp]
      ring_nf
    rw [threeStageOutputPlus_apply, threeStageRegressor_apply, hξ_eq]
    dsimp [z₁, z₂, z₃, w₁, w₂, w₃, lam₁, ω,
      a₁, b₁, a₂, b₂, a₃, b₃, c₁, d₁, c₂, d₂, c₃, d₃,
      harmonicFilterStepSin, harmonicFilterStepCos]
    norm_num

/-- Counterexample for `ifacconf.tex` lines 289 and 329–344 (omission of the filter
initial-condition transient): on a genuine 1D delayed plant satisfying Assumptions 1–4 with
nonvanishing harmonic parameter `θ` and zero-initialized 3-stage filters at `t = d`,
`q_0(d) ≠ \varphi_0(d) \omega_0^2`. -/
theorem exists_counterexample_zero_transient_linear_regression :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₁ : ℝ) (x y : ℝ → Fin 1 → ℝ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (ω : Fin 1 → ℝ) (k : ℤ) (z₁ z₂ z₃ w₁ w₂ w₃ : ℝ → ℝ),
      0 < d ∧ 0 < lam₁ ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∃ t : ℝ, θ 0 t ≠ 0) ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y 0) z₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y 0) w₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d) ∧
      z₁ d = 0 ∧ z₂ d = 0 ∧ z₃ d = 0 ∧ w₁ d = 0 ∧ w₂ d = 0 ∧ w₃ d = 0 ∧
      threeStageOutput lam₁ (logQuadEnergy Q y 0) z₁ z₂ z₃ w₁ w₂ w₃ d ≠
        threeStageRegressor lam₁ z₂ z₃ w₃ d * (ω 0) ^ 2 := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 5
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin (5 * t)
  let u : ℝ → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-Real.cos (5 * t) / 5)
  let d : ℝ := 2
  let y : ℝ → Fin 1 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let lam₁ : ℝ := 1
  let ξ := logQuadEnergy Q y 0
  let z₁ := lowPassFilterCurve lam₁ ξ d 0
  let z₂ := lowPassFilterCurve lam₁ z₁ d 0
  let z₃ := lowPassFilterCurve lam₁ z₂ d 0
  let w₁ : ℝ → ℝ := fun _ ↦ 0
  let w₂ : ℝ → ℝ := fun _ ↦ 0
  let w₃ : ℝ → ℝ := fun _ ↦ 0
  have hsol : IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) := by
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ by simp [C, y]⟩
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    have hinner : HasDerivAt (fun s : ℝ ↦ -Real.cos (5 * s) / 5) (Real.sin (5 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (5 : ℝ) * s) 5 t := by
        simpa using (hasDerivAt_id t).const_mul (5 : ℝ)
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (5 * s)) (-Real.sin (5 * t) * 5) t := by
        simpa using hlin.cos
      convert (hc.neg.div_const 5) using 1
      ring
    have hexp := hinner.exp.hasDerivWithinAt (s := Ici 0)
    have hsum : (f (x t) (u t) + ∑ i : Fin 1, θ i t • Matrix.mulVec (Q i) (x t)) j =
        Real.exp (-Real.cos (5 * t) / 5) * Real.sin (5 * t) := by
      fin_cases j
      simp [f, θ, Q, x, mul_comm]
    rwa [hsum]
  have hC : ∀ s : ℝ, C s = 1 := fun _ ↦ rfl
  have hQ : IsOrthogonalScaledProjFamily 1 Q :=
    ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ by simp [Q], fun _ ↦ by simp [Q]⟩
  have hpos : IsQuadFormPositiveOn Q y (Ici d) := fun i t _ ↦ by
    fin_cases i
    simp [Q, y, x, Matrix.one_mulVec, dotProduct, Real.exp_pos]
  have hξ_cont : ContinuousOn ξ (Ici d) :=
    fun t ht ↦ (hasDerivWithinAt_logQuadEnergy hsol hC hQ hpos 0 ht).continuousWithinAt
  have hz₁ : ODE.IsLowPassFilterSolOn lam₁ ξ z₁ (Ici d) :=
    isLowPassFilterSolOn_lowPassFilterCurve lam₁ hξ_cont 0
  have hz₁_cont : ContinuousOn z₁ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₁ t ht).continuousWithinAt
  have hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) :=
    isLowPassFilterSolOn_lowPassFilterCurve lam₁ hz₁_cont 0
  have hz₂_cont : ContinuousOn z₂ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₂ t ht).continuousWithinAt
  have hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) :=
    isLowPassFilterSolOn_lowPassFilterCurve lam₁ hz₂_cont 0
  have hβ_zero : ∀ t : ℝ, betaCoeff Q (delayedNonlin f x u d) y 0 t = 0 := fun t ↦ by
    simp [betaCoeff_apply, alphaCoeff_apply, delayedNonlin_apply, f]
  refine ⟨f, u, Q, θ, C, d, lam₁, x, y, A, B, ω, 1, z₁, z₂, z₃, w₁, w₂, w₃,
    by norm_num, by norm_num, hsol, ?_, ?_, hC, hQ, hpos, fun _ _ ↦ by simp [f, A, B],
    hz₁, hz₂, hz₃, ?_, ?_, ?_, lowPassFilterCurve_self _ _ _ _, lowPassFilterCurve_self _ _ _ _,
    lowPassFilterCurve_self _ _ _ _, rfl, rfl, rfl, ?_⟩
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i
    exact ⟨by norm_num, 1, 0, fun t ↦ by simp [θ, ω]⟩
  · refine ⟨Real.pi / 10, ?_⟩
    simp only [θ]
    rw [show (5 : ℝ) * (Real.pi / 10) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    rw [hβ_zero t]
    simpa [w₁] using hasDerivWithinAt_const t (Ici d) (0 : ℝ)
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    simpa [w₁, w₂] using hasDerivWithinAt_const t (Ici d) (0 : ℝ)
  · rw [ODE.isLowPassFilterSolOn_iff]
    intro t _
    simpa [w₂, w₃] using hasDerivWithinAt_const t (Ici d) (0 : ℝ)
  · have hξd : ξ d = -(2 / 5) := by
      simp only [ξ, logQuadEnergy_apply, quadEnergy_apply, Q, y, x, d, Matrix.one_mulVec,
        dotProduct, Fin.sum_univ_one, sub_self, mul_zero, Real.cos_zero, ← Real.exp_add,
        Real.log_exp]
      ring
    rw [threeStageOutput_apply, threeStageRegressor_apply]
    change lam₁ ^ 3 * (ξ d - 3 * z₁ d + 3 * z₂ d - z₃ d) -
        lam₁ ^ 2 * (w₁ d - 2 * w₂ d + w₃ d) ≠
      (w₃ d - lam₁ * (z₂ d - z₃ d)) * (ω 0) ^ 2
    simp only [z₁, z₂, z₃, lowPassFilterCurve_self, w₁, w₂, w₃, hξd, lam₁]
    norm_num

/-- Unconditional intended-domain non-vacuity witness for `freqEstimator_exp_convergence` and
`freqEstimator_tendsto`: a `1`-dimensional delayed plant satisfying Assumptions 1–4,
`IsHarmonicParam`, nonvanishing amplitude `a₁^2 + a₂^2 > 0`, zero-initialized 3-stage filters, and
a gradient frequency estimator starting at `\hat{v}_0(d) = 0 ≠ \omega_0^2` that converges to
`\omega_0^2` and `\omega_0`. -/
theorem exists_freqEstimator_convergence_witness :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₁ γ₁ a₁ a₂ : ℝ)
      (x y : ℝ → Fin 1 → ℝ) (ω : Fin 1 → ℝ) (k : ℤ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (z₁ z₂ z₃ w₁ w₂ w₃ v_hat : ℝ → ℝ),
      0 < d ∧ 0 < lam₁ ∧ 0 < γ₁ ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ t : ℝ, θ 0 t = a₁ * Real.sin (ω 0 * t) + a₂ * Real.cos (ω 0 * t)) ∧
      0 < a₁ ^ 2 + a₂ ^ 2 ∧
      ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y 0) z₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y 0) w₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt v_hat
        (γ₁ * threeStageRegressor lam₁ z₂ z₃ w₃ t *
          (threeStageOutput lam₁ (logQuadEnergy Q y 0) z₁ z₂ z₃ w₁ w₂ w₃ t -
            threeStageRegressor lam₁ z₂ z₃ w₃ t * v_hat t))
        (Ici d) t) ∧
      v_hat d ≠ (ω 0) ^ 2 ∧
      Tendsto v_hat atTop (𝓝 ((ω 0) ^ 2)) ∧
      Tendsto (omegaEst v_hat) atTop (𝓝 (ω 0)) := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 5
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin (5 * t)
  let u : ℝ → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-Real.cos (5 * t) / 5)
  let d : ℝ := 2
  let y : ℝ → Fin 1 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let lam₁ : ℝ := 1
  let γ₁ : ℝ := 1
  let ξ := logQuadEnergy Q y 0
  let z₁ := lowPassFilterCurve lam₁ ξ d 0
  let z₂ := lowPassFilterCurve lam₁ z₁ d 0
  let z₃ := lowPassFilterCurve lam₁ z₂ d 0
  let w₁ : ℝ → ℝ := fun _ ↦ 0
  let w₂ : ℝ → ℝ := fun _ ↦ 0
  let w₃ : ℝ → ℝ := fun _ ↦ 0
  let φ := threeStageRegressor lam₁ z₂ z₃ w₃
  let q := threeStageOutput lam₁ ξ z₁ z₂ z₃ w₁ w₂ w₃
  let v_hat := dampedLinearSol (fun t ↦ γ₁ * (φ t) ^ 2) (fun t ↦ γ₁ * φ t * q t) d 0
  have hsol : IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) := by
    refine ⟨fun t _ ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_, fun t _ ↦ by simp [C, y]⟩
    have hinner : HasDerivAt (fun s : ℝ ↦ -Real.cos (5 * s) / 5) (Real.sin (5 * t)) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (5 * s)) (-Real.sin (5 * t) * 5) t := by
        simpa using ((hasDerivAt_id t).const_mul (5 : ℝ)).cos
      convert (hc.neg.div_const 5) using 1; ring
    have hexp := hinner.exp.hasDerivWithinAt (s := Ici 0)
    have hsum : (f (x t) (u t) + ∑ i : Fin 1, θ i t • Matrix.mulVec (Q i) (x t)) j =
        Real.exp (-Real.cos (5 * t) / 5) * Real.sin (5 * t) := by
      fin_cases j; simp [f, θ, Q, x, mul_comm]
    rwa [hsum]
  have hC : ∀ s : ℝ, C s = 1 := fun _ ↦ rfl
  have hQ : IsOrthogonalScaledProjFamily 1 Q :=
    ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ by simp [Q], fun _ ↦ by simp [Q]⟩
  have hpos : IsQuadFormPositiveOn Q y (Ici d) := fun i t _ ↦ by
    fin_cases i; simp [Q, y, x, Matrix.one_mulVec, dotProduct, Real.exp_pos]
  have hθ : IsHarmonicParam ω θ := by
    rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; exact ⟨by norm_num, 1, 0, fun t ↦ by simp [θ, ω]⟩
  have hξ_cont : ContinuousOn ξ (Ici d) :=
    fun t ht ↦ (hasDerivWithinAt_logQuadEnergy hsol hC hQ hpos 0 ht).continuousWithinAt
  have hz₁ : ODE.IsLowPassFilterSolOn lam₁ ξ z₁ (Ici d) :=
    isLowPassFilterSolOn_lowPassFilterCurve lam₁ hξ_cont 0
  have hz₁_cont : ContinuousOn z₁ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₁ t ht).continuousWithinAt
  have hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) :=
    isLowPassFilterSolOn_lowPassFilterCurve lam₁ hz₁_cont 0
  have hz₂_cont : ContinuousOn z₂ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₂ t ht).continuousWithinAt
  have hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) :=
    isLowPassFilterSolOn_lowPassFilterCurve lam₁ hz₂_cont 0
  have hz₃_cont : ContinuousOn z₃ (Ici d) :=
    fun t ht ↦ ((ODE.isLowPassFilterSolOn_iff _ _ _ _).mp hz₃ t ht).continuousWithinAt
  have hβ_zero : ∀ t : ℝ, betaCoeff Q (delayedNonlin f x u d) y 0 t = 0 := fun t ↦ by
    simp [betaCoeff_apply, alphaCoeff_apply, delayedNonlin_apply, f]
  have hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y 0) w₁ (Ici d) :=
    (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      rw [hβ_zero t]; simpa [w₁] using hasDerivWithinAt_const t (Ici d) (0 : ℝ)
  have hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d) :=
    (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      simpa [w₁, w₂] using hasDerivWithinAt_const t (Ici d) (0 : ℝ)
  have hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d) :=
    (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      simpa [w₂, w₃] using hasDerivWithinAt_const t (Ici d) (0 : ℝ)
  have hφ_cont : ContinuousOn φ (Ici d) :=
    continuousOn_const.sub (continuousOn_const.mul (hz₂_cont.sub hz₃_cont))
  have hq_cont : ContinuousOn q (Ici d) := by
    refine (continuousOn_const.mul
      (((hξ_cont.sub (continuousOn_const.mul hz₁_cont)).add
        (continuousOn_const.mul hz₂_cont)).sub hz₃_cont)).sub
      (continuousOn_const.mul
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_const)).add
          continuousOn_const))
  have hv : ∀ t ∈ Ici d, HasDerivWithinAt v_hat
      (γ₁ * φ t * (q t - φ t * v_hat t)) (Ici d) t := fun t ht ↦ by
    have hc : ContinuousOn (fun s ↦ γ₁ * (φ s) ^ 2) (Ici d) :=
      continuousOn_const.mul (hφ_cont.pow 2)
    have hg : ContinuousOn (fun s ↦ γ₁ * φ s * q s) (Ici d) :=
      (continuousOn_const.mul hφ_cont).mul hq_cont
    refine (hasDerivWithinAt_dampedLinearSol hc hg (0 : ℝ) ht).congr_deriv ?_
    simp only [smul_eq_mul]; ring
  have hconv := freqEstimator_tendsto (by norm_num : (0 : ℝ) ≤ d) hsol hC hQ hpos hθ
    (by norm_num : (0 : ℝ) < lam₁) (by norm_num : (0 : ℝ) < γ₁) 0
    (a₁ := 1) (a₂ := 0) (fun t ↦ by simp [θ, ω]) (by norm_num)
    hz₁ hz₂ hz₃ hw₁ hw₂ hw₃ hv
  refine ⟨f, u, Q, θ, C, d, lam₁, γ₁, 1, 0, x, y, ω, 1, A, B, z₁, z₂, z₃, w₁, w₂, w₃, v_hat,
    by norm_num, by norm_num, by norm_num, hsol, hθ, hC, hQ, hpos,
    fun t _ ↦ by simp [f, A, B], fun t ↦ by simp [θ, ω], by norm_num,
    hz₁, hz₂, hz₃, hw₁, hw₂, hw₃, hv, ?_, hconv.1, hconv.2.1⟩
  simp only [v_hat, dampedLinearSol_self, ω]; norm_num

/-- Necessity counterexample for the identifiability condition `0 < a₁ ^ 2 + a₂ ^ 2` in
`freqEstimator_exp_convergence` and `freqEstimator_tendsto` (`ifacconf.tex` Section 3.2):
when `a₁ = a₂ = 0`, all plant, filter, and gradient-estimator hypotheses hold for `\omega_0 = 5`,
yet `\hat{v}_0(t) = 0` and `\hat{\omega}_0(t) = 0` fail to converge to `\omega_0^2` and
`\omega_0`. -/
theorem exists_counterexample_zero_amplitude_freqEstimator :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₁ γ₁ a₁ a₂ : ℝ)
      (x y : ℝ → Fin 1 → ℝ) (ω : Fin 1 → ℝ) (k : ℤ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (z₁ z₂ z₃ w₁ w₂ w₃ v_hat : ℝ → ℝ),
      0 < d ∧ 0 < lam₁ ∧ 0 < γ₁ ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧
      IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧
      IsOrthogonalScaledProjFamily k Q ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ t : ℝ, θ 0 t = a₁ * Real.sin (ω 0 * t) + a₂ * Real.cos (ω 0 * t)) ∧
      a₁ ^ 2 + a₂ ^ 2 = 0 ∧
      ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y 0) z₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y 0) w₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt v_hat
        (γ₁ * threeStageRegressor lam₁ z₂ z₃ w₃ t *
          (threeStageOutput lam₁ (logQuadEnergy Q y 0) z₁ z₂ z₃ w₁ w₂ w₃ t -
            threeStageRegressor lam₁ z₂ z₃ w₃ t * v_hat t))
        (Ici d) t) ∧
      ¬ Tendsto v_hat atTop (𝓝 ((ω 0) ^ 2)) ∧
      ¬ Tendsto (omegaEst v_hat) atTop (𝓝 (ω 0)) := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 5
  let θ : Fin 1 → ℝ → ℝ := fun _ _ ↦ 0
  let u : ℝ → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let y : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let z : ℝ → ℝ := fun _ ↦ 0
  have hξ_zero : ∀ t : ℝ, logQuadEnergy Q y 0 t = 0 := fun t ↦ by
    simp [logQuadEnergy_apply, quadEnergy_apply, Q, y, Matrix.one_mulVec, dotProduct]
  have hβ_zero : ∀ t : ℝ, betaCoeff Q (delayedNonlin f x u 2) y 0 t = 0 := fun t ↦ by
    simp [betaCoeff_apply, alphaCoeff_apply, delayedNonlin_apply, f]
  have hz_lpf : ODE.IsLowPassFilterSolOn 1 z z (Ici (2 : ℝ)) :=
    (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      simpa [z] using hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  refine ⟨f, u, Q, θ, C, 2, 1, 1, 0, 0, x, y, ω, 1, A, B, z, z, z, z, z, z, z,
    by norm_num, by norm_num, by norm_num, ?_, ?_, fun _ ↦ rfl, ?_, ?_,
    fun _ _ ↦ by simp [f, A, B], fun _ ↦ by simp [θ], by norm_num,
    ?_, hz_lpf, hz_lpf, ?_, hz_lpf, hz_lpf, ?_, ?_, ?_⟩
  · refine ⟨fun t _ ↦ ?_, fun _ _ ↦ by simp [C, x, y]⟩
    simpa [f, θ] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; exact ⟨by norm_num, 0, 0, fun _ ↦ by simp [θ]⟩
  · exact ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun _ ↦ by simp [Q], fun _ ↦ by simp [Q]⟩
  · intro i t _; fin_cases i; simp [Q, y, Matrix.one_mulVec, dotProduct]
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      rw [hξ_zero t]; simpa [z] using hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      rw [hβ_zero t]; simpa [z] using hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  · intro t _
    simpa [z, threeStageRegressor_apply, threeStageOutput_apply, hξ_zero t] using
      hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  · intro h
    have h0 : (0 : ℝ) = (ω 0) ^ 2 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num [ω] at h0
  · intro h
    have hconst : omegaEst z = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [omegaEst_apply, z]
    rw [hconst] at h
    have h0 : (0 : ℝ) = ω 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num [ω] at h0

end ErrataCounterexamples

end
end Papers.arxiv_2211_08827
