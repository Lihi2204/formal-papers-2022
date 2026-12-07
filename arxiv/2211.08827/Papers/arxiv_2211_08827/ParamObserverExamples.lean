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
public import Papers.arxiv_2211_08827.DampingODE
public import Papers.arxiv_2211_08827.FreqEstimator
public import Papers.arxiv_2211_08827.ParamObserver
public import Papers.arxiv_2211_08827.Plant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3.3 DREM Parameter-Observer Non-Vacuity Witness and Sharpness Counterexample

Companion witnesses and sharpness counterexamples for the Section 3.3 DREM parameter observer in
Kozachek, Bobtsov, and Nikolaev (`arXiv:2211.08827`, Section 3.3):

1. `Papers.arxiv_2211_08827.exists_drem_paramObserver_witness`: unconditional intended-domain
   joint non-vacuity witness satisfying all hypotheses of
   `Papers.arxiv_2211_08827.drem_paramObserver_exp_convergence` and
   `Papers.arxiv_2211_08827.freqAndParamObserver_exp_convergence`, including constant positive
   DREM determinant `\Delta_0(t) = 1 / 20` (hence persistent excitation of `\Delta_0^2`) and
   nontrivial initial parameter error `\hat{a}_0(d) ≠ a_0`.
2. `Papers.arxiv_2211_08827.exists_counterexample_unexcited_drem_paramObserver`: necessity
   counterexample showing that without excitation of `\Delta_i^2`, even on a globally stable 1D
   delayed plant satisfying Assumptions 1–4, `IsHarmonicParam`, nonvanishing amplitude, uniform
   output boundedness, and exact frequency `\hat{\omega}_0 = \omega_0`, `\hat{a}_0(t)` fails to
   converge to `a_0`.

## Main declarations

- `Papers.arxiv_2211_08827.exists_drem_paramObserver_witness`
- `Papers.arxiv_2211_08827.exists_counterexample_unexcited_drem_paramObserver`
-/

public section

namespace Papers.arxiv_2211_08827

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

private lemma hasDerivAt_shift_trig (c a b ω d t : ℝ) :
    HasDerivAt (fun τ ↦ c + a * Real.sin (ω * (τ - d)) + b * Real.cos (ω * (τ - d)))
      (a * ω * Real.cos (ω * (t - d)) - b * ω * Real.sin (ω * (t - d))) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ ω * (τ - d)) ω t := by
    simpa using ((hasDerivAt_id t).sub_const d).const_mul ω
  convert ((hasDerivAt_const t c).add (hlin.sin.const_mul a)).add (hlin.cos.const_mul b) using 1
  ring

private lemma hasDerivWithinAt_mulVec_const_right {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {M' : Matrix (Fin m) (Fin n) ℝ}
    (v : Fin n → ℝ) {s : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun τ ↦ Matrix.mulVec (M τ) v) (Matrix.mulVec M' v) s t := by
  refine hasDerivWithinAt_pi.mpr fun r ↦ ?_
  have hrow := (hasDerivWithinAt_pi.mp hM) r
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ c : Fin n, M τ r c * v c)
      (∑ c : Fin n, M' r c * v c) s t :=
    HasDerivWithinAt.fun_sum fun c _ ↦ ((hasDerivWithinAt_pi.mp hrow) c).mul_const (v c)
  simpa only [Matrix.mulVec, dotProduct] using hsum

private lemma continuousOn_matrix_entry {m n : ℕ} {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) (r : Fin m) (c : Fin n) :
    ContinuousOn (fun t ↦ M t r c) s :=
  continuousOn_pi.mp (continuousOn_pi.mp hM r) c

private lemma norm_transpose_mul_self_le_local {n : ℕ} (M : Matrix (Fin n) (Fin 2) ℝ) :
    ‖Mᵀ * M‖ ≤ (n : ℝ) * ‖M‖ ^ 2 := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro r c
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  calc |∑ q : Fin n, Mᵀ r q * M q c|
      ≤ ∑ q : Fin n, |M q r * M q c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q : Fin n, ‖M‖ ^ 2 := Finset.sum_le_sum fun q _ ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (Matrix.norm_apply_le_norm M)
          (Matrix.norm_apply_le_norm M) (abs_nonneg _) (norm_nonneg _)
    _ = (n : ℝ) * ‖M‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma abs_det_fin_two_le_local (M : Matrix (Fin 2) (Fin 2) ℝ) :
    |M.det| ≤ 2 * ‖M‖ ^ 2 := by
  rw [Matrix.det_fin_two]
  have h00 : |M 0 0| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h11 : |M 1 1| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h01 : |M 0 1| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h10 : |M 1 0| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h1 : |M 0 0 * M 1 1| ≤ ‖M‖ ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul h00 h11 (abs_nonneg _) (norm_nonneg _)
  have h2 : |M 0 1 * M 1 0| ≤ ‖M‖ ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul h01 h10 (abs_nonneg _) (norm_nonneg _)
  linarith [abs_sub (M 0 0 * M 1 1) (M 0 1 * M 1 0)]

/-- Unconditional intended-domain non-vacuity witness for `drem_paramObserver_exp_convergence` and
`freqAndParamObserver_exp_convergence`: satisfies Assumptions 1–4, `IsHarmonicParam`, nonvanishing
amplitude, uniform output bound `‖y t‖ ≤ 1`, all Section 3.2/3.3 ODEs, constant positive DREM
determinant `\Delta_0(t) = 1/20` (hence PE of `\Delta_0^2`), and nontrivial initial error
`\hat{a}_0(d) ≠ a_0`. -/
theorem exists_drem_paramObserver_witness :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₁ γ₁ lam₂ lam₃ γ₂ By t₁ T α : ℝ)
      (x y z_x z_f : ℝ → Fin 1 → ℝ) (ω : Fin 1 → ℝ) (k : ℤ) (a₀ : Fin 2 → ℝ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (z₁ z₂ z₃ w₁ w₂ w₃ v_hat : ℝ → ℝ) (Φ₀ : ℝ → Matrix (Fin 1) (Fin 2) ℝ)
      (Y₀ a_hat : ℝ → Fin 2 → ℝ) (Ω₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < d ∧ 0 < lam₁ ∧ 0 < γ₁ ∧ 0 < lam₂ ∧ 0 < lam₃ ∧ 0 < γ₂ ∧ 0 ≤ By ∧ d ≤ t₁ ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧ IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧ IsOrthogonalScaledProjFamily k Q ∧ IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ t : ℝ, θ 0 t = a₀ 0 * Real.sin (ω 0 * t) + a₀ 1 * Real.cos (ω 0 * t)) ∧
      0 < a₀ 0 ^ 2 + a₀ 1 ^ 2 ∧ (∀ t ≥ d, ‖y t‖ ≤ By) ∧
      ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y 0) z₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d) ∧ ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y 0) w₁ (Ici d) ∧
      ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d) ∧ ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt v_hat (γ₁ * threeStageRegressor lam₁ z₂ z₃ w₃ t *
        (threeStageOutput lam₁ (logQuadEnergy Q y 0) z₁ z₂ z₃ w₁ w₂ w₃ t -
          threeStageRegressor lam₁ z₂ z₃ w₃ t * v_hat t)) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t)
        (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt Φ₀
        (-lam₂ • Φ₀ t + lam₂ • delayedRegSource Q k (omegaEst v_hat) y d 0 t) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt Y₀ (-lam₃ • Y₀ t + lam₃ • Matrix.mulVec (Φ₀ t)ᵀ
        (Matrix.mulVec (Q 0) (filteredStateOutput lam₂ y z_x z_f t))) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt Ω₀ (-lam₃ • Ω₀ t + lam₃ • ((Φ₀ t)ᵀ * Φ₀ t)) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt a_hat
        (-γ₂ • dremDelta Ω₀ t • (dremDelta Ω₀ t • a_hat t - dremZ Ω₀ Y₀ t)) (Ici d) t) ∧
      IsPersistentlyExcitingOn (fun t ↦ (dremDelta Ω₀ t) ^ 2) t₁ T α ∧ a_hat d ≠ a₀ := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin t
  let a₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℝ → ℝ := fun t ↦ -Real.sin t
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun xv uv ↦ uv • xv
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ uv ↦ uv • 1
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let y : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let z0 : ℝ → ℝ := fun _ ↦ 0
  let w₁ : ℝ → ℝ := fun t ↦ 0 + (-1) * Real.sin (1 * (t - 2)) + 1 * Real.cos (1 * (t - 2))
  let w₂ : ℝ → ℝ := fun t ↦ 0 + 0 * Real.sin (1 * (t - 2)) + 1 * Real.cos (1 * (t - 2))
  let w₃ : ℝ → ℝ := fun t ↦ 0 + (1 / 2) * Real.sin (1 * (t - 2)) + (1 / 2) * Real.cos (1 * (t - 2))
  let v_hat : ℝ → ℝ := fun _ ↦ 1
  let z_x : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let z_f : ℝ → Fin 1 → ℝ :=
    fun t _ ↦ 0 + (-(1 / 2)) * Real.sin (1 * (t - 2)) + (1 / 2) * Real.cos (1 * (t - 2))
  let Φ₀ : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun t ↦ Matrix.of fun _ c ↦
    if c = 0 then 0 + (1 / 2) * Real.sin (1 * (t - 2)) + (-(1 / 2)) * Real.cos (1 * (t - 2))
    else 0 + (1 / 2) * Real.sin (1 * (t - 2)) + (1 / 2) * Real.cos (1 * (t - 2))
  let Ω₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun r c ↦
    if r = 0 ∧ c = 0 then
      (1 / 4 : ℝ) + (-(1 / 20)) * Real.sin (2 * (t - 2)) + (1 / 10) * Real.cos (2 * (t - 2))
    else if r = 1 ∧ c = 1 then
      (1 / 4 : ℝ) + (1 / 20) * Real.sin (2 * (t - 2)) + (-(1 / 10)) * Real.cos (2 * (t - 2))
    else 0 + (-(1 / 10)) * Real.sin (2 * (t - 2)) + (-(1 / 20)) * Real.cos (2 * (t - 2))
  let Y₀ : ℝ → Fin 2 → ℝ := fun t ↦ Matrix.mulVec (Ω₀ t) a₀
  let a_hat : ℝ → Fin 2 → ℝ := fun t c ↦ if c = 0 then 1 - Real.exp (-(t - 2) / 400) else 0
  have hΔ : ∀ t : ℝ, dremDelta Ω₀ t = 1 / 20 := fun t ↦ by
    simp [dremDelta_apply, Matrix.det_fin_two, Ω₀]
    linear_combination -(1 / 80 : ℝ) * Real.sin_sq_add_cos_sq (2 * (t - 2))
  have hΩ : ∀ t ∈ Ici (2 : ℝ),
      HasDerivWithinAt Ω₀ (-(1 : ℝ) • Ω₀ t + (1 : ℝ) • ((Φ₀ t)ᵀ * Φ₀ t)) (Ici 2) t :=
    fun t _ ↦ hasDerivWithinAt_pi.mpr fun r ↦ hasDerivWithinAt_pi.mpr fun c ↦ by
      fin_cases r <;> fin_cases c <;>
        refine (hasDerivAt_shift_trig _ _ _ 2 2 t).hasDerivWithinAt.congr_deriv ?_ <;>
        simp [Ω₀, Φ₀, Matrix.mul_apply, Real.sin_two_mul, Real.cos_two_mul] <;>
        linear_combination -(1 / 4 : ℝ) * Real.sin_sq_add_cos_sq (t - 2)
  have hreg : ∀ t : ℝ, Matrix.mulVec (Q 0) (filteredStateOutput 1 y z_x z_f t) =
      Matrix.mulVec (Φ₀ t) a₀ := fun t ↦ by
    ext r; fin_cases r
    simp [Q, filteredStateOutput_apply, y, z_x, z_f, Φ₀, a₀, Matrix.mulVec, dotProduct]; ring
  refine ⟨f, u, Q, θ, C, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1 / 400, x, y, z_x, z_f, ω, 1, a₀, A, B,
    z0, z0, z0, w₁, w₂, w₃, v_hat, Φ₀, Y₀, a_hat, Ω₀, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, ?_, ?_, fun _ ↦ rfl, ?_, ?_,
    fun t _ ↦ by simp [f, A, B, Matrix.smul_mulVec, Matrix.one_mulVec],
    fun t ↦ by simp [θ, ω, a₀], by norm_num [a₀], fun _ _ ↦ by simp [y],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΩ, ?_, ?_, ?_⟩
  · refine ⟨fun t _ ↦ ?_, fun _ _ ↦ by simp [C, x, y]⟩
    simpa [f, u, θ, Q, x] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; exact ⟨by norm_num, 1, 0, fun t ↦ by simp [θ, ω]⟩
  · exact ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      fun _ ↦ by simp [Q], fun _ ↦ by simp [Q]⟩
  · intro i _ _; fin_cases i; simp [Q, y, Matrix.one_mulVec, dotProduct]
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      simpa [z0, logQuadEnergy_apply, quadEnergy_apply, Q, y, Matrix.one_mulVec, dotProduct] using
        hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      simpa [z0] using hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦ by
      simpa [z0] using hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦
      (hasDerivAt_shift_trig 0 (-1) 1 1 2 t).hasDerivWithinAt.congr_deriv <| by
        simp [betaCoeff_apply, alphaCoeff_apply, quadEnergy_apply, delayedNonlin_apply,
          Q, f, u, x, y, w₁, Matrix.one_mulVec, dotProduct]; ring
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦
      (hasDerivAt_shift_trig 0 0 1 1 2 t).hasDerivWithinAt.congr_deriv <| by simp [w₁, w₂]
  · exact (ODE.isLowPassFilterSolOn_iff _ _ _ _).mpr fun t _ ↦
      (hasDerivAt_shift_trig 0 (1 / 2) (1 / 2) 1 2 t).hasDerivWithinAt.congr_deriv <| by
        simp [w₂, w₃]; ring
  · intro t _
    refine (hasDerivWithinAt_const t (Ici (2 : ℝ)) (1 : ℝ)).congr_deriv ?_
    simp [threeStageRegressor_apply, threeStageOutput_apply, logQuadEnergy_apply, quadEnergy_apply,
      Q, y, z0, w₁, w₂, w₃, v_hat, Matrix.one_mulVec, dotProduct, -zero_eq_mul, -mul_eq_zero]; ring
  · intro t _
    simpa [z_x, y] using hasDerivWithinAt_const t (Ici (2 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))
  · intro t _
    refine hasDerivWithinAt_pi.mpr fun j ↦ ?_
    fin_cases j
    exact (hasDerivAt_shift_trig 0 (-(1 / 2)) (1 / 2) 1 2 t).hasDerivWithinAt.congr_deriv <| by
      simp [z_f, delayedNonlin_apply, f, u, x]; ring
  · intro t _
    refine hasDerivWithinAt_pi.mpr fun r ↦ hasDerivWithinAt_pi.mpr fun c ↦ ?_
    fin_cases r; fin_cases c
    · refine (hasDerivAt_shift_trig _ _ _ 1 2 t).hasDerivWithinAt.congr_deriv ?_
      simp [Φ₀, delayedRegSource_apply, harmonicBasisFn_apply_zero, omegaEst_apply, v_hat, Q, y,
        Matrix.one_mulVec]; ring
    · refine (hasDerivAt_shift_trig _ _ _ 1 2 t).hasDerivWithinAt.congr_deriv ?_
      simp [Φ₀, delayedRegSource_apply, harmonicBasisFn_apply_one, omegaEst_apply, v_hat, Q, y,
        Matrix.one_mulVec]; ring
  · intro t ht
    refine (hasDerivWithinAt_mulVec_const_right a₀ (hΩ t ht)).congr_deriv ?_
    rw [hreg t, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  · intro t _
    have hZ : dremZ Ω₀ Y₀ t = (1 / 20 : ℝ) • a₀ := by
      simp only [dremZ_apply, Y₀, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← dremDelta_apply, hΔ t]
    refine hasDerivWithinAt_pi.mpr fun c ↦ ?_
    fin_cases c
    · have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-(s - 2) / 400))
          ((1 / 400 : ℝ) * Real.exp (-(t - 2) / 400)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - 2) 1 t := by
          simpa using (hasDerivAt_id t).sub_const (2 : ℝ)
        have hl : HasDerivAt (fun s : ℝ ↦ -(s - 2) / 400) (-(1 / 400 : ℝ)) t := by
          convert h1.fun_neg.div_const 400 using 1; ring
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub hl.exp using 1; ring
      refine hd.hasDerivWithinAt.congr_deriv ?_
      rw [hΔ t, hZ]; simp [a_hat, a₀, Matrix.vecHead]; ring
    · refine (hasDerivWithinAt_const t (Ici (2 : ℝ)) (0 : ℝ)).congr_deriv ?_
      rw [hΔ t, hZ]; simp [a_hat, a₀, Matrix.vecHead, Matrix.vecTail]
  · refine ⟨by norm_num, by norm_num, ?_, fun t _ ↦ sq_nonneg _, fun t _ ↦ ?_⟩
    · simp only [hΔ]; exact continuousOn_const
    · simp only [hΔ, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
      norm_num
  · intro h; have h0 := congrFun h 0; simp [a_hat, a₀] at h0

private lemma norm_le_exp_of_lpf_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : ℝ → E} {M : ℝ} (hM : 0 ≤ M) (hg : ContinuousOn g (Ici (2 : ℝ)))
    (hgb : ∀ s ≥ (2 : ℝ), ‖g s‖ ≤ M * Real.exp (-2 * (s - 2))) {t : ℝ} (ht : (2 : ℝ) ≤ t) :
    ‖lowPassFilterCurve 1 g 2 0 t‖ ≤ M * Real.exp (-(t - 2)) := by
  have hbound := norm_le_exp_neg_integral_add_integral (c := fun _ ↦ (1 : ℝ))
    (g := fun s ↦ (1 : ℝ) • g s) continuousOn_const (continuousOn_const.smul hg)
    (fun s hs ↦ hasDerivWithinAt_lowPassFilterCurve 1 hg 0 hs) ht
  simp only [lowPassFilterCurve_self, norm_zero, mul_zero, zero_add, one_smul,
    intervalIntegral.integral_const, smul_eq_mul, mul_one] at hbound
  have hint_le : ∫ s in (2 : ℝ)..t, Real.exp (-(t - s)) * ‖g s‖ ≤
      ∫ s in (2 : ℝ)..t, (M * Real.exp (-(t - 2))) * Real.exp (-(s - 2)) := by
    refine intervalIntegral.integral_mono_on ht ?_ ?_ fun s hs ↦ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn.mul
        (hg.mono Icc_subset_Ici_self).norm).intervalIntegrable_of_Icc ht
    · exact Continuous.intervalIntegrable (by fun_prop) 2 t
    · calc Real.exp (-(t - s)) * ‖g s‖
          ≤ Real.exp (-(t - s)) * (M * Real.exp (-2 * (s - 2))) :=
            mul_le_mul_of_nonneg_left (hgb s hs.1) (Real.exp_pos _).le
        _ = (M * Real.exp (-(t - 2))) * Real.exp (-(s - 2)) := by
            rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hftc : ∫ s in (2 : ℝ)..t, Real.exp (-(s - 2)) = 1 - Real.exp (-(t - 2)) := by
    have hderiv : ∀ s ∈ uIcc (2 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ -Real.exp (-(u - 2))) (Real.exp (-(s - 2))) s := fun s _ ↦ by
      have hl : HasDerivAt (fun u : ℝ ↦ -(u - 2)) (-1) s :=
        ((hasDerivAt_id s).sub_const (2 : ℝ)).fun_neg
      convert hl.exp.fun_neg using 1; ring
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 2 t)
    rw [hsub]; simp only [sub_self, neg_zero, Real.exp_zero]; ring
  rw [intervalIntegral.integral_const_mul, hftc] at hint_le
  exact hbound.trans (hint_le.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (Real.exp_pos _).le)))

/-- Necessity counterexample for the DREM excitation hypothesis on `\Delta_i^2` in
`drem_paramObserver_exp_convergence` (`ifacconf.tex` Section 3.3): on a globally stable 1D delayed
plant satisfying Assumptions 1–4, `IsHarmonicParam`, nonvanishing amplitude, uniform output
boundedness, and exact frequency `\hat{\omega}_0 = \omega_0`, exponential output decay forces
`\int_d^\infty \Delta_0^2 < \infty` so `\hat{a}_0(t)` fails to converge to `a_0`. -/
theorem exists_counterexample_unexcited_drem_paramObserver :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₂ lam₃ γ₂ By : ℝ)
      (x y z_x z_f : ℝ → Fin 1 → ℝ) (ω : Fin 1 → ℝ) (k : ℤ) (a₀ : Fin 2 → ℝ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ))
      (ω_hat : ℝ → ℝ) (Φ₀ : ℝ → Matrix (Fin 1) (Fin 2) ℝ)
      (Y₀ a_hat : ℝ → Fin 2 → ℝ) (Ω₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      0 < d ∧ 0 < lam₂ ∧ 0 < lam₃ ∧ 0 < γ₂ ∧ 0 ≤ By ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧ IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧ IsOrthogonalScaledProjFamily k Q ∧ IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ t : ℝ, θ 0 t = a₀ 0 * Real.sin (ω 0 * t) + a₀ 1 * Real.cos (ω 0 * t)) ∧
      0 < a₀ 0 ^ 2 + a₀ 1 ^ 2 ∧ (∀ t ≥ d, ‖y t‖ ≤ By) ∧ (∀ t : ℝ, ω_hat t = ω 0) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t)
        (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt Φ₀
        (-lam₂ • Φ₀ t + lam₂ • delayedRegSource Q k ω_hat y d 0 t) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt Y₀ (-lam₃ • Y₀ t + lam₃ • Matrix.mulVec (Φ₀ t)ᵀ
        (Matrix.mulVec (Q 0) (filteredStateOutput lam₂ y z_x z_f t))) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt Ω₀ (-lam₃ • Ω₀ t + lam₃ • ((Φ₀ t)ᵀ * Φ₀ t)) (Ici d) t) ∧
      (∀ t ∈ Ici d, HasDerivWithinAt a_hat
        (-γ₂ • dremDelta Ω₀ t • (dremDelta Ω₀ t • a_hat t - dremZ Ω₀ Y₀ t)) (Ici d) t) ∧
      ¬ Tendsto a_hat atTop (𝓝 a₀) := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.sin t
  let a₀ : Fin 2 → ℝ := ![1, 0]
  let u : ℝ → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun xv _ ↦ (-2 : ℝ) • xv
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ (-2 : ℝ) • 1
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (-2 * t - Real.cos t)
  let y : ℝ → Fin 1 → ℝ := fun t ↦ x (t - 2)
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω_hat : ℝ → ℝ := fun _ ↦ 1
  let z_x := lowPassFilterCurve 1 y 2 (y 2)
  let z_f := lowPassFilterCurve 1 (delayedNonlin f x u 2) 2 0
  let Φ₀ := lowPassFilterCurve 1 (delayedRegSource Q 1 ω_hat y 2 0) 2 0
  let Ω₀ := lowPassFilterCurve 1 (fun t ↦ (Φ₀ t)ᵀ * Φ₀ t) 2 0
  let Y₀ : ℝ → Fin 2 → ℝ := fun t ↦ Matrix.mulVec (Ω₀ t) a₀
  let e_hat : ℝ → Fin 2 → ℝ :=
    dampedLinearSol (fun τ ↦ (dremDelta Ω₀ τ) ^ 2) (fun _ ↦ (0 : Fin 2 → ℝ)) 2 a₀
  let a_hat : ℝ → Fin 2 → ℝ := fun t ↦ a₀ - e_hat t
  have hsol : IsDelayedPlantSolOn 1 f u Q θ C 2 x y (Ici 0) := by
    refine ⟨fun t _ ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_, fun _ _ ↦ by simp [C, y]⟩
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hi : HasDerivAt (fun s : ℝ ↦ -2 * s - Real.cos s) (-2 + Real.sin t) t := by
      convert hlin.sub (Real.hasDerivAt_cos t) using 1; ring
    have hs : (f (x t) (u t) + ∑ i : Fin 1, θ i t • Matrix.mulVec (Q i) (x t)) j =
        Real.exp (-2 * t - Real.cos t) * (-2 + Real.sin t) := by
      fin_cases j; simp [f, θ, Q, x]; ring
    rw [hs]; exact hi.exp.hasDerivWithinAt
  have hQ : IsOrthogonalScaledProjFamily 1 Q :=
    ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ by simp [Q], fun _ ↦ by simp [Q]⟩
  have hy_cont : ContinuousOn y (Ici (2 : ℝ)) :=
    continuousOn_pi.mpr fun _ ↦ by dsimp [y, x]; fun_prop
  have hfd_eq : delayedNonlin f x u 2 = fun t ↦ (-2 : ℝ) • y t := by
    funext t; simp [delayedNonlin_apply, f, y]
  have hfd_cont : ContinuousOn (delayedNonlin f x u 2) (Ici (2 : ℝ)) := by
    rw [hfd_eq]; exact (continuousOn_const (c := (-2 : ℝ))).smul hy_cont
  have hsrc_cont : ContinuousOn (delayedRegSource Q 1 ω_hat y 2 0) (Ici (2 : ℝ)) := by
    refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    fin_cases r; fin_cases c
    · simp only [delayedRegSource_apply, ω_hat, Q, Matrix.one_mulVec, Int.cast_one, one_mul]
      exact (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        ((continuousOn_pi.mp hy_cont) 0)
    · simp only [delayedRegSource_apply, ω_hat, Q, Matrix.one_mulVec, Int.cast_one, one_mul]
      exact (Real.continuous_cos.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        ((continuousOn_pi.mp hy_cont) 0)
  have hzx : ∀ t ∈ Ici (2 : ℝ),
      HasDerivWithinAt z_x (-(1 : ℝ) • z_x t + (1 : ℝ) • y t) (Ici 2) t :=
    fun _ ht ↦ hasDerivWithinAt_lowPassFilterCurve 1 hy_cont (y 2) ht
  have hzf : ∀ t ∈ Ici (2 : ℝ), HasDerivWithinAt z_f
      (-(1 : ℝ) • z_f t + (1 : ℝ) • delayedNonlin f x u 2 t) (Ici 2) t :=
    fun _ ht ↦ hasDerivWithinAt_lowPassFilterCurve 1 hfd_cont 0 ht
  have hΦ : ∀ t ∈ Ici (2 : ℝ), HasDerivWithinAt Φ₀
      (-(1 : ℝ) • Φ₀ t + (1 : ℝ) • delayedRegSource Q 1 ω_hat y 2 0 t) (Ici 2) t :=
    fun _ ht ↦ hasDerivWithinAt_lowPassFilterCurve 1 hsrc_cont 0 ht
  have hΦ_cont : ContinuousOn Φ₀ (Ici (2 : ℝ)) := fun t ht ↦ (hΦ t ht).continuousWithinAt
  have hΩ_src_cont : ContinuousOn (fun t ↦ (Φ₀ t)ᵀ * Φ₀ t) (Ici (2 : ℝ)) :=
    continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuousOn_finsetSum Finset.univ fun q _ ↦
        (continuousOn_matrix_entry hΦ_cont q r).mul (continuousOn_matrix_entry hΦ_cont q c)
  have hΩ : ∀ t ∈ Ici (2 : ℝ),
      HasDerivWithinAt Ω₀ (-(1 : ℝ) • Ω₀ t + (1 : ℝ) • ((Φ₀ t)ᵀ * Φ₀ t)) (Ici 2) t :=
    fun _ ht ↦ hasDerivWithinAt_lowPassFilterCurve 1 hΩ_src_cont 0 ht
  have hΩ_cont : ContinuousOn Ω₀ (Ici (2 : ℝ)) := fun t ht ↦ (hΩ t ht).continuousWithinAt
  have hΔ_cont : ContinuousOn (dremDelta Ω₀) (Ici (2 : ℝ)) := by
    refine (((continuousOn_matrix_entry hΩ_cont 0 0).mul
        (continuousOn_matrix_entry hΩ_cont 1 1)).sub
      ((continuousOn_matrix_entry hΩ_cont 0 1).mul
        (continuousOn_matrix_entry hΩ_cont 1 0))).congr
      fun t _ ↦ by simp [dremDelta_apply, Matrix.det_fin_two]
  have hy_decay : ∀ s ≥ (2 : ℝ), ‖y s‖ ≤ Real.exp 1 * Real.exp (-2 * (s - 2)) := fun s _ ↦ by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [Real.neg_one_le_cos (s - 2)])
  have hΦ_decay : ∀ t ≥ (2 : ℝ), ‖Φ₀ t‖ ≤ Real.exp 1 * Real.exp (-(t - 2)) := fun t ht ↦
    norm_le_exp_of_lpf_zero (Real.exp_pos 1).le hsrc_cont (fun s hs ↦ by
      rw [Matrix.norm_le_iff (by positivity)]
      intro r c; fin_cases r
      rw [Real.norm_eq_abs, delayedRegSource_apply, abs_mul, abs_mul]
      have hb : |harmonicBasisFn ω_hat 2 s c| ≤ 1 := by
        fin_cases c
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
      have hy0 : |y s 0| ≤ Real.exp 1 * Real.exp (-2 * (s - 2)) := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (y s) 0).trans (hy_decay s hs)
      simpa [Q, Matrix.one_mulVec] using mul_le_mul hb hy0 (abs_nonneg _) zero_le_one) ht
  have hΩ_decay : ∀ t ≥ (2 : ℝ), ‖Ω₀ t‖ ≤ Real.exp 2 * Real.exp (-(t - 2)) := fun t ht ↦
    norm_le_exp_of_lpf_zero (Real.exp_pos 2).le hΩ_src_cont (fun s hs ↦ by
      have h1 := norm_transpose_mul_self_le_local (Φ₀ s)
      have h2 := hΦ_decay s hs
      calc ‖(Φ₀ s)ᵀ * Φ₀ s‖ ≤ ‖Φ₀ s‖ ^ 2 := by simpa using h1
        _ ≤ (Real.exp 1 * Real.exp (-(s - 2))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = Real.exp 2 * Real.exp (-2 * (s - 2)) := by
            rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1 <;> congr 1 <;> ring) ht
  have hY : ∀ t ∈ Ici (2 : ℝ), HasDerivWithinAt Y₀ (-(1 : ℝ) • Y₀ t + (1 : ℝ) • Matrix.mulVec
      (Φ₀ t)ᵀ (Matrix.mulVec (Q 0) (filteredStateOutput 1 y z_x z_f t))) (Ici 2) t :=
    fun t ht ↦ by
      have heq := eq_filteredRegressor_exact_freq (lam₂ := 1) (ω := ω) hsol (fun _ ↦ rfl) hQ 0 a₀
        (fun s ↦ by simp [θ, ω, a₀]) hzx hzf hΦ ht
      have hinit : Matrix.mulVec (Q 0) (filteredStateOutput 1 y z_x z_f 2) -
          Matrix.mulVec (Φ₀ 2) a₀ = 0 := by
        simp [filteredStateOutput_apply, z_x, z_f, Φ₀]
      rw [hinit, smul_zero, sub_eq_zero] at heq
      refine (hasDerivWithinAt_mulVec_const_right a₀ (hΩ t ht)).congr_deriv ?_
      rw [heq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  refine ⟨f, u, Q, θ, C, 2, 1, 1, 1, Real.exp 1, x, y, z_x, z_f, ω, 1, a₀, A, B, ω_hat, Φ₀, Y₀,
    a_hat, Ω₀, by norm_num, by norm_num, by norm_num, by norm_num, (Real.exp_pos 1).le, hsol, ?_,
    fun _ ↦ rfl, hQ, fun i _ _ ↦ by fin_cases i; simp [Q, y, x, Matrix.one_mulVec, dotProduct,
      Real.exp_pos], fun _ _ ↦ by ext j; fin_cases j; simp [f, A, B, Matrix.mulVec, dotProduct],
    fun s ↦ by simp [θ, ω, a₀], by norm_num [a₀], fun t ht ↦ (hy_decay t ht).trans
      (mul_le_of_le_one_right (Real.exp_pos 1).le (Real.exp_le_one_iff.mpr (by linarith))),
    fun _ ↦ rfl, hzx, hzf, hΦ, hY, hΩ, ?_, ?_⟩
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; exact ⟨by norm_num, 1, 0, fun _ ↦ by simp [θ, ω]⟩
  · intro t ht
    have he : HasDerivWithinAt e_hat (-((dremDelta Ω₀ t) ^ 2) • e_hat t + 0) (Ici 2) t :=
      hasDerivWithinAt_dampedLinearSol (hΔ_cont.pow 2) continuousOn_const a₀ ht
    refine ((hasDerivWithinAt_const t (Ici (2 : ℝ)) a₀).fun_sub he).congr_deriv ?_
    have hZ : dremZ Ω₀ Y₀ t = dremDelta Ω₀ t • a₀ := by
      simp [dremZ_apply, dremDelta_apply, Y₀, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hZ]; dsimp [a_hat]; module
  · intro hlim
    have hnorm : Tendsto (fun t ↦ ‖a_hat t - a₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hlim
    have hge : ∀ t ≥ (2 : ℝ), Real.exp (-Real.exp 8) ≤ ‖a_hat t - a₀‖ := fun t ht ↦ by
      have hint_ub : ∫ τ in (2 : ℝ)..t, (dremDelta Ω₀ τ) ^ 2 ≤ Real.exp 8 := by
        have h1 : ∫ τ in (2 : ℝ)..t, (dremDelta Ω₀ τ) ^ 2 ≤
            ∫ τ in (2 : ℝ)..t, 4 * Real.exp 8 * Real.exp (-4 * (τ - 2)) := by
          refine intervalIntegral.integral_mono_on ht
            ((hΔ_cont.pow 2).mono Icc_subset_Ici_self |>.intervalIntegrable_of_Icc ht)
            (Continuous.intervalIntegrable (by fun_prop) 2 t)
            fun τ hτ ↦ ?_
          have hΔb : |dremDelta Ω₀ τ| ≤ 2 * Real.exp 4 * Real.exp (-2 * (τ - 2)) := by
            rw [dremDelta_apply]
            calc |(Ω₀ τ).det| ≤ 2 * ‖Ω₀ τ‖ ^ 2 := abs_det_fin_two_le_local (Ω₀ τ)
              _ ≤ 2 * (Real.exp 2 * Real.exp (-(τ - 2))) ^ 2 := by gcongr; exact hΩ_decay τ hτ.1
              _ = 2 * Real.exp 4 * Real.exp (-2 * (τ - 2)) := by
                  rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
          calc (dremDelta Ω₀ τ) ^ 2 = |dremDelta Ω₀ τ| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * Real.exp 4 * Real.exp (-2 * (τ - 2))) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hΔb 2
            _ = 4 * Real.exp 8 * Real.exp (-4 * (τ - 2)) := by
                rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf
        have hftc : ∫ τ in (2 : ℝ)..t, 4 * Real.exp 8 * Real.exp (-4 * (τ - 2)) =
            Real.exp 8 * (1 - Real.exp (-4 * (t - 2))) := by
          have hd' : ∀ s ∈ uIcc (2 : ℝ) t,
              HasDerivAt (fun u : ℝ ↦ -Real.exp 8 * Real.exp (-4 * (u - 2)))
                (4 * Real.exp 8 * Real.exp (-4 * (s - 2))) s := fun s _ ↦ by
            have hl : HasDerivAt (fun u : ℝ ↦ -4 * (u - 2)) (-4) s := by
              simpa using ((hasDerivAt_id s).sub_const 2).const_mul (-4 : ℝ)
            convert (hl.exp.const_mul (-Real.exp 8)) using 1; ring
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
            (Continuous.intervalIntegrable (by fun_prop) 2 t)
          rw [hsub]; simp only [sub_self, mul_zero, Real.exp_zero]; ring
        exact h1.trans (hftc.le.trans (mul_le_of_le_one_right (Real.exp_pos 8).le
          (sub_le_self _ (Real.exp_pos _).le)))
      have hdiff : a_hat t - a₀ = -Real.exp (-∫ τ in (2 : ℝ)..t, (dremDelta Ω₀ τ) ^ 2) • a₀ := by
        simp [a_hat, e_hat, dampedLinearSol_apply]
      have ha0_norm : ‖a₀‖ = 1 := by
        apply le_antisymm
        · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro c; fin_cases c <;> simp [a₀]
        · simpa [a₀] using norm_le_pi_norm a₀ 0
      rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, ha0_norm, mul_one]
      exact Real.exp_le_exp.mpr (neg_le_neg hint_ub)
    have hle : Real.exp (-Real.exp 8) ≤ 0 :=
      ge_of_tendsto hnorm ((eventually_ge_atTop (2 : ℝ)).mono fun t ht ↦ hge t ht)
    linarith [Real.exp_pos (-Real.exp 8)]

end
end Papers.arxiv_2211_08827
