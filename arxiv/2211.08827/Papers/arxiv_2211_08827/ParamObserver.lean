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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2211_08827.DampingODE
public import Papers.arxiv_2211_08827.FreqEstimator
public import Papers.arxiv_2211_08827.Plant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time-Varying Parameter Observer via Filtered Regression and DREM (Section 3.3)

Formalization of the time-varying parameter observer for $a_i$, $\eta_i$, and $\theta_i$ in
Kozachek, Bobtsov, and Nikolaev (`arXiv:2211.08827`, Section 3.3):

1. **Filtered vector regression and $Q_i$-projection decoupling**:
   causal realization of $\mathcal{Y} = \frac{\lambda_2 p}{p+\lambda_2} x_d -
   \frac{\lambda_2}{p+\lambda_2} f_d$ via first-order vector low-pass filters (`z_x, z_f`), and
   exact decoupling of the $i$-th subsystem via left multiplication by $Q_i$ under Assumption 2
   ($Q_i Q_j = 0$ for $j \neq i$, $Q_i^2 = k Q_i$), yielding an $n \times 2$ filtered regressor
   $\Phi_i$ even for general non-diagonal $Q_i$.
2. **DREM parameter estimator**:
   filtered extension $Y_i, \Omega_i$ with decay rate $\lambda_3 > 0$, mixing
   $\mathcal{Z}_i = \mathrm{adj}(\Omega_i) Y_i$, $\Delta_i = \det(\Omega_i)$, and scalar-gain
   gradient descent $\dot{\hat{\mathcal{A}}}_i = -\gamma_2 \Delta_i (\Delta_i \hat{\mathcal{A}}_i
   - \mathcal{Z}_i)$.
3. **Exponential convergence with estimated frequencies $\hat{\omega}_i(t)$**:
   under boundedness of $y$ on `Set.Ici d`, persistent excitation of $\Delta_i^2$, and
   exponentially convergent frequency estimates (plugged in from `FreqEstimator`),
   $\hat{a}_i(t) \to a_i$, $\hat{\eta}_i(t) \to \eta_i(t)$, and $\hat{\theta}_i(t) \to \theta_i(t)$
   exponentially.
4. **Source discrepancy counterexamples and repairs**:
   - Lines 391 and 411–416 (omitted $\frac{\lambda_2}{p+\lambda_2}$ filter on $\chi_{i1}\psi_i$,
     $\chi_{i2}\psi_i$);
   - Lines 419–432 (coordinate decoupling failure for non-diagonal $Q_i$ satisfying Assumption 2);
   - Line 437 ($\lambda$ vs $\lambda_3$);
   - Line 456 (non-causal $\hat{\theta}_i(t) = \hat{\eta}_i(t + d)$ when $\hat{a}_i$ varies in
     time).

## Main declarations

- `Papers.arxiv_2211_08827.harmonicBasisFn`, `Papers.arxiv_2211_08827.filteredStateOutput`,
  `Papers.arxiv_2211_08827.delayedRegSource`, `Papers.arxiv_2211_08827.dremZ`,
  `Papers.arxiv_2211_08827.dremDelta`, `Papers.arxiv_2211_08827.etaEst`,
  `Papers.arxiv_2211_08827.thetaEst`.
- `Papers.arxiv_2211_08827.hasDerivWithinAt_filteredStateOutput`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_proj_filteredStateOutput`,
  `Papers.arxiv_2211_08827.eq_filteredRegressor_exact_freq`.
- `Papers.arxiv_2211_08827.drem_paramObserver_exp_convergence`,
  `Papers.arxiv_2211_08827.freqAndParamObserver_exp_convergence`.
- Errata counterexamples:
  `Papers.arxiv_2211_08827.exists_counterexample_unfiltered_lin_reg`,
  `Papers.arxiv_2211_08827.exists_counterexample_non_diagonal_Q_lin_reg`,
  `Papers.arxiv_2211_08827.exists_counterexample_noncausal_thetaEst`.

## Source correspondence

`ifacconf.tex`, Section 3.3 (lines 350–458):
- Equations (37), (38), (39), filtered vector $\mathcal{Y}$:
  `Papers.arxiv_2211_08827.harmonicBasisFn`, `Papers.arxiv_2211_08827.filteredStateOutput`,
  `Papers.arxiv_2211_08827.hasDerivWithinAt_filteredStateOutput`.
- Decoupling via Assumption 2 and DREM (`\mathcal{Z}_i, \Delta_i`, lines 419–445):
  `Papers.arxiv_2211_08827.hasDerivWithinAt_proj_filteredStateOutput`,
  `Papers.arxiv_2211_08827.delayedRegSource`, `Papers.arxiv_2211_08827.dremZ`,
  `Papers.arxiv_2211_08827.dremDelta`,
  `Papers.arxiv_2211_08827.drem_paramObserver_exp_convergence`.
- Parameter reconstruction $\hat{\eta}_i, \hat{\theta}_i$ (lines 450–457):
  `Papers.arxiv_2211_08827.etaEst`, `Papers.arxiv_2211_08827.thetaEst`,
  `Papers.arxiv_2211_08827.freqAndParamObserver_exp_convergence`.

## Formalization Notes

- In `ifacconf.tex` lines 391 and (42) (lines 411–416), the filter
  $\frac{\lambda_2}{p+\lambda_2}$ is omitted on $\chi_{i1}\psi_i$ and $\chi_{i2}\psi_i$
  (counterexample in `Papers.arxiv_2211_08827.exists_counterexample_unfiltered_lin_reg`).
- In `ifacconf.tex` lines 419–432, Assumption 2 is claimed to reduce each coordinate equation to
  $\mathcal{Y}_i = \mathcal{A}_i^\top [\chi_{i1}\psi_{i1}, \chi_{i2}\psi_{i2}]^\top$, which is
  false for non-diagonal $Q_i$ satisfying Assumption 2 and mismatches the $2 \times 2$ DREM matrix
  dimensions in line 437 (counterexample and $Q_i$-projected repair in
  `Papers.arxiv_2211_08827.exists_counterexample_non_diagonal_Q_lin_reg` and
  `Papers.arxiv_2211_08827.hasDerivWithinAt_proj_filteredStateOutput`).
- In `ifacconf.tex` line 437, $\dot{\Omega}_i$ writes $\lambda$ instead of $\lambda_3$.
- In `ifacconf.tex` line 456, $\hat{\theta}_i(t) = \hat{\eta}_i(t + d)$ is non-causal whenever
  $\hat{a}_i$ is time-varying (counterexample in
  `Papers.arxiv_2211_08827.exists_counterexample_noncausal_thetaEst`).
-/

public section

namespace Papers.arxiv_2211_08827

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

/-! ### 1. Filtered Vector Regression and `Q_i`-Projection Decoupling -/

section FilteredRegression

/-- Harmonic basis vector `\chi_i(t) = [\sin(\omega_i(t)(t - d)), \cos(\omega_i(t)(t - d))]^T`,
parameterized by a possibly time-varying frequency estimate `\omega_fn`. -/
@[expose] def harmonicBasisFn (ω_fn : ℝ → ℝ) (d t : ℝ) : Fin 2 → ℝ :=
  fun c ↦ if c = 0 then Real.sin (ω_fn t * (t - d)) else Real.cos (ω_fn t * (t - d))

@[simp, grind =]
theorem harmonicBasisFn_apply_zero (ω_fn : ℝ → ℝ) (d t : ℝ) :
    harmonicBasisFn ω_fn d t 0 = Real.sin (ω_fn t * (t - d)) := rfl

@[simp, grind =]
theorem harmonicBasisFn_apply_one (ω_fn : ℝ → ℝ) (d t : ℝ) :
    harmonicBasisFn ω_fn d t 1 = Real.cos (ω_fn t * (t - d)) := rfl

/-- Filtered output vector `\mathcal{Y}(t) = \lambda_2 (x_d(t) - z_x(t)) - z_f(t)`, realizing
`\frac{\lambda_2 p}{p+\lambda_2} x_d - \frac{\lambda_2}{p+\lambda_2} f_d` causally from `x_d`,
`z_x`, and `z_f`. -/
@[expose] def filteredStateOutput {n : ℕ} (lam₂ : ℝ) (x_d z_x z_f : ℝ → Fin n → ℝ)
    (t : ℝ) : Fin n → ℝ :=
  lam₂ • (x_d t - z_x t) - z_f t

@[simp, grind =]
theorem filteredStateOutput_apply {n : ℕ} (lam₂ : ℝ) (x_d z_x z_f : ℝ → Fin n → ℝ) (t : ℝ) :
    filteredStateOutput lam₂ x_d z_x z_f t = lam₂ • (x_d t - z_x t) - z_f t := rfl

/-- Unfiltered matrix source for the `i`-th `Q_i`-decoupled subsystem: column `0` is
`k * \sin(\omega_i(t)(t - d)) * (Q_i y(t))` and column `1` is
`k * \cos(\omega_i(t)(t - d)) * (Q_i y(t))`. -/
@[expose] def delayedRegSource {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : ℤ)
    (ω_fn : ℝ → ℝ) (y : ℝ → Fin n → ℝ) (d : ℝ) (i : Fin n) (t : ℝ) : Matrix (Fin n) (Fin 2) ℝ :=
  Matrix.of fun r c ↦ (k : ℝ) * harmonicBasisFn ω_fn d t c * Matrix.mulVec (Q i) (y t) r

@[simp, grind =]
theorem delayedRegSource_apply {n : ℕ} (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : ℤ)
    (ω_fn : ℝ → ℝ) (y : ℝ → Fin n → ℝ) (d : ℝ) (i : Fin n) (t : ℝ) (r : Fin n) (c : Fin 2) :
    delayedRegSource Q k ω_fn y d i t r c =
      (k : ℝ) * harmonicBasisFn ω_fn d t c * Matrix.mulVec (Q i) (y t) r := rfl

/-- DREM mixed target vector `\mathcal{Z}_i(t) = \mathrm{adj}(\Omega_i(t)) Y_i(t)`. -/
@[expose] def dremZ (Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Y : ℝ → Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  Matrix.mulVec (Ω t).adjugate (Y t)

@[simp, grind =]
theorem dremZ_apply (Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (Y : ℝ → Fin 2 → ℝ) (t : ℝ) :
    dremZ Ω Y t = Matrix.mulVec (Ω t).adjugate (Y t) := rfl

/-- DREM scalar determinant regressor `\Delta_i(t) = \det(\Omega_i(t))`. -/
@[expose] def dremDelta (Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : ℝ :=
  (Ω t).det

@[simp, grind =]
theorem dremDelta_apply (Ω : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    dremDelta Ω t = (Ω t).det := rfl

/-- Causal delayed-parameter estimate
`\hat{\eta}_i(t) = \hat{a}_{i1}(t)\sin(\hat{\omega}_i(t)(t - d)) +`
`\hat{a}_{i2}(t)\cos(\hat{\omega}_i(t)(t - d))`. -/
@[expose] def etaEst (a_hat : ℝ → Fin 2 → ℝ) (ω_hat : ℝ → ℝ) (d t : ℝ) : ℝ :=
  a_hat t 0 * Real.sin (ω_hat t * (t - d)) + a_hat t 1 * Real.cos (ω_hat t * (t - d))

@[simp, grind =]
theorem etaEst_apply (a_hat : ℝ → Fin 2 → ℝ) (ω_hat : ℝ → ℝ) (d t : ℝ) :
    etaEst a_hat ω_hat d t =
      a_hat t 0 * Real.sin (ω_hat t * (t - d)) + a_hat t 1 * Real.cos (ω_hat t * (t - d)) := rfl

/-- Causal current-time parameter estimate
`\hat{\theta}_i(t) = \hat{a}_{i1}(t)\sin(\hat{\omega}_i(t) t) +`
`\hat{a}_{i2}(t)\cos(\hat{\omega}_i(t) t)`. -/
@[expose] def thetaEst (a_hat : ℝ → Fin 2 → ℝ) (ω_hat : ℝ → ℝ) (t : ℝ) : ℝ :=
  a_hat t 0 * Real.sin (ω_hat t * t) + a_hat t 1 * Real.cos (ω_hat t * t)

@[simp, grind =]
theorem thetaEst_apply (a_hat : ℝ → Fin 2 → ℝ) (ω_hat : ℝ → ℝ) (t : ℝ) :
    thetaEst a_hat ω_hat t =
      a_hat t 0 * Real.sin (ω_hat t * t) + a_hat t 1 * Real.cos (ω_hat t * t) := rfl

/-- Differential equation satisfied by `\mathcal{Y}(t) = \lambda_2 (x_d(t) - z_x(t)) - z_f(t)`:
`\dot{\mathcal{Y}} = -\lambda_2 \mathcal{Y} + \lambda_2 \sum_{j=1}^n \eta_j Q_j x_d`. -/
theorem hasDerivWithinAt_filteredStateOutput {n : ℕ} {lam₂ d : ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {η : Fin n → ℝ → ℝ}
    {x_d f_d z_x z_f : ℝ → Fin n → ℝ} {t : ℝ}
    (hxd : HasDerivWithinAt x_d
      (f_d t + ∑ j : Fin n, η j t • Matrix.mulVec (Q j) (x_d t)) (Ici d) t)
    (hzx : HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • x_d t) (Ici d) t)
    (hzf : HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • f_d t) (Ici d) t) :
    HasDerivWithinAt (filteredStateOutput lam₂ x_d z_x z_f)
      (-lam₂ • filteredStateOutput lam₂ x_d z_x z_f t +
        lam₂ • ∑ j : Fin n, η j t • Matrix.mulVec (Q j) (x_d t))
      (Ici d) t := by
  have hd := ((hxd.sub hzx).const_smul lam₂).sub hzf
  refine hd.congr_deriv ?_
  simp only [filteredStateOutput_apply]
  module

private lemma hasDerivWithinAt_matrix_mulVec_const {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun τ ↦ Matrix.mulVec M (v τ)) (Matrix.mulVec M v') s t := by
  have hvc := hasDerivWithinAt_pi.mp hv
  refine hasDerivWithinAt_pi.mpr fun r ↦ ?_
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ c : Fin n, M r c * v τ c)
      (∑ c : Fin n, M r c * v' c) s t :=
    HasDerivWithinAt.fun_sum fun c _ ↦ (hvc c).const_mul (M r c)
  simpa only [Matrix.mulVec, dotProduct] using hsum

/-- Exact decoupling via Assumption 2 (`IsOrthogonalScaledProjFamily k Q`): left-multiplying
`\mathcal{Y}` by `Q_i` eliminates all `j ≠ i` terms and yields
`\frac{d}{dt}(Q_i \mathcal{Y}) = -\lambda_2 Q_i \mathcal{Y} + \lambda_2 (k \eta_i Q_i x_d)`. -/
theorem hasDerivWithinAt_proj_filteredStateOutput {n : ℕ} {lam₂ d : ℝ} {k : ℤ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} (hQ : IsOrthogonalScaledProjFamily k Q)
    {η : Fin n → ℝ → ℝ} {x_d f_d z_x z_f : ℝ → Fin n → ℝ} (i : Fin n) {t : ℝ}
    (hxd : HasDerivWithinAt x_d
      (f_d t + ∑ j : Fin n, η j t • Matrix.mulVec (Q j) (x_d t)) (Ici d) t)
    (hzx : HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • x_d t) (Ici d) t)
    (hzf : HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • f_d t) (Ici d) t) :
    HasDerivWithinAt (fun τ ↦ Matrix.mulVec (Q i) (filteredStateOutput lam₂ x_d z_x z_f τ))
      (-lam₂ • Matrix.mulVec (Q i) (filteredStateOutput lam₂ x_d z_x z_f t) +
        lam₂ • (((k : ℝ) * η i t) • Matrix.mulVec (Q i) (x_d t)))
      (Ici d) t := by
  rw [isOrthogonalScaledProjFamily_iff] at hQ
  have hY := hasDerivWithinAt_filteredStateOutput hxd hzx hzf
  have hQY := hasDerivWithinAt_matrix_mulVec_const (Q i) hY
  refine hQY.congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum]
  have hterm : ∀ j : Fin n,
      Matrix.mulVec (Q i) (η j t • Matrix.mulVec (Q j) (x_d t)) =
        if j = i then ((k : ℝ) * η i t) • Matrix.mulVec (Q i) (x_d t) else 0 := fun j ↦ by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    split_ifs with hij
    · rw [hij, hQ.2.2 i, Matrix.smul_mulVec, smul_smul, mul_comm (η i t) (k : ℝ)]
    · rw [hQ.1 i j (Ne.symm hij), Matrix.zero_mulVec, smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma hasDerivWithinAt_matrix_mulVec_const_right {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {M' : Matrix (Fin m) (Fin n) ℝ}
    (v : Fin n → ℝ) {s : Set ℝ} {t : ℝ} (hM : HasDerivWithinAt M M' s t) :
    HasDerivWithinAt (fun τ ↦ Matrix.mulVec (M τ) v) (Matrix.mulVec M' v) s t := by
  have hMc : ∀ r c, HasDerivWithinAt (fun τ ↦ M τ r c) (M' r c) s t := fun r c ↦
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hM r) c)
  refine hasDerivWithinAt_pi.mpr fun r ↦ ?_
  have hsum : HasDerivWithinAt (fun τ ↦ ∑ c : Fin n, M τ r c * v c)
      (∑ c : Fin n, M' r c * v c) s t :=
    HasDerivWithinAt.fun_sum fun c _ ↦ (hMc r c).mul_const (v c)
  simpa only [Matrix.mulVec, dotProduct] using hsum

/-- Exact exponential identity for the `Q_i`-decoupled filtered regression when the exact frequency
`\omega_i` is used: `Q_i \mathcal{Y}(t) - \Phi_i(t) a_i` decays as `exp (-\lambda_2 (t - d))`. -/
theorem eq_filteredRegressor_exact_freq {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₂ : ℝ} {x y z_x z_f : ℝ → Fin n → ℝ}
    {k : ℤ} {ω : Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (i : Fin n) (a_i : Fin 2 → ℝ)
    (ha_rep : ∀ t : ℝ, θ i t = a_i 0 * Real.sin (ω i * t) + a_i 1 * Real.cos (ω i * t))
    (hzx : ∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t)
    (hzf : ∀ t ∈ Ici d,
      HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t) (Ici d) t)
    {Φ_i : ℝ → Matrix (Fin n) (Fin 2) ℝ}
    (hΦ : ∀ t ∈ Ici d,
      HasDerivWithinAt Φ_i
        (-lam₂ • Φ_i t + lam₂ • delayedRegSource Q k (fun _ ↦ ω i) y d i t) (Ici d) t)
    {t : ℝ} (ht : t ∈ Ici d) :
    Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t) - Matrix.mulVec (Φ_i t) a_i =
      Real.exp (-lam₂ * (t - d)) •
        (Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f d) -
          Matrix.mulVec (Φ_i d) a_i) := by
  let err : ℝ → Fin n → ℝ :=
    fun τ ↦ Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f τ) - Matrix.mulVec (Φ_i τ) a_i
  have herr_deriv : ∀ τ ∈ Ici d, HasDerivWithinAt err (-lam₂ • err τ) (Ici d) τ := by
    intro τ hτ
    have hxd_raw := hsol.hasDerivWithinAt_delayedState hτ
    have hy_eq : ∀ s ∈ Ici d, delayedState x d s = y s :=
      fun s hs ↦ delayedState_eq_output hsol hC hs
    have hxd : HasDerivWithinAt y
        (delayedNonlin f x u d τ +
          ∑ j : Fin n, delayedParam θ d j τ • Matrix.mulVec (Q j) (y τ))
        (Ici d) τ := by
      have h1 := hxd_raw.congr (fun s hs ↦ (hy_eq s hs).symm) (hy_eq τ hτ).symm
      simpa only [hy_eq τ hτ] using h1
    have hQY := hasDerivWithinAt_proj_filteredStateOutput hQ i hxd (hzx τ hτ) (hzf τ hτ)
    have hΦa := hasDerivWithinAt_matrix_mulVec_const_right a_i (hΦ τ hτ)
    have hmul_src : Matrix.mulVec (delayedRegSource Q k (fun _ ↦ ω i) y d i τ) a_i =
        ((k : ℝ) * delayedParam θ d i τ) • Matrix.mulVec (Q i) (y τ) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, delayedRegSource_apply, Fin.sum_univ_two,
        harmonicBasisFn_apply_zero, harmonicBasisFn_apply_one, Pi.smul_apply, smul_eq_mul,
        delayedParam_apply, ha_rep (τ - d)]
      ring
    refine (hQY.sub hΦa).congr_deriv ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hmul_src]
    dsimp [err]
    module
  have hsol_exp := eq_exp_neg_integral_smul_of_damped_hom (c := fun _ ↦ lam₂) continuousOn_const
    (fun s hs ↦ by simpa [neg_smul] using herr_deriv s hs) ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - d), neg_mul] using
    hsol_exp

end FilteredRegression

/-! ### 2. DREM Parameter Convergence with Estimated Frequencies -/

section DREMConvergence

private lemma norm_mulVec_le_card {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖Matrix.mulVec M v‖ ≤ (n : ℝ) * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro r
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc
    |∑ c : Fin n, M r c * v c| ≤ ∑ c : Fin n, |M r c * v c| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : Fin n, |M r c| * |v c| := by simp_rw [abs_mul]
    _ ≤ ∑ _c : Fin n, ‖M‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M (i := r) (j := c)
        · simpa only [Real.norm_eq_abs] using norm_le_pi_norm v c
    _ = (n : ℝ) * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma norm_transpose_mul_self_le {n : ℕ} (M : Matrix (Fin n) (Fin 2) ℝ) :
    ‖Mᵀ * M‖ ≤ (n : ℝ) * ‖M‖ ^ 2 := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  calc
    |∑ r : Fin n, Mᵀ i r * M r j| ≤ ∑ r : Fin n, |M r i * M r j| := by
        simpa only [Matrix.transpose_apply] using Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin n, |M r i| * |M r j| := by simp_rw [abs_mul]
    _ ≤ ∑ _r : Fin n, ‖M‖ * ‖M‖ := by
        refine Finset.sum_le_sum fun r _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
        · simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M (i := r) (j := i)
        · simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M (i := r) (j := j)
    _ = (n : ℝ) * ‖M‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, sq]

private lemma norm_adjugate_fin_two_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M.adjugate‖ ≤ ‖M‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg M)]
  intro r c
  rw [Real.norm_eq_abs, Matrix.adjugate_fin_two]
  fin_cases r <;> fin_cases c
  · change |M 1 1| ≤ ‖M‖; exact Matrix.norm_apply_le_norm M
  · change |-M 0 1| ≤ ‖M‖; rw [abs_neg]; exact Matrix.norm_apply_le_norm M
  · change |-M 1 0| ≤ ‖M‖; rw [abs_neg]; exact Matrix.norm_apply_le_norm M
  · change |M 0 0| ≤ ‖M‖; exact Matrix.norm_apply_le_norm M

private lemma abs_det_fin_two_le (M : Matrix (Fin 2) (Fin 2) ℝ) :
    |M.det| ≤ 2 * ‖M‖ ^ 2 := by
  rw [Matrix.det_fin_two]
  have h00 : |M 0 0| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h11 : |M 1 1| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h01 : |M 0 1| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  have h10 : |M 1 0| ≤ ‖M‖ := Matrix.norm_apply_le_norm M
  calc
    |M 0 0 * M 1 1 - M 0 1 * M 1 0|
        ≤ |M 0 0 * M 1 1| + |M 0 1 * M 1 0| := abs_sub _ _
    _ = |M 0 0| * |M 1 1| + |M 0 1| * |M 1 0| := by rw [abs_mul, abs_mul]
    _ ≤ ‖M‖ * ‖M‖ + ‖M‖ * ‖M‖ := add_le_add
        (mul_le_mul h00 h11 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul h01 h10 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖M‖ ^ 2 := by ring

private lemma norm_bounded_of_damped_filter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {lam t₀ B : ℝ} (hlam : 0 < lam) (hB : 0 ≤ B)
    {g z : ℝ → E} (hg : ContinuousOn g (Ici t₀)) (hg_bound : ∀ t ≥ t₀, ‖g t‖ ≤ B)
    (hz : ∀ t ∈ Ici t₀, HasDerivWithinAt z (-lam • z t + lam • g t) (Ici t₀) t) :
    ∀ t ≥ t₀, ‖z t‖ ≤ ‖z t₀‖ + B := by
  intro t ht
  have hnorm := norm_le_exp_neg_integral_add_integral (E := E) continuousOn_const
    (hg.const_smul lam)
    (fun s hs ↦ by simpa only [neg_smul, Pi.smul_apply] using hz s hs) ht
  have hexp_le : Real.exp (-∫ _ in t₀..t, lam) ≤ 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr ht) hlam.le))
  have hint_le : (∫ s in t₀..t, Real.exp (-∫ _ in s..t, lam) * ‖lam • g s‖) ≤ B := by
    have hcont : ContinuousOn (fun s ↦ Real.exp (-∫ _ in s..t, lam) * ‖lam • g s‖) (Icc t₀ t) := by
      have h1 : Continuous (fun s : ℝ ↦ Real.exp (-(lam * (t - s)))) := by fun_prop
      refine (h1.continuousOn.congr fun s _ ↦ ?_).mul
        (((hg.mono Icc_subset_Ici_self).const_smul lam).norm)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hexp_cont : Continuous fun s : ℝ ↦ (lam * B) * Real.exp (lam * (s - t)) := by fun_prop
    have hmono : (∫ s in t₀..t, Real.exp (-∫ _ in s..t, lam) * ‖lam • g s‖) ≤
        ∫ s in t₀..t, (lam * B) * Real.exp (lam * (s - t)) := by
      refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable_of_Icc ht)
        (hexp_cont.intervalIntegrable _ _) fun s hs ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, norm_smul, Real.norm_of_nonneg hlam.le]
      have hgs := hg_bound s hs.1
      have hexp_eq : Real.exp (-((t - s) * lam)) = Real.exp (lam * (s - t)) := by
        congr 1; ring
      rw [hexp_eq]
      calc
        Real.exp (lam * (s - t)) * (lam * ‖g s‖)
            ≤ Real.exp (lam * (s - t)) * (lam * B) := by gcongr
        _ = (lam * B) * Real.exp (lam * (s - t)) := mul_comm _ _
    have hint_eval : (∫ s in t₀..t, (lam * B) * Real.exp (lam * (s - t))) =
        B * (1 - Real.exp (-(lam * (t - t₀)))) := by
      have hderiv : ∀ s ∈ uIcc t₀ t,
          HasDerivAt (fun τ ↦ B * Real.exp (lam * (τ - t)))
            ((lam * B) * Real.exp (lam * (s - t))) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ lam * (τ - t)) lam s := by
          simpa using ((hasDerivAt_id s).sub_const t).const_mul lam
        refine (hlin.exp.const_mul B).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hexp_cont.intervalIntegrable _ _)]
      simp only [sub_self, mul_zero, Real.exp_zero]
      have : lam * (t₀ - t) = -(lam * (t - t₀)) := by ring
      rw [this]
      ring
    have hexp_nn : 0 ≤ Real.exp (-(lam * (t - t₀))) := (Real.exp_pos _).le
    have h1_le : 1 - Real.exp (-(lam * (t - t₀))) ≤ 1 := by linarith
    calc
      (∫ s in t₀..t, Real.exp (-∫ _ in s..t, lam) * ‖lam • g s‖)
          ≤ B * (1 - Real.exp (-(lam * (t - t₀)))) := hmono.trans_eq hint_eval
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left h1_le hB
      _ = B := mul_one B
  calc
    ‖z t‖ ≤ Real.exp (-∫ _ in t₀..t, lam) * ‖z t₀‖ +
        ∫ s in t₀..t, Real.exp (-∫ _ in s..t, lam) * ‖lam • g s‖ := hnorm
    _ ≤ 1 * ‖z t₀‖ + B := add_le_add (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) hint_le
    _ = ‖z t₀‖ + B := by rw [one_mul]

private lemma norm_exp_decay_lift {E : Type*} [NormedAddCommGroup E]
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
  · have hnorm := hB t ⟨ht, htt₁⟩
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

private lemma isPersistentlyExcitingOn_const {c t₀ : ℝ} (hc : 0 < c) :
    IsPersistentlyExcitingOn (fun _ ↦ c) t₀ 1 c :=
  ⟨one_pos, hc, continuousOn_const, fun _ _ ↦ hc.le, fun t _ ↦ by
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, one_mul, le_refl]⟩

private lemma continuousOn_matrix_Ici {m n : ℕ} {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) (r : Fin m) (c : Fin n) :
    ContinuousOn (fun t ↦ M t r c) s :=
  continuousOn_pi.mp (continuousOn_pi.mp hM r) c

private lemma continuousOn_fin_matrix_of {m n : ℕ} {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {s : Set ℝ}
    (hM : ∀ r c, ContinuousOn (fun t ↦ M t r c) s) :
    ContinuousOn M s :=
  continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ hM r c

private lemma continuousOn_delayedRegSource {n : ℕ}
    (Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (k : ℤ)
    {ω_hat : ℝ → ℝ} {y : ℝ → Fin n → ℝ} {d : ℝ} (i : Fin n)
    (hω : ContinuousOn ω_hat (Ici d)) (hy : ContinuousOn y (Ici d)) :
    ContinuousOn (delayedRegSource Q k ω_hat y d i) (Ici d) := by
  have hω_sub_cont : ContinuousOn (fun t ↦ ω_hat t * (t - d)) (Ici d) :=
    hω.mul (continuous_id.sub continuous_const).continuousOn
  have hQy_cont : ∀ r : Fin n, ContinuousOn (fun t ↦ Matrix.mulVec (Q i) (y t) r) (Ici d) :=
    fun r ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun q _ ↦
        continuousOn_const.mul ((continuousOn_pi.mp hy) q)
  refine continuousOn_fin_matrix_of fun r c ↦ ?_
  fin_cases c
  · have hc0 : ContinuousOn (fun t ↦ (k : ℝ) * Real.sin (ω_hat t * (t - d)) *
        Matrix.mulVec (Q i) (y t) r) (Ici d) :=
      ((Real.continuous_sin.comp_continuousOn hω_sub_cont).const_mul (k : ℝ)).mul (hQy_cont r)
    exact hc0.congr fun t _ ↦ by simp [delayedRegSource_apply, harmonicBasisFn_apply_zero]
  · have hc1 : ContinuousOn (fun t ↦ (k : ℝ) * Real.cos (ω_hat t * (t - d)) *
        Matrix.mulVec (Q i) (y t) r) (Ici d) :=
      ((Real.continuous_cos.comp_continuousOn hω_sub_cont).const_mul (k : ℝ)).mul (hQy_cont r)
    exact hc1.congr fun t _ ↦ by simp [delayedRegSource_apply, harmonicBasisFn_apply_one]

private lemma norm_thetaEst_sub_le {a_hat : ℝ → Fin 2 → ℝ} {ω_hat : ℝ → ℝ}
    {a_i : Fin 2 → ℝ} {ω_i d Ca ρa Ct ρt t : ℝ}
    (ha₀ : |a_hat t 0 - a_i 0| ≤ Ca * Real.exp (-ρa * (t - d)))
    (ha₁ : |a_hat t 1 - a_i 1| ≤ Ca * Real.exp (-ρa * (t - d)))
    (hsin : |Real.sin (ω_hat t * t) - Real.sin (ω_i * t)| ≤ Ct * Real.exp (-ρt * (t - d)))
    (hcos : |Real.cos (ω_hat t * t) - Real.cos (ω_i * t)| ≤ Ct * Real.exp (-ρt * (t - d)))
    (hd : d ≤ t) (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) :
    |thetaEst a_hat ω_hat t - (a_i 0 * Real.sin (ω_i * t) + a_i 1 * Real.cos (ω_i * t))| ≤
      (2 * Ca + (|a_i 0| + |a_i 1|) * Ct) * Real.exp (-min ρa ρt * (t - d)) := by
  have hexp_a : Real.exp (-ρa * (t - d)) ≤ Real.exp (-min ρa ρt * (t - d)) :=
    Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hd, min_le_left ρa ρt])
  have hexp_t : Real.exp (-ρt * (t - d)) ≤ Real.exp (-min ρa ρt * (t - d)) :=
    Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hd, min_le_right ρa ρt])
  rw [thetaEst_apply]
  have hsplit :
      a_hat t 0 * Real.sin (ω_hat t * t) + a_hat t 1 * Real.cos (ω_hat t * t) -
        (a_i 0 * Real.sin (ω_i * t) + a_i 1 * Real.cos (ω_i * t)) =
      ((a_hat t 0 - a_i 0) * Real.sin (ω_hat t * t) +
        (a_hat t 1 - a_i 1) * Real.cos (ω_hat t * t)) +
      (a_i 0 * (Real.sin (ω_hat t * t) - Real.sin (ω_i * t)) +
        a_i 1 * (Real.cos (ω_hat t * t) - Real.cos (ω_i * t))) := by ring
  rw [hsplit]
  have hpart1 :
      |(a_hat t 0 - a_i 0) * Real.sin (ω_hat t * t) +
        (a_hat t 1 - a_i 1) * Real.cos (ω_hat t * t)| ≤
      2 * Ca * Real.exp (-min ρa ρt * (t - d)) := by
    calc
      |(a_hat t 0 - a_i 0) * Real.sin (ω_hat t * t) +
          (a_hat t 1 - a_i 1) * Real.cos (ω_hat t * t)|
          ≤ |(a_hat t 0 - a_i 0) * Real.sin (ω_hat t * t)| +
            |(a_hat t 1 - a_i 1) * Real.cos (ω_hat t * t)| := abs_add_le _ _
      _ = |a_hat t 0 - a_i 0| * |Real.sin (ω_hat t * t)| +
          |a_hat t 1 - a_i 1| * |Real.cos (ω_hat t * t)| := by rw [abs_mul, abs_mul]
      _ ≤ (Ca * Real.exp (-ρa * (t - d))) * 1 + (Ca * Real.exp (-ρa * (t - d))) * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (Ca * Real.exp (-min ρa ρt * (t - d))) * 1 +
          (Ca * Real.exp (-min ρa ρt * (t - d))) * 1 := by gcongr
      _ = 2 * Ca * Real.exp (-min ρa ρt * (t - d)) := by ring
  have hpart2 :
      |a_i 0 * (Real.sin (ω_hat t * t) - Real.sin (ω_i * t)) +
        a_i 1 * (Real.cos (ω_hat t * t) - Real.cos (ω_i * t))| ≤
      (|a_i 0| + |a_i 1|) * Ct * Real.exp (-min ρa ρt * (t - d)) := by
    calc
      |a_i 0 * (Real.sin (ω_hat t * t) - Real.sin (ω_i * t)) +
          a_i 1 * (Real.cos (ω_hat t * t) - Real.cos (ω_i * t))|
          ≤ |a_i 0 * (Real.sin (ω_hat t * t) - Real.sin (ω_i * t))| +
            |a_i 1 * (Real.cos (ω_hat t * t) - Real.cos (ω_i * t))| := abs_add_le _ _
      _ = |a_i 0| * |Real.sin (ω_hat t * t) - Real.sin (ω_i * t)| +
          |a_i 1| * |Real.cos (ω_hat t * t) - Real.cos (ω_i * t)| := by rw [abs_mul, abs_mul]
      _ ≤ |a_i 0| * (Ct * Real.exp (-ρt * (t - d))) +
          |a_i 1| * (Ct * Real.exp (-ρt * (t - d))) := by gcongr
      _ ≤ |a_i 0| * (Ct * Real.exp (-min ρa ρt * (t - d))) +
          |a_i 1| * (Ct * Real.exp (-min ρa ρt * (t - d))) := by gcongr
      _ = (|a_i 0| + |a_i 1|) * Ct * Real.exp (-min ρa ρt * (t - d)) := by ring
  calc
    |_ + _| ≤ _ + _ := abs_add_le _ _
    _ ≤ 2 * Ca * Real.exp (-min ρa ρt * (t - d)) +
        (|a_i 0| + |a_i 1|) * Ct * Real.exp (-min ρa ρt * (t - d)) := add_le_add hpart1 hpart2
    _ = (2 * Ca + (|a_i 0| + |a_i 1|) * Ct) * Real.exp (-min ρa ρt * (t - d)) := by ring

private lemma norm_etaEst_sub_le {a_hat : ℝ → Fin 2 → ℝ} {ω_hat : ℝ → ℝ}
    {a_i : Fin 2 → ℝ} {ω_i d Ca ρa Ct ρt t : ℝ}
    (ha₀ : |a_hat t 0 - a_i 0| ≤ Ca * Real.exp (-ρa * (t - d)))
    (ha₁ : |a_hat t 1 - a_i 1| ≤ Ca * Real.exp (-ρa * (t - d)))
    (hsin : |Real.sin (ω_hat t * (t - d)) - Real.sin (ω_i * (t - d))| ≤
      Ct * Real.exp (-ρt * (t - d)))
    (hcos : |Real.cos (ω_hat t * (t - d)) - Real.cos (ω_i * (t - d))| ≤
      Ct * Real.exp (-ρt * (t - d)))
    (hd : d ≤ t) (hCa : 0 ≤ Ca) (hCt : 0 ≤ Ct) :
    |etaEst a_hat ω_hat d t -
        (a_i 0 * Real.sin (ω_i * (t - d)) + a_i 1 * Real.cos (ω_i * (t - d)))| ≤
      (2 * Ca + (|a_i 0| + |a_i 1|) * Ct) * Real.exp (-min ρa ρt * (t - d)) := by
  have hexp_a : Real.exp (-ρa * (t - d)) ≤ Real.exp (-min ρa ρt * (t - d)) :=
    Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hd, min_le_left ρa ρt])
  have hexp_t : Real.exp (-ρt * (t - d)) ≤ Real.exp (-min ρa ρt * (t - d)) :=
    Real.exp_le_exp.mpr (by nlinarith [sub_nonneg.mpr hd, min_le_right ρa ρt])
  rw [etaEst_apply]
  have hsplit :
      a_hat t 0 * Real.sin (ω_hat t * (t - d)) + a_hat t 1 * Real.cos (ω_hat t * (t - d)) -
        (a_i 0 * Real.sin (ω_i * (t - d)) + a_i 1 * Real.cos (ω_i * (t - d))) =
      ((a_hat t 0 - a_i 0) * Real.sin (ω_hat t * (t - d)) +
        (a_hat t 1 - a_i 1) * Real.cos (ω_hat t * (t - d))) +
      (a_i 0 * (Real.sin (ω_hat t * (t - d)) - Real.sin (ω_i * (t - d))) +
        a_i 1 * (Real.cos (ω_hat t * (t - d)) - Real.cos (ω_i * (t - d)))) := by ring
  rw [hsplit]
  have hpart1 :
      |(a_hat t 0 - a_i 0) * Real.sin (ω_hat t * (t - d)) +
        (a_hat t 1 - a_i 1) * Real.cos (ω_hat t * (t - d))| ≤
      2 * Ca * Real.exp (-min ρa ρt * (t - d)) := by
    calc
      |(a_hat t 0 - a_i 0) * Real.sin (ω_hat t * (t - d)) +
          (a_hat t 1 - a_i 1) * Real.cos (ω_hat t * (t - d))|
          ≤ |(a_hat t 0 - a_i 0) * Real.sin (ω_hat t * (t - d))| +
            |(a_hat t 1 - a_i 1) * Real.cos (ω_hat t * (t - d))| := abs_add_le _ _
      _ = |a_hat t 0 - a_i 0| * |Real.sin (ω_hat t * (t - d))| +
          |a_hat t 1 - a_i 1| * |Real.cos (ω_hat t * (t - d))| := by rw [abs_mul, abs_mul]
      _ ≤ (Ca * Real.exp (-ρa * (t - d))) * 1 + (Ca * Real.exp (-ρa * (t - d))) * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (Ca * Real.exp (-min ρa ρt * (t - d))) * 1 +
          (Ca * Real.exp (-min ρa ρt * (t - d))) * 1 := by gcongr
      _ = 2 * Ca * Real.exp (-min ρa ρt * (t - d)) := by ring
  have hpart2 :
      |a_i 0 * (Real.sin (ω_hat t * (t - d)) - Real.sin (ω_i * (t - d))) +
        a_i 1 * (Real.cos (ω_hat t * (t - d)) - Real.cos (ω_i * (t - d)))| ≤
      (|a_i 0| + |a_i 1|) * Ct * Real.exp (-min ρa ρt * (t - d)) := by
    calc
      |a_i 0 * (Real.sin (ω_hat t * (t - d)) - Real.sin (ω_i * (t - d))) +
          a_i 1 * (Real.cos (ω_hat t * (t - d)) - Real.cos (ω_i * (t - d)))|
          ≤ |a_i 0 * (Real.sin (ω_hat t * (t - d)) - Real.sin (ω_i * (t - d)))| +
            |a_i 1 * (Real.cos (ω_hat t * (t - d)) - Real.cos (ω_i * (t - d)))| := abs_add_le _ _
      _ = |a_i 0| * |Real.sin (ω_hat t * (t - d)) - Real.sin (ω_i * (t - d))| +
          |a_i 1| * |Real.cos (ω_hat t * (t - d)) - Real.cos (ω_i * (t - d))| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a_i 0| * (Ct * Real.exp (-ρt * (t - d))) +
          |a_i 1| * (Ct * Real.exp (-ρt * (t - d))) := by gcongr
      _ ≤ |a_i 0| * (Ct * Real.exp (-min ρa ρt * (t - d))) +
          |a_i 1| * (Ct * Real.exp (-min ρa ρt * (t - d))) := by gcongr
      _ = (|a_i 0| + |a_i 1|) * Ct * Real.exp (-min ρa ρt * (t - d)) := by ring
  calc
    |_ + _| ≤ _ + _ := abs_add_le _ _
    _ ≤ 2 * Ca * Real.exp (-min ρa ρt * (t - d)) +
        (|a_i 0| + |a_i 1|) * Ct * Real.exp (-min ρa ρt * (t - d)) := add_le_add hpart1 hpart2
    _ = (2 * Ca + (|a_i 0| + |a_i 1|) * Ct) * Real.exp (-min ρa ρt * (t - d)) := by ring

private lemma e_reg_exp_decay {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₂ : ℝ}
    {x y z_x z_f : ℝ → Fin n → ℝ} {k : ℤ} {ω : Fin n → ℝ}
    (hd : 0 ≤ d) (hlam₂ : 0 < lam₂)
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (i : Fin n) (a_i : Fin 2 → ℝ)
    (ha_rep : ∀ t : ℝ, θ i t = a_i 0 * Real.sin (ω i * t) + a_i 1 * Real.cos (ω i * t))
    {By : ℝ} (hBy : 0 ≤ By) (hy_bound : ∀ t ≥ d, ‖y t‖ ≤ By)
    (hy_cont : ContinuousOn y (Ici d))
    (hzx : ∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t)
    (hzf : ∀ t ∈ Ici d,
      HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t) (Ici d) t)
    {ω_hat : ℝ → ℝ} (hω_cont : ContinuousOn ω_hat (Ici d))
    {Ct ρt : ℝ} (hCt : 0 ≤ Ct) (hρt : 0 < ρt)
    (hω_err : ∀ t ≥ d, t * |ω_hat t - ω i| ≤ Ct * Real.exp (-ρt * (t - d)))
    {Φ_i : ℝ → Matrix (Fin n) (Fin 2) ℝ}
    (hΦ : ∀ t ∈ Ici d,
      HasDerivWithinAt Φ_i (-lam₂ • Φ_i t + lam₂ • delayedRegSource Q k ω_hat y d i t) (Ici d) t) :
    ∃ Ce_reg ≥ 0, ∃ ρ_reg > 0, ∀ t ≥ d,
      ‖Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t) - Matrix.mulVec (Φ_i t) a_i‖ ≤
        Ce_reg * Real.exp (-ρ_reg * (t - d)) := by
  have hsrc_cont := continuousOn_delayedRegSource Q k i hω_cont hy_cont
  have hsrc_true_cont :=
    continuousOn_delayedRegSource Q k i (continuousOn_const (c := ω i)) hy_cont
  set BQy : ℝ := (n : ℝ) * ‖Q i‖ * By
  have hQy_bound : ∀ t ≥ d, ‖Matrix.mulVec (Q i) (y t)‖ ≤ BQy := fun t ht ↦
    (norm_mulVec_le_card (Q i) (y t)).trans
      (mul_le_mul_of_nonneg_left (hy_bound t ht) (by positivity))
  let e_reg : ℝ → Fin n → ℝ :=
    fun t ↦ Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t) - Matrix.mulVec (Φ_i t) a_i
  let g_reg : ℝ → Fin n → ℝ := fun t ↦
    lam₂ • Matrix.mulVec (delayedRegSource Q k (fun _ ↦ ω i) y d i t -
      delayedRegSource Q k ω_hat y d i t) a_i
  have he_reg_ode : ∀ t ∈ Ici d,
      HasDerivWithinAt e_reg (-lam₂ • e_reg t + g_reg t) (Ici d) t := fun t ht ↦ by
    have hxd_raw := hsol.hasDerivWithinAt_delayedState ht
    have hy_eq : ∀ s ∈ Ici d, delayedState x d s = y s :=
      fun s hs ↦ delayedState_eq_output hsol hC hs
    have hxd : HasDerivWithinAt y
        (delayedNonlin f x u d t +
          ∑ j : Fin n, delayedParam θ d j t • Matrix.mulVec (Q j) (y t))
        (Ici d) t := by
      have h1 := hxd_raw.congr (fun s hs ↦ (hy_eq s hs).symm) (hy_eq t ht).symm
      simpa only [hy_eq t ht] using h1
    have hQY := hasDerivWithinAt_proj_filteredStateOutput hQ i hxd (hzx t ht) (hzf t ht)
    have hΦa := hasDerivWithinAt_matrix_mulVec_const_right a_i (hΦ t ht)
    have hmul_true : Matrix.mulVec (delayedRegSource Q k (fun _ ↦ ω i) y d i t) a_i =
        ((k : ℝ) * delayedParam θ d i t) • Matrix.mulVec (Q i) (y t) := by
      ext r
      simp only [Matrix.mulVec, dotProduct, delayedRegSource_apply, Fin.sum_univ_two,
        harmonicBasisFn_apply_zero, harmonicBasisFn_apply_one, Pi.smul_apply, smul_eq_mul,
        delayedParam_apply, ha_rep (t - d)]
      ring
    refine (hQY.sub hΦa).congr_deriv ?_
    have hmul_sub : Matrix.mulVec (delayedRegSource Q k (fun _ ↦ ω i) y d i t -
          delayedRegSource Q k ω_hat y d i t) a_i =
        Matrix.mulVec (delayedRegSource Q k (fun _ ↦ ω i) y d i t) a_i -
          Matrix.mulVec (delayedRegSource Q k ω_hat y d i t) a_i :=
      Matrix.sub_mulVec _ _ _
    have hmul_true' : Matrix.mulVec (delayedRegSource Q k (fun _ ↦ ω i) y d i t) a_i =
        ((k : ℝ) * θ i (t - d)) • Matrix.mulVec (Q i) (y t) := by
      simpa only [delayedParam_apply] using hmul_true
    dsimp [e_reg, g_reg]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hmul_sub, hmul_true']
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg_reg_cont : ContinuousOn g_reg (Ici d) := by
    rw [continuousOn_pi]
    intro r
    have hd_cont : ContinuousOn
        (fun t ↦ delayedRegSource Q k (fun _ ↦ ω i) y d i t -
          delayedRegSource Q k ω_hat y d i t) (Ici d) :=
      hsrc_true_cont.sub hsrc_cont
    simp only [g_reg, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun c _ ↦
      (continuousOn_matrix_Ici hd_cont r c).mul continuousOn_const)
  set Mg_reg : ℝ := lam₂ * 2 * |(k : ℝ)| * BQy * (|a_i 0| + |a_i 1|) * Ct
  have hMg_reg_nn : 0 ≤ Mg_reg := by positivity
  have hg_reg_bound : ∀ s ∈ Ici d, ‖g_reg s‖ ≤ Mg_reg * Real.exp (-ρt * (s - d)) := fun s hs ↦ by
    have hs_nn : 0 ≤ s := hd.trans hs
    have hsub_le : |s - d| ≤ s := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs)]
      linarith
    have hsin : |Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))| ≤
        Ct * Real.exp (-ρt * (s - d)) := by
      calc
        |Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))|
            ≤ |(ω i * (s - d)) - (ω_hat s * (s - d))| := Real.abs_sin_sub_sin_le _ _
        _ = |ω_hat s - ω i| * |s - d| := by rw [← sub_mul, abs_mul, abs_sub_comm (ω i)]
        _ ≤ |ω_hat s - ω i| * s := mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
        _ = s * |ω_hat s - ω i| := mul_comm _ _
        _ ≤ Ct * Real.exp (-ρt * (s - d)) := hω_err s hs
    have hcos : |Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))| ≤
        Ct * Real.exp (-ρt * (s - d)) := by
      calc
        |Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))|
            ≤ |(ω i * (s - d)) - (ω_hat s * (s - d))| := Real.abs_cos_sub_cos_le _ _
        _ = |ω_hat s - ω i| * |s - d| := by rw [← sub_mul, abs_mul, abs_sub_comm (ω i)]
        _ ≤ |ω_hat s - ω i| * s := mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
        _ = s * |ω_hat s - ω i| := mul_comm _ _
        _ ≤ Ct * Real.exp (-ρt * (s - d)) := hω_err s hs
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro r
    have hQyr : |Matrix.mulVec (Q i) (y s) r| ≤ BQy := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Matrix.mulVec (Q i) (y s)) r).trans
        (hQy_bound s hs)
    rw [Real.norm_eq_abs]
    simp only [g_reg, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Fin.sum_univ_two, delayedRegSource_apply, harmonicBasisFn_apply_zero,
      harmonicBasisFn_apply_one]
    have halg :
        lam₂ * (((k : ℝ) * Real.sin (ω i * (s - d)) * (∑ x : Fin n, Q i r x * y s x) -
            (k : ℝ) * Real.sin (ω_hat s * (s - d)) * (∑ x : Fin n, Q i r x * y s x)) * a_i 0 +
          ((k : ℝ) * Real.cos (ω i * (s - d)) * (∑ x : Fin n, Q i r x * y s x) -
            (k : ℝ) * Real.cos (ω_hat s * (s - d)) * (∑ x : Fin n, Q i r x * y s x)) * a_i 1) =
        lam₂ * (k : ℝ) * Matrix.mulVec (Q i) (y s) r *
          ((Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))) * a_i 0 +
           (Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))) * a_i 1) := by
      simp only [Matrix.mulVec, dotProduct]
      ring
    rw [halg, abs_mul, abs_mul, abs_mul, abs_of_pos hlam₂]
    have hcomb :
        |(Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))) * a_i 0 +
          (Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))) * a_i 1| ≤
        (|a_i 0| + |a_i 1|) * (Ct * Real.exp (-ρt * (s - d))) := by
      calc
        |(Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))) * a_i 0 +
            (Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))) * a_i 1|
            ≤ |(Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))) * a_i 0| +
              |(Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))) * a_i 1| :=
              abs_add_le _ _
        _ = |Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))| * |a_i 0| +
            |Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))| * |a_i 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ (Ct * Real.exp (-ρt * (s - d))) * |a_i 0| +
            (Ct * Real.exp (-ρt * (s - d))) * |a_i 1| := by gcongr
        _ = (|a_i 0| + |a_i 1|) * (Ct * Real.exp (-ρt * (s - d))) := by ring
    calc
      lam₂ * |(k : ℝ)| * |Matrix.mulVec (Q i) (y s) r| *
          |(Real.sin (ω i * (s - d)) - Real.sin (ω_hat s * (s - d))) * a_i 0 +
            (Real.cos (ω i * (s - d)) - Real.cos (ω_hat s * (s - d))) * a_i 1|
          ≤ lam₂ * |(k : ℝ)| * BQy * ((|a_i 0| + |a_i 1|) * (Ct * Real.exp (-ρt * (s - d)))) := by
          gcongr
      _ ≤ Mg_reg * Real.exp (-ρt * (s - d)) := by
          dsimp [Mg_reg]
          have hnn : 0 ≤ lam₂ * |(k : ℝ)| * BQy * (|a_i 0| + |a_i 1|) *
              (Ct * Real.exp (-ρt * (s - d))) := by positivity
          linarith
  exact norm_damped_exp_perturbed_decay_of_pe (isPersistentlyExcitingOn_const hlam₂) hg_reg_cont
    he_reg_ode hMg_reg_nn hρt hg_reg_bound

/-- Exponential convergence of the Section 3.3 DREM parameter observer (`\hat{a}_i`, `\hat{\eta}_i`,
`\hat{\theta}_i`) driven by an exponentially convergent frequency estimate `\hat{\omega}_i(t)`
under Assumptions 1–2, bounded delayed output `y` on `Set.Ici d`, and persistent excitation of
`\Delta_i^2` on `Set.Ici t₁` (`t₁ ≥ d`). -/
theorem drem_paramObserver_exp_convergence {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₂ lam₃ γ₂ : ℝ}
    {x y z_x z_f : ℝ → Fin n → ℝ} {k : ℤ} {ω : Fin n → ℝ}
    (hd : 0 ≤ d) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) (hγ₂ : 0 < γ₂)
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (i : Fin n) (a_i : Fin 2 → ℝ)
    (ha_rep : ∀ t : ℝ, θ i t = a_i 0 * Real.sin (ω i * t) + a_i 1 * Real.cos (ω i * t))
    {By : ℝ} (hBy : 0 ≤ By) (hy_bound : ∀ t ≥ d, ‖y t‖ ≤ By)
    (hzx : ∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t)
    (hzf : ∀ t ∈ Ici d,
      HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t) (Ici d) t)
    {ω_hat : ℝ → ℝ} (hω_cont : ContinuousOn ω_hat (Ici d))
    {Ct ρt : ℝ} (hCt : 0 ≤ Ct) (hρt : 0 < ρt)
    (hω_err : ∀ t ≥ d, t * |ω_hat t - ω i| ≤ Ct * Real.exp (-ρt * (t - d)))
    {Φ_i : ℝ → Matrix (Fin n) (Fin 2) ℝ}
    (hΦ : ∀ t ∈ Ici d,
      HasDerivWithinAt Φ_i (-lam₂ • Φ_i t + lam₂ • delayedRegSource Q k ω_hat y d i t) (Ici d) t)
    {Y_i a_hat : ℝ → Fin 2 → ℝ} {Ω_i : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hY : ∀ t ∈ Ici d,
      HasDerivWithinAt Y_i
        (-lam₃ • Y_i t +
          lam₃ • Matrix.mulVec (Φ_i t)ᵀ
            (Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t)))
        (Ici d) t)
    (hΩ : ∀ t ∈ Ici d,
      HasDerivWithinAt Ω_i (-lam₃ • Ω_i t + lam₃ • ((Φ_i t)ᵀ * Φ_i t)) (Ici d) t)
    (ha_hat : ∀ t ∈ Ici d,
      HasDerivWithinAt a_hat
        (-γ₂ • dremDelta Ω_i t • (dremDelta Ω_i t • a_hat t - dremZ Ω_i Y_i t))
        (Ici d) t)
    {t₁ T α : ℝ} (hdt₁ : d ≤ t₁)
    (hpe : IsPersistentlyExcitingOn (fun t ↦ (dremDelta Ω_i t) ^ 2) t₁ T α) :
    (∃ Ca ≥ 0, ∃ ρa > 0, ∀ t ≥ d, ‖a_hat t - a_i‖ ≤ Ca * Real.exp (-ρa * (t - d))) ∧
    (∃ Cη ≥ 0, ∃ ρη > 0, ∀ t ≥ d,
      |etaEst a_hat ω_hat d t - delayedParam θ d i t| ≤ Cη * Real.exp (-ρη * (t - d))) ∧
    (∃ Cθ ≥ 0, ∃ ρθ > 0, ∀ t ≥ d,
      |thetaEst a_hat ω_hat t - θ i t| ≤ Cθ * Real.exp (-ρθ * (t - d))) ∧
    Tendsto a_hat atTop (𝓝 a_i) ∧
    Tendsto (fun t ↦ etaEst a_hat ω_hat d t - delayedParam θ d i t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ thetaEst a_hat ω_hat t - θ i t) atTop (𝓝 0) := by
  have hy_cont : ContinuousOn y (Ici d) := fun t ht ↦ by
    have hy_eq : ∀ s ∈ Ici d, y s = delayedState x d s :=
      fun s hs ↦ (delayedState_eq_output hsol hC hs).symm
    exact ((hsol.hasDerivWithinAt_delayedState ht).continuousWithinAt).congr
      (fun s hs ↦ hy_eq s hs) (hy_eq t ht)
  have hsrc_cont := continuousOn_delayedRegSource Q k i hω_cont hy_cont
  set BQy : ℝ := (n : ℝ) * ‖Q i‖ * By
  have hQy_bound : ∀ t ≥ d, ‖Matrix.mulVec (Q i) (y t)‖ ≤ BQy := fun t ht ↦
    (norm_mulVec_le_card (Q i) (y t)).trans
      (mul_le_mul_of_nonneg_left (hy_bound t ht) (by positivity))
  set Bsrc : ℝ := |(k : ℝ)| * BQy
  have hsrc_bound : ∀ t ≥ d, ‖delayedRegSource Q k ω_hat y d i t‖ ≤ Bsrc := fun t ht ↦ by
    rw [Matrix.norm_le_iff (by positivity)]
    intro r c
    rw [Real.norm_eq_abs, delayedRegSource_apply, abs_mul, abs_mul]
    have hbasis : |harmonicBasisFn ω_hat d t c| ≤ 1 := by
      fin_cases c
      · exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    have hQyr : |Matrix.mulVec (Q i) (y t) r| ≤ BQy := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Matrix.mulVec (Q i) (y t)) r).trans
        (hQy_bound t ht)
    calc
      |(k : ℝ)| * |harmonicBasisFn ω_hat d t c| * |Matrix.mulVec (Q i) (y t) r|
          ≤ |(k : ℝ)| * 1 * BQy := by gcongr
      _ = Bsrc := by dsimp [Bsrc]; ring
  set BΦ : ℝ := ‖Φ_i d‖ + Bsrc
  have hΦ_bound : ∀ t ≥ d, ‖Φ_i t‖ ≤ BΦ :=
    norm_bounded_of_damped_filter hlam₂ (by positivity) hsrc_cont hsrc_bound hΦ
  have hΦ_cont : ContinuousOn Φ_i (Ici d) := fun t ht ↦ (hΦ t ht).continuousWithinAt
  have hΩ_src_cont : ContinuousOn (fun t ↦ (Φ_i t)ᵀ * Φ_i t) (Ici d) := by
    refine continuousOn_fin_matrix_of fun r c ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_finsetSum Finset.univ fun q _ ↦
      (continuousOn_matrix_Ici hΦ_cont q r).mul (continuousOn_matrix_Ici hΦ_cont q c)
  set BΩ_src : ℝ := (n : ℝ) * BΦ ^ 2
  have hΩ_src_bound : ∀ t ≥ d, ‖(Φ_i t)ᵀ * Φ_i t‖ ≤ BΩ_src := fun t ht ↦
    (norm_transpose_mul_self_le (Φ_i t)).trans <| by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) (hΦ_bound t ht) 2
  set BΩ : ℝ := ‖Ω_i d‖ + BΩ_src
  have hΩ_bound : ∀ t ≥ d, ‖Ω_i t‖ ≤ BΩ :=
    norm_bounded_of_damped_filter hlam₃ (by positivity) hΩ_src_cont hΩ_src_bound hΩ
  obtain ⟨Ce_reg, hCe_reg, ρ_reg, hρ_reg, he_reg_decay⟩ :=
    e_reg_exp_decay hd hlam₂ hsol hC hQ i a_i ha_rep hBy hy_bound hy_cont hzx hzf hω_cont hCt
      hρt hω_err hΦ
  let e_reg : ℝ → Fin n → ℝ :=
    fun t ↦ Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t) - Matrix.mulVec (Φ_i t) a_i
  have he_reg_cont : ContinuousOn e_reg (Ici d) := by
    rw [continuousOn_pi]
    intro r
    have hzx_cont : ContinuousOn z_x (Ici d) := fun t ht ↦ (hzx t ht).continuousWithinAt
    have hzf_cont : ContinuousOn z_f (Ici d) := fun t ht ↦ (hzf t ht).continuousWithinAt
    have hY_cont : ContinuousOn (filteredStateOutput lam₂ y z_x z_f) (Ici d) :=
      (((hy_cont.sub hzx_cont).const_smul lam₂).sub hzf_cont).congr fun _ _ ↦ rfl
    have hQY_cont : ContinuousOn
        (fun t ↦ Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t) r) (Ici d) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun q _ ↦
        continuousOn_const.mul ((continuousOn_pi.mp hY_cont) q)
    have hΦa_cont : ContinuousOn (fun t ↦ Matrix.mulVec (Φ_i t) a_i r) (Ici d) := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuousOn_finsetSum Finset.univ fun c _ ↦
        (continuousOn_matrix_Ici hΦ_cont r c).mul continuousOn_const
    exact hQY_cont.sub hΦa_cont
  let e_Y : ℝ → Fin 2 → ℝ := fun t ↦ Y_i t - Matrix.mulVec (Ω_i t) a_i
  let g_Y : ℝ → Fin 2 → ℝ := fun t ↦ lam₃ • Matrix.mulVec (Φ_i t)ᵀ (e_reg t)
  have he_Y_ode : ∀ t ∈ Ici d,
      HasDerivWithinAt e_Y (-lam₃ • e_Y t + g_Y t) (Ici d) t := fun t ht ↦ by
    have hΩa := hasDerivWithinAt_matrix_mulVec_const_right a_i (hΩ t ht)
    refine ((hY t ht).sub hΩa).congr_deriv ?_
    have hmul : Matrix.mulVec ((Φ_i t)ᵀ * Φ_i t) a_i =
        Matrix.mulVec (Φ_i t)ᵀ (Matrix.mulVec (Φ_i t) a_i) :=
      Matrix.mulVec_mulVec a_i (Φ_i t)ᵀ (Φ_i t) |>.symm
    dsimp [e_Y, g_Y, e_reg]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hmul,
      Matrix.mulVec_sub (Φ_i t)ᵀ _ (Matrix.mulVec (Φ_i t) a_i)]
    ext c
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hg_Y_cont : ContinuousOn g_Y (Ici d) := by
    rw [continuousOn_pi]
    intro c
    simp only [g_Y, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun r _ ↦
      (continuousOn_matrix_Ici hΦ_cont r c).mul ((continuousOn_pi.mp he_reg_cont) r))
  set Mg_Y : ℝ := lam₃ * (n : ℝ) * BΦ * Ce_reg
  have hMg_Y_nn : 0 ≤ Mg_Y := by positivity
  have hg_Y_bound : ∀ s ∈ Ici d, ‖g_Y s‖ ≤ Mg_Y * Real.exp (-ρ_reg * (s - d)) := fun s hs ↦ by
    dsimp [g_Y]
    rw [norm_smul, Real.norm_of_nonneg hlam₃.le]
    have hmv := norm_mulVec_le_card (Φ_i s)ᵀ (e_reg s)
    rw [Matrix.norm_transpose] at hmv
    have h1 := hΦ_bound s hs
    have h2 := he_reg_decay s hs
    calc
      lam₃ * ‖Matrix.mulVec (Φ_i s)ᵀ (e_reg s)‖
          ≤ lam₃ * ((n : ℝ) * ‖Φ_i s‖ * ‖e_reg s‖) := mul_le_mul_of_nonneg_left hmv hlam₃.le
      _ ≤ lam₃ * ((n : ℝ) * BΦ * (Ce_reg * Real.exp (-ρ_reg * (s - d)))) := by gcongr
      _ = Mg_Y * Real.exp (-ρ_reg * (s - d)) := by dsimp [Mg_Y]; ring
  obtain ⟨Ce_Y, _, ρ_Y, hρ_Y, he_Y_decay⟩ :=
    norm_damped_exp_perturbed_decay_of_pe (isPersistentlyExcitingOn_const hlam₃) hg_Y_cont
      he_Y_ode hMg_Y_nn hρ_reg hg_Y_bound
  let e_Z : ℝ → Fin 2 → ℝ := fun t ↦ dremZ Ω_i Y_i t - dremDelta Ω_i t • a_i
  have he_Z_eq : ∀ t : ℝ, e_Z t = Matrix.mulVec (Ω_i t).adjugate (e_Y t) := fun t ↦ by
    dsimp [e_Z, e_Y, dremZ, dremDelta]
    rw [Matrix.mulVec_sub, sub_right_inj, Matrix.mulVec_mulVec,
      Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have he_Z_bound : ∀ t ≥ d, ‖e_Z t‖ ≤ (2 * BΩ * Ce_Y) * Real.exp (-ρ_Y * (t - d)) := fun t ht ↦ by
    rw [he_Z_eq t]
    have h1 := norm_mulVec_le_card (Ω_i t).adjugate (e_Y t)
    have h2 : ‖(Ω_i t).adjugate‖ ≤ BΩ := (norm_adjugate_fin_two_le (Ω_i t)).trans (hΩ_bound t ht)
    have h3 := he_Y_decay t ht
    calc
      ‖Matrix.mulVec (Ω_i t).adjugate (e_Y t)‖
          ≤ (2 : ℝ) * ‖(Ω_i t).adjugate‖ * ‖e_Y t‖ := by simpa using h1
      _ ≤ 2 * BΩ * (Ce_Y * Real.exp (-ρ_Y * (t - d))) := by gcongr
      _ = (2 * BΩ * Ce_Y) * Real.exp (-ρ_Y * (t - d)) := by ring
  let a_tilde : ℝ → Fin 2 → ℝ := fun t ↦ a_hat t - a_i
  let g_a : ℝ → Fin 2 → ℝ := fun t ↦ γ₂ • dremDelta Ω_i t • e_Z t
  have ha_tilde_ode : ∀ t ∈ Ici d,
      HasDerivWithinAt a_tilde (-(γ₂ * (dremDelta Ω_i t) ^ 2) • a_tilde t + g_a t) (Ici d) t :=
    fun t ht ↦ by
      refine ((ha_hat t ht).sub_const a_i).congr_deriv ?_
      dsimp [a_tilde, g_a, e_Z]
      module
  have ha_tilde_Ici₁ : ∀ t ∈ Ici t₁,
      HasDerivWithinAt a_tilde (-(γ₂ * (dremDelta Ω_i t) ^ 2) • a_tilde t + g_a t) (Ici t₁) t :=
    fun t ht ↦ (ha_tilde_ode t (hdt₁.trans ht)).mono (Ici_subset_Ici.mpr hdt₁)
  have hΩ_cont : ContinuousOn Ω_i (Ici d) := fun t ht ↦ (hΩ t ht).continuousWithinAt
  have hY_cont : ContinuousOn Y_i (Ici d) := fun t ht ↦ (hY t ht).continuousWithinAt
  have hΔ_cont : ContinuousOn (dremDelta Ω_i) (Ici d) := by
    have h00 := continuousOn_matrix_Ici hΩ_cont 0 0
    have h11 := continuousOn_matrix_Ici hΩ_cont 1 1
    have h01 := continuousOn_matrix_Ici hΩ_cont 0 1
    have h10 := continuousOn_matrix_Ici hΩ_cont 1 0
    refine ((h00.mul h11).sub (h01.mul h10)).congr fun t _ ↦ ?_
    simp only [dremDelta_apply, Matrix.det_fin_two, Pi.sub_apply, Pi.mul_apply]
  have he_Z_cont : ContinuousOn e_Z (Ici d) := by
    rw [continuousOn_pi]
    intro r
    simp only [e_Z, dremZ_apply, Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hAdj : ∀ p q : Fin 2, ContinuousOn (fun t ↦ (Ω_i t).adjugate p q) (Ici d) := fun p q ↦ by
      fin_cases p <;> fin_cases q <;>
        simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val']
      · exact continuousOn_matrix_Ici hΩ_cont 1 1
      · exact (continuousOn_matrix_Ici hΩ_cont 0 1).neg
      · exact (continuousOn_matrix_Ici hΩ_cont 1 0).neg
      · exact continuousOn_matrix_Ici hΩ_cont 0 0
    exact (continuousOn_finsetSum Finset.univ fun c _ ↦
      (hAdj r c).mul ((continuousOn_pi.mp hY_cont) c)).sub (hΔ_cont.mul continuousOn_const)
  have hg_a_cont : ContinuousOn g_a (Ici t₁) :=
    (((hΔ_cont.mono (Ici_subset_Ici.mpr hdt₁)).smul
      (he_Z_cont.mono (Ici_subset_Ici.mpr hdt₁))).const_smul γ₂).congr fun _ _ ↦ rfl
  have hpe_scaled :
      IsPersistentlyExcitingOn (fun t ↦ γ₂ * (dremDelta Ω_i t) ^ 2) t₁ T (γ₂ * α) := by
    refine ⟨hpe.1, mul_pos hγ₂ hpe.2.1, continuousOn_const.mul hpe.2.2.1,
      fun t ht ↦ mul_nonneg hγ₂.le (hpe.2.2.2.1 t ht), fun t ht ↦ ?_⟩
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hpe.2.2.2.2 t ht) hγ₂.le
  set Mg_a : ℝ := γ₂ * (2 * BΩ ^ 2) * (2 * BΩ * Ce_Y) * Real.exp (-ρ_Y * (t₁ - d))
  have hMg_a_nn : 0 ≤ Mg_a := by positivity
  have hg_a_bound : ∀ s ∈ Ici t₁, ‖g_a s‖ ≤ Mg_a * Real.exp (-ρ_Y * (s - t₁)) := fun s hs ↦ by
    have hds : d ≤ s := hdt₁.trans hs
    dsimp [g_a]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hγ₂.le, Real.norm_eq_abs]
    have h1 : |dremDelta Ω_i s| ≤ 2 * BΩ ^ 2 := by
      rw [dremDelta_apply]
      exact (abs_det_fin_two_le (Ω_i s)).trans (by gcongr; exact hΩ_bound s hds)
    have h2 := he_Z_bound s hds
    have hexp_split : Real.exp (-ρ_Y * (s - d)) =
        Real.exp (-ρ_Y * (t₁ - d)) * Real.exp (-ρ_Y * (s - t₁)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      γ₂ * (|dremDelta Ω_i s| * ‖e_Z s‖)
          ≤ γ₂ * ((2 * BΩ ^ 2) * ((2 * BΩ * Ce_Y) * Real.exp (-ρ_Y * (s - d)))) := by gcongr
      _ = Mg_a * Real.exp (-ρ_Y * (s - t₁)) := by dsimp [Mg_a]; rw [hexp_split]; ring
  obtain ⟨_, _, ρa, hρa, ha_decay_t₁⟩ :=
    norm_damped_exp_perturbed_decay_of_pe hpe_scaled hg_a_cont ha_tilde_Ici₁ hMg_a_nn hρ_Y
      hg_a_bound
  have ha_tilde_cont : ContinuousOn a_tilde (Ici d) :=
    fun t ht ↦ (ha_tilde_ode t ht).continuousWithinAt
  obtain ⟨Ca, hCa, ha_decay⟩ := norm_exp_decay_lift ha_tilde_cont ha_decay_t₁
  set ρmin : ℝ := min ρa ρt
  have hρmin : 0 < ρmin := lt_min hρa hρt
  set Cθ : ℝ := 2 * Ca + (|a_i 0| + |a_i 1|) * Ct
  have hCθ : 0 ≤ Cθ := by positivity
  have htheta_decay : ∀ t ≥ d, |thetaEst a_hat ω_hat t - θ i t| ≤ Cθ * Real.exp (-ρmin * (t - d)) :=
    fun t ht ↦ by
      have ha0 : |a_hat t 0 - a_i 0| ≤ Ca * Real.exp (-ρa * (t - d)) := by
        have hcomp : |a_hat t 0 - a_i 0| ≤ ‖a_tilde t‖ := by
          simpa only [a_tilde, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (a_tilde t) 0
        exact hcomp.trans (ha_decay t ht)
      have ha1 : |a_hat t 1 - a_i 1| ≤ Ca * Real.exp (-ρa * (t - d)) := by
        have hcomp : |a_hat t 1 - a_i 1| ≤ ‖a_tilde t‖ := by
          simpa only [a_tilde, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (a_tilde t) 1
        exact hcomp.trans (ha_decay t ht)
      have hsin_err : |Real.sin (ω_hat t * t) - Real.sin (ω i * t)| ≤
          Ct * Real.exp (-ρt * (t - d)) :=
        (Real.abs_sin_sub_sin_le _ _).trans <| by
          rw [← sub_mul, abs_mul, abs_of_nonneg (hd.trans ht), mul_comm]
          exact hω_err t ht
      have hcos_err : |Real.cos (ω_hat t * t) - Real.cos (ω i * t)| ≤
          Ct * Real.exp (-ρt * (t - d)) :=
        (Real.abs_cos_sub_cos_le _ _).trans <| by
          rw [← sub_mul, abs_mul, abs_of_nonneg (hd.trans ht), mul_comm]
          exact hω_err t ht
      rw [ha_rep t]
      exact norm_thetaEst_sub_le ha0 ha1 hsin_err hcos_err ht hCa hCt
  have heta_decay : ∀ t ≥ d,
      |etaEst a_hat ω_hat d t - delayedParam θ d i t| ≤ Cθ * Real.exp (-ρmin * (t - d)) :=
    fun t ht ↦ by
      have ha0 : |a_hat t 0 - a_i 0| ≤ Ca * Real.exp (-ρa * (t - d)) := by
        have hcomp : |a_hat t 0 - a_i 0| ≤ ‖a_tilde t‖ := by
          simpa only [a_tilde, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (a_tilde t) 0
        exact hcomp.trans (ha_decay t ht)
      have ha1 : |a_hat t 1 - a_i 1| ≤ Ca * Real.exp (-ρa * (t - d)) := by
        have hcomp : |a_hat t 1 - a_i 1| ≤ ‖a_tilde t‖ := by
          simpa only [a_tilde, Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (a_tilde t) 1
        exact hcomp.trans (ha_decay t ht)
      have hsub_le : |t - d| ≤ t := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht)]
        linarith
      have hsin_err : |Real.sin (ω_hat t * (t - d)) - Real.sin (ω i * (t - d))| ≤
          Ct * Real.exp (-ρt * (t - d)) :=
        (Real.abs_sin_sub_sin_le _ _).trans <| by
          rw [← sub_mul, abs_mul]
          calc
            |ω_hat t - ω i| * |t - d| ≤ |ω_hat t - ω i| * t :=
              mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
            _ = t * |ω_hat t - ω i| := mul_comm _ _
            _ ≤ Ct * Real.exp (-ρt * (t - d)) := hω_err t ht
      have hcos_err : |Real.cos (ω_hat t * (t - d)) - Real.cos (ω i * (t - d))| ≤
          Ct * Real.exp (-ρt * (t - d)) :=
        (Real.abs_cos_sub_cos_le _ _).trans <| by
          rw [← sub_mul, abs_mul]
          calc
            |ω_hat t - ω i| * |t - d| ≤ |ω_hat t - ω i| * t :=
              mul_le_mul_of_nonneg_left hsub_le (abs_nonneg _)
            _ = t * |ω_hat t - ω i| := mul_comm _ _
            _ ≤ Ct * Real.exp (-ρt * (t - d)) := hω_err t ht
      rw [delayedParam_apply, ha_rep (t - d)]
      exact norm_etaEst_sub_le ha0 ha1 hsin_err hcos_err ht hCa hCt
  have hexp_lim : ∀ ρ > 0, ∀ K : ℝ,
      Tendsto (fun t : ℝ ↦ K * Real.exp (-ρ * (t - d))) atTop (𝓝 0) := fun ρ hρ K ↦ by
    have hneg : Tendsto (fun t : ℝ ↦ -ρ * (t - d)) atTop atBot :=
      (tendsto_atTop_add_const_right atTop (-d) tendsto_id).const_mul_atTop_of_neg
        (neg_lt_zero.mpr hρ)
    simpa only [Function.comp_def, sub_eq_add_neg, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul K
  refine ⟨⟨Ca, hCa, ρa, hρa, ha_decay⟩, ⟨Cθ, hCθ, ρmin, hρmin, heta_decay⟩,
    ⟨Cθ, hCθ, ρmin, hρmin, htheta_decay⟩, ?_, ?_, ?_⟩
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim ρa hρa Ca)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop d] with t ht
    exact ha_decay t ht
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim ρmin hρmin Cθ)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop d] with t ht
    simpa only [Real.norm_eq_abs] using heta_decay t ht
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hexp_lim ρmin hρmin Cθ)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop d] with t ht
    simpa only [Real.norm_eq_abs] using htheta_decay t ht

/-- Coupled Section 3.2 + Section 3.3 theorem: wiring the 3-stage frequency estimator
`omegaEst v_hat` directly into the DREM parameter observer yields joint exponential convergence
of `\hat{v}_i \to \omega_i^2`, `\hat{\omega}_i \to \omega_i`, `\hat{a}_i \to a_i`,
`\hat{\eta}_i \to \eta_i`, and `\hat{\theta}_i \to \theta_i`. -/
theorem freqAndParamObserver_exp_convergence {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {u : ℝ → ℝ}
    {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d lam₁ γ₁ lam₂ lam₃ γ₂ : ℝ}
    {x y z_x z_f : ℝ → Fin n → ℝ} {k : ℤ} {ω : Fin n → ℝ}
    (hd : 0 ≤ d) (hlam₁ : 0 < lam₁) (hγ₁ : 0 < γ₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hγ₂ : 0 < γ₂)
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0))
    (hC : ∀ s : ℝ, C s = (1 : Matrix (Fin n) (Fin n) ℝ))
    (hQ : IsOrthogonalScaledProjFamily k Q)
    (hpos : IsQuadFormPositiveOn Q y (Ici d))
    (hθ : IsHarmonicParam ω θ)
    (i : Fin n) (a_i : Fin 2 → ℝ)
    (ha_rep : ∀ t : ℝ, θ i t = a_i 0 * Real.sin (ω i * t) + a_i 1 * Real.cos (ω i * t))
    (ha_nz : 0 < a_i 0 ^ 2 + a_i 1 ^ 2)
    {By : ℝ} (hBy : 0 ≤ By) (hy_bound : ∀ t ≥ d, ‖y t‖ ≤ By)
    {z₁ z₂ z₃ w₁ w₂ w₃ v_hat : ℝ → ℝ}
    (hz₁ : ODE.IsLowPassFilterSolOn lam₁ (logQuadEnergy Q y i) z₁ (Ici d))
    (hz₂ : ODE.IsLowPassFilterSolOn lam₁ z₁ z₂ (Ici d))
    (hz₃ : ODE.IsLowPassFilterSolOn lam₁ z₂ z₃ (Ici d))
    (hw₁ : ODE.IsLowPassFilterSolOn lam₁ (betaCoeff Q (delayedNonlin f x u d) y i) w₁ (Ici d))
    (hw₂ : ODE.IsLowPassFilterSolOn lam₁ w₁ w₂ (Ici d))
    (hw₃ : ODE.IsLowPassFilterSolOn lam₁ w₂ w₃ (Ici d))
    (hv : ∀ t ∈ Ici d,
      HasDerivWithinAt v_hat
        (γ₁ * threeStageRegressor lam₁ z₂ z₃ w₃ t *
          (threeStageOutput lam₁ (logQuadEnergy Q y i) z₁ z₂ z₃ w₁ w₂ w₃ t -
            threeStageRegressor lam₁ z₂ z₃ w₃ t * v_hat t))
        (Ici d) t)
    (hzx : ∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t)
    (hzf : ∀ t ∈ Ici d,
      HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t) (Ici d) t)
    {Φ_i : ℝ → Matrix (Fin n) (Fin 2) ℝ}
    (hΦ : ∀ t ∈ Ici d,
      HasDerivWithinAt Φ_i
        (-lam₂ • Φ_i t + lam₂ • delayedRegSource Q k (omegaEst v_hat) y d i t) (Ici d) t)
    {Y_i a_hat : ℝ → Fin 2 → ℝ} {Ω_i : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hY : ∀ t ∈ Ici d,
      HasDerivWithinAt Y_i
        (-lam₃ • Y_i t + lam₃ • Matrix.mulVec (Φ_i t)ᵀ
          (Matrix.mulVec (Q i) (filteredStateOutput lam₂ y z_x z_f t)))
        (Ici d) t)
    (hΩ : ∀ t ∈ Ici d,
      HasDerivWithinAt Ω_i (-lam₃ • Ω_i t + lam₃ • ((Φ_i t)ᵀ * Φ_i t)) (Ici d) t)
    (ha_hat : ∀ t ∈ Ici d,
      HasDerivWithinAt a_hat
        (-γ₂ • dremDelta Ω_i t • (dremDelta Ω_i t • a_hat t - dremZ Ω_i Y_i t))
        (Ici d) t)
    {t₁ T α : ℝ} (hdt₁ : d ≤ t₁)
    (hpe : IsPersistentlyExcitingOn (fun t ↦ (dremDelta Ω_i t) ^ 2) t₁ T α) :
    (∃ Cω ≥ 0, ∃ ρω > 0, ∀ t ≥ d, |omegaEst v_hat t - ω i| ≤ Cω * Real.exp (-ρω * (t - d))) ∧
    (∃ Ca ≥ 0, ∃ ρa > 0, ∀ t ≥ d, ‖a_hat t - a_i‖ ≤ Ca * Real.exp (-ρa * (t - d))) ∧
    (∃ Cθ ≥ 0, ∃ ρθ > 0, ∀ t ≥ d,
      |thetaEst a_hat (omegaEst v_hat) t - θ i t| ≤ Cθ * Real.exp (-ρθ * (t - d))) := by
  obtain ⟨_, hω_conv, Ct, hCt, ρt, hρt, ht_decay⟩ :=
    freqEstimator_exp_convergence hd hsol hC hQ hpos hθ hlam₁ hγ₁ i ha_rep ha_nz
      hz₁ hz₂ hz₃ hw₁ hw₂ hw₃ hv
  have hv_cont : ContinuousOn v_hat (Ici d) := fun t ht ↦ (hv t ht).continuousWithinAt
  have hω_cont : ContinuousOn (omegaEst v_hat) (Ici d) := by
    rw [omegaEst_def]
    exact Real.continuous_sqrt.comp_continuousOn hv_cont.abs
  obtain ⟨ha_conv, _, hθ_conv, _, _, _⟩ :=
    drem_paramObserver_exp_convergence hd hlam₂ hlam₃ hγ₂ hsol hC hQ i a_i ha_rep
      hBy hy_bound hzx hzf hω_cont hCt hρt ht_decay hΦ hY hΩ ha_hat hdt₁ hpe
  exact ⟨hω_conv, ha_conv, hθ_conv⟩

end DREMConvergence

/-! ### 3. Source Discrepancy Counterexamples (Section 3.3) -/

section ErrataCounterexamples

private lemma exists_even_pi_shift_ge (d N : ℝ) :
    ∃ m : ℕ, d ≤ d + 2 * (m : ℝ) * Real.pi ∧ N ≤ d + 2 * (m : ℝ) * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (N - d) / (2 * Real.pi))
  have hgt : max 0 (N - d) < 2 * (m : ℝ) * Real.pi := by
    have := (div_lt_iff₀ h2pi).mp hm; linarith
  exact ⟨m, by linarith [le_max_left 0 (N - d)], by linarith [le_max_right 0 (N - d)]⟩

private lemma sin_even_mul_pi (m : ℕ) : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.sin_nat_mul_pi (2 * m)

private lemma cos_even_mul_pi (m : ℕ) : Real.cos (2 * (m : ℝ) * Real.pi) = 1 := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using Real.cos_nat_mul_pi (2 * m)

private lemma hasDerivWithinAt_output_of_sol {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {u : ℝ → ℝ} {Q : Fin n → Matrix (Fin n) (Fin n) ℝ} {θ : Fin n → ℝ → ℝ}
    {C : ℝ → Matrix (Fin n) (Fin n) ℝ} {d s : ℝ} {x y : ℝ → Fin n → ℝ}
    (hsol : IsDelayedPlantSolOn n f u Q θ C d x y (Ici 0)) (hC : ∀ τ : ℝ, C τ = 1)
    (hsd : s ∈ Ici d) :
    HasDerivWithinAt y
      (delayedNonlin f x u d s + ∑ j : Fin n, delayedParam θ d j s • Matrix.mulVec (Q j) (y s))
      (Ici d) s := by
  refine ((hasDerivWithinAt_delayedState hsol.1 hsd).congr
    (fun τ hτ ↦ (delayedState_eq_output hsol hC hτ).symm)
    (delayedState_eq_output hsol hC hsd).symm).congr_deriv ?_
  simp only [delayedState_eq_output hsol hC hsd]

/-- Counterexample for `ifacconf.tex` lines 391 and (42) (lines 411–416):
on a genuine `1`-dimensional delayed plant satisfying Assumptions 1–4 with `f ≡ 0` and
nonvanishing harmonic parameter `θ` (`0 < a₀ 0 ^ 2 + a₀ 1 ^ 2`), for every pair of first-order
low-pass filter solutions `(z_x, z_f)` on `Set.Ici d`, the filtered vector `\mathcal{Y}(t)` does
not match the unfiltered right-hand side `\eta_0(t) Q_0 y(t)` on `Set.Ici d`, nor does their
difference converge to `0` as `t → ∞`. -/
theorem exists_counterexample_unfiltered_lin_reg :
    ∃ (f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) (θ : Fin 1 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (d lam₂ : ℝ) (x y : ℝ → Fin 1 → ℝ)
      (A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ)
      (B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ)) (ω : Fin 1 → ℝ) (k : ℤ) (a₀ : Fin 2 → ℝ),
      0 < d ∧ 0 < lam₂ ∧ (∀ xv uv, f xv uv = 0) ∧
      IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) ∧ IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧ IsOrthogonalScaledProjFamily k Q ∧ IsQuadFormPositiveOn Q y (Ici d) ∧
      IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ t : ℝ, θ 0 t = a₀ 0 * Real.sin (ω 0 * t) + a₀ 1 * Real.cos (ω 0 * t)) ∧
      0 < a₀ 0 ^ 2 + a₀ 1 ^ 2 ∧
      ∀ (z_x z_f : ℝ → Fin 1 → ℝ),
        (∀ t ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x t + lam₂ • y t) (Ici d) t) →
        (∀ t ∈ Ici d,
          HasDerivWithinAt z_f (-lam₂ • z_f t + lam₂ • delayedNonlin f x u d t) (Ici d) t) →
        (∃ t ∈ Ici d,
          filteredStateOutput lam₂ y z_x z_f t ≠
            (a₀ 0 * Real.sin (ω 0 * (t - d)) + a₀ 1 * Real.cos (ω 0 * (t - d))) •
              Matrix.mulVec (Q 0) (y t)) ∧
        ¬ Tendsto (fun t ↦ filteredStateOutput lam₂ y z_x z_f t -
            (a₀ 0 * Real.sin (ω 0 * (t - d)) + a₀ 1 * Real.cos (ω 0 * (t - d))) •
              Matrix.mulVec (Q 0) (y t)) atTop (𝓝 0) := by
  let Q : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let ω : Fin 1 → ℝ := fun _ ↦ 1
  let θ : Fin 1 → ℝ → ℝ := fun _ t ↦ Real.cos t
  let u : ℝ → ℝ := fun _ ↦ 0
  let f : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let A : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let B : (Fin 1 → ℝ) → ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ Real.exp (Real.sin t)
  let d : ℝ := 2
  let y : ℝ → Fin 1 → ℝ := fun t ↦ x (t - d)
  let C : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let lam₂ : ℝ := 1
  let a₀ : Fin 2 → ℝ := ![0, 1]
  have hsol : IsDelayedPlantSolOn 1 f u Q θ C d x y (Ici 0) := by
    refine ⟨fun t _ ↦ hasDerivWithinAt_pi.mpr fun j ↦ ?_, fun _ _ ↦ by simp [C, y]⟩
    have hsum : (f (x t) (u t) + ∑ i : Fin 1, θ i t • Matrix.mulVec (Q i) (x t)) j =
        Real.exp (Real.sin t) * Real.cos t := by fin_cases j; simp [f, θ, Q, x, mul_comm]
    rw [hsum]; exact (Real.hasDerivAt_sin t).exp.hasDerivWithinAt
  have hC : ∀ s : ℝ, C s = 1 := fun _ ↦ rfl
  refine ⟨f, u, Q, θ, C, d, lam₂, x, y, A, B, ω, 1, a₀, by norm_num, by norm_num, fun _ _ ↦ rfl,
    hsol, ?_, hC, ⟨fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ by simp [Q],
    fun _ ↦ by simp [Q]⟩, ?_, fun _ _ ↦ by simp [f, A, B], fun t ↦ by simp [θ, ω, a₀],
    by norm_num [a₀], ?_⟩
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; exact ⟨by norm_num, 0, 1, fun t ↦ by simp [θ, ω]⟩
  · intro i _ _; fin_cases i; simp [Q, y, x, Matrix.one_mulVec, dotProduct, Real.exp_pos]
  · intro z_x z_f hzx hzf
    let Y := filteredStateOutput lam₂ y z_x z_f
    let g : ℝ → Fin 1 → ℝ := fun t ↦
      (a₀ 0 * Real.sin (ω 0 * (t - d)) + a₀ 1 * Real.cos (ω 0 * (t - d))) •
        Matrix.mulVec (Q 0) (y t)
    have hnot_lim : ¬ Tendsto (fun t ↦ Y t - g t) atTop (𝓝 0) := fun hlim ↦ by
      let ε : ℝ := 1 / (Real.pi + 2)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε (by dsimp [ε]; positivity)
      obtain ⟨m, ht₁_ge_d, ht₁_ge_N⟩ := exists_even_pi_shift_ge d N
      let t₁ : ℝ := d + 2 * (m : ℝ) * Real.pi
      let t₂ : ℝ := t₁ + Real.pi
      have ht₁_le_t₂ : t₁ ≤ t₂ := by dsimp [t₂]; linarith [Real.pi_pos]
      have hY_deriv : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt Y (-(Y s - g s)) (Icc t₁ t₂) s := by
        intro s hs
        have hsd : s ∈ Ici d := le_trans ht₁_ge_d hs.1
        have hd := hasDerivWithinAt_filteredStateOutput
          (hasDerivWithinAt_output_of_sol hsol hC hsd) (hzx s hsd) (hzf s hsd)
        refine (hd.mono (fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ le_trans ht₁_ge_d hτ.1)).congr_deriv ?_
        ext r; fin_cases r; simp [Y, g, lam₂, delayedParam_apply, θ, ω, a₀, Q]; ring
      have hnorm_deriv : ∀ s ∈ Icc t₁ t₂, ‖-(Y s - g s)‖ ≤ ε := fun s hs ↦ by
        rw [norm_neg]; simpa [dist_zero_right] using (hN s (le_trans ht₁_ge_N hs.1)).le
      have hmvt : ‖Y t₂ - Y t₁‖ ≤ ε * Real.pi := by
        have h := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le hY_deriv
          hnorm_deriv (left_mem_Icc.mpr ht₁_le_t₂) (right_mem_Icc.mpr ht₁_le_t₂)
        rwa [show ‖t₂ - t₁‖ = Real.pi by
          simp only [t₂, add_sub_cancel_left, Real.norm_of_nonneg Real.pi_pos.le]] at h
      have hr₁ : ‖Y t₁ - g t₁‖ < ε := by simpa [dist_zero_right] using hN t₁ ht₁_ge_N
      have hr₂ : ‖Y t₂ - g t₂‖ < ε := by
        simpa [dist_zero_right] using hN t₂ (le_trans ht₁_ge_N ht₁_le_t₂)
      have hg_ub : ‖g t₂ - g t₁‖ < 1 := by
        have htri : ‖g t₂ - g t₁‖ ≤ ‖Y t₂ - Y t₁‖ + ‖Y t₂ - g t₂‖ + ‖Y t₁ - g t₁‖ := by
          rw [show g t₂ - g t₁ = (Y t₂ - Y t₁) - (Y t₂ - g t₂) + (Y t₁ - g t₁) by abel]
          linarith [norm_add_le (Y t₂ - Y t₁ - (Y t₂ - g t₂)) (Y t₁ - g t₁),
            norm_sub_le (Y t₂ - Y t₁) (Y t₂ - g t₂)]
        have hε_eq : ε * (Real.pi + 2) = 1 := by dsimp [ε]; field_simp
        linarith
      have hg₁ : g t₁ 0 = 1 := by simp [g, a₀, ω, Q, y, x, t₁, sin_even_mul_pi, cos_even_mul_pi]
      have hg₂ : g t₂ 0 = -1 := by
        have harg : t₂ - d = 2 * (m : ℝ) * Real.pi + Real.pi := by dsimp [t₂, t₁]; ring
        simp [g, a₀, ω, Q, y, x, harg, Real.sin_add_pi, Real.cos_add_pi,
          sin_even_mul_pi, cos_even_mul_pi]
      have hg_lb : (2 : ℝ) ≤ ‖g t₂ - g t₁‖ := by
        have h0 := norm_le_pi_norm (g t₂ - g t₁) 0
        rw [Pi.sub_apply, hg₂, hg₁, Real.norm_eq_abs] at h0; norm_num at h0; exact h0
      linarith
    refine ⟨?_, hnot_lim⟩
    by_contra hall; push Not at hall
    exact hnot_lim (tendsto_const_nhds.congr' ((eventually_ge_atTop d).mono fun t ht ↦ by
      dsimp only; rw [show Y t = g t from hall t ht, sub_self]))

/-- Counterexample for `ifacconf.tex` lines 419–432: on a genuine `2`-dimensional delayed plant
satisfying Assumptions 1–4 with non-diagonal symmetric orthogonal scaled projections
`Q₀ = [[1, 1], [1, 1]]`, `Q₁ = [[1, -1], [-1, 1]]` (`k = 2 > 0`) and nonvanishing harmonic
parameters, at a non-degenerate time `t > d` the `0`-th coordinate of `\sum_j \eta_j(t) Q_j y(t)`
matches neither the literal `ifacconf.tex:428-431` coordinatewise formula nor the typo-corrected
coordinatewise formula `\eta_0(t) (Q_0 y(t))_0`; moreover, for every filtered realization
`(z_x, z_f, \Phi_0)` on `Set.Ici d`, `\mathcal{Y}_0(t) - ((1 / 2) \Phi_0(t) a_0)_0` does not
converge to `0`. -/
theorem exists_counterexample_non_diagonal_Q_lin_reg :
    ∃ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (u : ℝ → ℝ)
      (Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ → ℝ)
      (C : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (d lam₂ t : ℝ) (x y : ℝ → Fin 2 → ℝ)
      (A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (ω a₀ a₁ : Fin 2 → ℝ),
      0 < d ∧ 0 < lam₂ ∧ d < t ∧ (∀ xv uv, f xv uv = 0) ∧
      IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) ∧ IsHarmonicParam ω θ ∧
      (∀ s : ℝ, C s = 1) ∧ IsOrthogonalScaledProjFamily 2 Q ∧
      (∃ i r c : Fin 2, r ≠ c ∧ Q i r c ≠ 0) ∧
      IsQuadFormPositiveOn Q y (Ici d) ∧ IsAffineInStateForm A B f y u x (Ici 0) ∧
      (∀ s : ℝ, θ 0 s = a₀ 0 * Real.sin (ω 0 * s) + a₀ 1 * Real.cos (ω 0 * s)) ∧
      (∀ s : ℝ, θ 1 s = a₁ 0 * Real.sin (ω 1 * s) + a₁ 1 * Real.cos (ω 1 * s)) ∧
      0 < a₀ 0 ^ 2 + a₀ 1 ^ 2 ∧ 0 < a₁ 0 ^ 2 + a₁ 1 ^ 2 ∧
      (∑ j : Fin 2, delayedParam θ d j t • Matrix.mulVec (Q j) (y t)) 0 ≠
        a₀ 0 * (Real.sin (ω 0 * (t - d)) * (Matrix.mulVec (Q 0) (y t) 0)) +
          a₀ 1 * (Real.cos (ω 0 * (t - d)) * (Matrix.mulVec (Q 0) (y t) 1)) ∧
      (∑ j : Fin 2, delayedParam θ d j t • Matrix.mulVec (Q j) (y t)) 0 ≠
        (a₀ 0 * Real.sin (ω 0 * (t - d)) + a₀ 1 * Real.cos (ω 0 * (t - d))) *
          (Matrix.mulVec (Q 0) (y t) 0) ∧
      ∀ (z_x z_f : ℝ → Fin 2 → ℝ) (Φ₀ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ s ∈ Ici d, HasDerivWithinAt z_x (-lam₂ • z_x s + lam₂ • y s) (Ici d) s) →
        (∀ s ∈ Ici d,
          HasDerivWithinAt z_f (-lam₂ • z_f s + lam₂ • delayedNonlin f x u d s) (Ici d) s) →
        (∀ s ∈ Ici d, HasDerivWithinAt Φ₀
          (-lam₂ • Φ₀ s + lam₂ • delayedRegSource Q 2 (fun _ ↦ ω 0) y d 0 s) (Ici d) s) →
        ¬ Tendsto (fun s ↦ filteredStateOutput lam₂ y z_x z_f s 0 -
            ((1 / (2 : ℝ)) • Matrix.mulVec (Φ₀ s) a₀) 0) atTop (𝓝 0) := by
  let Q : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    if i = 0 then Matrix.of ![![1, 1], ![1, 1]] else Matrix.of ![![1, -1], ![-1, 1]]
  let ω : Fin 2 → ℝ := fun _ ↦ 1
  let θ : Fin 2 → ℝ → ℝ := fun i s ↦ if i = 0 then Real.sin s else Real.cos s
  let a₀ : Fin 2 → ℝ := ![1, 0]; let a₁ : Fin 2 → ℝ := ![0, 1]
  let u : ℝ → ℝ := fun _ ↦ 0; let f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let A : (Fin 2 → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 0
  let B : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) := fun _ _ ↦ 0
  let x : ℝ → Fin 2 → ℝ := fun s r ↦
    if r = 0 then Real.exp (-2 * Real.cos s) + Real.exp (2 * Real.sin s)
    else Real.exp (-2 * Real.cos s) - Real.exp (2 * Real.sin s)
  let d : ℝ := 2; let lam₂ : ℝ := 1
  let y : ℝ → Fin 2 → ℝ := fun s ↦ x (s - d)
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hc₀ : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (-2 * Real.cos τ))
      (2 * Real.sin s * Real.exp (-2 * Real.cos s)) s := fun s ↦ by
    convert (((Real.hasDerivAt_cos s).const_mul (-2 : ℝ)).exp) using 1; ring
  have hc₁ : ∀ s : ℝ, HasDerivAt (fun τ ↦ Real.exp (2 * Real.sin τ))
      (2 * Real.cos s * Real.exp (2 * Real.sin s)) s := fun s ↦ by
    convert (((Real.hasDerivAt_sin s).const_mul (2 : ℝ)).exp) using 1; ring
  have hsol : IsDelayedPlantSolOn 2 f u Q θ C d x y (Ici 0) := by
    refine ⟨fun s _ ↦ hasDerivWithinAt_pi.mpr fun r ↦ ?_, fun _ _ ↦ by simp [C, y]⟩
    fin_cases r
    · refine ((hc₀ s).add (hc₁ s)).hasDerivWithinAt.congr_deriv ?_
      simp [f, θ, Q, x, dotProduct, Fin.sum_univ_two]; ring
    · refine ((hc₀ s).sub (hc₁ s)).hasDerivWithinAt.congr_deriv ?_
      simp [f, θ, Q, x, dotProduct, Fin.sum_univ_two]; ring
  have hC : ∀ s : ℝ, C s = 1 := fun _ ↦ rfl
  have hQ₁y : ∀ s : ℝ, (Matrix.mulVec (Q 1) (y s)) 0 = 2 * Real.exp (2 * Real.sin (s - d)) :=
    fun s ↦ by simp [Q, y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hne : (∑ j : Fin 2, delayedParam θ d j (d + Real.pi / 4) •
      Matrix.mulVec (Q j) (y (d + Real.pi / 4))) 0 ≠
      Real.sin (Real.pi / 4) * (Matrix.mulVec (Q 0) (y (d + Real.pi / 4)) 0) := by
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, delayedParam_apply,
      add_sub_cancel_left, θ, ↓reduceIte, h10, hQ₁y, Real.cos_pi_div_four]
    intro heq
    have hpos : 0 < Real.sqrt 2 / 2 * (2 * Real.exp (2 * Real.sin (Real.pi / 4))) := by positivity
    linarith
  refine ⟨f, u, Q, θ, C, d, lam₂, d + Real.pi / 4, x, y, A, B, ω, a₀, a₁, by norm_num,
    by norm_num, by linarith [Real.pi_pos], fun _ _ ↦ rfl, hsol, ?_, hC, ?_,
    ⟨0, 0, 1, by decide, by simp [Q]⟩, ?_, fun _ _ ↦ by simp [f, A, B],
    fun s ↦ by simp [θ, ω, a₀], fun s ↦ by simp [θ, ω, a₁],
    by norm_num [a₀], by norm_num [a₁], by simpa [a₀, ω] using hne, by simpa [a₀, ω] using hne, ?_⟩
  · rw [isHarmonicParam_iff_exists_sin_cos]
    intro i; fin_cases i
    · exact ⟨by norm_num, 1, 0, fun s ↦ by simp [θ, ω]⟩
    · exact ⟨by norm_num, 0, 1, fun s ↦ by simp [θ, ω]⟩
  · refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · ext r c; fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
        simp_all [Q, Matrix.mul_apply, Fin.sum_univ_two]
    · ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;> simp [Q]
    · ext r c; fin_cases i <;> fin_cases r <;> fin_cases c <;>
        simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro i s _
    fin_cases i
    · change 0 < y s ⬝ᵥ Matrix.mulVec (Q 0) (y s)
      have h : y s ⬝ᵥ Matrix.mulVec (Q 0) (y s) = 4 * (Real.exp (-2 * Real.cos (s - d))) ^ 2 := by
        simp [Q, y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [h]; positivity
    · change 0 < y s ⬝ᵥ Matrix.mulVec (Q 1) (y s)
      have h : y s ⬝ᵥ Matrix.mulVec (Q 1) (y s) = 4 * (Real.exp (2 * Real.sin (s - d))) ^ 2 := by
        simp [Q, y, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [h]; positivity
  · intro z_x z_f Φ₀ hzx hzf hΦ hlim
    let D : ℝ → ℝ := fun s ↦
      filteredStateOutput lam₂ y z_x z_f s 0 - ((1 / (2 : ℝ)) • Matrix.mulVec (Φ₀ s) a₀) 0
    let H : ℝ → ℝ := fun s ↦ D s - Real.exp (2 * Real.sin (s - d))
    let ε : ℝ := 1 / (Real.pi / 2 + 2)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε (by dsimp [ε]; positivity)
    obtain ⟨m, ht₁_ge_d, ht₁_ge_N⟩ := exists_even_pi_shift_ge d N
    let t₁ : ℝ := d + 2 * (m : ℝ) * Real.pi
    let t₂ : ℝ := t₁ + Real.pi / 2
    have ht₁_le_t₂ : t₁ ≤ t₂ := by dsimp [t₂]; linarith [Real.pi_pos]
    have hH_deriv : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt H (-D s) (Icc t₁ t₂) s := by
      intro s hs
      have hsd : s ∈ Ici d := le_trans ht₁_ge_d hs.1
      have hY0 := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_filteredStateOutput
        (hasDerivWithinAt_output_of_sol hsol hC hsd) (hzx s hsd) (hzf s hsd))) 0
      have hΦ0 := (hasDerivWithinAt_pi.mp
        ((hasDerivWithinAt_matrix_mulVec_const_right a₀ (hΦ s hsd)).const_smul (1 / (2 : ℝ)))) 0
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (2 * Real.sin (τ - d)))
          (2 * Real.cos (s - d) * Real.exp (2 * Real.sin (s - d))) (Ici d) s := by
        have hsin : HasDerivAt (fun τ : ℝ ↦ 2 * Real.sin (τ - d)) (2 * Real.cos (s - d)) s := by
          simpa using ((Real.hasDerivAt_sin (s - d)).comp s
            ((hasDerivAt_id s).sub_const d)).const_mul (2 : ℝ)
        exact (hsin.exp.congr_deriv (by ring)).hasDerivWithinAt
      refine (((hY0.sub hΦ0).sub hexp).mono
        (fun τ (hτ : τ ∈ Icc t₁ t₂) ↦ le_trans ht₁_ge_d hτ.1)).congr_deriv ?_
      have hreg0 : (Matrix.mulVec (delayedRegSource Q 2 (fun _ ↦ ω 0) y d 0 s) a₀) 0 =
          2 * (Real.sin (s - d) * (Matrix.mulVec (Q 0) (y s)) 0) := by
        simp [delayedRegSource_apply, harmonicBasisFn_apply_zero, a₀, ω, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]; ring
      simp only [D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam₂, Matrix.add_mulVec,
        Matrix.smul_mulVec, hreg0, Fin.sum_univ_two, delayedParam_apply, θ, ↓reduceIte, h10, hQ₁y]
      ring
    have hnorm_deriv : ∀ s ∈ Icc t₁ t₂, ‖-D s‖ ≤ ε := fun s hs ↦ by
      rw [norm_neg]; simpa [D, dist_zero_right] using (hN s (le_trans ht₁_ge_N hs.1)).le
    have hH_diff : |H t₂ - H t₁| ≤ ε * (Real.pi / 2) := by
      have hmvt := (convex_Icc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le hH_deriv
        hnorm_deriv (left_mem_Icc.mpr ht₁_le_t₂) (right_mem_Icc.mpr ht₁_le_t₂)
      have hdist : ‖t₂ - t₁‖ = Real.pi / 2 := by
        have hpos : (0 : ℝ) ≤ Real.pi / 2 := by positivity
        simp only [t₂, add_sub_cancel_left, Real.norm_of_nonneg hpos]
      rwa [Real.norm_eq_abs, hdist] at hmvt
    have hD₁ : |D t₁| < ε := by
      simpa [D, dist_zero_right, Real.norm_eq_abs] using hN t₁ ht₁_ge_N
    have hD₂ : |D t₂| < ε := by
      simpa [D, dist_zero_right, Real.norm_eq_abs] using hN t₂ (le_trans ht₁_ge_N ht₁_le_t₂)
    have hs₁ : Real.sin (t₁ - d) = 0 := by simp [t₁, sin_even_mul_pi]
    have hs₂ : Real.sin (t₂ - d) = 1 := by
      rw [show t₂ - d = 2 * (m : ℝ) * Real.pi + Real.pi / 2 by dsimp [t₂, t₁]; ring,
        Real.sin_add_pi_div_two, cos_even_mul_pi]
    have hH_eq : H t₂ - H t₁ = (D t₂ - D t₁) - (Real.exp 2 - 1) := by simp [H, hs₁, hs₂]; ring
    rw [hH_eq] at hH_diff
    have hexp_ge : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hε_eq : ε * (Real.pi / 2 + 2) = 1 := by dsimp [ε]; field_simp
    linarith [neg_le_abs ((D t₂ - D t₁) - (Real.exp 2 - 1)), le_abs_self (D t₂ - D t₁),
      abs_sub (D t₂) (D t₁)]

/-- Erratum counterexample for `ifacconf.tex` line 456: when `\hat{a}_i` is time-varying and
`d > 0`, the shifted evaluation `\hat{\eta}_i(t + d)` is non-causal and does not equal
`\hat{a}_{i1}(t)\sin(\hat{\omega}_i(t) t) + \hat{a}_{i2}(t)\cos(\hat{\omega}_i(t) t)`. -/
theorem exists_counterexample_noncausal_thetaEst :
    ∃ (a_hat : ℝ → Fin 2 → ℝ) (ω_hat : ℝ → ℝ) (d t : ℝ),
      0 < d ∧ 0 ≤ t ∧
      etaEst a_hat ω_hat d (t + d) ≠ thetaEst a_hat ω_hat t := by
  let a_hat : ℝ → Fin 2 → ℝ := fun s c ↦ if c = 0 then 0 else 1 + Real.exp (-s)
  let ω_hat : ℝ → ℝ := fun _ ↦ 5
  refine ⟨a_hat, ω_hat, 2, 0, by norm_num, le_rfl, ?_⟩
  simp only [etaEst_apply, thetaEst_apply, a_hat, ω_hat, zero_add, sub_self, mul_zero,
    Real.sin_zero, Real.cos_zero, mul_one, neg_zero, Real.exp_zero, zero_add]
  intro h
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h1] at h
  have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end ErrataCounterexamples

end
end Papers.arxiv_2211_08827
