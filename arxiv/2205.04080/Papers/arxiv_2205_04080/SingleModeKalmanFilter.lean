module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04080.KalmanFilter

/-!
# Single-Mode Oscillator Quantum Kalman Filter, Back-Action, and Subsection 5.3 Errata

Formalizes Subsection 5.3 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems:
a tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2205.04080».singleModeOscSLH`, `Papers.«arxiv-2205.04080».singleModeA`,
  `Papers.«arxiv-2205.04080».singleModeB`, `Papers.«arxiv-2205.04080».singleModeC`,
  `Papers.«arxiv-2205.04080».singleModeCov`,
  `Papers.«arxiv-2205.04080».quadMatrices_singleModeOscSLH`.
- `Papers.«arxiv-2205.04080».kalmanGain_singleMode_inl`,
  `Papers.«arxiv-2205.04080».kalmanGain_singleMode_inr`,
  `Papers.«arxiv-2205.04080».singleModeQuadInnovation`,
  `Papers.«arxiv-2205.04080».singleModeUnitInnovation`,
  `Papers.«arxiv-2205.04080».singleModeFilterMeanDiff`,
  `Papers.«arxiv-2205.04080».kalmanFilterMeanDiff_singleModeOscSLH_eq`.
- `Papers.«arxiv-2205.04080».kalmanRiccatiRHS_singleMode_eq`,
  `Papers.«arxiv-2205.04080».kalmanRiccatiRHS_singleMode_entries`,
  `Papers.«arxiv-2205.04080».kalmanRiccatiRHS_singleMode_vacuum_eq_zero`,
  `Papers.«arxiv-2205.04080».SingleModeRiccatiODE`,
  `Papers.«arxiv-2205.04080».SingleModeRiccatiIVP`,
  `Papers.«arxiv-2205.04080».singleModeRiccatiODE_iff_isKalmanRiccatiSolution`,
  `Papers.«arxiv-2205.04080».singleModeRiccatiIVP_vacuum_const`,
  `Papers.«arxiv-2205.04080».singleModeRiccatiODE_zero_detuning_explicit`,
  `Papers.«arxiv-2205.04080».singleMode_zero_detuning_decoupling`,
  `Papers.«arxiv-2205.04080».singleMode_zero_detuning_V2_eq_zero`,
  `Papers.«arxiv-2205.04080».singleMode_nonzero_detuning_backaction`,
  `Papers.«arxiv-2205.04080».singleMode_nonzero_detuning_V2_ne_zero`.
- Source discrepancy counterexamples:
  `Papers.«arxiv-2205.04080».paperKalmanRiccatiRHS_vacuum_ne_zero`,
  `Papers.«arxiv-2205.04080».singleMode_ex_qp_drift_ne_sqrt`,
  `Papers.«arxiv-2205.04080».paperKalmanRiccatiRHS_singleMode_entries`,
  `Papers.«arxiv-2205.04080».singleMode_ex_V_riccati_coeffs_ne`,
  `Papers.«arxiv-2205.04080».singleMode_vacuum_init_cov_ne_one`.

## Source correspondence
Subsection 5.3: `eq:real_sys_2_example`, `eq:ex_q_c`, `eq:ex_p_c`, `eq:Ex_V1`–`eq:Ex_V3`
(lines 1902–1962).

## Formalization notes
In `arXiv:2205.04080v1`, Subsection 5.3 inherits the missing $\sqrt{2}$ normalization from
Theorem 5.1 (`paperKalmanRiccatiRHS_vacuum_ne_zero`) and exhibits three additional discrepancies:
1. Eqs. `(eq:ex_q_c)`–`(eq:ex_p_c)` (lines 1929–1938) write $-\frac{\sqrt{\kappa}}{2}$ in place
   of $-\frac{\kappa}{2}$ in the drift terms (line 1938 switches to $-\frac{\kappa}{2}$ for
   $\pi_t(\mathbf{p})$ while retaining $-\sqrt{\kappa}V_2$ on $\pi_t(\mathbf{q})$ and omitting the
   factor $2$ from $2\sqrt{\kappa}\,V_2$ and $2\kappa\,V_2$; `singleMode_ex_qp_drift_ne_sqrt`).
2. Eqs. `(eq:Ex_V1)`–`(eq:Ex_V3)` (lines 1948–1954) equal the entries of `paperKalmanRiccatiRHS`,
   omitting the factor $2$ in the quadratic terms $-\kappa V_1^2, -\kappa V_1 V_2, -\kappa V_2^2$
   and altering the linear coefficients (`singleMode_ex_V_riccati_coeffs_ne`).
3. Line 1958 states the vacuum initial condition $V_1(0) = V_3(0) = 1$, whereas under the
   quadrature convention $[\mathbf{q}, \mathbf{p}] = \imath$ the Fock vacuum $|0\rangle$ has
   quadrature variances $\frac{1}{2}$ (`singleMode_vacuum_init_cov_ne_one`).
-/

@[expose] public section

namespace Papers.arxiv_2205_04080

open Matrix SymmetricFock
open scoped Matrix ComplexOrder

/-! ### Single-Mode Damped Oscillator Matrices and Kalman Gain -/

/-- Single-mode damped oscillator SLH ($S = 1$, $L = \sqrt{\kappa}\,a$, $H = \omega\,a^\ast a$). -/
noncomputable def singleModeOscSLH (κ ω : ℝ) : BosonicSLH (Fin 1) (Fin 1) (Fin 0) :=
  { Ωminus := (ω : ℂ) • 1, Ωplus := 0, Cminus := (Real.sqrt κ : ℂ) • 1, Cplus := 0, S := 1, K := 0
    hΩminus := by change ((ω : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = _; simp
    hΩplus := transpose_zero, hS_mul := by simp, hS_conj_mul := by simp }

/-- Real quadrature drift matrix $\mathbb{A} = [[-\kappa/2, \omega], [-\omega, -\kappa/2]]$. -/
noncomputable def singleModeA (κ ω : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (-(κ / 2) • 1) (ω • 1) ((-ω) • 1) (-(κ / 2) • 1)

/-- Real quadrature input matrix $\mathbb{B} = -\sqrt{\kappa}\,I_2$. -/
noncomputable def singleModeB (κ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  (-Real.sqrt κ) • 1

/-- Real quadrature output matrix $\mathbb{C} = \sqrt{\kappa}\,I_2$. -/
noncomputable def singleModeC (κ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Real.sqrt κ • 1

/-- Symmetric $2 \times 2$ covariance matrix $V = [[V_1, V_2], [V_2, V_3]]$. -/
def singleModeCov (V₁ V₂ V₃ : ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  fromBlocks (V₁ • 1) (V₂ • 1) (V₂ • 1) (V₃ • 1)

/-- Real quadrature matrices of `singleModeOscSLH κ ω` for $\kappa \ge 0$. -/
theorem quadMatrices_singleModeOscSLH {κ : ℝ} (hκ : 0 ≤ κ) (ω : ℝ) :
    quadD (singleModeOscSLH κ ω) = 1 ∧
      quadC (singleModeOscSLH κ ω) = (singleModeC κ).map Complex.ofReal ∧
      quadB (singleModeOscSLH κ ω) = (singleModeB κ).map Complex.ofReal ∧
      quadA (singleModeOscSLH κ ω) = (singleModeA κ ω).map Complex.ofReal := by
  have hD : quadD (singleModeOscSLH κ ω) = 1 := by
    rw [quadD_eq_fromBlocks, singleModeOscSLH]; ext (i | i) (j | j) <;> fin_cases i <;>
      fin_cases j <;> simp
  have hC : quadC (singleModeOscSLH κ ω) = (singleModeC κ).map Complex.ofReal := by
    rw [quadC_eq_fromBlocks, singleModeOscSLH, singleModeC]; ext (i | i) (j | j) <;>
      fin_cases i <;> fin_cases j <;> simp
  have hB : quadB (singleModeOscSLH κ ω) = (singleModeB κ).map Complex.ofReal := by
    rw [quadB_eq, hD, Matrix.mul_one, hC, ← map_ofReal_realSharpAdjoint, singleModeC,
      realSharpAdjoint_smul, realSharpAdjoint_one, singleModeB]; ext (i | i) (j | j) <;> simp
  have hH : quadH (singleModeOscSLH κ ω) = (ω : ℂ) • 1 := by
    change quadratureUnitary (Fin 1) * omegaMat (singleModeOscSLH κ ω) *
      (quadratureUnitary (Fin 1))ᴴ = (ω : ℂ) • 1
    rw [omegaMat_def, singleModeOscSLH, quadratureUnitary_doubledUp_conjTranspose]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
  have hsq : (Real.sqrt κ : ℂ) * (Real.sqrt κ : ℂ) = (κ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hκ
  refine ⟨hD, hC, hB, ?_⟩; rw [quadA_eq, hH, hC, ← map_ofReal_realSharpAdjoint, singleModeC,
    realSharpAdjoint_smul, realSharpAdjoint_one, singleModeA]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [jSymp_def, Matrix.mul_apply, Fintype.sum_sum_type, hsq] <;> ring

/-- Position-channel Kalman gain entry $\sqrt{2\kappa}(V_1 - \frac{1}{2})$. -/
theorem kalmanGain_singleMode_inl (κ V₁ V₂ V₃ : ℝ) :
    kalmanGain (singleModeCov V₁ V₂ V₃) (singleModeC κ) (singleModeB κ) (Sum.inl 0) 0 =
      Real.sqrt 2 * Real.sqrt κ * (V₁ - 1 / 2) := by
  have h2 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 * (1 / 2) := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 from Real.sqrt_ne_zero'.mpr (by norm_num)]; linarith
  simp only [kalmanGain_def, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Fin.sum_univ_one, singleModeCov, singleModeC, singleModeB,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, transpose_apply, kalmanC1_apply, kalmanM_apply,
    Matrix.one_apply, smul_eq_mul, Sum.inl_ne_inr, ↓reduceIte, mul_one, mul_zero, add_zero,
    mul_neg, h2]; ring

/-- Momentum-channel Kalman gain entry $\sqrt{2\kappa}\,V_2$. -/
theorem kalmanGain_singleMode_inr (κ V₁ V₂ V₃ : ℝ) :
    kalmanGain (singleModeCov V₁ V₂ V₃) (singleModeC κ) (singleModeB κ) (Sum.inr 0) 0 =
      Real.sqrt 2 * Real.sqrt κ * V₂ := by
  simp [kalmanGain_def, Matrix.mul_apply, Fintype.sum_sum_type, singleModeCov, singleModeC,
    singleModeB]; ring

/-! ### Repaired Conditional Mean Filter Equations (`eq:ex_q_c`, `eq:ex_p_c`) -/

/-- Single-mode quadrature innovation $d\nu_q = d\mathbf{Q}_{\mathrm{out}} -
\sqrt{\kappa}\,\pi_t(\mathbf{q})\,dt$. -/
noncomputable def singleModeQuadInnovation (κ πq dQout dt : ℝ) : ℝ :=
  dQout - Real.sqrt κ * πq * dt

/-- Repaired unit-variance innovation $d\tilde{\nu} = \sqrt{2}\,(d\mathbf{Q}_{\mathrm{out}} -
\sqrt{\kappa}\,\pi_t(\mathbf{q})\,dt)$. -/
noncomputable def singleModeUnitInnovation (κ πq dQout dt : ℝ) : ℝ :=
  Real.sqrt 2 * singleModeQuadInnovation κ πq dQout dt

/-- Repaired conditional position filter increment (`eq:ex_q_c`):
$((\frac{\kappa}{2} - 2\kappa V_1)\pi_q + \omega\pi_p)\,dt + 2\sqrt{\kappa}(V_1 -
\frac{1}{2})\,d\mathbf{Q}_{\mathrm{out}}$. -/
noncomputable def singleModeMeanQCoeff (κ ω V₁ πq πp dt dQout : ℝ) : ℝ :=
  ((κ / 2 - 2 * κ * V₁) * πq + ω * πp) * dt + 2 * Real.sqrt κ * (V₁ - 1 / 2) * dQout

/-- Repaired conditional momentum filter increment (`eq:ex_p_c`):
$(-(\omega + 2\kappa V_2)\pi_q - \frac{\kappa}{2}\pi_p)\,dt +
2\sqrt{\kappa}\,V_2\,d\mathbf{Q}_{\mathrm{out}}$. -/
noncomputable def singleModeMeanPCoeff (κ ω V₂ πq πp dt dQout : ℝ) : ℝ :=
  (-(ω + 2 * κ * V₂) * πq - (κ / 2) * πp) * dt + 2 * Real.sqrt κ * V₂ * dQout

/-- Combined repaired single-mode conditional mean filter increment vector
$[d\pi_t(\mathbf{q}), d\pi_t(\mathbf{p})]^\top$. -/
noncomputable def singleModeFilterMeanDiff (κ ω V₁ V₂ πq πp dt dQout : ℝ) :
    Fin 1 ⊕ Fin 1 → ℝ :=
  Sum.elim (fun _ ↦ singleModeMeanQCoeff κ ω V₁ πq πp dt dQout)
    (fun _ ↦ singleModeMeanPCoeff κ ω V₂ πq πp dt dQout)

/-- Exact identification of `kalmanFilterMeanDiff (singleModeOscSLH κ ω)` driven by
`singleModeUnitInnovation` with both the innovation form and `dQout`-expanded form
`singleModeFilterMeanDiff` for all $\kappa \ge 0$. -/
theorem kalmanFilterMeanDiff_singleModeOscSLH_eq {κ : ℝ} (hκ : 0 ≤ κ) (ω V₁ V₂ V₃ πq πp dt
    dQout : ℝ) :
    let mean : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ ↦ (πq : ℂ)) (fun _ ↦ (πp : ℂ))
    let dν : Fin 1 → ℝ := fun _ ↦ singleModeUnitInnovation κ πq dQout dt
    let diff := kalmanFilterMeanDiff (singleModeOscSLH κ ω) (singleModeCov V₁ V₂ V₃)
      mean 0 dt dν
    (diff (Sum.inl 0) = ((((-(κ / 2) * πq + ω * πp) * dt +
        2 * Real.sqrt κ * (V₁ - 1 / 2) * singleModeQuadInnovation κ πq dQout dt) : ℝ) : ℂ) ∧
      diff (Sum.inr 0) = ((((-ω * πq - (κ / 2) * πp) * dt +
        2 * Real.sqrt κ * V₂ * singleModeQuadInnovation κ πq dQout dt) : ℝ) : ℂ)) ∧
      ∀ i, diff i = (singleModeFilterMeanDiff κ ω V₁ V₂ πq πp dt dQout i : ℂ) := by
  have hm := quadMatrices_singleModeOscSLH hκ ω
  have hC : (quadC (singleModeOscSLH κ ω)).map Complex.re = singleModeC κ := by
    rw [hm.2.1]; ext i j; simp
  have hB : (quadB (singleModeOscSLH κ ω)).map Complex.re = singleModeB κ := by
    rw [hm.2.2.1]; ext i j; simp
  have hE : quadE (singleModeOscSLH κ ω) = 0 := by
    ext i j; rcases j with j | j <;> exact Fin.elim0 j
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  have hsqκ : (Real.sqrt κ : ℂ) * (Real.sqrt κ : ℂ) = (κ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hκ
  have hq : kalmanFilterMeanDiff (singleModeOscSLH κ ω) (singleModeCov V₁ V₂ V₃)
      (Sum.elim (fun _ ↦ (πq : ℂ)) (fun _ ↦ (πp : ℂ))) 0 dt
      (fun _ ↦ singleModeUnitInnovation κ πq dQout dt) (Sum.inl 0) =
      ((((-(κ / 2) * πq + ω * πp) * dt +
        2 * Real.sqrt κ * (V₁ - 1 / 2) * singleModeQuadInnovation κ πq dQout dt) : ℝ) : ℂ) := by
    simp only [kalmanFilterMeanDiff_def, kalmanFilterMeanDrift_def, kalmanFilterMeanGain_def, hC,
      hB, hE, hm.2.2.2, zero_mulVec, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.map_apply,
      singleModeA, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, mul_one, Sum.elim_inl, Sum.elim_inr, kalmanGain_singleMode_inl,
      singleModeUnitInnovation]
    push_cast
    linear_combination ((Real.sqrt κ : ℂ) * ((V₁ : ℂ) - 1 / 2) *
      (singleModeQuadInnovation κ πq dQout dt : ℂ)) * hsq2
  have hp : kalmanFilterMeanDiff (singleModeOscSLH κ ω) (singleModeCov V₁ V₂ V₃)
      (Sum.elim (fun _ ↦ (πq : ℂ)) (fun _ ↦ (πp : ℂ))) 0 dt
      (fun _ ↦ singleModeUnitInnovation κ πq dQout dt) (Sum.inr 0) =
      ((((-ω * πq - (κ / 2) * πp) * dt +
        2 * Real.sqrt κ * V₂ * singleModeQuadInnovation κ πq dQout dt) : ℝ) : ℂ) := by
    simp only [kalmanFilterMeanDiff_def, kalmanFilterMeanDrift_def, kalmanFilterMeanGain_def, hC,
      hB, hE, hm.2.2.2, zero_mulVec, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.map_apply,
      singleModeA, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, mul_one, Sum.elim_inl, Sum.elim_inr, kalmanGain_singleMode_inr,
      singleModeUnitInnovation]
    push_cast
    linear_combination ((Real.sqrt κ : ℂ) * (V₂ : ℂ) *
      (singleModeQuadInnovation κ πq dQout dt : ℂ)) * hsq2
  refine ⟨⟨hq, hp⟩, fun i ↦ ?_⟩
  rcases i with i | i <;> rw [Subsingleton.elim i 0]
  · rw [hq]; simp only [singleModeFilterMeanDiff, Sum.elim_inl, singleModeMeanQCoeff,
      singleModeQuadInnovation]
    push_cast; linear_combination -(2 * (V₁ : ℂ) - 1) * (πq : ℂ) * (dt : ℂ) * hsqκ
  · rw [hp]; simp only [singleModeFilterMeanDiff, Sum.elim_inr, singleModeMeanPCoeff,
      singleModeQuadInnovation]
    push_cast; linear_combination -(2 * (V₂ : ℂ)) * (πq : ℂ) * (dt : ℂ) * hsqκ

/-- When $V_2 = 0$, `singleModeMeanPCoeff` has zero measurement gain on
$d\mathbf{Q}_{\mathrm{out}}$, and when $\omega = 0$ as well, it simplifies to
$-\frac{\kappa}{2}\pi_p\,dt$. -/
theorem singleModeMeanPCoeff_zero_of_V2_zero (κ ω πq πp dt dQout : ℝ) :
    singleModeMeanPCoeff κ ω 0 πq πp dt dQout = (-ω * πq - (κ / 2) * πp) * dt ∧
      singleModeMeanPCoeff κ 0 0 πq πp dt dQout = -(κ / 2) * πp * dt := by
  simp only [singleModeMeanPCoeff]; exact ⟨by ring, by ring⟩

/-- Exponential decay of the decoupled momentum conditional mean $\pi_t(\mathbf{p}) =
\pi_0(\mathbf{p}) e^{-\kappa t / 2}$ solving $\dot{\pi}_t(\mathbf{p}) =
-\frac{\kappa}{2}\pi_t(\mathbf{p})$ when $\omega = 0$ and $V_2 \equiv 0$. -/
theorem hasDerivAt_singleMode_zero_detuning_mom_mean (κ πp₀ t : ℝ) :
    HasDerivAt (fun s ↦ πp₀ * Real.exp (-(κ / 2) * s))
      (-(κ / 2) * (πp₀ * Real.exp (-(κ / 2) * t))) t := by
  have h1 : HasDerivAt (fun s ↦ -(κ / 2) * s) (-(κ / 2)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(κ / 2))
  exact (h1.exp.const_mul πp₀).congr_deriv (by ring)

/-! ### Single-Mode Riccati ODE, Time-Dependent Back-Action, and Decoupling -/

/-- Repaired $2 \times 2$ Riccati ODE matrix for the single-mode damped oscillator. -/
theorem kalmanRiccatiRHS_singleMode_eq {κ : ℝ} (hκ : 0 ≤ κ) (ω V₁ V₂ V₃ : ℝ) :
    kalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ) (singleModeCov V₁ V₂ V₃) =
      singleModeCov (κ * V₁ + 2 * ω * V₂ - 2 * κ * V₁ ^ 2) (-ω * (V₁ - V₃) - 2 * κ * V₁ * V₂)
        (κ / 2 - 2 * ω * V₂ - κ * V₃ - 2 * κ * V₂ ^ 2) := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqκ : (Real.sqrt κ) ^ 2 = κ := Real.sq_sqrt hκ
  let K := kalmanGain (singleModeCov V₁ V₂ V₃) (singleModeC κ) (singleModeB κ)
  have hGG : K * Kᵀ =
      singleModeCov (2 * κ * (V₁ - 1 / 2) ^ 2) (2 * κ * (V₁ - 1 / 2) * V₂) (2 * κ * V₂ ^ 2) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      (simp only [K, Matrix.mul_apply, Fin.sum_univ_one, Fin.zero_eta, transpose_apply,
         kalmanGain_singleMode_inl, kalmanGain_singleMode_inr]; simp [singleModeCov]) <;>
      ring_nf <;> rw [hsq2, hsqκ] <;> ring
  rw [kalmanRiccatiRHS_def, hGG]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [singleModeA, singleModeB, singleModeCov, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    [linear_combination (1 / 2 : ℝ) * hsqκ; ring; ring; linear_combination (1 / 2 : ℝ) * hsqκ]

/-- Entrywise repaired Riccati ODEs $(\dot{V}_1, \dot{V}_2, \dot{V}_3)$ for the oscillator. -/
theorem kalmanRiccatiRHS_singleMode_entries {κ : ℝ} (hκ : 0 ≤ κ) (ω V₁ V₂ V₃ : ℝ) :
    let R := kalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ)
      (singleModeCov V₁ V₂ V₃)
    R (Sum.inl 0) (Sum.inl 0) = κ * V₁ + 2 * ω * V₂ - 2 * κ * V₁ ^ 2 ∧
      R (Sum.inl 0) (Sum.inr 0) = -ω * (V₁ - V₃) - 2 * κ * V₁ * V₂ ∧
      R (Sum.inr 0) (Sum.inr 0) = κ / 2 - 2 * ω * V₂ - κ * V₃ - 2 * κ * V₂ ^ 2 := by
  dsimp only; rw [kalmanRiccatiRHS_singleMode_eq hκ]; simp [singleModeCov]

/-- Vacuum dark-state stationarity at $V_{\mathrm{vac}} = \frac{1}{2} I_2$. -/
theorem kalmanRiccatiRHS_singleMode_vacuum_eq_zero {κ : ℝ} (hκ : 0 ≤ κ) (ω : ℝ) :
    kalmanGain ((1 / 2 : ℝ) • 1) (singleModeC κ) (singleModeB κ) = 0 ∧
      kalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ) ((1 / 2 : ℝ) • 1) = 0 := by
  have hcov : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
      singleModeCov (1 / 2) 0 (1 / 2) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [singleModeCov]
  rw [hcov, kalmanRiccatiRHS_singleMode_eq hκ]; refine ⟨?_, ?_⟩
  · ext (i | i) k <;> fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Matrix.zero_apply,
      kalmanGain_singleMode_inl, kalmanGain_singleMode_inr] <;> ring
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [singleModeCov] <;> ring

/-- Repaired time-dependent differential Riccati system (`eq:Ex_V1`–`eq:Ex_V3`) on $[0, \infty)$
for the single-mode damped oscillator covariance entries $(V_1, V_2, V_3)$. -/
structure SingleModeRiccatiODE (κ ω : ℝ) (V₁ V₂ V₃ : ℝ → ℝ) : Prop where
  /-- Differential equation for the position variance $V_1(t)$. -/
  hV₁_deriv : ∀ t ≥ 0, HasDerivAt V₁ (κ * V₁ t + 2 * ω * V₂ t - 2 * κ * V₁ t ^ 2) t
  /-- Differential equation for the cross-covariance $V_2(t)$. -/
  hV₂_deriv : ∀ t ≥ 0, HasDerivAt V₂ (-ω * (V₁ t - V₃ t) - 2 * κ * V₁ t * V₂ t) t
  /-- Differential equation for the momentum variance $V_3(t)$. -/
  hV₃_deriv : ∀ t ≥ 0, HasDerivAt V₃ (κ / 2 - 2 * ω * V₂ t - κ * V₃ t - 2 * κ * V₂ t ^ 2) t

/-- Vacuum initial-value problem for the repaired single-mode Riccati ODEs (`eq:Ex_V1`–`eq:Ex_V3`)
with physical vacuum initial covariance $V_1(0) = V_3(0) = \frac{1}{2}$, $V_2(0) = 0$. -/
structure SingleModeRiccatiIVP (κ ω : ℝ) (V₁ V₂ V₃ : ℝ → ℝ) : Prop
    extends SingleModeRiccatiODE κ ω V₁ V₂ V₃ where
  /-- Initial vacuum position variance $V_1(0) = \frac{1}{2}$. -/
  hV₁_zero : V₁ 0 = 1 / 2
  /-- Initial vacuum cross-covariance $V_2(0) = 0$. -/
  hV₂_zero : V₂ 0 = 0
  /-- Initial vacuum momentum variance $V_3(0) = \frac{1}{2}$. -/
  hV₃_zero : V₃ 0 = 1 / 2

section SingleModeTimeDependent

private lemma hasDerivAt_matrix_iff {m n R : Type*} [AddCommGroup R] [Module ℝ R]
    [TopologicalSpace R] [ContinuousSMul ℝ R] {f : ℝ → Matrix m n R} {f' : Matrix m n R}
    {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t := by
  change HasFDerivAtFilter (fun s ↦ (f s : m → n → R))
      (ContinuousLinearMap.toSpanSingleton ℝ (f' : m → n → R)) (nhds t ×ˢ pure t) ↔
    ∀ i j, HasFDerivAtFilter (fun s ↦ f s i j)
      (ContinuousLinearMap.toSpanSingleton ℝ (f' i j)) (nhds t ×ˢ pure t)
  simp only [hasFDerivAtFilter_iff_isLittleOTVS]
  exact Asymptotics.isLittleOTVS_pi.trans (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi)

/-- Equivalence between `SingleModeRiccatiODE κ ω V₁ V₂ V₃` and the matrix Riccati equation
`IsKalmanRiccatiSolution (singleModeOscSLH κ ω) (fun t ↦ singleModeCov (V₁ t) (V₂ t) (V₃ t))`
for all $\kappa \ge 0$. -/
theorem singleModeRiccatiODE_iff_isKalmanRiccatiSolution {κ : ℝ} (hκ : 0 ≤ κ) (ω : ℝ)
    (V₁ V₂ V₃ : ℝ → ℝ) :
    SingleModeRiccatiODE κ ω V₁ V₂ V₃ ↔
      IsKalmanRiccatiSolution (singleModeOscSLH κ ω)
        (fun t ↦ singleModeCov (V₁ t) (V₂ t) (V₃ t)) := by
  have hm := quadMatrices_singleModeOscSLH hκ ω
  have hA : (quadA (singleModeOscSLH κ ω)).map Complex.re = singleModeA κ ω := by
    rw [hm.2.2.2]; ext i j; simp
  have hB : (quadB (singleModeOscSLH κ ω)).map Complex.re = singleModeB κ := by
    rw [hm.2.2.1]; ext i j; simp
  have hC : (quadC (singleModeOscSLH κ ω)).map Complex.re = singleModeC κ := by
    rw [hm.2.1]; ext i j; simp
  constructor
  · intro hODE
    refine ⟨fun t _ ↦ ?_, fun t ht ↦ ?_⟩
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [singleModeCov]
    · rw [hA, hB, hC, kalmanRiccatiRHS_singleMode_eq hκ, hasDerivAt_matrix_iff]
      rintro (i | i) (j | j) <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      · simpa only [singleModeCov, fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one] using hODE.hV₁_deriv t ht
      · simpa only [singleModeCov, fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one] using hODE.hV₂_deriv t ht
      · simpa only [singleModeCov, fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one] using hODE.hV₂_deriv t ht
      · simpa only [singleModeCov, fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one] using hODE.hV₃_deriv t ht
  · intro hSol
    refine ⟨?_, ?_, ?_⟩ <;> intro t ht <;>
      have hd := hasDerivAt_matrix_iff.mp (hSol.2 t ht) <;>
      rw [hA, hB, hC, kalmanRiccatiRHS_singleMode_eq hκ] at hd
    · simpa [singleModeCov] using hd (Sum.inl 0) (Sum.inl 0)
    · simpa [singleModeCov] using hd (Sum.inl 0) (Sum.inr 0)
    · simpa [singleModeCov] using hd (Sum.inr 0) (Sum.inr 0)

/-- Exact stationary vacuum solution $(V_1, V_2, V_3) \equiv (\frac{1}{2}, 0, \frac{1}{2})$ of
`SingleModeRiccatiIVP` for any $\kappa, \omega \in \mathbb{R}$. -/
theorem singleModeRiccatiIVP_vacuum_const (κ ω : ℝ) :
    SingleModeRiccatiIVP κ ω (fun _ ↦ 1 / 2) (fun _ ↦ 0) (fun _ ↦ 1 / 2) where
  hV₁_deriv t _ := (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv (by ring)
  hV₂_deriv t _ := (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  hV₃_deriv t _ := (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv (by ring)
  hV₁_zero := rfl
  hV₂_zero := rfl
  hV₃_zero := rfl

/-- Stationary vacuum solution `IsKalmanRiccatiSolution` for `singleModeOscSLH κ ω`. -/
theorem isKalmanRiccatiSolution_singleMode_vacuum {κ : ℝ} (hκ : 0 ≤ κ) (ω : ℝ) :
    IsKalmanRiccatiSolution (singleModeOscSLH κ ω)
      (fun _ ↦ ((1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ))) := by
  have hcov : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) =
      singleModeCov (1 / 2) 0 (1 / 2) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [singleModeCov]
  rw [hcov]
  exact (singleModeRiccatiODE_iff_isKalmanRiccatiSolution hκ ω _ _ _).mp
    (singleModeRiccatiIVP_vacuum_const κ ω).toSingleModeRiccatiODE

/-- Non-vacuum explicit time-varying solution at $\omega = 0$ ($\kappa \ge 0$) starting from
$V_1(0) = 1$, $V_2(0) = 0$, $V_3(0) = 2$ and satisfying `IsKalmanRiccatiSolution`. -/
theorem singleModeRiccatiODE_zero_detuning_explicit {κ : ℝ} (hκ : 0 ≤ κ) :
    let V₁ : ℝ → ℝ := fun t ↦ (2 - Real.exp (-κ * t))⁻¹
    let V₂ : ℝ → ℝ := fun _ ↦ 0
    let V₃ : ℝ → ℝ := fun t ↦ 1 / 2 + (3 / 2) * Real.exp (-κ * t)
    SingleModeRiccatiODE κ 0 V₁ V₂ V₃ ∧
      IsKalmanRiccatiSolution (singleModeOscSLH κ 0)
        (fun t ↦ singleModeCov (V₁ t) (V₂ t) (V₃ t)) ∧
      V₁ 0 = 1 ∧ V₂ 0 = 0 ∧ V₃ 0 = 2 := by
  intro V₁ V₂ V₃
  have hODE : SingleModeRiccatiODE κ 0 V₁ V₂ V₃ :=
    { hV₁_deriv := fun t ht ↦ by
        have hne : 2 - Real.exp (-κ * t) ≠ 0 := by
          have hexp : Real.exp (-κ * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hκ ht))
          linarith
        have hlin : HasDerivAt (fun s ↦ -κ * s) (-κ) t := by
          simpa using (hasDerivAt_id t).const_mul (-κ)
        have hden : HasDerivAt (fun s ↦ 2 - Real.exp (-κ * s)) (κ * Real.exp (-κ * t)) t :=
          ((hasDerivAt_const t (2 : ℝ)).sub hlin.exp).congr_deriv (by simp [neg_mul]; ring)
        have hinv := hden.inv hne
        refine hinv.congr_deriv ?_
        have hne' : 2 - Real.exp (-(κ * t)) ≠ 0 := by simpa [neg_mul] using hne
        simp only [V₁, V₂, neg_mul]
        field_simp [hne']; ring
      hV₂_deriv := fun t _ ↦ by
        simpa [V₂] using hasDerivAt_const t (0 : ℝ)
      hV₃_deriv := fun t _ ↦ by
        have hlin : HasDerivAt (fun s ↦ -κ * s) (-κ) t := by
          simpa using (hasDerivAt_id t).const_mul (-κ)
        have hd := (hasDerivAt_const t (1 / 2 : ℝ)).add (hlin.exp.const_mul (3 / 2 : ℝ))
        refine hd.congr_deriv ?_
        dsimp only [V₂, V₃]; ring }
  refine ⟨hODE, (singleModeRiccatiODE_iff_isKalmanRiccatiSolution hκ 0 V₁ V₂ V₃).mp hODE,
    by norm_num [V₁], rfl, by norm_num [V₃]⟩

end SingleModeTimeDependent

/-- Zero-detuning ($\omega = 0$) decoupling of $\dot{V}_2$ and momentum gain at $V_2 = 0$. -/
theorem singleMode_zero_detuning_decoupling {κ : ℝ} (hκ : 0 ≤ κ) (V₁ V₃ : ℝ) :
    kalmanRiccatiRHS (singleModeA κ 0) (singleModeB κ) (singleModeC κ) (singleModeCov V₁ 0 V₃)
      (Sum.inl 0) (Sum.inr 0) = 0 ∧
      kalmanGain (singleModeCov V₁ 0 V₃) (singleModeC κ) (singleModeB κ) (Sum.inr 0) 0 = 0 := by
  rw [(kalmanRiccatiRHS_singleMode_entries hκ 0 V₁ 0 V₃).2.1, kalmanGain_singleMode_inr]
  exact ⟨by ring, by ring⟩

/-- Time-dependent zero-detuning ($\omega = 0$) uniqueness: for any solution $(V_1, V_2, V_3)$ of
`SingleModeRiccatiODE κ 0` on $[0, \infty)$ with $V_2(0) = 0$, $V_2(t) = 0$ for all $t \ge 0$
(proved via the integrating factor $V_2(t)\exp(2\kappa \int_0^t V_1(s)\,ds)$). -/
theorem singleMode_zero_detuning_V2_eq_zero {κ : ℝ} {V₁ V₂ V₃ : ℝ → ℝ}
    (hODE : SingleModeRiccatiODE κ 0 V₁ V₂ V₃) (hV₂0 : V₂ 0 = 0) :
    ∀ t ≥ 0, V₂ t = 0 := by
  intro t ht
  have hcont₁ : ContinuousOn V₁ (Set.Ici 0) := fun x hx ↦
    (hODE.hV₁_deriv x hx).continuousAt.continuousWithinAt
  let f : ℝ → ℝ := fun s ↦ 2 * κ * V₁ (max 0 s)
  have hcont_f : Continuous f := continuous_const.mul
    (hcont₁.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _)
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f s
  have hF_deriv : ∀ x ≥ 0, HasDerivAt F (2 * κ * V₁ x) x := fun x hx ↦ by
    simpa [F, f, max_eq_right hx] using (hcont_f.integral_hasStrictDerivAt 0 x).hasDerivAt
  let u : ℝ → ℝ := fun x ↦ V₂ x * Real.exp (F x)
  have hu_deriv : ∀ x ≥ 0, HasDerivAt u 0 x := fun x hx ↦ by
    refine ((hODE.hV₂_deriv x hx).mul (hF_deriv x hx).exp).congr_deriv ?_
    ring
  have hu_cont : ContinuousOn u (Set.Icc 0 t) := fun x hx ↦
    (hu_deriv x hx.1).continuousAt.continuousWithinAt
  have hu_const := constant_of_has_deriv_right_zero hu_cont
    (fun x hx ↦ (hu_deriv x hx.1).hasDerivWithinAt) t (Set.right_mem_Icc.mpr ht)
  have hu0 : u 0 = 0 := by simp [u, hV₂0]
  rw [hu0] at hu_const
  exact (mul_eq_zero.mp hu_const).resolve_right (Real.exp_ne_zero _)

/-- Nonzero-detuning ($\omega \neq 0$) quantum measurement back-action when $V_1 \neq V_3$. -/
theorem singleMode_nonzero_detuning_backaction {κ : ℝ} (hκ : 0 < κ) {ω V₁ V₃ : ℝ}
    (hω : ω ≠ 0) (hV : V₁ ≠ V₃) :
    kalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ) (singleModeCov V₁ 0 V₃)
      (Sum.inl 0) (Sum.inr 0) ≠ 0 ∧ ∀ V₂ : ℝ, V₂ ≠ 0 →
        kalmanGain (singleModeCov V₁ V₂ V₃) (singleModeC κ) (singleModeB κ) (Sum.inr 0) 0 ≠ 0 := by
  refine ⟨?_, fun V₂ hV₂ ↦ ?_⟩
  · rw [(kalmanRiccatiRHS_singleMode_entries hκ.le ω V₁ 0 V₃).2.1, mul_zero, sub_zero, neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero hω (sub_ne_zero.mpr hV))
  · rw [kalmanGain_singleMode_inr]
    exact mul_ne_zero (mul_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
      (Real.sqrt_ne_zero'.mpr hκ)) hV₂

/-- Time-dependent nonzero-detuning ($\omega \neq 0$) back-action: if $V_2(0) = 0$ and
$V_1(0) \neq V_3(0)$, then any solution of `SingleModeRiccatiODE κ ω` immediately generates
$V_2(t) \neq 0$ in every right neighborhood $(0, \varepsilon)$. -/
theorem singleMode_nonzero_detuning_V2_ne_zero {κ ω : ℝ} {V₁ V₂ V₃ : ℝ → ℝ}
    (hODE : SingleModeRiccatiODE κ ω V₁ V₂ V₃) (hω : ω ≠ 0) (hV₂0 : V₂ 0 = 0)
    (hV13 : V₁ 0 ≠ V₃ 0) {ε : ℝ} (hε : 0 < ε) : ∃ t ∈ Set.Ioo 0 ε, V₂ t ≠ 0 := by
  classical
  by_contra hnone
  simp only [not_exists, not_and, not_not] at hnone
  have hd := hODE.hV₂_deriv 0 le_rfl
  rw [hV₂0, mul_zero, sub_zero] at hd
  have htend0 : Filter.Tendsto (fun s ↦ s⁻¹ • (V₂ (0 + s) - V₂ 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs
    simp [zero_add, hnone s hs, hV₂0]
  have heq : (-ω * (V₁ 0 - V₃ 0) : ℝ) = 0 :=
    tendsto_nhds_unique hd.tendsto_slope_zero_right htend0
  exact (mul_ne_zero (neg_ne_zero.mpr hω) (sub_ne_zero.mpr hV13)) heq

/-! ### Subsection 5.3 Source Discrepancy Counterexamples (`ZD22_ARC_may25.tex:1927–1958`) -/

/-- Vacuum cavity counterexample: `paperKalmanRiccatiRHS` is nonzero at $\frac{1}{2} I_2$. -/
theorem paperKalmanRiccatiRHS_vacuum_ne_zero :
    paperKalmanRiccatiRHS (singleModeA 1 0) (singleModeB 1) (singleModeC 1) ((1 / 2 : ℝ) • 1)
        (Sum.inl 0) (Sum.inl 0) = -(3 / 4 - Real.sqrt 2 / 2) ∧
      paperKalmanRiccatiRHS (singleModeA 1 0) (singleModeB 1) (singleModeC 1) ((1 / 2 : ℝ) • 1)
        (Sum.inl 0) (Sum.inl 0) ≠ 0 := by
  have h2 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 from Real.sqrt_ne_zero'.mpr (by norm_num)]; linarith
  have heq : paperKalmanRiccatiRHS (singleModeA 1 0) (singleModeB 1) (singleModeC 1)
      ((1 / 2 : ℝ) • 1) (Sum.inl 0) (Sum.inl 0) = -(3 / 4 - Real.sqrt 2 / 2) := by
    simp only [paperKalmanRiccatiRHS_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_apply, kalmanC1_apply,
      kalmanM_apply, singleModeA, singleModeB, singleModeC, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      Matrix.one_apply, smul_eq_mul, Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte, Real.sqrt_one, h2]
    linear_combination -(1 / 4 : ℝ) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlt : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨heq, by rw [heq]; linarith⟩

/-- Displayed innovation form of Eq. `(eq:ex_q_c)` (`ZD22_ARC_may25.tex:1929`). -/
noncomputable def paperSingleModeQIncr (κ ω V₁ πq πp dν dt : ℝ) : ℝ :=
  -(Real.sqrt κ / 2) * πq * dt + ω * πp * dt - Real.sqrt κ * (Real.sqrt 2 / 2 - V₁) * dν

/-- Displayed $d\mathbf{Q}_{\mathrm{out}}$-expanded form of Eq. `(eq:ex_q_c)`
(`ZD22_ARC_may25.tex:1932`). -/
noncomputable def paperSingleModeQExpanded (κ ω V₁ πq πp dQout dt : ℝ) : ℝ :=
  ((Real.sqrt 2 * κ - Real.sqrt κ) / 2 - κ * V₁) * πq * dt + ω * πp * dt -
    Real.sqrt κ * (Real.sqrt 2 / 2 - V₁) * dQout

/-- Displayed innovation form of Eq. `(eq:ex_p_c)` (`ZD22_ARC_may25.tex:1935`). -/
noncomputable def paperSingleModePIncr (κ ω V₂ πq πp dν dt : ℝ) : ℝ :=
  -ω * πq * dt - (Real.sqrt κ / 2) * πp * dt + Real.sqrt κ * V₂ * dν

/-- Displayed $d\mathbf{Q}_{\mathrm{out}}$-expanded form of Eq. `(eq:ex_p_c)`
(`ZD22_ARC_may25.tex:1938`). -/
noncomputable def paperSingleModePExpanded (κ ω V₂ πq πp dQout dt : ℝ) : ℝ :=
  -(ω + Real.sqrt κ * V₂) * πq * dt - (κ / 2) * πp * dt + Real.sqrt κ * V₂ * dQout

/-- Counterexamples for the Subsection 5.3 filtering SDE discrepancies (`eq:ex_q_c`, `eq:ex_p_c`,
lines 1929–1938): $-\frac{\sqrt{\kappa}}{2}$ differs from $-\frac{\kappa}{2}$ at $\kappa = 4$,
Eq. `(eq:ex_p_c)` is internally inconsistent between lines 1935 and 1938, and the expanded
$d\mathbf{Q}_{\mathrm{out}}$ coefficients differ from the repaired filter increments
`singleModeMeanQCoeff` and `singleModeMeanPCoeff`. -/
theorem singleMode_ex_qp_drift_ne_sqrt :
    paperSingleModeQIncr 4 0 (1 / 2) 1 0 0 1 = -1 ∧
      singleModeMeanQCoeff 4 0 (1 / 2) 1 0 1 2 = -2 ∧
      paperSingleModeQIncr 4 0 (1 / 2) 1 0 0 1 ≠ singleModeMeanQCoeff 4 0 (1 / 2) 1 0 1 2 ∧
      paperSingleModeQExpanded 4 0 (1 / 2) 1 0 2 1 ≠ singleModeMeanQCoeff 4 0 (1 / 2) 1 0 1 2 ∧
      paperSingleModePIncr 4 0 0 0 1 0 1 = -1 ∧
      singleModeMeanPCoeff 4 0 0 0 1 1 0 = -2 ∧
      paperSingleModePIncr 4 0 0 0 1 0 1 ≠ singleModeMeanPCoeff 4 0 0 0 1 1 0 ∧
      paperSingleModePExpanded 4 0 (1 / 2) 1 0 0 1 = -1 ∧
      singleModeMeanPCoeff 4 0 (1 / 2) 1 0 1 0 = -4 ∧
      paperSingleModePExpanded 4 0 (1 / 2) 1 0 0 1 ≠
        singleModeMeanPCoeff 4 0 (1 / 2) 1 0 1 0 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq1 : paperSingleModeQIncr 4 0 (1 / 2) 1 0 0 1 = -1 := by
    simp [paperSingleModeQIncr, h4]
  have hq2 : singleModeMeanQCoeff 4 0 (1 / 2) 1 0 1 2 = -2 := by
    simp [singleModeMeanQCoeff]; norm_num
  have hqe : paperSingleModeQExpanded 4 0 (1 / 2) 1 0 2 1 ≠
      singleModeMeanQCoeff 4 0 (1 / 2) 1 0 1 2 := by
    simp only [paperSingleModeQExpanded, singleModeMeanQCoeff, h4]
    have hlt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    intro h; linarith
  have hp1 : paperSingleModePIncr 4 0 0 0 1 0 1 = -1 := by
    simp [paperSingleModePIncr, h4]
  have hp2 : singleModeMeanPCoeff 4 0 0 0 1 1 0 = -2 := by
    simp [singleModeMeanPCoeff]; norm_num
  have hpe1 : paperSingleModePExpanded 4 0 (1 / 2) 1 0 0 1 = -1 := by
    simp [paperSingleModePExpanded, h4]
  have hpe2 : singleModeMeanPCoeff 4 0 (1 / 2) 1 0 1 0 = -4 := by
    simp [singleModeMeanPCoeff]; norm_num
  refine ⟨hq1, hq2, by linarith, hqe, hp1, hp2, by linarith, hpe1, hpe2, by linarith⟩

/-- Exact entrywise identification of `paperKalmanRiccatiRHS` on `singleModeCov V₁ V₂ V₃` with
Eqs. `(eq:Ex_V1)`–`(eq:Ex_V3)` (`ZD22_ARC_may25.tex:1948–1954`) for $\kappa \ge 0$. -/
theorem paperKalmanRiccatiRHS_singleMode_entries {κ : ℝ} (hκ : 0 ≤ κ) (ω V₁ V₂ V₃ : ℝ) :
    let R := paperKalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ)
      (singleModeCov V₁ V₂ V₃)
    R (Sum.inl 0) (Sum.inl 0) = (Real.sqrt 2 - 1) * κ * V₁ + 2 * ω * V₂ - κ * V₁ ^ 2 ∧
      R (Sum.inl 0) (Sum.inr 0) = -κ * (1 - Real.sqrt 2 / 2) * V₂ - ω * (V₁ - V₃) - κ * V₁ * V₂ ∧
      R (Sum.inr 0) (Sum.inr 0) = κ / 2 - 2 * ω * V₂ - κ * V₃ - κ * V₂ ^ 2 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
    field_simp [show Real.sqrt 2 ≠ 0 from Real.sqrt_ne_zero'.mpr (by norm_num)]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqκ : (Real.sqrt κ) ^ 2 = κ := Real.sq_sqrt hκ
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [paperKalmanRiccatiRHS_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, transpose_apply,
      kalmanC1_apply, kalmanM_apply, singleModeA, singleModeB, singleModeC, singleModeCov,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.one_apply, smul_eq_mul, Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, h2]; ring_nf) <;>
    [rw [hsq2, hsqκ]; rw [hsqκ]; rw [hsqκ]] <;> ring

/-- Counterexample on the physical squeezed Gaussian covariance $\mathbb{V} = [[1, 1/2], [1/2, 1]]$
($\det \mathbb{V} = 3/4 > 1/4$) showing all three Riccati equations `(eq:Ex_V1)`–`(eq:Ex_V3)`
(`paperKalmanRiccatiRHS`) simultaneously disagree with `kalmanRiccatiRHS`. -/
theorem singleMode_ex_V_riccati_coeffs_ne :
    let V := singleModeCov 1 (1 / 2) 1
    let Rtrue := kalmanRiccatiRHS (singleModeA 1 0) (singleModeB 1) (singleModeC 1) V
    let Rpaper := paperKalmanRiccatiRHS (singleModeA 1 0) (singleModeB 1) (singleModeC 1) V
    (V.map Complex.ofReal + (Complex.I / 2) • jSymp (Fin 1)).PosSemidef ∧
      (V.map Complex.ofReal - (Complex.I / 2) • jSymp (Fin 1)).PosSemidef ∧
      Rpaper (Sum.inl 0) (Sum.inl 0) = Real.sqrt 2 - 2 ∧ Rtrue (Sum.inl 0) (Sum.inl 0) = -1 ∧
      Rpaper (Sum.inl 0) (Sum.inl 0) ≠ Rtrue (Sum.inl 0) (Sum.inl 0) ∧
      Rpaper (Sum.inl 0) (Sum.inr 0) = -1 + Real.sqrt 2 / 4 ∧ Rtrue (Sum.inl 0) (Sum.inr 0) = -1 ∧
      Rpaper (Sum.inl 0) (Sum.inr 0) ≠ Rtrue (Sum.inl 0) (Sum.inr 0) ∧
      Rpaper (Sum.inr 0) (Sum.inr 0) = -(3 / 4) ∧ Rtrue (Sum.inr 0) (Sum.inr 0) = -1 ∧
      Rpaper (Sum.inr 0) (Sum.inr 0) ≠ Rtrue (Sum.inr 0) (Sum.inr 0) := by
  intro V Rtrue Rpaper
  have hpsd (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      (V.map Complex.ofReal + ((sgn : ℂ) * (Complex.I / 2)) • jSymp (Fin 1)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [V, singleModeCov, jSymp_def, conjTranspose_apply] <;> ring
    · let a := v (Sum.inl 0); let b := v (Sum.inr 0)
      let c : ℂ := ((1 / 2 : ℝ) : ℂ) + (sgn : ℂ) * (Complex.I / 2)
      have hquad : star v ⬝ᵥ
          ((V.map Complex.ofReal + ((sgn : ℂ) * (Complex.I / 2)) • jSymp (Fin 1)) *ᵥ v) =
          (((‖a + c * b‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 : ℝ) : ℝ) : ℂ) := by
        have hcc : star c * c = (1 / 2 : ℂ) := by
          rcases hsgn with rfl | rfl <;>
            · simp only [c, Complex.star_def, map_add, map_mul, Complex.conj_ofReal,
                Complex.conj_I, map_div₀, map_ofNat]
              ring_nf
              norm_num
        have hn1 : ((‖a + c * b‖ ^ 2 : ℝ) : ℂ) = star (a + c * b) * (a + c * b) := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
        have hn2 : ((‖b‖ ^ 2 : ℝ) : ℂ) = star b * b := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
        rw [Complex.ofReal_add, Complex.ofReal_mul, hn1, hn2]
        simp only [V, singleModeCov, jSymp_def, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_one, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
          fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
          Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
        have heq1 : star (a + c * b) * (a + c * b) =
            star a * a + c * (star a * b) + star c * (star b * a) +
              (star c * c) * (star b * b) := by
          simp only [star_add, star_mul]; ring
        rw [heq1, hcc]
        simp only [c, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
          map_div₀, map_ofNat]
        norm_num
        ring
      rw [hquad, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, rfl⟩
  have h1 := (paperKalmanRiccatiRHS_singleMode_entries (by norm_num : (0 : ℝ) ≤ 1) 0 1 (1 / 2) 1)
  have h2 := (kalmanRiccatiRHS_singleMode_entries (by norm_num : (0 : ℝ) ≤ 1) 0 1 (1 / 2) 1)
  have hlt1 : Real.sqrt 2 ≠ 1 := by
    intro h; have hsq := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  have hlt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨by simpa using hpsd 1 (Or.inl rfl),
    by simpa [sub_eq_add_neg, neg_smul] using hpsd (-1) (Or.inr rfl), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · dsimp only [Rpaper]; rw [h1.1]; ring
  · dsimp only [Rtrue]; rw [h2.1]; ring
  · dsimp only [Rpaper, Rtrue]; rw [h1.1, h2.1]; intro h; apply hlt1; linarith
  · dsimp only [Rpaper]; rw [h1.2.1]; ring
  · dsimp only [Rtrue]; rw [h2.2.1]; ring
  · dsimp only [Rpaper, Rtrue]; rw [h1.2.1, h2.2.1]; intro h; apply hlt2; linarith
  · dsimp only [Rpaper]; rw [h1.2.2]; norm_num
  · dsimp only [Rtrue]; rw [h2.2.2]; norm_num
  · dsimp only [Rpaper, Rtrue]; rw [h1.2.2, h2.2.2]; norm_num

/-- Counterexample for the vacuum initial covariance discrepancy (`ZD22_ARC_may25.tex:1925, 1958`):
on `ModeFock (Fin 1)`, the vacuum state $|0\rangle$ has quadrature variances
$\|\mathbf{q}|0\rangle\|^2 = \|\mathbf{p}|0\rangle\|^2 = \frac{1}{2} \neq 1$, and at the paper's
claimed $V_1(0) = V_3(0) = 1$, both `kalmanRiccatiRHS` and `paperKalmanRiccatiRHS` are nonzero
for $\kappa > 0$, whereas `kalmanRiccatiRHS` vanishes identically at $\frac{1}{2} I_2$. -/
theorem singleMode_vacuum_init_cov_ne_one {κ : ℝ} (hκ : 0 < κ) (ω : ℝ) :
    let vac : ModeFock (Fin 1) := vacuum
    let vac_s : (numberOpSqrt (H := EuclideanSpace ℂ (Fin 1))).domain :=
      ⟨vac, vacuum_mem_numberOpSqrt_domain⟩
    ‖modePosOp 0 vac_s‖ ^ 2 = 1 / 2 ∧ ‖modePosOp 0 vac_s‖ ^ 2 ≠ 1 ∧
      ‖modeMomOp 0 vac_s‖ ^ 2 = 1 / 2 ∧ ‖modeMomOp 0 vac_s‖ ^ 2 ≠ 1 ∧
      kalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ) (singleModeCov 1 0 1)
        (Sum.inl 0) (Sum.inl 0) = -κ ∧
      kalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ) (singleModeCov 1 0 1)
        (Sum.inl 0) (Sum.inl 0) ≠ 0 ∧
      paperKalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ)
        (singleModeCov 1 0 1) (Sum.inr 0) (Sum.inr 0) = -(κ / 2) ∧
      paperKalmanRiccatiRHS (singleModeA κ ω) (singleModeB κ) (singleModeC κ)
        (singleModeCov 1 0 1) (Sum.inr 0) (Sum.inr 0) ≠ 0 := by
  intro vac vac_s
  let ket1 := modeNumberState (0 : Fin 1) 1
  have hket1_norm : ‖ket1‖ = 1 := by
    dsimp only [ket1]
    rw [modeNumberState_def, norm_sectorIncl, norm_symPow, norm_modeBasis, one_pow]
  have han0 : annihilOpLinear (modeBasis (0 : Fin 1)) vac_s = 0 := annihilOp_vacuum (modeBasis 0)
  have hcr0 : createOpLinear (modeBasis (0 : Fin 1)) vac_s = ket1 := by
    rw [show vac_s = ⟨modeNumberState 0 0, modeNumberState_mem_numberOpSqrt_domain 0 0⟩ from
      Subtype.ext (modeNumberState_zero 0).symm]
    exact (modeCreateOp_numberState (0 : Fin 1) 0).trans (by simp [ket1])
  have hq : modePosOp 0 vac_s = ((1 / Real.sqrt 2 : ℝ) : ℂ) • ket1 := by
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) • (createOpLinear _ _ + annihilOpLinear _ _) = _
    rw [hcr0, han0, add_zero]
  have hp : modeMomOp 0 vac_s = (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • ket1 := by
    change (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) •
      (createOpLinear _ _ - annihilOpLinear _ _) = _
    rw [hcr0, han0, sub_zero]
  have hsq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [sq, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hq_sq : ‖modePosOp 0 vac_s‖ ^ 2 = 1 / 2 := by
    rw [hq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hket1_norm, mul_one,
      hsq]
  have hp_sq : ‖modeMomOp 0 vac_s‖ ^ 2 = 1 / 2 := by
    rw [hp, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_I, mul_one, hket1_norm, mul_one, hsq]
  have hr1 := (kalmanRiccatiRHS_singleMode_entries hκ.le ω 1 0 1).1
  have hr2 := (paperKalmanRiccatiRHS_singleMode_entries hκ.le ω 1 0 1).2.2
  refine ⟨hq_sq, by linarith, hp_sq, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [hr1]; ring
  · rw [hr1]; linarith
  · rw [hr2]; ring
  · rw [hr2]; linarith

end Papers.arxiv_2205_04080
