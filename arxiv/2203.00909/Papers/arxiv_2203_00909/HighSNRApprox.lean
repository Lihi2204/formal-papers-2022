module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2203_00909.SignalModel

/-!
# Cone-Normal Coordinates, High-SNR Mutual Information Approximation, and Objective Derivative

This module formalizes the first part of Proposition 1 (, Equation (7))
and Appendix A (Equations (A.1)–(A.5)) of Yanyan Wang, Wanchun Liu, and Xiangyun Zhou,
*"Splitting Receiver with Joint Envelope and Coherent Detection"* (`arXiv:2203.00909v1`):

1. **Cone-Normal Coordinate System (Appendix A, Equation (A.1), )**:
   - `coneScaleK`, `coneScaleKSq`, and `coneMagnitude`: the I-Q-M cone surface
     $c_M = k\sqrt{(1 - \rho)/\rho}\sqrt{c_I^2 + c_Q^2}$ with $k = \sigma_{\mathrm{cov}} /
     (\sqrt{2}\sigma_{\mathrm{rec}})$, together with `coneMagnitude_signal_coords` verifying that
     noise-normalized pre-splitting signal coordinates lie on the cone.
2. **High-SNR Mutual Information Approximation (Proposition 1, Eq. (7), ,
   and Appendix A, Eq. (A.2), )**:
   - `highSNRMutualInfo` (Equation (7)) and the auxiliary cone-normal parameters `zetaSq`,
     `thetaOne`, `thetaTwo`.
   - `coneNormalMutualInfo` and `coneNormalMutualInfo_eq_highSNRMutualInfo`: exact simplification of
     the repaired cone-normal expression to Equation (7), plus `printedEqA2` and
     `printedEqA2_ne_highSNRMutualInfo` documenting the typographical discrepancy in printed
     Equation (A.2).
3. **Finite-SNR Objective Derivative and Dominant High-SNR Numerator (Appendix A, Equations
   (A.3)–(A.5))**:
   - `highSNRRatioFactor`, `derivCoeffA`, `derivCoeffB`, `derivCoeffC`, and `derivRHS`, with
     `hasDerivAt_highSNRRatioFactor` and `deriv_highSNRRatioFactor` proving Equations (A.3)–(A.4).
   - `highSNRNumerator` (Equation (A.5)), `normalizedNumeratorQuad`, and
     `tendsto_sub_highSNRNumerator_div_atTop`.

## Main declarations

- `Papers.arxiv_2203_00909.coneScaleK`, `Papers.arxiv_2203_00909.coneMagnitude`,
  `Papers.arxiv_2203_00909.coneMagnitude_signal_coords`
- `Papers.arxiv_2203_00909.highSNRMutualInfo`, `Papers.arxiv_2203_00909.coneNormalMutualInfo`,
  `Papers.arxiv_2203_00909.coneNormalMutualInfo_eq_highSNRMutualInfo`,
  `Papers.arxiv_2203_00909.printedEqA2_ne_highSNRMutualInfo`
- `Papers.arxiv_2203_00909.highSNRRatioFactor`, `Papers.arxiv_2203_00909.derivCoeffA`,
  `Papers.arxiv_2203_00909.derivCoeffB`, `Papers.arxiv_2203_00909.derivCoeffC`,
  `Papers.arxiv_2203_00909.hasDerivAt_highSNRRatioFactor`,
  `Papers.arxiv_2203_00909.deriv_highSNRRatioFactor`
- `Papers.arxiv_2203_00909.highSNRNumerator`,
  `Papers.arxiv_2203_00909.normalizedNumeratorQuad`,
  `Papers.arxiv_2203_00909.tendsto_sub_highSNRNumerator_div_atTop`
-/

@[expose] public section

open Complex Filter Real Set
open scoped Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Cone-Normal Coordinate System (Appendix A, Equation (A.1)) -/

/-- Noise scaling factor $k \triangleq \frac{\sigma_{\mathrm{cov}}}{\sqrt{2}\sigma_{\mathrm{rec}}}$
in Appendix A (line 356), expressed in terms of the variances $\sigma_{\mathrm{cov}}^2$ and
$\sigma_{\mathrm{rec}}^2$. -/
noncomputable def coneScaleK (σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  Real.sqrt σ_cov_sq / (Real.sqrt 2 * Real.sqrt σ_rec_sq)

/-- Definitional unfolding of `coneScaleK`. -/
theorem coneScaleK_def (σ_cov_sq σ_rec_sq : ℝ) :
    coneScaleK σ_cov_sq σ_rec_sq =
      Real.sqrt σ_cov_sq / (Real.sqrt 2 * Real.sqrt σ_rec_sq) := rfl

/-- Squared noise scaling factor $k^2 = \frac{\sigma_{\mathrm{cov}}^2}{2\sigma_{\mathrm{rec}}^2}$
in Appendix A (line 366). -/
noncomputable def coneScaleKSq (σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  σ_cov_sq / (2 * σ_rec_sq)

/-- Definitional unfolding of `coneScaleKSq`. -/
theorem coneScaleKSq_def (σ_cov_sq σ_rec_sq : ℝ) :
    coneScaleKSq σ_cov_sq σ_rec_sq = σ_cov_sq / (2 * σ_rec_sq) := rfl

/-- For $\sigma_{\mathrm{cov}}^2 \ge 0$ and $\sigma_{\mathrm{rec}}^2 \ge 0$, the square of
`coneScaleK` equals `coneScaleKSq`. -/
@[simp, grind =]
theorem sq_coneScaleK {σ_cov_sq σ_rec_sq : ℝ} (hcov : 0 ≤ σ_cov_sq) (hrec : 0 ≤ σ_rec_sq) :
    coneScaleK σ_cov_sq σ_rec_sq ^ 2 = coneScaleKSq σ_cov_sq σ_rec_sq := by
  rw [coneScaleK_def, coneScaleKSq_def, div_pow, mul_pow, Real.sq_sqrt hcov,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hrec]

/-- **Equation (A.1)** (, Appendix A, line 354): the cone surface of the
cone-normal coordinate system in in-phase-quadrature-magnitude (I-Q-M) space,
$c_M = k\sqrt{\frac{1 - \rho}{\rho}}\sqrt{c_I^2 + c_Q^2}$. -/
noncomputable def coneMagnitude (ρ σ_cov_sq σ_rec_sq c_I c_Q : ℝ) : ℝ :=
  coneScaleK σ_cov_sq σ_rec_sq * Real.sqrt ((1 - ρ) / ρ) * Real.sqrt (c_I ^ 2 + c_Q ^ 2)

/-- Definitional unfolding of `coneMagnitude`. -/
theorem coneMagnitude_def (ρ σ_cov_sq σ_rec_sq c_I c_Q : ℝ) :
    coneMagnitude ρ σ_cov_sq σ_rec_sq c_I c_Q =
      coneScaleK σ_cov_sq σ_rec_sq * Real.sqrt ((1 - ρ) / ρ) * Real.sqrt (c_I ^ 2 + c_Q ^ 2) := rfl

/-- **Cone surface realization of the noise-normalized I-Q-M signal components**:
for any pre-splitting complex signal $s \in \mathbb{C}$ and $\rho \in (0, 1]$, the CD coordinates
$c_I = \sqrt{\rho}\,\mathrm{Re}(s)$ and $c_Q = \sqrt{\rho}\,\mathrm{Im}(s)$ satisfy
$c_M(\rho, \sigma_{\mathrm{cov}}^2, \sigma_{\mathrm{rec}}^2, c_I, c_Q) =
k\sqrt{1 - \rho}\,\|s\|$. -/
theorem coneMagnitude_signal_coords {ρ : ℝ} (hρ_pos : 0 < ρ) (σ_cov_sq σ_rec_sq : ℝ) (s : ℂ) :
    coneMagnitude ρ σ_cov_sq σ_rec_sq (Real.sqrt ρ * s.re) (Real.sqrt ρ * s.im) =
      coneScaleK σ_cov_sq σ_rec_sq * Real.sqrt (1 - ρ) * ‖s‖ := by
  rw [coneMagnitude_def]
  have hsq :
      (Real.sqrt ρ * s.re) ^ 2 + (Real.sqrt ρ * s.im) ^ 2 = ρ * ‖s‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow, mul_pow,
      Real.sq_sqrt hρ_pos.le]
    ring
  rw [hsq, Real.sqrt_mul hρ_pos.le, Real.sqrt_sq (norm_nonneg s), Real.sqrt_div' _ hρ_pos.le]
  have hρ_sqrt_ne : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
  calc
    coneScaleK σ_cov_sq σ_rec_sq * (Real.sqrt (1 - ρ) / Real.sqrt ρ) * (Real.sqrt ρ * ‖s‖)
      = coneScaleK σ_cov_sq σ_rec_sq *
          ((Real.sqrt (1 - ρ) / Real.sqrt ρ) * Real.sqrt ρ) * ‖s‖ := by ring
    _ = coneScaleK σ_cov_sq σ_rec_sq * Real.sqrt (1 - ρ) * ‖s‖ := by
      rw [div_mul_cancel₀ _ hρ_sqrt_ne]

/-! ### 2. High-SNR Mutual Information (Proposition 1, Eq. (7) & Appendix A, Eq. (A.2)) -/

/-- **Equation (7)** (, Proposition 1, lines 220–223): high-SNR mutual
information approximation for the ED-CD splitting receiver with power splitting ratio
$\rho \in (0, 1]$ and channel power gain $h_{\mathrm{sq}} = \|\tilde{h}\|^2$,
$$\frac{1}{2}\log_2\left(\frac{\rho(P h_{\mathrm{sq}} + \sigma_{\mathrm{A}}^2)^2}{P h_{\mathrm{sq}}
(\rho\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)}\right) +
\frac{1}{2}\log_2\left(\frac{\sigma_{\mathrm{cov}}^2(1 - \rho)(P h_{\mathrm{sq}} +
\sigma_{\mathrm{A}}^2) + 2\rho\sigma_{\mathrm{rec}}^2 P h_{\mathrm{sq}}}{2\sigma_{\mathrm{rec}}^2
\sigma_{\mathrm{A}}^2 \rho + \sigma_{\mathrm{cov}}^2\sigma_{\mathrm{A}}^2(1 - \rho) +
2\sigma_{\mathrm{rec}}^2\sigma_{\mathrm{cov}}^2}\right).$$ -/
noncomputable def highSNRMutualInfo (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2
      (ρ * (P * h_sq + σ_A_sq) ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq))) +
    2⁻¹ * Real.logb 2
      ((σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
        (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq))

/-- Definitional unfolding of `highSNRMutualInfo`. -/
theorem highSNRMutualInfo_def (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      2⁻¹ * Real.logb 2
          (ρ * (P * h_sq + σ_A_sq) ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq))) +
        2⁻¹ * Real.logb 2
          ((σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
            (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
              2 * σ_rec_sq * σ_cov_sq)) := rfl

/-- Auxiliary high-SNR parameter $\zeta^2 = 1 + \frac{\sigma_{\mathrm{A}}^2}{P\|\tilde{h}\|^2}$ in
Appendix A (line 366). -/
noncomputable def zetaSq (P h_sq σ_A_sq : ℝ) : ℝ :=
  1 + σ_A_sq / (P * h_sq)

/-- Definitional unfolding of `zetaSq`. -/
theorem zetaSq_def (P h_sq σ_A_sq : ℝ) :
    zetaSq P h_sq σ_A_sq = 1 + σ_A_sq / (P * h_sq) := rfl

/-- Auxiliary splitting parameter $\Theta_1 \triangleq \rho$ in Appendix A (line 366). -/
def thetaOne (ρ : ℝ) : ℝ := ρ

/-- Definitional unfolding of `thetaOne`. -/
theorem thetaOne_def (ρ : ℝ) : thetaOne ρ = ρ := rfl

/-- Auxiliary splitting parameter $\Theta_2 \triangleq 1 - \rho$ in Appendix A (line 366). -/
def thetaTwo (ρ : ℝ) : ℝ := 1 - ρ

/-- Definitional unfolding of `thetaTwo`. -/
theorem thetaTwo_def (ρ : ℝ) : thetaTwo ρ = 1 - ρ := rfl

/-- Repaired cone-normal mutual information expression corresponding to Appendix A, Equation (A.2)
(, lines 361–366), with the prefactor $P\|\tilde{h}\|^2$ in the first logarithm
and the product of noise denominators in the second logarithm:
$$\log_2\left(P h_{\mathrm{sq}}\Theta_1\zeta^2\sqrt{\frac{k^2\Theta_2\zeta^2}{\Theta_1} + 1}\right)
- \frac{1}{2}\log_2\Bigl((\Theta_1\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)
\bigl((\Theta_1 + \Theta_2 k^2)\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2\bigr)\Bigr).$$ -/
noncomputable def coneNormalMutualInfo (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  Real.logb 2
      (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq *
        Real.sqrt
          (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq / thetaOne ρ + 1)) -
    2⁻¹ * Real.logb 2
      ((thetaOne ρ * σ_A_sq + σ_cov_sq) *
        ((thetaOne ρ + thetaTwo ρ * coneScaleKSq σ_cov_sq σ_rec_sq) * σ_A_sq + σ_cov_sq))

/-- Definitional unfolding of `coneNormalMutualInfo`. -/
theorem coneNormalMutualInfo_def (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    coneNormalMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      Real.logb 2
          (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq *
            Real.sqrt
              (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
                thetaOne ρ + 1)) -
        2⁻¹ * Real.logb 2
          ((thetaOne ρ * σ_A_sq + σ_cov_sq) *
            ((thetaOne ρ + thetaTwo ρ * coneScaleKSq σ_cov_sq σ_rec_sq) * σ_A_sq +
              σ_cov_sq)) := rfl

/-- **Simplification of the cone-normal asymptotic expression to Equation (7)** (Appendix A, line
366): for $P > 0$, $h_{\mathrm{sq}} > 0$, $\sigma_{\mathrm{A}}^2 > 0$,
$\sigma_{\mathrm{cov}}^2 > 0$, $\sigma_{\mathrm{rec}}^2 > 0$, and $\rho \in (0, 1]$,
`coneNormalMutualInfo` simplifies identically to `highSNRMutualInfo` (Equation (7)). -/
theorem coneNormalMutualInfo_eq_highSNRMutualInfo
    {P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hP : 0 < P) (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    coneNormalMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ := by
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hPhA : 0 < P * h_sq + σ_A_sq := add_pos hPh hA
  have hden1 : 0 < ρ * σ_A_sq + σ_cov_sq := add_pos (mul_pos hρ_pos hA) hcov
  have hden2 : 0 < 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
      2 * σ_rec_sq * σ_cov_sq := by positivity
  have hnum2 : 0 < σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hzeta : zetaSq P h_sq σ_A_sq = (P * h_sq + σ_A_sq) / (P * h_sq) := by
    rw [zetaSq_def, one_add_div hPh.ne']
  have hrad_eq :
      coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq / thetaOne ρ + 1 =
        (σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
          (2 * σ_rec_sq * ρ * (P * h_sq)) := by
    rw [coneScaleKSq_def, thetaOne_def, thetaTwo_def, hzeta]
    have h1 : 2 * σ_rec_sq ≠ 0 := by positivity
    have h2 : P * h_sq ≠ 0 := hPh.ne'
    have h3 : ρ ≠ 0 := hρ_pos.ne'
    field_simp
  have hrad_pos : 0 < coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
      thetaOne ρ + 1 := by
    rw [hrad_eq]
    exact div_pos hnum2 (by positivity)
  have hfirst_sq :
      Real.logb 2
          (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq *
            Real.sqrt
              (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
                thetaOne ρ + 1)) =
        2⁻¹ * Real.logb 2
          ((P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq) ^ 2 *
            (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
              thetaOne ρ + 1)) := by
    have hsq_eq :
        (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq *
          Real.sqrt
            (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
              thetaOne ρ + 1)) ^ 2 =
          (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq) ^ 2 *
            (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
              thetaOne ρ + 1) := by
      rw [mul_pow, Real.sq_sqrt hrad_pos.le]
    rw [← hsq_eq, Real.logb_pow, Nat.cast_ofNat]
    ring
  rw [coneNormalMutualInfo_def, hfirst_sq, highSNRMutualInfo_def, ← mul_sub, ← mul_add]
  congr 1
  have hden_prod_eq :
      (thetaOne ρ * σ_A_sq + σ_cov_sq) *
          ((thetaOne ρ + thetaTwo ρ * coneScaleKSq σ_cov_sq σ_rec_sq) * σ_A_sq + σ_cov_sq) =
        (ρ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq) /
            (2 * σ_rec_sq) := by
    rw [thetaOne_def, thetaTwo_def, coneScaleKSq_def]
    have h1 : 2 * σ_rec_sq ≠ 0 := by positivity
    field_simp
  have hnum_prod_eq :
      (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq) ^ 2 *
          (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq / thetaOne ρ + 1) =
        ρ * (P * h_sq + σ_A_sq) ^ 2 *
          (σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
            (2 * σ_rec_sq * (P * h_sq)) := by
    rw [hrad_eq, thetaOne_def, hzeta]
    have h1 : 2 * σ_rec_sq ≠ 0 := by positivity
    have h2 : P * h_sq ≠ 0 := hPh.ne'
    have h3 : ρ ≠ 0 := hρ_pos.ne'
    field_simp
  have hnum_pos :
      0 < (P * h_sq * thetaOne ρ * zetaSq P h_sq σ_A_sq) ^ 2 *
        (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq / thetaOne ρ + 1) := by
    rw [hnum_prod_eq]
    exact div_pos (mul_pos (mul_pos hρ_pos (sq_pos_of_pos hPhA)) hnum2) (by positivity)
  have hden_pos :
      0 < (thetaOne ρ * σ_A_sq + σ_cov_sq) *
        ((thetaOne ρ + thetaTwo ρ * coneScaleKSq σ_cov_sq σ_rec_sq) * σ_A_sq + σ_cov_sq) := by
    rw [hden_prod_eq]
    exact div_pos (mul_pos hden1 hden2) (by positivity)
  have hterm1_pos :
      0 < ρ * (P * h_sq + σ_A_sq) ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq)) := by positivity
  have hterm2_pos :
      0 < (σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
        (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq) :=
    div_pos hnum2 hden2
  rw [← Real.logb_div hnum_pos.ne' hden_pos.ne',
    ← Real.logb_mul hterm1_pos.ne' hterm2_pos.ne']
  congr 1
  rw [hnum_prod_eq, hden_prod_eq]
  have h1 : 2 * σ_rec_sq ≠ 0 := by positivity
  have h2 : P * h_sq ≠ 0 := hPh.ne'
  have h3 : ρ * σ_A_sq + σ_cov_sq ≠ 0 := hden1.ne'
  have h4 :
      2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq ≠ 0 :=
    hden2.ne'
  field_simp

/-- The literal printed formula in Appendix A, Equation (A.2) (, lines 361–365),
which omits the $P\|\tilde{h}\|^2$ factor in the first logarithm and writes a quotient instead of a
product in the second logarithm. -/
noncomputable def printedEqA2 (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  Real.logb 2
      (thetaOne ρ * zetaSq P h_sq σ_A_sq *
        Real.sqrt
          (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq / thetaOne ρ + 1)) -
    2⁻¹ * Real.logb 2
      ((thetaOne ρ * σ_A_sq + σ_cov_sq) /
        ((thetaOne ρ + thetaTwo ρ * coneScaleKSq σ_cov_sq σ_rec_sq) * σ_A_sq + σ_cov_sq))

/-- Definitional unfolding of `printedEqA2`. -/
theorem printedEqA2_def (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    printedEqA2 P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      Real.logb 2
          (thetaOne ρ * zetaSq P h_sq σ_A_sq *
            Real.sqrt
              (coneScaleKSq σ_cov_sq σ_rec_sq * thetaTwo ρ * zetaSq P h_sq σ_A_sq /
                thetaOne ρ + 1)) -
        2⁻¹ * Real.logb 2
          ((thetaOne ρ * σ_A_sq + σ_cov_sq) /
            ((thetaOne ρ + thetaTwo ρ * coneScaleKSq σ_cov_sq σ_rec_sq) * σ_A_sq +
              σ_cov_sq)) := rfl

/-- **Counterexample to the literal printed Equation (A.2)** (`README.md`, Formalization Notes
Item 1): at $P = 1$, $\|\tilde{h}\|^2 = 1$, $\sigma_{\mathrm{A}}^2 = 1$,
$\sigma_{\mathrm{cov}}^2 = 1$, $\sigma_{\mathrm{rec}}^2 = 1$, and $\rho = 1$, `printedEqA2`
evaluates to $1$ whereas Equation (7) (`highSNRMutualInfo`) evaluates to $0$. -/
theorem printedEqA2_ne_highSNRMutualInfo :
    printedEqA2 1 1 1 1 1 1 ≠ highSNRMutualInfo 1 1 1 1 1 1 := by
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos one_lt_two).ne']
  have hlog_half : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, hlog2]
  have h1 : printedEqA2 1 1 1 1 1 1 = 1 := by
    rw [printedEqA2_def, thetaOne_def, thetaTwo_def, zetaSq_def, coneScaleKSq_def]
    norm_num [hlog2]
  have h2 : highSNRMutualInfo 1 1 1 1 1 1 = 0 := by
    rw [highSNRMutualInfo_def]
    norm_num [hlog2, hlog_half]
  rw [h1, h2]
  exact one_ne_zero

/-! ### 3. Objective Function $f(\rho)$ and Derivative $f'(\rho)$ (Appendix A, Eqs. (A.3)–(A.5)) -/

/-- The $\rho$-dependent rational objective factor $f(\rho)$ in Appendix A (lines 368–373, with
effective signal power $P_{\mathrm{eff}} = P\|\tilde{h}\|^2$ denoted by $P$):
$$f(\rho) = \frac{\rho\bigl(\sigma_{\mathrm{cov}}^2(1 - \rho)(P + \sigma_{\mathrm{A}}^2) +
2\rho\sigma_{\mathrm{rec}}^2 P\bigr)}{(\rho\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)
\bigl(2\sigma_{\mathrm{rec}}^2\sigma_{\mathrm{A}}^2\rho +
\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{A}}^2(1 - \rho) +
2\sigma_{\mathrm{rec}}^2\sigma_{\mathrm{cov}}^2\bigr)}.$$ -/
noncomputable def highSNRRatioFactor (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  ρ * (σ_cov_sq * (1 - ρ) * (P + σ_A_sq) + 2 * ρ * σ_rec_sq * P) /
    ((ρ * σ_A_sq + σ_cov_sq) *
      (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq))

/-- Definitional unfolding of `highSNRRatioFactor`. -/
theorem highSNRRatioFactor_def (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    highSNRRatioFactor P σ_A_sq σ_cov_sq σ_rec_sq ρ =
      ρ * (σ_cov_sq * (1 - ρ) * (P + σ_A_sq) + 2 * ρ * σ_rec_sq * P) /
        ((ρ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
            2 * σ_rec_sq * σ_cov_sq)) := rfl

/-- The full argument of $\frac{1}{2}\log_2(\cdot)$ in Equation (7) equals
$\frac{(P h_{\mathrm{sq}} + \sigma_{\mathrm{A}}^2)^2}{P h_{\mathrm{sq}}}\,
f_{P h_{\mathrm{sq}}}(\rho)$. -/
theorem highSNRMutualInfo_eq_half_logb_mul_highSNRRatioFactor
    {P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hP : 0 < P) (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      2⁻¹ * Real.logb 2
        (((P * h_sq + σ_A_sq) ^ 2 / (P * h_sq)) *
          highSNRRatioFactor (P * h_sq) σ_A_sq σ_cov_sq σ_rec_sq ρ) := by
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hterm1 : 0 < ρ * (P * h_sq + σ_A_sq) ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq)) := by
    positivity
  have hnum2 : 0 < σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hterm2 :
      0 < (σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
        (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq) :=
    div_pos hnum2 (by positivity)
  rw [highSNRMutualInfo_def, ← mul_add, ← Real.logb_mul hterm1.ne' hterm2.ne',
    highSNRRatioFactor_def]
  congr 2
  rw [div_mul_div_comm, div_mul_div_comm]
  congr 1 <;> ring

/-- Quadratic coefficient $A$ in Appendix A, Equation (A.4) (,
lines 377–378). -/
def derivCoeffA (P σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  P * σ_A_sq * σ_cov_sq ^ 3 - 6 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq +
    8 * P * σ_A_sq * σ_cov_sq * σ_rec_sq ^ 2 -
    2 * σ_A_sq ^ 3 * σ_cov_sq * σ_rec_sq + σ_A_sq ^ 2 * σ_cov_sq ^ 3 -
    4 * σ_A_sq ^ 2 * σ_cov_sq ^ 2 * σ_rec_sq

/-- Definitional unfolding of `derivCoeffA`. -/
theorem derivCoeffA_def (P σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    derivCoeffA P σ_A_sq σ_cov_sq σ_rec_sq =
      P * σ_A_sq * σ_cov_sq ^ 3 - 6 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq +
        8 * P * σ_A_sq * σ_cov_sq * σ_rec_sq ^ 2 -
        2 * σ_A_sq ^ 3 * σ_cov_sq * σ_rec_sq + σ_A_sq ^ 2 * σ_cov_sq ^ 3 -
        4 * σ_A_sq ^ 2 * σ_cov_sq ^ 2 * σ_rec_sq := rfl

/-- Linear coefficient $B$ in Appendix A, Equation (A.4) (,
lines 379–380). -/
def derivCoeffB (P σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  -2 * P * σ_A_sq * σ_cov_sq ^ 3 + 4 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq -
    4 * P * σ_cov_sq ^ 3 * σ_rec_sq + 8 * P * σ_cov_sq ^ 2 * σ_rec_sq ^ 2 -
    2 * σ_A_sq ^ 2 * σ_cov_sq ^ 3 - 4 * σ_A_sq * σ_cov_sq ^ 3 * σ_rec_sq

/-- Definitional unfolding of `derivCoeffB`. -/
theorem derivCoeffB_def (P σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    derivCoeffB P σ_A_sq σ_cov_sq σ_rec_sq =
      -2 * P * σ_A_sq * σ_cov_sq ^ 3 + 4 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq -
        4 * P * σ_cov_sq ^ 3 * σ_rec_sq + 8 * P * σ_cov_sq ^ 2 * σ_rec_sq ^ 2 -
        2 * σ_A_sq ^ 2 * σ_cov_sq ^ 3 - 4 * σ_A_sq * σ_cov_sq ^ 3 * σ_rec_sq := rfl

/-- Constant coefficient $C$ in Appendix A, Equation (A.4) (,
line 381). -/
def derivCoeffC (P σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  P * σ_A_sq * σ_cov_sq ^ 3 + 2 * P * σ_cov_sq ^ 3 * σ_rec_sq +
    σ_A_sq ^ 2 * σ_cov_sq ^ 3 + 2 * σ_A_sq * σ_cov_sq ^ 3 * σ_rec_sq

/-- Definitional unfolding of `derivCoeffC`. -/
theorem derivCoeffC_def (P σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    derivCoeffC P σ_A_sq σ_cov_sq σ_rec_sq =
      P * σ_A_sq * σ_cov_sq ^ 3 + 2 * P * σ_cov_sq ^ 3 * σ_rec_sq +
        σ_A_sq ^ 2 * σ_cov_sq ^ 3 + 2 * σ_A_sq * σ_cov_sq ^ 3 * σ_rec_sq := rfl

/-- **Equations (A.3)–(A.4)** (, Appendix A, line 372): closed-form
derivative expression
$$\frac{A\rho^2 + B\rho + C}{(\rho\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2
\bigl((\rho - 1)\sigma_{\mathrm{A}}^2\sigma_{\mathrm{cov}}^2 -
2\rho\sigma_{\mathrm{A}}^2\sigma_{\mathrm{rec}}^2 -
2\sigma_{\mathrm{cov}}^2\sigma_{\mathrm{rec}}^2\bigr)^2}.$$ -/
noncomputable def derivRHS (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  (derivCoeffA P σ_A_sq σ_cov_sq σ_rec_sq * ρ ^ 2 +
      derivCoeffB P σ_A_sq σ_cov_sq σ_rec_sq * ρ +
      derivCoeffC P σ_A_sq σ_cov_sq σ_rec_sq) /
    ((ρ * σ_A_sq + σ_cov_sq) ^ 2 *
      ((ρ - 1) * σ_A_sq * σ_cov_sq - 2 * ρ * σ_A_sq * σ_rec_sq -
        2 * σ_cov_sq * σ_rec_sq) ^ 2)

/-- Definitional unfolding of `derivRHS`. -/
theorem derivRHS_def (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    derivRHS P σ_A_sq σ_cov_sq σ_rec_sq ρ =
      (derivCoeffA P σ_A_sq σ_cov_sq σ_rec_sq * ρ ^ 2 +
          derivCoeffB P σ_A_sq σ_cov_sq σ_rec_sq * ρ +
          derivCoeffC P σ_A_sq σ_cov_sq σ_rec_sq) /
        ((ρ * σ_A_sq + σ_cov_sq) ^ 2 *
          ((ρ - 1) * σ_A_sq * σ_cov_sq - 2 * ρ * σ_A_sq * σ_rec_sq -
            2 * σ_cov_sq * σ_rec_sq) ^ 2) := rfl

/-- **Exact proof of Equations (A.3)–(A.4)** (, Appendix A):
the derivative of `highSNRRatioFactor P σ_A_sq σ_cov_sq σ_rec_sq` with respect to $\rho$ at any
point where the denominator is nonzero equals `derivRHS P σ_A_sq σ_cov_sq σ_rec_sq ρ`. -/
theorem hasDerivAt_highSNRRatioFactor (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ)
    (hden1 : ρ * σ_A_sq + σ_cov_sq ≠ 0)
    (hden2 : 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
      2 * σ_rec_sq * σ_cov_sq ≠ 0) :
    HasDerivAt (highSNRRatioFactor P σ_A_sq σ_cov_sq σ_rec_sq)
      (derivRHS P σ_A_sq σ_cov_sq σ_rec_sq ρ) ρ := by
  let num : ℝ → ℝ := fun r ↦ r * (σ_cov_sq * (1 - r) * (P + σ_A_sq) + 2 * r * σ_rec_sq * P)
  let den1 : ℝ → ℝ := fun r ↦ r * σ_A_sq + σ_cov_sq
  let den2 : ℝ → ℝ := fun r ↦
    2 * σ_rec_sq * σ_A_sq * r + σ_cov_sq * σ_A_sq * (1 - r) + 2 * σ_rec_sq * σ_cov_sq
  let den : ℝ → ℝ := fun r ↦ den1 r * den2 r
  have hnum : HasDerivAt num
      ((1 : ℝ) * (σ_cov_sq * (1 - ρ) * (P + σ_A_sq) + 2 * ρ * σ_rec_sq * P) +
        ρ * (σ_cov_sq * (0 - 1) * (P + σ_A_sq) + 2 * 1 * σ_rec_sq * P)) ρ := by
    dsimp [num]
    exact (hasDerivAt_id ρ).mul
      ((((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul σ_cov_sq |>.mul_const
        (P + σ_A_sq)).add
        (((hasDerivAt_id ρ).const_mul 2).mul_const σ_rec_sq |>.mul_const P))
  have hden1' : HasDerivAt den1 (1 * σ_A_sq + 0) ρ := by
    dsimp [den1]
    exact ((hasDerivAt_id ρ).mul_const σ_A_sq).add (hasDerivAt_const ρ σ_cov_sq)
  have hden2' : HasDerivAt den2
      (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (0 - 1) + 0) ρ := by
    dsimp [den2]
    exact ((((hasDerivAt_id ρ).const_mul (2 * σ_rec_sq * σ_A_sq)).add
      (((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul
        (σ_cov_sq * σ_A_sq))).add (hasDerivAt_const ρ (2 * σ_rec_sq * σ_cov_sq)))
  have hden' : HasDerivAt den
      ((1 * σ_A_sq + 0) * den2 ρ +
        den1 ρ * (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (0 - 1) + 0)) ρ :=
    hden1'.mul hden2'
  have hdiv : HasDerivAt (highSNRRatioFactor P σ_A_sq σ_cov_sq σ_rec_sq)
      ((((1 : ℝ) * (σ_cov_sq * (1 - ρ) * (P + σ_A_sq) + 2 * ρ * σ_rec_sq * P) +
          ρ * (σ_cov_sq * (0 - 1) * (P + σ_A_sq) + 2 * 1 * σ_rec_sq * P)) * den ρ -
        num ρ *
          ((1 * σ_A_sq + 0) * den2 ρ +
            den1 ρ * (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (0 - 1) + 0))) /
        den ρ ^ 2) ρ :=
    hnum.div hden' (mul_ne_zero hden1 hden2)
  refine hdiv.congr_deriv ?_
  rw [derivRHS_def, derivCoeffA_def, derivCoeffB_def, derivCoeffC_def]
  dsimp [num, den, den1, den2]
  have hsq :
      ((ρ - 1) * σ_A_sq * σ_cov_sq - 2 * ρ * σ_A_sq * σ_rec_sq - 2 * σ_cov_sq * σ_rec_sq) ^ 2 =
        (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
          2 * σ_rec_sq * σ_cov_sq) ^ 2 := by ring
  rw [hsq, ← mul_pow]
  congr 1
  ring

/-- Scalar `deriv` version of Equations (A.3)–(A.4). -/
theorem deriv_highSNRRatioFactor (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ)
    (hden1 : ρ * σ_A_sq + σ_cov_sq ≠ 0)
    (hden2 : 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
      2 * σ_rec_sq * σ_cov_sq ≠ 0) :
    deriv (highSNRRatioFactor P σ_A_sq σ_cov_sq σ_rec_sq) ρ =
      derivRHS P σ_A_sq σ_cov_sq σ_rec_sq ρ :=
  (hasDerivAt_highSNRRatioFactor P σ_A_sq σ_cov_sq σ_rec_sq ρ hden1 hden2).deriv

/-- **Equation (A.5)** (, Appendix A, lines 387–391): the dominant
high-SNR numerator $f'_{\mathrm{num}}(\rho)$ keeping the $O(P)$ terms of $A\rho^2 + B\rho + C$. -/
def highSNRNumerator (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  (P * σ_A_sq * σ_cov_sq ^ 3 - 6 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq +
      8 * P * σ_A_sq * σ_cov_sq * σ_rec_sq ^ 2) * ρ ^ 2 +
    (4 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq - 2 * P * σ_A_sq * σ_cov_sq ^ 3 -
      4 * P * σ_cov_sq ^ 3 * σ_rec_sq + 8 * P * σ_cov_sq ^ 2 * σ_rec_sq ^ 2) * ρ +
    P * σ_A_sq * σ_cov_sq ^ 3 + 2 * P * σ_cov_sq ^ 3 * σ_rec_sq

/-- Definitional unfolding of `highSNRNumerator`. -/
theorem highSNRNumerator_def (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq ρ =
      (P * σ_A_sq * σ_cov_sq ^ 3 - 6 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq +
          8 * P * σ_A_sq * σ_cov_sq * σ_rec_sq ^ 2) * ρ ^ 2 +
        (4 * P * σ_A_sq * σ_cov_sq ^ 2 * σ_rec_sq - 2 * P * σ_A_sq * σ_cov_sq ^ 3 -
          4 * P * σ_cov_sq ^ 3 * σ_rec_sq + 8 * P * σ_cov_sq ^ 2 * σ_rec_sq ^ 2) * ρ +
        P * σ_A_sq * σ_cov_sq ^ 3 + 2 * P * σ_cov_sq ^ 3 * σ_rec_sq := rfl

/-- The normalized $P$-independent quadratic factor $Q(\rho)$ such that
$f'_{\mathrm{num}}(\rho) = P\,\sigma_{\mathrm{cov}}^2\,Q(\rho)$. -/
def normalizedNumeratorQuad (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) * ρ ^ 2 -
    2 * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) * ρ +
    σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq)

/-- Definitional unfolding of `normalizedNumeratorQuad`. -/
theorem normalizedNumeratorQuad_def (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ =
      σ_A_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_cov_sq - 4 * σ_rec_sq) * ρ ^ 2 -
        2 * σ_cov_sq * (σ_cov_sq - 2 * σ_rec_sq) * (σ_A_sq + 2 * σ_rec_sq) * ρ +
        σ_cov_sq ^ 2 * (σ_A_sq + 2 * σ_rec_sq) := rfl

/-- Factorization $f'_{\mathrm{num}}(\rho) = P\,\sigma_{\mathrm{cov}}^2\,Q(\rho)$. -/
theorem highSNRNumerator_eq_mul_normalizedNumeratorQuad (P σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq ρ =
      P * σ_cov_sq * normalizedNumeratorQuad σ_A_sq σ_cov_sq σ_rec_sq ρ := by
  rw [highSNRNumerator_def, normalizedNumeratorQuad_def]
  ring

/-- The difference between the full numerator $A\rho^2 + B\rho + C$ of Equation (A.3) and
$f'_{\mathrm{num}}(\rho)$ of Equation (A.5) is independent of $P$, so
$\lim_{P \to \infty} \frac{(A\rho^2 + B\rho + C) - f'_{\mathrm{num}}(\rho)}{P} = 0$. -/
theorem tendsto_sub_highSNRNumerator_div_atTop (σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    Tendsto
      (fun P : ℝ ↦
        ((derivCoeffA P σ_A_sq σ_cov_sq σ_rec_sq * ρ ^ 2 +
            derivCoeffB P σ_A_sq σ_cov_sq σ_rec_sq * ρ +
            derivCoeffC P σ_A_sq σ_cov_sq σ_rec_sq) -
          highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq ρ) / P)
      atTop (𝓝 0) := by
  let c : ℝ :=
    (-2 * σ_A_sq ^ 3 * σ_cov_sq * σ_rec_sq + σ_A_sq ^ 2 * σ_cov_sq ^ 3 -
        4 * σ_A_sq ^ 2 * σ_cov_sq ^ 2 * σ_rec_sq) * ρ ^ 2 +
      (-2 * σ_A_sq ^ 2 * σ_cov_sq ^ 3 - 4 * σ_A_sq * σ_cov_sq ^ 3 * σ_rec_sq) * ρ +
      (σ_A_sq ^ 2 * σ_cov_sq ^ 3 + 2 * σ_A_sq * σ_cov_sq ^ 3 * σ_rec_sq)
  have hconst :
      (fun P : ℝ ↦
        ((derivCoeffA P σ_A_sq σ_cov_sq σ_rec_sq * ρ ^ 2 +
            derivCoeffB P σ_A_sq σ_cov_sq σ_rec_sq * ρ +
            derivCoeffC P σ_A_sq σ_cov_sq σ_rec_sq) -
          highSNRNumerator P σ_A_sq σ_cov_sq σ_rec_sq ρ) / P) =
        fun P : ℝ ↦ c * P⁻¹ := by
    ext P
    rw [derivCoeffA_def, derivCoeffB_def, derivCoeffC_def, highSNRNumerator_def,
      div_eq_mul_inv]
    dsimp [c]
    ring
  rw [hconst, ← mul_zero c]
  exact tendsto_const_nhds.mul tendsto_inv_atTop_zero

end Papers.arxiv_2203_00909
