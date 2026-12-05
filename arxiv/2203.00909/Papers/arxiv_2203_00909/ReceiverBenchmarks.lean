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

public import Papers.arxiv_2203_00909.OptimalSplittingRatio

/-!
# Traditional CD/ED Receiver Benchmarks and Finite-SNR Mutual Information Gain (Appendix B)

This module formalizes the traditional coherent detection (CD) and envelope detection (ED) receiver
benchmarks and the finite-power mutual information performance gain expansion in Appendix B
(Equations (B.1)–(B.4), lines 413–441) of Yanyan Wang, Wanchun Liu, and Xiangyun Zhou,
*"Splitting Receiver with Joint Envelope and Coherent Detection"* (`arXiv:2203.00909v1`):

1. **Coherent Detection (CD) and Envelope Detection (ED) Mutual Information Benchmarks (Appendix B,
   Equations (B.1)–(B.2))**:
   - `cdMutualInfo` (Appendix B, line 417) and `highSNRMutualInfo_one`, together with asymptotic
     tightness `tendsto_highSNRMutualInfo_one_sub_cdMutualInfo_atTop` as $P \to \infty$
     (Proposition 1, line 224).
   - `edMutualInfoUpperBound` (Equation (B.2), , line 423) and asymptotic
     dominance of CD over ED in high SNR (`tendsto_cdMutualInfo_sub_edMutualInfoUpperBound_atTop`
     and `eventually_edMutualInfoUpperBound_lt_cdMutualInfo`, Appendix B, lines 426–427).
2. **Finite-SNR Mutual Information Performance Gain (Appendix B, Equations (B.3)–(B.4))**:
   - `finiteSNRPerformanceGainAt`, `finiteSNRPerformanceGain`, and `eqB4RHS` (Equations (B.3)–(B.4),
     , ), with exact equivalence
     `finiteSNRPerformanceGainAt_eq_eqB4RHS` and high-SNR limit
     `tendsto_finiteSNRPerformanceGainAt_atTop`.

## Main declarations

- `Papers.arxiv_2203_00909.cdMutualInfo`, `Papers.arxiv_2203_00909.highSNRMutualInfo_one`,
  `Papers.arxiv_2203_00909.tendsto_highSNRMutualInfo_one_sub_cdMutualInfo_atTop`
- `Papers.arxiv_2203_00909.edMutualInfoUpperBound`,
  `Papers.arxiv_2203_00909.tendsto_cdMutualInfo_sub_edMutualInfoUpperBound_atTop`,
  `Papers.arxiv_2203_00909.eventually_edMutualInfoUpperBound_lt_cdMutualInfo`
- `Papers.arxiv_2203_00909.finiteSNRPerformanceGainAt`,
  `Papers.arxiv_2203_00909.finiteSNRPerformanceGain`,
  `Papers.arxiv_2203_00909.eqB4RHS`,
  `Papers.arxiv_2203_00909.finiteSNRPerformanceGainAt_eq_eqB4RHS`,
  `Papers.arxiv_2203_00909.tendsto_finiteSNRPerformanceGainAt_atTop`
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Coherent (CD) and Envelope (ED) Receiver Benchmarks (Appendix B, Eqs. (B.1)–(B.2)) -/

/-- **Appendix B, Equation (B.1)** (line 417): achievable mutual information of the traditional
coherent detection (CD) receiver ($\rho = 1$),
$$\mathcal{I}(\tilde{X}; \tilde{Y}_1, Y_2)\big|_{\rho = 1} =
\log_2\left(1 + \frac{P\|\tilde{h}\|^2}{\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2}\right).$$
-/
noncomputable def cdMutualInfo (P h_sq σ_A_sq σ_cov_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + P * h_sq / (σ_A_sq + σ_cov_sq))

/-- Definitional unfolding of `cdMutualInfo`. -/
theorem cdMutualInfo_def (P h_sq σ_A_sq σ_cov_sq : ℝ) :
    cdMutualInfo P h_sq σ_A_sq σ_cov_sq =
      Real.logb 2 (1 + P * h_sq / (σ_A_sq + σ_cov_sq)) := rfl

/-- At $\rho = 1$, `asymptoticObjective` evaluates to $(\sigma_{\mathrm{A}}^2 +
\sigma_{\mathrm{cov}}^2)^{-2}$. -/
@[simp, grind =]
theorem asymptoticObjective_one {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hrec : σ_rec_sq ≠ 0) :
    asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq 1 = ((σ_A_sq + σ_cov_sq) ^ 2)⁻¹ := by
  rw [asymptoticObjective_def]
  have h2 : 2 * σ_rec_sq ≠ 0 := mul_ne_zero two_ne_zero hrec
  have halg :
      (1 : ℝ) * (σ_cov_sq * (1 - 1) + 2 * 1 * σ_rec_sq) /
          ((1 * σ_A_sq + σ_cov_sq) *
            (2 * σ_rec_sq * σ_A_sq * 1 + σ_cov_sq * σ_A_sq * (1 - 1) +
              2 * σ_rec_sq * σ_cov_sq)) =
        (2 * σ_rec_sq) / ((2 * σ_rec_sq) * (σ_A_sq + σ_cov_sq) ^ 2) := by
    congr 1 <;> ring
  rw [halg, div_mul_eq_div_div, div_self h2, one_div]

/-- At $\rho = 1$, the high-SNR approximation `highSNRMutualInfo` of Equation (7) simplifies to
$\log_2\left(\frac{P h_{\mathrm{sq}} + \sigma_{\mathrm{A}}^2}{\sigma_{\mathrm{A}}^2 +
\sigma_{\mathrm{cov}}^2}\right)$. -/
theorem highSNRMutualInfo_one {P h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hP : 0 < P) (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq 1 =
      Real.logb 2 ((P * h_sq + σ_A_sq) / (σ_A_sq + σ_cov_sq)) := by
  rw [highSNRMutualInfo_eq_half_logb_mul_highSNRRatioFactor hP hh hA hcov hrec zero_lt_one le_rfl]
  have hPh : (P * h_sq) ≠ 0 := (mul_pos hP hh).ne'
  have hrec_ne : 2 * σ_rec_sq ≠ 0 := (mul_pos two_pos hrec).ne'
  have hAcov : σ_A_sq + σ_cov_sq ≠ 0 := (add_pos hA hcov).ne'
  have hratio :
      ((P * h_sq + σ_A_sq) ^ 2 / (P * h_sq)) *
          highSNRRatioFactor (P * h_sq) σ_A_sq σ_cov_sq σ_rec_sq 1 =
        ((P * h_sq + σ_A_sq) / (σ_A_sq + σ_cov_sq)) ^ 2 := by
    rw [highSNRRatioFactor_def]
    field_simp [hPh, hrec_ne, hAcov]
    ring
  have hpos : 0 < (P * h_sq + σ_A_sq) / (σ_A_sq + σ_cov_sq) := by positivity
  rw [hratio, Real.logb_pow, Nat.cast_ofNat]
  ring

/-- **Asymptotic tightness of Equation (7) at $\rho = 1$ (Proposition 1, line 224)**:
as $P \to \infty$, the difference between the high-SNR approximation `highSNRMutualInfo` at
$\rho = 1$ and the exact CD mutual information `cdMutualInfo` converges to $0$. -/
theorem tendsto_highSNRMutualInfo_one_sub_cdMutualInfo_atTop
    {h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    Tendsto
      (fun P : ℝ ↦
        highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq 1 -
          cdMutualInfo P h_sq σ_A_sq σ_cov_sq)
      atTop (𝓝 0) := by
  have hlim_arg :
      Tendsto
        (fun P : ℝ ↦
          1 - σ_cov_sq * (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹)
        atTop (𝓝 1) := by
    have hinv :
        Tendsto (fun P : ℝ ↦ (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_atTop_add_const_right atTop (σ_A_sq + σ_cov_sq)
          (tendsto_id.atTop_mul_const hh)).congr fun P ↦ by simp; ring)
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hlog :
      Tendsto
        (fun P : ℝ ↦
          Real.logb 2 (1 - σ_cov_sq * (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹))
        atTop (𝓝 (Real.logb 2 1)) :=
    hlim_arg.logb one_ne_zero
  rw [Real.logb_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  have hPhA : 0 < P * h_sq + σ_A_sq := add_pos hPh hA
  have hPhAcov : 0 < P * h_sq + σ_A_sq + σ_cov_sq := add_pos hPhA hcov
  rw [highSNRMutualInfo_one hP hh hA hcov hrec, cdMutualInfo_def]
  have hcd_arg :
      1 + P * h_sq / (σ_A_sq + σ_cov_sq) =
        (P * h_sq + σ_A_sq + σ_cov_sq) / (σ_A_sq + σ_cov_sq) := by
    rw [one_add_div hAcov.ne']
    ring
  rw [hcd_arg, ← Real.logb_div (div_pos hPhA hAcov).ne' (div_pos hPhAcov hAcov).ne']
  congr 1
  field_simp [hAcov.ne', hPhAcov.ne']
  ring

/-- **Appendix B, Equation (B.2)** (, line 423): high-SNR upper bound on the
mutual information of the traditional envelope detection (ED) receiver ($\rho = 0$),
$$\mathcal{I}(\tilde{X}; Y_2) \le
\frac{1}{2}\log_2\left(\frac{P\|\tilde{h}\|^2}{\sigma_{\mathrm{A}}^2}\right) +
\frac{1}{2}\log_2\left(\frac{e}{2\pi}\right).$$ -/
noncomputable def edMutualInfoUpperBound (P h_sq σ_A_sq : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2 (P * h_sq / σ_A_sq) +
    2⁻¹ * Real.logb 2 (Real.exp 1 / (2 * Real.pi))

/-- Definitional unfolding of `edMutualInfoUpperBound`. -/
theorem edMutualInfoUpperBound_def (P h_sq σ_A_sq : ℝ) :
    edMutualInfoUpperBound P h_sq σ_A_sq =
      2⁻¹ * Real.logb 2 (P * h_sq / σ_A_sq) +
        2⁻¹ * Real.logb 2 (Real.exp 1 / (2 * Real.pi)) := rfl

/-- As $P \to \infty$, the CD mutual information $\mathcal{I}_{\mathrm{CD}}(P)$ grows to $+\infty$.
-/
theorem tendsto_cdMutualInfo_atTop {h_sq σ_A_sq σ_cov_sq : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) :
    Tendsto (fun P : ℝ ↦ cdMutualInfo P h_sq σ_A_sq σ_cov_sq) atTop atTop := by
  have hAcov : 0 < (σ_A_sq + σ_cov_sq)⁻¹ := inv_pos.mpr (add_pos hA hcov)
  have hlin : Tendsto (fun P : ℝ ↦ 1 + P * (h_sq * (σ_A_sq + σ_cov_sq)⁻¹)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (tendsto_id.atTop_mul_const (mul_pos hh hAcov))
  refine ((Real.tendsto_logb_atTop one_lt_two).comp hlin).congr fun P ↦ ?_
  simp only [Function.comp_apply, cdMutualInfo_def, div_eq_mul_inv, mul_assoc]

/-- **Asymptotic dominance of the CD receiver over the ED receiver (Appendix B, lines 426–427)**:
because $\mathcal{I}_{\mathrm{CD}}(P)$ scales as $\log_2 P$ while the ED upper bound
$\mathcal{I}_{\mathrm{ED}}^{\mathrm{ub}}(P)$ scales as $\frac{1}{2}\log_2 P$, their difference
diverges to $+\infty$ as $P \to \infty$. -/
theorem tendsto_cdMutualInfo_sub_edMutualInfoUpperBound_atTop
    {h_sq σ_A_sq σ_cov_sq : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) :
    Tendsto
      (fun P : ℝ ↦ cdMutualInfo P h_sq σ_A_sq σ_cov_sq - edMutualInfoUpperBound P h_sq σ_A_sq)
      atTop atTop := by
  let c : ℝ :=
    2⁻¹ * Real.logb 2 (h_sq * σ_A_sq / (σ_A_sq + σ_cov_sq) ^ 2) -
      2⁻¹ * Real.logb 2 (Real.exp 1 / (2 * Real.pi))
  have hhalf_pos : (0 : ℝ) < 2⁻¹ := by norm_num
  have hlogP :
      Tendsto (fun P : ℝ ↦ 2⁻¹ * Real.logb 2 P + c) atTop atTop :=
    tendsto_atTop_add_const_right atTop c
      ((Real.tendsto_logb_atTop one_lt_two).const_mul_atTop hhalf_pos)
  refine tendsto_atTop_mono' atTop ?_ hlogP
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  have hcd_ge :
      Real.logb 2 (P * h_sq / (σ_A_sq + σ_cov_sq)) ≤ cdMutualInfo P h_sq σ_A_sq σ_cov_sq := by
    rw [cdMutualInfo_def]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hdecomp :
      Real.logb 2 (P * h_sq / (σ_A_sq + σ_cov_sq)) - edMutualInfoUpperBound P h_sq σ_A_sq =
        2⁻¹ * Real.logb 2 P + c := by
    rw [edMutualInfoUpperBound_def]
    have h1 :
        Real.logb 2 (P * h_sq / (σ_A_sq + σ_cov_sq)) =
          2⁻¹ * Real.logb 2 ((P * h_sq / (σ_A_sq + σ_cov_sq)) ^ 2) := by
      rw [Real.logb_pow, Nat.cast_ofNat]
      ring
    have hsq_pos : 0 < (P * h_sq / (σ_A_sq + σ_cov_sq)) ^ 2 := by positivity
    have hdiv_pos : 0 < P * h_sq / σ_A_sq := by positivity
    have hconst_pos : 0 < h_sq * σ_A_sq / (σ_A_sq + σ_cov_sq) ^ 2 := by positivity
    have hquot :
        (P * h_sq / (σ_A_sq + σ_cov_sq)) ^ 2 / (P * h_sq / σ_A_sq) =
          P * (h_sq * σ_A_sq / (σ_A_sq + σ_cov_sq) ^ 2) := by
      field_simp [hP.ne', hh.ne', hA.ne', hAcov.ne']
    rw [h1]
    have hsub :
        2⁻¹ * Real.logb 2 ((P * h_sq / (σ_A_sq + σ_cov_sq)) ^ 2) -
            (2⁻¹ * Real.logb 2 (P * h_sq / σ_A_sq) +
              2⁻¹ * Real.logb 2 (Real.exp 1 / (2 * Real.pi))) =
          2⁻¹ * (Real.logb 2 ((P * h_sq / (σ_A_sq + σ_cov_sq)) ^ 2) -
            Real.logb 2 (P * h_sq / σ_A_sq)) -
            2⁻¹ * Real.logb 2 (Real.exp 1 / (2 * Real.pi)) := by ring
    rw [hsub, ← Real.logb_div hsq_pos.ne' hdiv_pos.ne', hquot,
      Real.logb_mul hP.ne' hconst_pos.ne']
    dsimp [c]
    ring
  linarith

/-- For all sufficiently large transmit powers $P$, the CD mutual information strictly exceeds the
ED mutual information upper bound ($\mathcal{I}|_{\rho=0} < \mathcal{I}|_{\rho=1}$, Appendix B,
line 427). -/
theorem eventually_edMutualInfoUpperBound_lt_cdMutualInfo
    {h_sq σ_A_sq σ_cov_sq : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) :
    ∀ᶠ P : ℝ in atTop,
      edMutualInfoUpperBound P h_sq σ_A_sq < cdMutualInfo P h_sq σ_A_sq σ_cov_sq := by
  filter_upwards
    [(tendsto_cdMutualInfo_sub_edMutualInfoUpperBound_atTop hh hA hcov).eventually_gt_atTop 0]
    with P hP
  linarith

/-! ### 2. Finite-SNR Mutual Information Performance Gain (Appendix B, Eqs. (B.3)–(B.4)) -/

/-- Mutual information performance gain of the ED-CD splitting receiver at splitting ratio $\rho$
relative to the CD receiver ($\rho = 1$) at transmit power $P$ (Appendix B, Equations (B.3)–(B.4),
lines 431–438). -/
noncomputable def finiteSNRPerformanceGainAt
    (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ -
    cdMutualInfo P h_sq σ_A_sq σ_cov_sq

/-- Definitional unfolding of `finiteSNRPerformanceGainAt`. -/
theorem finiteSNRPerformanceGainAt_def
    (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      highSNRMutualInfo P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ -
        cdMutualInfo P h_sq σ_A_sq σ_cov_sq := rfl

/-- **Appendix B, Equations (B.3)–(B.4)** (, , lines
431–438): mutual information performance gain $G_{\mathrm{MI}}$ evaluated at the optimal splitting
ratio $\rho^* = \mathrm{optimalSplittingRatio}(\sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2,
\sigma_{\mathrm{rec}}^2)$. -/
noncomputable def finiteSNRPerformanceGain
    (P h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ) : ℝ :=
  finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq
    (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq)

/-- Definitional unfolding of `finiteSNRPerformanceGain`. -/
theorem finiteSNRPerformanceGain_def
    (P h_sq σ_A_sq σ_cov_sq σ_rec_sq : ℝ) :
    finiteSNRPerformanceGain P h_sq σ_A_sq σ_cov_sq σ_rec_sq =
      finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq
        (optimalSplittingRatio σ_A_sq σ_cov_sq σ_rec_sq) := rfl

/-- **Appendix B, Equation (B.4) RHS** (, lines 439–440): two-logarithm
representation of the performance gain at splitting ratio $\rho$. -/
noncomputable def eqB4RHS (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) : ℝ :=
  2⁻¹ * Real.logb 2
      ((2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq)) /
        (σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) + 2 * σ_cov_sq * σ_rec_sq)) +
    2⁻¹ * Real.logb 2
      ((P * h_sq + σ_A_sq) ^ 2 * ρ * (σ_A_sq + σ_cov_sq) ^ 2 /
        (P * h_sq * (ρ * σ_A_sq + σ_cov_sq) * (P * h_sq + σ_A_sq + σ_cov_sq) ^ 2))

/-- Definitional unfolding of `eqB4RHS`. -/
theorem eqB4RHS_def (P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ) :
    eqB4RHS P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      2⁻¹ * Real.logb 2
          ((2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq)) /
            (σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) +
              2 * σ_cov_sq * σ_rec_sq)) +
        2⁻¹ * Real.logb 2
          ((P * h_sq + σ_A_sq) ^ 2 * ρ * (σ_A_sq + σ_cov_sq) ^ 2 /
            (P * h_sq * (ρ * σ_A_sq + σ_cov_sq) *
              (P * h_sq + σ_A_sq + σ_cov_sq) ^ 2)) := rfl

/-- **Exact proof of Appendix B, Equation (B.4)** (, lines 438–440):
for every $P > 0$, $h_{\mathrm{sq}} > 0$, positive noise variances, and $\rho \in (0, 1]$,
`finiteSNRPerformanceGainAt` equals `eqB4RHS`. -/
theorem finiteSNRPerformanceGainAt_eq_eqB4RHS
    {P h_sq σ_A_sq σ_cov_sq ρ : ℝ}
    (hP : 0 < P) (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (σ_rec_sq : ℝ)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ =
      eqB4RHS P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ := by
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  have hPhA : 0 < P * h_sq + σ_A_sq := add_pos hPh hA
  have hPhAcov : 0 < P * h_sq + σ_A_sq + σ_cov_sq := add_pos hPhA hcov
  have hcd_sq :
      cdMutualInfo P h_sq σ_A_sq σ_cov_sq =
        2⁻¹ * Real.logb 2
          ((P * h_sq + σ_A_sq + σ_cov_sq) ^ 2 / (σ_A_sq + σ_cov_sq) ^ 2) := by
    rw [cdMutualInfo_def, one_add_div hAcov.ne']
    have harg :
        (σ_A_sq + σ_cov_sq + P * h_sq) / (σ_A_sq + σ_cov_sq) =
          (P * h_sq + σ_A_sq + σ_cov_sq) / (σ_A_sq + σ_cov_sq) := by ring
    rw [harg, ← div_pow]
    rw [Real.logb_pow, Nat.cast_ofNat]
    ring
  rw [finiteSNRPerformanceGainAt_def, highSNRMutualInfo_def, hcd_sq, eqB4RHS_def]
  have hfirst_eq :
      (σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * P * h_sq) /
          (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq) =
        (2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq)) /
          (σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) + 2 * σ_cov_sq * σ_rec_sq) := by
    congr 1 <;> ring
  have hterm1_pos :
      0 < ρ * (P * h_sq + σ_A_sq) ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq)) := by positivity
  have hcd_pos :
      0 < (P * h_sq + σ_A_sq + σ_cov_sq) ^ 2 / (σ_A_sq + σ_cov_sq) ^ 2 := by positivity
  have hsecond_eq :
      2⁻¹ * Real.logb 2 (ρ * (P * h_sq + σ_A_sq) ^ 2 / (P * h_sq * (ρ * σ_A_sq + σ_cov_sq))) -
          2⁻¹ * Real.logb 2 ((P * h_sq + σ_A_sq + σ_cov_sq) ^ 2 / (σ_A_sq + σ_cov_sq) ^ 2) =
        2⁻¹ * Real.logb 2
          ((P * h_sq + σ_A_sq) ^ 2 * ρ * (σ_A_sq + σ_cov_sq) ^ 2 /
            (P * h_sq * (ρ * σ_A_sq + σ_cov_sq) * (P * h_sq + σ_A_sq + σ_cov_sq) ^ 2)) := by
    rw [← mul_sub, ← Real.logb_div hterm1_pos.ne' hcd_pos.ne']
    congr 2
    have hden1 : ρ * σ_A_sq + σ_cov_sq ≠ 0 := by positivity
    field_simp [hPh.ne', hden1, hAcov.ne', hPhAcov.ne']
  rw [hfirst_eq, ← hsecond_eq]
  ring

/-- For any $\rho \in (0, 1]$, as $P \to \infty$, `finiteSNRPerformanceGainAt` converges to
$\frac{1}{2}\log_2\bigl((\sigma_{\mathrm{A}}^2 + \sigma_{\mathrm{cov}}^2)^2
f_\infty(\rho)\bigr)$. -/
theorem tendsto_finiteSNRPerformanceGainAt_atTop
    {h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ : ℝ}
    (hh : 0 < h_sq) (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1) :
    Tendsto
      (fun P : ℝ ↦ finiteSNRPerformanceGainAt P h_sq σ_A_sq σ_cov_sq σ_rec_sq ρ)
      atTop
      (𝓝 (2⁻¹ * Real.logb 2
        ((σ_A_sq + σ_cov_sq) ^ 2 * asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ))) := by
  have h1mρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hAcov : 0 < σ_A_sq + σ_cov_sq := add_pos hA hcov
  have hden1 : 0 < ρ * σ_A_sq + σ_cov_sq := add_pos (mul_pos hρ_pos hA) hcov
  have hden2 :
      0 < 2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq := by
    positivity
  have hnum_inf : 0 < σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq :=
    add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hPh_inv : Tendsto (fun P : ℝ ↦ (P * h_sq)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_const hh)
  have hPhAcov_inv :
      Tendsto (fun P : ℝ ↦ (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_atTop_add_const_right atTop (σ_A_sq + σ_cov_sq)
        (tendsto_id.atTop_mul_const hh)).congr fun P ↦ by simp; ring)
  have hfactor1 :
      Tendsto
        (fun P : ℝ ↦
          (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) +
            σ_cov_sq * (1 - ρ) * σ_A_sq * (P * h_sq)⁻¹)
        atTop (𝓝 (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hPh_inv)
  have hfactor2 :
      Tendsto
        (fun P : ℝ ↦ (1 - σ_cov_sq * (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹) ^ 2)
        atTop (𝓝 1) := by
    have hsub :
        Tendsto (fun P : ℝ ↦ 1 - σ_cov_sq * (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hPhAcov_inv)
    simpa using hsub.pow 2
  have harg_tendsto :
      Tendsto
        (fun P : ℝ ↦
          (σ_A_sq + σ_cov_sq) ^ 2 * ρ *
            ((σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) +
              σ_cov_sq * (1 - ρ) * σ_A_sq * (P * h_sq)⁻¹) *
            (1 - σ_cov_sq * (P * h_sq + σ_A_sq + σ_cov_sq)⁻¹) ^ 2 /
            ((ρ * σ_A_sq + σ_cov_sq) *
              (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
                2 * σ_rec_sq * σ_cov_sq)))
        atTop
        (𝓝 ((σ_A_sq + σ_cov_sq) ^ 2 * asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ)) := by
    have hmul :=
      (((tendsto_const_nhds (x := (σ_A_sq + σ_cov_sq) ^ 2 * ρ)).mul hfactor1).mul
        hfactor2).div_const
        ((ρ * σ_A_sq + σ_cov_sq) *
          (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq))
    have hlim_eq :
        (σ_A_sq + σ_cov_sq) ^ 2 * ρ * (σ_cov_sq * (1 - ρ) + 2 * ρ * σ_rec_sq) * 1 /
            ((ρ * σ_A_sq + σ_cov_sq) *
              (2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) +
                2 * σ_rec_sq * σ_cov_sq)) =
          (σ_A_sq + σ_cov_sq) ^ 2 * asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ := by
      rw [asymptoticObjective_def]
      ring
    rwa [← hlim_eq]
  have hlim_pos :
      0 < (σ_A_sq + σ_cov_sq) ^ 2 * asymptoticObjective σ_A_sq σ_cov_sq σ_rec_sq ρ := by
    rw [asymptoticObjective_def]
    positivity
  have hlog :=
    (tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul (harg_tendsto.logb (b := 2) hlim_pos.ne')
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
  have hPh : 0 < P * h_sq := mul_pos hP hh
  have hPhA : 0 < P * h_sq + σ_A_sq := add_pos hPh hA
  have hPhAcov : 0 < P * h_sq + σ_A_sq + σ_cov_sq := add_pos hPhA hcov
  rw [finiteSNRPerformanceGainAt_eq_eqB4RHS hP hh hA hcov σ_rec_sq hρ_pos hρ_le, eqB4RHS_def,
    ← mul_add]
  have hnum1_eq :
      2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq) =
        σ_cov_sq * (1 - ρ) * (P * h_sq + σ_A_sq) + 2 * ρ * σ_rec_sq * (P * h_sq) := by ring
  have hden2_eq :
      σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) + 2 * σ_cov_sq * σ_rec_sq =
        2 * σ_rec_sq * σ_A_sq * ρ + σ_cov_sq * σ_A_sq * (1 - ρ) + 2 * σ_rec_sq * σ_cov_sq := by
    ring
  have hnum1_pos :
      0 < 2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq) := by
    rw [hnum1_eq]
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  have hden2'_pos :
      0 < σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) + 2 * σ_cov_sq * σ_rec_sq := by
    rw [hden2_eq]
    exact hden2
  have harg1_pos :
      0 < (2 * P * h_sq * ρ * σ_rec_sq - (ρ - 1) * σ_cov_sq * (P * h_sq + σ_A_sq)) /
        (σ_A_sq * (-ρ * σ_cov_sq + 2 * ρ * σ_rec_sq + σ_cov_sq) + 2 * σ_cov_sq * σ_rec_sq) :=
    div_pos hnum1_pos hden2'_pos
  have harg2_pos :
      0 < (P * h_sq + σ_A_sq) ^ 2 * ρ * (σ_A_sq + σ_cov_sq) ^ 2 /
        (P * h_sq * (ρ * σ_A_sq + σ_cov_sq) * (P * h_sq + σ_A_sq + σ_cov_sq) ^ 2) := by
    positivity
  rw [← Real.logb_mul harg1_pos.ne' harg2_pos.ne']
  congr 2
  rw [hden2_eq]
  field_simp [hPh.ne', hPhAcov.ne', hden1.ne', hden2.ne']
  ring

end Papers.arxiv_2203_00909
