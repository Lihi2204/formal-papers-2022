module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson de Souza Junior, Taufik Abrao,
   "RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-m Channels",
   arXiv:2204.01900 (v1), https://arxiv.org/abs/2204.01900. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Papers.arxiv_2204_01900.HarvestedPower

/-!
# Device 1 Outage Probability Analysis

This module formalizes the outage probability analysis for the cell-center full-duplex
power-splitting relay device $D_1$ in the RIS-aided cooperative FD-SWIPT-NOMA downlink over
Nakagami-$m$ fading channels.

## Main declarations

* `Papers.arxiv_2204_01900.xi1`, `Papers.arxiv_2204_01900.xi2`,
  `Papers.arxiv_2204_01900.outageProbD1`: normalized decoding thresholds $\xi_1, \xi_2$ and exact
  joint SIC outage probability $P_{\mathrm{out}}^{D_1}$.
* `Papers.arxiv_2204_01900.outageProbD1_eq_one_of_alpha2_le`,
  `Papers.arxiv_2204_01900.sinrD1x2_ge_iff`, `Papers.arxiv_2204_01900.sinrD1x1_ge_iff`,
  `Papers.arxiv_2204_01900.outageProbD1_eq_prob_lt_max`: degenerate NOMA allocation regime
  ($\alpha_2 \le \alpha_1 \gamma_{th2} \implies P_{\mathrm{out}}^{D_1} = 1$) and reduction of the
  SIC outage event to a maximum-threshold event for $X_1^2$.
* `Papers.arxiv_2204_01900.outageProbD1NoSIFormula`,
  `Papers.arxiv_2204_01900.outageProbD1_no_si`,
  `Papers.arxiv_2204_01900.outageProbD1_rho_zero`: closed-form incomplete-Gamma outage expression
  in the interference-free regime ($\rho = 0$ or $\omega = 0$).
* `Papers.arxiv_2204_01900.gammaExpOutageTerm`,
  `Papers.arxiv_2204_01900.prob_gamma_lt_xi_mul_exp_add`,
  `Papers.arxiv_2204_01900.outageProbD1CoopFormula`,
  `Papers.arxiv_2204_01900.outageProbD1_cooperative`,
  `Papers.arxiv_2204_01900.outageProbD1_cooperative_system`: reusable Gamma-Exponential tail
  convolution identity and closed-form cooperative Device 1 outage theorem.
* `Papers.arxiv_2204_01900.erratum_theo_OPD1_spurious_mean_cond`,
  `Papers.arxiv_2204_01900.gammaExpOutageTermSource`,
  `Papers.arxiv_2204_01900.erratum_theo_OPD1_missing_exponent`,
  `Papers.arxiv_2204_01900.erratum_theo_OPD1_missing_exponent_outage`: genuine-carrier
  counterexamples to the spurious mean-inequality unit-outage branch and the omitted $k_1$ exponent
  in the printed cooperative formula.

## Source correspondence

* `arXiv:2204.01900v1`, Section IV-A (Theorem 1, Eqs. (27), (28), and (29)).
* `arXiv:2204.01900v1`, Appendix B (Eqs. (44), (46), and (47)).
-/

public section

namespace Papers.arxiv_2204_01900

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Normalized SINR Thresholds and Device 1 Outage Definition -/

/-- Normalized SINR threshold $\xi_1 = \frac{\gamma_{th}}{P_t (1 - \rho) \alpha_1}$ for $D_1$
decoding its own message $x_1$ after successive interference cancellation. -/
noncomputable def xi1 (γth Pt ρ α1 : ℝ) : ℝ :=
  γth / (Pt * (1 - ρ) * α1)

theorem xi1_def (γth Pt ρ α1 : ℝ) :
    xi1 γth Pt ρ α1 = γth / (Pt * (1 - ρ) * α1) := by
  rfl

@[simp, grind =]
theorem xi1_zero_left (Pt ρ α1 : ℝ) :
    xi1 0 Pt ρ α1 = 0 := by
  simp [xi1_def]

/-- Strict positivity of `xi1` when $\gamma_{th} > 0$, $P_t > 0$, $\rho < 1$, and $\alpha_1 > 0$. -/
theorem xi1_pos {γth Pt ρ α1 : ℝ} (hγ : 0 < γth) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 < α1) :
    0 < xi1 γth Pt ρ α1 := by
  rw [xi1_def]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  positivity

/-- Normalized SINR threshold
$\xi_2 = \frac{\gamma_{th2}}{P_t (1 - \rho) (\alpha_2 - \alpha_1 \gamma_{th2})}$ for $D_1$ decoding
the cell-edge message $x_2$ prior to SIC. -/
noncomputable def xi2 (γth2 Pt ρ α1 α2 : ℝ) : ℝ :=
  γth2 / (Pt * (1 - ρ) * (α2 - α1 * γth2))

theorem xi2_def (γth2 Pt ρ α1 α2 : ℝ) :
    xi2 γth2 Pt ρ α1 α2 = γth2 / (Pt * (1 - ρ) * (α2 - α1 * γth2)) := by
  rfl

@[simp, grind =]
theorem xi2_zero_left (Pt ρ α1 α2 : ℝ) :
    xi2 0 Pt ρ α1 α2 = 0 := by
  simp [xi2_def]

/-- Strict positivity of `xi2` when $\gamma_{th2} > 0$, $P_t > 0$, $\rho < 1$, and
$\alpha_1 \gamma_{th2} < \alpha_2$. -/
theorem xi2_pos {γth2 Pt ρ α1 α2 : ℝ} (hγ2 : 0 < γth2) (hPt : 0 < Pt) (hρ : ρ < 1)
    (hα : α1 * γth2 < α2) :
    0 < xi2 γth2 Pt ρ α1 α2 := by
  rw [xi2_def]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  positivity

/-- Outage probability $P_{\mathrm{out}}^{D_1} = 1 - \mathbb{P}(\mathrm{SINR}_{D_1}^{x_2} \ge
\gamma_{th2} \wedge \mathrm{SINR}_{D_1}^{x_1} \ge \gamma_{th})$ of device $D_1$. -/
noncomputable def outageProbD1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h1Sq isi : Ω → ℝ)
    (Pt ρ α1 α2 σSq γth γth2 : ℝ) : ℝ :=
  1 - P.real {ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
    γth ≤ sinrD1x1 (h1Sq ω) (isi ω) Pt ρ α1 σSq}

theorem outageProbD1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (h1Sq isi : Ω → ℝ)
    (Pt ρ α1 α2 σSq γth γth2 : ℝ) :
    outageProbD1 P h1Sq isi Pt ρ α1 α2 σSq γth γth2 =
      1 - P.real {ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
        γth ≤ sinrD1x1 (h1Sq ω) (isi ω) Pt ρ α1 σSq} := by
  rfl

/-! ### Degenerate Power Allocation Branch and Maximum-Threshold Reduction -/

/-- Pointwise strict upper bound $\mathrm{SINR}_{D_1}^{x_2} < \gamma_{th2}$ whenever
$\alpha_2 \le \alpha_1 \gamma_{th2}$, $\sigma^2 > 0$, $\gamma_{th2} > 0$, and the channel/power
quantities are physically nonnegative. -/
theorem sinrD1x2_lt_of_alpha2_le {h1Sq isi Pt ρ α1 α2 σSq γth2 : ℝ} (hh1 : 0 ≤ h1Sq)
    (hisi : 0 ≤ isi) (hPt : 0 ≤ Pt) (hρ : ρ ≤ 1) (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hγ2 : 0 < γth2)
    (hα : α2 ≤ α1 * γth2) :
    sinrD1x2 h1Sq isi Pt ρ α1 α2 σSq < γth2 := by
  rw [sinrD1x2_def]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have hprod : 0 ≤ h1Sq * (1 - ρ) * Pt := by positivity
  have hden : 0 < h1Sq * (1 - ρ) * Pt * α1 + isi + σSq := by positivity
  rw [div_lt_iff₀ hden]
  have hle : h1Sq * (1 - ρ) * Pt * α2 ≤ h1Sq * (1 - ρ) * Pt * (α1 * γth2) :=
    mul_le_mul_of_nonneg_left hα hprod
  have hnoise : 0 < (isi + σSq) * γth2 := by positivity
  linarith

/-- In the degenerate NOMA power-allocation regime $\alpha_2 \le \alpha_1 \gamma_{th2}$ (covering
both $\alpha_2 < \alpha_1 \gamma_{th2}$ and the boundary $\alpha_2 = \alpha_1 \gamma_{th2}$), the
SIC prior-decoding stage fails almost everywhere and $P_{\mathrm{out}}^{D_1} = 1$. -/
theorem outageProbD1_eq_one_of_alpha2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h1Sq isi : Ω → ℝ} {Pt ρ α1 α2 σSq γth2 : ℝ}
    (hae : ∀ᵐ ω ∂P, 0 ≤ h1Sq ω ∧ 0 ≤ isi ω) (hPt : 0 ≤ Pt) (hρ : ρ ≤ 1) (hα1 : 0 ≤ α1)
    (hσ : 0 < σSq) (hγ2 : 0 < γth2) (hα : α2 ≤ α1 * γth2) (γth : ℝ) :
    outageProbD1 P h1Sq isi Pt ρ α1 α2 σSq γth γth2 = 1 := by
  rw [outageProbD1_def]
  have hnull :
      P {ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
          γth ≤ sinrD1x1 (h1Sq ω) (isi ω) Pt ρ α1 σSq} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    intro hnonneg
    exact not_lt_of_ge hω.1
      (sinrD1x2_lt_of_alpha2_le hnonneg.1 hnonneg.2 hPt hρ hα1 hσ hγ2 hα)
  simp [Measure.real, hnull]

/-- Algebraic threshold equivalence for decoding $x_2$ at $D_1$ in the feasible NOMA regime
$\alpha_1 \gamma_{th2} < \alpha_2$:
$\gamma_{th2} \le \mathrm{SINR}_{D_1}^{x_2} \iff \xi_2 (I_{\mathrm{SI}} + \sigma^2) \le |h_1|^2$. -/
theorem sinrD1x2_ge_iff {h1Sq isi Pt ρ α1 α2 σSq γth2 : ℝ} (hh1 : 0 ≤ h1Sq) (hisi : 0 ≤ isi)
    (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hα : α1 * γth2 < α2) :
    γth2 ≤ sinrD1x2 h1Sq isi Pt ρ α1 α2 σSq ↔
      xi2 γth2 Pt ρ α1 α2 * (isi + σSq) ≤ h1Sq := by
  rw [sinrD1x2_def, xi2_def]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  have hden : 0 < h1Sq * (1 - ρ) * Pt * α1 + isi + σSq := by positivity
  have hfac : 0 < Pt * (1 - ρ) * (α2 - α1 * γth2) := by positivity
  rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hfac]
  constructor <;> intro h <;> linarith

/-- Algebraic threshold equivalence for decoding $x_1$ after SIC at $D_1$:
$\gamma_{th} \le \mathrm{SINR}_{D_1}^{x_1} \iff \xi_1 (I_{\mathrm{SI}} + \sigma^2) \le |h_1|^2$. -/
theorem sinrD1x1_ge_iff {isi Pt ρ α1 σSq : ℝ} (hisi : 0 ≤ isi) (hPt : 0 < Pt) (hρ : ρ < 1)
    (hα1 : 0 < α1) (hσ : 0 < σSq) (h1Sq γth : ℝ) :
    γth ≤ sinrD1x1 h1Sq isi Pt ρ α1 σSq ↔
      xi1 γth Pt ρ α1 * (isi + σSq) ≤ h1Sq := by
  rw [sinrD1x1_def, xi1_def]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hden : 0 < isi + σSq := by positivity
  have hfac : 0 < Pt * (1 - ρ) * α1 := by positivity
  rw [le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hfac]
  constructor <;> intro h <;> linarith

/-- Reduction of the Device 1 outage probability to the probability that the small-scale squared
cascade amplitude $X_1^2$ falls below the maximum of the two normalized interference-plus-noise
thresholds. -/
theorem outageProbD1_eq_prob_lt_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X1Sq isi : Ω → ℝ} {Pt ρ α1 α2 βss βs1 σSq γth2 : ℝ}
    (hX1_meas : AEMeasurable X1Sq P) (hisi_meas : AEMeasurable isi P)
    (hae : ∀ᵐ ω ∂P, 0 ≤ X1Sq ω ∧ 0 ≤ isi ω) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 < α1)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hσ : 0 < σSq) (hα : α1 * γth2 < α2) (γth : ℝ) :
    outageProbD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 α2 σSq γth γth2 =
      P.real {ω | X1Sq ω < max (xi1 γth Pt ρ α1 * (isi ω + σSq) / (βss * βs1))
        (xi2 γth2 Pt ρ α1 α2 * (isi ω + σSq) / (βss * βs1))} := by
  rw [outageProbD1_def]
  let E : Set Ω :=
    {ω | X1Sq ω < max (xi1 γth Pt ρ α1 * (isi ω + σSq) / (βss * βs1))
      (xi2 γth2 Pt ρ α1 α2 * (isi ω + σSq) / (βss * βs1))}
  have hE_null : NullMeasurableSet E P :=
    nullMeasurableSet_lt hX1_meas (by fun_prop)
  have hβ : 0 < βss * βs1 := mul_pos hβss hβs1
  have hcongr :
      ({ω | γth2 ≤ sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
          γth ≤ sinrD1x1 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 σSq} : Set Ω) =ᵐ[P] Eᶜ := by
    filter_upwards [hae] with ω hω
    have hh1 : 0 ≤ βss * βs1 * X1Sq ω := mul_nonneg hβ.le hω.1
    simp only [mem_ofPred_eq, mem_compl_iff, E, not_lt, max_le_iff,
      sinrD1x2_ge_iff hh1 hω.2 hPt hρ hα1.le hσ hα,
      sinrD1x1_ge_iff hω.2 hPt hρ hα1 hσ, div_le_iff₀ hβ]
    rw [mul_comm (X1Sq ω) (βss * βs1)]
    exact and_comm
  rw [measureReal_congr hcongr, measureReal_compl₀ hE_null, probReal_univ]
  ring

/-! ### Interference-Free Regime ($\rho = 0$ or $\omega = 0$) -/

/-- Closed-form Device 1 outage probability expression in the absence of residual self-interference
($\rho = 0$ or $\omega = 0$). -/
noncomputable def outageProbD1NoSIFormula (k1 θ1 βss βs1 σSq ξ1 ξ2 : ℝ) : ℝ :=
  if ξ2 < ξ1 then
    TauCeti.lowerIncompleteGamma k1 (ξ1 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1
  else
    TauCeti.lowerIncompleteGamma k1 (ξ2 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1

theorem outageProbD1NoSIFormula_def (k1 θ1 βss βs1 σSq ξ1 ξ2 : ℝ) :
    outageProbD1NoSIFormula k1 θ1 βss βs1 σSq ξ1 ξ2 =
      if ξ2 < ξ1 then
        TauCeti.lowerIncompleteGamma k1 (ξ1 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1
      else
        TauCeti.lowerIncompleteGamma k1 (ξ2 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 := by
  rfl

private lemma outageProbD1NoSIFormula_eq_max (k1 θ1 βss βs1 σSq ξ1 ξ2 : ℝ) :
    outageProbD1NoSIFormula k1 θ1 βss βs1 σSq ξ1 ξ2 =
      TauCeti.lowerIncompleteGamma k1 (max ξ1 ξ2 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 := by
  rw [outageProbD1NoSIFormula_def]
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h)]

/-- Closed-form Device 1 outage probability when the residual self-interference power vanishes
almost everywhere ($I_{\mathrm{SI}} = 0$ a.e., covering both $\rho = 0$ and $\omega = 0$) under
$X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1)$. -/
theorem outageProbD1_no_si {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X1Sq isi : Ω → ℝ}
    {k1 θ1 Pt ρ α1 α2 βss βs1 σSq γth2 : ℝ} (hisi : isi =ᵐ[P] 0)
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 < α1)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hσ : 0 < σSq) (hα : α1 * γth2 < α2) (γth : ℝ) :
    outageProbD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 α2 σSq γth γth2 =
      outageProbD1NoSIFormula k1 θ1 βss βs1 σSq (xi1 γth Pt ρ α1) (xi2 γth2 Pt ρ α1 α2) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  have hX1_pos : ∀ᵐ ω ∂P, 0 < X1Sq ω :=
    (hX1.ae_iff (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure k1 θ1⁻¹)
  have hae : ∀ᵐ ω ∂P, 0 ≤ X1Sq ω ∧ 0 ≤ isi ω := by
    filter_upwards [hX1_pos, hisi] with ω h1 h2
    exact ⟨h1.le, by simp [h2]⟩
  have hisi_meas : AEMeasurable isi P := aemeasurable_const.congr hisi.symm
  rw [outageProbD1_eq_prob_lt_max hX1.aemeasurable hisi_meas hae hPt hρ hα1 hβss hβs1 hσ hα γth,
    outageProbD1NoSIFormula_eq_max]
  set ξm := max (xi1 γth Pt ρ α1) (xi2 γth2 Pt ρ α1 α2)
  let c := ξm * σSq / (βss * βs1)
  have hβ : 0 < βss * βs1 := mul_pos hβss hβs1
  have hevent :
      ({ω | X1Sq ω < max (xi1 γth Pt ρ α1 * (isi ω + σSq) / (βss * βs1))
          (xi2 γth2 Pt ρ α1 α2 * (isi ω + σSq) / (βss * βs1))} : Set Ω) =ᵐ[P]
        {ω | X1Sq ω < c} := by
    filter_upwards [hisi] with ω hω
    have h0 : isi ω = 0 := hω
    have hmax :
        max (xi1 γth Pt ρ α1 * (0 + σSq) / (βss * βs1))
            (xi2 γth2 Pt ρ α1 α2 * (0 + σSq) / (βss * βs1)) = c := by
      simp only [zero_add, c, ξm, div_eq_mul_inv]
      rw [← max_mul_of_nonneg _ _ (inv_nonneg.mpr hβ.le), ← max_mul_of_nonneg _ _ hσ.le]
    simp only [h0, hmax]
  rw [measureReal_congr hevent, hX1.measureReal_eq measurableSet_Iio]
  change (ProbabilityTheory.gammaMeasure k1 θ1⁻¹).real (Iio c) = _
  rw [measureReal_congr Iio_ae_eq_Iic,
    TauCeti.Probability.measureReal_Iic_gammaMeasure hk1 (inv_pos.mpr hθ1) c,
    TauCeti.regularizedGamma_eq_div]
  congr 2
  simp only [c]
  have hθ_ne : θ1 ≠ 0 := hθ1.ne'
  have hβ_ne : βss * βs1 ≠ 0 := hβ.ne'
  field_simp

/-- Direct specialization of `outageProbD1_no_si` to the non-cooperative power-splitting mode
$\rho = 0$ on the exact non-linear EH self-interference model
$I_{\mathrm{SI}}(\omega) = |h_{\mathrm{SI}}(\omega)|^2 P_H(0)$. -/
theorem outageProbD1_rho_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X1Sq : Ω → ℝ} (hSISq : Ω → ℝ) {k1 θ1 Pt α1 α2 βss βs1 σSq γth2 : ℝ} (Pth a b γth : ℝ)
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hPt : 0 < Pt) (hα1 : 0 < α1) (hβss : 0 < βss)
    (hβs1 : 0 < βs1) (hσ : 0 < σSq) (hα : α1 * γth2 < α2) :
    outageProbD1 P (fun ω ↦ βss * βs1 * X1Sq ω)
        (fun ω ↦ hSISq ω * harvestedPower Pth a b 0 (Pt * (βss * βs1 * X1Sq ω)))
        Pt 0 α1 α2 σSq γth γth2 =
      outageProbD1NoSIFormula k1 θ1 βss βs1 σSq (xi1 γth Pt 0 α1) (xi2 γth2 Pt 0 α1 α2) := by
  refine outageProbD1_no_si ?_ hX1 hk1 hθ1 hPt zero_lt_one hα1 hβss hβs1 hσ hα γth
  exact Eventually.of_forall fun ω ↦ by simp [harvestedPower_rho_zero]

/-! ### Gamma-Exponential Tail Convolution and Cooperative Outage Probability -/

/-- Closed-form Gamma-Exponential outage functional
$\frac{\gamma(k_1, \frac{\xi \sigma^2}{\theta_1 \beta_{ss}\beta_{s1}})}{\Gamma(k_1)} +
\frac{e^{\sigma^2 / \mu_{\mathrm{SI}}} (\xi \mu_{\mathrm{SI}})^{k_1}}{\Gamma(k_1)}
\frac{\Gamma(k_1, \xi \sigma^2 (\frac{1}{\theta_1 \beta_{ss}\beta_{s1}} +
\frac{1}{\xi \mu_{\mathrm{SI}}}))}{(\xi \mu_{\mathrm{SI}} +
\theta_1 \beta_{ss}\beta_{s1})^{k_1}}$. -/
noncomputable def gammaExpOutageTerm (k1 θ1 βss βs1 σSq μSI ξ : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma k1 (ξ * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 +
    Real.exp (σSq / μSI) * (ξ * μSI) ^ k1 / Real.Gamma k1 *
      (Real.upperIncompleteGamma k1 (ξ * σSq * (1 / (θ1 * βss * βs1) + 1 / (ξ * μSI))) /
        (ξ * μSI + θ1 * βss * βs1) ^ k1)

theorem gammaExpOutageTerm_def (k1 θ1 βss βs1 σSq μSI ξ : ℝ) :
    gammaExpOutageTerm k1 θ1 βss βs1 σSq μSI ξ =
      TauCeti.lowerIncompleteGamma k1 (ξ * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 +
        Real.exp (σSq / μSI) * (ξ * μSI) ^ k1 / Real.Gamma k1 *
          (Real.upperIncompleteGamma k1 (ξ * σSq * (1 / (θ1 * βss * βs1) + 1 / (ξ * μSI))) /
            (ξ * μSI + θ1 * βss * βs1) ^ k1) := by
  rfl

/-- Exact probability of $\beta_{ss}\beta_{s1} X_1^2 < \xi (I_{\mathrm{SI}} + \sigma^2)$ for
independent $X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1)$ and
$I_{\mathrm{SI}} \sim \mathrm{Exponential}(\mu_{\mathrm{SI}})$ random variables. -/
theorem prob_gamma_lt_xi_mul_exp_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k1 θ1 βss βs1 σSq μSI ξ : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hβss : 0 < βss)
    (hβs1 : 0 < βs1) (hσ : 0 < σSq) (hμSI : 0 < μSI) (hξ : 0 < ξ) {X1Sq isi : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure μSI⁻¹) P)
    (hindep : IndepFun X1Sq isi P) :
    P.real {ω | βss * βs1 * X1Sq ω < ξ * (isi ω + σSq)} =
      gammaExpOutageTerm k1 θ1 βss βs1 σSq μSI ξ := by
  let μX := ProbabilityTheory.gammaMeasure k1 θ1⁻¹
  let μY := ProbabilityTheory.expMeasure μSI⁻¹
  let _ : IsProbabilityMeasure μX :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure μY :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hμSI)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  let S : Set (ℝ × ℝ) := {p | βss * βs1 * p.1 < ξ * (p.2 + σSq)}
  have hS_meas : MeasurableSet S := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [(IndepFun.hasLaw_prod hX1 hisi hindep).measureReal_eq hS_meas]
  have hβ : 0 < βss * βs1 := mul_pos hβss hβs1
  let x0 : ℝ := ξ * σSq / (βss * βs1)
  have hx0 : 0 < x0 := by positivity
  let t : ℝ → ℝ := fun x ↦ βss * βs1 * x / ξ - σSq
  have hslice : ∀ x : ℝ, Prod.mk x ⁻¹' S = Ioi (t x) := fun x ↦ by
    ext y
    simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioi, t]
    rw [sub_lt_iff_lt_add', div_lt_iff₀ hξ]
    constructor <;> intro h <;> linarith
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ t x then Real.exp (-(μSI⁻¹ * t x)) else 1
  have hg_slice : ∀ x : ℝ, μY (Prod.mk x ⁻¹' S) = ENNReal.ofReal (g x) := fun x ↦ by
    rw [hslice x, TauCeti.Probability.measure_Ioi_expMeasure (inv_pos.mpr hμSI)]
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ by
    simp only [g]; split_ifs; exacts [Real.exp_nonneg _, zero_le_one]
  have ht_iff : ∀ x : ℝ, 0 ≤ t x ↔ x0 ≤ x := fun x ↦ by
    simp only [t, x0, sub_nonneg, div_le_iff₀ hβ]
    rw [le_div_iff₀ hξ]
    constructor <;> intro h <;> linarith
  have hg_eq_split :
      g = fun x ↦ (Iic x0).indicator (fun _ ↦ (1 : ℝ)) x +
        (Ioi x0).indicator (fun x ↦ Real.exp (-(μSI⁻¹ * t x))) x := by
    ext x
    rcases le_or_gt x x0 with hx | hx
    · rw [indicator_of_mem (mem_Iic.mpr hx), indicator_of_notMem (not_lt.mpr hx), add_zero]
      simp only [g]
      split_ifs with ht
      · have hxeq : x = x0 := le_antisymm hx ((ht_iff x).mp ht)
        have ht0 : t x0 = 0 := by simp [t, x0]; field_simp; ring
        rw [hxeq, ht0, mul_zero, neg_zero, Real.exp_zero]
      · rfl
    · rw [indicator_of_notMem (not_le.mpr hx), indicator_of_mem (mem_Ioi.mpr hx), zero_add]
      simp only [g, ite_eq_left ((ht_iff x).mpr hx.le)]
  have h_ind1_int : Integrable ((Iic x0).indicator fun _ : ℝ ↦ (1 : ℝ)) μX :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  have h_ind2_int : Integrable ((Ioi x0).indicator fun x : ℝ ↦ Real.exp (-(μSI⁻¹ * t x))) μX := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      ((Continuous.measurable (by fun_prop)).indicator measurableSet_Ioi |>.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioi x0
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have ht_pos : 0 ≤ t x := (ht_iff x).mpr (le_of_lt hx)
      exact Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hμSI])
    · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
  have hg_int : Integrable g μX := hg_eq_split ▸ h_ind1_int.add h_ind2_int
  have hprod_real : (μX.prod μY).real S = ∫ x, g x ∂μX := by
    rw [measureReal_def, Measure.prod_apply hS_meas]
    simp_rw [hg_slice]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg)
      hg_int.aestronglyMeasurable]
  rw [hprod_real, hg_eq_split, integral_add h_ind1_int h_ind2_int]
  have hpart1 :
      ∫ x, (Iic x0).indicator (fun _ : ℝ ↦ (1 : ℝ)) x ∂μX =
        TauCeti.lowerIncompleteGamma k1 (ξ * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
      TauCeti.Probability.measureReal_Iic_gammaMeasure hk1 (inv_pos.mpr hθ1) x0,
      TauCeti.regularizedGamma_eq_div]
    congr 2; simp only [x0]; field_simp
  let c : ℝ := 1 / θ1 + βss * βs1 / (ξ * μSI)
  have hc : 0 < c := by positivity
  have hpart2 :
      ∫ x, (Ioi x0).indicator (fun x : ℝ ↦ Real.exp (-(μSI⁻¹ * t x))) x ∂μX =
        Real.exp (σSq / μSI) * (ξ * μSI) ^ k1 / Real.Gamma k1 *
          (Real.upperIncompleteGamma k1 (ξ * σSq * (1 / (θ1 * βss * βs1) + 1 / (ξ * μSI))) /
            (ξ * μSI + θ1 * βss * βs1) ^ k1) := by
    rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hk1 (inv_pos.mpr hθ1)]
    let K : ℝ := (θ1⁻¹) ^ k1 / Real.Gamma k1 * Real.exp (σSq / μSI)
    have hcongr_ind :
        EqOn
          (fun x : ℝ ↦
            ((θ1⁻¹) ^ k1 / Real.Gamma k1 * x ^ (k1 - 1) * Real.exp (-(θ1⁻¹ * x))) •
              (Ioi x0).indicator (fun y : ℝ ↦ Real.exp (-(μSI⁻¹ * t y))) x)
          ((Ioi x0).indicator fun x : ℝ ↦ K * (x ^ (k1 - 1) * Real.exp (-(c * x))))
          (Ioi (0 : ℝ)) := by
      intro x _
      dsimp only
      by_cases hx : x ∈ Ioi x0
      · rw [indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul]
        have hexp_sum :
            Real.exp (-(θ1⁻¹ * x)) * Real.exp (-(μSI⁻¹ * t x)) =
              Real.exp (σSq / μSI) * Real.exp (-(c * x)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1
          simp only [t, c]
          have hξ_ne := hξ.ne'; have hμ_ne := hμSI.ne'; have hθ_ne := hθ1.ne'
          field_simp; ring
        calc
          (θ1⁻¹) ^ k1 / Real.Gamma k1 * x ^ (k1 - 1) * Real.exp (-(θ1⁻¹ * x)) *
              Real.exp (-(μSI⁻¹ * t x))
            = (θ1⁻¹) ^ k1 / Real.Gamma k1 * x ^ (k1 - 1) *
                (Real.exp (-(θ1⁻¹ * x)) * Real.exp (-(μSI⁻¹ * t x))) := by ring
          _ = K * (x ^ (k1 - 1) * Real.exp (-(c * x))) := by rw [hexp_sum]; simp only [K]; ring
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_ind,
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hx0.le,
      integral_const_mul, Real.integral_Ioi_rpow_mul_exp_neg_mul k1 hc hx0.le]
    have hcx0 : c * x0 = ξ * σSq * (1 / (θ1 * βss * βs1) + 1 / (ξ * μSI)) := by
      simp only [c, x0]
      have hθ_ne := hθ1.ne'; have hβ_ne := hβ.ne'; have hξ_ne := hξ.ne'; have hμ_ne := hμSI.ne'
      field_simp
    have hc_eq : c = (ξ * μSI + θ1 * βss * βs1) / (θ1 * (ξ * μSI)) := by
      simp only [c]
      have hθ_ne := hθ1.ne'; have hξ_ne := hξ.ne'; have hμ_ne := hμSI.ne'
      field_simp
    have hc_rpow :
        c ^ (-k1) = θ1 ^ k1 * (ξ * μSI) ^ k1 / (ξ * μSI + θ1 * βss * βs1) ^ k1 := by
      rw [Real.rpow_neg hc.le, ← Real.inv_rpow hc.le]
      have hinv : c⁻¹ = θ1 * (ξ * μSI) / (ξ * μSI + θ1 * βss * βs1) := by rw [hc_eq, inv_div]
      rw [hinv, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hθ1.le (mul_pos hξ hμSI).le]
    rw [hcx0, hc_rpow]
    simp only [K, Real.inv_rpow hθ1.le]
    have hθk_ne := (Real.rpow_pos_of_pos hθ1 k1).ne'
    have hGm_ne := (Real.Gamma_pos_of_pos hk1).ne'
    have hden_ne := (Real.rpow_pos_of_pos (by positivity : 0 < ξ * μSI + θ1 * βss * βs1) k1).ne'
    field_simp
  rw [hpart1, hpart2, gammaExpOutageTerm_def]

/-- Closed-form Device 1 outage probability in the cooperative FD-SWIPT-NOMA regime ($\rho \neq 0$
and $\omega \neq 0$). -/
noncomputable def outageProbD1CoopFormula (k1 θ1 βss βs1 σSq ωSI kPH θPH ξ1 ξ2 : ℝ) : ℝ :=
  if ξ2 < ξ1 then
    gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ1
  else
    gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ2

theorem outageProbD1CoopFormula_def (k1 θ1 βss βs1 σSq ωSI kPH θPH ξ1 ξ2 : ℝ) :
    outageProbD1CoopFormula k1 θ1 βss βs1 σSq ωSI kPH θPH ξ1 ξ2 =
      if ξ2 < ξ1 then
        gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ1
      else
        gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ2 := by
  rfl

/-- Cooperative Device 1 outage probability theorem under $X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1)$
and independent Exponential self-interference $I_{\mathrm{SI}} \sim
\mathrm{Exponential}(\omega k_{P_H} \theta_{P_H})$. -/
theorem outageProbD1_cooperative {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k1 θ1 Pt ρ α1 α2 βss βs1 σSq ωSI kPH θPH γth2 : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1)
    (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 < α1) (hβss : 0 < βss) (hβs1 : 0 < βs1)
    (hσ : 0 < σSq) (hω : 0 < ωSI) (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) (γth : ℝ) {X1Sq isi : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure (ωSI * kPH * θPH)⁻¹) P)
    (hindep : IndepFun X1Sq isi P) :
    outageProbD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 α2 σSq γth γth2 =
      outageProbD1CoopFormula k1 θ1 βss βs1 σSq ωSI kPH θPH
        (xi1 γth Pt ρ α1) (xi2 γth2 Pt ρ α1 α2) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  have hX1_pos : ∀ᵐ ω ∂P, 0 < X1Sq ω :=
    (hX1.ae_iff (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure k1 θ1⁻¹)
  have hisi_pos : ∀ᵐ ω ∂P, 0 < isi ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hisi
  have hae : ∀ᵐ ω ∂P, 0 ≤ X1Sq ω ∧ 0 ≤ isi ω := by
    filter_upwards [hX1_pos, hisi_pos] with ω h1 h2 using ⟨h1.le, h2.le⟩
  rw [outageProbD1_eq_prob_lt_max hX1.aemeasurable hisi.aemeasurable hae hPt hρ hα1 hβss hβs1
    hσ hα γth, outageProbD1CoopFormula_def]
  set ξ1 := xi1 γth Pt ρ α1
  set ξ2 := xi2 γth2 Pt ρ α1 α2
  have hξ2 : 0 < ξ2 := xi2_pos hγ2 hPt hρ hα
  have hμSI : 0 < ωSI * kPH * θPH := by positivity
  have hβ : 0 < βss * βs1 := mul_pos hβss hβs1
  split_ifs with hξ
  · have hξ1 : 0 < ξ1 := hξ2.trans hξ
    have hevent :
        ({ω | X1Sq ω < max (ξ1 * (isi ω + σSq) / (βss * βs1))
            (ξ2 * (isi ω + σSq) / (βss * βs1))} : Set Ω) =ᵐ[P]
          {ω | βss * βs1 * X1Sq ω < ξ1 * (isi ω + σSq)} := by
      filter_upwards [hisi_pos] with ω hω
      have hmax :
          max (ξ1 * (isi ω + σSq) / (βss * βs1)) (ξ2 * (isi ω + σSq) / (βss * βs1)) =
            ξ1 * (isi ω + σSq) / (βss * βs1) :=
        max_eq_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hξ.le (by positivity)) hβ.le)
      simp only [hmax, lt_div_iff₀ hβ]
      rw [mul_comm (X1Sq ω) (βss * βs1)]
    rw [measureReal_congr hevent]
    exact prob_gamma_lt_xi_mul_exp_add hk1 hθ1 hβss hβs1 hσ hμSI hξ1 hX1 hisi hindep
  · have hevent :
        ({ω | X1Sq ω < max (ξ1 * (isi ω + σSq) / (βss * βs1))
            (ξ2 * (isi ω + σSq) / (βss * βs1))} : Set Ω) =ᵐ[P]
          {ω | βss * βs1 * X1Sq ω < ξ2 * (isi ω + σSq)} := by
      filter_upwards [hisi_pos] with ω hω
      have hmax :
          max (ξ1 * (isi ω + σSq) / (βss * βs1)) (ξ2 * (isi ω + σSq) / (βss * βs1)) =
            ξ2 * (isi ω + σSq) / (βss * βs1) :=
        max_eq_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (not_lt.mp hξ) (by positivity)) hβ.le)
      simp only [hmax, lt_div_iff₀ hβ]
      rw [mul_comm (X1Sq ω) (βss * βs1)]
    rw [measureReal_congr hevent]
    exact prob_gamma_lt_xi_mul_exp_add hk1 hθ1 hβss hβs1 hσ hμSI hξ2 hX1 hisi hindep

/-- End-to-end cooperative Device 1 outage theorem consuming the moment-matched RIS Nakagami-$m$
cascade parameters (`nakagamiMean`, `gammaShapeX1`, `gammaScaleX1`, `k1Param`, `theta1Param`),
small-$\zeta$ harvested-power parameters (`zetaParam`, `harvestedPowerShape`,
`harvestedPowerScale`), and target rate thresholds (`targetSinr`). -/
theorem outageProbD1_cooperative_system {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {mss ms1 Pth a b Pt ρ α1 α2 βss βs1 σSq ωSI R2 : ℝ} (hN : 1 ≤ N) (hmss : 0 < mss)
    (hms1 : 0 < ms1) (hPth : 0 < Pth) (ha : 0 < a) (hPt : 0 < Pt) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hα1 : 0 < α1) (hβss : 0 < βss) (hβs1 : 0 < βs1) (hσ : 0 < σSq) (hω : 0 < ωSI)
    (hR2 : 0 < R2) (hα : α1 * targetSinr R2 < α2)
    (hsmall :
      0 < 1 + Real.exp (a * b) * (1 - 2 * zetaParam a Pt ρ βss βs1
        (theta1Param (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
          (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))
    (R1 : ℝ) {X1Sq isi : Ω → ℝ}
    (hX1 :
      HasLaw X1Sq
        (ProbabilityTheory.gammaMeasure
          (k1Param (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
            (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
          (theta1Param (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
            (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))⁻¹) P)
    (hisi :
      let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
      let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
      let k1 := k1Param kX1 θX1
      let ζ := zetaParam a Pt ρ βss βs1 (theta1Param kX1 θX1)
      HasLaw isi
        (ProbabilityTheory.expMeasure
          (ωSI * harvestedPowerShape k1 a b ζ * harvestedPowerScale Pth k1 a b ζ)⁻¹) P)
    (hindep : IndepFun X1Sq isi P) :
    let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam a Pt ρ βss βs1 θ1
    outageProbD1 P (fun ω ↦ βss * βs1 * X1Sq ω) isi Pt ρ α1 α2 σSq
        (targetSinr R1) (targetSinr R2) =
      outageProbD1CoopFormula k1 θ1 βss βs1 σSq ωSI
        (harvestedPowerShape k1 a b ζ) (harvestedPowerScale Pth k1 a b ζ)
        (xi1 (targetSinr R1) Pt ρ α1) (xi2 (targetSinr R2) Pt ρ α1 α2) := by
  intro kX1 θX1 k1 θ1 ζ
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos hN hmss hms1
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos hmss hms1
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ : 0 < ζ := zetaParam_pos ha hPt hρ0 hβss hβs1 hθ1
  exact outageProbD1_cooperative hk1 hθ1 hPt hρ1 hα1 hβss hβs1 hσ hω
    (harvestedPowerShape_pos hk1 hζ hsmall) (harvestedPowerScale_pos hPth hk1 hζ hsmall)
    (targetSinr_pos hR2) hα (targetSinr R1) hX1 hisi hindep

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample refuting the spurious condition
$\frac{k_1 \theta_1 \beta_{ss}\beta_{s1}}{\xi_1} < \omega k_{P_H}\theta_{P_H} \implies
P_{\mathrm{out}}^{D_1} = 1$ in `main_v2b.tex` (line 386): on explicit positive physical parameters
satisfying both $\alpha_1 \gamma_{th2} < \alpha_2$ and
$\frac{k_1 \theta_1 \beta_{ss}\beta_{s1}}{\xi_1} < \omega k_{P_H}\theta_{P_H}$, the outage
probability is strictly less than $1$ both under the Exponential self-interference model and under
the exact non-linear EH self-interference model. -/
theorem erratum_theo_OPD1_spurious_mean_cond :
    let P :=
      (ProbabilityTheory.gammaMeasure 1 (1 : ℝ)⁻¹).prod
        (ProbabilityTheory.expMeasure (20 * 1 * 1 : ℝ)⁻¹)
    (1 / 5 : ℝ) * (1 / 2) < 4 / 5 ∧
      1 * 1 * 1 * 1 / xi1 1 1 (1 / 2) (1 / 5) < (20 : ℝ) * 1 * 1 ∧
      outageProbD1 P (fun p ↦ 1 * 1 * p.1) Prod.snd 1 (1 / 2) (1 / 5) (4 / 5) 1 1 (1 / 2) < 1 ∧
      outageProbD1 P (fun p ↦ 1 * 1 * p.1)
        (fun p ↦ p.2 * harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)))
        1 (1 / 2) (1 / 5) (4 / 5) 1 1 (1 / 2) < 1 := by
  intro P
  let μX := ProbabilityTheory.gammaMeasure 1 (1 : ℝ)⁻¹
  let μY := ProbabilityTheory.expMeasure (20 * 1 * 1 : ℝ)⁻¹
  have hrY : 0 < (20 * 1 * 1 : ℝ)⁻¹ := by norm_num
  let _ : IsProbabilityMeasure μX :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure zero_lt_one (by norm_num)
  let _ : IsProbabilityMeasure μY := ProbabilityTheory.isProbabilityMeasure_expMeasure hrY
  let _ : IsProbabilityMeasure P := inferInstance
  let R : Set (ℝ × ℝ) := Ioi (20 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  have hR_pos : 0 < P.real R := by
    rw [measureReal_prod_prod]
    have hX_pos : 0 < μX.real (Ioi (20 : ℝ)) := by
      rw [TauCeti.Probability.measureReal_Ioi_gammaMeasure zero_lt_one (by norm_num)]
      linarith [TauCeti.regularizedGamma_lt_one 1 ((1 : ℝ)⁻¹ * 20)]
    have hY_pos : 0 < μY.real (Ioo (0 : ℝ) 1) := by
      have hcongr : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[μY] Iio (1 : ℝ) := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure _] with y hy
        simp [hy]
      rw [measureReal_congr hcongr]
      have hprob := measureReal_compl (μ := μY) (s := Iio (1 : ℝ)) measurableSet_Iio
      rw [probReal_univ, compl_Iio, ← measureReal_congr Ioi_ae_eq_Ici,
        TauCeti.Probability.measureReal_Ioi_expMeasure hrY 1, ite_eq_left zero_le_one] at hprob
      have hexp_lt : Real.exp (-((20 * 1 * 1 : ℝ)⁻¹ * 1)) < 1 :=
        Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact mul_pos hX_pos hY_pos
  have hsub_approx :
      R ⊆ {p : ℝ × ℝ | (1 / 2 : ℝ) ≤ sinrD1x2 (1 * 1 * p.1) p.2 1 (1 / 2) (1 / 5) (4 / 5) 1 ∧
        (1 : ℝ) ≤ sinrD1x1 (1 * 1 * p.1) p.2 1 (1 / 2) (1 / 5) 1} := by
    intro p hp
    have hx : 20 < p.1 := hp.1
    have hy0 : 0 < p.2 := hp.2.1
    have hy1 : p.2 < 1 := hp.2.2
    simp only [mem_ofPred_eq, sinrD1x2_def, sinrD1x1_def]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (le_div_iff₀ (by linarith)).mpr (by linarith)⟩
  have hsub_exact :
      R ⊆ {p : ℝ × ℝ |
        (1 / 2 : ℝ) ≤ sinrD1x2 (1 * 1 * p.1)
          (p.2 * harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)))
          1 (1 / 2) (1 / 5) (4 / 5) 1 ∧
        (1 : ℝ) ≤ sinrD1x1 (1 * 1 * p.1)
          (p.2 * harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)))
          1 (1 / 2) (1 / 5) 1} := by
    intro p hp
    have hx : 20 < p.1 := hp.1
    have hy0 : 0 < p.2 := hp.2.1
    have hy1 : p.2 < 1 := hp.2.2
    have hph0 : 0 ≤ harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)) :=
      harvestedPower_nonneg zero_le_one zero_le_one (by norm_num) (by positivity) 1
    have hph1 : harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)) < 1 :=
      harvestedPower_lt_threshold zero_lt_one 1 1 (1 / 2) _
    have hisi0 : 0 ≤ p.2 * harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)) :=
      mul_nonneg hy0.le hph0
    have hisi1 : p.2 * harvestedPower 1 1 1 (1 / 2) (1 * (1 * 1 * p.1)) < 1 := by nlinarith
    simp only [mem_ofPred_eq, sinrD1x2_def, sinrD1x1_def]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (le_div_iff₀ (by linarith)).mpr (by linarith)⟩
  refine ⟨by norm_num, by rw [xi1_def]; norm_num, ?_, ?_⟩
  · rw [outageProbD1_def]; linarith [measureReal_mono (μ := P) hsub_approx]
  · rw [outageProbD1_def]; linarith [measureReal_mono (μ := P) hsub_exact]

/-- Verbatim printed expression from `main_v2b.tex` (lines 399, 403, and 778), where the factor
$\xi \mu_{\mathrm{SI}}$ in the numerator appears to the first power instead of
$(\xi \mu_{\mathrm{SI}})^{k_1}$. -/
noncomputable def gammaExpOutageTermSource (k1 θ1 βss βs1 σSq μSI ξ : ℝ) : ℝ :=
  TauCeti.lowerIncompleteGamma k1 (ξ * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 +
    Real.exp (σSq / μSI) * (ξ * μSI) / Real.Gamma k1 *
      (Real.upperIncompleteGamma k1 (ξ * σSq * (1 / (θ1 * βss * βs1) + 1 / (ξ * μSI))) /
        (ξ * μSI + θ1 * βss * βs1) ^ k1)

theorem gammaExpOutageTermSource_def (k1 θ1 βss βs1 σSq μSI ξ : ℝ) :
    gammaExpOutageTermSource k1 θ1 βss βs1 σSq μSI ξ =
      TauCeti.lowerIncompleteGamma k1 (ξ * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 +
        Real.exp (σSq / μSI) * (ξ * μSI) / Real.Gamma k1 *
          (Real.upperIncompleteGamma k1 (ξ * σSq * (1 / (θ1 * βss * βs1) + 1 / (ξ * μSI))) /
            (ξ * μSI + θ1 * βss * βs1) ^ k1) := by
  rfl

/-- Counterexample refuting `gammaExpOutageTermSource`: for $k_1 = 2$, $\theta_1 = 1/10$,
$\beta_{ss} = \beta_{s1} = 1$, $\sigma^2 = 1/100$, $\mu_{\mathrm{SI}} = 1/10$, and $\xi = 1$, the
printed formula exceeds $1$ and therefore cannot equal the event probability on the product
Gamma-Exponential probability space. -/
theorem erratum_theo_OPD1_missing_exponent :
    let P :=
      (ProbabilityTheory.gammaMeasure 2 (1 / 10 : ℝ)⁻¹).prod
        (ProbabilityTheory.expMeasure (1 / 10 : ℝ)⁻¹)
    1 < gammaExpOutageTermSource 2 (1 / 10) 1 1 (1 / 100) (1 / 10) 1 ∧
      P.real {p : ℝ × ℝ | 1 * 1 * p.1 < 1 * (p.2 + 1 / 100)} ≠
        gammaExpOutageTermSource 2 (1 / 10) 1 1 (1 / 100) (1 / 10) 1 := by
  intro P
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 2 (1 / 10 : ℝ)⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 / 10 : ℝ)⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure P := inferInstance
  have hgt1 : 1 < gammaExpOutageTermSource 2 (1 / 10) 1 1 (1 / 100) (1 / 10) 1 := by
    rw [gammaExpOutageTermSource_def]
    have hG2 : Real.Gamma 2 = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    have hlow_nonneg :
        0 ≤ TauCeti.lowerIncompleteGamma 2 (1 * (1 / 100) / ((1 / 10) * 1 * 1)) / Real.Gamma 2 := by
      rw [hG2, div_one]; exact TauCeti.lowerIncompleteGamma_nonneg _ _
    have harg : 1 * (1 / 100 : ℝ) * (1 / ((1 / 10) * 1 * 1) + 1 / (1 * (1 / 10))) = 1 / 5 := by
      norm_num
    have hup : Real.upperIncompleteGamma 2 (1 / 5) = (6 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) := by
      have h := Real.upperIncompleteGamma_nat_add_one 1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.factorial_one, Nat.cast_one, one_mul,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, div_one, pow_one] at h
      linarith
    have hden : (1 * (1 / 10 : ℝ) + (1 / 10 : ℝ) * 1 * 1) ^ (2 : ℝ) = 1 / 25 := by
      rw [Real.rpow_two]; norm_num
    have hexp_mul :
        Real.exp ((1 / 100 : ℝ) / (1 / 10)) * Real.exp (-(1 / 5 : ℝ)) =
          Real.exp (-(1 / 10 : ℝ)) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hterm2 :
        Real.exp ((1 / 100 : ℝ) / (1 / 10)) * (1 * (1 / 10)) / Real.Gamma 2 *
            (Real.upperIncompleteGamma 2
              (1 * (1 / 100 : ℝ) * (1 / ((1 / 10) * 1 * 1) + 1 / (1 * (1 / 10)))) /
              (1 * (1 / 10 : ℝ) + (1 / 10 : ℝ) * 1 * 1) ^ (2 : ℝ)) =
          3 * Real.exp (-(1 / 10 : ℝ)) := by
      rw [hG2, harg, hup, hden]
      calc
        Real.exp ((1 / 100 : ℝ) / (1 / 10)) * (1 * (1 / 10 : ℝ)) / 1 *
            ((6 / 5 : ℝ) * Real.exp (-(1 / 5 : ℝ)) / (1 / 25 : ℝ))
          = 3 * (Real.exp ((1 / 100 : ℝ) / (1 / 10)) * Real.exp (-(1 / 5 : ℝ))) := by ring
        _ = 3 * Real.exp (-(1 / 10 : ℝ)) := by rw [hexp_mul]
    linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
  refine ⟨hgt1, ?_⟩
  have hle1 : P.real {p : ℝ × ℝ | 1 * 1 * p.1 < 1 * (p.2 + 1 / 100)} ≤ 1 := measureReal_le_one
  linarith

/-- End-to-end outage counterexample refuting `gammaExpOutageTermSource` on the explicit product
Gamma-Exponential probability space with valid standing power-allocation, threshold-ordering, and
mean-ratio parameters ($k_1 = 2$, $\theta_1 = 1/10$, $\beta_{ss} = \beta_{s1} = 1$, $P_t = 5$,
$\rho = 1/2$, $\alpha_1 = 1/5$, $\alpha_2 = 4/5$, $\sigma^2 = 1/100$, $\omega = 1/10$,
$k_{P_H} = \theta_{P_H} = 1$, $\gamma_{th} = 1/2$, $\gamma_{th2} = 1/5$): the printed expression
exceeds $1$ and therefore differs from `outageProbD1`. -/
theorem erratum_theo_OPD1_missing_exponent_outage :
    let P :=
      (ProbabilityTheory.gammaMeasure 2 (1 / 10 : ℝ)⁻¹).prod
        (ProbabilityTheory.expMeasure ((1 / 10 : ℝ) * 1 * 1)⁻¹)
    (1 / 5 : ℝ) + 4 / 5 = 1 ∧
      (1 / 5 : ℝ) < 4 / 5 ∧
      (1 / 5 : ℝ) * (1 / 5) < 4 / 5 ∧
      xi2 (1 / 5) 5 (1 / 2) (1 / 5) (4 / 5) < xi1 (1 / 2) 5 (1 / 2) (1 / 5) ∧
      (1 / 10 : ℝ) * 1 * 1 ≤ 2 * (1 / 10) * 1 * 1 / xi1 (1 / 2) 5 (1 / 2) (1 / 5) ∧
      1 < gammaExpOutageTermSource 2 (1 / 10) 1 1 (1 / 100) ((1 / 10) * 1 * 1)
        (xi1 (1 / 2) 5 (1 / 2) (1 / 5)) ∧
      outageProbD1 P (fun p ↦ 1 * 1 * p.1) Prod.snd 5 (1 / 2) (1 / 5) (4 / 5) (1 / 100) (1 / 2)
          (1 / 5) ≠
        gammaExpOutageTermSource 2 (1 / 10) 1 1 (1 / 100) ((1 / 10) * 1 * 1)
          (xi1 (1 / 2) 5 (1 / 2) (1 / 5)) := by
  intro P
  have hxi1 : xi1 (1 / 2) 5 (1 / 2) (1 / 5) = 1 := by
    rw [xi1_def]
    norm_num
  have hxi2 : xi2 (1 / 5) 5 (1 / 2) (1 / 5) (4 / 5) = 2 / 19 := by
    rw [xi2_def]
    norm_num
  have hμ : (1 / 10 : ℝ) * 1 * 1 = 1 / 10 := by norm_num
  have hgt1 :
      1 < gammaExpOutageTermSource 2 (1 / 10) 1 1 (1 / 100) ((1 / 10) * 1 * 1)
        (xi1 (1 / 2) 5 (1 / 2) (1 / 5)) := by
    rw [hμ, hxi1]
    exact erratum_theo_OPD1_missing_exponent.1
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, hgt1, ?_⟩
  · rw [hxi1, hxi2]; norm_num
  · rw [hxi1]; norm_num
  · rw [outageProbD1_def]
    linarith [measureReal_nonneg (μ := P)
      (s := {p : ℝ × ℝ |
        (1 / 5 : ℝ) ≤ sinrD1x2 (1 * 1 * p.1) p.2 5 (1 / 2) (1 / 5) (4 / 5) (1 / 100) ∧
          (1 / 2 : ℝ) ≤ sinrD1x1 (1 * 1 * p.1) p.2 5 (1 / 2) (1 / 5) (1 / 100)})]

end Papers.arxiv_2204_01900
