module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson de Souza Junior, Taufik Abrao,
   "RIS-aided Cooperative FD-SWIPT-NOMA Outage Performance in Nakagami-m Channels",
   arXiv:2204.01900 (v2), https://arxiv.org/abs/2204.01900. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01900.OutageD1
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Device 2 Outage Probability Analysis and Joint Intended-Domain Non-Vacuity

This module formalizes the outage probability analysis for the cell-edge device $D_2$ in the
RIS-aided cooperative FD-SWIPT-NOMA downlink over Nakagami-$m$ fading channels, together with the
closed-form linearized MRC upper bound, source-errata refutation, and joint non-vacuity on the
benchmark parameter regime.

## Main declarations

* `Papers.arxiv_2204_01900.outageProbD2`,
  `Papers.arxiv_2204_01900.outageProbD2_eq_one_of_alpha2_le`,
  `Papers.arxiv_2204_01900.sinrD2S_lt_iff`,
  `Papers.arxiv_2204_01900.sinrD2_lt_iff`,
  `Papers.arxiv_2204_01900.outageProbD2_no_relay`,
  `Papers.arxiv_2204_01900.outageProbD2_rho_zero`: two-way Device 2 outage probability
  $P_{\mathrm{out}}^{D_2}$, unit outage in the degenerate regime
  $\alpha_2 \le \alpha_1 \gamma_{th2}$, algebraic direct/MRC threshold equivalences, and exact
  Exponential CDF evaluation when $\rho = 0$.
* `Papers.arxiv_2204_01900.chiParam`,
  `Papers.arxiv_2204_01900.prob_sinrD1x2_lt_eq_chiParam`,
  `Papers.arxiv_2204_01900.prob_sinrD1x2_lt_eq_chiParam_zero`,
  `Papers.arxiv_2204_01900.mrcOutageIntegralExact`,
  `Papers.arxiv_2204_01900.prob_sinrD2_lt_eq_mrcOutageIntegralExact`,
  `Papers.arxiv_2204_01900.outageProbD2_cooperative_exact_eq`: auxiliary relay-decoding failure
  probability $\chi$, exact 1D integral $I_{\mathrm{exact}}$ for the MRC outage event, and exact
  cooperative outage decomposition.
* `Papers.arxiv_2204_01900.mrcOutageIntegralApprox`,
  `Papers.arxiv_2204_01900.mrcOutageIntegralApprox_of_ne`,
  `Papers.arxiv_2204_01900.linearized_integral_eq_mrcOutageIntegralApprox`,
  `Papers.arxiv_2204_01900.mrcOutageIntegralExact_le_approx`,
  `Papers.arxiv_2204_01900.outageProbD2_cooperative_le`,
  `Papers.arxiv_2204_01900.outageProbD2_cooperative_system_le`,
  `Papers.arxiv_2204_01900.outageProbD2_cooperative_no_si_exact_eq`,
  `Papers.arxiv_2204_01900.outageProbD2_cooperative_no_si_le`: repaired closed-form linearized
  integral $I_{\mathrm{approx}}$ (including resonance handling), monotone upper-bound inequality
  $I_{\mathrm{exact}} \le I_{\mathrm{approx}}$, and cooperative Device 2 outage bounds (both for
  $\omega > 0$ and the ideal self-interference-free regime $\omega = 0$).
* `Papers.arxiv_2204_01900.mrcOutageIntegralSource`,
  `Papers.arxiv_2204_01900.erratum_theo_PoutD2_source_I_neg`,
  `Papers.arxiv_2204_01900.joint_nonvacuity_outage_tableI`: refutation of the missing minus sign
  in the printed first exponential of $I$, and joint non-vacuity on the four-factor product
  probability space for the benchmark system parameters.

## Source correspondence

* `arXiv:2204.01900v2`, Section IV-B (Theorem 2, Eqs. (30) and (31)).
* `arXiv:2204.01900v2`, Appendix C (Eqs. (49)–(54)).
* `arXiv:2204.01900v2`, Section V (Table I).
-/

public section

namespace Papers.arxiv_2204_01900

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### Device 2 Outage Definition, Degenerate Regime, and Non-Cooperative ($\rho = 0$) Case -/

/-- Outage probability of the cell-edge device $D_2$:
$P_{\mathrm{out}}^{D_2} = \mathbb{P}(\mathrm{SINR}_{D_1}^{x_2} < \gamma_{th2} \wedge
\mathrm{SINR}_{D_2,S}^{x_2} < \gamma_{th2}) + \mathbb{P}(\mathrm{SINR}_{D_1}^{x_2} \ge
\gamma_{th2} \wedge \mathrm{SINR}_{D_2}^{x_2} < \gamma_{th2})$. -/
noncomputable def outageProbD2 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h1Sq isi h2Sq ph h12Sq : Ω → ℝ) (Pt ρ α1 α2 σSq γth2 : ℝ) : ℝ :=
  P.real {ω | sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
      sinrD2S (h2Sq ω) Pt α1 α2 σSq < γth2} +
    P.real {ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
      sinrD2 (h2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2}

theorem outageProbD2_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h1Sq isi h2Sq ph h12Sq : Ω → ℝ) (Pt ρ α1 α2 σSq γth2 : ℝ) :
    outageProbD2 P h1Sq isi h2Sq ph h12Sq Pt ρ α1 α2 σSq γth2 =
      P.real {ω | sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
          sinrD2S (h2Sq ω) Pt α1 α2 σSq < γth2} +
        P.real {ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
          sinrD2 (h2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} := by
  rfl

/-- Pointwise strict upper bound $\mathrm{SINR}_{D_2,S}^{x_2} < \gamma_{th2}$ whenever
$\alpha_2 \le \alpha_1 \gamma_{th2}$, $\sigma^2 > 0$, $\gamma_{th2} > 0$, and $|h_2|^2, P_t,
\alpha_1 \ge 0$. -/
theorem sinrD2S_lt_of_alpha2_le {h2Sq Pt α1 α2 σSq γth2 : ℝ} (hh2 : 0 ≤ h2Sq) (hPt : 0 ≤ Pt)
    (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hγ2 : 0 < γth2) (hα : α2 ≤ α1 * γth2) :
    sinrD2S h2Sq Pt α1 α2 σSq < γth2 := by
  rw [sinrD2S_def, div_lt_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hα (by positivity : 0 ≤ h2Sq * Pt), mul_pos hσ hγ2]

/-- In the degenerate NOMA power-allocation regime $\alpha_2 \le \alpha_1 \gamma_{th2}$, both
$D_1$'s prior decoding of $x_2$ and $D_2$'s direct link fail almost everywhere, yielding
$P_{\mathrm{out}}^{D_2} = 1$. -/
theorem outageProbD2_eq_one_of_alpha2_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h1Sq isi h2Sq : Ω → ℝ} (ph h12Sq : Ω → ℝ)
    {Pt ρ α1 α2 σSq γth2 : ℝ} (hae : ∀ᵐ ω ∂P, 0 ≤ h1Sq ω ∧ 0 ≤ isi ω ∧ 0 ≤ h2Sq ω)
    (hPt : 0 ≤ Pt) (hρ : ρ ≤ 1) (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hγ2 : 0 < γth2)
    (hα : α2 ≤ α1 * γth2) :
    outageProbD2 P h1Sq isi h2Sq ph h12Sq Pt ρ α1 α2 σSq γth2 = 1 := by
  rw [outageProbD2_def]
  have hae_both : ∀ᵐ ω ∂P, sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
      sinrD2S (h2Sq ω) Pt α1 α2 σSq < γth2 := by
    filter_upwards [hae] with ω hω using
      ⟨sinrD1x2_lt_of_alpha2_le hω.1 hω.2.1 hPt hρ hα1 hσ hγ2 hα,
        sinrD2S_lt_of_alpha2_le hω.2.2 hPt hα1 hσ hγ2 hα⟩
  have hev1 : ({ω | sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
      sinrD2S (h2Sq ω) Pt α1 α2 σSq < γth2} : Set Ω) =ᵐ[P] univ := by
    filter_upwards [hae_both] with ω hω; simp [hω]
  have hnull2 : P {ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
      sinrD2 (h2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hae_both)
    exact fun ω hω hlt ↦ not_lt_of_ge hω.1 hlt.1
  rw [measureReal_congr hev1, probReal_univ]
  simp [Measure.real, hnull2]

/-- Algebraic threshold equivalence for the direct RIS-cascade SINR at $D_2$ when
$\alpha_1 \gamma_{th2} < \alpha_2$:
$\mathrm{SINR}_{D_2,S}^{x_2} < \gamma_{th2} \iff
|h_2|^2 < \frac{\sigma^2 \gamma_{th2}}{P_t (\alpha_2 - \alpha_1 \gamma_{th2})}$. -/
theorem sinrD2S_lt_iff {h2Sq Pt α1 α2 σSq γth2 : ℝ} (hh2 : 0 ≤ h2Sq) (hPt : 0 < Pt)
    (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hα : α1 * γth2 < α2) :
    sinrD2S h2Sq Pt α1 α2 σSq < γth2 ↔ h2Sq < σSq * γth2 / (Pt * (α2 - α1 * γth2)) := by
  rw [sinrD2S_def]
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Algebraic threshold equivalence for the MRC-combined SINR at $D_2$ when
$\alpha_1 \gamma_{th2} < \alpha_2$ and $\overline{W} = \frac{P_H |h_{1,2}|^2}{\sigma^2} \ge 0$:
$\mathrm{SINR}_{D_2}^{x_2} < \gamma_{th2} \iff
\frac{P_t |h_2|^2}{\sigma^2} <
\frac{\gamma_{th2} - \overline{W}}{\alpha_2 - \alpha_1 \gamma_{th2} + \alpha_1 \overline{W}}$. -/
theorem sinrD2_lt_iff {h2Sq ph h12Sq Pt α1 α2 σSq γth2 : ℝ} (hh2 : 0 ≤ h2Sq)
    (hW : 0 ≤ snrD2D1 ph h12Sq σSq) (hPt : 0 < Pt) (hα1 : 0 ≤ α1) (hσ : 0 < σSq)
    (hα : α1 * γth2 < α2) :
    sinrD2 h2Sq ph h12Sq Pt α1 α2 σSq < γth2 ↔
      Pt * h2Sq / σSq <
        (γth2 - snrD2D1 ph h12Sq σSq) /
          (α2 - α1 * γth2 + α1 * snrD2D1 ph h12Sq σSq) := by
  rw [sinrD2_def, sinrD2S_def, ← lt_sub_iff_add_lt]
  have hden2 : 0 < α2 - α1 * γth2 + α1 * snrD2D1 ph h12Sq σSq := by nlinarith [sub_pos.mpr hα]
  rw [div_lt_iff₀ (by positivity), div_lt_div_iff₀ hσ hden2]
  constructor <;> intro h <;> nlinarith

private lemma prob_sinrD2S_lt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {X2Sq : Ω → ℝ} {Pt βss βs2 α1 α2 σSq γth2 : ℝ} (hN : 1 ≤ N) (hPt : 0 < Pt)
    (hβss : 0 < βss) (hβs2 : 0 < βs2) (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hγ2 : 0 ≤ γth2)
    (hα : α1 * γth2 < α2) (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P) :
    P.real {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} =
      1 - Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure P := hX2.isProbabilityMeasure
  have hX2_pos : ∀ᵐ ω ∂P, 0 < X2Sq ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX2
  have hβ : 0 < βss * βs2 := mul_pos hβss hβs2
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  let c : ℝ := σSq * γth2 / (Pt * βss * βs2 * (α2 - α1 * γth2))
  have hc_nonneg : 0 ≤ c := by positivity
  have hevent :
      ({ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
        {ω | X2Sq ω < c} := by
    filter_upwards [hX2_pos] with ω hω
    have hh2 : 0 ≤ βss * βs2 * X2Sq ω := mul_nonneg hβ.le hω.le
    simp only [sinrD2S_lt_iff hh2 hPt hα1 hσ hα, c]
    rw [← lt_div_iff₀' hβ, div_div,
      show Pt * (α2 - α1 * γth2) * (βss * βs2) = Pt * βss * βs2 * (α2 - α1 * γth2) by ring]
  rw [measureReal_congr hevent, hX2.measureReal_eq measurableSet_Iio]
  change (ProbabilityTheory.expMeasure (N : ℝ)⁻¹).real (Iio c) = _
  have hcompl :=
    measureReal_compl (μ := ProbabilityTheory.expMeasure (N : ℝ)⁻¹) (s := Iio c) measurableSet_Iio
  rw [probReal_univ, compl_Iio, ← measureReal_congr Ioi_ae_eq_Ici,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr c, ite_eq_left hc_nonneg] at hcompl
  have hexp_arg :
      -((N : ℝ)⁻¹ * c) = -σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) := by
    simp only [c]
    have hN_ne := hN_pos.ne'; have hPt_ne := hPt.ne'
    have hβ_ne := hβ.ne'; have hdiff_ne := hdiff.ne'
    field_simp
  rw [hexp_arg] at hcompl
  linarith

/-- Closed-form Device 2 outage probability whenever harvested relay power vanishes almost
everywhere ($P_H = 0$ a.e.) under $X_2^2 \sim \mathrm{Exponential}(N)$. -/
theorem outageProbD2_no_relay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {h1Sq isi X2Sq ph : Ω → ℝ} (h12Sq : Ω → ℝ) {Pt ρ βss βs2 α1 α2 σSq γth2 : ℝ}
    (hh1_meas : AEMeasurable h1Sq P) (hisi_meas : AEMeasurable isi P) (hph : ph =ᵐ[P] 0)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hN : 1 ≤ N) (hPt : 0 < Pt) (hβss : 0 < βss) (hβs2 : 0 < βs2) (hα1 : 0 ≤ α1)
    (hσ : 0 < σSq) (hγ2 : 0 ≤ γth2) (hα : α1 * γth2 < α2) :
    outageProbD2 P h1Sq isi (fun ω ↦ βss * βs2 * X2Sq ω) ph h12Sq Pt ρ α1 α2 σSq γth2 =
      1 - Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hN_pos)
  let _ : IsProbabilityMeasure P := hX2.isProbabilityMeasure
  rw [outageProbD2_def]
  let A : Set Ω := {ω | sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2}
  let B : Set Ω := {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2}
  have hA_null : NullMeasurableSet A P := by
    refine nullMeasurableSet_lt ?_ aemeasurable_const
    simp only [sinrD1x2_def]; fun_prop
  have hev2 :
      ({ω | γth2 ≤ sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
          sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
        B \ A := by
    filter_upwards [hph] with ω hω
    have h0 : ph ω = 0 := hω
    simp only [mem_ofPred_eq, Set.mem_sdiff, A, B, h0, sinrD2_zero_ph, not_lt]
    exact and_comm
  have hev1 :
      ({ω | sinrD1x2 (h1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
          sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} : Set Ω) = B ∩ A := by
    ext ω; exact and_comm
  rw [hev1, measureReal_congr hev2, measureReal_inter_add_sdiff₀ hA_null]
  exact prob_sinrD2S_lt_eq hN hPt hβss hβs2 hα1 hσ hγ2 hα hX2

/-- Non-cooperative ($\rho = 0$) Device 2 outage probability on the exact non-linear EH model
$P_H(\omega) = \mathrm{harvestedPower}(P_{th}, a, b, 0, P_{\mathrm{in}}(\omega))$. -/
theorem outageProbD2_rho_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {h1Sq isi X2Sq : Ω → ℝ} (pin h12Sq : Ω → ℝ) {Pt βss βs2 α1 α2 σSq γth2 : ℝ} (Pth a b : ℝ)
    (hh1_meas : AEMeasurable h1Sq P) (hisi_meas : AEMeasurable isi P)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hN : 1 ≤ N) (hPt : 0 < Pt) (hβss : 0 < βss) (hβs2 : 0 < βs2) (hα1 : 0 ≤ α1)
    (hσ : 0 < σSq) (hγ2 : 0 < γth2) (hα : α1 * γth2 < α2) :
    outageProbD2 P h1Sq isi (fun ω ↦ βss * βs2 * X2Sq ω)
        (fun ω ↦ harvestedPower Pth a b 0 (pin ω)) h12Sq Pt 0 α1 α2 σSq γth2 =
      1 - Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) := by
  refine outageProbD2_no_relay h12Sq hh1_meas hisi_meas ?_ hX2 hN hPt hβss hβs2 hα1 hσ hγ2.le hα
  exact Eventually.of_forall fun ω ↦ harvestedPower_rho_zero Pth a b (pin ω)

/-! ### Cooperative ($\rho \neq 0$) Exact Integral and Closed-Form Linearized Upper Bound -/

/-- Auxiliary probability parameter $\chi = \mathbb{P}(\mathrm{SINR}_{D_1}^{x_2} < \gamma_{th2})$
characterizing the failure probability of $D_1$'s prior decoding of $x_2$. -/
noncomputable def chiParam (k1 θ1 βss βs1 σSq ωSI kPH θPH ξ2 : ℝ) : ℝ :=
  if ωSI = 0 then
    TauCeti.lowerIncompleteGamma k1 (ξ2 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1
  else
    gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ2

theorem chiParam_def (k1 θ1 βss βs1 σSq ωSI kPH θPH ξ2 : ℝ) :
    chiParam k1 θ1 βss βs1 σSq ωSI kPH θPH ξ2 =
      if ωSI = 0 then
        TauCeti.lowerIncompleteGamma k1 (ξ2 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1
      else
        gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ2 := by
  rfl

@[simp, grind =]
theorem chiParam_zero_omega (k1 θ1 βss βs1 σSq kPH θPH ξ2 : ℝ) :
    chiParam k1 θ1 βss βs1 σSq 0 kPH θPH ξ2 =
      TauCeti.lowerIncompleteGamma k1 (ξ2 * σSq / (θ1 * βss * βs1)) / Real.Gamma k1 := by
  simp [chiParam_def]

/-- For $\omega > 0$, `chiParam` reduces to `gammaExpOutageTerm` at $\mu_{\mathrm{SI}} = \omega
k_{P_H} \theta_{P_H}$ and $\xi_2$. -/
theorem chiParam_of_pos {ωSI : ℝ} (hω : 0 < ωSI) (k1 θ1 βss βs1 σSq kPH θPH ξ2 : ℝ) :
    chiParam k1 θ1 βss βs1 σSq ωSI kPH θPH ξ2 =
      gammaExpOutageTerm k1 θ1 βss βs1 σSq (ωSI * kPH * θPH) ξ2 := by
  rw [chiParam_def, ite_eq_right hω.ne']

/-- Exact identity $\mathbb{P}(\mathrm{SINR}_{D_1}^{x_2} < \gamma_{th2}) = \chi$ for $\omega > 0$
under independent $X_1^2 \sim \mathrm{Gamma}(k_1, \theta_1)$ and $I_{\mathrm{SI}} \sim
\mathrm{Exponential}(\omega k_{P_H} \theta_{P_H})$. -/
theorem prob_sinrD1x2_lt_eq_chiParam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k1 θ1 Pt ρ α1 α2 βss βs1 σSq ωSI kPH θPH γth2 : ℝ} (hk1 : 0 < k1) (hθ1 : 0 < θ1)
    (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1) (hβss : 0 < βss) (hβs1 : 0 < βs1)
    (hσ : 0 < σSq) (hω : 0 < ωSI) (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) {X1Sq isi : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure (ωSI * kPH * θPH)⁻¹) P)
    (hindep : IndepFun X1Sq isi P) :
    P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} =
      chiParam k1 θ1 βss βs1 σSq ωSI kPH θPH (xi2 γth2 Pt ρ α1 α2) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  have hX1_pos : ∀ᵐ ω ∂P, 0 < X1Sq ω :=
    (hX1.ae_iff (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure k1 θ1⁻¹)
  have hisi_pos : ∀ᵐ ω ∂P, 0 < isi ω := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hisi
  have hβ : 0 < βss * βs1 := mul_pos hβss hβs1
  have hevent :
      ({ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
        {ω | βss * βs1 * X1Sq ω < xi2 γth2 Pt ρ α1 α2 * (isi ω + σSq)} := by
    filter_upwards [hX1_pos, hisi_pos] with ω hx hi
    have hh1 : 0 ≤ βss * βs1 * X1Sq ω := mul_nonneg hβ.le hx.le
    rw [← not_le, sinrD1x2_ge_iff hh1 hi.le hPt hρ hα1 hσ hα, not_le]
  rw [measureReal_congr hevent, chiParam_of_pos hω]
  exact prob_gamma_lt_xi_mul_exp_add hk1 hθ1 hβss hβs1 hσ (by positivity)
    (xi2_pos hγ2 hPt hρ hα) hX1 hisi hindep

/-- Exact identity $\mathbb{P}(\mathrm{SINR}_{D_1}^{x_2} < \gamma_{th2}) = \chi$ in the ideal
self-interference-free case $\omega = 0$ ($I_{\mathrm{SI}} = 0$ a.e.). -/
theorem prob_sinrD1x2_lt_eq_chiParam_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k1 θ1 Pt ρ α1 α2 βss βs1 σSq γth2 : ℝ} (kPH θPH : ℝ) (hk1 : 0 < k1) (hθ1 : 0 < θ1)
    (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1) (hβss : 0 < βss) (hβs1 : 0 < βs1)
    (hσ : 0 < σSq) (hα : α1 * γth2 < α2) {X1Sq isi : Ω → ℝ} (hisi : isi =ᵐ[P] 0)
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P) :
    P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} =
      chiParam k1 θ1 βss βs1 σSq 0 kPH θPH (xi2 γth2 Pt ρ α1 α2) := by
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  have hX1_pos : ∀ᵐ ω ∂P, 0 < X1Sq ω :=
    (hX1.ae_iff (measurableSet_setOfPred.mp measurableSet_Ioi)).mpr
      (TauCeti.Probability.ae_pos_gammaMeasure k1 θ1⁻¹)
  have hβ : 0 < βss * βs1 := mul_pos hβss hβs1
  let c : ℝ := xi2 γth2 Pt ρ α1 α2 * σSq / (βss * βs1)
  have hevent :
      ({ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
        {ω | X1Sq ω < c} := by
    filter_upwards [hX1_pos, hisi] with ω hx hi
    have h0 : isi ω = 0 := hi
    have hh1 : 0 ≤ βss * βs1 * X1Sq ω := mul_nonneg hβ.le hx.le
    rw [h0, ← not_le, sinrD1x2_ge_iff hh1 le_rfl hPt hρ hα1 hσ hα, zero_add, not_le]
    simp only [c, lt_div_iff₀ hβ]
    rw [mul_comm (X1Sq ω) (βss * βs1)]
  rw [measureReal_congr hevent, hX1.measureReal_eq measurableSet_Iio, chiParam_zero_omega]
  change (ProbabilityTheory.gammaMeasure k1 θ1⁻¹).real (Iio c) = _
  rw [measureReal_congr Iio_ae_eq_Iic,
    TauCeti.Probability.measureReal_Iic_gammaMeasure hk1 (inv_pos.mpr hθ1) c,
    TauCeti.regularizedGamma_eq_div]
  congr 2; simp only [c]; field_simp

/-- Exact 1D integral representation $I_{\mathrm{exact}}$ for the MRC outage probability
$\mathbb{P}(\mathrm{SINR}_{D_2,S}^{x_2} + \overline{W} < \gamma_{th2})$. -/
noncomputable def mrcOutageIntegralExact (N : ℕ)
    (Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ) : ℝ :=
  (1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12))) -
    ∫ y in (0 : ℝ)..γth2,
      (σSq / (β12 * θPH * kPH)) *
        Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) *
          ((γth2 - y) / (α2 - α1 * γth2 + α1 * y)) -
          (σSq / (β12 * θPH * kPH)) * y)

theorem mrcOutageIntegralExact_def (N : ℕ) (Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ) :
    mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH =
      (1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12))) -
        ∫ y in (0 : ℝ)..γth2,
          (σSq / (β12 * θPH * kPH)) *
            Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) *
              ((γth2 - y) / (α2 - α1 * γth2 + α1 * y)) -
              (σSq / (β12 * θPH * kPH)) * y) := by
  rfl

/-- Exact reduction of the two-variable MRC outage probability
$\mathbb{P}(\mathrm{SINR}_{D_2,S}^{x_2}(\beta_{ss}\beta_{s2} X_2^2) + \overline{W} < \gamma_{th2})$
to `mrcOutageIntegralExact` under independent $X_2^2 \sim \mathrm{Exponential}(N)$ and
$\overline{W} \sim \mathrm{Exponential}(\theta_{P_H} k_{P_H} \beta_{12} / \sigma^2)$. -/
theorem prob_sinrD2_lt_eq_mrcOutageIntegralExact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ} (hN : 1 ≤ N) (hPt : 0 < Pt)
    (hβss : 0 < βss) (hβs2 : 0 < βs2) (hα1 : 0 ≤ α1) (hσ : 0 < σSq) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) (hβ12 : 0 < β12) (hkPH : 0 < kPH) (hθPH : 0 < θPH)
    {X2Sq Wbar : Ω → ℝ}
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hW : HasLaw Wbar (ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹) P)
    (hindep : IndepFun X2Sq Wbar P) :
    P.real {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq + Wbar ω < γth2} =
      mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrX : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  let rW : ℝ := (θPH * kPH * β12 / σSq)⁻¹
  have hrW : 0 < rW := by simp only [rW]; positivity
  let μX := ProbabilityTheory.expMeasure (N : ℝ)⁻¹
  let μW := ProbabilityTheory.expMeasure rW
  let _ : IsProbabilityMeasure μX := ProbabilityTheory.isProbabilityMeasure_expMeasure hrX
  let _ : IsProbabilityMeasure μW := ProbabilityTheory.isProbabilityMeasure_expMeasure hrW
  let _ : IsProbabilityMeasure P := hX2.isProbabilityMeasure
  let S : Set (ℝ × ℝ) := {p | sinrD2S (βss * βs2 * p.1) Pt α1 α2 σSq + p.2 < γth2}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD2S_def]; fun_prop
  rw [(IndepFun.hasLaw_prod hX2 hW hindep).measureReal_eq hS_meas]
  have hβ : 0 < βss * βs2 := mul_pos hβss hβs2
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  let q : ℝ → ℝ := fun y ↦
    Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) * ((γth2 - y) / (α2 - α1 * γth2 + α1 * y)))
  let g : ℝ → ℝ := (Ioc 0 γth2).indicator fun y ↦ 1 - q y
  have hne : ∀ᵐ y ∂μW, y ≠ γth2 := by
    rw [ae_iff]; simp
  have hslice : ∀ᵐ y ∂μW, μX ((fun x ↦ (x, y)) ⁻¹' S) = ENNReal.ofReal (g y) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure rW, hne] with y hy0 hy_ne
    rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
    · have hy_mem : y ∈ Ioc 0 γth2 := ⟨hy0, hy_lt.le⟩
      simp only [g, indicator_of_mem hy_mem]
      let c : ℝ := σSq * (γth2 - y) / (Pt * βss * βs2 * (α2 - α1 * γth2 + α1 * y))
      have hden_y : 0 < α2 - α1 * γth2 + α1 * y := by nlinarith
      have hc_pos : 0 < c := by
        have hsub_y : 0 < γth2 - y := sub_pos.mpr hy_lt
        positivity
      have hα_y : α1 * (γth2 - y) < α2 := by linarith
      have hcongr_x : ((fun x ↦ (x, y)) ⁻¹' S) =ᵐ[μX] Iio c := by
        filter_upwards [TauCeti.Probability.ae_pos_expMeasure (N : ℝ)⁻¹] with x hx0
        have hh2 : 0 ≤ βss * βs2 * x := mul_nonneg hβ.le hx0.le
        simp only [mem_preimage, S, mem_ofPred_eq, mem_Iio]
        rw [← lt_sub_iff_add_lt, sinrD2S_lt_iff hh2 hPt hα1 hσ hα_y, ← lt_div_iff₀' hβ, div_div]
        simp only [c]
        rw [show Pt * (α2 - α1 * (γth2 - y)) * (βss * βs2) =
          Pt * βss * βs2 * (α2 - α1 * γth2 + α1 * y) by ring]
      have hreal : μX.real ((fun x ↦ (x, y)) ⁻¹' S) = 1 - q y := by
        rw [measureReal_congr hcongr_x]
        have hcompl := measureReal_compl (μ := μX) (s := Iio c) measurableSet_Iio
        rw [probReal_univ, compl_Iio, ← measureReal_congr Ioi_ae_eq_Ici,
          TauCeti.Probability.measureReal_Ioi_expMeasure hrX c, ite_eq_left hc_pos.le] at hcompl
        have hexp_eq :
            -((N : ℝ)⁻¹ * c) =
              (-σSq / (Pt * βss * βs2 * (N : ℝ))) *
                ((γth2 - y) / (α2 - α1 * γth2 + α1 * y)) := by
          simp only [c]
          have hN_ne := hN_pos.ne'; have hPt_ne := hPt.ne'
          have hβ_ne := hβ.ne'; have hdy_ne := hden_y.ne'
          field_simp
        rw [hexp_eq] at hcompl
        linarith
      rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hy_not : y ∉ Ioc 0 γth2 := fun h ↦ not_lt_of_ge h.2 hy_gt
      simp only [g, indicator_of_notMem hy_not, ENNReal.ofReal_zero]
      have hx0_null := ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (N : ℝ)⁻¹)
      refine measure_mono_null ?_ hx0_null
      intro x hx hx_pos
      have hh2 : 0 ≤ βss * βs2 * x := mul_nonneg hβ.le (le_of_lt hx_pos)
      have hα2_pos : 0 ≤ α2 := le_trans (mul_nonneg hα1 hγ2.le) hα.le
      have hnonneg : 0 ≤ sinrD2S (βss * βs2 * x) Pt α1 α2 σSq :=
        sinrD2S_nonneg hh2 hPt.le hα1 hα2_pos hσ.le
      simp only [mem_preimage, S, mem_ofPred_eq] at hx
      linarith
  have hq_cont : ContinuousOn q (Icc 0 γth2) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul
      ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun y hy ↦ ?_)
    have hy0 : 0 ≤ y := hy.1
    exact (by nlinarith : 0 < α2 - α1 * γth2 + α1 * y).ne'
  have hg_nonneg : ∀ y : ℝ, 0 ≤ g y := fun y ↦ by
    simp only [g]
    by_cases hy : y ∈ Ioc 0 γth2
    · rw [indicator_of_mem hy, sub_nonneg]
      have hy0 : 0 < y := hy.1
      have hy1 : y ≤ γth2 := hy.2
      have hden_y : 0 < α2 - α1 * γth2 + α1 * y := by nlinarith
      have hfrac_nonneg : 0 ≤ (γth2 - y) / (α2 - α1 * γth2 + α1 * y) :=
        div_nonneg (sub_nonneg.mpr hy1) hden_y.le
      have hneg_fac : -σSq / (Pt * βss * βs2 * (N : ℝ)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (by positivity)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg_fac hfrac_nonneg)
    · rw [indicator_of_notMem hy]
  have h_ind1_int : Integrable ((Ioc 0 γth2).indicator fun _ : ℝ ↦ (1 : ℝ)) μW :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
  have h_indq_int : Integrable ((Ioc 0 γth2).indicator q) μW := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun y ↦ ?_)
    · rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc]
      exact (hq_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · by_cases hy : y ∈ Ioc 0 γth2
      · rw [indicator_of_mem hy, Real.norm_of_nonneg (Real.exp_nonneg _)]
        have h1 : 0 ≤ 1 - q y := by simpa [g, hy] using hg_nonneg y
        linarith
      · rw [indicator_of_notMem hy, norm_zero]; exact zero_le_one
  have hg_split :
      g = fun y ↦ (Ioc 0 γth2).indicator (fun _ ↦ (1 : ℝ)) y - (Ioc 0 γth2).indicator q y := by
    ext y; by_cases hy : y ∈ Ioc 0 γth2 <;> simp [g, hy]
  have hg_int : Integrable g μW := hg_split ▸ h_ind1_int.sub h_indq_int
  have hprod_real : (μX.prod μW).real S = ∫ y, g y ∂μW := by
    rw [measureReal_def, Measure.prod_apply_symm hS_meas, lintegral_congr_ae hslice,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nonneg)
        hg_int.aestronglyMeasurable]
  rw [hprod_real, hg_split, integral_sub h_ind1_int h_indq_int, mrcOutageIntegralExact_def]
  congr 1
  · rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
    have hIoc_eq : (Ioc 0 γth2 : Set ℝ) =ᵐ[μW] Iio γth2 := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure rW, hne] with y hy0 hy_ne
      simp only [mem_Ioc, mem_Iio]
      exact ⟨fun h ↦ lt_of_le_of_ne h.2 hy_ne, fun h ↦ ⟨hy0, h.le⟩⟩
    rw [measureReal_congr hIoc_eq]
    have hcompl := measureReal_compl (μ := μW) (s := Iio γth2) measurableSet_Iio
    rw [probReal_univ, compl_Iio, ← measureReal_congr Ioi_ae_eq_Ici,
      TauCeti.Probability.measureReal_Ioi_expMeasure hrW γth2, ite_eq_left hγ2.le] at hcompl
    have hrW_arg : -(rW * γth2) = -σSq * γth2 / (kPH * θPH * β12) := by
      simp only [rW]
      have h1 := hkPH.ne'; have h2 := hθPH.ne'; have h3 := hβ12.ne'; have h4 := hσ.ne'
      field_simp
    rw [hrW_arg] at hcompl
    linarith
  · rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hrW,
      intervalIntegral.integral_of_le hγ2.le]
    have hrW_val : rW = σSq / (β12 * θPH * kPH) := by
      simp only [rW]
      have h1 := hkPH.ne'; have h2 := hθPH.ne'; have h3 := hβ12.ne'; have h4 := hσ.ne'
      field_simp
    have hcongr_ind :
        EqOn
          (fun y : ℝ ↦ (rW * Real.exp (-(rW * y))) • (Ioc 0 γth2).indicator q y)
          ((Ioc 0 γth2).indicator fun y ↦
            (σSq / (β12 * θPH * kPH)) *
              Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) *
                ((γth2 - y) / (α2 - α1 * γth2 + α1 * y)) -
                (σSq / (β12 * θPH * kPH)) * y))
          (Ioi (0 : ℝ)) := by
      intro y _
      dsimp only
      by_cases hy : y ∈ Ioc 0 γth2
      · rw [indicator_of_mem hy, indicator_of_mem hy, smul_eq_mul, hrW_val]
        simp only [q]
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_ind,
      setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right Ioc_subset_Ioi_self]

/-- Exact cooperative outage probability decomposition for Device 2 when the $D_1$-decoding pair
$(X_1^2, I_{\mathrm{SI}})$ is independent of the $D_2$-MRC pair $(X_2^2, \overline{W})$:
$P_{\mathrm{out}}^{D_2} = I_{\mathrm{exact}} + \chi \left(1 - I_{\mathrm{exact}} -
\exp\!\left(\frac{-\sigma^2 \gamma_{th2}}{P_t \beta_{ss}\beta_{s2} N (\alpha_2 -
\alpha_1 \gamma_{th2})}\right)\right)$. -/
theorem outageProbD2_cooperative_exact_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {k1 θ1 Pt ρ α1 α2 βss βs1 βs2 σSq ωSI β12 kPH θPH γth2 : ℝ}
    (hN : 1 ≤ N) (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hβs2 : 0 < βs2) (hσ : 0 < σSq) (hω : 0 < ωSI)
    (hβ12 : 0 < β12) (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) {X1Sq isi X2Sq ph h12Sq : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure (ωSI * kPH * θPH)⁻¹) P)
    (hindep1 : IndepFun X1Sq isi P)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hW : HasLaw (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq)
      (ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹) P)
    (hindep2 : IndepFun X2Sq (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq) P)
    (hindep12 : IndepFun (fun ω ↦ (X1Sq ω, isi ω))
      (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)) P) :
    let Iex := mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH
    let χ := chiParam k1 θ1 βss βs1 σSq ωSI kPH θPH (xi2 γth2 Pt ρ α1 α2)
    outageProbD2 P (fun ω ↦ βss * βs1 * X1Sq ω) isi (fun ω ↦ βss * βs2 * X2Sq ω)
        ph h12Sq Pt ρ α1 α2 σSq γth2 =
      Iex + χ * (1 - Iex -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)))) := by
  intro Iex χ
  let μ1 := ProbabilityTheory.gammaMeasure k1 θ1⁻¹
  let μ2 := ProbabilityTheory.expMeasure (ωSI * kPH * θPH)⁻¹
  let μ3 := ProbabilityTheory.expMeasure (N : ℝ)⁻¹
  let μ4 := ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹
  let _ : IsProbabilityMeasure μ1 :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure μ2 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure μ3 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (Nat.cast_pos.mpr hN))
  let _ : IsProbabilityMeasure μ4 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  let U1 : Ω → ℝ × ℝ := fun ω ↦ (X1Sq ω, isi ω)
  let U2 : Ω → ℝ × ℝ := fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)
  have hLaw1 : HasLaw U1 (μ1.prod μ2) P := IndepFun.hasLaw_prod hX1 hisi hindep1
  have hLaw2 : HasLaw U2 (μ3.prod μ4) P := IndepFun.hasLaw_prod hX2 hW hindep2
  have hLaw12 : HasLaw (fun ω ↦ (U1 ω, U2 ω)) ((μ1.prod μ2).prod (μ3.prod μ4)) P :=
    IndepFun.hasLaw_prod hLaw1 hLaw2 hindep12
  let SA : Set (ℝ × ℝ) := {p | sinrD1x2 (βss * βs1 * p.1) p.2 Pt ρ α1 α2 σSq < γth2}
  let SBS : Set (ℝ × ℝ) := {q | sinrD2S (βss * βs2 * q.1) Pt α1 α2 σSq < γth2}
  let SBM : Set (ℝ × ℝ) := {q | sinrD2S (βss * βs2 * q.1) Pt α1 α2 σSq + q.2 < γth2}
  have hSA : MeasurableSet SA := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD1x2_def]; fun_prop
  have hSBS : MeasurableSet SBS := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD2S_def]; fun_prop
  have hSBM : MeasurableSet SBM := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD2S_def]; fun_prop
  rw [outageProbD2_def]
  have hterm1 :
      P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
          sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} =
        P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} *
          P.real {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} := by
    have h1 := hLaw12.measureReal_eq (hSA.prod hSBS)
    change P.real {ω | U1 ω ∈ SA ∧ U2 ω ∈ SBS} = ((μ1.prod μ2).prod (μ3.prod μ4)).real (SA ×ˢ SBS)
      at h1
    rw [measureReal_prod_prod, ← hLaw1.measureReal_eq hSA, ← hLaw2.measureReal_eq hSBS] at h1
    exact h1
  have hterm2 :
      P.real {ω | γth2 ≤ sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
          sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} =
        (1 - P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2}) *
          P.real {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq +
            snrD2D1 (ph ω) (h12Sq ω) σSq < γth2} := by
    have h2 := hLaw12.measureReal_eq (hSA.compl.prod hSBM)
    change P.real {ω | U1 ω ∈ SAᶜ ∧ U2 ω ∈ SBM} =
      ((μ1.prod μ2).prod (μ3.prod μ4)).real (SAᶜ ×ˢ SBM) at h2
    rw [measureReal_prod_prod, measureReal_compl hSA, probReal_univ, ← hLaw1.measureReal_eq hSA,
      ← hLaw2.measureReal_eq hSBM] at h2
    have heq_set :
        {ω | γth2 ≤ sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
            sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} =
          {ω | U1 ω ∈ SAᶜ ∧ U2 ω ∈ SBM} := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, SA, SBM, U1, U2, not_lt, sinrD2_def]
    rw [heq_set, h2]
  rw [hterm1, hterm2,
    prob_sinrD1x2_lt_eq_chiParam hk1 hθ1 hPt hρ hα1 hβss hβs1 hσ hω hkPH hθPH hγ2 hα
      hX1 hisi hindep1,
    prob_sinrD2S_lt_eq hN hPt hβss hβs2 hα1 hσ hγ2.le hα hX2,
    prob_sinrD2_lt_eq_mrcOutageIntegralExact hN hPt hβss hβs2 hα1 hσ hγ2 hα hβ12 hkPH hθPH
      hX2 hW hindep2]
  change χ * _ + (1 - χ) * Iex = _
  ring

/-- Repaired closed-form linearized MRC outage integral $I_{\mathrm{approx}}$ (with continuous
resonance evaluation when $\beta_{12} k_{P_H}\theta_{P_H} = P_t \beta_{ss}\beta_{s2} N (\alpha_2 -
\alpha_1 \gamma_{th2})$). -/
noncomputable def mrcOutageIntegralApprox (N : ℕ)
    (Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ) : ℝ :=
  if β12 * kPH * θPH = Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2) then
    1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12)) -
      (σSq / (β12 * kPH * θPH)) * γth2 * Real.exp (-σSq * γth2 / (kPH * θPH * β12))
  else
    1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12)) -
      Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) *
        ((Real.exp (σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) -
            γth2 * σSq / (β12 * kPH * θPH)) - 1) /
          (β12 * kPH * θPH / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) - 1))

theorem mrcOutageIntegralApprox_def (N : ℕ) (Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ) :
    mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH =
      if β12 * kPH * θPH = Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2) then
        1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12)) -
          (σSq / (β12 * kPH * θPH)) * γth2 * Real.exp (-σSq * γth2 / (kPH * θPH * β12))
      else
        1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12)) -
          Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) *
            ((Real.exp (σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) -
                γth2 * σSq / (β12 * kPH * θPH)) - 1) /
              (β12 * kPH * θPH / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) - 1)) := by
  rfl

/-- Off-resonance closed-form expression for `mrcOutageIntegralApprox` when
$\beta_{12} k_{P_H}\theta_{P_H} \neq P_t \beta_{ss}\beta_{s2} N
(\alpha_2 - \alpha_1 \gamma_{th2})$. -/
theorem mrcOutageIntegralApprox_of_ne {N : ℕ} {Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ}
    (hne : β12 * kPH * θPH ≠ Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) :
    mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH =
      1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12)) -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) *
          ((Real.exp (σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) -
              γth2 * σSq / (β12 * kPH * θPH)) - 1) /
            (β12 * kPH * θPH / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) - 1)) := by
  rw [mrcOutageIntegralApprox_def, ite_eq_right hne]

/-- Exact evaluation of the linearized exponential integral to `mrcOutageIntegralApprox` across
both resonant and non-resonant parameter regimes. -/
theorem linearized_integral_eq_mrcOutageIntegralApprox {N : ℕ}
    {Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ} (hN : 1 ≤ N) (hPt : 0 < Pt) (hβss : 0 < βss)
    (hβs2 : 0 < βs2) (hσ : 0 < σSq) (hα : α1 * γth2 < α2) (hβ12 : 0 < β12) (hkPH : 0 < kPH)
    (hθPH : 0 < θPH) :
    (1 - Real.exp (-σSq * γth2 / (kPH * θPH * β12))) -
        (Real.exp (-γth2 * σSq / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) * σSq /
            (β12 * θPH * kPH)) *
          (∫ y in (0 : ℝ)..γth2,
            Real.exp (y * (σSq / (Pt * (N : ℝ) * βss * βs2 * (α2 - α1 * γth2)) -
              σSq / (β12 * θPH * kPH)))) =
      mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  let A1 : ℝ := Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)
  let A2 : ℝ := β12 * kPH * θPH
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 < A2 := by positivity
  have hA1_alt : Pt * (N : ℝ) * βss * βs2 * (α2 - α1 * γth2) = A1 := by dsimp only [A1]; ring
  have hA2_alt : β12 * θPH * kPH = A2 := by dsimp only [A2]; ring
  have hA2_alt' : kPH * θPH * β12 = A2 := by dsimp only [A2]; ring
  rw [mrcOutageIntegralApprox_def, hA1_alt, hA2_alt, hA2_alt']
  change _ = if A2 = A1 then _ else _
  split_ifs with heq
  · have hslope : σSq / A1 - σSq / A2 = 0 := by rw [heq, sub_self]
    simp only [hslope, mul_zero, Real.exp_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    have hexp_eq : -γth2 * σSq / A1 = -σSq * γth2 / A2 := by rw [heq]; ring
    rw [hexp_eq]; ring
  · let r : ℝ := σSq / A1 - σSq / A2
    have hr_ne : r ≠ 0 := by
      intro hr0
      have hdiv : σSq / A1 = σSq / A2 := sub_eq_zero.mp hr0
      rw [div_eq_div_iff hA1.ne' hA2.ne'] at hdiv
      exact heq (mul_left_cancel₀ hσ.ne' hdiv)
    have hftc :
        (∫ y in (0 : ℝ)..γth2, Real.exp (y * r)) = (Real.exp (γth2 * r) - 1) / r := by
      have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) γth2,
          HasDerivAt (fun u : ℝ ↦ Real.exp (u * r) / r) (Real.exp (y * r)) y := fun y _ ↦ by
        have hlin : HasDerivAt (fun u : ℝ ↦ u * r) r y := by
          simpa using (hasDerivAt_id y).mul_const r
        convert (hlin.exp).div_const r using 1
        exact (mul_div_cancel_right₀ _ hr_ne).symm
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [sub_div]
    change (1 - Real.exp (-σSq * γth2 / A2)) -
        (Real.exp (-γth2 * σSq / A1) * σSq / A2) * (∫ y in (0 : ℝ)..γth2, Real.exp (y * r)) = _
    rw [hftc]
    have hexp1 : -γth2 * σSq / A1 = -σSq * γth2 / A1 := by ring
    have hexp2 : γth2 * r = σSq * γth2 / A1 - γth2 * σSq / A2 := by simp [r]; ring
    rw [hexp1, hexp2]
    congr 1
    have hratio : (σSq / A2) / r = 1 / (A2 / A1 - 1) := by
      simp only [r]
      have hσ_ne := hσ.ne'; have hA1_ne := hA1.ne'; have hA2_ne := hA2.ne'
      have hsub_ne : A2 - A1 ≠ 0 := sub_ne_zero.mpr heq
      field_simp
    calc
      (Real.exp (-σSq * γth2 / A1) * σSq / A2) *
          ((Real.exp (σSq * γth2 / A1 - γth2 * σSq / A2) - 1) / r)
        = Real.exp (-σSq * γth2 / A1) *
            ((Real.exp (σSq * γth2 / A1 - γth2 * σSq / A2) - 1) * ((σSq / A2) / r)) := by ring
      _ = Real.exp (-σSq * γth2 / A1) *
            ((Real.exp (σSq * γth2 / A1 - γth2 * σSq / A2) - 1) / (A2 / A1 - 1)) := by
            rw [hratio, mul_one_div]

/-- Monotone upper-bound inequality $I_{\mathrm{exact}} \le I_{\mathrm{approx}}$ across the entire
feasible physical parameter domain. -/
theorem mrcOutageIntegralExact_le_approx {N : ℕ} {Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ}
    (hN : 1 ≤ N) (hPt : 0 < Pt) (hβss : 0 < βss) (hβs2 : 0 < βs2) (hα1 : 0 ≤ α1)
    (hσ : 0 < σSq) (hγ2 : 0 ≤ γth2) (hα : α1 * γth2 < α2) (hβ12 : 0 < β12) (hkPH : 0 < kPH)
    (hθPH : 0 < θPH) :
    mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH ≤
      mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH := by
  rw [← linearized_integral_eq_mrcOutageIntegralApprox hN hPt hβss hβs2 hσ hα hβ12 hkPH hθPH,
    mrcOutageIntegralExact_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : 0 < α2 - α1 * γth2 := sub_pos.mpr hα
  let lam2 : ℝ := σSq / (β12 * θPH * kPH)
  have hlam2 : 0 < lam2 := by positivity
  let f_lin : ℝ → ℝ := fun y ↦
    lam2 * Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) *
      ((γth2 - y) / (α2 - α1 * γth2)) - lam2 * y)
  let f_ex : ℝ → ℝ := fun y ↦
    lam2 * Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) *
      ((γth2 - y) / (α2 - α1 * γth2 + α1 * y)) - lam2 * y)
  have hlin_rew :
      (Real.exp (-γth2 * σSq / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) * σSq /
          (β12 * θPH * kPH)) *
        (∫ y in (0 : ℝ)..γth2,
          Real.exp (y * (σSq / (Pt * (N : ℝ) * βss * βs2 * (α2 - α1 * γth2)) -
            σSq / (β12 * θPH * kPH)))) = ∫ y in (0 : ℝ)..γth2, f_lin y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [f_lin, lam2]
    have hPt_ne := hPt.ne'; have hβss_ne := hβss.ne'; have hβs2_ne := hβs2.ne'
    have hN_ne := hN_pos.ne'; have hdiff_ne := hdiff.ne'
    have hexp_eq :
        Real.exp (-γth2 * σSq / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) *
          Real.exp (y * (σSq / (Pt * (N : ℝ) * βss * βs2 * (α2 - α1 * γth2)) -
            σSq / (β12 * θPH * kPH))) =
          Real.exp ((-σSq / (Pt * βss * βs2 * (N : ℝ))) * ((γth2 - y) / (α2 - α1 * γth2)) -
            (σSq / (β12 * θPH * kPH)) * y) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    linear_combination (σSq / (β12 * θPH * kPH)) * hexp_eq
  rw [hlin_rew]
  have hint_lin : IntervalIntegrable f_lin volume 0 γth2 :=
    Continuous.intervalIntegrable (by simp only [f_lin]; fun_prop) 0 γth2
  have hint_ex : IntervalIntegrable f_ex volume 0 γth2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hγ2]
    refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
    refine (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun y hy ↦ ?_)).sub
      (continuousOn_const.mul continuousOn_id)
    exact (by nlinarith [hy.1] : 0 < α2 - α1 * γth2 + α1 * y).ne'
  have hmono : (∫ y in (0 : ℝ)..γth2, f_lin y) ≤ ∫ y in (0 : ℝ)..γth2, f_ex y := by
    refine intervalIntegral.integral_mono_on hγ2 hint_lin hint_ex fun y hy ↦ ?_
    simp only [f_lin, f_ex]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hlam2.le
    have hfrac_le : (γth2 - y) / (α2 - α1 * γth2 + α1 * y) ≤ (γth2 - y) / (α2 - α1 * γth2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hy.2) hdiff (by nlinarith [hy.1])
    have hneg_fac : -σSq / (Pt * βss * βs2 * (N : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) (by positivity)
    linarith [mul_le_mul_of_nonpos_left hfrac_le hneg_fac]
  linarith

/-- Cooperative Device 2 outage upper-bound theorem: under the joint channel and harvested-power
assumptions, $P_{\mathrm{out}}^{D_2}$ is bounded above by the repaired closed-form formula
$I_{\mathrm{approx}} + \chi (1 - I_{\mathrm{approx}} - \exp(-\sigma^2 \gamma_{th2} / (P_t \beta_{ss}
\beta_{s2} N (\alpha_2 - \alpha_1 \gamma_{th2}))))$. -/
theorem outageProbD2_cooperative_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {k1 θ1 Pt ρ α1 α2 βss βs1 βs2 σSq ωSI β12 kPH θPH γth2 : ℝ}
    (hN : 1 ≤ N) (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hβs2 : 0 < βs2) (hσ : 0 < σSq) (hω : 0 < ωSI)
    (hβ12 : 0 < β12) (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) {X1Sq isi X2Sq ph h12Sq : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hisi : HasLaw isi (ProbabilityTheory.expMeasure (ωSI * kPH * θPH)⁻¹) P)
    (hindep1 : IndepFun X1Sq isi P)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hW : HasLaw (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq)
      (ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹) P)
    (hindep2 : IndepFun X2Sq (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq) P)
    (hindep12 : IndepFun (fun ω ↦ (X1Sq ω, isi ω))
      (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)) P) :
    let Iap := mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH
    let χ := chiParam k1 θ1 βss βs1 σSq ωSI kPH θPH (xi2 γth2 Pt ρ α1 α2)
    outageProbD2 P (fun ω ↦ βss * βs1 * X1Sq ω) isi (fun ω ↦ βss * βs2 * X2Sq ω)
        ph h12Sq Pt ρ α1 α2 σSq γth2 ≤
      Iap + χ * (1 - Iap -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)))) := by
  intro Iap χ
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  rw [outageProbD2_cooperative_exact_eq hN hk1 hθ1 hPt hρ hα1 hβss hβs1 hβs2 hσ hω hβ12 hkPH
    hθPH hγ2 hα hX1 hisi hindep1 hX2 hW hindep2 hindep12]
  have hI_le : mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH ≤ Iap :=
    mrcOutageIntegralExact_le_approx hN hPt hβss hβs2 hα1 hσ hγ2.le hα hβ12 hkPH hθPH
  have hχ_eq := prob_sinrD1x2_lt_eq_chiParam hk1 hθ1 hPt hρ hα1 hβss hβs1 hσ hω hkPH hθPH
    hγ2 hα hX1 hisi hindep1
  change _ = χ at hχ_eq
  have hχ_le_one : χ ≤ 1 := hχ_eq ▸ measureReal_le_one
  nlinarith

/-- End-to-end cooperative Device 2 outage upper-bound corollary consuming the RIS Nakagami-$m$
cascade parameters, repaired harvested-power shape/scale parameters, and target rate $R_2$. -/
theorem outageProbD2_cooperative_system_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {mss ms1 Pth a b Pt ρ α1 α2 βss βs1 βs2 σSq ωSI β12 R2 : ℝ}
    (hN : 1 ≤ N) (hmss : 0 < mss) (hms1 : 0 < ms1) (hPth : 0 < Pth) (ha : 0 < a) (hPt : 0 < Pt)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα1 : 0 ≤ α1) (hβss : 0 < βss) (hβs1 : 0 < βs1)
    (hβs2 : 0 < βs2) (hσ : 0 < σSq) (hω : 0 < ωSI) (hβ12 : 0 < β12) (hR2 : 0 < R2)
    (hα : α1 * targetSinr R2 < α2)
    (hsmall : 0 < 1 + Real.exp (a * b) * (1 - 2 * zetaParam a Pt ρ βss βs1
      (theta1Param (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
        (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))))
    {X1Sq isi X2Sq ph h12Sq : Ω → ℝ}
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure
      (k1Param (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
        (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))
      (theta1Param (gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1))
        (gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)))⁻¹) P)
    (hisi :
      let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
      let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
      let k1 := k1Param kX1 θX1
      let ζ := zetaParam a Pt ρ βss βs1 (theta1Param kX1 θX1)
      HasLaw isi (ProbabilityTheory.expMeasure
        (ωSI * harvestedPowerShape k1 a b ζ * harvestedPowerScale Pth k1 a b ζ)⁻¹) P)
    (hindep1 : IndepFun X1Sq isi P)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hW :
      let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
      let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
      let k1 := k1Param kX1 θX1
      let ζ := zetaParam a Pt ρ βss βs1 (theta1Param kX1 θX1)
      HasLaw (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq) (ProbabilityTheory.expMeasure
        (harvestedPowerScale Pth k1 a b ζ * harvestedPowerShape k1 a b ζ * β12 / σSq)⁻¹) P)
    (hindep2 : IndepFun X2Sq (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq) P)
    (hindep12 : IndepFun (fun ω ↦ (X1Sq ω, isi ω))
      (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)) P) :
    let kX1 := gammaShapeX1 N (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let θX1 := gammaScaleX1 (nakagamiMean mss 1) (nakagamiMean ms1 1)
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam a Pt ρ βss βs1 θ1
    let kPH := harvestedPowerShape k1 a b ζ
    let θPH := harvestedPowerScale Pth k1 a b ζ
    let γth2 := targetSinr R2
    let Iap := mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH
    let χ := chiParam k1 θ1 βss βs1 σSq ωSI kPH θPH (xi2 γth2 Pt ρ α1 α2)
    outageProbD2 P (fun ω ↦ βss * βs1 * X1Sq ω) isi (fun ω ↦ βss * βs2 * X2Sq ω)
        ph h12Sq Pt ρ α1 α2 σSq γth2 ≤
      Iap + χ * (1 - Iap -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)))) := by
  intro kX1 θX1 k1 θ1 ζ kPH θPH γth2 Iap χ
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos hN hmss hms1
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos hmss hms1
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ : 0 < ζ := zetaParam_pos ha hPt hρ0 hβss hβs1 hθ1
  exact outageProbD2_cooperative_le hN hk1 hθ1 hPt hρ1 hα1 hβss hβs1 hβs2 hσ hω hβ12
    (harvestedPowerShape_pos hk1 hζ hsmall) (harvestedPowerScale_pos hPth hk1 hζ hsmall)
    (targetSinr_pos hR2) hα hX1 hisi hindep1 hX2 hW hindep2 hindep12

/-- Exact cooperative outage probability decomposition for Device 2 in the ideal
self-interference-free regime ($\omega = 0$, $I_{\mathrm{SI}} = 0$ a.e.) when $X_1^2$ is
independent of the $D_2$-MRC pair $(X_2^2, \overline{W})$. -/
theorem outageProbD2_cooperative_no_si_exact_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {k1 θ1 Pt ρ α1 α2 βss βs1 βs2 σSq β12 kPH θPH γth2 : ℝ}
    (hN : 1 ≤ N) (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hβs2 : 0 < βs2) (hσ : 0 < σSq)
    (hβ12 : 0 < β12) (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) {X1Sq isi X2Sq ph h12Sq : Ω → ℝ}
    (hisi : isi =ᵐ[P] 0)
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hW : HasLaw (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq)
      (ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹) P)
    (hindep2 : IndepFun X2Sq (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq) P)
    (hindep12 : IndepFun X1Sq (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)) P) :
    let Iex := mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH
    let χ := chiParam k1 θ1 βss βs1 σSq 0 kPH θPH (xi2 γth2 Pt ρ α1 α2)
    outageProbD2 P (fun ω ↦ βss * βs1 * X1Sq ω) isi (fun ω ↦ βss * βs2 * X2Sq ω)
        ph h12Sq Pt ρ α1 α2 σSq γth2 =
      Iex + χ * (1 - Iex -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)))) := by
  intro Iex χ
  let μ1 := ProbabilityTheory.gammaMeasure k1 θ1⁻¹
  let μ3 := ProbabilityTheory.expMeasure (N : ℝ)⁻¹
  let μ4 := ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹
  let _ : IsProbabilityMeasure μ1 :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure μ3 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (Nat.cast_pos.mpr hN))
  let _ : IsProbabilityMeasure μ4 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  let U2 : Ω → ℝ × ℝ := fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)
  have hLaw2 : HasLaw U2 (μ3.prod μ4) P := IndepFun.hasLaw_prod hX2 hW hindep2
  have hLaw12 : HasLaw (fun ω ↦ (X1Sq ω, U2 ω)) (μ1.prod (μ3.prod μ4)) P :=
    IndepFun.hasLaw_prod hX1 hLaw2 hindep12
  let SA : Set ℝ := {x | sinrD1x2 (βss * βs1 * x) 0 Pt ρ α1 α2 σSq < γth2}
  let SBS : Set (ℝ × ℝ) := {q | sinrD2S (βss * βs2 * q.1) Pt α1 α2 σSq < γth2}
  let SBM : Set (ℝ × ℝ) := {q | sinrD2S (βss * βs2 * q.1) Pt α1 α2 σSq + q.2 < γth2}
  have hSA : MeasurableSet SA := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD1x2_def]; fun_prop
  have hSBS : MeasurableSet SBS := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD2S_def]; fun_prop
  have hSBM : MeasurableSet SBM := by
    refine measurableSet_lt ?_ measurable_const; simp only [sinrD2S_def]; fun_prop
  have hcongrA :
      ({ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
        {ω | X1Sq ω ∈ SA} := by
    filter_upwards [hisi] with ω hω
    have h0 : isi ω = 0 := hω
    simp only [mem_ofPred_eq, SA, h0]
  rw [outageProbD2_def]
  have hterm1 :
      P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
          sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} =
        P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2} *
          P.real {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} := by
    have hcongr1 :
        ({ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2 ∧
            sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
          {ω | X1Sq ω ∈ SA ∧ U2 ω ∈ SBS} := by
      filter_upwards [hisi] with ω hω
      have h0 : isi ω = 0 := hω
      simp only [mem_ofPred_eq, SA, SBS, U2, h0]
    have h1 := hLaw12.measureReal_eq (hSA.prod hSBS)
    change P.real {ω | X1Sq ω ∈ SA ∧ U2 ω ∈ SBS} =
      (μ1.prod (μ3.prod μ4)).real (SA ×ˢ SBS) at h1
    rw [measureReal_prod_prod, ← hX1.measureReal_eq hSA, ← hLaw2.measureReal_eq hSBS] at h1
    rw [measureReal_congr hcongr1, h1, measureReal_congr hcongrA]
    rfl
  have hterm2 :
      P.real {ω | γth2 ≤ sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
          sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} =
        (1 - P.real {ω | sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq < γth2}) *
          P.real {ω | sinrD2S (βss * βs2 * X2Sq ω) Pt α1 α2 σSq +
            snrD2D1 (ph ω) (h12Sq ω) σSq < γth2} := by
    have hcongr2 :
        ({ω | γth2 ≤ sinrD1x2 (βss * βs1 * X1Sq ω) (isi ω) Pt ρ α1 α2 σSq ∧
            sinrD2 (βss * βs2 * X2Sq ω) (ph ω) (h12Sq ω) Pt α1 α2 σSq < γth2} : Set Ω) =ᵐ[P]
          {ω | X1Sq ω ∈ SAᶜ ∧ U2 ω ∈ SBM} := by
      filter_upwards [hisi] with ω hω
      have h0 : isi ω = 0 := hω
      simp only [mem_ofPred_eq, mem_compl_iff, SA, SBM, U2, h0, not_lt, sinrD2_def]
    have h2 := hLaw12.measureReal_eq (hSA.compl.prod hSBM)
    change P.real {ω | X1Sq ω ∈ SAᶜ ∧ U2 ω ∈ SBM} =
      (μ1.prod (μ3.prod μ4)).real (SAᶜ ×ˢ SBM) at h2
    rw [measureReal_prod_prod, measureReal_compl hSA, probReal_univ, ← hX1.measureReal_eq hSA,
      ← hLaw2.measureReal_eq hSBM] at h2
    rw [measureReal_congr hcongr2, h2, measureReal_congr hcongrA]
    rfl
  rw [hterm1, hterm2,
    prob_sinrD1x2_lt_eq_chiParam_zero kPH θPH hk1 hθ1 hPt hρ hα1 hβss hβs1 hσ hα hisi hX1,
    prob_sinrD2S_lt_eq hN hPt hβss hβs2 hα1 hσ hγ2.le hα hX2,
    prob_sinrD2_lt_eq_mrcOutageIntegralExact hN hPt hβss hβs2 hα1 hσ hγ2 hα hβ12 hkPH hθPH
      hX2 hW hindep2]
  change χ * _ + (1 - χ) * Iex = _
  ring

/-- Cooperative Device 2 outage upper-bound theorem in the ideal self-interference-free regime
($\omega = 0$, $I_{\mathrm{SI}} = 0$ a.e.): $P_{\mathrm{out}}^{D_2}$ is bounded above by the
repaired closed-form formula $I_{\mathrm{approx}} + \chi (1 - I_{\mathrm{approx}} -
\exp(-\sigma^2 \gamma_{th2} / (P_t \beta_{ss}\beta_{s2} N (\alpha_2 - \alpha_1 \gamma_{th2}))))$
evaluated at $\omega = 0$. -/
theorem outageProbD2_cooperative_no_si_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {k1 θ1 Pt ρ α1 α2 βss βs1 βs2 σSq β12 kPH θPH γth2 : ℝ}
    (hN : 1 ≤ N) (hk1 : 0 < k1) (hθ1 : 0 < θ1) (hPt : 0 < Pt) (hρ : ρ < 1) (hα1 : 0 ≤ α1)
    (hβss : 0 < βss) (hβs1 : 0 < βs1) (hβs2 : 0 < βs2) (hσ : 0 < σSq)
    (hβ12 : 0 < β12) (hkPH : 0 < kPH) (hθPH : 0 < θPH) (hγ2 : 0 < γth2)
    (hα : α1 * γth2 < α2) {X1Sq isi X2Sq ph h12Sq : Ω → ℝ}
    (hisi : isi =ᵐ[P] 0)
    (hX1 : HasLaw X1Sq (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) P)
    (hX2 : HasLaw X2Sq (ProbabilityTheory.expMeasure (N : ℝ)⁻¹) P)
    (hW : HasLaw (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq)
      (ProbabilityTheory.expMeasure (θPH * kPH * β12 / σSq)⁻¹) P)
    (hindep2 : IndepFun X2Sq (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) σSq) P)
    (hindep12 : IndepFun X1Sq (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) σSq)) P) :
    let Iap := mrcOutageIntegralApprox N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH
    let χ := chiParam k1 θ1 βss βs1 σSq 0 kPH θPH (xi2 γth2 Pt ρ α1 α2)
    outageProbD2 P (fun ω ↦ βss * βs1 * X1Sq ω) isi (fun ω ↦ βss * βs2 * X2Sq ω)
        ph h12Sq Pt ρ α1 α2 σSq γth2 ≤
      Iap + χ * (1 - Iap -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)))) := by
  intro Iap χ
  let _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure k1 θ1⁻¹) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure P := hX1.isProbabilityMeasure
  rw [outageProbD2_cooperative_no_si_exact_eq hN hk1 hθ1 hPt hρ hα1 hβss hβs1 hβs2 hσ hβ12 hkPH
    hθPH hγ2 hα hisi hX1 hX2 hW hindep2 hindep12]
  have hI_le : mrcOutageIntegralExact N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH ≤ Iap :=
    mrcOutageIntegralExact_le_approx hN hPt hβss hβs2 hα1 hσ hγ2.le hα hβ12 hkPH hθPH
  have hχ_eq := prob_sinrD1x2_lt_eq_chiParam_zero kPH θPH hk1 hθ1 hPt hρ hα1 hβss hβs1 hσ hα
    hisi hX1
  change _ = χ at hχ_eq
  have hχ_le_one : χ ≤ 1 := hχ_eq ▸ measureReal_le_one
  nlinarith

/-! ### Source Discrepancy Counterexample and Joint Intended-Domain Non-Vacuity -/

/-- Verbatim printed expression for $I$ from `main_v2b.tex` (line 429), where the minus sign is
omitted in the first exponential $\exp(\sigma^2 \gamma_{th2} / (k_{P_H}\theta_{P_H}\beta_{12}))$. -/
noncomputable def mrcOutageIntegralSource (N : ℕ)
    (Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ) : ℝ :=
  1 - Real.exp (σSq * γth2 / (kPH * θPH * β12)) -
    Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) *
      ((Real.exp (σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) -
          γth2 * σSq / (β12 * kPH * θPH)) - 1) /
        (β12 * kPH * θPH / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) - 1))

theorem mrcOutageIntegralSource_def (N : ℕ) (Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH : ℝ) :
    mrcOutageIntegralSource N Pt βss βs2 α1 α2 σSq γth2 β12 kPH θPH =
      1 - Real.exp (σSq * γth2 / (kPH * θPH * β12)) -
        Real.exp (-σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2))) *
          ((Real.exp (σSq * γth2 / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) -
              γth2 * σSq / (β12 * kPH * θPH)) - 1) /
            (β12 * kPH * θPH / (Pt * βss * βs2 * (N : ℝ) * (α2 - α1 * γth2)) - 1)) := by
  rfl

/-- Counterexample refuting `mrcOutageIntegralSource`: on explicit positive physical parameters,
the printed expression evaluates to a strictly negative number whereas `mrcOutageIntegralExact` is
a nonnegative event probability, so the two cannot coincide. -/
theorem erratum_theo_PoutD2_source_I_neg :
    mrcOutageIntegralSource 30 1 1 1 (1 / 5) (4 / 5) 1 1 1 1 1 < 0 ∧
      0 ≤ mrcOutageIntegralExact 30 1 1 1 (1 / 5) (4 / 5) 1 1 1 1 1 ∧
      mrcOutageIntegralSource 30 1 1 1 (1 / 5) (4 / 5) 1 1 1 1 1 ≠
        mrcOutageIntegralExact 30 1 1 1 (1 / 5) (4 / 5) 1 1 1 1 1 := by
  have hneg : mrcOutageIntegralSource 30 1 1 1 (1 / 5) (4 / 5) 1 1 1 1 1 < 0 := by
    rw [mrcOutageIntegralSource_def]
    have hexp1 : 1 < Real.exp ((1 : ℝ) * 1 / (1 * 1 * 1)) := Real.one_lt_exp_iff.mpr (by norm_num)
    have hexp_pos : 0 < Real.exp (-(1 : ℝ) * 1 / (1 * 1 * 1 * (30 : ℝ) * (4 / 5 - 1 / 5 * 1))) :=
      Real.exp_pos _
    have hexp_lt : Real.exp ((1 : ℝ) * 1 / (1 * 1 * 1 * (30 : ℝ) * (4 / 5 - 1 / 5 * 1)) -
        1 * 1 / (1 * 1 * 1)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hquot_pos : 0 < (Real.exp ((1 : ℝ) * 1 / (1 * 1 * 1 * (30 : ℝ) * (4 / 5 - 1 / 5 * 1)) -
          1 * 1 / (1 * 1 * 1)) - 1) / (1 * 1 * 1 / (1 * 1 * 1 * (30 : ℝ) * (4 / 5 - 1 / 5 * 1)) -
        1) := div_pos_of_neg_of_neg (sub_neg.mpr hexp_lt) (by norm_num)
    linarith [mul_pos hexp_pos hquot_pos]
  let μX := ProbabilityTheory.expMeasure (30 : ℝ)⁻¹
  let μW := ProbabilityTheory.expMeasure ((1 : ℝ) * 1 * 1 / 1)⁻¹
  let _ : IsProbabilityMeasure μX := ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure μW := ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let P := μX.prod μW
  have hX : HasLaw Prod.fst μX P := measurePreserving_fst.hasLaw
  have hW : HasLaw Prod.snd μW P := measurePreserving_snd.hasLaw
  have hind : IndepFun Prod.fst Prod.snd P := (indepFun_iff_hasLaw_prodMk_prod hX hW).mpr HasLaw.id
  have hex_eq := prob_sinrD2_lt_eq_mrcOutageIntegralExact (P := P) (N := 30) (by decide)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5) zero_lt_one zero_lt_one
    (by norm_num : (1 / 5 : ℝ) * 1 < 4 / 5) zero_lt_one zero_lt_one zero_lt_one hX hW hind
  have hnonneg : 0 ≤ mrcOutageIntegralExact 30 1 1 1 (1 / 5) (4 / 5) 1 1 1 1 1 :=
    hex_eq ▸ measureReal_nonneg
  exact ⟨hneg, hnonneg, by linarith⟩

/-- Joint intended-domain non-vacuity on the four-factor product probability measure over
$\mathbb{R} \times \mathbb{R} \times \mathbb{R} \times \mathbb{R}$ for the concrete benchmark
RIS-SWIPT-NOMA parameters ($N = 30$, $m_{ss} = 7/2$, $m_{s1} = 2$, $P_{th} = 24/1000$, $a = 150$,
$b = 14/1000$, $\rho = 1/5$, $P_t = 1$, $\alpha_1 = 1/5$, $\alpha_2 = 4/5$, $R_1 = 3/2$,
$R_2 = 1/2$, $\beta_{ss} = \beta_{s1} = 1/1000$, $\beta_{s2} = 1/10000$, $\beta_{12} = 1/32$,
$\omega = 1/1000$, $\sigma^2 = 10^{-9}$), witnessing simultaneous satisfaction of all hypotheses
and conclusions of the harvested-power moment match and the Device 1 and Device 2 cooperative
outage theorems. -/
theorem joint_nonvacuity_outage_tableI :
    let kX1 := gammaShapeX1 30 (nakagamiMean (7 / 2) 1) (nakagamiMean 2 1)
    let θX1 := gammaScaleX1 (nakagamiMean (7 / 2) 1) (nakagamiMean 2 1)
    let k1 := k1Param kX1 θX1
    let θ1 := theta1Param kX1 θX1
    let ζ := zetaParam 150 1 (1 / 5) (1 / 1000) (1 / 1000) θ1
    let kPH := harvestedPowerShape k1 150 (14 / 1000) ζ
    let θPH := harvestedPowerScale (24 / 1000) k1 150 (14 / 1000) ζ
    let c := (1 : ℝ) * (1 / 5) * (1 / 1000) * (1 / 1000)
    let P : Measure (ℝ × ℝ × ℝ × ℝ) :=
      (ProbabilityTheory.gammaMeasure k1 θ1⁻¹).prod
        ((ProbabilityTheory.expMeasure ((1 / 1000 : ℝ) * kPH * θPH)⁻¹).prod
          ((ProbabilityTheory.expMeasure (30 : ℝ)⁻¹).prod
            (ProbabilityTheory.expMeasure (θPH * kPH * (1 / 32) / (1 / 1000000000))⁻¹)))
    IsProbabilityMeasure P ∧
      0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - 2 * ζ) ∧
      (1 / 5 : ℝ) * targetSinr (1 / 2) < 4 / 5 ∧
      (∫ x, x ∂ProbabilityTheory.gammaMeasure kPH θPH⁻¹ =
        ∫ x, surrogateHarvestedPower (24 / 1000) 150 (14 / 1000) c x
          ∂ProbabilityTheory.gammaMeasure k1 θ1⁻¹) ∧
      (ProbabilityTheory.variance id (ProbabilityTheory.gammaMeasure kPH θPH⁻¹) =
        ProbabilityTheory.variance (surrogateHarvestedPower (24 / 1000) 150 (14 / 1000) c)
          (ProbabilityTheory.gammaMeasure k1 θ1⁻¹)) ∧
      outageProbD1 P (fun ω ↦ (1 / 1000) * (1 / 1000) * ω.1) (fun ω ↦ ω.2.1)
          1 (1 / 5) (1 / 5) (4 / 5) (1 / 1000000000) (targetSinr (3 / 2)) (targetSinr (1 / 2)) =
        outageProbD1CoopFormula k1 θ1 (1 / 1000) (1 / 1000) (1 / 1000000000) (1 / 1000) kPH θPH
          (xi1 (targetSinr (3 / 2)) 1 (1 / 5) (1 / 5))
          (xi2 (targetSinr (1 / 2)) 1 (1 / 5) (1 / 5) (4 / 5)) ∧
      outageProbD2 P (fun ω ↦ (1 / 1000) * (1 / 1000) * ω.1) (fun ω ↦ ω.2.1)
          (fun ω ↦ (1 / 1000) * (1 / 10000) * ω.2.2.1)
          (fun ω ↦ (32 / 1000000000) * ω.2.2.2) (fun _ ↦ 1 / 32)
          1 (1 / 5) (1 / 5) (4 / 5) (1 / 1000000000) (targetSinr (1 / 2)) ≤
        mrcOutageIntegralApprox 30 1 (1 / 1000) (1 / 10000) (1 / 5) (4 / 5)
            (1 / 1000000000) (targetSinr (1 / 2)) (1 / 32) kPH θPH +
          chiParam k1 θ1 (1 / 1000) (1 / 1000) (1 / 1000000000) (1 / 1000) kPH θPH
              (xi2 (targetSinr (1 / 2)) 1 (1 / 5) (1 / 5) (4 / 5)) *
            (1 - mrcOutageIntegralApprox 30 1 (1 / 1000) (1 / 10000) (1 / 5) (4 / 5)
                (1 / 1000000000) (targetSinr (1 / 2)) (1 / 32) kPH θPH -
              Real.exp (-(1 / 1000000000 : ℝ) * targetSinr (1 / 2) /
                (1 * (1 / 1000) * (1 / 10000) * (30 : ℝ) *
                  (4 / 5 - (1 / 5) * targetSinr (1 / 2))))) := by
  intro kX1 θX1 k1 θ1 ζ kPH θPH c P
  have hkX1 : 0 < kX1 := gammaShapeX1_nakagamiMean_pos (by decide) (by norm_num) (by norm_num)
  have hθX1 : 0 < θX1 := gammaScaleX1_nakagamiMean_pos (by norm_num) (by norm_num)
  have hk1 : 0 < k1 := k1Param_pos hkX1 hθX1
  have hθ1 : 0 < θ1 := theta1Param_pos hkX1 hθX1
  have hζ : 0 < ζ :=
    zetaParam_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hθ1
  have h2ζ_lt : 2 * ζ < 1 := by
    have hG_half_ne : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    have hG4 : Real.Gamma (4 : ℝ) = 6 := by
      rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG2]; norm_num
    have hG52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
    have hG72 : Real.Gamma (7 / 2 : ℝ) = (15 / 8 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
      rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG52]; ring
    have hp : nakagamiMean (7 / 2) 1 ^ 2 * nakagamiMean 2 1 ^ 2 = 144 / 175 := by
      simp only [nakagamiMean_def]
      rw [show (7 / 2 : ℝ) + 1 / 2 = 4 by norm_num, show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num,
        hG4, hG72, hG52, hG2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num),
        Real.sq_sqrt (by norm_num)]
      field_simp; norm_num
    have hkX1_val : kX1 = 4320 / 31 := by simp only [kX1, gammaShapeX1_def, hp]; norm_num
    have hθX1_sq : θX1 ^ 2 = 961 / 25200 := by
      simp only [θX1, gammaScaleX1_def]; rw [div_pow, mul_pow, hp]; norm_num
    have hθ1_val : θ1 = 90241 / 4200 := by
      change theta1Param kX1 θX1 = 90241 / 4200
      rw [theta1Param_eq hkX1 hθX1, hθX1_sq, hkX1_val]; norm_num
    simp only [ζ, zetaParam_def, hθ1_val]; norm_num
  have hsmall : 0 < 1 + Real.exp (150 * (14 / 1000 : ℝ)) * (1 - 2 * ζ) := by
    have hsub : 0 < 1 - 2 * ζ := sub_pos.mpr h2ζ_lt; positivity
  have hkPH : 0 < kPH := harvestedPowerShape_pos hk1 hζ hsmall
  have hθPH : 0 < θPH := harvestedPowerScale_pos (by norm_num) hk1 hζ hsmall
  have hα : (1 / 5 : ℝ) * targetSinr (1 / 2) < 4 / 5 := by
    rw [targetSinr_def]
    linarith [show (2 : ℝ) ^ (1 / 2 : ℝ) < 2 ^ (1 : ℝ) from
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num), Real.rpow_one (2 : ℝ)]
  let μ1 := ProbabilityTheory.gammaMeasure k1 θ1⁻¹
  let μ2 := ProbabilityTheory.expMeasure ((1 / 1000 : ℝ) * kPH * θPH)⁻¹
  let μ3 := ProbabilityTheory.expMeasure (30 : ℝ)⁻¹
  let μ4 := ProbabilityTheory.expMeasure (θPH * kPH * (1 / 32) / (1 / 1000000000))⁻¹
  let _ : IsProbabilityMeasure μ1 :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk1 (inv_pos.mpr hθ1)
  let _ : IsProbabilityMeasure μ2 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure μ3 := ProbabilityTheory.isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure μ4 :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity)
  let _ : IsProbabilityMeasure P := inferInstance
  let X1Sq : ℝ × ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.1
  let isi : ℝ × ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1
  let X2Sq : ℝ × ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2.1
  let ph : ℝ × ℝ × ℝ × ℝ → ℝ := fun ω ↦ (32 / 1000000000) * ω.2.2.2
  let h12Sq : ℝ × ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1 / 32
  have hLaw1 : HasLaw X1Sq μ1 P := measurePreserving_fst.hasLaw
  have hmp_234 : MeasurePreserving Prod.snd P (μ2.prod (μ3.prod μ4)) := measurePreserving_snd
  have hLaw2 : HasLaw isi μ2 P := (measurePreserving_fst.comp hmp_234).hasLaw
  have hmp_34 : MeasurePreserving (fun ω : ℝ × ℝ × ℝ × ℝ ↦ ω.2.2) P (μ3.prod μ4) :=
    measurePreserving_snd.comp hmp_234
  have hLaw3 : HasLaw X2Sq μ3 P := (measurePreserving_fst.comp hmp_34).hasLaw
  have hW_pt : ∀ ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000) = ω.2.2.2 := fun ω ↦ by
    simp only [snrD2D1_def, ph, h12Sq]; ring
  have hLaw4 : HasLaw (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000)) μ4 P := by
    rw [funext hW_pt]; exact (measurePreserving_snd.comp hmp_34).hasLaw
  have hLaw12_pair : HasLaw (fun ω ↦ (X1Sq ω, isi ω)) (μ1.prod μ2) P := by
    refine ⟨by fun_prop, Measure.ext_prod fun {s t} hs ht ↦ ?_⟩
    rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
    have hpre : (fun ω ↦ (X1Sq ω, isi ω)) ⁻¹' (s ×ˢ t) = s ×ˢ (t ×ˢ univ) := by
      ext ω; simp [X1Sq, isi]
    rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod]
  have hind1 : IndepFun X1Sq isi P := (indepFun_iff_hasLaw_prodMk_prod hLaw1 hLaw2).mpr hLaw12_pair
  have hLaw34_pair :
      HasLaw (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000))) (μ3.prod μ4) P := by
    have heq : (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000))) = fun ω ↦ ω.2.2 := by
      funext ω; exact Prod.ext rfl (hW_pt ω)
    rw [heq]; exact hmp_34.hasLaw
  have hind2 : IndepFun X2Sq (fun ω ↦ snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hLaw3 hLaw4).mpr hLaw34_pair
  have hmeas_all : Measurable (fun ω ↦
      ((X1Sq ω, isi ω), (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000)))) := by
    simp only [snrD2D1_def, X1Sq, isi, X2Sq, ph, h12Sq]; fun_prop
  have hLaw_all :
      HasLaw (fun ω ↦ ((X1Sq ω, isi ω), (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000))))
        ((μ1.prod μ2).prod (μ3.prod μ4)) P := by
    refine ⟨hmeas_all.aemeasurable, Measure.ext_prod₃' fun {s t u} hs ht hu ↦ ?_⟩
    rw [Measure.map_apply hmeas_all ((hs.prod ht).prod hu)]
    have hpre : (fun ω ↦ ((X1Sq ω, isi ω), (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000)))) ⁻¹'
        ((s ×ˢ t) ×ˢ u) = s ×ˢ (t ×ˢ u) := by
      ext ⟨a1, a2, a3, a4⟩; rw [mem_preimage, hW_pt]; simp [X1Sq, isi, X2Sq, and_assoc]
    rw [hpre]
    change (μ1.prod (μ2.prod (μ3.prod μ4))) (s ×ˢ (t ×ˢ u)) =
      ((μ1.prod μ2).prod (μ3.prod μ4)) ((s ×ˢ t) ×ˢ u)
    rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, mul_assoc]
  have hind12 : IndepFun (fun ω ↦ (X1Sq ω, isi ω))
      (fun ω ↦ (X2Sq ω, snrD2D1 (ph ω) (h12Sq ω) (1 / 1000000000))) P :=
    (indepFun_iff_hasLaw_prodMk_prod hLaw12_pair hLaw34_pair).mpr hLaw_all
  have hmoment := lemma_harvestedPower_moment_match (Pth := 24 / 1000) (k1 := k1) (θ1 := θ1)
    (a := 150) (b := 14 / 1000) (Pt := 1) (ρ := 1 / 5) (βss := 1 / 1000) (βs1 := 1 / 1000)
    (by norm_num) hk1 hθ1 hζ hsmall
  refine ⟨inferInstance, hsmall, hα, hmoment.2.1, hmoment.2.2, ?_, ?_⟩
  · exact outageProbD1_cooperative_system (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα hsmall (3 / 2) hLaw1 hLaw2 hind1
  · exact outageProbD2_cooperative_system_le (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hα hsmall hLaw1 hLaw2 hind1 hLaw3 hLaw4 hind2 hind12

end Papers.arxiv_2204_01900
