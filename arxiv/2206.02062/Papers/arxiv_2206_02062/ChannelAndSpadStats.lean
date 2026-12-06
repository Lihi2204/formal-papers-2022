module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenjie Huang, Yichen Li, Cheng Chen,
   Mohammad Dehghani Soltani, Robert Henderson, Majid Safari, Harald Haas, "Performance Analysis
   of SPAD-Based Optical Wireless Communication with OFDM", arXiv:2206.02062 (v1),
   https://arxiv.org/abs/2206.02062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02062.OpticalClippingAndPower
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# OWC Channel Models, PQ-SPAD Statistics, and Table I Benchmarks (`arXiv:2206.02062v1`)

Formalization of Section 2 (Subsections 2.2–2.3, Eqs. (7)–(17)) and Section 4 (Table I benchmark
configurations) of *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*
(`arXiv:2206.02062v1`) under standard Lean axioms, recalling `PaperLib`'s
`ProbabilityTheory.gammaGammaPDF` and `ProbabilityTheory.gammaGammaMeasure`.

## Source correspondence

`SPAD_OFDM.tex` (Section 2, lines 85–147, Eqs. (7)–(17);
Section 4, Table I, lines 408–443).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2206_02062

/-! ### 1. SPAD Incident Photon Rate and OWC Channel Loss Models -/

section ChannelAndReceiver

/-- Equivalence between the expanded SPAD incident photon rate and its affine parameterization via
`signalCoeffCs` and `noiseCoeffCn` (Eqs. (7)–(9)). -/
public theorem incidentPhotonRateFull_eq {pde ζ p ϑDCR ϑB φAP φCT Eph : ℝ} (hEph : Eph ≠ 0) :
    incidentPhotonRateFull pde ζ p ϑDCR ϑB φAP φCT Eph =
      incidentPhotonRate (signalCoeffCs pde ζ φAP φCT Eph) (noiseCoeffCn ϑDCR ϑB φAP φCT) p := by
  rw [incidentPhotonRateFull_def, incidentPhotonRate_def, signalCoeffCs_def, noiseCoeffCn_def]
  field_simp [hEph]; ring

/-- Nonnegativity of the SPAD incident photon rate for a well-posed `SpadReceiver` under
nonnegative channel loss $\zeta \ge 0$ and nonnegative optical power $p \ge 0$. -/
public theorem SpadReceiver.wellPosed_incidentPhotonRate_nonneg {rx : SpadReceiver}
    (hrx : rx.IsWellPosed) {ζ p : ℝ} (hζ : 0 ≤ ζ) (hp : 0 ≤ p) :
    0 ≤ incidentPhotonRate (signalCoeffCs rx.pde ζ rx.afterpulsingProb rx.crosstalkProb
      rx.photonEnergy) (noiseCoeffCn rx.dcr rx.bgPhotonRate rx.afterpulsingProb
      rx.crosstalkProb) p := by
  rw [SpadReceiver.isWellPosed_def] at hrx
  rcases hrx with ⟨hpde0, _, hEph, hbg0, hbgRate, hdcr, hap0, _, hct0, _, _, _, _, _⟩
  rw [incidentPhotonRate_def, signalCoeffCs_def, noiseCoeffCn_def, hbgRate]
  positivity

/-- FSO Gaussian-beam diffraction geometric loss $h_g = \mathrm{erf}\!\left(\frac{\sqrt{\pi}\omega}
{2\sqrt{2}\theta L}\right)^2$ (Eq. (10)). -/
@[nolint defsWithUnderscore]
public def fsoGeometricLoss (ω θ L : ℝ) : ℝ :=
  (TauCeti.Real.erf (Real.sqrt Real.pi * ω / (2 * Real.sqrt 2 * θ * L))) ^ 2

/-- Definitional formula for `fsoGeometricLoss`. -/
public theorem fsoGeometricLoss_def (ω θ L : ℝ) :
    fsoGeometricLoss ω θ L =
      (TauCeti.Real.erf (Real.sqrt Real.pi * ω / (2 * Real.sqrt 2 * θ * L))) ^ 2 := by rfl

/-- Nonnegativity of the FSO geometric loss factor. -/
public theorem fsoGeometricLoss_nonneg (ω θ L : ℝ) : 0 ≤ fsoGeometricLoss ω θ L := sq_nonneg _

/-- The FSO geometric loss factor is strictly bounded by `1`. -/
public theorem fsoGeometricLoss_lt_one (ω θ L : ℝ) : fsoGeometricLoss ω θ L < 1 := by
  rw [fsoGeometricLoss_def, ← sq_abs]
  have habs := TauCeti.Real.abs_erf_lt_one (Real.sqrt Real.pi * ω / (2 * Real.sqrt 2 * θ * L))
  nlinarith [abs_nonneg (TauCeti.Real.erf (Real.sqrt Real.pi * ω / (2 * Real.sqrt 2 * θ * L)))]

/-- Total FSO channel loss $\zeta_{\mathrm{FSO}} = h_f h_g$ combining atmospheric turbulence fading
$h_f$ and geometric diffraction loss $h_g$ (Eq. (10)). -/
@[nolint defsWithUnderscore]
public def fsoChannelLoss (hf ω θ L : ℝ) : ℝ := hf * fsoGeometricLoss ω θ L

/-- Definitional formula for `fsoChannelLoss`. -/
public theorem fsoChannelLoss_def (hf ω θ L : ℝ) :
    fsoChannelLoss hf ω θ L = hf * fsoGeometricLoss ω θ L := by rfl

/-- Nonnegativity of `gammaGammaPDF` on $(0, \infty)$ for $\varrho, \beta > 0$ (1-to-1 recall). -/
public theorem gammaGammaPDF_nonneg {ρ β x : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hx : 0 < x) :
    0 ≤ gammaGammaPDF ρ β x :=
  ProbabilityTheory.gammaGammaPDF_nonneg hρ hβ hx

/-- Normalization of the Gamma–Gamma turbulence density:
$\int_0^\infty \mathcal{F}_{h_f}(x)\,\mathrm{d}x = 1$ (Eq. (11), 1-to-1 recall). -/
public theorem integral_Ioi_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), gammaGammaPDF ρ β x = 1 :=
  ProbabilityTheory.integral_Ioi_gammaGammaPDF hρ hβ

/-- Unit mean of the Gamma–Gamma turbulence fading variable:
$\int_0^\infty x\,\mathcal{F}_{h_f}(x)\,\mathrm{d}x = 1$ (Eq. (11), 1-to-1 recall). -/
public theorem integral_Ioi_id_mul_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x * gammaGammaPDF ρ β x = 1 :=
  ProbabilityTheory.integral_Ioi_id_mul_gammaGammaPDF hρ hβ

/-- Second raw moment of the Gamma–Gamma turbulence fading variable:
$\int_0^\infty x^2\,\mathcal{F}_{h_f}(x)\,\mathrm{d}x = (1 + 1/\varrho)(1 + 1/\beta)$
(1-to-1 recall). -/
public theorem integral_Ioi_sq_mul_gammaGammaPDF {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * gammaGammaPDF ρ β x = (1 + 1 / ρ) * (1 + 1 / β) :=
  ProbabilityTheory.integral_Ioi_sq_mul_gammaGammaPDF hρ hβ

/-- Expected FSO channel loss $\mathbb{E}[\zeta_{\mathrm{FSO}}] = h_g$ under Gamma–Gamma
turbulence fading with unit-mean density $\mathcal{F}_{h_f}$ (Eqs. (10)–(11)). -/
public theorem integral_Ioi_fsoChannelLoss_mul_gammaGammaPDF
    {ρ β ω θ L : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), fsoChannelLoss x ω θ L * gammaGammaPDF ρ β x =
      fsoGeometricLoss ω θ L := by
  have hfun : (fun x : ℝ ↦ fsoChannelLoss x ω θ L * gammaGammaPDF ρ β x) =
      fun x : ℝ ↦ fsoGeometricLoss ω θ L * (x * gammaGammaPDF ρ β x) := by
    ext x; rw [fsoChannelLoss_def]; ring
  rw [hfun, integral_const_mul, integral_Ioi_id_mul_gammaGammaPDF hρ hβ, mul_one]

/-- Optical wavenumber $k_{\mathrm{w}} = 2\pi / \lambda_{\mathrm{op}}$ (Eq. (12)). -/
@[nolint defsWithUnderscore]
public def fsoWavenumber (lamOp : ℝ) : ℝ := 2 * Real.pi / lamOp

/-- Definitional formula for `fsoWavenumber`. -/
public theorem fsoWavenumber_def (lamOp : ℝ) : fsoWavenumber lamOp = 2 * Real.pi / lamOp := by rfl

/-- Spherical-wave Rytov variance $\chi^2 = 0.5 C_n^2 k_{\mathrm{w}}^{7/6} L^{11/6}$
(Eq. (12)). -/
@[nolint defsWithUnderscore]
public def fsoRytovVariance (Cn2 kw L : ℝ) : ℝ :=
  (0.5 : ℝ) * Cn2 * kw ^ ((7 : ℝ) / 6) * L ^ ((11 : ℝ) / 6)

/-- Definitional formula for `fsoRytovVariance`. -/
public theorem fsoRytovVariance_def (Cn2 kw L : ℝ) :
    fsoRytovVariance Cn2 kw L = (0.5 : ℝ) * Cn2 * kw ^ ((7 : ℝ) / 6) * L ^ ((11 : ℝ) / 6) := by rfl

/-- Normalized receiver aperture parameter $\xi^2 = k_{\mathrm{w}} \omega^2 / (4 L)$
(Eq. (12)). -/
@[nolint defsWithUnderscore]
public def fsoApertureParam (kw ω L : ℝ) : ℝ := kw * ω ^ 2 / (4 * L)

/-- Definitional formula for `fsoApertureParam`. -/
public theorem fsoApertureParam_def (kw ω L : ℝ) :
    fsoApertureParam kw ω L = kw * ω ^ 2 / (4 * L) := by rfl

/-- Large-scale turbulence parameter $\varrho$ of the aperture-averaged Gamma–Gamma model
(Eq. (12)). -/
@[nolint defsWithUnderscore]
public def fsoAlpha (chiSq xiSq : ℝ) : ℝ :=
  (Real.exp ((0.49 : ℝ) * chiSq /
    (1 + (0.18 : ℝ) * xiSq + (0.56 : ℝ) * chiSq ^ ((6 : ℝ) / 5)) ^ ((7 : ℝ) / 6)) - 1)⁻¹

/-- Definitional formula for `fsoAlpha`. -/
public theorem fsoAlpha_def (chiSq xiSq : ℝ) :
    fsoAlpha chiSq xiSq = (Real.exp ((0.49 : ℝ) * chiSq /
      (1 + (0.18 : ℝ) * xiSq + (0.56 : ℝ) * chiSq ^ ((6 : ℝ) / 5)) ^ ((7 : ℝ) / 6)) - 1)⁻¹ := by rfl

/-- Positivity of `fsoAlpha` for positive Rytov variance $\chi^2 > 0$ and nonnegative aperture
parameter $\xi^2 \ge 0$. -/
public theorem fsoAlpha_pos {chiSq xiSq : ℝ} (hchi : 0 < chiSq) (hxi : 0 ≤ xiSq) :
    0 < fsoAlpha chiSq xiSq := by
  rw [fsoAlpha_def]; exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

/-- Small-scale turbulence parameter $\beta$ of the aperture-averaged Gamma–Gamma model
(Eq. (12)). -/
@[nolint defsWithUnderscore]
public def fsoBeta (chiSq xiSq : ℝ) : ℝ :=
  (Real.exp ((0.51 : ℝ) * chiSq * (1 + (0.69 : ℝ) * chiSq ^ ((6 : ℝ) / 5)) ^ (-(5 : ℝ) / 6) /
    (1 + (0.9 : ℝ) * xiSq + (0.62 : ℝ) * xiSq * chiSq ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6)) - 1)⁻¹

/-- Definitional formula for `fsoBeta`. -/
public theorem fsoBeta_def (chiSq xiSq : ℝ) :
    fsoBeta chiSq xiSq = (Real.exp ((0.51 : ℝ) * chiSq *
      (1 + (0.69 : ℝ) * chiSq ^ ((6 : ℝ) / 5)) ^ (-(5 : ℝ) / 6) /
      (1 + (0.9 : ℝ) * xiSq + (0.62 : ℝ) * xiSq * chiSq ^ ((6 : ℝ) / 5)) ^ ((5 : ℝ) / 6)) - 1)⁻¹ :=
  by rfl

/-- Positivity of `fsoBeta` for positive Rytov variance $\chi^2 > 0$ and nonnegative aperture
parameter $\xi^2 \ge 0$. -/
public theorem fsoBeta_pos {chiSq xiSq : ℝ} (hchi : 0 < chiSq) (hxi : 0 ≤ xiSq) :
    0 < fsoBeta chiSq xiSq := by
  rw [fsoBeta_def]; exact inv_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

/-- Well-posedness of the aperture-averaged Gamma–Gamma turbulence probability measure
`gammaGammaMeasure (fsoAlpha chiSq xiSq) (fsoBeta chiSq xiSq)` for $\chi^2 > 0$ and
$\xi^2 \ge 0$. -/
public theorem isProbabilityMeasure_gammaGammaMeasure_fso {chiSq xiSq : ℝ}
    (hchi : 0 < chiSq) (hxi : 0 ≤ xiSq) :
    IsProbabilityMeasure (gammaGammaMeasure (fsoAlpha chiSq xiSq) (fsoBeta chiSq xiSq)) :=
  ProbabilityTheory.isProbabilityMeasure_gammaGammaMeasure
    (fsoAlpha_pos hchi hxi) (fsoBeta_pos hchi hxi)

/-- Line-of-sight VLC optical channel loss $\zeta_{\mathrm{VLC}} = \frac{A_{\mathrm{d}}}{L^2}
R_o(\upsilon_{\mathrm{t}}) G(\upsilon_{\mathrm{r}}) \cos(\upsilon_{\mathrm{r}})$ (Eq. (13)). -/
@[nolint defsWithUnderscore]
public def vlcChannelLoss (Ad L Ro vr Gvr : ℝ) : ℝ :=
  Ad / L ^ 2 * Ro * Gvr * Real.cos vr

/-- Definitional formula for `vlcChannelLoss`. -/
public theorem vlcChannelLoss_def (Ad L Ro vr Gvr : ℝ) :
    vlcChannelLoss Ad L Ro vr Gvr = Ad / L ^ 2 * Ro * Gvr * Real.cos vr := by rfl

/-- Nonnegativity of `vlcChannelLoss` for nonnegative physical parameters within a hemisphere field
of view $|\upsilon_{\mathrm{r}}| \le \pi / 2$. -/
public theorem vlcChannelLoss_nonneg {Ad L Ro vr Gvr : ℝ} (hAd : 0 ≤ Ad) (hRo : 0 ≤ Ro)
    (hG : 0 ≤ Gvr) (hvr : vr ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    0 ≤ vlcChannelLoss Ad L Ro vr Gvr := by
  rw [vlcChannelLoss_def]
  have hcos : 0 ≤ Real.cos vr := Real.cos_nonneg_of_mem_Icc hvr
  positivity

end ChannelAndReceiver

/-! ### 2. Passive-Quenching SPAD Mean, Peak Count, Variance, and Sub-Poisson Property -/

section PqSpad

/-- The array mean detected photon count equals $N_{\mathrm{a}}$ times the single-pixel mean
(Eqs. (14)–(15)). -/
public theorem pqArraySpadMean_eq_mul_single (lam Ts τd : ℝ) {Na : ℕ} (hNa : Na ≠ 0) :
    pqArraySpadMean lam Ts τd Na = (Na : ℝ) * pqSingleSpadMean lam Ts τd Na := by
  rw [pqArraySpadMean_def, pqSingleSpadMean_def]; field_simp [Nat.cast_ne_zero.mpr hNa]

/-- The array photon-count variance equals $N_{\mathrm{a}}$ times the single-pixel variance
(Eqs. (16)–(17)). -/
public theorem pqArraySpadVar_eq_mul_single (lam : ℝ) {Ts : ℝ} (hTs : Ts ≠ 0) (τd : ℝ)
    {Na : ℕ} (hNa : Na ≠ 0) :
    pqArraySpadVar lam Ts τd Na = (Na : ℝ) * pqSingleSpadVar lam Ts τd Na := by
  have hexp : Real.exp (-(2 * lam * τd / Na)) = (Real.exp (-(lam * τd / Na))) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [pqArraySpadVar_def, pqSingleSpadVar_def, pqSingleSpadMean_def, hexp]
  field_simp [Nat.cast_ne_zero.mpr hNa, hTs]; ring

private lemma mul_exp_neg_le_exp_neg_one (u : ℝ) : u * Real.exp (-u) ≤ Real.exp (-1) := by
  have h : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

private lemma mul_exp_neg_lt_exp_neg_one {u : ℝ} (hu : u ≠ 1) :
    u * Real.exp (-u) < Real.exp (-1) := by
  have h : u < Real.exp (u - 1) := by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr hu)]
  exact (mul_lt_mul_of_pos_right h (Real.exp_pos _)).trans_eq
    (by rw [← Real.exp_add]; congr 1; ring)

/-- Evaluation of `pqArraySpadMean` at the saturation incident photon rate
$\lambda_{\mathrm{a}} = N_{\mathrm{a}} / \tau_{\mathrm{d}}$. -/
public theorem pqArraySpadMean_peak_value (Ts : ℝ) {τd : ℝ} (hτ : τd ≠ 0)
    {Na : ℕ} (hNa : Na ≠ 0) :
    pqArraySpadMean ((Na : ℝ) / τd) Ts τd Na = (Na : ℝ) * Ts / (Real.exp 1 * τd) := by
  rw [pqArraySpadMean_def, show -(((Na : ℝ) / τd) * τd / Na) = -1 by
    field_simp [hτ, Nat.cast_ne_zero.mpr hNa], Real.exp_neg]
  ring

/-- Global saturation upper bound: the PQ-SPAD array mean count never exceeds
$N_{\mathrm{a}} T_{\mathrm{s}} / (e \tau_{\mathrm{d}})$. -/
public theorem pqArraySpadMean_le_peak (lam : ℝ) {Ts τd : ℝ} (hTs : 0 < Ts) (hτ : 0 < τd)
    {Na : ℕ} (hNa : 0 < Na) :
    pqArraySpadMean lam Ts τd Na ≤ (Na : ℝ) * Ts / (Real.exp 1 * τd) := by
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hmul := mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one (lam * τd / Na))
    (by positivity : 0 ≤ (Na : ℝ) * Ts / τd)
  rw [show (Na : ℝ) * Ts / τd * (lam * τd / Na * Real.exp (-(lam * τd / Na))) =
      pqArraySpadMean lam Ts τd Na by rw [pqArraySpadMean_def]; field_simp [hτ.ne', hNaR.ne'],
    show (Na : ℝ) * Ts / τd * Real.exp (-1) = (Na : ℝ) * Ts / (Real.exp 1 * τd) by
      rw [Real.exp_neg]; ring] at hmul
  exact hmul

/-- Strict saturation inequality: the PQ-SPAD array mean count is strictly below the peak whenever
$\lambda_{\mathrm{a}} \neq N_{\mathrm{a}} / \tau_{\mathrm{d}}$. -/
public theorem pqArraySpadMean_lt_peak {lam Ts τd : ℝ} (hTs : 0 < Ts) (hτ : 0 < τd)
    {Na : ℕ} (hNa : 0 < Na) (hne : lam ≠ (Na : ℝ) / τd) :
    pqArraySpadMean lam Ts τd Na < (Na : ℝ) * Ts / (Real.exp 1 * τd) := by
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hu : lam * τd / Na ≠ 1 := fun h ↦
    hne ((eq_div_iff hτ.ne').mpr ((div_eq_iff hNaR.ne').mp h |>.trans (one_mul _)))
  have hmul := mul_lt_mul_of_pos_left (mul_exp_neg_lt_exp_neg_one hu)
    (by positivity : 0 < (Na : ℝ) * Ts / τd)
  rw [show (Na : ℝ) * Ts / τd * (lam * τd / Na * Real.exp (-(lam * τd / Na))) =
      pqArraySpadMean lam Ts τd Na by rw [pqArraySpadMean_def]; field_simp [hτ.ne', hNaR.ne'],
    show (Na : ℝ) * Ts / τd * Real.exp (-1) = (Na : ℝ) * Ts / (Real.exp 1 * τd) by
      rw [Real.exp_neg]; ring] at hmul
  exact hmul

private lemma hasDerivAt_pqArraySpadMean (lam Ts τd : ℝ) (Na : ℕ) :
    HasDerivAt (fun x ↦ pqArraySpadMean x Ts τd Na)
      (Ts * (1 - lam * τd / Na) * Real.exp (-(lam * τd / Na))) lam := by
  have hfun : (fun x ↦ pqArraySpadMean x Ts τd Na) =
      fun x ↦ (x * Ts) * Real.exp (-(x * τd / Na)) := by
    ext x; rw [pqArraySpadMean_def]
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ ↦ x * Ts) Ts lam := by
    simpa using (hasDerivAt_id lam).mul_const Ts
  have hexp : HasDerivAt (fun x : ℝ ↦ -(x * τd / Na)) (-(τd / Na)) lam :=
    (((hasDerivAt_id lam).mul_const τd).congr_deriv (by ring) |>.div_const (Na : ℝ)).neg
  exact (hlin.mul hexp.exp).congr_deriv (by ring)

/-- The PQ-SPAD array mean count is strictly increasing on the unsaturated regime
$[0, N_{\mathrm{a}} / \tau_{\mathrm{d}}]$. -/
public theorem pqArraySpadMean_strictMonoOn_low {Ts τd : ℝ} (hTs : 0 < Ts) (hτ : 0 < τd)
    {Na : ℕ} (hNa : 0 < Na) :
    StrictMonoOn (fun lam ↦ pqArraySpadMean lam Ts τd Na)
      (Set.Ici 0 ∩ Set.Iic ((Na : ℝ) / τd)) := by
  rw [Set.Ici_inter_Iic]
  have hcont : Continuous (fun lam ↦ pqArraySpadMean lam Ts τd Na) := by
    rw [show (fun lam ↦ pqArraySpadMean lam Ts τd Na) =
        fun lam ↦ lam * Ts * Real.exp (-(lam * τd / Na)) by
      ext lam; rw [pqArraySpadMean_def]]; fun_prop
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 ((Na : ℝ) / τd)) hcont.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, Set.mem_Ioo] at hx; rw [(hasDerivAt_pqArraySpadMean x Ts τd Na).deriv]
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have hpos : 0 < 1 - x * τd / Na := sub_pos.mpr ((div_lt_one hNaR).mpr ((lt_div_iff₀ hτ).mp hx.2))
  positivity

/-- The PQ-SPAD array mean count is strictly decreasing on the paralyzed saturation regime
$[N_{\mathrm{a}} / \tau_{\mathrm{d}}, \infty)$. -/
public theorem pqArraySpadMean_strictAntiOn_high {Ts τd : ℝ} (hTs : 0 < Ts) (hτ : 0 < τd)
    {Na : ℕ} (hNa : 0 < Na) :
    StrictAntiOn (fun lam ↦ pqArraySpadMean lam Ts τd Na) (Set.Ici ((Na : ℝ) / τd)) := by
  have hcont : Continuous (fun lam ↦ pqArraySpadMean lam Ts τd Na) := by
    rw [show (fun lam ↦ pqArraySpadMean lam Ts τd Na) =
        fun lam ↦ lam * Ts * Real.exp (-(lam * τd / Na)) by
      ext lam; rw [pqArraySpadMean_def]]; fun_prop
  have hmono : StrictMonoOn (fun lam ↦ -pqArraySpadMean lam Ts τd Na)
      (Set.Ici ((Na : ℝ) / τd)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici ((Na : ℝ) / τd)) hcont.neg.continuousOn
      fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [((hasDerivAt_pqArraySpadMean x Ts τd Na).fun_neg).deriv]
    have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
    have hneg : 1 - x * τd / Na < 0 := sub_neg.mpr ((one_lt_div hNaR).mpr ((div_lt_iff₀ hτ).mp hx))
    have hexp : 0 < Real.exp (-(x * τd / Na)) := Real.exp_pos _
    nlinarith [mul_neg_of_pos_of_neg hTs hneg]
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hmono hx hy hxy)

/-- In the absence of dead time ($\tau_{\mathrm{d}} = 0$), the PQ-SPAD array mean simplifies to the
linear Poisson count $\lambda_{\mathrm{a}} T_{\mathrm{s}}$. -/
@[simp]
public theorem pqArraySpadMean_ideal (lam Ts : ℝ) (Na : ℕ) :
    pqArraySpadMean lam Ts 0 Na = lam * Ts := by
  rw [pqArraySpadMean_def]; simp

/-- In the absence of dead time ($\tau_{\mathrm{d}} = 0$), the PQ-SPAD array variance simplifies to
the linear Poisson count $\lambda_{\mathrm{a}} T_{\mathrm{s}}$. -/
@[simp]
public theorem pqArraySpadVar_ideal (lam Ts : ℝ) (Na : ℕ) :
    pqArraySpadVar lam Ts 0 Na = lam * Ts := by
  rw [pqArraySpadVar_def]; simp

/-- At zero dead time ($\tau_{\mathrm{d}} = 0$), the PQ-SPAD array recovers the Poisson equality
between photon-count variance and mean. -/
public theorem pqArraySpadMean_eq_var_ideal (lam Ts : ℝ) (Na : ℕ) :
    pqArraySpadVar lam Ts 0 Na = pqArraySpadMean lam Ts 0 Na := by
  rw [pqArraySpadVar_ideal, pqArraySpadMean_ideal]

/-- Nonnegativity of the PQ-SPAD array photon-count variance in the operating regime
$0 \le \tau_{\mathrm{d}} \le T_{\mathrm{s}}$. -/
public theorem pqArraySpadVar_nonneg {lam Ts τd : ℝ} (hlam : 0 ≤ lam) (hτ0 : 0 ≤ τd)
    (hτTs : τd ≤ Ts) (hTs : 0 < Ts) {Na : ℕ} (hNa : 0 < Na) :
    0 ≤ pqArraySpadVar lam Ts τd Na := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [pqArraySpadVar_def]; simp
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  let u : ℝ := lam * τd / Na
  have hu_nn : 0 ≤ u := by positivity
  have h2_div_e : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have hτ_div_nonneg : 0 ≤ τd / Ts := div_nonneg hτ0 hTs.le
  have hτ_div_le : τd / Ts ≤ 1 := (div_le_one hTs).mpr hτTs
  have hfactor : u * Real.exp (-u) * (2 - τd / Ts) ≤ 2 * Real.exp (-1) :=
    (mul_le_mul (mul_exp_neg_le_exp_neg_one u) (show 2 - τd / Ts ≤ 2 by linarith)
      (by linarith) (Real.exp_pos (-1)).le).trans_eq (by ring)
  have hbracket : 0 ≤ 1 - u * Real.exp (-u) * (2 - τd / Ts) := by linarith
  have hexp2 : Real.exp (-(2 * lam * τd / Na)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp [u]; ring
  rw [show pqArraySpadVar lam Ts τd Na =
      lam * Ts * Real.exp (-u) * (1 - u * Real.exp (-u) * (2 - τd / Ts)) by
    rw [pqArraySpadVar_def, hexp2]; dsimp [u]; ring]
  positivity

/-- Strict positivity of the PQ-SPAD array photon-count variance for positive photon rate
$\lambda_{\mathrm{a}} > 0$ in the operating regime $0 \le \tau_{\mathrm{d}} \le T_{\mathrm{s}}$. -/
public theorem pqArraySpadVar_pos {lam Ts τd : ℝ} (hlam : 0 < lam) (hτ0 : 0 ≤ τd)
    (hτTs : τd ≤ Ts) (hTs : 0 < Ts) {Na : ℕ} (hNa : 0 < Na) :
    0 < pqArraySpadVar lam Ts τd Na := by
  let u := lam * τd / Na
  have hu_nn : 0 ≤ u := by positivity
  have hu_le : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have hmul_le : u * Real.exp (-u) ≤ Real.exp (-1) :=
    (mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  have h2_div_e : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have h2_le : 2 - τd / Ts ≤ 2 := by linarith [div_nonneg hτ0 hTs.le]
  have h2_nn : 0 ≤ 2 - τd / Ts := by linarith [(div_le_one hTs).mpr hτTs]
  have hfactor : u * Real.exp (-u) * (2 - τd / Ts) ≤ 2 * Real.exp (-1) :=
    (mul_le_mul hmul_le h2_le h2_nn (Real.exp_pos (-1)).le).trans_eq (by ring)
  have hbracket : 0 < 1 - u * Real.exp (-u) * (2 - τd / Ts) := by linarith
  have hexp2 : Real.exp (-(2 * lam * τd / Na)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp [u]; ring
  rw [show pqArraySpadVar lam Ts τd Na =
      lam * Ts * Real.exp (-u) * (1 - u * Real.exp (-u) * (2 - τd / Ts)) by
    rw [pqArraySpadVar_def, hexp2]; dsimp [u]; ring]
  positivity

/-- Strict sub-Poisson property of the PQ-SPAD array: for $\lambda_{\mathrm{a}} > 0$ and
$0 < \tau_{\mathrm{d}} \le T_{\mathrm{s}}$, the detected photon-count variance is strictly
smaller than the mean. -/
public theorem pqArraySpadVar_lt_mean {lam Ts τd : ℝ} (hlam : 0 < lam) (hτ0 : 0 < τd)
    (hτTs : τd ≤ Ts) {Na : ℕ} (hNa : 0 < Na) :
    pqArraySpadVar lam Ts τd Na < pqArraySpadMean lam Ts τd Na := by
  have hTs : 0 < Ts := hτ0.trans_le hτTs
  have hNaR : (0 : ℝ) < Na := Nat.cast_pos.mpr hNa
  have h2_pos : 0 < 2 - τd / Ts := by linarith [(div_le_one hTs).mpr hτTs]
  have hpos : 0 < pqArraySpadMean lam Ts τd Na - pqArraySpadVar lam Ts τd Na := by
    rw [pqArraySpadMean_def, pqArraySpadVar_def]
    have hdiff : lam * Ts * Real.exp (-(lam * τd / Na)) -
        (lam * Ts * Real.exp (-(lam * τd / Na)) -
          lam ^ 2 * Ts * τd / Na * Real.exp (-(2 * lam * τd / Na)) * (2 - τd / Ts)) =
        lam ^ 2 * Ts * τd / Na * Real.exp (-(2 * lam * τd / Na)) * (2 - τd / Ts) := by ring
    rw [hdiff]; positivity
  linarith

end PqSpad

/-! ### 3. Table I Benchmark Transmitter and Receiver Configurations -/

section Benchmarks

/-- Benchmark DCO-OFDM optical transmitter configuration with symmetric clipping at $\pm 3$,
peak optical power $10\,\mathrm{mW}$, and $1024$ subcarriers (Table I). -/
@[nolint defsWithUnderscore]
public def benchmarkTransmitter : DcoOfdmTransmitter where
  pMin := 0
  pMax := 0.01
  κb := -3
  κt := 3
  fftSize := 1024

/-- Definitional expansion of `benchmarkTransmitter`. -/
public theorem benchmarkTransmitter_def : benchmarkTransmitter = ⟨0, 0.01, -3, 3, 1024⟩ := by rfl

/-- `benchmarkTransmitter` satisfies all physical well-posedness requirements. -/
public theorem benchmarkTransmitter_isWellPosed : benchmarkTransmitter.IsWellPosed := by
  rw [DcoOfdmTransmitter.isWellPosed_def, benchmarkTransmitter_def]
  dsimp only
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ⟨512, rfl⟩⟩

/-- Average transmit optical power of `benchmarkTransmitter` equals $5\,\mathrm{mW}$. -/
public theorem benchmarkTransmitter_avgTxOpticalPower :
    avgTxOpticalPower benchmarkTransmitter.pMin benchmarkTransmitter.pMax
      benchmarkTransmitter.κb benchmarkTransmitter.κt = 0.005 := by
  have hsymm := avgTxOpticalPower_symm 0 0.01 (κ := 3) (by norm_num)
  rw [benchmarkTransmitter_def]; dsimp only; rw [hsymm]; norm_num

/-- Exact SI 2019 photon energy $E_{\mathrm{ph}} = h c / \lambda_{\mathrm{op}}$ for Table I
optical wavelength $\lambda_{\mathrm{op}} = 450\,\mathrm{nm}$
($h = 6.62607015 \times 10^{-34}\,\mathrm{J\cdot s}$, $c = 299\,792\,458\,\mathrm{m/s}$). -/
@[nolint defsWithUnderscore]
public def benchmarkPhotonEnergy : ℝ := 6.62607015e-34 * 299792458 / 450e-9

/-- Definitional formula for `benchmarkPhotonEnergy`. -/
public theorem benchmarkPhotonEnergy_def :
    benchmarkPhotonEnergy = 6.62607015e-34 * 299792458 / 450e-9 := by rfl

/-- Benchmark PQ-SPAD array receiver configuration with $8192$ pixels, $0.35$ PDE, $10\,\mathrm{ns}$
dead time, and $20\,\mathrm{ns}$ OFDM sample duration (Table I). -/
@[nolint defsWithUnderscore]
public def benchmarkSpadReceiver : SpadReceiver where
  pde := 0.35
  photonEnergy := benchmarkPhotonEnergy
  bgPower := 1e-8
  bgPhotonRate := 0.35 * 1e-8 / benchmarkPhotonEnergy
  dcr := 5e5
  afterpulsingProb := 0.0075
  crosstalkProb := 0.025
  sampleDuration := 2e-8
  deadTime := 1e-8
  arraySize := 8192

/-- Definitional expansion of `benchmarkSpadReceiver`. -/
public theorem benchmarkSpadReceiver_def :
    benchmarkSpadReceiver =
      ⟨0.35, benchmarkPhotonEnergy, 1e-8, 0.35 * 1e-8 / benchmarkPhotonEnergy, 5e5, 0.0075, 0.025,
        2e-8, 1e-8, 8192⟩ := by rfl

/-- `benchmarkSpadReceiver` satisfies all physical well-posedness and consistency constraints. -/
public theorem benchmarkSpadReceiver_isWellPosed : benchmarkSpadReceiver.IsWellPosed := by
  rw [SpadReceiver.isWellPosed_def, benchmarkSpadReceiver_def, benchmarkPhotonEnergy_def]
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- `benchmarkSpadReceiver` lies strictly inside the PQ-SPAD operating regime and exhibits the
strict sub-Poisson property at any positive incident photon rate. -/
public theorem benchmarkSpadReceiver_sub_poisson {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ pqArraySpadVar lam benchmarkSpadReceiver.sampleDuration
        benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize ∧
      pqArraySpadVar lam benchmarkSpadReceiver.sampleDuration
          benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize <
        pqArraySpadMean lam benchmarkSpadReceiver.sampleDuration
          benchmarkSpadReceiver.deadTime benchmarkSpadReceiver.arraySize := by
  rw [benchmarkSpadReceiver_def]; dsimp only
  exact ⟨pqArraySpadVar_nonneg hlam.le (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    pqArraySpadVar_lt_mean hlam (by norm_num) (by norm_num) (by norm_num)⟩

end Benchmarks

end Papers.arxiv_2206_02062
