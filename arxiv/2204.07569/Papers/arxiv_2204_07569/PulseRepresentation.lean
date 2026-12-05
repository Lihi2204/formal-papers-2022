module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Abbasi, Ebrahim Bedeer, "Deep
   Learning-based List Sphere Decoding for Faster-than-Nyquist (FTN) Signaling Detection",
   arXiv:2204.07569 (v1), https://arxiv.org/abs/2204.07569. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Orthonormal-Basis Pulse Representation and Operation Region for FTN Signaling

This module formalizes Section II (pulse representation and operation region) and the Appendix
(proof of Lemma 1) of Sina Abbasi and Ebrahim Bedeer, *"Deep Learning-based List Sphere Decoding
for Faster-than-Nyquist (FTN) Signaling Detection"* (`arXiv:2204.07569v1`), under standard Lean
axioms.

To eliminate the receiver noise-whitening filter in Faster-than-Nyquist (FTN) signaling with
symbol duration $T > 0$ and time-acceleration factor $\tau \in (0, 1]$, a $T$-orthogonal transmit
pulse $h(t)$ bandlimited to $[-W, W]$ with $W < \frac{1}{2\tau T}$ is expanded in terms of the
$\tau T$-translates $v(t - n\tau T)$ of a $\tau T$-orthonormal basis pulse $v(t)$ whose spectrum
$V(f)$ is constant ($V(f) = C_0$) on the passband $|f| < W$ and vanishes on the stopband
$|f| > \frac{1}{\tau T} - W$.

## Main declarations

* `Papers.arxiv_2204_07569.IsShiftOrthonormal`: shift-orthonormality of a pulse
  $v : \mathbb{R} \to \mathbb{C}$ with respect to lattice step $\Delta > 0$,
  $\int_{\mathbb{R}} \overline{v(t - m\Delta)}\, v(t - n\Delta)\,\mathrm{d}t = \delta_{m,n}$.
* `Papers.arxiv_2204_07569.IsBandLimitedSpectrum`: spectral support condition $H(f) = 0$ for
  $|f| > W$.
* `Papers.arxiv_2204_07569.HasFlatPassbandSpectrum`: spectral condition requiring $V(f) = C_0$
  for $|f| < W$ and $V(f) = 0$ for $|f| > \frac{1}{\tau T} - W$.
* `Papers.arxiv_2204_07569.pulseSampleCoeff`: the expansion coefficient
  $h_n = \frac{\tau T}{C_0} h(n\tau T)$.
* `Papers.arxiv_2204_07569.sampledPulseDTFT`,
  `Papers.arxiv_2204_07569.hasSum_sampledPulseDTFT_eq`,
  `Papers.arxiv_2204_07569.spectrum_eq_mul_sampledPulseDTFT`: discrete-time Fourier series
  $H_s(f) = \sum_{n \in \mathbb{Z}} h(n\tau T) e^{-i 2\pi f n \tau T}$ and the alias-free identity
  $H(f) = \tau T\, H_s(f)$ for $|f| \le \frac{1}{\tau T} - W$.
* `Papers.arxiv_2204_07569.pulse_eq_inv_const_mul_integral_mul_spectrum`: passband spectral
  windowing identity $h(t) = \frac{1}{C_0} \int_{\mathbb{R}} H(f) V(f) e^{i 2\pi f t}\,\mathrm{d}f$.
* `Papers.arxiv_2204_07569.norm_sq_passband_const_of_shiftOrthonormal`: Plancherel passband gain
  identity $\|C_0\|^2 = \tau T$ (hence $C_0 \ne 0$) for any $\tau T$-orthonormal pulse $v$ when
  $0 < W < \frac{1}{2\tau T}$.
* `Papers.arxiv_2204_07569.hasSum_pulseSampleCoeff_mul_shift_of_memLp`,
  `Papers.arxiv_2204_07569.hasSum_pulse_of_shiftOrthonormal`,
  `Papers.arxiv_2204_07569.pulse_eq_tsum_of_shiftOrthonormal`: unconditional $L^2$ expansion of
  $h(t)$ as $\sum_{n \in \mathbb{Z}} h_n v(t - n\tau T)$ without extra continuity, sample
  summability, or nonzero-constant hypotheses, alongside the smooth summable specialization
  `hasSum_pulseSampleCoeff_mul_shift`.
* `Papers.arxiv_2204_07569.rrcBandwidth`,
  `Papers.arxiv_2204_07569.rrcBandwidth_lt_nyquist_iff_tau_lt`,
  `Papers.arxiv_2204_07569.exists_shiftOrthonormal_lemma_condition_witness`: root-raised-cosine
  bandwidth $W = \frac{1 + \beta_h}{2T}$, equivalence of $W < \frac{1}{2\tau T}$ with
  $\tau < \frac{1}{1 + \beta_h}$, concrete operating-point checks ($\beta_h = 0.35$,
  $\tau \in \{0.6, 0.74, 0.9\}$), and an intended-domain shift-orthonormal witness.

## Source correspondence

* , ,  (`main.tex`, lines 102–123):
  `IsShiftOrthonormal`, `IsBandLimitedSpectrum`, `HasFlatPassbandSpectrum`, `pulseSampleCoeff`,
  `norm_sq_passband_const_of_shiftOrthonormal`, `hasSum_pulse_of_shiftOrthonormal`,
  `pulse_eq_tsum_of_shiftOrthonormal`, `hasSum_pulseSampleCoeff_mul_shift`,
  `pulse_eq_tsum_pulseSampleCoeff_mul_shift`.
*  and Fig. 2 (`main.tex`, lines 128–143, 288):
  `rrcBandwidth`, `rrcBandwidth_lt_nyquist_iff_tau_lt`,
  `tau_zero_point_six_in_operation_region`, `tau_zero_point_seven_four_in_operation_region`,
  `tau_zero_point_nine_not_in_operation_region`.
*  (`main.tex`, Appendix, lines 346–353):
  `sampledPulseDTFT`, `hasSum_sampledPulseDTFT_eq`, `spectrum_eq_mul_sampledPulseDTFT`.
*  (`main.tex`, Appendix, lines 354–359):
  `pulse_eq_inv_const_mul_integral_mul_spectrum`.
*  (`main.tex`, Appendix, lines 360–368):
  `hasSum_pulseSampleCoeff_mul_shift_of_memLp`, `hasSum_pulse_of_shiftOrthonormal`,
  `pulse_eq_tsum_of_shiftOrthonormal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_07569

open Complex Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Interval Real Topology

/-! ### 1. Pulse Shift-Orthonormality and Spectral Conditions -/

/-- A continuous-time pulse `v : ℝ → ℂ` is shift-orthonormal with respect to lattice step `Δ : ℝ`
if its translates `t ↦ v (t - m * Δ)` have `L²(ℝ)` inner product `δ_{m,n}`. -/
def IsShiftOrthonormal (Δ : ℝ) (v : ℝ → ℂ) : Prop :=
  ∀ m n : ℤ,
    (∫ t : ℝ, starRingEnd ℂ (v (t - (m : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) =
      if m = n then 1 else 0

theorem isShiftOrthonormal_def (Δ : ℝ) (v : ℝ → ℂ) :
    IsShiftOrthonormal Δ v =
      ∀ m n : ℤ,
        (∫ t : ℝ, starRingEnd ℂ (v (t - (m : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) =
          if m = n then 1 else 0 := by rfl

@[simp, grind =]
theorem isShiftOrthonormal_iff {Δ : ℝ} {v : ℝ → ℂ} :
    IsShiftOrthonormal Δ v ↔
      ∀ m n : ℤ,
        (∫ t : ℝ, starRingEnd ℂ (v (t - (m : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) =
          if m = n then 1 else 0 := by rfl

/-- Every pulse satisfying `IsShiftOrthonormal Δ v` has unit `L²` energy at each shift `n * Δ`. -/
theorem IsShiftOrthonormal.integral_mul_self {Δ : ℝ} {v : ℝ → ℂ}
    (hv : IsShiftOrthonormal Δ v) (n : ℤ) :
    (∫ t : ℝ, starRingEnd ℂ (v (t - (n : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) = 1 := by
  simpa using hv n n

/-- Distinct lattice shifts of a shift-orthonormal pulse are orthogonal in `L²(ℝ)`. -/
theorem IsShiftOrthonormal.integral_mul_eq_zero_of_ne {Δ : ℝ} {v : ℝ → ℂ}
    (hv : IsShiftOrthonormal Δ v) {m n : ℤ} (hmn : m ≠ n) :
    (∫ t : ℝ, starRingEnd ℂ (v (t - (m : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) = 0 := by
  simpa [hmn] using hv m n

/-- Real-valued specialization of `IsShiftOrthonormal`: if the complexification of `v : ℝ → ℝ` is
shift-orthonormal with step `Δ`, then its real `L²(ℝ)` shift inner products equal `δ_{m,n}`. -/
theorem IsShiftOrthonormal.integral_real_mul {Δ : ℝ} {v : ℝ → ℝ}
    (hv : IsShiftOrthonormal Δ (fun t ↦ (v t : ℂ))) (m n : ℤ) :
    (∫ t : ℝ, v (t - (m : ℝ) * Δ) * v (t - (n : ℝ) * Δ)) = if m = n then 1 else 0 := by
  have h1 := congrArg Complex.re (hv m n)
  have hint :
      (∫ t : ℝ, starRingEnd ℂ ((v (t - (m : ℝ) * Δ) : ℝ) : ℂ) *
          ((v (t - (n : ℝ) * Δ) : ℝ) : ℂ)) =
        ((∫ t : ℝ, v (t - (m : ℝ) * Δ) * v (t - (n : ℝ) * Δ) : ℝ) : ℂ) := by
    calc (∫ t : ℝ, starRingEnd ℂ ((v (t - (m : ℝ) * Δ) : ℝ) : ℂ) *
            ((v (t - (n : ℝ) * Δ) : ℝ) : ℂ))
        = ∫ t : ℝ, ((v (t - (m : ℝ) * Δ) * v (t - (n : ℝ) * Δ) : ℝ) : ℂ) := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          simp
      _ = ((∫ t : ℝ, v (t - (m : ℝ) * Δ) * v (t - (n : ℝ) * Δ) : ℝ) : ℂ) := integral_ofReal
  dsimp only at h1
  rw [hint, Complex.ofReal_re] at h1
  rw [h1]
  split_ifs <;> simp

/-- A spectrum `H : ℝ → ℂ` is bandlimited to one-sided bandwidth `W` if `H f = 0` for all
`|f| > W`. -/
def IsBandLimitedSpectrum (W : ℝ) (H : ℝ → ℂ) : Prop :=
  ∀ f : ℝ, W < |f| → H f = 0

theorem isBandLimitedSpectrum_def (W : ℝ) (H : ℝ → ℂ) :
    IsBandLimitedSpectrum W H = ∀ f : ℝ, W < |f| → H f = 0 := by rfl

@[simp, grind =]
theorem isBandLimitedSpectrum_iff {W : ℝ} {H : ℝ → ℂ} :
    IsBandLimitedSpectrum W H ↔ ∀ f : ℝ, W < |f| → H f = 0 := by rfl

/-- By continuity, a spectrum satisfying `IsBandLimitedSpectrum W H` also vanishes on `|f| ≥ W`. -/
theorem IsBandLimitedSpectrum.eq_zero_of_le_abs {W : ℝ} {H : ℝ → ℂ}
    (hH : IsBandLimitedSpectrum W H) (hH_cont : Continuous H) {f : ℝ} (hf : W ≤ |f|) :
    H f = 0 := by
  by_contra hne
  have hpos : 0 < ‖H f‖ := norm_pos_iff.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hH_cont.continuousAt ‖H f‖ hpos
  let x : ℝ := if 0 ≤ f then f + δ / 2 else f - δ / 2
  have hdist : dist x f < δ := by
    dsimp only [x]
    split_ifs with h0
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
    · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith
  have habs : W < |x| := by
    dsimp only [x]
    split_ifs with h0
    · have hfx : |f| = f := abs_of_nonneg h0
      rw [abs_of_pos (by linarith)]; linarith
    · push Not at h0
      have hfx : |f| = -f := abs_of_neg h0
      rw [abs_of_neg (by linarith)]; linarith
  have hx0 := hH x habs
  have hlt := hδ hdist
  rw [hx0, dist_zero_left] at hlt
  exact lt_irrefl ‖H f‖ hlt

/-- Any square-integrable spectrum supported in `[-|W|, |W|]` is Lebesgue-integrable on `ℝ`. -/
theorem IsBandLimitedSpectrum.integrable_of_memLp {W : ℝ} {H : ℝ → ℂ}
    (hH : IsBandLimitedSpectrum W H) (hH_L2 : MemLp H 2 volume) :
    Integrable H volume := by
  have : Fact (volume (Icc (-|W|) |W|) < (∞ : ℝ≥0∞)) := ⟨measure_Icc_lt_top⟩
  have hintOn : IntegrableOn H (Icc (-|W|) |W|) volume :=
    (hH_L2.restrict (Icc (-|W|) |W|)).integrable one_le_two
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun f ↦ ?_)
  by_cases hf : f ∈ Icc (-|W|) |W|
  · exact Set.indicator_of_mem hf H
  · rw [Set.indicator_of_notMem hf]
    rw [mem_Icc, ← abs_le] at hf
    exact (hH f (lt_of_le_of_lt (le_abs_self W) (lt_of_not_ge hf))).symm

/-- Any continuous spectrum `H` bandlimited to `W` is integrable on `ℝ` with respect to Lebesgue
measure. -/
theorem IsBandLimitedSpectrum.integrable {W : ℝ} {H : ℝ → ℂ}
    (hH : IsBandLimitedSpectrum W H) (hH_cont : Continuous H) :
    Integrable H volume := by
  have hintOn : IntegrableOn H (Icc (-|W|) |W|) volume :=
    hH_cont.continuousOn.integrableOn_Icc
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun f ↦ ?_)
  by_cases hf : f ∈ Icc (-|W|) |W|
  · exact Set.indicator_of_mem hf H
  · rw [Set.indicator_of_notMem hf]
    rw [mem_Icc, ← abs_le] at hf
    exact (hH f (lt_of_le_of_lt (le_abs_self W) (lt_of_not_ge hf))).symm

/-- Passband-flat and stopband-vanishing spectral condition on a basis spectrum `V : ℝ → ℂ`:
`V f = C₀` on `|f| < W` and `V f = 0` on `|f| > 1 / (τ * T) - W`. -/
def HasFlatPassbandSpectrum (τ T W : ℝ) (C₀ : ℂ) (V : ℝ → ℂ) : Prop :=
  (∀ f : ℝ, |f| < W → V f = C₀) ∧ (∀ f : ℝ, 1 / (τ * T) - W < |f| → V f = 0)

theorem hasFlatPassbandSpectrum_def (τ T W : ℝ) (C₀ : ℂ) (V : ℝ → ℂ) :
    HasFlatPassbandSpectrum τ T W C₀ V =
      ((∀ f : ℝ, |f| < W → V f = C₀) ∧ (∀ f : ℝ, 1 / (τ * T) - W < |f| → V f = 0)) := by rfl

@[simp, grind =]
theorem hasFlatPassbandSpectrum_iff {τ T W : ℝ} {C₀ : ℂ} {V : ℝ → ℂ} :
    HasFlatPassbandSpectrum τ T W C₀ V ↔
      (∀ f : ℝ, |f| < W → V f = C₀) ∧ (∀ f : ℝ, 1 / (τ * T) - W < |f| → V f = 0) := by rfl

theorem HasFlatPassbandSpectrum.eq_const_of_abs_lt {τ T W : ℝ} {C₀ : ℂ} {V : ℝ → ℂ}
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) {f : ℝ} (hf : |f| < W) : V f = C₀ :=
  hV.1 f hf

theorem HasFlatPassbandSpectrum.eq_zero_of_lt_abs {τ T W : ℝ} {C₀ : ℂ} {V : ℝ → ℂ}
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) {f : ℝ} (hf : 1 / (τ * T) - W < |f|) : V f = 0 :=
  hV.2 f hf

/-- Any square-integrable spectrum satisfying `HasFlatPassbandSpectrum τ T W C₀ V` has bounded
support and is therefore Lebesgue-integrable on `ℝ`. -/
theorem HasFlatPassbandSpectrum.integrable_of_memLp {τ T W : ℝ} {C₀ : ℂ} {V : ℝ → ℂ}
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) (hV_L2 : MemLp V 2 volume) :
    Integrable V volume := by
  let B : ℝ := |1 / (τ * T) - W|
  have : Fact (volume (Icc (-B) B) < (∞ : ℝ≥0∞)) := ⟨measure_Icc_lt_top⟩
  have hintOn : IntegrableOn V (Icc (-B) B) volume :=
    (hV_L2.restrict (Icc (-B) B)).integrable one_le_two
  refine (hintOn.integrable_indicator measurableSet_Icc).congr (.of_forall fun f ↦ ?_)
  by_cases hf : f ∈ Icc (-B) B
  · exact Set.indicator_of_mem hf V
  · rw [Set.indicator_of_notMem hf]
    rw [mem_Icc, ← abs_le] at hf
    exact (hV.eq_zero_of_lt_abs (lt_of_le_of_lt (le_abs_self _) (lt_of_not_ge hf))).symm

/-! ### 2. Expansion Coefficients and Sampled-Pulse Discrete-Time Fourier Series -/

/-- Scaled sample coefficient $h_n = \frac{\tau T}{C_0} h(n \tau T)$ for expanding a pulse `h` in
$\tau T$-translates of `v`. -/
def pulseSampleCoeff (τ T : ℝ) (C₀ : ℂ) (h : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((τ * T : ℝ) : ℂ) / C₀ * h ((n : ℝ) * (τ * T))

theorem pulseSampleCoeff_def (τ T : ℝ) (C₀ : ℂ) (h : ℝ → ℂ) (n : ℤ) :
    pulseSampleCoeff τ T C₀ h n = ((τ * T : ℝ) : ℂ) / C₀ * h ((n : ℝ) * (τ * T)) := by rfl

@[simp, grind =]
theorem pulseSampleCoeff_apply (τ T : ℝ) (C₀ : ℂ) (h : ℝ → ℂ) (n : ℤ) :
    pulseSampleCoeff τ T C₀ h n = ((τ * T : ℝ) : ℂ) / C₀ * h ((n : ℝ) * (τ * T)) := by rfl

/-- Summability of `pulseSampleCoeff τ T C₀ h` follows from summability of the $\tau T$-spaced
samples `n ↦ h (n * (τ * T))`. -/
theorem summable_pulseSampleCoeff (τ T : ℝ) (C₀ : ℂ) {h : ℝ → ℂ}
    (hh : Summable (fun n : ℤ ↦ h ((n : ℝ) * (τ * T)))) :
    Summable (pulseSampleCoeff τ T C₀ h) := by
  rw [show pulseSampleCoeff τ T C₀ h = fun n : ℤ ↦ (((τ * T : ℝ) : ℂ) / C₀) * h ((n : ℝ) * (τ * T))
    from funext (pulseSampleCoeff_def τ T C₀ h)]
  exact hh.mul_left (((τ * T : ℝ) : ℂ) / C₀)

/-- Discrete-time Fourier transform $H_s(f) = \sum_{n \in \mathbb{Z}} h(n\tau T)
e^{-i 2\pi f n \tau T}$ of the $\tau T$-sampled pulse `h`. -/
def sampledPulseDTFT (τ T : ℝ) (h : ℝ → ℂ) (f : ℝ) : ℂ :=
  ∑' n : ℤ,
    h ((n : ℝ) * (τ * T)) *
      Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))

theorem sampledPulseDTFT_def (τ T : ℝ) (h : ℝ → ℂ) (f : ℝ) :
    sampledPulseDTFT τ T h f =
      ∑' n : ℤ,
        h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ))) := by
  rfl

@[simp, grind =]
theorem sampledPulseDTFT_apply (τ T : ℝ) (h : ℝ → ℂ) (f : ℝ) :
    sampledPulseDTFT τ T h f =
      ∑' n : ℤ,
        h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ))) := by
  rfl

/-- Explicit integral formula for the inverse Fourier transform `𝓕⁻ F t` on `ℝ`:
`𝓕⁻ F t = ∫ f : ℝ, F f * exp (2π i f t)`. -/
theorem fourierInv_real_apply (F : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ F t = ∫ f : ℝ, F f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun f ↦ ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast; ring

private lemma norm_exp_imag_mul (a : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

private lemma norm_dtft_phase (τ T f : ℝ) (n : ℤ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))‖ = 1 := by
  have heq : -(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)) =
      ((-(2 * Real.pi * f * (n : ℝ) * (τ * T)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, norm_exp_imag_mul]

private lemma norm_fourierInv_phase (f t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ) =
      ((2 * Real.pi * f * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, norm_exp_imag_mul]

private lemma fourier_addCircle_eq_dtft_phase {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (n : ℤ) (f : ℝ) :
    (fourier (-n) (f : AddCircle (1 / (τ * T) / 2 - -(1 / (τ * T) / 2))) : ℂ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ))) := by
  have hτT : (τ * T : ℝ) ≠ 0 := (mul_pos hτ hT).ne'
  have hlen : (1 / (τ * T) / 2 - -(1 / (τ * T) / 2) : ℝ) = 1 / (τ * T) := by ring
  rw [fourier_coe_apply, hlen]
  congr 1
  push_cast
  have hτTc : ((τ * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτT
  field_simp [hτTc]

private lemma dtft_series_periodic {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (h : ℝ → ℂ) (f : ℝ) :
    ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h (f + 1 / (τ * T)) =
      ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h f := by
  congr 1
  simp only [sampledPulseDTFT_def]
  congr 1 with n
  rw [← fourier_addCircle_eq_dtft_phase hτ hT n (f + 1 / (τ * T)),
    ← fourier_addCircle_eq_dtft_phase hτ hT n f]
  have hlen : (1 / (τ * T) / 2 - -(1 / (τ * T) / 2) : ℝ) = 1 / (τ * T) := by ring
  have hper : ((f + 1 / (τ * T) : ℝ) : AddCircle (1 / (τ * T) / 2 - -(1 / (τ * T) / 2))) =
      (f : AddCircle (1 / (τ * T) / 2 - -(1 / (τ * T) / 2))) := by
    rw [hlen, AddCircle.coe_add_period]
  rw [hper]

private lemma dtft_series_sub_period {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (h : ℝ → ℂ) (f : ℝ) :
    ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h (f - 1 / (τ * T)) =
      ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h f := by
  have h1 := dtft_series_periodic hτ hT h (f - 1 / (τ * T))
  rw [sub_add_cancel] at h1
  exact h1.symm

private lemma neg_half_inv_lt_half_inv {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    -(1 / (τ * T) / 2) < 1 / (τ * T) / 2 := by
  have hpos : 0 < 1 / (τ * T) / 2 := by positivity
  linarith

private lemma fourierCoeffOn_spectrum_eq_sample {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {H : ℝ → ℂ} (hH_supp : IsBandLimitedSpectrum W H) (m : ℤ) :
    fourierCoeffOn (neg_half_inv_lt_half_inv hτ hT) H m =
      ((τ * T : ℝ) : ℂ) * (𝓕⁻ H) (((-m : ℤ) : ℝ) * (τ * T)) := by
  let a : ℝ := -(1 / (τ * T) / 2)
  let b : ℝ := 1 / (τ * T) / 2
  have hτT : 0 < τ * T := mul_pos hτ hT
  have hab : a < b := neg_half_inv_lt_half_inv hτ hT
  have hba : b - a = 1 / (τ * T) := by dsimp [a, b]; ring
  rw [fourierCoeffOn_eq_integral, hba, one_div_one_div, real_smul, fourierInv_real_apply]
  congr 1
  rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun f ↦ ?_)
  by_cases hf : f ∈ Ioc a b
  · rw [Set.indicator_of_mem hf, smul_eq_mul, fourier_coe_apply, mul_comm]
    congr 2
    push_cast
    have hτTc : ((τ * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτT.ne'
    field_simp [hτTc]
  · rw [Set.indicator_of_notMem hf]
    have habs : W < |f| := by
      rw [mem_Ioc] at hf
      push Not at hf
      have hW_lt : W < 1 / (τ * T) / 2 := by
        calc W < 1 / (2 * (τ * T)) := hW
          _ = 1 / (τ * T) / 2 := by ring
      by_cases hfa : a < f
      · have hfb : b < f := hf hfa
        have hf_pos : 0 < f := lt_trans (by positivity : (0 : ℝ) < b) hfb
        rw [abs_of_pos hf_pos]
        dsimp [b] at hfb
        linarith
      · push Not at hfa
        have hf_neg : f < 0 := lt_of_le_of_lt hfa (by dsimp [a]; linarith [one_div_pos.mpr hτT])
        rw [abs_of_neg hf_neg]
        dsimp [a] at hfa
        linarith
    dsimp only
    rw [hH_supp f habs, zero_mul]

/-- For a continuous spectrum `H` vanishing on `|f| > W` with `W < 1 / (2 * (τ * T))`, if
`h = 𝓕⁻ H` has summable $\tau T$-spaced samples, then for every frequency `f` in the alias-free
band `|f| ≤ 1 / (τ * T) - W`, the scaled discrete-time Fourier series
$\tau T \sum_{n \in \mathbb{Z}} h(n\tau T) e^{-i 2\pi f n \tau T}$ converges to $H(f)$. -/
theorem hasSum_sampledPulseDTFT_eq {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {H h : ℝ → ℂ} (hH_cont : Continuous H)
    (hH_supp : IsBandLimitedSpectrum W H) (hh : h = 𝓕⁻ H)
    (h_sum : Summable (fun n : ℤ ↦ h ((n : ℝ) * (τ * T)))) {f : ℝ}
    (hf : |f| ≤ 1 / (τ * T) - W) :
    HasSum
      (fun n : ℤ ↦
        ((τ * T : ℝ) : ℂ) * h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ))))
      (H f) := by
  have hτT : 0 < τ * T := mul_pos hτ hT
  have hterm_sum (x : ℝ) :
      Summable (fun n : ℤ ↦
        ((τ * T : ℝ) : ℂ) * h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))) := by
    refine Summable.of_norm ?_
    have hnorm : (fun n : ℤ ↦
        ‖((τ * T : ℝ) : ℂ) * h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))‖) =
        fun n : ℤ ↦ (τ * T) * ‖h ((n : ℝ) * (τ * T))‖ := by
      ext n
      rw [norm_mul, norm_mul, norm_dtft_phase, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hτT.le]
    rw [hnorm]
    exact h_sum.norm.mul_left (τ * T)
  suffices htsum_eq :
      (∑' n : ℤ,
        ((τ * T : ℝ) : ℂ) * h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))) =
        H f by
    rw [← htsum_eq]
    exact (hterm_sum f).hasSum
  have hfactor (x : ℝ) :
      (∑' n : ℤ,
        ((τ * T : ℝ) : ℂ) * h ((n : ℝ) * (τ * T)) *
          Complex.exp (-(2 * Real.pi * Complex.I * (x : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))) =
        ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h x := by
    simp_rw [mul_assoc ((τ * T : ℝ) : ℂ)]
    rw [tsum_mul_left, sampledPulseDTFT_def]
  by_cases hW0 : W ≤ 0
  · have hH_zero : ∀ x : ℝ, H x = 0 := fun x ↦
      hH_supp.eq_zero_of_le_abs hH_cont (le_trans hW0 (abs_nonneg x))
    have hh_zero : ∀ t : ℝ, h t = 0 := fun t ↦ by
      rw [hh, fourierInv_real_apply]
      simp [hH_zero]
    simp [hh_zero, hH_zero f]
  push Not at hW0
  set a : ℝ := -(1 / (τ * T) / 2)
  set b : ℝ := 1 / (τ * T) / 2
  have hab : a < b := neg_half_inv_lt_half_inv hτ hT
  have : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  let c : ℤ → ℂ := fun m ↦ ((τ * T : ℝ) : ℂ) * h (((-m : ℤ) : ℝ) * (τ * T))
  have hc_sum : Summable c := by
    have heq : c = (fun n : ℤ ↦ ((τ * T : ℝ) : ℂ) * h ((n : ℝ) * (τ * T))) ∘ Equiv.neg ℤ := by
      ext m; simp [c]
    rw [heq]
    exact (Equiv.neg ℤ).summable_iff.mpr (h_sum.mul_left ((τ * T : ℝ) : ℂ))
  let G : C(AddCircle (b - a), ℂ) := ∑' m : ℤ, c m • fourier m
  have hG_hasSum : HasSum (fun m : ℤ ↦ c m • fourier m) G := by
    refine Summable.hasSum (Summable.of_norm ?_)
    simp_rw [norm_smul, fourier_norm, mul_one]
    exact hc_sum.norm
  have hG_eval (x : ℝ) :
      G (x : AddCircle (b - a)) = ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h x := by
    have hpt : HasSum (fun m : ℤ ↦ c m * fourier m (x : AddCircle (b - a)))
        (G (x : AddCircle (b - a))) := by
      simpa using (ContinuousMap.evalCLM ℂ (x : AddCircle (b - a))).hasSum hG_hasSum
    rw [← hpt.tsum_eq, ← hfactor x, ← (Equiv.neg ℤ).tsum_eq]
    congr 1 with m
    dsimp only [c]
    rw [Equiv.neg_apply, neg_neg, fourier_addCircle_eq_dtft_phase hτ hT m x]
  have hG_coeff (m : ℤ) :
      fourierCoeffOn hab (fun x : ℝ ↦ G (x : AddCircle (b - a))) m = c m := by
    have hcoeff_eq :
        fourierCoeff G m = fourierCoeffOn hab (fun x : ℝ ↦ G (x : AddCircle (b - a))) m := by
      have h1 := TauCeti.fourierCoeff_eq_fourierCoeffOn (T := b - a) a G m
      convert h1 using 2
      ring
    rw [← hcoeff_eq]
    have hL2 :=
      hasSum_fourier_series_L2 (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G)
    simp_rw [fourierCoeff_toLp] at hL2
    have hL2' : HasSum (fun i : ℤ ↦ c i • fourierLp (T := b - a) 2 i)
        (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G) := by
      simpa using (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ).hasSum hG_hasSum
    have hinner := (innerSL ℂ (fourierLp (T := b - a) 2 m)).hasSum hL2
    have hinner' := (innerSL ℂ (fourierLp (T := b - a) 2 m)).hasSum hL2'
    have horth (u : ℤ → ℂ) (hu : HasSum (fun i : ℤ ↦
        innerSL ℂ (fourierLp (T := b - a) 2 m) (u i • fourierLp (T := b - a) 2 i))
        (innerSL ℂ (fourierLp (T := b - a) 2 m)
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G))) :
        innerSL ℂ (fourierLp (T := b - a) 2 m)
          (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ G) = u m := by
      rw [← hu.tsum_eq, tsum_eq_single m]
      · simp only [innerSL_apply_apply, inner_smul_right,
          inner_self_eq_norm_sq_to_K, (orthonormal_fourier (T := b - a)).1 m,
          algebraMap.coe_one, one_pow, mul_one]
      · intro i him
        simp only [innerSL_apply_apply, inner_smul_right,
          (orthonormal_fourier (T := b - a)).2 him.symm, mul_zero]
    exact (horth (fourierCoeff G) hinner).symm.trans (horth c hinner')
  have hHG_Icc : EqOn H (fun x : ℝ ↦ ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h x) (Icc a b) := by
    have hcontG : Continuous (fun x : ℝ ↦ ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h x) := by
      simp_rw [← hG_eval]
      exact G.continuous.comp (AddCircle.continuous_mk' (b - a))
    refine TauCeti.eqOn_Icc_of_fourierCoeffOn_eq hab hH_cont.continuousOn hcontG.continuousOn
      fun m ↦ ?_
    simp_rw [← hG_eval, hG_coeff m, c, hh]
    exact fourierCoeffOn_spectrum_eq_sample hτ hT hW hH_supp m
  rw [hfactor f]
  have hW_lt : W < 1 / (τ * T) / 2 := by
    calc W < 1 / (2 * (τ * T)) := hW
      _ = 1 / (τ * T) / 2 := by ring
  by_cases hf_ab : f ∈ Icc a b
  · exact (hHG_Icc hf_ab).symm
  · rw [mem_Icc] at hf_ab
    push Not at hf_ab
    rw [abs_le] at hf
    by_cases hfa : a ≤ f
    · have hfb : b < f := hf_ab hfa
      have hf_sub_mem : f - 1 / (τ * T) ∈ Icc a b := by
        dsimp [a, b] at hfb ⊢
        constructor <;> linarith [hf.2]
      have hf_abs : W ≤ |f| := by
        rw [abs_of_pos (lt_trans (by positivity : (0 : ℝ) < b) hfb)]
        dsimp [b] at hfb
        linarith
      have hf_sub_abs : W ≤ |f - 1 / (τ * T)| := by
        have hneg : f - 1 / (τ * T) < 0 := by linarith [hf.2]
        rw [abs_of_neg hneg]
        linarith [hf.2]
      have h_sub_eq :
          H (f - 1 / (τ * T)) =
            ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h (f - 1 / (τ * T)) :=
        hHG_Icc hf_sub_mem
      rw [← dtft_series_sub_period hτ hT h f, ← h_sub_eq,
        hH_supp.eq_zero_of_le_abs hH_cont hf_sub_abs,
        hH_supp.eq_zero_of_le_abs hH_cont hf_abs]
    · push Not at hfa
      have hf_add_mem : f + 1 / (τ * T) ∈ Icc a b := by
        dsimp [a, b] at hfa ⊢
        constructor <;> linarith [hf.1]
      have hf_abs : W ≤ |f| := by
        have hneg : f < 0 := lt_trans hfa (by dsimp [a]; linarith [one_div_pos.mpr hτT])
        rw [abs_of_neg hneg]
        dsimp [a] at hfa
        linarith
      have hf_add_abs : W ≤ |f + 1 / (τ * T)| := by
        have hpos : 0 < f + 1 / (τ * T) := by linarith [hf.1]
        rw [abs_of_pos hpos]
        linarith [hf.1]
      have h_add_eq :
          H (f + 1 / (τ * T)) =
            ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h (f + 1 / (τ * T)) :=
        hHG_Icc hf_add_mem
      rw [← dtft_series_periodic hτ hT h f, ← h_add_eq,
        hH_supp.eq_zero_of_le_abs hH_cont hf_add_abs,
        hH_supp.eq_zero_of_le_abs hH_cont hf_abs]

/-- Alias-free spectral identity $H(f) = \tau T\, H_s(f)$ for all $|f| \le \frac{1}{\tau T} - W$
when $H$ is continuous and $h = \mathcal{F}^{-1} H$ has summable $\tau T$-spaced samples. -/
theorem spectrum_eq_mul_sampledPulseDTFT {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {H h : ℝ → ℂ} (hH_cont : Continuous H)
    (hH_supp : IsBandLimitedSpectrum W H) (hh : h = 𝓕⁻ H)
    (h_sum : Summable (fun n : ℤ ↦ h ((n : ℝ) * (τ * T)))) {f : ℝ}
    (hf : |f| ≤ 1 / (τ * T) - W) :
    H f = ((τ * T : ℝ) : ℂ) * sampledPulseDTFT τ T h f := by
  rw [sampledPulseDTFT_def, ← tsum_mul_left,
    ← (hasSum_sampledPulseDTFT_eq hτ hT hW hH_cont hH_supp hh h_sum hf).tsum_eq]
  congr 1 with n
  ring

/-! ### 3. Plancherel Passband Gain and Unconditional $L^2$ Pulse Expansion -/

/-- Almost-everywhere passband windowing identity: if $H(f) = 0$ for $|f| > W$ and $V(f) = C_0
\ne 0$ for $|f| < W$, then $H(f) = C_0^{-1} H(f) V(f)$ for Lebesgue-almost-every $f \in
\mathbb{R}$ (with no continuity assumption on $H$ at $|f| = W$). -/
theorem ae_spectrum_eq_inv_const_mul_spectrum {τ T W : ℝ} {C₀ : ℂ} (hC₀ : C₀ ≠ 0)
    {H V : ℝ → ℂ} (hH_supp : IsBandLimitedSpectrum W H)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) :
    ∀ᵐ f : ℝ ∂volume, H f = C₀⁻¹ * (H f * V f) := by
  have hfinite : ({W, -W} : Set ℝ).Finite := Set.toFinite _
  have hnull : volume ({W, -W} : Set ℝ) = 0 := hfinite.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with f hf
  by_cases hlt : |f| < W
  · rw [hV.eq_const_of_abs_lt hlt, mul_comm (H f) C₀, inv_mul_cancel_left₀ hC₀]
  · push Not at hlt
    have hne : |f| ≠ W := by
      intro heq
      apply hf
      rcases abs_cases f with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [← heq, h1]
    have hgt : W < |f| := lt_of_le_of_ne hlt hne.symm
    rw [hH_supp f hgt, zero_mul, mul_zero]

/-- Passband spectral windowing identity: for $h = \mathcal{F}^{-1} H$, where $H(f) = 0$ for
$|f| > W$ and $V(f) = C_0 \ne 0$ for $|f| < W$,
$$h(t) = \frac{1}{C_0} \int_{\mathbb{R}} H(f) V(f) e^{i 2\pi f t}\,\mathrm{d}f.$$ -/
theorem pulse_eq_inv_const_mul_integral_mul_spectrum {τ T W : ℝ} {C₀ : ℂ} (hC₀ : C₀ ≠ 0)
    {H V h : ℝ → ℂ} (hH_supp : IsBandLimitedSpectrum W H)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) (hh : h = 𝓕⁻ H) (t : ℝ) :
    h t =
      1 / C₀ *
        ∫ f : ℝ, H f * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) := by
  rw [hh, fourierInv_real_apply, one_div, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_spectrum_eq_inv_const_mul_spectrum hC₀ hH_supp hV] with f h1
  calc H f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))
      = (C₀⁻¹ * (H f * V f)) * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) := by
        rw [← h1]
    _ = C₀⁻¹ * (H f * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))) := by
        ring

/-- Plancherel shift-inner-product identity on $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$: for
$v = \mathcal{F}^{-1} V$ with $V \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the time-domain shift
inner product equals the modulated spectral energy integral
$\int_{\mathbb{R}} \|V(f)\|^2 e^{i 2\pi f (m - n) \Delta}\,\mathrm{d}f$. -/
theorem fourierInv_shift_inner_eq_integral (Δ : ℝ) {V v : ℝ → ℂ}
    (hV_int : Integrable V volume) (hV_L2 : MemLp V 2 volume) (hv : v = 𝓕⁻ V) (m n : ℤ) :
    (∫ t : ℝ, starRingEnd ℂ (v (t - (m : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) =
      ∫ f : ℝ, ((‖V f‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * ((m - n : ℤ) : ℂ) * (Δ : ℂ)) := by
  let V_shift (k : ℤ) (f : ℝ) : ℂ :=
    V f * Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (k : ℂ) * (Δ : ℂ)))
  have hphase_cont (k : ℤ) :
      Continuous (fun f : ℝ ↦
        Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (k : ℂ) * (Δ : ℂ)))) :=
    Complex.continuous_exp.comp
      ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul
        continuous_const).neg)
  have hVk_int (k : ℤ) : Integrable (V_shift k) volume := by
    refine hV_int.norm.mono'
      (hV_int.aestronglyMeasurable.mul (hphase_cont k).aestronglyMeasurable)
      (.of_forall fun f ↦ ?_)
    dsimp [V_shift]
    have hp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (k : ℂ) * (Δ : ℂ)))‖ = 1 := by
      simpa using norm_dtft_phase Δ 1 f k
    rw [norm_mul, hp, mul_one]
  have hVk_L2 (k : ℤ) : MemLp (V_shift k) 2 volume := by
    refine hV_L2.norm.mono'
      (hV_L2.aestronglyMeasurable.mul (hphase_cont k).aestronglyMeasurable)
      (.of_forall fun f ↦ ?_)
    dsimp [V_shift]
    have hp : ‖Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (k : ℂ) * (Δ : ℂ)))‖ = 1 := by
      simpa using norm_dtft_phase Δ 1 f k
    rw [norm_mul, hp, mul_one]
  have hv_shift (k : ℤ) (t : ℝ) : v (t - (k : ℝ) * Δ) = 𝓕 (V_shift k) (-t) := by
    calc v (t - (k : ℝ) * Δ)
        = 𝓕⁻ V (t - (k : ℝ) * Δ) := by rw [hv]
      _ = 𝓕⁻ (V_shift k) t := by
          rw [fourierInv_real_apply, fourierInv_real_apply]
          refine integral_congr_ae (.of_forall fun f ↦ ?_)
          dsimp [V_shift]
          symm
          rw [mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
      _ = 𝓕 (V_shift k) (-t) := Real.fourierInv_eq_fourier_neg (V_shift k) t
  have hplanch :=
    MeasureTheory.Lp.inner_fourier_eq ((hVk_L2 m).toLp (V_shift m)) ((hVk_L2 n).toLp (V_shift n))
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hplanch
  have h_lhs :
      (∫ t : ℝ, starRingEnd ℂ (v (t - (m : ℝ) * Δ)) * v (t - (n : ℝ) * Δ)) =
        ∫ u : ℝ, inner ℂ (𝓕 ((hVk_L2 m).toLp (V_shift m)) u)
          (𝓕 ((hVk_L2 n).toLp (V_shift n)) u) := by
    simp_rw [hv_shift]
    rw [MeasureTheory.integral_neg_eq_self
      (fun u : ℝ ↦ starRingEnd ℂ (𝓕 (V_shift m) u) * 𝓕 (V_shift n) u)]
    refine integral_congr_ae ?_
    filter_upwards [(hVk_int m).coeFn_fourier_toLp (hVk_L2 m),
      (hVk_int n).coeFn_fourier_toLp (hVk_L2 n)] with u hm hn
    rw [hm, hn, RCLike.inner_apply']
  have h_rhs :
      (∫ f : ℝ, inner ℂ (((hVk_L2 m).toLp (V_shift m)) f) (((hVk_L2 n).toLp (V_shift n)) f)) =
        ∫ f : ℝ, ((‖V f‖ ^ 2 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * ((m - n : ℤ) : ℂ) * (Δ : ℂ)) := by
    refine integral_congr_ae ?_
    filter_upwards [(hVk_L2 m).coeFn_toLp, (hVk_L2 n).coeFn_toLp] with f hm hn
    rw [hm, hn, RCLike.inner_apply']
    dsimp [V_shift]
    have hconj :
        starRingEnd ℂ (Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (m : ℂ) * (Δ : ℂ)))) =
          Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (m : ℂ) * (Δ : ℂ)) := by
      have hexp_im : -(2 * Real.pi * Complex.I * (f : ℂ) * (m : ℂ) * (Δ : ℂ)) =
          ((-(2 * Real.pi * f * (m : ℝ) * Δ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp_im, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
    rw [map_mul, hconj]
    have hmul :
        starRingEnd ℂ (V f) *
            Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (m : ℂ) * (Δ : ℂ)) *
            (V f * Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * (Δ : ℂ)))) =
          (starRingEnd ℂ (V f) * V f) *
            (Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (m : ℂ) * (Δ : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * (Δ : ℂ)))) := by
      ring
    rw [hmul, Complex.conj_mul', ← Complex.exp_add]
    congr 1
    · push_cast; rfl
    · congr 1; push_cast; ring
  exact h_lhs.trans (hplanch.trans h_rhs)

/-- Ideal Nyquist rectangular-spectrum pulse: for any lattice step $\Delta > 0$, the inverse
Fourier transform of $\sqrt{\Delta}\, \mathbf{1}_{(-1/(2\Delta), 1/(2\Delta))}$ satisfies
`IsShiftOrthonormal Δ`. -/
theorem isShiftOrthonormal_fourierInv_indicator {Δ : ℝ} (hΔ : 0 < Δ) :
    IsShiftOrthonormal Δ
      (𝓕⁻ ((Ioo (-(1 / (2 * Δ))) (1 / (2 * Δ))).indicator
        (fun _ ↦ ((Real.sqrt Δ : ℝ) : ℂ)))) := by
  let B : ℝ := 1 / (2 * Δ)
  let V : ℝ → ℂ := (Ioo (-B) B).indicator (fun _ ↦ ((Real.sqrt Δ : ℝ) : ℂ))
  have hB : 0 < B := by positivity
  have hV_int : Integrable V volume :=
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
  have hV_L2 : MemLp V 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet
      (((Real.sqrt Δ : ℝ) : ℂ)) (Or.inr measure_Ioo_lt_top.ne)
  intro m n
  rw [fourierInv_shift_inner_eq_integral Δ hV_int hV_L2 rfl m n]
  have hab : -B < B := by linarith
  have hba : B - -B = 1 / Δ := by dsimp [B]; ring
  have hcoeff := TauCeti.fourierCoeffOn_fourier hab 0 (-(m - n))
  simp only [fourier_zero, Pi.single_apply, neg_eq_zero, sub_eq_zero] at hcoeff
  rw [fourierCoeffOn_eq_integral, hba, one_div_one_div, real_smul, neg_neg,
    intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc] at hcoeff
  rw [← hcoeff, ← integral_const_mul]
  refine integral_congr_ae ?_
  have hnull : volume ({-B, B} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with f hf
  by_cases hmem : f ∈ Ioo (-B) B
  · have hmem' : f ∈ Ioc (-B) B := Ioo_subset_Ioc_self hmem
    have hV_val : ((‖V f‖ ^ 2 : ℝ) : ℂ) = (Δ : ℂ) := by
      dsimp [V]
      rw [Set.indicator_of_mem hmem, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg Δ),
        Real.sq_sqrt hΔ.le]
    rw [Set.indicator_of_mem hmem', smul_eq_mul, mul_one, fourier_coe_apply, hV_val]
    congr 1
    congr 1
    push_cast
    have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
    field_simp [hΔc]
  · have hnot_ioc : f ∉ Ioc (-B) B := by
      intro hioc
      rcases eq_or_lt_of_le hioc.2 with rfl | hlt
      · exact hf (by simp)
      · exact hmem ⟨hioc.1, hlt⟩
    rw [Set.indicator_of_notMem hnot_ioc, mul_zero]
    dsimp [V]
    rw [Set.indicator_of_notMem hmem, norm_zero]
    simp

/-- **Passband Nyquist gain theorem**: if $0 < W < \frac{1}{2\tau T}$ and $v = \mathcal{F}^{-1} V$
is $\tau T$-shift-orthonormal with $V \in L^2(\mathbb{R})$ satisfying
`HasFlatPassbandSpectrum τ T W C₀ V`, then $\|C_0\|^2 = \tau T$ (and in particular $C_0 \ne 0$). -/
theorem norm_sq_passband_const_of_shiftOrthonormal {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW_pos : 0 < W) (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} {V v : ℝ → ℂ}
    (hv_orth : IsShiftOrthonormal (τ * T) v) (hV_L2 : MemLp V 2 volume)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) (hv : v = 𝓕⁻ V) :
    ‖C₀‖ ^ 2 = τ * T := by
  have hτT : 0 < τ * T := mul_pos hτ hT
  have hV_int : Integrable V volume := hV.integrable_of_memLp hV_L2
  have hV_sq_int : Integrable (fun f : ℝ ↦ ‖V f‖ ^ 2) volume :=
    hV_L2.integrable_norm_pow two_ne_zero
  let φ : ContDiffBump (0 : ℝ) := ⟨W / 2, W, half_pos hW_pos, by linarith⟩
  let Φ : ℝ → ℂ := fun f ↦ (φ f : ℂ)
  let g : ℝ → ℂ := 𝓕⁻ Φ
  have hΦ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) Φ := Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hΦ_cont : Continuous Φ := hΦ_smooth.continuous
  have hΦ_cpt : HasCompactSupport Φ := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hΦ_supp : IsBandLimitedSpectrum W Φ := by
    intro f hf
    have hdist : φ.rOut ≤ dist f 0 := by rw [Real.dist_eq, sub_zero]; exact hf.le
    simp [Φ, φ.zero_of_le_dist hdist]
  have hg_sum : Summable (fun n : ℤ ↦ g ((n : ℝ) * (τ * T))) := by
    obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hΦ_smooth hΦ_cpt 2
    have hC_nonneg : 0 ≤ C := le_trans (by positivity) (hC 0)
    have h_nat : Summable (fun k : ℕ ↦ C / (1 + ‖(k : ℝ) * (τ * T)‖) ^ 2) := by
      let c_scale : ℝ := 1 / min 1 (τ * T) ^ 2
      have hmin : 0 < min 1 (τ * T) := lt_min zero_lt_one hτT
      have h_p : Summable (fun k : ℕ ↦ (C * c_scale) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
        ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) h_p
      have h1 : min 1 (τ * T) * ((k + 1 : ℕ) : ℝ) ≤ 1 + ‖(k : ℝ) * (τ * T)‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_of_pos hτT]
        have hm1 : min 1 (τ * T) ≤ 1 := min_le_left _ _
        have hm2 : min 1 (τ * T) ≤ τ * T := min_le_right _ _
        push_cast; nlinarith
      have hdenom : (min 1 (τ * T) * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ (1 + ‖(k : ℝ) * (τ * T)‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      calc C / (1 + ‖(k : ℝ) * (τ * T)‖) ^ 2
          ≤ C / (min 1 (τ * T) * ((k + 1 : ℕ) : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left hC_nonneg (by positivity) hdenom
        _ = (C * c_scale) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by dsimp [c_scale]; ring
    have h_inv_sum : Summable (fun n : ℤ ↦ C / (1 + ‖(n : ℝ) * (τ * T)‖) ^ 2) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨h_nat, h_nat.congr fun _ ↦ by simp [norm_neg]⟩
    refine Summable.of_norm_bounded h_inv_sum fun n ↦ ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    have h1 := hC (-((n : ℝ) * (τ * T)))
    rwa [norm_neg, ← Real.fourierInv_eq_fourier_neg] at h1
  let F : ℤ → ℝ → ℂ := fun n f ↦
    ((τ * T : ℝ) : ℂ) * g ((n : ℝ) * (τ * T)) * ((‖V f‖ ^ 2 : ℝ) : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)))
  have hF_int (n : ℤ) : Integrable (F n) volume := by
    have hbase : Integrable (fun f : ℝ ↦ ((‖V f‖ ^ 2 : ℝ) : ℂ)) volume := hV_sq_int.ofReal
    refine (hbase.norm.const_mul ((τ * T) * ‖g ((n : ℝ) * (τ * T))‖)).mono' ?_
      (.of_forall fun f ↦ ?_)
    · exact ((hbase.const_mul _).aestronglyMeasurable.mul
        (Complex.continuous_exp.comp
          ((((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul
            continuous_const).neg)).aestronglyMeasurable)
    · dsimp [F]
      rw [norm_mul, norm_dtft_phase, mul_one, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hτT.le]
  have hF_norm_sum : Summable (fun n : ℤ ↦ ∫ f : ℝ, ‖F n f‖) := by
    have heq : (fun n : ℤ ↦ ∫ f : ℝ, ‖F n f‖) =
        fun n : ℤ ↦ (τ * T) * ‖g ((n : ℝ) * (τ * T))‖ * ∫ f : ℝ, ‖V f‖ ^ 2 := by
      ext n
      have hpt : (fun f : ℝ ↦ ‖F n f‖) =
          fun f : ℝ ↦ ((τ * T) * ‖g ((n : ℝ) * (τ * T))‖) * ‖V f‖ ^ 2 := by
        ext f; dsimp [F]
        rw [norm_mul, norm_dtft_phase, mul_one, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hτT.le, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      rw [hpt, integral_const_mul]
    rw [heq]
    exact (hg_sum.norm.mul_left (τ * T)).mul_right _
  have hF_pt (f : ℝ) : HasSum (fun n : ℤ ↦ F n f) (Φ f * ((‖C₀‖ ^ 2 : ℝ) : ℂ)) := by
    by_cases hf : |f| ≤ 1 / (τ * T) - W
    · have hdtft := hasSum_sampledPulseDTFT_eq hτ hT hW hΦ_cont hΦ_supp rfl hg_sum hf
      have hmul := hdtft.mul_right ((‖V f‖ ^ 2 : ℝ) : ℂ)
      have hval : Φ f * ((‖V f‖ ^ 2 : ℝ) : ℂ) = Φ f * ((‖C₀‖ ^ 2 : ℝ) : ℂ) := by
        by_cases hfw : |f| < W
        · rw [hV.eq_const_of_abs_lt hfw]
        · push Not at hfw
          rw [hΦ_supp.eq_zero_of_le_abs hΦ_cont hfw, zero_mul, zero_mul]
      rw [hval] at hmul
      exact hmul.congr_fun fun n ↦ by dsimp [F]; ring
    · push Not at hf
      have hV0 : V f = 0 := hV.eq_zero_of_lt_abs hf
      have hW_lt : W < |f| := by
        have : W < 1 / (τ * T) - W := by
          have : 2 * W < 1 / (τ * T) := by
            have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (τ * T))).mp hW
            rw [lt_div_iff₀ hτT]; linarith
          linarith
        linarith
      have hΦ0 : Φ f = 0 := hΦ_supp f hW_lt
      have hFn0 : (fun n : ℤ ↦ F n f) = 0 := by ext n; simp [F, hV0]
      rw [hFn0, hΦ0, zero_mul]
      exact hasSum_zero
  have hint_sum := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have h_term_eval (n : ℤ) :
      (∫ f : ℝ, F n f) = if n = 0 then ((τ * T : ℝ) : ℂ) * g 0 else 0 := by
    have hfactor : (∫ f : ℝ, F n f) =
        ((τ * T : ℝ) : ℂ) * g ((n : ℝ) * (τ * T)) *
          ∫ f : ℝ, ((‖V f‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * ((0 - n : ℤ) : ℂ) *
              ((τ * T : ℝ) : ℂ)) := by
      dsimp [F]
      simp_rw [mul_assoc (((τ * T : ℝ) : ℂ) * g ((n : ℝ) * (τ * T)))]
      rw [integral_const_mul]
      congr 1
      refine integral_congr_ae (.of_forall fun f ↦ ?_)
      have hexp :
          -(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I * (f : ℂ) * ((0 - n : ℤ) : ℂ) * ((τ * T : ℝ) : ℂ) := by
        push_cast; ring
      dsimp only
      rw [hexp]
    rw [hfactor, ← fourierInv_shift_inner_eq_integral (τ * T) hV_int hV_L2 hv 0 n, hv_orth 0 n]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [Ne.symm hn, hn]
  have htsum_lhs : (∑' n : ℤ, ∫ f : ℝ, F n f) = ((τ * T : ℝ) : ℂ) * g 0 := by
    simp_rw [h_term_eval]
    simp
  have htsum_rhs :
      (∫ f : ℝ, ∑' n : ℤ, F n f) = ((‖C₀‖ ^ 2 : ℝ) : ℂ) * g 0 := by
    have hg0 : g 0 = ∫ f : ℝ, Φ f := by
      dsimp [g]; rw [fourierInv_real_apply]; simp
    rw [hg0, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun f ↦ ?_)
    dsimp only
    rw [(hF_pt f).tsum_eq, mul_comm]
  have hg0_ne : g 0 ≠ 0 := by
    have hg0 : g 0 = ((∫ f : ℝ, φ f : ℝ) : ℂ) := by
      dsimp [g, Φ]
      rw [fourierInv_real_apply]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      exact integral_ofReal
    rw [hg0]
    exact Complex.ofReal_ne_zero.mpr φ.integral_pos.ne'
  have heq_c : ((‖C₀‖ ^ 2 : ℝ) : ℂ) = ((τ * T : ℝ) : ℂ) :=
    mul_right_cancel₀ hg0_ne (htsum_rhs.symm.trans (hint_sum.tsum_eq.symm.trans htsum_lhs))
  exact Complex.ofReal_injective heq_c

/-- Corollary of `norm_sq_passband_const_of_shiftOrthonormal`: for $0 < W < \frac{1}{2\tau T}$,
any $\tau T$-shift-orthonormal pulse $v = \mathcal{F}^{-1} V$ with $V \in L^2(\mathbb{R})$ and
`HasFlatPassbandSpectrum τ T W C₀ V` necessarily has $C_0 \ne 0$. -/
theorem passband_const_ne_zero_of_shiftOrthonormal {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW_pos : 0 < W) (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} {V v : ℝ → ℂ}
    (hv_orth : IsShiftOrthonormal (τ * T) v) (hV_L2 : MemLp V 2 volume)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V) (hv : v = 𝓕⁻ V) :
    C₀ ≠ 0 := by
  intro h0
  have hsq := norm_sq_passband_const_of_shiftOrthonormal hτ hT hW_pos hW hv_orth hV_L2 hV hv
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  linarith [mul_pos hτ hT]

/-- **Unconditional $L^2$ pulse expansion**: if $h = \mathcal{F}^{-1} H$ has $H \in L^2(\mathbb{R})$
bandlimited to $W < \frac{1}{2\tau T}$, and $v = \mathcal{F}^{-1} V$ has $V \in L^2(\mathbb{R})$
satisfying `HasFlatPassbandSpectrum τ T W C₀ V` with $C_0 \ne 0$, then for every $t \in \mathbb{R}$
the series $\sum_{n \in \mathbb{Z}} h_n v(t - n\tau T)$ with $h_n = \frac{\tau T}{C_0} h(n\tau T)$
converges unconditionally to $h(t)$ (requiring neither continuity of $H$ nor $\ell^1$ summability of
the pulse samples). -/
theorem hasSum_pulseSampleCoeff_mul_shift_of_memLp {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} (hC₀ : C₀ ≠ 0) {H V h v : ℝ → ℂ}
    (hH_L2 : MemLp H 2 volume) (hH_supp : IsBandLimitedSpectrum W H)
    (hV_L2 : MemLp V 2 volume) (hV : HasFlatPassbandSpectrum τ T W C₀ V)
    (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V) (t : ℝ) :
    HasSum (fun n : ℤ ↦ pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T))) (h t) := by
  have hτT : 0 < τ * T := mul_pos hτ hT
  by_cases hW_pos : W ≤ 0
  · have hH_ae : H =ᵐ[volume] 0 := by
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with f hf
      exact hH_supp f (lt_of_le_of_lt hW_pos (abs_pos.mpr hf))
    have hh_zero (s : ℝ) : h s = 0 := by
      rw [hh, fourierInv_real_apply]
      refine (integral_congr_ae ?_).trans (MeasureTheory.integral_zero ℝ ℂ)
      filter_upwards [hH_ae] with f hf
      simp [hf]
    simp_rw [pulseSampleCoeff_def, hh_zero, mul_zero, zero_mul]
    exact hasSum_zero
  push Not at hW_pos
  let P : ℝ := 1 / (τ * T)
  have hP : 0 < P := one_div_pos.mpr hτT
  have : Fact (0 < P) := ⟨hP⟩
  let a : ℝ := -(P / 2)
  have hab : a < a + P := lt_add_of_pos_right a hP
  have hab' : -(1 / (τ * T) / 2) < 1 / (τ * T) / 2 := neg_half_inv_lt_half_inv hτ hT
  have haP : a + P = 1 / (τ * T) / 2 := by dsimp [a, P]; ring
  have hG_mem : MemLp (AddCircle.liftIoc P a H) 2 (AddCircle.haarAddCircle (T := P)) :=
    (hH_L2.restrict (Ioc a (a + P))).memLp_liftIoc.haarAddCircle
  let G : Lp ℂ 2 (AddCircle.haarAddCircle (T := P)) := hG_mem.toLp (AddCircle.liftIoc P a H)
  have hG_coeff (m : ℤ) : fourierCoeff G m = ((τ * T : ℝ) : ℂ) * h (((-m : ℤ) : ℝ) * (τ * T)) := by
    rw [fourierCoeff_congr_ae hG_mem.coeFn_toLp, fourierCoeff_liftIoc_eq, hh]
    have hcongr : fourierCoeffOn hab H m = fourierCoeffOn hab' H m := by
      rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, haP]
    rw [hcongr]
    exact fourierCoeffOn_spectrum_eq_sample hτ hT hW hH_supp m
  let Wt : ℝ → ℂ := fun f ↦
    starRingEnd ℂ (V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)))
  have hWt_L2 : MemLp Wt 2 volume := by
    have hcont : Continuous (fun f : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))) :=
      Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    refine hV_L2.norm.mono'
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (hV_L2.aestronglyMeasurable.mul hcont.aestronglyMeasurable))
      (.of_forall fun f ↦ ?_)
    dsimp [Wt]
    rw [Complex.norm_conj, norm_mul, norm_fourierInv_phase, mul_one]
  have hΨ₁_mem : MemLp (AddCircle.liftIoc P (-P) Wt) 2 (AddCircle.haarAddCircle (T := P)) :=
    (hWt_L2.restrict (Ioc (-P) (-P + P))).memLp_liftIoc.haarAddCircle
  have hΨ₂_mem : MemLp (AddCircle.liftIoc P 0 Wt) 2 (AddCircle.haarAddCircle (T := P)) :=
    (hWt_L2.restrict (Ioc 0 (0 + P))).memLp_liftIoc.haarAddCircle
  let Ψ₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := P)) := hΨ₁_mem.toLp _
  let Ψ₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := P)) := hΨ₂_mem.toLp _
  let Λ : Lp ℂ 2 (AddCircle.haarAddCircle (T := P)) →L[ℂ] ℂ :=
    ((P : ℂ) / C₀) • (innerSL ℂ Ψ₁ + innerSL ℂ Ψ₂)
  have hinner_lift (x₀ : ℝ)
      (hΨ : MemLp (AddCircle.liftIoc P x₀ Wt) 2 (AddCircle.haarAddCircle (T := P)))
      (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := P))) (fc : AddCircle P → ℂ)
      (hF : ∀ᵐ x ∂AddCircle.haarAddCircle (T := P), F x = fc x) :
      inner ℂ (hΨ.toLp (AddCircle.liftIoc P x₀ Wt)) F =
        (P⁻¹ : ℝ) • ∫ f in x₀..(x₀ + P),
          V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
            fc (f : AddCircle P) := by
    rw [MeasureTheory.L2.inner_def]
    have hae :
        (fun x : AddCircle P ↦
          inner ℂ ((hΨ.toLp (AddCircle.liftIoc P x₀ Wt)) x) (F x)) =ᵐ[AddCircle.haarAddCircle]
        AddCircle.liftIoc P x₀ (fun f : ℝ ↦
          V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
            fc (f : AddCircle P)) := by
      filter_upwards [hΨ.coeFn_toLp, hF] with x hx hFx
      rw [hx, hFx, RCLike.inner_apply']
      dsimp [AddCircle.liftIoc, Wt]
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, AddCircle.coe_equivIoc]
    rw [integral_congr_ae hae, AddCircle.integral_haarAddCircle,
      AddCircle.integral_liftIoc_eq_intervalIntegral]
  have hΛ_eval (F : Lp ℂ 2 (AddCircle.haarAddCircle (T := P))) (fc : AddCircle P → ℂ)
      (hF : ∀ᵐ x ∂AddCircle.haarAddCircle (T := P), F x = fc x)
      (hint₁ : IntervalIntegrable (fun f : ℝ ↦
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          fc (f : AddCircle P)) volume (-P) 0)
      (hint₂ : IntervalIntegrable (fun f : ℝ ↦
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          fc (f : AddCircle P)) volume 0 P) :
      Λ F = (1 / C₀) * ∫ f in (-P)..P,
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          fc (f : AddCircle P) := by
    have hsum_int :
        (∫ f in (-P)..(-P + P),
            V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
              fc (f : AddCircle P)) +
          (∫ f in (0 : ℝ)..(0 + P),
            V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
              fc (f : AddCircle P)) =
        ∫ f in (-P)..P,
          V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
            fc (f : AddCircle P) := by
      rw [neg_add_cancel, zero_add]
      exact intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂
    change ((P : ℂ) / C₀) * (inner ℂ Ψ₁ F + inner ℂ Ψ₂ F) = _
    rw [hinner_lift (-P) hΨ₁_mem F fc hF, hinner_lift 0 hΨ₂_mem F fc hF, ← smul_add,
      hsum_int, real_smul]
    set I_val := ∫ f in (-P)..P,
      V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) * fc (f : AddCircle P)
    have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
    push_cast
    field_simp [hPc, hC₀]
  have hV_int : Integrable V volume := hV.integrable_of_memLp hV_L2
  have hseries := (Equiv.neg ℤ).hasSum_iff.mpr (Λ.hasSum (hasSum_fourier_series_L2 G))
  have hPW_lt_P : 1 / (τ * T) - W < P := by dsimp [P]; linarith
  have hΛ_mode (n : ℤ) :
      Λ (fourierCoeff G (-n) • fourierLp (T := P) 2 (-n)) =
        pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T)) := by
    rw [map_smul, smul_eq_mul, hG_coeff (-n), neg_neg]
    have hint_mode : Integrable (fun f : ℝ ↦
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          fourier (-n) (f : AddCircle P)) volume := by
      refine hV_int.norm.mono' ?_ (.of_forall fun f ↦ ?_)
      · exact (hV_int.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (((continuous_const.mul Complex.continuous_ofReal).mul
              continuous_const))).aestronglyMeasurable).mul
          (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' P)).aestronglyMeasurable)
      · rw [norm_mul, norm_mul, norm_fourierInv_phase, fourier_apply, Circle.norm_coe,
          mul_one, mul_one]
    rw [hΛ_eval (fourierLp (T := P) 2 (-n)) (fourier (-n)) (coeFn_fourierLp 2 (-n))
      hint_mode.intervalIntegrable hint_mode.intervalIntegrable]
    have hnegP_le_P : -P ≤ P := by linarith
    rw [intervalIntegral.integral_of_le hnegP_le_P, ← integral_indicator measurableSet_Ioc]
    have hint_eq :
        (∫ f : ℝ, (Ioc (-P) P).indicator (fun f : ℝ ↦
          V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
            fourier (-n) (f : AddCircle P)) f) =
        v (t - (n : ℝ) * (τ * T)) := by
      rw [hv, fourierInv_real_apply]
      refine integral_congr_ae (.of_forall fun f ↦ ?_)
      by_cases hf : f ∈ Ioc (-P) P
      · rw [Set.indicator_of_mem hf]
        have hph : (fourier (-n) (f : AddCircle P) : ℂ) =
            Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ))) := by
          rw [fourier_coe_apply]
          congr 1
          dsimp [P]
          push_cast
          have hτTc : ((τ * T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτT.ne'
          field_simp [hτTc]
        rw [hph, mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      · rw [Set.indicator_of_notMem hf]
        have habs : 1 / (τ * T) - W < |f| := by
          rw [mem_Ioc] at hf; push Not at hf
          by_cases h1 : -P < f
          · have h2 := hf h1
            rw [abs_of_pos (lt_trans hP h2)]; linarith
          · push Not at h1
            rw [abs_of_neg (lt_of_le_of_lt h1 (neg_lt_zero.mpr hP))]; linarith
        dsimp only
        rw [hV.eq_zero_of_lt_abs habs, zero_mul]
    rw [hint_eq, pulseSampleCoeff_def]
    ring
  have hΛ_G : Λ G = h t := by
    have hHV_eq_ae :
        (fun f : ℝ ↦
          (Ioc (-P) P).indicator (fun f : ℝ ↦
            V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
              AddCircle.liftIoc P a H (f : AddCircle P)) f) =ᵐ[volume]
        (fun f : ℝ ↦ H f * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))) := by
      have hnull : volume ({-(P - W), P - W} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with f hf_end
      have hW_lt_half : W < P / 2 := by
        dsimp [P]; calc W < 1 / (2 * (τ * T)) := hW
          _ = 1 / (τ * T) / 2 := by ring
      by_cases hf : f ∈ Ioc (-P) P
      · rw [Set.indicator_of_mem hf]
        by_cases hmid : f ∈ Ioc a (a + P)
        · rw [AddCircle.liftIoc_coe_apply hmid]; ring
        · rw [mem_Ioc] at hmid; push Not at hmid
          by_cases hfa : a < f
          · have hfb : a + P < f := hmid hfa
            by_cases hfw : P - W < f
            · have habs : 1 / (τ * T) - W < |f| := by
                rw [abs_of_pos (lt_trans (by dsimp [a]; linarith) hfb)]
                dsimp [P] at hfw; exact hfw
              rw [hV.eq_zero_of_lt_abs habs]; ring
            · push Not at hfw
              have hne : f ≠ P - W := fun heq ↦ hf_end (by simp [heq])
              have hlt : f < P - W := lt_of_le_of_ne hfw hne
              have hshift_mem : f - P ∈ Ioc a (a + P) := by
                rw [mem_Ioc]; dsimp [a] at hfb ⊢; constructor <;> linarith [hf.2]
              have hper : ((f : ℝ) : AddCircle P) = ((f - P : ℝ) : AddCircle P) := by
                have := AddCircle.coe_add_period P (f - P)
                rwa [sub_add_cancel] at this
              rw [hper, AddCircle.liftIoc_coe_apply hshift_mem]
              have habs1 : W < |f - P| := by
                rw [abs_of_neg (by linarith [hf.2])]; linarith
              have habs2 : W < |f| := by
                rw [abs_of_pos (lt_trans (by dsimp [a]; linarith) hfb)]
                dsimp [a] at hfb; linarith
              rw [hH_supp (f - P) habs1, hH_supp f habs2]; ring
          · push Not at hfa
            by_cases hfw : f < -(P - W)
            · have habs : 1 / (τ * T) - W < |f| := by
                rw [abs_of_neg (lt_of_le_of_lt hfa (by dsimp [a]; linarith))]
                dsimp [P] at hfw; linarith
              rw [hV.eq_zero_of_lt_abs habs]; ring
            · push Not at hfw
              have hne : f ≠ -(P - W) := fun heq ↦ hf_end (by simp [heq])
              have hgt : -(P - W) < f := lt_of_le_of_ne hfw hne.symm
              have hshift_mem : f + P ∈ Ioc a (a + P) := by
                rw [mem_Ioc]; dsimp [a] at hfa ⊢; constructor <;> linarith [hf.1]
              have hper : ((f : ℝ) : AddCircle P) = ((f + P : ℝ) : AddCircle P) :=
                (AddCircle.coe_add_period P f).symm
              rw [hper, AddCircle.liftIoc_coe_apply hshift_mem]
              have habs1 : W < |f + P| := by
                rw [abs_of_pos (by linarith)]; linarith
              have habs2 : W < |f| := by
                rw [abs_of_neg (lt_of_le_of_lt hfa (by dsimp [a]; linarith))]
                dsimp [a] at hfa; linarith
              rw [hH_supp (f + P) habs1, hH_supp f habs2]; ring
      · rw [Set.indicator_of_notMem hf]
        have habs : 1 / (τ * T) - W < |f| := by
          rw [mem_Ioc] at hf; push Not at hf
          by_cases h1 : -P < f
          · have h2 := hf h1
            rw [abs_of_pos (lt_trans hP h2)]; linarith
          · push Not at h1
            rw [abs_of_neg (lt_of_le_of_lt h1 (neg_lt_zero.mpr hP))]; linarith
        rw [hV.eq_zero_of_lt_abs habs, mul_zero, zero_mul]
    have hHV_int : Integrable (fun f : ℝ ↦
        H f * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))) volume := by
      have hHV_L1 : Integrable (fun f : ℝ ↦ H f * V f) volume := hH_L2.integrable_mul hV_L2
      refine hHV_L1.norm.mono'
        (hHV_L1.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            (((continuous_const.mul Complex.continuous_ofReal).mul
              continuous_const))).aestronglyMeasurable)
        (.of_forall fun f ↦ by rw [norm_mul, norm_fourierInv_phase, mul_one])
    have hind_int : Integrable (fun f : ℝ ↦
        (Ioc (-P) P).indicator (fun f : ℝ ↦
          V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
            AddCircle.liftIoc P a H (f : AddCircle P)) f) volume :=
      hHV_int.congr hHV_eq_ae.symm
    have hint_on : IntegrableOn (fun f : ℝ ↦
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          AddCircle.liftIoc P a H (f : AddCircle P)) (Ioc (-P) P) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mp hind_int
    have hint₁ : IntervalIntegrable (fun f : ℝ ↦
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          AddCircle.liftIoc P a H (f : AddCircle P)) volume (-P) 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact hint_on.mono_set (Ioc_subset_Ioc_right hP.le)
    have hint₂ : IntervalIntegrable (fun f : ℝ ↦
        V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) *
          AddCircle.liftIoc P a H (f : AddCircle P)) volume 0 P := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hP.le]
      exact hint_on.mono_set (Ioc_subset_Ioc_left (by linarith))
    rw [hΛ_eval G (AddCircle.liftIoc P a H) hG_mem.coeFn_toLp hint₁ hint₂,
      intervalIntegral.integral_of_le (by linarith : -P ≤ P),
      ← integral_indicator measurableSet_Ioc, integral_congr_ae hHV_eq_ae,
      ← pulse_eq_inv_const_mul_integral_mul_spectrum hC₀ hH_supp hV hh t]
  rw [← hΛ_G]
  refine hseries.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  exact (hΛ_mode n).symm

/-- **Exact shift-orthonormal pulse expansion**: for a $T$-shift-orthonormal pulse
$h = \mathcal{F}^{-1} H$ ($H \in L^2(\mathbb{R})$) bandlimited to $W < \frac{1}{2\tau T}$ and a
$\tau T$-shift-orthonormal basis pulse $v = \mathcal{F}^{-1} V$ ($V \in L^2(\mathbb{R})$)
satisfying `HasFlatPassbandSpectrum τ T W C₀ V`, the series
$\sum_{n \in \mathbb{Z}} h_n v(t - n\tau T)$ with $h_n = \frac{\tau T}{C_0} h(n\tau T)$ converges
to $h(t)$ for every $t \in \mathbb{R}$. -/
theorem hasSum_pulse_of_shiftOrthonormal {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} {H V h v : ℝ → ℂ}
    (hh_orth : IsShiftOrthonormal T h) (hH_L2 : MemLp H 2 volume)
    (hH_supp : IsBandLimitedSpectrum W H)
    (hv_orth : IsShiftOrthonormal (τ * T) v) (hV_L2 : MemLp V 2 volume)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V)
    (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V) (t : ℝ) :
    HasSum (fun n : ℤ ↦ pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T))) (h t) := by
  have hW_pos : 0 < W := by
    by_contra hW_nonpos
    push Not at hW_nonpos
    have hH_ae : H =ᵐ[volume] 0 := by
      have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      filter_upwards [compl_mem_ae_iff.mpr hnull] with f hf
      exact hH_supp f (lt_of_le_of_lt hW_nonpos (abs_pos.mpr hf))
    have hh_zero (s : ℝ) : h s = 0 := by
      rw [hh, fourierInv_real_apply]
      refine (integral_congr_ae ?_).trans (MeasureTheory.integral_zero ℝ ℂ)
      filter_upwards [hH_ae] with f hf
      simp [hf]
    have h0 := hh_orth 0 0
    simp [hh_zero] at h0
  have hC₀ : C₀ ≠ 0 :=
    passband_const_ne_zero_of_shiftOrthonormal hτ hT hW_pos hW hv_orth hV_L2 hV hv
  exact hasSum_pulseSampleCoeff_mul_shift_of_memLp hτ hT hW hC₀ hH_L2 hH_supp hV_L2 hV hh hv t

/-- `tsum` form of `hasSum_pulse_of_shiftOrthonormal`:
$$h(t) = \sum_{n \in \mathbb{Z}} h_n\, v(t - n\tau T), \qquad
  h_n = \frac{\tau T}{C_0} h(n\tau T).$$ -/
theorem pulse_eq_tsum_of_shiftOrthonormal {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} {H V h v : ℝ → ℂ}
    (hh_orth : IsShiftOrthonormal T h) (hH_L2 : MemLp H 2 volume)
    (hH_supp : IsBandLimitedSpectrum W H)
    (hv_orth : IsShiftOrthonormal (τ * T) v) (hV_L2 : MemLp V 2 volume)
    (hV : HasFlatPassbandSpectrum τ T W C₀ V)
    (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V) (t : ℝ) :
    h t = ∑' n : ℤ, pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T)) :=
  (hasSum_pulse_of_shiftOrthonormal hτ hT hW hh_orth hH_L2 hH_supp hv_orth hV_L2 hV
    hh hv t).tsum_eq.symm

/-- Smooth/summable pulse expansion via direct discrete-time Fourier series substitution: if
$h = \mathcal{F}^{-1} H$ has continuous spectrum $H$ bandlimited to $W < \frac{1}{2\tau T}$ and
summable $\tau T$-samples, and $v = \mathcal{F}^{-1} V$ has integrable spectrum $V$ satisfying
`HasFlatPassbandSpectrum τ T W C₀ V` with $C_0 \ne 0$, then
$\sum_{n \in \mathbb{Z}} h_n v(t - n\tau T) = h(t)$. -/
theorem hasSum_pulseSampleCoeff_mul_shift {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} (hC₀ : C₀ ≠ 0) {H V h v : ℝ → ℂ}
    (hH_cont : Continuous H) (hH_supp : IsBandLimitedSpectrum W H)
    (hV_int : Integrable V volume) (hV : HasFlatPassbandSpectrum τ T W C₀ V)
    (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V)
    (h_sum : Summable (fun n : ℤ ↦ h ((n : ℝ) * (τ * T)))) (t : ℝ) :
    HasSum (fun n : ℤ ↦ pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T))) (h t) := by
  let F : ℤ → ℝ → ℂ := fun n f ↦
    pulseSampleCoeff τ T C₀ h n *
      (V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * ((t - (n : ℝ) * (τ * T) : ℝ) : ℂ)))
  have hF_int (n : ℤ) : Integrable (F n) volume := by
    have hV_exp : Integrable
        (fun f : ℝ ↦
          V f *
            Complex.exp
              (2 * Real.pi * Complex.I * (f : ℂ) * ((t - (n : ℝ) * (τ * T) : ℝ) : ℂ)))
        volume := by
      refine hV_int.norm.mono'
        (hV_int.aestronglyMeasurable.mul
          (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul
              continuous_const)).aestronglyMeasurable)
        (.of_forall fun f ↦ ?_)
      rw [norm_mul, norm_fourierInv_phase, mul_one]
    exact hV_exp.const_mul (pulseSampleCoeff τ T C₀ h n)
  have hF_norm_sum : Summable (fun n : ℤ ↦ ∫ f : ℝ, ‖F n f‖) := by
    have hnorm_eq : (fun n : ℤ ↦ ∫ f : ℝ, ‖F n f‖) =
        fun n : ℤ ↦ ‖pulseSampleCoeff τ T C₀ h n‖ * ∫ f : ℝ, ‖V f‖ := by
      ext n
      dsimp only [F]
      simp_rw [norm_mul, norm_fourierInv_phase, mul_one]
      exact integral_const_mul ‖pulseSampleCoeff τ T C₀ h n‖ (fun f ↦ ‖V f‖)
    rw [hnorm_eq]
    exact (summable_pulseSampleCoeff τ T C₀ h_sum).norm.mul_right (∫ f : ℝ, ‖V f‖)
  have hF_pt (f : ℝ) :
      HasSum (fun n : ℤ ↦ F n f)
        (1 / C₀ * (H f * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)))) := by
    by_cases hf : |f| ≤ 1 / (τ * T) - W
    · have hdtft := hasSum_sampledPulseDTFT_eq hτ hT hW hH_cont hH_supp hh h_sum hf
      have hmul := hdtft.mul_right
        ((1 / C₀) * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)))
      have htarget :
          H f * (1 / C₀ * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))) =
            1 / C₀ * (H f * V f * Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ))) := by
        ring
      rw [htarget] at hmul
      refine hmul.congr_fun fun n ↦ ?_
      dsimp only [F]
      have hexp :
          Complex.exp
              (2 * Real.pi * Complex.I * (f : ℂ) * ((t - (n : ℝ) * (τ * T) : ℝ) : ℂ)) =
            Complex.exp (-(2 * Real.pi * Complex.I * (f : ℂ) * (n : ℂ) * ((τ * T : ℝ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (f : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [pulseSampleCoeff_def, hexp]
      ring
    · push Not at hf
      have hV0 : V f = 0 := hV.eq_zero_of_lt_abs hf
      have hFn0 : (fun n : ℤ ↦ F n f) = 0 := by ext n; simp [F, hV0]
      rw [hFn0, hV0, mul_zero, zero_mul, mul_zero]
      exact hasSum_zero
  have hint_sum := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have htsum_eq : (∫ f : ℝ, ∑' n : ℤ, F n f) = h t := by
    rw [pulse_eq_inv_const_mul_integral_mul_spectrum hC₀ hH_supp hV hh t,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun f ↦ (hF_pt f).tsum_eq)
  rw [← htsum_eq]
  refine hint_sum.congr_fun fun n ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, hv, fourierInv_real_apply]

/-- `tsum` form of `hasSum_pulseSampleCoeff_mul_shift`. -/
theorem pulse_eq_tsum_pulseSampleCoeff_mul_shift {τ T W : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hW : W < 1 / (2 * (τ * T))) {C₀ : ℂ} (hC₀ : C₀ ≠ 0) {H V h v : ℝ → ℂ}
    (hH_cont : Continuous H) (hH_supp : IsBandLimitedSpectrum W H)
    (hV_int : Integrable V volume) (hV : HasFlatPassbandSpectrum τ T W C₀ V)
    (hh : h = 𝓕⁻ H) (hv : v = 𝓕⁻ V)
    (h_sum : Summable (fun n : ℤ ↦ h ((n : ℝ) * (τ * T)))) (t : ℝ) :
    h t = ∑' n : ℤ, pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T)) :=
  (hasSum_pulseSampleCoeff_mul_shift hτ hT hW hC₀ hH_cont hH_supp hV_int hV
    hh hv h_sum t).tsum_eq.symm

/-! ### 4. Root-Raised-Cosine Operation Region and Concrete Regimes -/

/-- One-sided bandwidth $W = \frac{1 + \beta_h}{2T}$ of a $T$-orthogonal root-raised-cosine pulse
with symbol duration $T$ and roll-off factor $\beta_h$. -/
def rrcBandwidth (T β_h : ℝ) : ℝ :=
  (1 + β_h) / (2 * T)

theorem rrcBandwidth_def (T β_h : ℝ) : rrcBandwidth T β_h = (1 + β_h) / (2 * T) := by rfl

@[simp, grind =]
theorem rrcBandwidth_apply (T β_h : ℝ) : rrcBandwidth T β_h = (1 + β_h) / (2 * T) := by rfl

/-- For symbol duration $T > 0$, time-acceleration factor $\tau > 0$, and roll-off factor
$\beta_h > -1$ ($1 + \beta_h > 0$), the bandwidth condition $W < \frac{1}{2\tau T}$ for
$W = \frac{1 + \beta_h}{2T}$ is equivalent to the FTN operation-region inequality
$\tau < \frac{1}{1 + \beta_h}$. -/
theorem rrcBandwidth_lt_nyquist_iff_tau_lt {τ T β_h : ℝ} (hτ : 0 < τ) (hT : 0 < T)
    (hβ : 0 < 1 + β_h) :
    rrcBandwidth T β_h < 1 / (2 * (τ * T)) ↔ τ < 1 / (1 + β_h) := by
  rw [rrcBandwidth_def, div_lt_div_iff₀ (by positivity) (by positivity), lt_div_iff₀ hβ]
  constructor <;> intro h <;> nlinarith

/-- At roll-off factor $\beta_h = 0.35$, acceleration factor $\tau = 0.6$ satisfies
$\tau < \frac{1}{1 + \beta_h} = \frac{20}{27}$ and lies inside the equivalent-model operation
region. -/
theorem tau_zero_point_six_in_operation_region : (0.6 : ℝ) < 1 / (1 + 0.35) := by norm_num

/-- At roll-off factor $\beta_h = 0.35$, acceleration factor $\tau = 0.74$ satisfies
$\tau < \frac{1}{1 + \beta_h} = \frac{20}{27}$ and lies inside the equivalent-model operation
region. -/
theorem tau_zero_point_seven_four_in_operation_region : (0.74 : ℝ) < 1 / (1 + 0.35) := by norm_num

/-- At roll-off factor $\beta_h = 0.35$, acceleration factor $\tau = 0.9$ violates
$\tau < \frac{1}{1 + \beta_h}$ and lies outside the equivalent-model operation region. -/
theorem tau_zero_point_nine_not_in_operation_region : ¬ ((0.9 : ℝ) < 1 / (1 + 0.35)) := by norm_num

/-- Joint intended-domain non-vacuity witness for `pulse_eq_tsum_of_shiftOrthonormal`: at
$\tau = 1/2$, $T = 1$, $W = 1/2$, and $C_0 = \sqrt{1/2}$, the $T$-shift-orthonormal Nyquist pulse
$h = \mathcal{F}^{-1}(\mathbf{1}_{(-1/2, 1/2)})$ and $\tau T$-shift-orthonormal basis pulse
$v = \mathcal{F}^{-1}(\sqrt{1/2}\,\mathbf{1}_{(-1, 1)})$ jointly satisfy every hypothesis of
`pulse_eq_tsum_of_shiftOrthonormal` with $h(0) = 1 \ne 0$ and $v(0) = \sqrt{2} \ne 0$. -/
theorem exists_shiftOrthonormal_lemma_condition_witness :
    ∃ (τ T W : ℝ) (C₀ : ℂ) (H V h v : ℝ → ℂ),
      0 < τ ∧ τ < 1 ∧ 0 < T ∧ 0 < W ∧ W < 1 / (2 * (τ * T)) ∧
      IsShiftOrthonormal T h ∧ MemLp H 2 volume ∧ IsBandLimitedSpectrum W H ∧
      IsShiftOrthonormal (τ * T) v ∧ MemLp V 2 volume ∧ HasFlatPassbandSpectrum τ T W C₀ V ∧
      h = 𝓕⁻ H ∧ v = 𝓕⁻ V ∧ h 0 ≠ 0 ∧ v 0 ≠ 0 ∧ ‖C₀‖ ^ 2 = τ * T ∧
      ∀ t : ℝ, h t = ∑' n : ℤ, pulseSampleCoeff τ T C₀ h n * v (t - (n : ℝ) * (τ * T)) := by
  let τ : ℝ := 1 / 2
  let T : ℝ := 1
  let W : ℝ := 1 / 2
  let C₀ : ℂ := ((Real.sqrt (τ * T) : ℝ) : ℂ)
  let H : ℝ → ℂ :=
    (Ioo (-(1 / (2 * T))) (1 / (2 * T))).indicator (fun _ ↦ ((Real.sqrt T : ℝ) : ℂ))
  let V : ℝ → ℂ :=
    (Ioo (-(1 / (2 * (τ * T)))) (1 / (2 * (τ * T)))).indicator (fun _ ↦ C₀)
  let h : ℝ → ℂ := 𝓕⁻ H
  let v : ℝ → ℂ := 𝓕⁻ V
  have hτ : 0 < τ := by norm_num [τ]
  have hτ1 : τ < 1 := by norm_num [τ]
  have hT : 0 < T := by norm_num [T]
  have hW_pos : 0 < W := by norm_num [W]
  have hW : W < 1 / (2 * (τ * T)) := by norm_num [W, τ, T]
  have hh_orth : IsShiftOrthonormal T h := isShiftOrthonormal_fourierInv_indicator hT
  have hv_orth : IsShiftOrthonormal (τ * T) v :=
    isShiftOrthonormal_fourierInv_indicator (mul_pos hτ hT)
  have hH_L2 : MemLp H 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet
      (((Real.sqrt T : ℝ) : ℂ)) (Or.inr measure_Ioo_lt_top.ne)
  have hV_L2 : MemLp V 2 volume :=
    memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet C₀ (Or.inr measure_Ioo_lt_top.ne)
  have hH_supp : IsBandLimitedSpectrum W H := by
    intro f hf
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    have habs : |f| < 1 / 2 := by simpa [T] using abs_lt.mpr hmem
    dsimp [W] at hf; linarith
  have hV_flat : HasFlatPassbandSpectrum τ T W C₀ V := by
    refine ⟨fun f hf ↦ Set.indicator_of_mem ?_ _,
      fun f hf ↦ Set.indicator_of_notMem (fun hm ↦ ?_) _⟩
    · rw [abs_lt] at hf; dsimp [τ, T, W] at hf ⊢; constructor <;> linarith
    · have habs : |f| < 1 := by simpa [τ, T] using abs_lt.mpr hm
      dsimp [τ, T, W] at hf; linarith
  have hh0 : h 0 ≠ 0 := by
    have heq : h 0 = 1 := by
      dsimp [h, H, T]
      rw [fourierInv_real_apply]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Real.sqrt_one,
        Complex.ofReal_one]
      rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const,
        Real.volume_real_Ioo]
      norm_num
    rw [heq]; exact one_ne_zero
  have hv0 : v 0 ≠ 0 := by
    have hsqrt_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have heq : v 0 = (2 : ℂ) * ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by
      dsimp [v, V, C₀, τ, T]
      rw [fourierInv_real_apply]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      rw [MeasureTheory.integral_indicator measurableSet_Ioo, setIntegral_const,
        Real.volume_real_Ioo, Complex.real_smul]
      norm_num
    rw [heq]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')
  exact ⟨τ, T, W, C₀, H, V, h, v, hτ, hτ1, hT, hW_pos, hW, hh_orth, hH_L2, hH_supp,
    hv_orth, hV_L2, hV_flat, rfl, rfl, hh0, hv0,
    norm_sq_passband_const_of_shiftOrthonormal hτ hT hW_pos hW hv_orth hV_L2 hV_flat rfl,
    pulse_eq_tsum_of_shiftOrthonormal hτ hT hW hh_orth hH_L2 hH_supp hv_orth hV_L2 hV_flat
      rfl rfl⟩

end Papers.arxiv_2204_07569
