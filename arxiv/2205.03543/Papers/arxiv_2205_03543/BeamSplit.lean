module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, Zhaocheng Wang,
   Shidong Zhou, Ning Ge, "Near-Field Rainbow: Wideband Beam Training for XL-MIMO",
   arXiv:2205.03543 (v1), https://arxiv.org/abs/2205.03543. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2205_03543.ChannelModel
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Near-Field Beam Split and Time-Delay Controllable Beam Split

This module formalizes the phase-shifter (PS) near-field beam split analysis of Section II-B
and the far-field and near-field controllable beam split mechanisms of Section III in Cui, Dai,
Wang, Zhou, and Ge (`arXiv:2205.03543v1`).

## Main declarations

- `psBeamformerVec`, `arrayGainInner`, `ps_arrayGain_eq`: frequency-independent PS beamfocusing
  vector $\mathbf{w}_{\mathrm{PS}} = \mathbf{b}_c^*(\theta_0, \alpha_0)$ and array gain
  $|\mathbf{w}_{\mathrm{PS}}^T \mathbf{b}_m(\theta, \alpha)| = G(k_m\theta - k_c\theta_0,
  k_m\alpha - k_c\alpha_0)$.
- `lemma1_ps_beam_split`: characterization of the focused location $(\theta_m, r_m)$ of a PS
  beamformer at subcarrier frequency $f_m$, satisfying $\theta_m = \theta_0 / \eta_m$,
  $\alpha_m = \alpha_0 / \eta_m$, and $r_m = r_0 (\eta_m - \theta_0^2 / \eta_m)/(1 - \theta_0^2)$.
- `tdBeamformerVec`, `td_arrayGain_eq`, `td_beam_split_elimination`: time-delay (TD)
  beamfocusing vector $\mathbf{w}_m(\theta', \alpha')$, array gain formula, and elimination of
  near-field beam split when $(\theta', \alpha') = (\theta_0, \alpha_0)$.
- `arrayGainFn_zero_snd_eq_dirichlet`, `farField_controllable_beam_split`: far-field Dirichlet
  kernel $G(x, 0)$ and controllable far-field beam split $\theta_m = \theta' + 2p / \eta_m$.
- `lemma2_nearField_controllable_beam_split`, `lemma2_distance_rainbow_example`: near-field
  controllable beam split under abnormal delay parameters ($\theta' \notin [-1, 1]$ or
  $\alpha' < 0$), showing $\theta_m = \theta' + 2p/\eta_m$, $\alpha_m = \alpha' + 2q/(d\eta_m)$,
  and non-vanishing shift $(p, q) \neq (0, 0)$.

## Source correspondence

- `NF_BT_single.tex`, Section II-B, Section III-A, and Section III-B.

## Formalization Notes

- None for Sections II-B and III.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03543

/-- Frequency-independent phase-shifter (PS) beamfocusing vector
$\mathbf{w}_{\mathrm{PS}} = \mathbf{b}_c^*(\theta_0, \alpha_0)$ aligned at central wavenumber
$k_c$. -/
def psBeamformerVec (N : ℕ) (kc d theta0 alpha0 : ℝ) (n : ℤ) : ℂ :=
  starRingEnd ℂ (fresnelResponseVec N kc d theta0 alpha0 n)

/-- Unfolding lemma for `psBeamformerVec`. -/
theorem psBeamformerVec_def (N : ℕ) (kc d theta0 alpha0 : ℝ) (n : ℤ) :
    psBeamformerVec N kc d theta0 alpha0 n =
      starRingEnd ℂ (fresnelResponseVec N kc d theta0 alpha0 n) := by
  unfold psBeamformerVec
  rfl

/-- Array gain magnitude $|\mathbf{w}^T \mathbf{b}| = \left|\sum_{n=-N}^{N} w_n b_n\right|$
for a beamforming vector $\mathbf{w}$ and array response vector $\mathbf{b}$. -/
def arrayGainInner (N : ℕ) (w b : ℤ → ℂ) : ℝ :=
  ‖∑ n ∈ ulaIndices N, w n * b n‖

/-- Unfolding lemma for `arrayGainInner`. -/
theorem arrayGainInner_def (N : ℕ) (w b : ℤ → ℂ) :
    arrayGainInner N w b = ‖∑ n ∈ ulaIndices N, w n * b n‖ := by
  unfold arrayGainInner
  rfl

/-- Exact array gain formula for the PS beamformer:
$|\mathbf{w}_{\mathrm{PS}}^T \mathbf{b}_m(\theta, \alpha)| =
G(k_m\theta - k_c\theta_0, k_m\alpha - k_c\alpha_0)$. -/
theorem ps_arrayGain_eq (N : ℕ) (kc km d theta0 alpha0 theta alpha : ℝ) :
    arrayGainInner N (psBeamformerVec N kc d theta0 alpha0)
        (fresnelResponseVec N km d theta alpha) =
      arrayGainFn N d (km * theta - kc * theta0) (km * alpha - kc * alpha0) := by
  rw [arrayGainInner_def, arrayGainFn_def]
  have hsum :
      ∑ n ∈ ulaIndices N,
          psBeamformerVec N kc d theta0 alpha0 n * fresnelResponseVec N km d theta alpha n =
        ((1 / (ulaCount N : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ ulaIndices N,
            Complex.exp
              (Complex.I *
                (((n : ℝ) * d * (km * theta - kc * theta0) -
                    ((n : ℝ) * d) ^ 2 * (km * alpha - kc * alpha0) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [psBeamformerVec_def, fresnelResponseVec_def, fresnelResponseVec_def]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_conj]
    have hreal :
        (1 / Real.sqrt (ulaCount N : ℝ)) * (1 / Real.sqrt (ulaCount N : ℝ)) =
          1 / (ulaCount N : ℝ) := by
      have hsq : Real.sqrt (ulaCount N : ℝ) * Real.sqrt (ulaCount N : ℝ) = (ulaCount N : ℝ) :=
        Real.mul_self_sqrt (ulaCount_pos N).le
      calc
        (1 / Real.sqrt (ulaCount N : ℝ)) * (1 / Real.sqrt (ulaCount N : ℝ)) =
            1 / (Real.sqrt (ulaCount N : ℝ) * Real.sqrt (ulaCount N : ℝ)) := by ring
        _ = 1 / (ulaCount N : ℝ) := by rw [hsq]
    have hexp :
        -Complex.I * ((kc * ((n : ℝ) * d * theta0 - ((n : ℝ) * d) ^ 2 * alpha0) : ℝ) : ℂ) +
            Complex.I * ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ) =
          Complex.I *
            (((n : ℝ) * d * (km * theta - kc * theta0) -
                ((n : ℝ) * d) ^ 2 * (km * alpha - kc * alpha0) : ℝ) : ℂ) := by
      push_cast
      ring
    calc
      ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (-Complex.I *
                ((kc * ((n : ℝ) * d * theta0 - ((n : ℝ) * d) ^ 2 * alpha0) : ℝ) : ℂ)) *
          (((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I *
                ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ))) =
        (((1 / Real.sqrt (ulaCount N : ℝ)) * (1 / Real.sqrt (ulaCount N : ℝ)) : ℝ) : ℂ) *
          (Complex.exp
              (-Complex.I *
                ((kc * ((n : ℝ) * d * theta0 - ((n : ℝ) * d) ^ 2 * alpha0) : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I *
                ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ))) := by
        push_cast
        ring
      _ = ((1 / (ulaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I *
                (((n : ℝ) * d * (km * theta - kc * theta0) -
                    ((n : ℝ) * d) ^ 2 * (km * alpha - kc * alpha0) : ℝ) : ℂ)) := by
        rw [hreal, ← Complex.exp_add, hexp]
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma wavenumber_ne_zero_aux {f c : ℝ} (hf : f ≠ 0) (hc : c ≠ 0) :
    wavenumber f c ≠ 0 := by
  rw [wavenumber_def]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) hc

private lemma halfWavelengthSpacing_ne_zero_aux {c fc : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) :
    halfWavelengthSpacing c fc ≠ 0 := by
  rw [halfWavelengthSpacing_def, wavelength_def]
  exact div_ne_zero (div_ne_zero hc hfc) two_ne_zero

private lemma freqRatio_ne_zero_aux {fm fc : ℝ} (hfm : fm ≠ 0) (hfc : fc ≠ 0) :
    freqRatio fm fc ≠ 0 := by
  rw [freqRatio_def]
  exact div_ne_zero hfm hfc

/-- Near-field beam split characterization for a phase-shifter beamformer:
the beam at frequency $f_m$ generated by $\mathbf{w}_{\mathrm{PS}} = \mathbf{b}_c^*(\theta_0,
\alpha_0)$ attains the global maximum array gain $1$ at $(\theta_m, \alpha_m)$ satisfying
$\theta_m = (k_c / k_m)\theta_0 = (f_c / f_m)\theta_0 = \theta_0 / \eta_m$ and
$\alpha_m = (k_c / k_m)\alpha_0 = (f_c / f_m)\alpha_0 = \alpha_0 / \eta_m$, with focal
distance $r_m = r_0 (\eta_m - \theta_0^2 / \eta_m) / (1 - \theta_0^2)$. -/
theorem lemma1_ps_beam_split (N : ℕ) {c fc fm d theta0 r0 : ℝ}
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hfm : fm ≠ 0) (hr0 : r0 ≠ 0) (htheta0 : 1 - theta0 ^ 2 ≠ 0) :
    let kc := wavenumber fc c
    let km := wavenumber fm c
    let etam := freqRatio fm fc
    let alpha0 := distanceRing theta0 r0
    let thetam := (kc / km) * theta0
    let alpham := (kc / km) * alpha0
    thetam = (fc / fm) * theta0 ∧
      thetam = theta0 / etam ∧
      alpham = (fc / fm) * alpha0 ∧
      alpham = alpha0 / etam ∧
      arrayGainInner N (psBeamformerVec N kc d theta0 alpha0)
        (fresnelResponseVec N km d thetam alpham) = 1 ∧
      (∀ theta alpha : ℝ,
        arrayGainInner N (psBeamformerVec N kc d theta0 alpha0)
          (fresnelResponseVec N km d theta alpha) ≤ 1) ∧
      ringRadius thetam alpham = r0 * (etam - theta0 ^ 2 / etam) / (1 - theta0 ^ 2) := by
  intro kc km etam alpha0 thetam alpham
  have hkm : km ≠ 0 := wavenumber_ne_zero_aux hfm hc
  have hetam : etam ≠ 0 := freqRatio_ne_zero_aux hfm hfc
  have hratio : kc / km = etam⁻¹ :=
    wavenumber_ratio_eq_inv_freqRatio hc hfc hfm
  have htheta_freq : thetam = (fc / fm) * theta0 := by
    dsimp only [thetam]
    rw [hratio, show etam = freqRatio fm fc from rfl, freqRatio_def, inv_div]
  have htheta_eta : thetam = theta0 / etam := by
    dsimp only [thetam]
    rw [hratio, div_eq_mul_inv, mul_comm]
  have halpha_freq : alpham = (fc / fm) * alpha0 := by
    dsimp only [alpham]
    rw [hratio, show etam = freqRatio fm fc from rfl, freqRatio_def, inv_div]
  have halpha_eta : alpham = alpha0 / etam := by
    dsimp only [alpham]
    rw [hratio, div_eq_mul_inv, mul_comm]
  have hgain :
      arrayGainInner N (psBeamformerVec N kc d theta0 alpha0)
          (fresnelResponseVec N km d thetam alpham) = 1 := by
    rw [ps_arrayGain_eq]
    have hx : km * thetam - kc * theta0 = 0 := by
      dsimp only [thetam]
      field_simp [hkm]
      ring
    have hy : km * alpham - kc * alpha0 = 0 := by
      dsimp only [alpham]
      field_simp [hkm]
      ring
    rw [hx, hy, arrayGainFn_zero_zero]
  have hub :
      ∀ theta alpha : ℝ,
        arrayGainInner N (psBeamformerVec N kc d theta0 alpha0)
          (fresnelResponseVec N km d theta alpha) ≤ 1 := by
    intro theta alpha
    rw [ps_arrayGain_eq]
    exact arrayGainFn_le_one N d _ _
  have hrm :
      ringRadius thetam alpham = r0 * (etam - theta0 ^ 2 / etam) / (1 - theta0 ^ 2) := by
    rw [ringRadius_def, htheta_eta, halpha_eta,
      show alpha0 = distanceRing theta0 r0 from rfl, distanceRing_def]
    field_simp [hetam, hr0, htheta0]
  exact ⟨htheta_freq, htheta_eta, halpha_freq, halpha_eta, hgain, hub, hrm⟩

/-- Time-delay (TD) beamfocusing vector entry at wavenumber $k_m$:
$[\mathbf{w}_m(\theta', \alpha')]_n
= \frac{1}{\sqrt{N_t}} e^{-j k_m (n d \theta' - n^2 d^2 \alpha')}$. -/
def tdBeamformerVec (N : ℕ) (km d theta' alpha' : ℝ) (n : ℤ) : ℂ :=
  ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((km * ((n : ℝ) * d * theta' - ((n : ℝ) * d) ^ 2 * alpha') : ℝ) : ℂ))

/-- Unfolding lemma for `tdBeamformerVec`. -/
theorem tdBeamformerVec_def (N : ℕ) (km d theta' alpha' : ℝ) (n : ℤ) :
    tdBeamformerVec N km d theta' alpha' n =
      ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (-Complex.I * ((km * ((n : ℝ) * d * theta' - ((n : ℝ) * d) ^ 2 * alpha') : ℝ) : ℂ)) := by
  unfold tdBeamformerVec
  rfl

/-- Exact array gain formula for the TD beamformer:
$|\mathbf{w}_m(\theta', \alpha')^T \mathbf{b}_m(\theta, \alpha)| =
G(k_m(\theta - \theta'), k_m(\alpha - \alpha'))$. -/
theorem td_arrayGain_eq (N : ℕ) (km d theta' alpha' theta alpha : ℝ) :
    arrayGainInner N (tdBeamformerVec N km d theta' alpha')
        (fresnelResponseVec N km d theta alpha) =
      arrayGainFn N d (km * (theta - theta')) (km * (alpha - alpha')) := by
  rw [arrayGainInner_def, arrayGainFn_def]
  have hsum :
      ∑ n ∈ ulaIndices N,
          tdBeamformerVec N km d theta' alpha' n * fresnelResponseVec N km d theta alpha n =
        ((1 / (ulaCount N : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ ulaIndices N,
            Complex.exp
              (Complex.I *
                (((n : ℝ) * d * (km * (theta - theta')) -
                    ((n : ℝ) * d) ^ 2 * (km * (alpha - alpha')) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [tdBeamformerVec_def, fresnelResponseVec_def]
    have hreal :
        (1 / Real.sqrt (ulaCount N : ℝ)) * (1 / Real.sqrt (ulaCount N : ℝ)) =
          1 / (ulaCount N : ℝ) := by
      have hsq : Real.sqrt (ulaCount N : ℝ) * Real.sqrt (ulaCount N : ℝ) = (ulaCount N : ℝ) :=
        Real.mul_self_sqrt (ulaCount_pos N).le
      calc
        (1 / Real.sqrt (ulaCount N : ℝ)) * (1 / Real.sqrt (ulaCount N : ℝ)) =
            1 / (Real.sqrt (ulaCount N : ℝ) * Real.sqrt (ulaCount N : ℝ)) := by ring
        _ = 1 / (ulaCount N : ℝ) := by rw [hsq]
    have hexp :
        -Complex.I * ((km * ((n : ℝ) * d * theta' - ((n : ℝ) * d) ^ 2 * alpha') : ℝ) : ℂ) +
            Complex.I * ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ) =
          Complex.I *
            (((n : ℝ) * d * (km * (theta - theta')) -
                ((n : ℝ) * d) ^ 2 * (km * (alpha - alpha')) : ℝ) : ℂ) := by
      push_cast
      ring
    calc
      ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (-Complex.I *
                ((km * ((n : ℝ) * d * theta' - ((n : ℝ) * d) ^ 2 * alpha') : ℝ) : ℂ)) *
          (((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I *
                ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ))) =
        (((1 / Real.sqrt (ulaCount N : ℝ)) * (1 / Real.sqrt (ulaCount N : ℝ)) : ℝ) : ℂ) *
          (Complex.exp
              (-Complex.I *
                ((km * ((n : ℝ) * d * theta' - ((n : ℝ) * d) ^ 2 * alpha') : ℝ) : ℂ)) *
            Complex.exp
              (Complex.I *
                ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ))) := by
        push_cast
        ring
      _ = ((1 / (ulaCount N : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (Complex.I *
                (((n : ℝ) * d * (km * (theta - theta')) -
                    ((n : ℝ) * d) ^ 2 * (km * (alpha - alpha')) : ℝ) : ℂ)) := by
        rw [hreal, ← Complex.exp_add, hexp]
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Elimination of near-field beam split across all subcarriers when the TD delay parameters
match the physical target location $(\theta', \alpha') = (\theta_0, \alpha_0)$. -/
theorem td_beam_split_elimination (N : ℕ) (km d theta0 r0 : ℝ)
    (hr0 : r0 ≠ 0) (htheta0 : 1 - theta0 ^ 2 ≠ 0) :
    let alpha0 := distanceRing theta0 r0
    arrayGainInner N (tdBeamformerVec N km d theta0 alpha0)
        (fresnelResponseVec N km d theta0 alpha0) = 1 ∧
      ringRadius theta0 alpha0 = r0 := by
  intro alpha0
  refine ⟨?_, ringRadius_distanceRing hr0 htheta0⟩
  rw [td_arrayGain_eq, sub_self, mul_zero, sub_self, mul_zero, arrayGainFn_zero_zero]

private lemma norm_exp_two_mul_I_sub_one (a : ℝ) :
    ‖Complex.exp ((2 * a : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin a| := by
  have hid :
      Complex.exp ((2 * a : ℝ) * Complex.I) - 1 =
        Complex.exp ((a : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin a : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hexp1 : Complex.exp ((2 * a : ℝ) * Complex.I) =
        Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((a : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-((a : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [hexp1]
    have hmul :
        2 * Complex.I * ((Complex.exp (-((a : ℂ) * Complex.I)) -
            Complex.exp ((a : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I)) := by
      calc
        2 * Complex.I * ((Complex.exp (-((a : ℂ) * Complex.I)) -
              Complex.exp ((a : ℂ) * Complex.I)) * Complex.I / 2) =
            (Complex.exp (-((a : ℂ) * Complex.I)) - Complex.exp ((a : ℂ) * Complex.I)) *
              (Complex.I * Complex.I) := by ring
        _ = Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I)) := by
            rw [Complex.I_mul_I]
            ring
    have hneg : -(a : ℂ) * Complex.I = -((a : ℂ) * Complex.I) := by ring
    rw [hneg, hmul]
    calc
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((a : ℂ) * Complex.I) - 1 =
          Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((a : ℂ) * Complex.I) -
            Complex.exp ((a : ℂ) * Complex.I) * Complex.exp (-((a : ℂ) * Complex.I)) := by
        rw [hexp2]
      _ = Complex.exp ((a : ℂ) * Complex.I) *
            (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp (-((a : ℂ) * Complex.I))) := by
        ring
  rw [hid, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- Far-field Dirichlet-kernel closed form of $G(x, 0)$ when $\sin(d x / 2) \neq 0$:
$G(x, 0) = \left|\frac{\sin(\frac{N_t}{2} d x)}{N_t \sin(\frac{1}{2} d x)}\right|$. -/
theorem arrayGainFn_zero_snd_eq_dirichlet (N : ℕ) {d x : ℝ}
    (hsin : Real.sin (d * x / 2) ≠ 0) :
    arrayGainFn N d x 0 =
      |Real.sin ((ulaCount N : ℝ) / 2 * d * x) /
        ((ulaCount N : ℝ) * Real.sin (d * x / 2))| := by
  rw [arrayGainFn_def]
  set phi : ℝ := d * x
  set z : ℂ := Complex.exp ((phi : ℂ) * Complex.I)
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨m, hm⟩
    have hphi : phi = (m : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      simpa using him
    have hhalf : d * x / 2 = (m : ℝ) * Real.pi := by
      dsimp only [phi] at hphi
      linarith
    apply hsin
    rw [hhalf]
    exact Real.sin_int_mul_pi m
  have hsum_shift :
      ∑ n ∈ ulaIndices N,
          Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * 0 : ℝ) : ℂ)) =
        Complex.exp (-((N : ℂ) * (phi : ℂ) * Complex.I)) *
          ∑ k ∈ Finset.range (ulaCount N), z ^ k := by
    rw [ulaIndices_def, Finset.mul_sum]
    refine Finset.sum_bij (fun (n : ℤ) _ ↦ (n + N).toNat) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range, ulaCount_def]
      omega
    · intro n1 hn1 n2 hn2 h
      rw [Finset.mem_Icc] at hn1 hn2
      omega
    · intro k hk
      rw [Finset.mem_range, ulaCount_def] at hk
      refine ⟨(k : ℤ) - (N : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have hcast : (((n + N).toNat : ℕ) : ℤ) = n + N := Int.toNat_of_nonneg (by omega)
      have hpow : z ^ (n + N).toNat =
          Complex.exp (((n + N : ℤ) : ℂ) * ((phi : ℂ) * Complex.I)) := by
        dsimp only [z]
        rw [← Complex.exp_nat_mul]
        congr 1
        have hcastR : (((n + N).toNat : ℕ) : ℂ) = ((n + N : ℤ) : ℂ) := by exact_mod_cast hcast
        rw [hcastR]
      rw [hpow, ← Complex.exp_add]
      congr 1
      dsimp only [phi]
      push_cast
      ring
  rw [hsum_shift, geom_sum_eq hz_ne (ulaCount N), norm_mul, norm_div]
  have hnorm_pref : ‖Complex.exp (-((N : ℂ) * (phi : ℂ) * Complex.I))‖ = 1 := by
    have harg :
        -((N : ℂ) * (phi : ℂ) * Complex.I) = (((-(N : ℝ) * phi : ℝ) : ℂ)) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_num :
      ‖z ^ ulaCount N - 1‖ = 2 * |Real.sin ((ulaCount N : ℝ) / 2 * d * x)| := by
    have hzpow :
        z ^ ulaCount N = Complex.exp ((2 * ((ulaCount N : ℝ) / 2 * d * x) : ℝ) * Complex.I) := by
      dsimp only [z, phi]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hzpow, norm_exp_two_mul_I_sub_one]
  have hnorm_den : ‖z - 1‖ = 2 * |Real.sin (d * x / 2)| := by
    have hz1 : z = Complex.exp ((2 * (d * x / 2) : ℝ) * Complex.I) := by
      dsimp only [z, phi]
      congr 1
      push_cast
      ring
    rw [hz1, norm_exp_two_mul_I_sub_one]
  rw [hnorm_pref, one_mul, hnorm_num, hnorm_den, abs_div, abs_mul,
    abs_of_pos (ulaCount_pos N), show phi = d * x from rfl]
  have hnt : (ulaCount N : ℝ) ≠ 0 := ulaCount_ne_zero N
  have hs : |Real.sin (d * x / 2)| ≠ 0 := abs_ne_zero.mpr hsin
  field_simp [hnt, hs]

/-- At the Dirichlet-kernel singular points $\sin(d x / 2) = 0$, $G(x, 0) = 1$. -/
theorem arrayGainFn_zero_snd_of_sin_eq_zero (N : ℕ) {d x : ℝ}
    (hsin : Real.sin (d * x / 2) = 0) :
    arrayGainFn N d x 0 = 1 := by
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨m, hm⟩
  rw [arrayGainFn_def]
  have hsum :
      ∑ n ∈ ulaIndices N,
          Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * 0 : ℝ) : ℂ)) =
        (ulaCount N : ℂ) := by
    have hterm :
        ∀ n ∈ ulaIndices N,
          Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * 0 : ℝ) : ℂ)) = 1 := by
      intro n _
      have hexp :
          Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * 0 : ℝ) : ℂ) =
            ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hdx : d * x = 2 * (m : ℝ) * Real.pi := by linarith
        calc
          Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * 0 : ℝ) : ℂ) =
              Complex.I * (((n : ℝ) * (d * x) : ℝ) : ℂ) := by
            push_cast
            ring
          _ = ((n * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [hdx]
            push_cast
            ring
      rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_ulaIndices, nsmul_eq_mul, mul_one]
  rw [hsum, Complex.norm_natCast]
  exact one_div_mul_cancel (ulaCount_ne_zero N)

/-- Far-field periodicity $G(x - 2p\pi/d, 0) = G(x, 0)$ for all $p \in \mathbb{Z}$
and $d \neq 0$. -/
theorem arrayGainFn_zero_snd_periodic (N : ℕ) {d : ℝ} (hd : d ≠ 0) (x : ℝ) (p : ℤ) :
    arrayGainFn N d (x - 2 * (p : ℝ) * Real.pi / d) 0 = arrayGainFn N d x 0 := by
  simpa using arrayGainFn_periodic_sub N hd x 0 p 0

/-- Far-field controllable beam split: with half-wavelength spacing $d = \lambda_c / 2$,
for every integer $p \in \mathbb{Z}$, the angle $\theta_m = \theta' + \frac{2p\pi}{d k_m}
= \theta' + \frac{2p}{\eta_m}$ achieves the maximum far-field array gain $G(k_m(\theta_m - \theta'),
0) = 1$, and when $\theta' \notin [-1, 1]$ and $\theta_m \in [-1, 1]$, we must have $p \neq 0$. -/
theorem farField_controllable_beam_split (N : ℕ) {c fc fm : ℝ}
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hfm : fm ≠ 0) (theta' : ℝ) (p : ℤ) :
    let d := halfWavelengthSpacing c fc
    let km := wavenumber fm c
    let etam := freqRatio fm fc
    let thetam := theta' + 2 * (p : ℝ) * Real.pi / (d * km)
    thetam = theta' + 2 * (p : ℝ) / etam ∧
      arrayGainFn N d (km * (thetam - theta')) 0 = 1 ∧
      (theta' ∉ Set.Icc (-1 : ℝ) 1 → thetam ∈ Set.Icc (-1 : ℝ) 1 → p ≠ 0) := by
  intro d km etam thetam
  have hd : d ≠ 0 := halfWavelengthSpacing_ne_zero_aux hc hfc
  have hkm : km ≠ 0 := wavenumber_ne_zero_aux hfm hc
  have hetam : etam ≠ 0 := freqRatio_ne_zero_aux hfm hfc
  have hdkm : d * km = Real.pi * etam := by
    dsimp only [d, km, etam]
    rw [freqRatio_def]
    exact halfWavelengthSpacing_mul_wavenumber hc hfc
  have htheta_eq : thetam = theta' + 2 * (p : ℝ) / etam := by
    dsimp only [thetam]
    rw [hdkm]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hetam]
  have hgain : arrayGainFn N d (km * (thetam - theta')) 0 = 1 := by
    have hshift :
        km * (thetam - theta') = 2 * (p : ℝ) * Real.pi / d := by
      dsimp only [thetam]
      field_simp [hd, hkm]
      ring
    have hper := arrayGainFn_periodic_add N hd 0 0 p 0
    simpa [hshift] using hper
  refine ⟨htheta_eq, hgain, ?_⟩
  intro hout hin hp0
  subst hp0
  rw [htheta_eq] at hin
  simp only [Int.cast_zero, mul_zero, zero_div, add_zero] at hin
  exact hout hin

/-- Near-field controllable beam split under abnormal TD parameters ($\theta' \notin [-1, 1]$ or
$\alpha' < 0$): for any integers $p, q \in \mathbb{Z}$, the focal parameters
$\theta_m = \theta' + \frac{2p\pi}{d k_m} = \theta' + \frac{2p}{\eta_m}$ and
$\alpha_m = \alpha' + \frac{2q\pi}{d^2 k_m} = \alpha' + \frac{2q}{d\eta_m}$ achieve the global
maximum TD array gain $1$; whenever $(\theta', \alpha')$ is abnormal and $(\theta_m, \alpha_m)$
lies in the physical domain $\theta_m \in [-1, 1]$, $\alpha_m > 0$, at least one of $p$ or $q$ is
nonzero. -/
theorem lemma2_nearField_controllable_beam_split (N : ℕ) {c fc fm : ℝ}
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hfm : fm ≠ 0) (theta' alpha' : ℝ) (p q : ℤ) :
    let d := halfWavelengthSpacing c fc
    let km := wavenumber fm c
    let etam := freqRatio fm fc
    let thetam := theta' + 2 * (p : ℝ) * Real.pi / (d * km)
    let alpham := alpha' + 2 * (q : ℝ) * Real.pi / (d ^ 2 * km)
    thetam = theta' + 2 * (p : ℝ) / etam ∧
      alpham = alpha' + 2 * (q : ℝ) / (d * etam) ∧
      arrayGainInner N (tdBeamformerVec N km d theta' alpha')
        (fresnelResponseVec N km d thetam alpham) = 1 ∧
      (∀ theta alpha : ℝ,
        arrayGainInner N (tdBeamformerVec N km d theta' alpha')
          (fresnelResponseVec N km d theta alpha) ≤ 1) ∧
      (alpham ≠ 0 → 1 - thetam ^ 2 ≠ 0 →
        distanceRing thetam (ringRadius thetam alpham) = alpham) ∧
      ((theta' ∉ Set.Icc (-1 : ℝ) 1 ∨ alpha' < 0) →
        theta' + 2 * (p : ℝ) / etam ∈ Set.Icc (-1 : ℝ) 1 →
        0 < alpha' + 2 * (q : ℝ) / (d * etam) →
        p ≠ 0 ∨ q ≠ 0) := by
  intro d km etam thetam alpham
  have hd : d ≠ 0 := halfWavelengthSpacing_ne_zero_aux hc hfc
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  have hkm : km ≠ 0 := wavenumber_ne_zero_aux hfm hc
  have hetam : etam ≠ 0 := freqRatio_ne_zero_aux hfm hfc
  have hdkm : d * km = Real.pi * etam := by
    dsimp only [d, km, etam]
    rw [freqRatio_def]
    exact halfWavelengthSpacing_mul_wavenumber hc hfc
  have htheta_eq : thetam = theta' + 2 * (p : ℝ) / etam := by
    dsimp only [thetam]
    rw [hdkm]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi, hetam]
  have halpha_eq : alpham = alpha' + 2 * (q : ℝ) / (d * etam) := by
    dsimp only [alpham]
    have hd2km : d ^ 2 * km = d * (Real.pi * etam) := by
      calc
        d ^ 2 * km = d * (d * km) := by ring
        _ = d * (Real.pi * etam) := by rw [hdkm]
    rw [hd2km]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hd, hpi, hetam]
  have hgain :
      arrayGainInner N (tdBeamformerVec N km d theta' alpha')
          (fresnelResponseVec N km d thetam alpham) = 1 := by
    rw [td_arrayGain_eq]
    have hx : km * (thetam - theta') = 0 + 2 * (p : ℝ) * Real.pi / d := by
      dsimp only [thetam]
      field_simp [hd, hkm]
      ring
    have hy : km * (alpham - alpha') = 0 + 2 * (q : ℝ) * Real.pi / d ^ 2 := by
      dsimp only [alpham]
      field_simp [hd2, hkm]
      ring
    rw [hx, hy, arrayGainFn_periodic_add N hd 0 0 p q, arrayGainFn_zero_zero]
  have hub :
      ∀ theta alpha : ℝ,
        arrayGainInner N (tdBeamformerVec N km d theta' alpha')
          (fresnelResponseVec N km d theta alpha) ≤ 1 := by
    intro theta alpha
    rw [td_arrayGain_eq]
    exact arrayGainFn_le_one N d _ _
  refine ⟨htheta_eq, halpha_eq, hgain, hub, ?_, ?_⟩
  · intro halpham hthetam
    exact distanceRing_ringRadius halpham hthetam
  · intro habn hphys_theta hphys_alpha
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hp0, hq0⟩
    subst hp0
    subst hq0
    simp only [Int.cast_zero, mul_zero, zero_div, add_zero] at hphys_theta hphys_alpha
    rcases habn with htheta_out | halpha_neg
    · exact htheta_out hphys_theta
    · linarith

/-- Explicit distance-rainbow example from Section III-B: setting $\alpha' = -2 / d$
with $d > 0$ yields $\alpha_m = \frac{2}{d}\left(\frac{q}{\eta_m} - 1\right)$, which is positive
iff $q > \eta_m$; in particular $q = 1$ suffices for $0 < \eta_m < 1$ and $q = 2$ suffices for
$1 < \eta_m < 2$. -/
theorem lemma2_distance_rainbow_example {d etam : ℝ}
    (hd : 0 < d) (hetam : 0 < etam) (q : ℤ) :
    let alpha' := -2 / d
    let alpham := alpha' + 2 * (q : ℝ) / (d * etam)
    alpham = (2 / d) * ((q : ℝ) / etam - 1) ∧
      (0 < alpham ↔ etam < (q : ℝ)) := by
  intro alpha' alpham
  have hd_ne : d ≠ 0 := hd.ne'
  have hetam_ne : etam ≠ 0 := hetam.ne'
  have hformula : alpham = (2 / d) * ((q : ℝ) / etam - 1) := by
    dsimp only [alpham, alpha']
    field_simp [hd_ne, hetam_ne]
    ring
  rw [hformula]
  have h2d : 0 < 2 / d := by positivity
  rw [mul_pos_iff_of_pos_left h2d, sub_pos, lt_div_iff₀ hetam, one_mul]
  exact ⟨rfl, Iff.rfl⟩

end Papers.arxiv_2205_03543
