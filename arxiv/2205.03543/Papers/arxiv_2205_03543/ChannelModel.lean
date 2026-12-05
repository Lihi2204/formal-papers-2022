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

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Near-Field Wideband XL-MIMO Channel Model and Array Gain Function

This module formalizes the system geometry, near-field line-of-sight (LoS) spherical-wavefront
channel model, Fresnel distance-ring parameterization, and two-variable near-field array gain
function from Section II and Appendix A of Cui, Dai, Wang, Zhou, and Ge (`arXiv:2205.03543v1`).

## Main declarations

- `ulaCount`, `ulaIndices`: antenna count $N_t = 2N + 1$ and symmetric index set
  $\{-N, \dots, 0, \dots, N\}$ of a uniform linear array (ULA).
- `wavenumber`, `wavelength`, `halfWavelengthSpacing`, `subcarrierFreq`, `freqRatio`,
  `rayleighDistance`: wideband OFDM physical parameters.
- `antennaDistance`, `distanceRing`, `ringRadius`, `fresnelDistanceApprox`: spherical-wavefront
  antenna-to-user distances and distance-ring coordinate $\alpha = (1 - \theta^2)/(2r)$.
- `freeSpacePathGain`, `nearFieldResponseVec`, `nearFieldChannelVec`, `fresnelResponseVec`:
  exact and Fresnel-approximated near-field array response vectors.
- `arrayGainFn`: two-variable near-field array gain function
  $G(x, y) = \frac{1}{N_t}\left|\sum_{n=-N}^{N} e^{j(ndx - n^2 d^2 y)}\right|$, together with its
  normalization $G(0, 0) = 1$, upper bound $G(x, y) \le 1$, and two-dimensional periodicity
  $G(x - 2p\pi/d, y - 2q\pi/d^2) = G(x, y)$.

## Source correspondence

- `NF_BT_single.tex`, Section II-A,
  Section II-B, and Appendix A.

## Formalization Notes

- In `NF_BT_single.tex` (line 393), the subcarrier wavelength is written as $\lambda_m = f_m / c$,
  whereas central wavelength $\lambda_c = c / f_c$ (line 353), wavenumber $k_m = 2\pi f_m / c$
  (line 378), and the path-loss compensation $\|\hat{g}_{m,t}\|^2 = C \|f_m y_{m,t}\|^2$
  (line 1241) use the physical wavelength $\lambda_m = c / f_m$. Here `wavelength c f := c / f`
  uses the physical wavelength; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03543

/-- Number of base-station ULA elements $N_t = 2N + 1$ for half-array size $N$. -/
def ulaCount (N : ℕ) : ℕ := 2 * N + 1

/-- Unfolding lemma for `ulaCount`. -/
theorem ulaCount_def (N : ℕ) : ulaCount N = 2 * N + 1 := by
  unfold ulaCount
  rfl

/-- Positivity of `ulaCount N` as a real number. -/
theorem ulaCount_pos (N : ℕ) : (0 : ℝ) < (ulaCount N : ℝ) := by
  rw [ulaCount_def]
  positivity

/-- Non-vanishing of `ulaCount N` as a real number. -/
theorem ulaCount_ne_zero (N : ℕ) : (ulaCount N : ℝ) ≠ 0 :=
  (ulaCount_pos N).ne'

/-- Symmetric ULA antenna index set $\{-N, \dots, 0, \dots, N\}$. -/
def ulaIndices (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Unfolding lemma for `ulaIndices`. -/
theorem ulaIndices_def (N : ℕ) : ulaIndices N = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  unfold ulaIndices
  rfl

/-- Cardinality of the symmetric ULA index set equals $N_t = 2N + 1$. -/
@[simp]
theorem card_ulaIndices (N : ℕ) : (ulaIndices N).card = ulaCount N := by
  rw [ulaIndices_def, ulaCount_def, Int.card_Icc]
  omega

/-- Wavenumber $k = 2\pi f / c$ at frequency $f$ and propagation speed $c$. -/
def wavenumber (f c : ℝ) : ℝ := 2 * Real.pi * f / c

/-- Unfolding lemma for `wavenumber`. -/
theorem wavenumber_def (f c : ℝ) : wavenumber f c = 2 * Real.pi * f / c := by
  unfold wavenumber
  rfl

/-- Wavelength $\lambda = c / f$ at frequency $f$ and propagation speed $c$. -/
def wavelength (c f : ℝ) : ℝ := c / f

/-- Unfolding lemma for `wavelength`. -/
theorem wavelength_def (c f : ℝ) : wavelength c f = c / f := by
  unfold wavelength
  rfl

/-- Half-wavelength ULA element spacing $d = \lambda_c / 2 = (c / f_c) / 2$. -/
def halfWavelengthSpacing (c fc : ℝ) : ℝ := wavelength c fc / 2

/-- Unfolding lemma for `halfWavelengthSpacing`. -/
theorem halfWavelengthSpacing_def (c fc : ℝ) :
    halfWavelengthSpacing c fc = wavelength c fc / 2 := by
  unfold halfWavelengthSpacing
  rfl

/-- Product of half-wavelength spacing $d$ and wavenumber $k$ simplifies to $\pi f / f_c$. -/
theorem halfWavelengthSpacing_mul_wavenumber {c fc f : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0) :
    halfWavelengthSpacing c fc * wavenumber f c = Real.pi * (f / fc) := by
  rw [halfWavelengthSpacing_def, wavelength_def, wavenumber_def]
  field_simp [hc, hfc]

/-- Subcarrier frequency $f_m = f_c + \frac{B}{M}\left(m - 1 - \frac{M - 1}{2}\right)$
for $m \in \{1, \dots, M\}$. -/
def subcarrierFreq (fc B : ℝ) (M m : ℕ) : ℝ :=
  fc + (B / (M : ℝ)) * ((m : ℝ) - 1 - ((M : ℝ) - 1) / 2)

/-- Unfolding lemma for `subcarrierFreq`. -/
theorem subcarrierFreq_def (fc B : ℝ) (M m : ℕ) :
    subcarrierFreq fc B M m = fc + (B / (M : ℝ)) * ((m : ℝ) - 1 - ((M : ℝ) - 1) / 2) := by
  unfold subcarrierFreq
  rfl

/-- Dimensionless frequency ratio $\eta = f / f_c$. -/
def freqRatio (f fc : ℝ) : ℝ := f / fc

/-- Unfolding lemma for `freqRatio`. -/
theorem freqRatio_def (f fc : ℝ) : freqRatio f fc = f / fc := by
  unfold freqRatio
  rfl

/-- Ratio of wavenumbers $k_c / k_m$ equals the inverse frequency ratio $1 / \eta_m = f_c / f_m$. -/
theorem wavenumber_ratio_eq_inv_freqRatio {c fc fm : ℝ}
    (hc : c ≠ 0) (hfc : fc ≠ 0) (hfm : fm ≠ 0) :
    wavenumber fc c / wavenumber fm c = (freqRatio fm fc)⁻¹ := by
  rw [wavenumber_def, wavenumber_def, freqRatio_def]
  field_simp [hc, hfc, hfm]

/-- Rayleigh distance $\mathrm{RD} = 2 D^2 / \lambda_c$ for array aperture $D$
and central wavelength $\lambda_c$. -/
def rayleighDistance (D lamc : ℝ) : ℝ := 2 * D ^ 2 / lamc

/-- Unfolding lemma for `rayleighDistance`. -/
theorem rayleighDistance_def (D lamc : ℝ) : rayleighDistance D lamc = 2 * D ^ 2 / lamc := by
  unfold rayleighDistance
  rfl

/-- Exact Euclidean distance
$r_0^{(n)} = \sqrt{(r_0\cos\vartheta_0)^2 + (r_0\sin\vartheta_0 - nd)^2}$
between a user at polar coordinates $(r_0, \vartheta_0)$ and the $n$-th ULA element at $(0, nd)$. -/
def antennaDistance (r0 vartheta0 d : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt ((r0 * Real.cos vartheta0) ^ 2 + (r0 * Real.sin vartheta0 - (n : ℝ) * d) ^ 2)

/-- Unfolding lemma for `antennaDistance`. -/
theorem antennaDistance_def (r0 vartheta0 d : ℝ) (n : ℤ) :
    antennaDistance r0 vartheta0 d n =
      Real.sqrt ((r0 * Real.cos vartheta0) ^ 2 + (r0 * Real.sin vartheta0 - (n : ℝ) * d) ^ 2) := by
  unfold antennaDistance
  rfl

/-- Expansion of the exact spherical-wavefront distance in terms of spatial angle
$\theta_0 = \sin\vartheta_0$: $r_0^{(n)} = \sqrt{r_0^2 + n^2 d^2 - 2 r_0 \theta_0 n d}$. -/
theorem antennaDistance_eq_polar (r0 vartheta0 d : ℝ) (n : ℤ) :
    antennaDistance r0 vartheta0 d n =
      Real.sqrt (r0 ^ 2 + ((n : ℝ) * d) ^ 2 - 2 * r0 * Real.sin vartheta0 * ((n : ℝ) * d)) := by
  rw [antennaDistance_def]
  congr 1
  have htrig : r0 ^ 2 * (Real.cos vartheta0 ^ 2 + Real.sin vartheta0 ^ 2) = r0 ^ 2 := by
    rw [Real.cos_sq_add_sin_sq, mul_one]
  linarith [show (r0 * Real.cos vartheta0) ^ 2 + (r0 * Real.sin vartheta0 - (n : ℝ) * d) ^ 2 =
      r0 ^ 2 * (Real.cos vartheta0 ^ 2 + Real.sin vartheta0 ^ 2) + ((n : ℝ) * d) ^ 2 -
        2 * r0 * Real.sin vartheta0 * ((n : ℝ) * d) by ring]

/-- Distance ring parameter $\alpha = \frac{1 - \theta^2}{2r}$ characterizing a spherical-wavefront
locus in $(\theta, r)$ coordinates. -/
def distanceRing (theta r : ℝ) : ℝ := (1 - theta ^ 2) / (2 * r)

/-- Unfolding lemma for `distanceRing`. -/
theorem distanceRing_def (theta r : ℝ) : distanceRing theta r = (1 - theta ^ 2) / (2 * r) := by
  unfold distanceRing
  rfl

/-- Ring radius $r = \frac{1 - \theta^2}{2\alpha}$ recovered from spatial angle $\theta$
and distance ring $\alpha$. -/
def ringRadius (theta alpha : ℝ) : ℝ := (1 - theta ^ 2) / (2 * alpha)

/-- Unfolding lemma for `ringRadius`. -/
theorem ringRadius_def (theta alpha : ℝ) :
    ringRadius theta alpha = (1 - theta ^ 2) / (2 * alpha) := by
  unfold ringRadius
  rfl

/-- Recovering `ringRadius` from `distanceRing` when $r \neq 0$ and $\theta^2 \neq 1$. -/
theorem ringRadius_distanceRing {theta r : ℝ} (hr : r ≠ 0) (htheta : 1 - theta ^ 2 ≠ 0) :
    ringRadius theta (distanceRing theta r) = r := by
  rw [ringRadius_def, distanceRing_def]
  field_simp [hr, htheta]

/-- Recovering `distanceRing` from `ringRadius` when $\alpha \neq 0$ and $\theta^2 \neq 1$. -/
theorem distanceRing_ringRadius {theta alpha : ℝ}
    (halpha : alpha ≠ 0) (htheta : 1 - theta ^ 2 ≠ 0) :
    distanceRing theta (ringRadius theta alpha) = alpha := by
  rw [distanceRing_def, ringRadius_def]
  field_simp [halpha, htheta]

/-- Second-order Fresnel Taylor approximation
$r_0^{(n)} \approx r_0 - n d \theta_0 + n^2 d^2 \alpha_0$ with
$\alpha_0 = \frac{1 - \theta_0^2}{2r_0}$. -/
def fresnelDistanceApprox (r0 theta0 d : ℝ) (n : ℤ) : ℝ :=
  r0 - (n : ℝ) * d * theta0 + ((n : ℝ) * d) ^ 2 * distanceRing theta0 r0

/-- Unfolding lemma for `fresnelDistanceApprox`. -/
theorem fresnelDistanceApprox_def (r0 theta0 d : ℝ) (n : ℤ) :
    fresnelDistanceApprox r0 theta0 d n =
      r0 - (n : ℝ) * d * theta0 + ((n : ℝ) * d) ^ 2 * distanceRing theta0 r0 := by
  unfold fresnelDistanceApprox
  rfl

/-- Free-space path gain $\beta = \sqrt{G_t F(\vartheta)} \frac{\lambda}{4\pi r}$
for antenna gain $G_t$, normalized radiation pattern value $F$, distance $r$,
and physical wavelength $\lambda$. -/
def freeSpacePathGain (Gt F r lam : ℝ) : ℝ :=
  Real.sqrt (Gt * F) * (lam / (4 * Real.pi * r))

/-- Unfolding lemma for `freeSpacePathGain`. -/
theorem freeSpacePathGain_def (Gt F r lam : ℝ) :
    freeSpacePathGain Gt F r lam = Real.sqrt (Gt * F) * (lam / (4 * Real.pi * r)) := by
  unfold freeSpacePathGain
  rfl

/-- Exact near-field array response vector entry
$[\mathbf{a}_m(\theta_0, r_0)]_n = \frac{1}{\sqrt{N_t}} e^{-j k_m r_0^{(n)}}$. -/
def nearFieldResponseVec (N : ℕ) (km d r0 vartheta0 : ℝ) (n : ℤ) : ℂ :=
  ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * ((km * antennaDistance r0 vartheta0 d n : ℝ) : ℂ))

/-- Unfolding lemma for `nearFieldResponseVec`. -/
theorem nearFieldResponseVec_def (N : ℕ) (km d r0 vartheta0 : ℝ) (n : ℤ) :
    nearFieldResponseVec N km d r0 vartheta0 n =
      ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((km * antennaDistance r0 vartheta0 d n : ℝ) : ℂ)) := by
  unfold nearFieldResponseVec
  rfl

/-- Uniform-amplitude near-field LoS channel vector entry
$[\mathbf{h}_m]_n = \beta_m e^{-j k_m r_0^{(n)}}
= \sqrt{N_t}\beta_m [\mathbf{a}_m(\theta_0, r_0)]_n$. -/
def nearFieldChannelVec (betam km d r0 vartheta0 : ℝ) (n : ℤ) : ℂ :=
  (betam : ℂ) * Complex.exp (-Complex.I * ((km * antennaDistance r0 vartheta0 d n : ℝ) : ℂ))

/-- Unfolding lemma for `nearFieldChannelVec`. -/
theorem nearFieldChannelVec_def (betam km d r0 vartheta0 : ℝ) (n : ℤ) :
    nearFieldChannelVec betam km d r0 vartheta0 n =
      (betam : ℂ) *
        Complex.exp (-Complex.I * ((km * antennaDistance r0 vartheta0 d n : ℝ) : ℂ)) := by
  unfold nearFieldChannelVec
  rfl

/-- Factorization $\mathbf{h}_m = \sqrt{N_t}\beta_m \mathbf{a}_m(\theta_0, r_0)$. -/
theorem nearFieldChannelVec_eq (N : ℕ) (betam km d r0 vartheta0 : ℝ) (n : ℤ) :
    nearFieldChannelVec betam km d r0 vartheta0 n =
      ((Real.sqrt (ulaCount N : ℝ) * betam : ℝ) : ℂ) *
        nearFieldResponseVec N km d r0 vartheta0 n := by
  rw [nearFieldChannelVec_def, nearFieldResponseVec_def]
  have hsqrt : Real.sqrt (ulaCount N : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (ulaCount_pos N)
  push_cast
  field_simp [hsqrt]

/-- Fresnel-approximated near-field array response vector entry
$[\mathbf{b}_m(\theta, \alpha)]_n
= \frac{1}{\sqrt{N_t}} e^{j k_m (n d \theta - n^2 d^2 \alpha)}$. -/
def fresnelResponseVec (N : ℕ) (km d theta alpha : ℝ) (n : ℤ) : ℂ :=
  ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ))

/-- Unfolding lemma for `fresnelResponseVec`. -/
theorem fresnelResponseVec_def (N : ℕ) (km d theta alpha : ℝ) (n : ℤ) :
    fresnelResponseVec N km d theta alpha n =
      ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (Complex.I * ((km * ((n : ℝ) * d * theta - ((n : ℝ) * d) ^ 2 * alpha) : ℝ) : ℂ)) := by
  unfold fresnelResponseVec
  rfl

/-- Factoring out the common range phase $e^{-j k_m r_0}$ from the Fresnel-approximated
array response vector. -/
theorem fresnelResponseVec_phase_factor (N : ℕ) (km d r0 theta0 : ℝ) (n : ℤ) :
    ((1 / Real.sqrt (ulaCount N : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((km * fresnelDistanceApprox r0 theta0 d n : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((km * r0 : ℝ) : ℂ)) *
        fresnelResponseVec N km d theta0 (distanceRing theta0 r0) n := by
  rw [fresnelDistanceApprox_def, fresnelResponseVec_def]
  set alpha0 := distanceRing theta0 r0
  have hexp :
      -Complex.I *
          ((km * (r0 - (n : ℝ) * d * theta0 + ((n : ℝ) * d) ^ 2 * alpha0) : ℝ) : ℂ) =
        -Complex.I * ((km * r0 : ℝ) : ℂ) +
          Complex.I * ((km * ((n : ℝ) * d * theta0 - ((n : ℝ) * d) ^ 2 * alpha0) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add]
  ring

/-- Two-variable near-field array gain function
$G(x, y) = \frac{1}{N_t}\left|\sum_{n=-N}^{N} e^{j(ndx - n^2 d^2 y)}\right|$. -/
def arrayGainFn (N : ℕ) (d x y : ℝ) : ℝ :=
  (1 / (ulaCount N : ℝ)) *
    ‖∑ n ∈ ulaIndices N,
      Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ))‖

/-- Unfolding lemma for `arrayGainFn`. -/
theorem arrayGainFn_def (N : ℕ) (d x y : ℝ) :
    arrayGainFn N d x y =
      (1 / (ulaCount N : ℝ)) *
        ‖∑ n ∈ ulaIndices N,
          Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ))‖ := by
  unfold arrayGainFn
  rfl

/-- Non-negativity of the near-field array gain function $G(x, y) \ge 0$. -/
theorem arrayGainFn_nonneg (N : ℕ) (d x y : ℝ) : 0 ≤ arrayGainFn N d x y := by
  rw [arrayGainFn_def]
  positivity

/-- Normalization $G(0, 0) = 1$ at zero phase mismatch. -/
@[simp]
theorem arrayGainFn_zero_zero (N : ℕ) (d : ℝ) : arrayGainFn N d 0 0 = 1 := by
  rw [arrayGainFn_def]
  simp only [mul_zero, sub_self, Complex.ofReal_zero, Complex.exp_zero, Finset.sum_const,
    card_ulaIndices, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  exact one_div_mul_cancel (ulaCount_ne_zero N)

/-- Global upper bound $G(x, y) \le 1$ for all $(x, y) \in \mathbb{R}^2$. -/
theorem arrayGainFn_le_one (N : ℕ) (d x y : ℝ) : arrayGainFn N d x y ≤ 1 := by
  rw [arrayGainFn_def]
  have hsum :
      ‖∑ n ∈ ulaIndices N,
          Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ))‖ ≤
        (ulaCount N : ℝ) := by
    calc
      ‖∑ n ∈ ulaIndices N,
            Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ))‖ ≤
          ∑ n ∈ ulaIndices N,
            ‖Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
      _ = ∑ _n ∈ ulaIndices N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have harg :
            Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ) =
              (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ) * Complex.I :=
          mul_comm _ _
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = (ulaCount N : ℝ) := by
        simp [card_ulaIndices]
  calc
    (1 / (ulaCount N : ℝ)) *
        ‖∑ n ∈ ulaIndices N,
          Complex.exp (Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ))‖ ≤
      (1 / (ulaCount N : ℝ)) * (ulaCount N : ℝ) := by
        gcongr
    _ = 1 := one_div_mul_cancel (ulaCount_ne_zero N)

/-- Two-dimensional periodicity of $G(x, y)$ under negative shifts
$(x - 2p\pi/d, y - 2q\pi/d^2)$ for all $(p, q) \in \mathbb{Z}^2$ when $d \neq 0$
(Appendix A of the source paper). -/
theorem arrayGainFn_periodic_sub (N : ℕ) {d : ℝ} (hd : d ≠ 0) (x y : ℝ) (p q : ℤ) :
    arrayGainFn N d (x - 2 * (p : ℝ) * Real.pi / d) (y - 2 * (q : ℝ) * Real.pi / d ^ 2) =
      arrayGainFn N d x y := by
  rw [arrayGainFn_def, arrayGainFn_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hphase :
      (n : ℝ) * d * (x - 2 * (p : ℝ) * Real.pi / d) -
          ((n : ℝ) * d) ^ 2 * (y - 2 * (q : ℝ) * Real.pi / d ^ 2) =
        ((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y) +
          ((n * (q * n - p) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    push_cast
    field_simp [hd, hd2]
    ring
  have hexp :
      Complex.I *
          (((n : ℝ) * d * (x - 2 * (p : ℝ) * Real.pi / d) -
              ((n : ℝ) * d) ^ 2 * (y - 2 * (q : ℝ) * Real.pi / d ^ 2) : ℝ) : ℂ) =
        Complex.I * (((n : ℝ) * d * x - ((n : ℝ) * d) ^ 2 * y : ℝ) : ℂ) +
          ((n * (q * n - p) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hphase]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Two-dimensional periodicity of $G(x, y)$ under positive shifts
$(x + 2p\pi/d, y + 2q\pi/d^2)$ for all $(p, q) \in \mathbb{Z}^2$ when $d \neq 0$. -/
theorem arrayGainFn_periodic_add (N : ℕ) {d : ℝ} (hd : d ≠ 0) (x y : ℝ) (p q : ℤ) :
    arrayGainFn N d (x + 2 * (p : ℝ) * Real.pi / d) (y + 2 * (q : ℝ) * Real.pi / d ^ 2) =
      arrayGainFn N d x y := by
  have h := arrayGainFn_periodic_sub N hd x y (-p) (-q)
  simpa [sub_eq_add_neg, neg_div] using h

end Papers.arxiv_2205_03543
