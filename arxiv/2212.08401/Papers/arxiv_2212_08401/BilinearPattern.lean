module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Linglong Dai, "Near-Field
   Wideband Channel Estimation for Extremely Large-Scale MIMO", arXiv:2212.08401 (v1),
   https://arxiv.org/abs/2212.08401. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08401.ChannelModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact

/-!
# Bilinear Pattern of the Near-Field Beam Split Effect

This module formalizes Section 3.1 of Cui and Dai (`arXiv:2212.08401v1`),
covering the second-order Fresnel phase approximation, polar reparameterization, the asymptotic
array coherence integral $\Xi(\gamma, \zeta)$, main-lobe monotonicity
properties, and the separable bilinear beam split pattern.

## Main declarations

* `polarSinAngle`, `polarInvRange`, `fresnelApproxPhase`, `fresnelApproxArrayResponse`:
  polar reparameterization $(\theta, \alpha) = (\sin\vartheta, \cos^2\vartheta / (2r))$,
  second-order Fresnel phase $\bar{\phi}_{l,m}^{(n)}$, and approximated array response
  $\bar{\mathbf{a}}(\theta, \alpha, f)$.
* `polarInvRange_polarSampleDist`: invariance of sampled inverse range
  $\bar{\alpha}_{n_d} = \beta^2 \lambda_c n_d / D^2$ across sampled angles.
* `abs_sphericalPhase_sub_fresnelApproxPhase_le`: cubic Fresnel phase remainder bound
  $|\phi_{l,m}^{(n)} - \bar{\phi}_{l,m}^{(n)}| \le \frac{9\pi |\delta_n d|^3}{2|\lambda| r^2}$.
* `fresnelCoherence`, `norm_innerProduct_fresnelApproxArrayResponse`,
  `tendsto_midpointRiemannSum_unitInterval`, `fresnelArrayInnerProduct_tendsto_fresnelCoherence`:
  coherence integral $\Xi(\gamma, \zeta)$ and Lemma 1.
* `fresnelCoherence_neg_left`, `fresnelCoherence_neg_right`, `fresnelCoherence_abs`,
  `fresnelCoherence_zero_zero`, `fresnelCoherence_le_one`, `fresnelCoherence_zero_right`,
  `fresnelCoherence_pos_of_box`, `IsMainLobeBox`, `isMainLobeBox_quarter_one`:
  symmetries, far-field sinc evaluation, strict positivity, and main-lobe antitonicity of
  $\Xi(\gamma, \zeta)$ on $[-\frac{1}{4}, \frac{1}{4}] \times [-1, 1]$.
* `fresnelCoherence_maximizer_of_mainLobeBox`,
  `fresnelCoherence_maximizer_of_optimal_in_mainLobeBox`, `bilinearAngleTarget`,
  `bilinearInvRangeTarget`, `bilinearPattern_freq_affine`: Lemma 2 and affine-linear frequency
  trajectories.

## Source correspondence

* `scis_paper.tex` (`arXiv:2212.08401v1`), Section 3.1
  (lines 211–296), equations `\label{eq:Lemma1}` (9), `\label{eq:Optimization1}` (11),
  `\label{eq:s1}` (12), `\label{eq:s2}` (13), and `\label{eq:Summation}`–`\label{eq:Integral}`.

## Formalization Notes

None for Section 3.1. Lemma 2's main-lobe hypothesis is formalized explicitly via `IsMainLobeBox`,
inhabited analytically by `isMainLobeBox_quarter_one`.
-/

public section

namespace Papers.arxiv_2212_08401

/-! ### Second-Order Fresnel Phase Approximation and Polar Reparameterization -/

/-- Polar angle parameter $\theta = \sin\vartheta$. -/
noncomputable def polarSinAngle (theta : ℝ) : ℝ := Real.sin theta

theorem polarSinAngle_def (theta : ℝ) : polarSinAngle theta = Real.sin theta := by rfl

/-- Polar inverse-range parameter $\alpha = \frac{\cos^2\vartheta}{2r}$. -/
noncomputable def polarInvRange (theta r : ℝ) : ℝ := Real.cos theta ^ 2 / (2 * r)

theorem polarInvRange_def (theta r : ℝ) :
    polarInvRange theta r = Real.cos theta ^ 2 / (2 * r) := by rfl

/-- Second-order Fresnel phase approximation
$\bar{\phi}_{l,m}^{(n)} = \frac{2\pi}{\lambda}(\delta_n d \theta - \delta_n^2 d^2 \alpha)$. -/
noncomputable def fresnelApproxPhase (N : ℕ) (d lam theta alpha : ℝ) (n : Fin N) : ℝ :=
  (2 * Real.pi / lam) * (antennaOffset N n * d * theta - (antennaOffset N n) ^ 2 * d ^ 2 * alpha)

theorem fresnelApproxPhase_def (N : ℕ) (d lam theta alpha : ℝ) (n : Fin N) :
    fresnelApproxPhase N d lam theta alpha n =
      (2 * Real.pi / lam) *
        (antennaOffset N n * d * theta - (antennaOffset N n) ^ 2 * d ^ 2 * alpha) := by rfl

/-- Second-order Fresnel approximated array response vector
$\bar{\mathbf{a}}(\theta, \alpha, f) = \frac{1}{\sqrt{N}}
[e^{j\bar{\phi}^{(0)}}, \dots, e^{j\bar{\phi}^{(N-1)}}]^T$. -/
noncomputable def fresnelApproxArrayResponse (N : ℕ) (d c theta alpha f : ℝ) : Fin N → ℂ :=
  fun n => ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (fresnelApproxPhase N d (wavelength c f) theta alpha n : ℂ))

@[simp]
theorem fresnelApproxArrayResponse_apply (N : ℕ) (d c theta alpha f : ℝ) (n : Fin N) :
    fresnelApproxArrayResponse N d c theta alpha f n =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (fresnelApproxPhase N d (wavelength c f) theta alpha n : ℂ)) := by rfl

/-- Every entry of $\bar{\mathbf{a}}(\theta, \alpha, f)$ has modulus $1 / \sqrt{N}$
for $N \ge 1$. -/
theorem norm_fresnelApproxArrayResponse_apply {N : ℕ} (hN : 0 < N)
    (d c theta alpha f : ℝ) (n : Fin N) :
    ‖fresnelApproxArrayResponse N d c theta alpha f n‖ = 1 / Real.sqrt (N : ℝ) := by
  rw [fresnelApproxArrayResponse_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The Fresnel approximated array response vector has unit Euclidean energy for $N \ge 1$. -/
theorem sum_normSq_fresnelApproxArrayResponse {N : ℕ} (hN : 0 < N)
    (d c theta alpha f : ℝ) :
    ∑ n : Fin N, ‖fresnelApproxArrayResponse N d c theta alpha f n‖ ^ 2 = 1 := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [norm_fresnelApproxArrayResponse_apply hN, one_div, inv_pow, Real.sq_sqrt hN_nonneg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hN_ne

/-- On the polar sampling grid (`ia.val > 0`), the inverse-range parameter simplifies to
$\bar{\alpha}_{n_d} = \frac{\beta^2 \lambda_c n_d}{D^2}$, independent of the angle index $n_a$. -/
theorem polarInvRange_polarSampleDist {Na Nd : ℕ} (hNa : 0 < Na) {D beta lamc : ℝ}
    (hD : D ≠ 0) (hbeta : beta ≠ 0) (hlamc : lamc ≠ 0) (id : Fin Nd)
    {ia : Fin Na} (hia : 0 < ia.val) :
    polarInvRange (polarSampleAngle Na ia) (polarSampleDist Na Nd D beta lamc id ia) =
      beta ^ 2 * lamc * ((id : ℝ) + 1) / D ^ 2 := by
  have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
  have hia_pos : (0 : ℝ) < (ia : ℝ) := Nat.cast_pos.mpr hia
  have hmem := polarSampleSinAngle_mem_Ico hNa ia
  have h1 : 0 < 1 + polarSampleSinAngle Na ia := by
    rw [polarSampleSinAngle_def]
    have hgt : -1 < (2 * (ia : ℝ) - (Na : ℝ)) / (Na : ℝ) := by rw [lt_div_iff₀ hNa_pos]; linarith
    linarith
  have hcos_sq : Real.cos (polarSampleAngle Na ia) ^ 2 ≠ 0 := by
    rw [cos_sq_polarSampleAngle hNa ia]
    have hfac : 1 - (polarSampleSinAngle Na ia) ^ 2 =
        (1 - polarSampleSinAngle Na ia) * (1 + polarSampleSinAngle Na ia) := by ring
    rw [hfac]; exact ne_of_gt (mul_pos (by linarith [hmem.2]) h1)
  have hcos : Real.cos (polarSampleAngle Na ia) ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp hcos_sq
  have hid : ((id : ℝ) + 1) ≠ 0 := by positivity
  rw [polarInvRange_def, polarSampleDist_def]
  field_simp [hD, hbeta, hlamc, hcos, hid]

private lemma fresnel_sq_diff (theta r x : ℝ) (hr : r ≠ 0) :
    (r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta) -
      (r - x * Real.sin theta + x ^ 2 * (Real.cos theta ^ 2 / (2 * r))) ^ 2 =
      (x ^ 3 * Real.cos theta ^ 2 / r) *
        (Real.sin theta - x * Real.cos theta ^ 2 / (4 * r)) := by
  have hcos : Real.cos theta ^ 2 = 1 - Real.sin theta ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq theta]
  rw [hcos]; field_simp [hr]; ring

private lemma abs_sqrt_dist_sub_fresnel_poly_le {theta r x : ℝ} (hr : 0 < r)
    (hx : |x| ≤ r / 2) :
    |Real.sqrt (r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta) -
      (r - x * Real.sin theta + x ^ 2 * (Real.cos theta ^ 2 / (2 * r)))| ≤
      9 * |x| ^ 3 / (4 * r ^ 2) := by
  set s := Real.sqrt (r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta)
  set p := r - x * Real.sin theta + x ^ 2 * (Real.cos theta ^ 2 / (2 * r))
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hrad_nonneg : 0 ≤ r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta := by
    have halg : r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta =
        (r * Real.sin theta - x) ^ 2 + (r * Real.cos theta) ^ 2 := by
      calc r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta
          = r ^ 2 * (Real.sin theta ^ 2 + Real.cos theta ^ 2) + x ^ 2 -
              2 * r * x * Real.sin theta := by rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (r * Real.sin theta - x) ^ 2 + (r * Real.cos theta) ^ 2 := by ring
    rw [halg]; positivity
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta := Real.sq_sqrt hrad_nonneg
  have hsin_le : |Real.sin theta| ≤ 1 := Real.abs_sin_le_one theta
  have hcos_le : Real.cos theta ^ 2 ≤ 1 := Real.cos_sq_le_one theta
  have hp_ge : r / 2 ≤ p := by
    have h1 : x * Real.sin theta ≤ |x| := by
      calc x * Real.sin theta ≤ |x * Real.sin theta| := le_abs_self _
        _ = |x| * |Real.sin theta| := abs_mul _ _
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hsin_le (abs_nonneg x)
        _ = |x| := mul_one _
    have h2 : 0 ≤ x ^ 2 * (Real.cos theta ^ 2 / (2 * r)) := by positivity
    dsimp [p]; linarith
  have hsp_pos : 0 < s + p := by linarith
  have hsp_ge : r / 2 ≤ s + p := by linarith
  have hnum_le : |s ^ 2 - p ^ 2| ≤ 9 * |x| ^ 3 / (8 * r) := by
    rw [hs_sq, fresnel_sq_diff theta r x hr_ne, abs_mul, abs_div, abs_mul, abs_pow]
    have hcos_abs : |Real.cos theta ^ 2| = Real.cos theta ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [hcos_abs, abs_of_pos hr]
    have hfac1 : |x| ^ 3 * Real.cos theta ^ 2 / r ≤ |x| ^ 3 / r := div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (abs_nonneg x) 3) hcos_le) (le_of_lt hr)
    have hfac2 : |Real.sin theta - x * Real.cos theta ^ 2 / (4 * r)| ≤ 9 / 8 := by
      have hterm2 : |x * Real.cos theta ^ 2 / (4 * r)| ≤ 1 / 8 := by
        rw [abs_div, abs_mul, hcos_abs, abs_of_pos (by positivity : 0 < 4 * r)]
        calc |x| * Real.cos theta ^ 2 / (4 * r) ≤ (r / 2) * 1 / (4 * r) :=
              div_le_div_of_nonneg_right (mul_le_mul hx hcos_le (sq_nonneg _) (by positivity))
                (by positivity)
          _ = 1 / 8 := by field_simp [hr_ne]; ring
      linarith [abs_sub (Real.sin theta) (x * Real.cos theta ^ 2 / (4 * r))]
    calc (|x| ^ 3 * Real.cos theta ^ 2 / r) *
          |Real.sin theta - x * Real.cos theta ^ 2 / (4 * r)|
        ≤ (|x| ^ 3 / r) * (9 / 8) := mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
      _ = 9 * |x| ^ 3 / (8 * r) := by ring
  have hquot : |s - p| = |s ^ 2 - p ^ 2| / (s + p) := by
    have hdiff_sq : (s - p) * (s + p) = s ^ 2 - p ^ 2 := by ring
    rw [← hdiff_sq, abs_mul, abs_of_pos hsp_pos, mul_div_cancel_right₀ _ (ne_of_gt hsp_pos)]
  rw [hquot]
  calc |s ^ 2 - p ^ 2| / (s + p) ≤ (9 * |x| ^ 3 / (8 * r)) / (r / 2) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hsp_ge
    _ = 9 * |x| ^ 3 / (4 * r ^ 2) := by field_simp [hr_ne]; ring

private lemma abs_sqrt_dist_sub_farField_poly_le {theta r x : ℝ} (hr : 0 < r) :
    |Real.sqrt (r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta) - (r - x * Real.sin theta)| ≤
      2 * x ^ 2 / r := by
  set s := Real.sqrt (r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta)
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hrad_nonneg : 0 ≤ r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta := by
    have halg : r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta =
        (r * Real.sin theta - x) ^ 2 + (r * Real.cos theta) ^ 2 := by
      calc r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta
          = r ^ 2 * (Real.sin theta ^ 2 + Real.cos theta ^ 2) + x ^ 2 -
              2 * r * x * Real.sin theta := by rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (r * Real.sin theta - x) ^ 2 + (r * Real.cos theta) ^ 2 := by ring
    rw [halg]; positivity
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = r ^ 2 + x ^ 2 - 2 * r * x * Real.sin theta := Real.sq_sqrt hrad_nonneg
  have hsin_le : |Real.sin theta| ≤ 1 := Real.abs_sin_le_one theta
  have hxs_le : |x * Real.sin theta| ≤ |x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) hsin_le
  have hs_le : s ≤ r + |x| := by
    have hsq_le : s ^ 2 ≤ (r + |x|) ^ 2 := by
      have h1 : -2 * r * x * Real.sin theta ≤ 2 * r * |x| := by
        have h2 : -(x * Real.sin theta) ≤ |x| := le_trans (neg_le_abs _) hxs_le
        nlinarith
      have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      rw [hs_sq, hx2]; nlinarith
    nlinarith [abs_nonneg x]
  have hs_ge : r - |x| ≤ s := by
    by_cases hrx : r ≤ |x|
    · linarith
    · have hrx' : |x| < r := lt_of_not_ge hrx
      have hsq_ge : (r - |x|) ^ 2 ≤ s ^ 2 := by
        have h1 : 2 * r * (x * Real.sin theta) ≤ 2 * r * |x| :=
          mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hxs_le) (by positivity)
        have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        rw [hs_sq, hx2]; nlinarith
      nlinarith
  have hsr_abs : |s - r| ≤ |x| := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsr_pos : 0 < s + r := by linarith
  have hid : (s - (r - x * Real.sin theta)) * (s + r) = x ^ 2 + (s - r) * (x * Real.sin theta) := by
    calc (s - (r - x * Real.sin theta)) * (s + r)
        = (s ^ 2 - r ^ 2) + (s + r) * (x * Real.sin theta) := by ring
      _ = x ^ 2 + (s - r) * (x * Real.sin theta) := by rw [hs_sq]; ring
  have hnum_le : |x ^ 2 + (s - r) * (x * Real.sin theta)| ≤ 2 * x ^ 2 := by
    calc |x ^ 2 + (s - r) * (x * Real.sin theta)|
        ≤ |x ^ 2| + |(s - r) * (x * Real.sin theta)| := abs_add_le _ _
      _ = x ^ 2 + |s - r| * |x * Real.sin theta| := by
          rw [abs_of_nonneg (sq_nonneg x), abs_mul]
      _ ≤ x ^ 2 + |x| * |x| := by gcongr
      _ = 2 * x ^ 2 := by rw [← sq, sq_abs]; ring
  have hquot : |s - (r - x * Real.sin theta)| =
      |x ^ 2 + (s - r) * (x * Real.sin theta)| / (s + r) := by
    rw [← hid, abs_mul, abs_of_pos hsr_pos, mul_div_cancel_right₀ _ (ne_of_gt hsr_pos)]
  rw [hquot]
  calc |x ^ 2 + (s - r) * (x * Real.sin theta)| / (s + r)
      ≤ (2 * x ^ 2) / r := div_le_div₀ (by positivity) hnum_le hr (by linarith)

/-- First-order far-field planar-wave phase approximation error bound ($O(1/r)$):
$|\phi_{l,m}^{(n)} - \phi_{\mathrm{far},l,m}^{(n)}| \le \frac{4\pi (\delta_n d)^2}{|\lambda| r}$
for every $r > 0$ (`scis_paper.tex:156, 221`). -/
theorem abs_sphericalPhase_sub_farFieldPhase_le (N : ℕ) (d lam theta : ℝ) {r : ℝ}
    (hr : 0 < r) (n : Fin N) :
    |sphericalPhase N d lam theta r n - farFieldPhase N d lam theta n| ≤
      4 * Real.pi * (antennaOffset N n * d) ^ 2 / (|lam| * r) := by
  have hphase_eq :
      sphericalPhase N d lam theta r n - farFieldPhase N d lam theta n =
      -(2 * Real.pi / lam) *
        (scattererAntennaDist N d theta r n - (r - antennaOffset N n * d * Real.sin theta)) := by
    rw [sphericalPhase_def, farFieldPhase_def]; ring
  rw [hphase_eq, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), scattererAntennaDist_def]
  have hrad_eq : r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
      2 * r * antennaOffset N n * d * Real.sin theta =
      r ^ 2 + (antennaOffset N n * d) ^ 2 -
      2 * r * (antennaOffset N n * d) * Real.sin theta := by ring
  rw [hrad_eq]
  have hbound := abs_sqrt_dist_sub_farField_poly_le (theta := theta) hr
    (x := antennaOffset N n * d)
  calc (2 * Real.pi / |lam|) *
        |Real.sqrt (r ^ 2 + (antennaOffset N n * d) ^ 2 -
          2 * r * (antennaOffset N n * d) * Real.sin theta) -
          (r - antennaOffset N n * d * Real.sin theta)|
      ≤ (2 * Real.pi / |lam|) * (2 * (antennaOffset N n * d) ^ 2 / r) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 4 * Real.pi * (antennaOffset N n * d) ^ 2 / (|lam| * r) := by ring

/-- Second-order Fresnel Taylor approximation error bound between the exact spherical-wave phase
$\phi_{l,m}^{(n)}$ and $\bar{\phi}_{l,m}^{(n)}$ whenever $|\delta_n d| \le r / 2$. -/
theorem abs_sphericalPhase_sub_fresnelApproxPhase_le (N : ℕ) (d lam theta : ℝ) {r : ℝ}
    (hr : 0 < r) (n : Fin N) (hx : |antennaOffset N n * d| ≤ r / 2) :
    |sphericalPhase N d lam theta r n -
      fresnelApproxPhase N d lam (polarSinAngle theta) (polarInvRange theta r) n| ≤
      9 * Real.pi * |antennaOffset N n * d| ^ 3 / (2 * |lam| * r ^ 2) := by
  have hphase_eq :
      sphericalPhase N d lam theta r n -
        fresnelApproxPhase N d lam (polarSinAngle theta) (polarInvRange theta r) n =
      -(2 * Real.pi / lam) * (scattererAntennaDist N d theta r n - (r - antennaOffset N n * d *
        Real.sin theta + (antennaOffset N n * d) ^ 2 * (Real.cos theta ^ 2 / (2 * r)))) := by
    rw [sphericalPhase_def, fresnelApproxPhase_def, polarSinAngle_def, polarInvRange_def]; ring
  rw [hphase_eq, abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : 0 < 2 * Real.pi), scattererAntennaDist_def]
  have hrad_eq : r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
      2 * r * antennaOffset N n * d * Real.sin theta = r ^ 2 + (antennaOffset N n * d) ^ 2 -
      2 * r * (antennaOffset N n * d) * Real.sin theta := by ring
  rw [hrad_eq]
  have hbound := abs_sqrt_dist_sub_fresnel_poly_le (theta := theta) hr hx
  calc (2 * Real.pi / |lam|) * |Real.sqrt (r ^ 2 + (antennaOffset N n * d) ^ 2 -
          2 * r * (antennaOffset N n * d) * Real.sin theta) -
          (r - antennaOffset N n * d * Real.sin theta +
            (antennaOffset N n * d) ^ 2 * (Real.cos theta ^ 2 / (2 * r)))|
      ≤ (2 * Real.pi / |lam|) * (9 * |antennaOffset N n * d| ^ 3 / (4 * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 9 * Real.pi * |antennaOffset N n * d| ^ 3 / (2 * |lam| * r ^ 2) := by ring

/-! ### Coherence Integral $\Xi(\gamma, \zeta)$ and Lemma 1 -/

/-- Asymptotic mutual coherence function
$\Xi(\gamma, \zeta) = \left|\int_{-1/2}^{1/2}
e^{j(2\pi x \gamma - 2\pi x^2 \zeta)}\,\mathrm{d}x\right|$. -/
noncomputable def fresnelCoherence (gamma zeta : ℝ) : ℝ :=
  ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
    Complex.exp (Complex.I *
      ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖

theorem fresnelCoherence_def (gamma zeta : ℝ) :
    fresnelCoherence gamma zeta =
      ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Complex.exp (Complex.I *
          ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖ := by rfl

/-- Exact discrete inner-product summation formula for $N$-element ULA
with aperture $D = N d$. -/
theorem norm_innerProduct_fresnelApproxArrayResponse
    {D c f1 : ℝ} (hc : c ≠ 0) (hf1 : f1 ≠ 0) {N : ℕ} (hN : 0 < N)
    (theta1 alpha1 theta2 alpha2 f2 : ℝ) :
    ‖∑ n : Fin N,
      star (fresnelApproxArrayResponse N (D / (N : ℝ)) c theta1 alpha1 f1 n) *
        fresnelApproxArrayResponse N (D / (N : ℝ)) c theta2 alpha2 f2 n‖ =
    ‖(1 / (N : ℂ)) * ∑ n : Fin N,
      Complex.exp (Complex.I *
        ((2 * Real.pi * (antennaOffset N n / (N : ℝ)) *
            ((D / wavelength c f1) * (theta1 - (f2 / f1) * theta2)) -
          2 * Real.pi * (antennaOffset N n / (N : ℝ)) ^ 2 *
            ((D ^ 2 / wavelength c f1) * (alpha1 - (f2 / f1) * alpha2)) : ℝ) : ℂ))‖ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have h_inv_sqrt : ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) = 1 / (N : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (le_of_lt hN_pos),
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  rw [← norm_star, star_sum]
  conv_rhs => rw [Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun n _ => ?_
  rw [fresnelApproxArrayResponse_apply, fresnelApproxArrayResponse_apply, star_mul, star_star,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal]
  have h_rearrange : ∀ a b e1 e2 : ℂ, (a * e2) * (b * e1) = (a * b) * (e1 * e2) := by
    intro a b e1 e2; ring
  rw [h_rearrange, h_inv_sqrt, ← Complex.exp_add]; congr 2
  have h_phase : fresnelApproxPhase N (D / (N : ℝ)) (wavelength c f1) theta1 alpha1 n -
      fresnelApproxPhase N (D / (N : ℝ)) (wavelength c f2) theta2 alpha2 n =
      2 * Real.pi * (antennaOffset N n / (N : ℝ)) *
        ((D / wavelength c f1) * (theta1 - (f2 / f1) * theta2)) -
      2 * Real.pi * (antennaOffset N n / (N : ℝ)) ^ 2 *
        ((D ^ 2 / wavelength c f1) * (alpha1 - (f2 / f1) * alpha2)) := by
    rw [fresnelApproxPhase_def, fresnelApproxPhase_def, wavelength_def, wavelength_def]
    field_simp [hc, hf1, hN_ne]; ring
  calc Complex.I *
          (fresnelApproxPhase N (D / (N : ℝ)) (wavelength c f1) theta1 alpha1 n : ℂ) +
        -Complex.I *
          (fresnelApproxPhase N (D / (N : ℝ)) (wavelength c f2) theta2 alpha2 n : ℂ)
      = Complex.I *
          (((fresnelApproxPhase N (D / (N : ℝ)) (wavelength c f1) theta1 alpha1 n : ℝ) : ℂ) -
            ((fresnelApproxPhase N (D / (N : ℝ)) (wavelength c f2)
              theta2 alpha2 n : ℝ) : ℂ)) := by ring
    _ = _ := by rw [← Complex.ofReal_sub, h_phase]

/-- Midpoint Riemann sum convergence on $[-1/2, 1/2]$ for every continuous function
$F : \mathbb{R} \to \mathbb{C}$. -/
theorem tendsto_midpointRiemannSum_unitInterval {F : ℝ → ℂ} (hF : Continuous F) :
    Filter.Tendsto
      (fun N : ℕ => (1 / (N : ℂ)) * ∑ n : Fin N, F (antennaOffset N n / (N : ℝ)))
      Filter.atTop
      (nhds (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have huc : UniformContinuousOn F (Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨Nat.ceil (1 / δ) + 1, fun N hN_ge => ?_⟩
  have hN : 0 < N := Nat.lt_of_lt_of_le (Nat.succ_pos _) hN_ge
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hinv_lt_δ : 1 / (N : ℝ) < δ := by
    have hceil := Nat.le_ceil (1 / δ)
    have hlt : (Nat.ceil (1 / δ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (Nat.lt_of_succ_le hN_ge)
    rw [div_lt_iff₀ hN_pos]; rw [div_le_iff₀ hδ_pos] at hceil; nlinarith
  let a : ℕ → ℝ := fun k => -1 / 2 + (k : ℝ) / (N : ℝ)
  have ha0 : a 0 = -1 / 2 := by simp [a]
  have haN : a N = 1 / 2 := by simp only [a]; field_simp [hN_ne]; ring
  have hadj : ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), F x =
      ∑ n : Fin N, ∫ x in (a n.val)..(a (n.val + 1)), F x := by
    rw [← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ => hF.intervalIntegrable _ _), ← Fin.sum_univ_eq_sum_range]
  have hstep (n : Fin N) : a (n.val + 1) - a n.val = 1 / (N : ℝ) := by
    simp only [a, Nat.cast_add, Nat.cast_one]; ring
  have hle (n : Fin N) : a n.val ≤ a (n.val + 1) := by
    linarith [hstep n, (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  have hmid (n : Fin N) : antennaOffset N n / (N : ℝ) = (a n.val + a (n.val + 1)) / 2 := by
    simp only [a, antennaOffset_def, Nat.cast_add, Nat.cast_one]; field_simp [hN_ne]; ring
  have hsub_mem (n : Fin N) : -1 / 2 ≤ a n.val ∧ a (n.val + 1) ≤ 1 / 2 := by
    refine ⟨by simp only [a]; linarith [(by positivity : (0 : ℝ) ≤ (n : ℝ) / (N : ℝ))], ?_⟩
    rw [← haN]; simp only [a]
    have hlt : ((n.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt n.isLt)
    gcongr
  have hsum_const : (1 / (N : ℂ)) * ∑ n : Fin N, F (antennaOffset N n / (N : ℝ)) =
      ∑ n : Fin N, ∫ _ in (a n.val)..(a (n.val + 1)), F (antennaOffset N n / (N : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_const, hstep n, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_natCast]
  have h_piece_le (n : Fin N) : ‖∫ x in (a n.val)..(a (n.val + 1)),
      (F (antennaOffset N n / (N : ℝ)) - F x)‖ ≤ (ε / 2) * (1 / (N : ℝ)) := by
    have hnorm_int : IntervalIntegrable (fun x => ‖F (antennaOffset N n / (N : ℝ)) - F x‖)
        MeasureTheory.volume (a n.val) (a (n.val + 1)) :=
      (intervalIntegrable_const.sub (hF.intervalIntegrable _ _)).norm
    have hmid_mem : antennaOffset N n / (N : ℝ) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      rw [hmid n, Set.mem_Icc]
      exact ⟨by linarith [(hsub_mem n).1, hle n], by linarith [(hsub_mem n).2, hle n]⟩
    calc ‖∫ x in (a n.val)..(a (n.val + 1)), (F (antennaOffset N n / (N : ℝ)) - F x)‖
        ≤ ∫ x in (a n.val)..(a (n.val + 1)), ‖F (antennaOffset N n / (N : ℝ)) - F x‖ :=
          intervalIntegral.norm_integral_le_integral_norm (hle n)
      _ ≤ ∫ _ in (a n.val)..(a (n.val + 1)), (ε / 2) := by
          refine intervalIntegral.integral_mono_on (hle n) hnorm_int
            intervalIntegrable_const fun x hx => ?_
          have hx_mem : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
            ⟨by linarith [(hsub_mem n).1, hx.1], by linarith [(hsub_mem n).2, hx.2]⟩
          have hdist_lt : dist (antennaOffset N n / (N : ℝ)) x < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hx.1, hx.2, hstep n, hmid n, hinv_lt_δ]
          rw [← dist_eq_norm]; exact le_of_lt (hδ _ hmid_mem _ hx_mem hdist_lt)
      _ = (ε / 2) * (1 / (N : ℝ)) := by
          rw [intervalIntegral.integral_const, hstep n, smul_eq_mul, mul_comm]
  rw [dist_eq_norm, hsum_const, hadj, ← Finset.sum_sub_distrib]
  calc ‖∑ n : Fin N, ((∫ _ in (a n.val)..(a (n.val + 1)), F (antennaOffset N n / (N : ℝ))) -
          ∫ x in (a n.val)..(a (n.val + 1)), F x)‖
      = ‖∑ n : Fin N,
          ∫ x in (a n.val)..(a (n.val + 1)), (F (antennaOffset N n / (N : ℝ)) - F x)‖ := by
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hF.intervalIntegrable _ _)]
    _ ≤ ∑ n : Fin N,
          ‖∫ x in (a n.val)..(a (n.val + 1)), (F (antennaOffset N n / (N : ℝ)) - F x)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ : Fin N, (ε / 2) * (1 / (N : ℝ)) := Finset.sum_le_sum fun n _ => h_piece_le n
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_ne]
    _ < ε := half_lt_self hε

/-- **Lemma 1**: As the number of ULA elements $N \to \infty$ with fixed
aperture $D = N d$, the normalized inner product
$\|\bar{\mathbf{a}}^H(\theta_1, \alpha_1, f_1)\bar{\mathbf{a}}(\theta_2, \alpha_2, f_2)\|$
converges to $\Xi(\gamma, \zeta)$ with
$\gamma = \frac{D}{\lambda_1}(\theta_1 - \frac{f_2}{f_1}\theta_2)$ and
$\zeta = \frac{D^2}{\lambda_1}(\alpha_1 - \frac{f_2}{f_1}\alpha_2)$. -/
theorem fresnelArrayInnerProduct_tendsto_fresnelCoherence
    {D c f1 : ℝ} (hc : c ≠ 0) (hf1 : f1 ≠ 0)
    (theta1 alpha1 theta2 alpha2 f2 : ℝ) :
    Filter.Tendsto
      (fun N : ℕ =>
        ‖∑ n : Fin N,
          star (fresnelApproxArrayResponse N (D / (N : ℝ)) c theta1 alpha1 f1 n) *
            fresnelApproxArrayResponse N (D / (N : ℝ)) c theta2 alpha2 f2 n‖)
      Filter.atTop
      (nhds (fresnelCoherence
        ((D / wavelength c f1) * (theta1 - (f2 / f1) * theta2))
        ((D ^ 2 / wavelength c f1) * (alpha1 - (f2 / f1) * alpha2)))) := by
  set gamma := (D / wavelength c f1) * (theta1 - (f2 / f1) * theta2)
  set zeta := (D ^ 2 / wavelength c f1) * (alpha1 - (f2 / f1) * alpha2)
  let F : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))
  have ht :=
    (tendsto_midpointRiemannSum_unitInterval (by dsimp [F]; fun_prop : Continuous F)).norm
  rw [← fresnelCoherence_def] at ht; refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  exact (norm_innerProduct_fresnelApproxArrayResponse
    hc hf1 hN theta1 alpha1 theta2 alpha2 f2).symm

/-! ### Symmetries, Far-Field Sinc, and Main-Lobe Antitonicity -/

/-- Even symmetry $\Xi(-\gamma, \zeta) = \Xi(\gamma, \zeta)$. -/
theorem fresnelCoherence_neg_left (gamma zeta : ℝ) :
    fresnelCoherence (-gamma) zeta = fresnelCoherence gamma zeta := by
  rw [fresnelCoherence_def, fresnelCoherence_def]; congr 1
  let f : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))
  have hneg : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
      ((2 * Real.pi * x * (-gamma) - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (-x) :=
    intervalIntegral.integral_congr fun x _ => by
      dsimp [f]; congr 2; exact congrArg (fun r : ℝ => (r : ℂ)) (by ring)
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) f
  rw [(by ring : -(1 / 2 : ℝ) = -1 / 2), (by ring : -(-1 / 2 : ℝ) = 1 / 2)] at hcomp
  rw [hneg, hcomp]

/-- Even symmetry $\Xi(\gamma, -\zeta) = \Xi(\gamma, \zeta)$. -/
theorem fresnelCoherence_neg_right (gamma zeta : ℝ) :
    fresnelCoherence gamma (-zeta) = fresnelCoherence gamma zeta := by
  rw [fresnelCoherence_def, fresnelCoherence_def]
  conv_rhs => rw [← norm_star, Complex.star_def, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  let g : ℝ → ℂ := fun x => starRingEnd ℂ (Complex.exp (Complex.I *
    ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ)))
  have hneg : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
      ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * (-zeta) : ℝ) : ℂ))) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (-x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp [g]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1
    have hr : 2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * (-zeta) =
        -(2 * Real.pi * (-x) * gamma - 2 * Real.pi * (-x) ^ 2 * zeta) := by ring
    rw [hr, Complex.ofReal_neg]; ring
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) g
  rw [(by ring : -(1 / 2 : ℝ) = -1 / 2), (by ring : -(-1 / 2 : ℝ) = 1 / 2)] at hcomp
  rw [hneg, hcomp]

/-- Quadrant symmetry $\Xi(\gamma, \zeta) = \Xi(|\gamma|, |\zeta|)$. -/
theorem fresnelCoherence_abs (gamma zeta : ℝ) :
    fresnelCoherence gamma zeta = fresnelCoherence |gamma| |zeta| := by
  rcases abs_cases gamma with ⟨hg, _⟩ | ⟨hg, _⟩ <;>
  rcases abs_cases zeta with ⟨hz, _⟩ | ⟨hz, _⟩
  · rw [hg, hz]
  · rw [hg, hz, fresnelCoherence_neg_right]
  · rw [hg, hz, fresnelCoherence_neg_left]
  · rw [hg, hz, fresnelCoherence_neg_left, fresnelCoherence_neg_right]

/-- Peak coherence $\Xi(0, 0) = 1$. -/
theorem fresnelCoherence_zero_zero : fresnelCoherence 0 0 = 1 := by
  rw [fresnelCoherence_def]
  simp only [mul_zero, sub_self, Complex.ofReal_zero, Complex.exp_zero,
    intervalIntegral.integral_const, mul_one, Complex.real_smul, Complex.norm_real]
  norm_num

/-- Global upper bound $\Xi(\gamma, \zeta) \le 1$. -/
theorem fresnelCoherence_le_one (gamma zeta : ℝ) : fresnelCoherence gamma zeta ≤ 1 := by
  rw [fresnelCoherence_def]
  calc ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
          ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖
      ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖Complex.exp (Complex.I *
          ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ _ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_congr fun x _ => by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    _ = 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Closed-form far-field evaluation
$\Xi(\gamma, 0) = \left|\frac{\sin(\pi\gamma)}{\pi\gamma}\right|$ for $\gamma \ne 0$. -/
theorem fresnelCoherence_zero_right {gamma : ℝ} (hgamma : gamma ≠ 0) :
    fresnelCoherence gamma 0 = |Real.sin (Real.pi * gamma) / (Real.pi * gamma)| := by
  rw [fresnelCoherence_def]
  let c : ℂ := ((2 * Real.pi * gamma : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hgamma)) Complex.I_ne_zero
  have hint_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
      ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * 0 : ℝ) : ℂ))) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (c * (x : ℂ)) :=
    intervalIntegral.integral_congr fun x _ => by dsimp [c]; congr 1; push_cast; ring
  have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id' x).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by simpa using h1.const_mul c
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x := (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x h2
    simpa [mul_div_cancel_right₀ _ hc] using h3.div_const c
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have heval : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) / c -
      Complex.exp (c * ((-1 / 2 : ℝ) : ℂ)) / c =
      ((Real.sin (Real.pi * gamma) / (Real.pi * gamma) : ℝ) : ℂ) := by
    have h1 : c * ((1 / 2 : ℝ) : ℂ) = ((Real.pi * gamma : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    have h2 : c * ((-1 / 2 : ℝ) : ℂ) = (-((Real.pi * gamma : ℝ) : ℂ)) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [← sub_div, h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    have hdiff : Complex.cos ((Real.pi * gamma : ℝ) : ℂ) +
        Complex.sin ((Real.pi * gamma : ℝ) : ℂ) * Complex.I -
        (Complex.cos ((Real.pi * gamma : ℝ) : ℂ) +
          -Complex.sin ((Real.pi * gamma : ℝ) : ℂ) * Complex.I) =
        2 * Complex.sin ((Real.pi * gamma : ℝ) : ℂ) * Complex.I := by ring
    rw [hdiff]; dsimp [c]; rw [← Complex.ofReal_sin]; push_cast
    have hpi_g : ((Real.pi * gamma : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hgamma)
    field_simp [hpi_g, Complex.I_ne_zero]
  rw [hint_eq, hftc, heval, Complex.norm_real, Real.norm_eq_abs]

/-- First far-field null: $\Xi(1, 0) = 0$. -/
theorem fresnelCoherence_one_zero : fresnelCoherence 1 0 = 0 := by
  rw [fresnelCoherence_zero_right one_ne_zero, mul_one, Real.sin_pi, zero_div, abs_zero]

/-- Side-lobe rebound: $\Xi(\frac{3}{2}, 0) = \frac{2}{3\pi} > \Xi(1, 0) = 0$. -/
theorem fresnelCoherence_three_halves_zero :
    fresnelCoherence (3 / 2) 0 = 2 / (3 * Real.pi) := by
  rw [fresnelCoherence_zero_right (by norm_num)]
  have hsin : Real.sin (Real.pi * (3 / 2)) = -1 := by
    rw [(by ring : Real.pi * (3 / 2) = Real.pi / 2 + Real.pi), Real.sin_add_pi,
      Real.sin_pi_div_two]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [hsin, abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity))]; ring

/-- Strict positivity $\Xi(\gamma, \zeta) > 0$ on the box
$|\gamma| \le \frac{1}{4}$, $|\zeta| \le 1$. -/
theorem fresnelCoherence_pos_of_box {gamma zeta : ℝ}
    (hgamma : |gamma| ≤ 1 / 4) (hzeta : |zeta| ≤ 1) :
    0 < fresnelCoherence gamma zeta := by
  rw [fresnelCoherence_def]
  let rot : ℂ := Complex.exp (Complex.I * ((Real.pi * zeta / 4 : ℝ) : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp [rot]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  let psi : ℝ → ℝ := fun x => 2 * Real.pi * x * gamma - 2 * Real.pi * (x ^ 2 - 1 / 8) * zeta
  have hnorm_eq : ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
        ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖ =
      ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I * ((psi x : ℝ) : ℂ))‖ := by
    calc ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
            ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖
        = ‖rot * ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I *
            ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖ := by
          rw [norm_mul, hrot_norm, one_mul]
      _ = ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), rot * Complex.exp (Complex.I *
            ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))‖ := by
          rw [← intervalIntegral.integral_const_mul rot (fun x : ℝ => Complex.exp (Complex.I *
            ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ)))]
      _ = ‖∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Complex.exp (Complex.I * ((psi x : ℝ) : ℂ))‖ := by
          congr 1; refine intervalIntegral.integral_congr fun x _ => ?_
          dsimp [rot, psi]
          rw [← Complex.exp_add (Complex.I * ((Real.pi * zeta / 4 : ℝ) : ℂ))
            (Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))]
          congr 1
          have hr : Real.pi * zeta / 4 +
              (2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta) =
              2 * Real.pi * x * gamma - 2 * Real.pi * (x ^ 2 - 1 / 8) * zeta := by ring
          calc Complex.I * ((Real.pi * zeta / 4 : ℝ) : ℂ) +
                Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ)
              = Complex.I * (((Real.pi * zeta / 4 : ℝ) : ℂ) +
                  ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ)) := by ring
            _ = _ := by rw [← Complex.ofReal_add, hr]
  have hpsi_bound : ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2 : ℝ), |psi x| ≤ Real.pi / 2 := by
    intro x hx
    have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx2_abs : |x ^ 2 - 1 / 8| ≤ 1 / 8 :=
      abs_le.mpr ⟨by linarith [sq_nonneg x], by nlinarith [hx.1, hx.2]⟩
    dsimp [psi]
    calc |2 * Real.pi * x * gamma - 2 * Real.pi * (x ^ 2 - 1 / 8) * zeta|
        ≤ |2 * Real.pi * x * gamma| + |2 * Real.pi * (x ^ 2 - 1 / 8) * zeta| := abs_sub _ _
      _ = 2 * Real.pi * |x| * |gamma| + 2 * Real.pi * |x ^ 2 - 1 / 8| * |zeta| := by
          simp only [abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 2 * Real.pi * (1 / 2) * (1 / 4) + 2 * Real.pi * (1 / 8) * 1 := by
          have hpi : 0 < 2 * Real.pi := Real.two_pi_pos; gcongr
      _ = Real.pi / 2 := by ring
  have hcos_nonneg :
      ∀ x ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 0 ≤ Real.cos (psi x) := fun x hx => by
    have hb := abs_le.mp (hpsi_bound x (Set.Ioc_subset_Icc_self hx))
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hcos_zero_pos : 0 < Real.cos (psi 0) := by
    have h0 : |psi 0| ≤ Real.pi / 4 := by
      dsimp [psi]
      have h : 2 * Real.pi * 0 * gamma - 2 * Real.pi * (0 ^ 2 - 1 / 8) * zeta =
          (Real.pi / 4) * zeta := by ring
      rw [h, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 4)]; nlinarith [Real.pi_pos]
    have hb := abs_le.mp h0
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
  have hint_pos : 0 < ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (psi x) :=
    intervalIntegral.integral_pos (by norm_num)
      (Continuous.continuousOn (by dsimp [psi]; fun_prop))
      hcos_nonneg ⟨0, by norm_num, hcos_zero_pos⟩
  have hre : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      Complex.exp (Complex.I * ((psi x : ℝ) : ℂ))).re =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (psi x) := by
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * ((psi x : ℝ) : ℂ)))
        MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      Continuous.intervalIntegrable (by dsimp [psi]; fun_prop) _ _
    refine (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) hint).symm.trans
      (intervalIntegral.integral_congr fun x _ => ?_)
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re]
  rw [hnorm_eq]; exact lt_of_lt_of_le hint_pos (hre ▸ Complex.re_le_norm _)

private lemma fresnelCoherence_sq_eq_double_integral (gamma zeta : ℝ) :
    fresnelCoherence gamma zeta ^ 2 =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (2 * Real.pi * (x - y) * gamma) *
          Real.cos (2 * Real.pi * (x ^ 2 - y ^ 2) * zeta) := by
  let f : ℝ → ℂ := fun x =>
    Complex.exp (Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ))
  let I : ℂ := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have h_norm_sq : fresnelCoherence gamma zeta ^ 2 = (I * starRingEnd ℂ I).re := by
    rw [fresnelCoherence_def]; change ‖I‖ ^ 2 = (I * starRingEnd ℂ I).re
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  have hprod : I * starRingEnd ℂ I = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x * starRingEnd ℂ (f y) := by
    have hI_conj : starRingEnd ℂ I = ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), starRingEnd ℂ (f y) := by
      dsimp [I]; rw [← intervalIntegral.intervalIntegral_conj]
    rw [hI_conj, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun x _ =>
      (intervalIntegral.integral_const_mul _ _).symm
  have hre_double : (I * starRingEnd ℂ I).re = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta) := by
    rw [hprod]
    have houter_int : IntervalIntegrable
        (fun x : ℝ => ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x * starRingEnd ℂ (f y))
        MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2 : ℝ) := by
      have h_eq : (fun x : ℝ => ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x * starRingEnd ℂ (f y)) =
          fun x : ℝ => f x * ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), starRingEnd ℂ (f y) := by
        ext x; rw [intervalIntegral.integral_const_mul]
      rw [h_eq]; exact (hf_cont.intervalIntegrable _ _).mul_const _
    refine (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) houter_int).symm.trans
      (intervalIntegral.integral_congr fun x _ => ?_)
    have hinner_int : IntervalIntegrable (fun y : ℝ => f x * starRingEnd ℂ (f y))
        MeasureTheory.volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine (intervalIntegral.intervalIntegral_re (𝕜 := ℂ) hinner_int).symm.trans
      (intervalIntegral.integral_congr fun y _ => ?_)
    dsimp [f]
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hr : (2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta : ℝ) =
        (2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta) -
          (2 * Real.pi * y * gamma - 2 * Real.pi * y ^ 2 * zeta) := by ring
    have harg : Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ) +
        -Complex.I * ((2 * Real.pi * y * gamma - 2 * Real.pi * y ^ 2 * zeta : ℝ) : ℂ) =
        ((2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta : ℝ) : ℂ) *
          Complex.I := by
      calc Complex.I * ((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ) +
            -Complex.I * ((2 * Real.pi * y * gamma - 2 * Real.pi * y ^ 2 * zeta : ℝ) : ℂ)
          = (((2 * Real.pi * x * gamma - 2 * Real.pi * x ^ 2 * zeta : ℝ) : ℂ) -
              ((2 * Real.pi * y * gamma - 2 * Real.pi * y ^ 2 * zeta : ℝ) : ℂ)) *
            Complex.I := by ring
        _ = _ := by rw [← Complex.ofReal_sub, hr]
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]; ring
  have h1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
  have h2 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
  have hre_neg : (I * starRingEnd ℂ I).re = ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (-2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta) := by
    rw [hre_double]
    have h_inner_neg : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Real.cos (2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          Real.cos (2 * Real.pi * (x - (-y)) * gamma -
            2 * Real.pi * (x ^ 2 - (-y) ^ 2) * zeta) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hc := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (fun y => Real.cos (2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta))
      rw [h1, h2] at hc; exact hc.symm
    rw [h_inner_neg]
    have hc := intervalIntegral.integral_comp_neg (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (fun x => ∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (2 * Real.pi * (x - (-y)) * gamma - 2 * Real.pi * (x ^ 2 - (-y) ^ 2) * zeta))
    rw [h1, h2] at hc; rw [← hc]
    exact intervalIntegral.integral_congr fun x _ =>
      intervalIntegral.integral_congr fun y _ => congrArg Real.cos (by ring)
  rw [h_norm_sq]
  have havg : (I * starRingEnd ℂ I).re =
      ((I * starRingEnd ℂ I).re + (I * starRingEnd ℂ I).re) / 2 := by ring
  rw [havg]; conv_lhs => lhs; lhs; rw [hre_double]
  conv_lhs => lhs; rhs; rw [hre_neg]
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hneg_eq : -2 * Real.pi * (x - y) * gamma - 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta =
      -(2 * Real.pi * (x - y) * gamma + 2 * Real.pi * (x ^ 2 - y ^ 2) * zeta) := by ring
  rw [hneg_eq, Real.cos_neg, Real.cos_sub, Real.cos_add]; ring

/-- Main-lobe monotonicity box predicate: $\Xi(\gamma, \zeta)$ is coordinate-wise antitone in
$(|\gamma|, |\zeta|)$ on $[0, G] \times [0, Z]$. -/
def IsMainLobeBox (G Z : ℝ) : Prop :=
  0 < G ∧ 0 < Z ∧
    ∀ gamma1 gamma2 zeta1 zeta2 : ℝ,
      0 ≤ gamma1 → gamma1 ≤ gamma2 → gamma2 ≤ G →
      0 ≤ zeta1 → zeta1 ≤ zeta2 → zeta2 ≤ Z →
      fresnelCoherence gamma2 zeta2 ≤ fresnelCoherence gamma1 zeta1

/-- $\Xi(\gamma, \zeta)$ is coordinate-wise antitone in $(|\gamma|, |\zeta|)$ on the concrete
main-lobe box $[0, \frac{1}{4}] \times [0, 1]$. -/
theorem isMainLobeBox_quarter_one : IsMainLobeBox (1 / 4) 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro gamma1 gamma2 zeta1 zeta2 hg1 hg12 hg2 hz1 hz12 hz2
  have hsq : fresnelCoherence gamma2 zeta2 ^ 2 ≤ fresnelCoherence gamma1 zeta1 ^ 2 := by
    rw [fresnelCoherence_sq_eq_double_integral, fresnelCoherence_sq_eq_double_integral]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx => ?_
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun y hy => ?_
    have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hx2y2 : |x ^ 2 - y ^ 2| ≤ 1 / 4 :=
      abs_le.mpr ⟨by linarith [sq_nonneg x, (by nlinarith [hy.1, hy.2] : y ^ 2 ≤ 1 / 4)],
        by linarith [sq_nonneg y, (by nlinarith [hx.1, hx.2] : x ^ 2 ≤ 1 / 4)]⟩
    have hcos_nonneg : ∀ (a t : ℝ), 0 ≤ t → 2 * Real.pi * |a| * t ≤ Real.pi / 2 →
        0 ≤ Real.cos (2 * Real.pi * a * t) := fun a t ht hb => by
      rw [← Real.cos_abs, abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg ht]
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, (by positivity : 0 ≤ 2 * Real.pi * |a| * t)], hb⟩
    have hcos_le : ∀ (a t1 t2 : ℝ), 0 ≤ t1 → t1 ≤ t2 → 2 * Real.pi * |a| * t2 ≤ Real.pi →
        Real.cos (2 * Real.pi * a * t2) ≤ Real.cos (2 * Real.pi * a * t1) :=
      fun a t1 t2 ht1 h12 hb => by
      rw [← Real.cos_abs (2 * Real.pi * a * t2), ← Real.cos_abs (2 * Real.pi * a * t1),
        abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg (le_trans ht1 h12),
        abs_mul, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg ht1]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hb (by gcongr)
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hg2_nonneg : 0 ≤ gamma2 := le_trans hg1 hg12
    have hz2_nonneg : 0 ≤ zeta2 := le_trans hz1 hz12
    have hb1 : 2 * Real.pi * |x - y| * gamma2 ≤ Real.pi / 2 :=
      calc 2 * Real.pi * |x - y| * gamma2 ≤ 2 * Real.pi * 1 * (1 / 4) := by gcongr
        _ = Real.pi / 2 := by ring
    have hb2 : 2 * Real.pi * |x ^ 2 - y ^ 2| * zeta2 ≤ Real.pi / 2 :=
      calc 2 * Real.pi * |x ^ 2 - y ^ 2| * zeta2 ≤ 2 * Real.pi * (1 / 4) * 1 := by gcongr
        _ = Real.pi / 2 := by ring
    have hcos1_nonneg := hcos_nonneg (x - y) gamma2 hg2_nonneg hb1
    have hcos1_le := hcos_le (x - y) gamma1 gamma2 hg1 hg12 (by linarith [Real.pi_pos])
    have hcos2_nonneg := hcos_nonneg (x ^ 2 - y ^ 2) zeta2 hz2_nonneg hb2
    have hcos2_le := hcos_le (x ^ 2 - y ^ 2) zeta1 zeta2 hz1 hz12 (by linarith [Real.pi_pos])
    exact mul_le_mul hcos1_le hcos2_le hcos2_nonneg (le_trans hcos1_nonneg hcos1_le)
  have h1 : 0 ≤ fresnelCoherence gamma1 zeta1 := norm_nonneg _
  have h2 : 0 ≤ fresnelCoherence gamma2 zeta2 := norm_nonneg _
  nlinarith

/-! ### Lemma 2 and Bilinear Beam Split Pattern -/

/-- **Lemma 2** (pointwise form on a main-lobe box): any candidate pair `(ia, id0)` inside
`[-G, G] × [-Z, Z]` has coherence at most that of the coordinate-wise nearest-neighbor pair
`(ia_min, id_min)`. -/
theorem fresnelCoherence_le_nearest_of_mem_mainLobeBox
    {Na Nd : ℕ} {G Z D lamc fc fm theta alpha : ℝ} (hBox : IsMainLobeBox G Z)
    (barTheta : Fin Na → ℝ) (barAlpha : Fin Nd → ℝ) (ia_min : Fin Na) (id_min : Fin Nd)
    {ia : Fin Na} {id0 : Fin Nd}
    (hia_min : |barTheta ia_min - (fm / fc) * theta| ≤ |barTheta ia - (fm / fc) * theta|)
    (hid_min : |barAlpha id_min - (fm / fc) * alpha| ≤ |barAlpha id0 - (fm / fc) * alpha|)
    (hia_box : |(D / lamc) * (barTheta ia - (fm / fc) * theta)| ≤ G)
    (hid_box : |(D ^ 2 / lamc) * (barAlpha id0 - (fm / fc) * alpha)| ≤ Z) :
    fresnelCoherence ((D / lamc) * (barTheta ia - (fm / fc) * theta))
        ((D ^ 2 / lamc) * (barAlpha id0 - (fm / fc) * alpha)) ≤
      fresnelCoherence ((D / lamc) * (barTheta ia_min - (fm / fc) * theta))
        ((D ^ 2 / lamc) * (barAlpha id_min - (fm / fc) * alpha)) := by
  rw [fresnelCoherence_abs,
    fresnelCoherence_abs ((D / lamc) * (barTheta ia_min - (fm / fc) * theta))]
  refine hBox.2.2 _ _ _ _ (abs_nonneg _) ?_ hia_box (abs_nonneg _) ?_ hid_box
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hia_min (abs_nonneg _)
  · rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hid_min (abs_nonneg _)

/-- **Lemma 2** (`\label{eq:s1}`, global box form): Within any main-lobe box
`IsMainLobeBox G Z` covering the sampling grid, the pair `(ia_min, id_min)` minimizing
$|\bar{\theta}_{n_a} - \frac{f_m}{f_c}\theta_l|$ and
$|\bar{\alpha}_{n_d} - \frac{f_m}{f_c}\alpha_l|$ separately maximizes the coherence objective. -/
theorem fresnelCoherence_maximizer_of_mainLobeBox
    {Na Nd : ℕ} {G Z D lamc fc fm theta alpha : ℝ} (hBox : IsMainLobeBox G Z)
    (barTheta : Fin Na → ℝ) (barAlpha : Fin Nd → ℝ) (ia_min : Fin Na) (id_min : Fin Nd)
    (hia_min : ∀ ia : Fin Na,
      |barTheta ia_min - (fm / fc) * theta| ≤ |barTheta ia - (fm / fc) * theta|)
    (hid_min : ∀ id0 : Fin Nd,
      |barAlpha id_min - (fm / fc) * alpha| ≤ |barAlpha id0 - (fm / fc) * alpha|)
    (hia_box : ∀ ia : Fin Na, |(D / lamc) * (barTheta ia - (fm / fc) * theta)| ≤ G)
    (hid_box : ∀ id0 : Fin Nd, |(D ^ 2 / lamc) * (barAlpha id0 - (fm / fc) * alpha)| ≤ Z)
    (ia : Fin Na) (id0 : Fin Nd) :
    fresnelCoherence ((D / lamc) * (barTheta ia - (fm / fc) * theta))
        ((D ^ 2 / lamc) * (barAlpha id0 - (fm / fc) * alpha)) ≤
      fresnelCoherence ((D / lamc) * (barTheta ia_min - (fm / fc) * theta))
        ((D ^ 2 / lamc) * (barAlpha id_min - (fm / fc) * alpha)) :=
  fresnelCoherence_le_nearest_of_mem_mainLobeBox hBox barTheta barAlpha ia_min id_min
    (hia_min ia) (hid_min id0) (hia_box ia) (hid_box id0)

/-- **Lemma 2** (`\label{eq:s1}`, paper hypothesis form): If a global maximizer
`(ia_star, id_star)` of (\ref{eq:Optimization1}) falls inside a main-lobe box `IsMainLobeBox G Z`,
then the separable nearest-neighbor pair `(ia_min, id_min)` is also a global maximizer. -/
theorem fresnelCoherence_maximizer_of_optimal_in_mainLobeBox
    {Na Nd : ℕ} {G Z D lamc fc fm theta alpha : ℝ} (hBox : IsMainLobeBox G Z)
    (barTheta : Fin Na → ℝ) (barAlpha : Fin Nd → ℝ) (ia_star : Fin Na) (id_star : Fin Nd)
    (hstar_max : ∀ ia : Fin Na, ∀ id0 : Fin Nd,
      fresnelCoherence ((D / lamc) * (barTheta ia - (fm / fc) * theta))
          ((D ^ 2 / lamc) * (barAlpha id0 - (fm / fc) * alpha)) ≤
        fresnelCoherence ((D / lamc) * (barTheta ia_star - (fm / fc) * theta))
          ((D ^ 2 / lamc) * (barAlpha id_star - (fm / fc) * alpha)))
    (hia_star_box : |(D / lamc) * (barTheta ia_star - (fm / fc) * theta)| ≤ G)
    (hid_star_box : |(D ^ 2 / lamc) * (barAlpha id_star - (fm / fc) * alpha)| ≤ Z)
    (ia_min : Fin Na) (id_min : Fin Nd)
    (hia_min : |barTheta ia_min - (fm / fc) * theta| ≤ |barTheta ia_star - (fm / fc) * theta|)
    (hid_min : |barAlpha id_min - (fm / fc) * alpha| ≤ |barAlpha id_star - (fm / fc) * alpha|)
    (ia : Fin Na) (id0 : Fin Nd) :
    fresnelCoherence ((D / lamc) * (barTheta ia - (fm / fc) * theta))
        ((D ^ 2 / lamc) * (barAlpha id0 - (fm / fc) * alpha)) ≤
      fresnelCoherence ((D / lamc) * (barTheta ia_min - (fm / fc) * theta))
        ((D ^ 2 / lamc) * (barAlpha id_min - (fm / fc) * alpha)) :=
  le_trans (hstar_max ia id0)
    (fresnelCoherence_le_nearest_of_mem_mainLobeBox hBox barTheta barAlpha ia_min id_min
      hia_min hid_min hia_star_box hid_star_box)

/-- Frequency-dependent angle-domain bilinear target $\frac{f_m}{f_c}\theta_l$. -/
noncomputable def bilinearAngleTarget (fc theta fm : ℝ) : ℝ := (fm / fc) * theta

theorem bilinearAngleTarget_def (fc theta fm : ℝ) :
    bilinearAngleTarget fc theta fm = (fm / fc) * theta := by rfl

/-- Frequency-dependent inverse-range bilinear target $\frac{f_m}{f_c}\alpha_l$. -/
noncomputable def bilinearInvRangeTarget (fc alpha fm : ℝ) : ℝ := (fm / fc) * alpha

theorem bilinearInvRangeTarget_def (fc alpha fm : ℝ) :
    bilinearInvRangeTarget fc alpha fm = (fm / fc) * alpha := by rfl

/-- Linear increment of $\frac{f_m}{f_c}\theta_l$ with respect to subcarrier frequency $f_m$. -/
theorem bilinearAngleTarget_sub (fc theta fm1 fm2 : ℝ) :
    bilinearAngleTarget fc theta fm1 - bilinearAngleTarget fc theta fm2 =
      (theta / fc) * (fm1 - fm2) := by
  rw [bilinearAngleTarget_def, bilinearAngleTarget_def]; ring

/-- Linear increment of $\frac{f_m}{f_c}\alpha_l$ with respect to subcarrier frequency $f_m$. -/
theorem bilinearInvRangeTarget_sub (fc alpha fm1 fm2 : ℝ) :
    bilinearInvRangeTarget fc alpha fm1 - bilinearInvRangeTarget fc alpha fm2 =
      (alpha / fc) * (fm1 - fm2) := by
  rw [bilinearInvRangeTarget_def, bilinearInvRangeTarget_def]; ring

/-- Affine-linear dependence of the angle-domain target on OFDM subcarrier index $m$. -/
theorem bilinearAngleTarget_subcarrierFreq {fc : ℝ} (hfc : fc ≠ 0) (B theta : ℝ)
    {M : ℕ} (hM : 0 < M) (m : Fin M) :
    bilinearAngleTarget fc theta (subcarrierFreq fc B M m) =
      theta * (1 - B / (2 * fc)) + (theta * B / (fc * (M : ℝ))) * (m : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [bilinearAngleTarget_def, subcarrierFreq_def]; field_simp [hfc, hM_ne]; ring

/-- Affine-linear dependence of the inverse-range target on OFDM subcarrier index $m$. -/
theorem bilinearInvRangeTarget_subcarrierFreq {fc : ℝ} (hfc : fc ≠ 0) (B alpha : ℝ)
    {M : ℕ} (hM : 0 < M) (m : Fin M) :
    bilinearInvRangeTarget fc alpha (subcarrierFreq fc B M m) =
      alpha * (1 - B / (2 * fc)) + (alpha * B / (fc * (M : ℝ))) * (m : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  rw [bilinearInvRangeTarget_def, subcarrierFreq_def]; field_simp [hfc, hM_ne]; ring

/-- The bilinear pattern targets $\frac{f_m}{f_c}\theta_l$ and $\frac{f_m}{f_c}\alpha_l$ are
linear in frequency $f_m$ and affine-linear in OFDM subcarrier index $m$. -/
theorem bilinearPattern_freq_affine {fc : ℝ} (hfc : fc ≠ 0) (B theta alpha fm : ℝ)
    {M : ℕ} (hM : 0 < M) (m : Fin M) :
    bilinearAngleTarget fc theta fm = (theta / fc) * fm ∧
      bilinearInvRangeTarget fc alpha fm = (alpha / fc) * fm ∧
      bilinearAngleTarget fc theta (subcarrierFreq fc B M m) =
        theta * (1 - B / (2 * fc)) + (theta * B / (fc * (M : ℝ))) * (m : ℝ) ∧
      bilinearInvRangeTarget fc alpha (subcarrierFreq fc B M m) =
        alpha * (1 - B / (2 * fc)) + (alpha * B / (fc * (M : ℝ))) * (m : ℝ) :=
  ⟨by rw [bilinearAngleTarget_def]; ring, by rw [bilinearInvRangeTarget_def]; ring,
    bilinearAngleTarget_subcarrierFreq hfc B theta hM m,
    bilinearInvRangeTarget_subcarrierFreq hfc B alpha hM m⟩

end Papers.arxiv_2212_08401
