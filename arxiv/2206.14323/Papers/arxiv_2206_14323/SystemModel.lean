module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitish Deshpande, Miguel R. Castellanos,
   Saeed R. Khosravirad, Jinfeng Du, Harish Viswanathan, Robert W. Heath, "A wideband
   generalization of the near-field region for extremely large phased-arrays", arXiv:2206.14323
   (v1), https://arxiv.org/abs/2206.14323. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Wideband Near-Field MISO ULA System Model

This module formalizes Section II (System model, Equations (1)–(3), Table I, and matched-filter
optimality) and the normalized system parameters of Deshpande et al., *A wideband generalization
of the near-field region for extremely large phased-arrays* (`arXiv:2206.14323v1`), using
`EuclideanSpace ℝ (Fin 2)` for planar array geometry, `SignedMeasure ℝ` / `ComplexMeasure ℝ` Dirac
point masses for time-domain impulse responses, and `EuclideanSpace ℂ (Fin N)` with its standard
complex inner product for frequency-domain channel and beamforming vectors.

## Main declarations

* `antennaCoord`, `txPos`, `rxPos`, `antennaDist`, `dist_txPos_rxPos`: $N$-element uniform linear
  array geometry along the $x$-axis and exact Euclidean antenna-to-receiver distances $r_n$.
* `fresnelDist`, `abs_antennaDist_sub_fresnelDist_le`, `antennaDist_sub_fresnelDist_isBigO`:
  second-order Fresnel expansion of $r_n$, explicit $\mathcal{O}(1/r^2)$ remainder bound, and
  asymptotic rate as $r \to \infty$.
* `wavelength`, `normDist`, `normSpacing`, `normFreq`, `normAperture`: normalized system
  parameters ($\lambda_{\mathrm{c}}, \bar{r}, \bar{d}, \bar{f}, \bar{L}$).
* `passbandImpulse`, `basebandImpulse`, `integral_passbandImpulse_downconvert`,
  `fourier_basebandImpulse_eq_channelNfWb`: Dirac vector-measure time-domain passband and
  down-converted baseband impulse responses and Fourier derivation of the frequency-domain channel.
* `channelNfWb`, `channelNfNb`, `channelFfWb`, `channelFfNb`, `channelNfWbFresnel`,
  `beamformerNfWb`, `beamformerNfNb`, `beamformerFfWb`, `beamformerFfNb`,
  `norm_inner_channelNfWb_beamformerNfWb`, `norm_inner_channelNfWb_le`: frequency-domain channel
  vectors, unit-norm beamformers (`norm_beamformer*_eq_one`), and Cauchy–Schwarz SNR optimality of
  `beamformerNfWb`.

## Source correspondence

* `main_Nitish_ieee_wcl_v10_sc.tex` (`arXiv:2206.14323v1`):
  - Section II ULA geometry (`L517-523`): `antennaCoord`, `txPos`, `rxPos`, `antennaDist`,
    `dist_txPos_rxPos`, `abs_antennaCoord_le`, `abs_antennaCoord_le_half_aperture`,
    `sub_abs_le_antennaDist`.
  - Section II Equations (1)–(3) (`L530-541`):
    `passbandImpulse`, `basebandImpulse`, `integral_passbandImpulse_downconvert`,
    `fourier_basebandImpulse_eq_channelNfWb`, `channelNfWb`.
  - Section II Table I (`\label{tab: summary channels}`, `L550-584`): `channelNfWb`, `channelNfNb`,
    `channelFfWb`, `channelFfNb`, `beamformerNfWb`, `beamformerNfNb`, `beamformerFfWb`,
    `beamformerFfNb`, `norm_channel*`, `norm_beamformer*_eq_one`,
    `norm_inner_channelNfWb_beamformerNfWb`, `norm_inner_channelNfWb_le`.
  - Section III dimensionless parameters & Fresnel expansion (`L614-625`): `fresnelDist`,
    `abs_antennaDist_sub_fresnelDist_le`, `antennaDist_sub_fresnelDist_isBigO`, `wavelength`,
    `normDist`, `normSpacing`, `normFreq`, `normAperture`.

## Formalization Notes

None for Section II.
-/

public section

namespace Papers.arxiv_2206_14323

open Complex Filter MeasureTheory Real
open scoped ComplexInnerProductSpace

/-! ### 1. ULA Geometry and Fresnel Distance Expansion -/

/-- The $x$-coordinate $d_n = \frac{2n - N + 1}{2} d$ of the $n$-th transmit antenna in an
$N$-element uniform linear array with spacing $d$ centered at the origin. -/
noncomputable def antennaCoord (N : ℕ) (d : ℝ) (n : Fin N) : ℝ :=
  (2 * (n : ℝ) - (N : ℝ) + 1) / 2 * d

theorem antennaCoord_def (N : ℕ) (d : ℝ) (n : Fin N) :
    antennaCoord N d n = (2 * (n : ℝ) - (N : ℝ) + 1) / 2 * d := by rfl

@[simp]
theorem antennaCoord_apply (N : ℕ) (d : ℝ) (n : Fin N) :
    antennaCoord N d n = (2 * (n : ℝ) - (N : ℝ) + 1) / 2 * d := by rfl

/-- Planar position $(d_n, 0)$ of the $n$-th transmit antenna in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def txPos (N : ℕ) (d : ℝ) (n : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![antennaCoord N d n, 0]

theorem txPos_def (N : ℕ) (d : ℝ) (n : Fin N) :
    txPos N d n = WithLp.toLp 2 ![antennaCoord N d n, 0] := by rfl

@[simp]
theorem txPos_apply (N : ℕ) (d : ℝ) (n : Fin N) :
    txPos N d n = WithLp.toLp 2 ![antennaCoord N d n, 0] := by rfl

/-- Planar position $(r \sin \theta, r \cos \theta)$ of the receive antenna at distance $r$ and
angle $\theta$ from the $y$-axis in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rxPos (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.sin θ, r * Real.cos θ]

theorem rxPos_def (r θ : ℝ) :
    rxPos r θ = WithLp.toLp 2 ![r * Real.sin θ, r * Real.cos θ] := by rfl

@[simp]
theorem rxPos_apply (r θ : ℝ) :
    rxPos r θ = WithLp.toLp 2 ![r * Real.sin θ, r * Real.cos θ] := by rfl

/-- Distance $r_n = \sqrt{r^2 - 2 r d_n \sin \theta + d_n^2}$ between a transmit element at
$(d_n, 0)$ and the receiver at $(r \sin \theta, r \cos \theta)$. -/
noncomputable def antennaDist (r θ dn : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2)

theorem antennaDist_def (r θ dn : ℝ) :
    antennaDist r θ dn = Real.sqrt (r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2) := by rfl

@[simp]
theorem antennaDist_apply (r θ dn : ℝ) :
    antennaDist r θ dn = Real.sqrt (r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2) := by rfl

/-- The Euclidean distance in `EuclideanSpace ℝ (Fin 2)` between the $n$-th transmit antenna
`txPos N d n` and the receiver `rxPos r θ` equals `antennaDist r θ (antennaCoord N d n)`. -/
theorem dist_txPos_rxPos (N : ℕ) (d r θ : ℝ) (n : Fin N) :
    dist (txPos N d n) (rxPos r θ) = antennaDist r θ (antennaCoord N d n) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, txPos_apply, rxPos_apply, antennaDist_apply]
  simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  congr 1
  have htrig : (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2 = r ^ 2 := by
    calc (r * Real.sin θ) ^ 2 + (r * Real.cos θ) ^ 2
        = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.sin_sq_add_cos_sq]
      _ = r ^ 2 := mul_one _
  linear_combination htrig

/-- Bound on the antenna coordinate: $|d_n| \le \frac{N - 1}{2} d$ for $d \ge 0$. -/
theorem abs_antennaCoord_le {N : ℕ} {d : ℝ} (hd : 0 ≤ d) (n : Fin N) :
    |antennaCoord N d n| ≤ ((N : ℝ) - 1) / 2 * d := by
  rw [antennaCoord_apply, abs_mul, abs_of_nonneg hd]
  refine mul_le_mul_of_nonneg_right ?_ hd
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast n.isLt
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_le_div_iff_of_pos_right two_pos,
    abs_le]
  constructor <;> linarith

/-- Bound $|d_n| \le \frac{N d}{2}$ for $d \ge 0$. -/
theorem abs_antennaCoord_le_half_aperture {N : ℕ} {d : ℝ} (hd : 0 ≤ d) (n : Fin N) :
    |antennaCoord N d n| ≤ (N : ℝ) * d / 2 := by
  refine (abs_antennaCoord_le hd n).trans ?_
  nlinarith

/-- Lower bound on `antennaDist` via the reverse triangle inequality:
$|r| - |d_n| \le r_n$. -/
theorem sub_abs_le_antennaDist (r θ dn : ℝ) : |r| - |dn| ≤ antennaDist r θ dn := by
  rw [antennaDist_apply]
  have h1 : (|r| - |dn|) ^ 2 ≤ r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2 := by
    have hsin : |r * dn * Real.sin θ| ≤ |r| * |dn| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)
    have hle : r * dn * Real.sin θ ≤ |r| * |dn| := (le_abs_self _).trans hsin
    nlinarith [sq_abs r, sq_abs dn]
  exact Real.le_sqrt_of_sq_le h1

/-- Second-order Fresnel quadratic expansion of the antenna-to-receiver distance:
$r_n^{\mathrm{Fres}} = r - d_n \sin \theta + \frac{d_n^2 \cos^2 \theta}{2 r}$. -/
noncomputable def fresnelDist (r θ dn : ℝ) : ℝ :=
  r - dn * Real.sin θ + dn ^ 2 * Real.cos θ ^ 2 / (2 * r)

theorem fresnelDist_def (r θ dn : ℝ) :
    fresnelDist r θ dn = r - dn * Real.sin θ + dn ^ 2 * Real.cos θ ^ 2 / (2 * r) := by rfl

@[simp]
theorem fresnelDist_apply (r θ dn : ℝ) :
    fresnelDist r θ dn = r - dn * Real.sin θ + dn ^ 2 * Real.cos θ ^ 2 / (2 * r) := by rfl

/-- Explicit $\mathcal{O}(1/r^2)$ remainder bound for the Fresnel distance expansion:
for $r > 0$ and $2 |d_n| \le r$,
$|r_n - r_n^{\mathrm{Fres}}| \le \frac{9}{8} \frac{|d_n|^3}{r^2}$. -/
theorem abs_antennaDist_sub_fresnelDist_le {r θ dn : ℝ} (hr : 0 < r) (hdom : 2 * |dn| ≤ r) :
    |antennaDist r θ dn - fresnelDist r θ dn| ≤ (9 / 8 : ℝ) * |dn| ^ 3 / r ^ 2 := by
  have hrad_nn : 0 ≤ r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2 := by
    have hsin : r * dn * Real.sin θ ≤ |r| * |dn| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one θ)
    nlinarith [sq_abs r, sq_abs dn, abs_of_pos hr]
  have hrn_ge : r / 2 ≤ antennaDist r θ dn := by
    have h := sub_abs_le_antennaDist r θ dn
    rw [abs_of_pos hr] at h
    linarith
  have hfres_ge : r / 2 ≤ fresnelDist r θ dn := by
    rw [fresnelDist_apply]
    have hsin : dn * Real.sin θ ≤ |dn| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg dn) (Real.abs_sin_le_one θ)
    have hsq : 0 ≤ dn ^ 2 * Real.cos θ ^ 2 / (2 * r) := by positivity
    linarith
  have hsum_ge : r ≤ antennaDist r θ dn + fresnelDist r θ dn := by linarith
  have hsum_pos : 0 < antennaDist r θ dn + fresnelDist r θ dn := lt_of_lt_of_le hr hsum_ge
  have hdiff_sq :
      antennaDist r θ dn ^ 2 - fresnelDist r θ dn ^ 2 =
        dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 / r -
          dn ^ 4 * Real.cos θ ^ 4 / (4 * r ^ 2) := by
    rw [antennaDist_apply, Real.sq_sqrt hrad_nn, fresnelDist_apply]
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hmul :
        4 * r ^ 2 *
          ((r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2) -
            (r - dn * Real.sin θ + dn ^ 2 * Real.cos θ ^ 2 / (2 * r)) ^ 2) =
          4 * r * dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 - dn ^ 4 * Real.cos θ ^ 4 := by
      have hsub :
          r - dn * Real.sin θ + dn ^ 2 * Real.cos θ ^ 2 / (2 * r) =
            (2 * r * (r - dn * Real.sin θ) + dn ^ 2 * Real.cos θ ^ 2) / (2 * r) := by
        field_simp [hr.ne']
      rw [hsub, div_pow]
      have h4r : 4 * r ^ 2 = (2 * r) ^ 2 := by ring
      rw [mul_sub, h4r, mul_div_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero two_ne_zero hr.ne'))]
      linear_combination -(4 * r ^ 2 * dn ^ 2) * htrig
    have h4r0 : 4 * r ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ h4r0
    calc 4 * r ^ 2 * ((r ^ 2 - 2 * r * dn * Real.sin θ + dn ^ 2) -
            (r - dn * Real.sin θ + dn ^ 2 * Real.cos θ ^ 2 / (2 * r)) ^ 2)
        = 4 * r * dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 - dn ^ 4 * Real.cos θ ^ 4 := hmul
      _ = 4 * r ^ 2 * (dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 / r -
            dn ^ 4 * Real.cos θ ^ 4 / (4 * r ^ 2)) := by
          field_simp [hr.ne']
  have hnum_le :
      |antennaDist r θ dn ^ 2 - fresnelDist r θ dn ^ 2| ≤
        (9 / 8 : ℝ) * |dn| ^ 3 / r := by
    rw [hdiff_sq]
    have h1 : |dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 / r| ≤ |dn| ^ 3 / r := by
      rw [abs_div, abs_of_pos hr, abs_mul, abs_mul, abs_pow, abs_pow]
      refine div_le_div_of_nonneg_right ?_ hr.le
      have hc : |Real.cos θ| ^ 2 ≤ 1 := by
        nlinarith [Real.abs_cos_le_one θ, abs_nonneg (Real.cos θ)]
      calc |dn| ^ 3 * |Real.sin θ| * |Real.cos θ| ^ 2
          ≤ |dn| ^ 3 * 1 * 1 := by
            have hs := Real.abs_sin_le_one θ
            gcongr
        _ = |dn| ^ 3 := by ring
    have h2 : |dn ^ 4 * Real.cos θ ^ 4 / (4 * r ^ 2)| ≤ |dn| ^ 4 / (4 * r ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * r ^ 2), abs_mul, abs_pow, abs_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hc : |Real.cos θ| ^ 4 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one θ) 4
      calc |dn| ^ 4 * |Real.cos θ| ^ 4 ≤ |dn| ^ 4 * 1 := by gcongr
        _ = |dn| ^ 4 := mul_one _
    have h3 : |dn| ^ 4 / (4 * r ^ 2) ≤ |dn| ^ 3 / (8 * r) := by
      have hdiv : |dn| ^ 4 / (4 * r ^ 2) = |dn| ^ 3 / (4 * r) * (|dn| / r) := by
        field_simp [hr.ne']
      rw [hdiv]
      have hratio : |dn| / r ≤ 1 / 2 := (div_le_iff₀ hr).mpr (by linarith)
      calc |dn| ^ 3 / (4 * r) * (|dn| / r)
          ≤ |dn| ^ 3 / (4 * r) * (1 / 2) := by gcongr
        _ = |dn| ^ 3 / (8 * r) := by ring
    calc |dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 / r - dn ^ 4 * Real.cos θ ^ 4 / (4 * r ^ 2)|
        ≤ |dn ^ 3 * Real.sin θ * Real.cos θ ^ 2 / r| +
            |dn ^ 4 * Real.cos θ ^ 4 / (4 * r ^ 2)| := abs_sub _ _
      _ ≤ |dn| ^ 3 / r + |dn| ^ 3 / (8 * r) := by linarith
      _ = (9 / 8 : ℝ) * |dn| ^ 3 / r := by ring
  have hprod :
      |antennaDist r θ dn - fresnelDist r θ dn| * (antennaDist r θ dn + fresnelDist r θ dn) =
        |antennaDist r θ dn ^ 2 - fresnelDist r θ dn ^ 2| := by
    rw [show antennaDist r θ dn + fresnelDist r θ dn =
        |antennaDist r θ dn + fresnelDist r θ dn| from (abs_of_pos hsum_pos).symm, ← abs_mul]
    congr 1
    ring
  calc |antennaDist r θ dn - fresnelDist r θ dn|
      = |antennaDist r θ dn ^ 2 - fresnelDist r θ dn ^ 2| /
          (antennaDist r θ dn + fresnelDist r θ dn) := by
        rw [← hprod, mul_div_cancel_right₀ _ hsum_pos.ne']
    _ ≤ ((9 / 8 : ℝ) * |dn| ^ 3 / r) / r :=
        div_le_div₀ (by positivity) hnum_le hr hsum_ge
    _ = (9 / 8 : ℝ) * |dn| ^ 3 / r ^ 2 := by ring

/-- Asymptotic $\mathcal{O}(1/r^2)$ order of the Fresnel distance remainder as $r \to \infty$. -/
theorem antennaDist_sub_fresnelDist_isBigO (θ dn : ℝ) :
    (fun r : ℝ ↦ antennaDist r θ dn - fresnelDist r θ dn) =O[atTop] (fun r : ℝ ↦ 1 / r ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(9 / 8 : ℝ) * |dn| ^ 3 + 1, ?_⟩
  rw [eventually_atTop]
  refine ⟨max 1 (2 * |dn|), fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hr)
  have hdom : 2 * |dn| ≤ r := le_trans (le_max_right _ _) hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / r ^ 2)]
  have hle := abs_antennaDist_sub_fresnelDist_le (θ := θ) hr_pos hdom
  calc |antennaDist r θ dn - fresnelDist r θ dn|
      ≤ (9 / 8 : ℝ) * |dn| ^ 3 / r ^ 2 := hle
    _ = ((9 / 8 : ℝ) * |dn| ^ 3) * (1 / r ^ 2) := by ring
    _ ≤ ((9 / 8 : ℝ) * |dn| ^ 3 + 1) * (1 / r ^ 2) := by
        gcongr; linarith

/-! ### 2. Normalized System Parameters and Channel / Beamforming Vectors (Table I) -/

/-- Carrier wavelength $\lambda_{\mathrm{c}} = c / f_{\mathrm{c}}$. -/
noncomputable def wavelength (c fc : ℝ) : ℝ := c / fc

theorem wavelength_def (c fc : ℝ) : wavelength c fc = c / fc := by rfl

@[simp]
theorem wavelength_apply (c fc : ℝ) : wavelength c fc = c / fc := by rfl

/-- Normalized distance $\bar{r} = r / \lambda_{\mathrm{c}}$. -/
noncomputable def normDist (r c fc : ℝ) : ℝ := r / wavelength c fc

theorem normDist_def (r c fc : ℝ) : normDist r c fc = r / wavelength c fc := by rfl

@[simp]
theorem normDist_apply (r c fc : ℝ) : normDist r c fc = r / wavelength c fc := by rfl

/-- Normalized inter-antenna spacing $\bar{d} = d / \lambda_{\mathrm{c}}$. -/
noncomputable def normSpacing (d c fc : ℝ) : ℝ := d / wavelength c fc

theorem normSpacing_def (d c fc : ℝ) : normSpacing d c fc = d / wavelength c fc := by rfl

@[simp]
theorem normSpacing_apply (d c fc : ℝ) : normSpacing d c fc = d / wavelength c fc := by rfl

/-- Normalized baseband frequency $\bar{f} = f / f_{\mathrm{c}}$. -/
noncomputable def normFreq (f fc : ℝ) : ℝ := f / fc

theorem normFreq_def (f fc : ℝ) : normFreq f fc = f / fc := by rfl

@[simp]
theorem normFreq_apply (f fc : ℝ) : normFreq f fc = f / fc := by rfl

/-- Normalized array aperture $\bar{L} = N \bar{d}$. -/
noncomputable def normAperture (N : ℕ) (d c fc : ℝ) : ℝ := (N : ℝ) * normSpacing d c fc

theorem normAperture_def (N : ℕ) (d c fc : ℝ) :
    normAperture N d c fc = (N : ℝ) * normSpacing d c fc := by rfl

@[simp]
theorem normAperture_apply (N : ℕ) (d c fc : ℝ) :
    normAperture N d c fc = (N : ℝ) * normSpacing d c fc := by rfl

/-- Passband time-domain channel impulse response
$[\boldsymbol{h}_{\mathrm{p}}(t)]_n = \sqrt{G} \, \delta(t - r_n / c)$ at the $n$-th transmit
antenna, represented as a signed Dirac measure on $\mathbb{R}$. -/
noncomputable def passbandImpulse (N : ℕ) (d r θ c G : ℝ) (n : Fin N) : SignedMeasure ℝ :=
  VectorMeasure.dirac (antennaDist r θ (antennaCoord N d n) / c) (Real.sqrt G)

theorem passbandImpulse_def (N : ℕ) (d r θ c G : ℝ) (n : Fin N) :
    passbandImpulse N d r θ c G n =
      VectorMeasure.dirac (antennaDist r θ (antennaCoord N d n) / c) (Real.sqrt G) := by rfl

/-- Pseudo-complex baseband equivalent time-domain channel impulse response
$[\boldsymbol{h}_{\mathrm{b}}(t)]_n = \sqrt{G} \, e^{-j 2\pi \frac{r_n}{c} f_{\mathrm{c}}} \,
\delta(t - r_n / c)$ after carrier down-conversion, represented as a complex Dirac measure on
$\mathbb{R}$. -/
noncomputable def basebandImpulse (N : ℕ) (d r θ fc c G : ℝ) (n : Fin N) : ComplexMeasure ℝ :=
  VectorMeasure.dirac (antennaDist r θ (antennaCoord N d n) / c)
    ((Real.sqrt G : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((antennaDist r θ (antennaCoord N d n) / c * fc : ℝ) : ℂ)))

theorem basebandImpulse_def (N : ℕ) (d r θ fc c G : ℝ) (n : Fin N) :
    basebandImpulse N d r θ fc c G n =
      VectorMeasure.dirac (antennaDist r θ (antennaCoord N d n) / c)
        ((Real.sqrt G : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I *
            ((antennaDist r θ (antennaCoord N d n) / c * fc : ℝ) : ℂ))) := by rfl

/-- Carrier down-conversion identity: integrating any complex test waveform $s : \mathbb{R} \to
\mathbb{C}$ modulated by $e^{-j 2\pi f_{\mathrm{c}} t}$ against the passband impulse response
equals integrating $s$ against the baseband impulse response. -/
theorem integral_passbandImpulse_downconvert (N : ℕ) (d r θ fc c G : ℝ) (n : Fin N)
    (s : ℝ → ℂ) :
    (∫ᵛ t, Complex.exp (-2 * Real.pi * Complex.I * ((fc * t : ℝ) : ℂ)) * s t
      ∂<•passbandImpulse N d r θ c G n) =
      ∫ᵛ t, s t ∂[ContinuousLinearMap.mul ℝ ℂ; basebandImpulse N d r θ fc c G n] := by
  rw [passbandImpulse_def, basebandImpulse_def, VectorMeasure.integral_dirac,
    VectorMeasure.integral_dirac]
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
    ContinuousLinearMap.mul_apply', Complex.real_smul]
  rw [show fc * (antennaDist r θ (antennaCoord N d n) / c) =
      antennaDist r θ (antennaCoord N d n) / c * fc by ring]
  ring

/-- Near-field wideband frequency-domain channel vector $\mathbf{h}_{\mathrm{nf,wb}}(f)$ in
`EuclideanSpace ℂ (Fin N)`. -/
noncomputable def channelNfWb (N : ℕ) (d r θ f fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦
    (Real.sqrt G : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((antennaDist r θ (antennaCoord N d n) / c * (fc + f) : ℝ) : ℂ))

theorem channelNfWb_def (N : ℕ) (d r θ f fc c G : ℝ) :
    channelNfWb N d r θ f fc c G = WithLp.toLp 2 fun n ↦
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        ((antennaDist r θ (antennaCoord N d n) / c * (fc + f) : ℝ) : ℂ)) := by rfl

@[simp]
theorem channelNfWb_apply (N : ℕ) (d r θ f fc c G : ℝ) (n : Fin N) :
    channelNfWb N d r θ f fc c G n =
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        ((antennaDist r θ (antennaCoord N d n) / c * (fc + f) : ℝ) : ℂ)) := by rfl

/-- Fourier transform from the baseband time-domain impulse response to the frequency-domain
channel response: integrating $e^{-j 2\pi f t}$ against `basebandImpulse` recovers the $n$-th
component of `channelNfWb`. -/
theorem fourier_basebandImpulse_eq_channelNfWb (N : ℕ) (d r θ f fc c G : ℝ) (n : Fin N) :
    (∫ᵛ t, Complex.exp (-2 * Real.pi * Complex.I * ((f * t : ℝ) : ℂ))
      ∂[ContinuousLinearMap.mul ℝ ℂ; basebandImpulse N d r θ fc c G n]) =
      channelNfWb N d r θ f fc c G n := by
  rw [basebandImpulse_def, VectorMeasure.integral_dirac, channelNfWb_apply]
  simp only [ContinuousLinearMap.mul_apply']
  rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Near-field narrowband channel vector $\mathbf{h}_{\mathrm{nf,nb}}$. -/
noncomputable def channelNfNb (N : ℕ) (d r θ fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  channelNfWb N d r θ 0 fc c G

theorem channelNfNb_def (N : ℕ) (d r θ fc c G : ℝ) :
    channelNfNb N d r θ fc c G = channelNfWb N d r θ 0 fc c G := by rfl

@[simp]
theorem channelNfNb_apply (N : ℕ) (d r θ fc c G : ℝ) (n : Fin N) :
    channelNfNb N d r θ fc c G n =
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        ((antennaDist r θ (antennaCoord N d n) / c * fc : ℝ) : ℂ)) := by
  rw [channelNfNb_def, channelNfWb_apply, add_zero]

/-- Far-field wideband channel vector $\mathbf{h}_{\mathrm{ff,wb}}(f)$. -/
noncomputable def channelFfWb (N : ℕ) (d r θ f fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦
    (Real.sqrt G : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (((r - antennaCoord N d n * Real.sin θ) / c * (fc + f) : ℝ) : ℂ))

theorem channelFfWb_def (N : ℕ) (d r θ f fc c G : ℝ) :
    channelFfWb N d r θ f fc c G = WithLp.toLp 2 fun n ↦
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        (((r - antennaCoord N d n * Real.sin θ) / c * (fc + f) : ℝ) : ℂ)) := by rfl

@[simp]
theorem channelFfWb_apply (N : ℕ) (d r θ f fc c G : ℝ) (n : Fin N) :
    channelFfWb N d r θ f fc c G n =
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        (((r - antennaCoord N d n * Real.sin θ) / c * (fc + f) : ℝ) : ℂ)) := by rfl

/-- Far-field narrowband channel vector $\mathbf{h}_{\mathrm{ff,nb}}$. -/
noncomputable def channelFfNb (N : ℕ) (d r θ fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  channelFfWb N d r θ 0 fc c G

theorem channelFfNb_def (N : ℕ) (d r θ fc c G : ℝ) :
    channelFfNb N d r θ fc c G = channelFfWb N d r θ 0 fc c G := by rfl

@[simp]
theorem channelFfNb_apply (N : ℕ) (d r θ fc c G : ℝ) (n : Fin N) :
    channelFfNb N d r θ fc c G n =
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        (((r - antennaCoord N d n * Real.sin θ) / c * fc : ℝ) : ℂ)) := by
  rw [channelFfNb_def, channelFfWb_apply, add_zero]

/-- Fresnel-approximated near-field wideband channel vector obtained by substituting
`fresnelDist` for `antennaDist` in `channelNfWb`. -/
noncomputable def channelNfWbFresnel (N : ℕ) (d r θ f fc c G : ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun n ↦
    (Real.sqrt G : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        ((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) : ℝ) : ℂ))

theorem channelNfWbFresnel_def (N : ℕ) (d r θ f fc c G : ℝ) :
    channelNfWbFresnel N d r θ f fc c G = WithLp.toLp 2 fun n ↦
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        ((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) : ℝ) : ℂ)) := by rfl

@[simp]
theorem channelNfWbFresnel_apply (N : ℕ) (d r θ f fc c G : ℝ) (n : Fin N) :
    channelNfWbFresnel N d r θ f fc c G n =
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I *
        ((fresnelDist r θ (antennaCoord N d n) / c * (fc + f) : ℝ) : ℂ)) := by rfl

/-- Near-field wideband unit-norm beamformer $\mathbf{f}_{\mathrm{nf,wb}}(f)$. -/
noncomputable def beamformerNfWb (N : ℕ) (d r θ f fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelNfWb N d r θ f fc c G

theorem beamformerNfWb_def (N : ℕ) (d r θ f fc c G : ℝ) :
    beamformerNfWb N d r θ f fc c G =
      ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelNfWb N d r θ f fc c G := by rfl

/-- Near-field narrowband unit-norm beamformer $\mathbf{f}_{\mathrm{nf,nb}}$. -/
noncomputable def beamformerNfNb (N : ℕ) (d r θ fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelNfNb N d r θ fc c G

theorem beamformerNfNb_def (N : ℕ) (d r θ fc c G : ℝ) :
    beamformerNfNb N d r θ fc c G =
      ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelNfNb N d r θ fc c G := by rfl

/-- Far-field wideband unit-norm beamformer $\mathbf{f}_{\mathrm{ff,wb}}(f)$. -/
noncomputable def beamformerFfWb (N : ℕ) (d r θ f fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelFfWb N d r θ f fc c G

theorem beamformerFfWb_def (N : ℕ) (d r θ f fc c G : ℝ) :
    beamformerFfWb N d r θ f fc c G =
      ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelFfWb N d r θ f fc c G := by rfl

/-- Far-field narrowband unit-norm beamformer $\mathbf{f}_{\mathrm{ff,nb}}$. -/
noncomputable def beamformerFfNb (N : ℕ) (d r θ fc c G : ℝ) : EuclideanSpace ℂ (Fin N) :=
  ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelFfNb N d r θ fc c G

theorem beamformerFfNb_def (N : ℕ) (d r θ fc c G : ℝ) :
    beamformerFfNb N d r θ fc c G =
      ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • channelFfNb N d r θ fc c G := by rfl

@[simp]
theorem beamformerFfNb_apply (N : ℕ) (d r θ fc c G : ℝ) (n : Fin N) :
    beamformerFfNb N d r θ fc c G n =
      ((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) * channelFfNb N d r θ fc c G n := by rfl

private lemma norm_exp_neg_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : -2 * Real.pi * Complex.I * (x : ℂ) = (((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_const_phase_vec {N : ℕ} {G : ℝ} (hG : 0 ≤ G) (φ : Fin N → ℝ) :
    ‖WithLp.toLp 2 (fun n : Fin N ↦
      (Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (φ n : ℂ)))‖ =
      Real.sqrt ((N : ℝ) * G) := by
  rw [PiLp.norm_eq_of_L2]
  have hterm : ∀ n : Fin N,
      ‖(Real.sqrt G : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (φ n : ℂ))‖ ^ 2 = G := by
    intro n
    rw [norm_mul, norm_exp_neg_two_pi_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg G), Real.sq_sqrt hG]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The channel vector $\mathbf{h}_{\mathrm{nf,wb}}(f)$ has norm $\sqrt{N G}$. -/
theorem norm_channelNfWb {N : ℕ} {G : ℝ} (hG : 0 ≤ G) (d r θ f fc c : ℝ) :
    ‖channelNfWb N d r θ f fc c G‖ = Real.sqrt ((N : ℝ) * G) := by
  rw [channelNfWb_def]
  exact norm_const_phase_vec hG _

/-- The channel vector $\mathbf{h}_{\mathrm{ff,wb}}(f)$ has norm $\sqrt{N G}$. -/
theorem norm_channelFfWb {N : ℕ} {G : ℝ} (hG : 0 ≤ G) (d r θ f fc c : ℝ) :
    ‖channelFfWb N d r θ f fc c G‖ = Real.sqrt ((N : ℝ) * G) := by
  rw [channelFfWb_def]
  exact norm_const_phase_vec hG _

/-- The channel vector $\mathbf{h}_{\mathrm{nf,nb}}$ has norm $\sqrt{N G}$. -/
theorem norm_channelNfNb {N : ℕ} {G : ℝ} (hG : 0 ≤ G) (d r θ fc c : ℝ) :
    ‖channelNfNb N d r θ fc c G‖ = Real.sqrt ((N : ℝ) * G) :=
  norm_channelNfWb hG d r θ 0 fc c

/-- The channel vector $\mathbf{h}_{\mathrm{ff,nb}}$ has norm $\sqrt{N G}$. -/
theorem norm_channelFfNb {N : ℕ} {G : ℝ} (hG : 0 ≤ G) (d r θ fc c : ℝ) :
    ‖channelFfNb N d r θ fc c G‖ = Real.sqrt ((N : ℝ) * G) :=
  norm_channelFfWb hG d r θ 0 fc c

private lemma norm_unit_bf {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    {v : EuclideanSpace ℂ (Fin N)} (hv : ‖v‖ = Real.sqrt ((N : ℝ) * G)) :
    ‖((Real.sqrt ((N : ℝ) * G))⁻¹ : ℂ) • v‖ = 1 := by
  have hNG : 0 < (N : ℝ) * G := mul_pos (Nat.cast_pos.mpr hN) hG
  have hsq : 0 < Real.sqrt ((N : ℝ) * G) := Real.sqrt_pos.mpr hNG
  rw [norm_smul, hv, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_pos hsq, inv_mul_cancel₀ hsq.ne']

/-- The near-field wideband beamformer $\mathbf{f}_{\mathrm{nf,wb}}(f)$ has unit norm. -/
theorem norm_beamformerNfWb_eq_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ f fc c : ℝ) : ‖beamformerNfWb N d r θ f fc c G‖ = 1 := by
  rw [beamformerNfWb_def]
  exact norm_unit_bf hN hG (norm_channelNfWb hG.le d r θ f fc c)

/-- The near-field narrowband beamformer $\mathbf{f}_{\mathrm{nf,nb}}$ has unit norm. -/
theorem norm_beamformerNfNb_eq_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ fc c : ℝ) : ‖beamformerNfNb N d r θ fc c G‖ = 1 := by
  rw [beamformerNfNb_def]
  exact norm_unit_bf hN hG (norm_channelNfNb hG.le d r θ fc c)

/-- The far-field wideband beamformer $\mathbf{f}_{\mathrm{ff,wb}}(f)$ has unit norm. -/
theorem norm_beamformerFfWb_eq_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ f fc c : ℝ) : ‖beamformerFfWb N d r θ f fc c G‖ = 1 := by
  rw [beamformerFfWb_def]
  exact norm_unit_bf hN hG (norm_channelFfWb hG.le d r θ f fc c)

/-- The far-field narrowband beamformer $\mathbf{f}_{\mathrm{ff,nb}}$ has unit norm. -/
theorem norm_beamformerFfNb_eq_one {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ fc c : ℝ) : ‖beamformerFfNb N d r θ fc c G‖ = 1 := by
  rw [beamformerFfNb_def]
  exact norm_unit_bf hN hG (norm_channelFfNb hG.le d r θ fc c)

/-- Matched-filter signal amplitude achieved by `beamformerNfWb`: for $N \ge 1$ and $G > 0$,
$\|\langle \mathbf{h}_{\mathrm{nf,wb}}(f), \mathbf{f}_{\mathrm{nf,wb}}(f) \rangle_{\mathbb{C}}\| =
\sqrt{N G}$. -/
theorem norm_inner_channelNfWb_beamformerNfWb {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ f fc c : ℝ) :
    ‖⟪channelNfWb N d r θ f fc c G, beamformerNfWb N d r θ f fc c G⟫‖ =
      Real.sqrt ((N : ℝ) * G) := by
  have hNG : 0 < (N : ℝ) * G := mul_pos (Nat.cast_pos.mpr hN) hG
  have hsq : 0 < Real.sqrt ((N : ℝ) * G) := Real.sqrt_pos.mpr hNG
  rw [beamformerNfWb_def, inner_smul_right, inner_self_eq_norm_sq_to_K,
    norm_channelNfWb hG.le d r θ f fc c, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_pos hsq, norm_pow, RCLike.norm_ofReal, abs_of_pos hsq, sq,
    inv_mul_cancel_left₀ hsq.ne']

/-- Cauchy–Schwarz SNR optimality of `beamformerNfWb`: among all transmit beamforming vectors
$\mathbf{w}$ with $\|\mathbf{w}\| \le 1$ (in particular all unit-norm beamformers),
`beamformerNfWb` maximizes $|\mathbf{h}_{\mathrm{nf,wb}}^*(f) \mathbf{w}|$. -/
theorem norm_inner_channelNfWb_le {N : ℕ} (hN : 0 < N) {G : ℝ} (hG : 0 < G)
    (d r θ f fc c : ℝ) {w : EuclideanSpace ℂ (Fin N)} (hw : ‖w‖ ≤ 1) :
    ‖⟪channelNfWb N d r θ f fc c G, w⟫‖ ≤
      ‖⟪channelNfWb N d r θ f fc c G, beamformerNfWb N d r θ f fc c G⟫‖ := by
  rw [norm_inner_channelNfWb_beamformerNfWb hN hG d r θ f fc c]
  calc ‖⟪channelNfWb N d r θ f fc c G, w⟫‖
      ≤ ‖channelNfWb N d r θ f fc c G‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = Real.sqrt ((N : ℝ) * G) * ‖w‖ := by rw [norm_channelNfWb hG.le d r θ f fc c]
    _ ≤ Real.sqrt ((N : ℝ) * G) * 1 := by gcongr
    _ = Real.sqrt ((N : ℝ) * G) := mul_one _

end Papers.arxiv_2206_14323
