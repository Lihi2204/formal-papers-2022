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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Near-Field Wideband XL-MIMO Channel Model and Problem Formulation

This module formalizes Section 2 of Cui and Dai (`arXiv:2212.08401v1`),
covering the near-field wideband spherical-wave channel model, array response vectors,
polar-domain sampling dictionary, and multi-slot hybrid uplink observation model.

## Main declarations

* `subcarrierFreq`, `wavelength`, `antennaSpacing`, `arrayAperture`, `fraunhoferDistance`:
  OFDM subcarrier frequencies $f_m = f_c + \frac{2m - M}{2M} B$, wavelengths $\lambda_m = c / f_m$,
  half-wavelength spacing $d = \lambda_c / 2$, array aperture $D = N d$, and Fraunhofer distance
  $2 D^2 / \lambda_c$.
* `antennaOffset`, `scattererAntennaDist`, `sphericalPhase`, `nearFieldArrayResponse`:
  exact spherical-wave propagation distance $r_l^{(n)}$ and normalized array response vector
  $\mathbf{a}(\vartheta_l, r_l, f_m)$.
* `widebandChannelVec`, `widebandChannelMatrix`: Saleh–Valenzuela multipath frequency-domain
  channel.
* `polarSampleSinAngle`, `polarSampleAngle`, `polarSampleDist`, `polarDictMatrix`,
  `polarFlatIndex`, `polarDictFlatMatrix`: polar-domain sampling grid and dictionary matrix
  $\mathbf{W}$.
* `stackedCombiningMatrix`, `uplinkReceivedSignal`, `sparsePolarSignalModel`: multi-slot pilot
  observation model.

## Source correspondence

* `scis_paper.tex` (`arXiv:2212.08401v1`), Section 2
  (`\label{sec:2}`, lines 130–205), equations `\label{eq:Channel}` (1),
  `\label{eq:ArrayResponseVector}` (2), `\label{eq:Wn}` (6), `\label{eq:SparseRecover}` (7),
  `\label{eq:MMV}` (8), and Section 4 parameter derivation (line 486).

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2212_08401

/-! ### Subcarrier Frequencies, Wavelengths, and Array Geometry -/

/-- Frequency $f_m = f_c + \frac{2m - M}{2M} B$ of the $m$-th OFDM subcarrier
($m \in \{0, \dots, M-1\}$) with carrier frequency $f_c$ and bandwidth $B$. -/
noncomputable def subcarrierFreq (fc B : ℝ) (M : ℕ) (m : Fin M) : ℝ :=
  fc + ((2 * (m : ℝ) - (M : ℝ)) / (2 * (M : ℝ))) * B

theorem subcarrierFreq_def (fc B : ℝ) (M : ℕ) (m : Fin M) :
    subcarrierFreq fc B M m = fc + ((2 * (m : ℝ) - (M : ℝ)) / (2 * (M : ℝ))) * B := by
  rfl

/-- Subcarrier frequencies lie within $[f_c - B/2, f_c + B/2]$ whenever $M \ge 1$ and $B \ge 0$. -/
theorem subcarrierFreq_mem_Icc {fc B : ℝ} (hB : 0 ≤ B) {M : ℕ} (hM : 0 < M) (m : Fin M) :
    subcarrierFreq fc B M m ∈ Set.Icc (fc - B / 2) (fc + B / 2) := by
  rw [subcarrierFreq_def, Set.mem_Icc]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm_le : (m : ℝ) ≤ (M : ℝ) := le_of_lt (Nat.cast_lt.mpr m.isLt)
  constructor
  · have h1 : (-1 : ℝ) / 2 ≤ (2 * (m : ℝ) - (M : ℝ)) / (2 * (M : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    nlinarith
  · have h2 : (2 * (m : ℝ) - (M : ℝ)) / (2 * (M : ℝ)) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    nlinarith

/-- Positivity of every subcarrier frequency when $0 \le B < 2 f_c$ and $M \ge 1$. -/
theorem subcarrierFreq_pos {fc B : ℝ} (hB : 0 ≤ B) (hB_lt : B < 2 * fc)
    {M : ℕ} (hM : 0 < M) (m : Fin M) :
    0 < subcarrierFreq fc B M m := by
  have hmem := subcarrierFreq_mem_Icc (fc := fc) hB hM m
  linarith [hmem.1]

/-- Frequency spacing between two subcarriers $m_1$ and $m_2$. -/
theorem subcarrierFreq_sub_eq (fc B : ℝ) {M : ℕ} (hM : 0 < M) (m₁ m₂ : Fin M) :
    subcarrierFreq fc B M m₁ - subcarrierFreq fc B M m₂ =
      (((m₁ : ℝ) - (m₂ : ℝ)) / (M : ℝ)) * B := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  simp only [subcarrierFreq_def]
  field_simp [hM_ne]
  ring

/-- Wavelength $\lambda = c / f$ at frequency $f$ with speed of light $c$. -/
noncomputable def wavelength (c f : ℝ) : ℝ := c / f

theorem wavelength_def (c f : ℝ) : wavelength c f = c / f := by rfl

theorem wavelength_pos {c f : ℝ} (hc : 0 < c) (hf : 0 < f) : 0 < wavelength c f :=
  div_pos hc hf

theorem wavelength_ne_zero {c f : ℝ} (hc : c ≠ 0) (hf : f ≠ 0) : wavelength c f ≠ 0 :=
  div_ne_zero hc hf

/-- Half-wavelength antenna spacing $d = \lambda_c / 2$. -/
noncomputable def antennaSpacing (c fc : ℝ) : ℝ := wavelength c fc / 2

theorem antennaSpacing_def (c fc : ℝ) : antennaSpacing c fc = wavelength c fc / 2 := by rfl

theorem antennaSpacing_pos {c fc : ℝ} (hc : 0 < c) (hfc : 0 < fc) :
    0 < antennaSpacing c fc :=
  half_pos (wavelength_pos hc hfc)

/-- Total array aperture $D = N d$ of an $N$-element uniform linear array with spacing $d$. -/
def arrayAperture (N : ℕ) (d : ℝ) : ℝ := (N : ℝ) * d

theorem arrayAperture_def (N : ℕ) (d : ℝ) : arrayAperture N d = (N : ℝ) * d := by rfl

theorem arrayAperture_pos {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    0 < arrayAperture N d :=
  mul_pos (Nat.cast_pos.mpr hN) hd

/-- Fraunhofer near-field boundary distance $r_{\mathrm{Fraunhofer}} = 2 D^2 / \lambda_c$. -/
noncomputable def fraunhoferDistance (D lamc : ℝ) : ℝ := 2 * D ^ 2 / lamc

theorem fraunhoferDistance_def (D lamc : ℝ) :
    fraunhoferDistance D lamc = 2 * D ^ 2 / lamc := by rfl

/-- Exact numerical verification of the Section 4 simulation geometry ($N = 256$,
$f_c = 100\,\mathrm{GHz}$, $c = 3 \times 10^8\,\mathrm{m/s}$, giving $\lambda_c = 3\,\mathrm{mm}$,
$d = 1.5\,\mathrm{mm}$, $D = 0.384\,\mathrm{m}$, and Fraunhofer distance $98.304\,\mathrm{m}$). -/
theorem fraunhoferDistance_std_config :
    let c : ℝ := 3e8
    let fc : ℝ := 100e9
    let N : ℕ := 256
    let lamc := wavelength c fc
    let d := antennaSpacing c fc
    let D := arrayAperture N d
    lamc = 3 / 1000 ∧ d = 3 / 2000 ∧ D = 384 / 1000 ∧
      fraunhoferDistance D lamc = 98304 / 1000 := by
  norm_num [wavelength_def, antennaSpacing_def, arrayAperture_def, fraunhoferDistance_def]

/-! ### Spherical-Wave Array Response and Saleh–Valenzuela Channel -/

/-- Centered antenna index offset $\delta_n = n - \frac{N - 1}{2}$ for $n \in \{0, \dots, N-1\}$. -/
noncomputable def antennaOffset (N : ℕ) (n : Fin N) : ℝ :=
  (n : ℝ) - ((N : ℝ) - 1) / 2

theorem antennaOffset_def (N : ℕ) (n : Fin N) :
    antennaOffset N n = (n : ℝ) - ((N : ℝ) - 1) / 2 := by rfl

/-- Reflection symmetry $\delta_{N - 1 - n} = -\delta_n$ of centered antenna offsets. -/
theorem antennaOffset_rev (N : ℕ) (n : Fin N) :
    antennaOffset N (Fin.rev n) = -antennaOffset N n := by
  simp only [antennaOffset_def, Fin.val_rev]
  rw [Nat.cast_sub (Nat.succ_le_of_lt n.isLt), Nat.cast_succ]
  ring

/-- Bound $|\delta_n| \le (N - 1)/2$ on centered antenna offsets. -/
theorem abs_antennaOffset_le {N : ℕ} (hN : 0 < N) (n : Fin N) :
    |antennaOffset N n| ≤ ((N : ℝ) - 1) / 2 := by
  rw [antennaOffset_def, abs_le]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hn1 : (n : ℝ) ≤ (N : ℝ) - 1 := by
    have : n.val ≤ N - 1 := Nat.le_sub_one_of_lt n.isLt
    have h1 : 1 ≤ N := hN
    rw [← Nat.cast_one, ← Nat.cast_sub h1]
    exact Nat.cast_le.mpr this
  constructor <;> linarith

/-- Strict bound $|\delta_n| < N / 2$ for every element of a nonempty ULA. -/
theorem abs_antennaOffset_lt {N : ℕ} (hN : 0 < N) (n : Fin N) :
    |antennaOffset N n| < (N : ℝ) / 2 :=
  lt_of_le_of_lt (abs_antennaOffset_le hN n) (by linarith)

/-- Exact spherical-wave propagation distance
$r_l^{(n)} = \sqrt{r^2 + \delta_n^2 d^2 - 2 r \delta_n d \sin\vartheta}$
from a scatterer at angle $\vartheta$ and range $r$ to the $n$-th antenna element. -/
noncomputable def scattererAntennaDist (N : ℕ) (d theta r : ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
    2 * r * antennaOffset N n * d * Real.sin theta)

theorem scattererAntennaDist_def (N : ℕ) (d theta r : ℝ) (n : Fin N) :
    scattererAntennaDist N d theta r n =
      Real.sqrt (r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
        2 * r * antennaOffset N n * d * Real.sin theta) := by rfl

private lemma radicand_eq_sum_squares (r x s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) :
    r ^ 2 + x ^ 2 - 2 * r * x * s = (r * s - x) ^ 2 + (r * c) ^ 2 := by
  calc
    r ^ 2 + x ^ 2 - 2 * r * x * s = r ^ 2 * (s ^ 2 + c ^ 2) + x ^ 2 - 2 * r * x * s := by
      rw [hsc, mul_one]
    _ = (r * s - x) ^ 2 + (r * c) ^ 2 := by ring

/-- The squared distance radicand is nonnegative for every real parameter tuple. -/
theorem scattererAntennaDist_radicand_nonneg (N : ℕ) (d theta r : ℝ) (n : Fin N) :
    0 ≤ r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
      2 * r * antennaOffset N n * d * Real.sin theta := by
  have h := radicand_eq_sum_squares r (antennaOffset N n * d) (Real.sin theta) (Real.cos theta)
    (Real.sin_sq_add_cos_sq theta)
  have halg : r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
      2 * r * antennaOffset N n * d * Real.sin theta =
      r ^ 2 + (antennaOffset N n * d) ^ 2 -
      2 * r * (antennaOffset N n * d) * Real.sin theta := by ring
  rw [halg, h]
  positivity

/-- Positivity of $r_l^{(n)}$ whenever $r > 0$ and $\vartheta \in (-\pi/2, \pi/2)$. -/
theorem scattererAntennaDist_pos (N : ℕ) (d : ℝ) {theta r : ℝ} (hr : 0 < r)
    (htheta : theta ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (n : Fin N) :
    0 < scattererAntennaDist N d theta r n := by
  rw [scattererAntennaDist_def, Real.sqrt_pos]
  have h := radicand_eq_sum_squares r (antennaOffset N n * d) (Real.sin theta) (Real.cos theta)
    (Real.sin_sq_add_cos_sq theta)
  have halg : r ^ 2 + (antennaOffset N n) ^ 2 * d ^ 2 -
      2 * r * antennaOffset N n * d * Real.sin theta =
      r ^ 2 + (antennaOffset N n * d) ^ 2 -
      2 * r * (antennaOffset N n * d) * Real.sin theta := by ring
  rw [halg, h]
  have hcos : 0 < Real.cos theta := Real.cos_pos_of_mem_Ioo htheta
  have hrc : 0 < (r * Real.cos theta) ^ 2 := sq_pos_of_pos (mul_pos hr hcos)
  linarith [sq_nonneg (r * Real.sin theta - antennaOffset N n * d)]

/-- Exact spherical-wave propagation phase
$\phi_{l,m}^{(n)} = -\frac{2\pi}{\lambda}(r_l^{(n)} - r)$. -/
noncomputable def sphericalPhase (N : ℕ) (d lam theta r : ℝ) (n : Fin N) : ℝ :=
  -(2 * Real.pi / lam) * (scattererAntennaDist N d theta r n - r)

theorem sphericalPhase_def (N : ℕ) (d lam theta r : ℝ) (n : Fin N) :
    sphericalPhase N d lam theta r n =
      -(2 * Real.pi / lam) * (scattererAntennaDist N d theta r n - r) := by rfl

/-- Conventional far-field planar-wave phase
$\frac{2\pi}{\lambda} \delta_n d \sin\vartheta$. -/
noncomputable def farFieldPhase (N : ℕ) (d lam theta : ℝ) (n : Fin N) : ℝ :=
  (2 * Real.pi / lam) * antennaOffset N n * d * Real.sin theta

theorem farFieldPhase_def (N : ℕ) (d lam theta : ℝ) (n : Fin N) :
    farFieldPhase N d lam theta n =
      (2 * Real.pi / lam) * antennaOffset N n * d * Real.sin theta := by rfl

/-- Near-field spherical-wave array response vector
$\mathbf{a}(\vartheta, r, f) = \frac{1}{\sqrt{N}}
[e^{j \phi^{(0)}}, \dots, e^{j \phi^{(N-1)}}]^T$. -/
noncomputable def nearFieldArrayResponse (N : ℕ) (d c theta r f : ℝ) : Fin N → ℂ :=
  fun n => ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (sphericalPhase N d (wavelength c f) theta r n : ℂ))

theorem nearFieldArrayResponse_apply (N : ℕ) (d c theta r f : ℝ) (n : Fin N) :
    nearFieldArrayResponse N d c theta r f n =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          (sphericalPhase N d (wavelength c f) theta r n : ℂ)) := by rfl

/-- Every entry of $\mathbf{a}(\vartheta, r, f)$ has modulus $1 / \sqrt{N}$ for $N \ge 1$. -/
theorem norm_nearFieldArrayResponse_apply {N : ℕ} (hN : 0 < N)
    (d c theta r f : ℝ) (n : Fin N) :
    ‖nearFieldArrayResponse N d c theta r f n‖ = 1 / Real.sqrt (N : ℝ) := by
  rw [nearFieldArrayResponse_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hexp :
      ‖Complex.exp (Complex.I * (sphericalPhase N d (wavelength c f) theta r n : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [hexp, mul_one]

/-- The near-field array response vector has unit Euclidean energy
$\sum_{n=0}^{N-1} |a_n(\vartheta, r, f)|^2 = 1$ for every $N \ge 1$. -/
theorem sum_normSq_nearFieldArrayResponse {N : ℕ} (hN : 0 < N) (d c theta r f : ℝ) :
    ∑ n : Fin N, ‖nearFieldArrayResponse N d c theta r f n‖ ^ 2 = 1 := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  simp only [norm_nearFieldArrayResponse_apply hN, one_div, inv_pow, Real.sq_sqrt hN_nonneg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hN_ne

/-- Frequency-domain Saleh–Valenzuela multipath channel vector
$\mathbf{h}_m = \sqrt{\frac{N}{L}} \sum_{l=0}^{L-1} g_{l,m} e^{-j \frac{2\pi}{\lambda_m} r_l}
\mathbf{a}(\vartheta_l, r_l, f_m)$ at subcarrier $m$. -/
noncomputable def widebandChannelVec (N L M : ℕ) (d c fc B : ℝ)
    (g : Fin L → Fin M → ℂ) (theta r : Fin L → ℝ) (m : Fin M) : Fin N → ℂ :=
  fun n =>
    ((Real.sqrt ((N : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
      ∑ l : Fin L, g l m *
        Complex.exp (-Complex.I *
          ((2 * Real.pi / wavelength c (subcarrierFreq fc B M m) * r l : ℝ) : ℂ)) *
        nearFieldArrayResponse N d c (theta l) (r l) (subcarrierFreq fc B M m) n

theorem widebandChannelVec_apply (N L M : ℕ) (d c fc B : ℝ)
    (g : Fin L → Fin M → ℂ) (theta r : Fin L → ℝ) (m : Fin M) (n : Fin N) :
    widebandChannelVec N L M d c fc B g theta r m n =
      ((Real.sqrt ((N : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ l : Fin L, g l m *
          Complex.exp (-Complex.I *
            ((2 * Real.pi / wavelength c (subcarrierFreq fc B M m) * r l : ℝ) : ℂ)) *
          nearFieldArrayResponse N d c (theta l) (r l) (subcarrierFreq fc B M m) n := by rfl

/-- Wideband antenna-by-subcarrier channel matrix
$\mathbf{H} = [\mathbf{h}_0, \dots, \mathbf{h}_{M-1}]$. -/
noncomputable def widebandChannelMatrix (N L M : ℕ) (d c fc B : ℝ)
    (g : Fin L → Fin M → ℂ) (theta r : Fin L → ℝ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n m => widebandChannelVec N L M d c fc B g theta r m n

theorem widebandChannelMatrix_apply (N L M : ℕ) (d c fc B : ℝ)
    (g : Fin L → Fin M → ℂ) (theta r : Fin L → ℝ) (n : Fin N) (m : Fin M) :
    widebandChannelMatrix N L M d c fc B g theta r n m =
      widebandChannelVec N L M d c fc B g theta r m n := by rfl

/-! ### Polar-Domain Sampling Dictionary and Uplink Observation Model -/

/-- Sampled sine-angle $\sin\bar{\vartheta}_{n_a} = \frac{2(n_a - 1) - N_a}{N_a}$ for 0-based index
`ia : Fin Na` ($n_a = \mathrm{ia} + 1 \in \{1, \dots, N_a\}$). -/
noncomputable def polarSampleSinAngle (Na : ℕ) (ia : Fin Na) : ℝ :=
  (2 * (ia : ℝ) - (Na : ℝ)) / (Na : ℝ)

theorem polarSampleSinAngle_def (Na : ℕ) (ia : Fin Na) :
    polarSampleSinAngle Na ia = (2 * (ia : ℝ) - (Na : ℝ)) / (Na : ℝ) := by rfl

/-- Every sampled sine-angle lies in $[-1, 1)$ when $N_a \ge 1$. -/
theorem polarSampleSinAngle_mem_Ico {Na : ℕ} (hNa : 0 < Na) (ia : Fin Na) :
    polarSampleSinAngle Na ia ∈ Set.Ico (-1 : ℝ) 1 := by
  rw [polarSampleSinAngle_def, Set.mem_Ico]
  have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
  have hia0 : (0 : ℝ) ≤ (ia : ℝ) := Nat.cast_nonneg _
  have hia1 : (ia : ℝ) < (Na : ℝ) := Nat.cast_lt.mpr ia.isLt
  constructor
  · rw [le_div_iff₀ hNa_pos]
    linarith
  · rw [div_lt_iff₀ hNa_pos]
    linarith

/-- Sampled physical AoA
$\bar{\vartheta}_{n_a} = \arcsin\left(\frac{2(n_a - 1) - N_a}{N_a}\right)$. -/
noncomputable def polarSampleAngle (Na : ℕ) (ia : Fin Na) : ℝ :=
  Real.arcsin (polarSampleSinAngle Na ia)

theorem sin_polarSampleAngle {Na : ℕ} (hNa : 0 < Na) (ia : Fin Na) :
    Real.sin (polarSampleAngle Na ia) = polarSampleSinAngle Na ia := by
  have h := polarSampleSinAngle_mem_Ico hNa ia
  exact Real.sin_arcsin h.1 (le_of_lt h.2)

theorem cos_sq_polarSampleAngle {Na : ℕ} (hNa : 0 < Na) (ia : Fin Na) :
    Real.cos (polarSampleAngle Na ia) ^ 2 = 1 - (polarSampleSinAngle Na ia) ^ 2 := by
  have hsc := Real.sin_sq_add_cos_sq (polarSampleAngle Na ia)
  rw [sin_polarSampleAngle hNa ia] at hsc
  linarith

/-- Sampled near-field distance
$\bar{r}_{n_d, n_a} = \frac{D^2 \cos^2 \bar{\vartheta}_{n_a}}{2 \beta^2 \lambda_c n_d}$
for 0-based indices `id : Fin Nd` ($n_d = \mathrm{id} + 1$) and
`ia : Fin Na` ($n_a = \mathrm{ia} + 1$). -/
noncomputable def polarSampleDist (Na Nd : ℕ) (D beta lamc : ℝ)
    (id : Fin Nd) (ia : Fin Na) : ℝ :=
  D ^ 2 * Real.cos (polarSampleAngle Na ia) ^ 2 / (2 * beta ^ 2 * lamc * ((id : ℝ) + 1))

theorem polarSampleDist_def (Na Nd : ℕ) (D beta lamc : ℝ) (id : Fin Nd) (ia : Fin Na) :
    polarSampleDist Na Nd D beta lamc id ia =
      D ^ 2 * Real.cos (polarSampleAngle Na ia) ^ 2 /
        (2 * beta ^ 2 * lamc * ((id : ℝ) + 1)) := by rfl

theorem polarSampleDist_nonneg {Na Nd : ℕ} (hNa : 0 < Na) {D beta lamc : ℝ}
    (hlamc : 0 < lamc) (id : Fin Nd) (ia : Fin Na) :
    0 ≤ polarSampleDist Na Nd D beta lamc id ia := by
  rw [polarSampleDist_def, cos_sq_polarSampleAngle hNa ia]
  have hmem := polarSampleSinAngle_mem_Ico hNa ia
  have hcos : 0 ≤ 1 - (polarSampleSinAngle Na ia) ^ 2 := by
    nlinarith [hmem.1, hmem.2]
  have hden : 0 ≤ 2 * beta ^ 2 * lamc * ((id : ℝ) + 1) := by positivity
  exact div_nonneg (mul_nonneg (sq_nonneg D) hcos) hden

theorem polarSampleDist_pos {Na Nd : ℕ} (hNa : 0 < Na) {D beta lamc : ℝ}
    (hD : 0 < D) (hbeta : beta ≠ 0) (hlamc : 0 < lamc) (id : Fin Nd)
    {ia : Fin Na} (hia : 0 < ia.val) :
    0 < polarSampleDist Na Nd D beta lamc id ia := by
  rw [polarSampleDist_def, cos_sq_polarSampleAngle hNa ia]
  have hNa_pos : (0 : ℝ) < (Na : ℝ) := Nat.cast_pos.mpr hNa
  have hia_pos : (0 : ℝ) < (ia : ℝ) := Nat.cast_pos.mpr hia
  have hmem := polarSampleSinAngle_mem_Ico hNa ia
  have h1 : 0 < 1 + polarSampleSinAngle Na ia := by
    rw [polarSampleSinAngle_def]
    have hgt : -1 < (2 * (ia : ℝ) - (Na : ℝ)) / (Na : ℝ) := by
      rw [lt_div_iff₀ hNa_pos]
      linarith
    linarith
  have h2 : 0 < 1 - polarSampleSinAngle Na ia := by linarith [hmem.2]
  have hcos : 0 < 1 - (polarSampleSinAngle Na ia) ^ 2 := by
    have hfac : 1 - (polarSampleSinAngle Na ia) ^ 2 =
        (1 - polarSampleSinAngle Na ia) * (1 + polarSampleSinAngle Na ia) := by ring
    rw [hfac]
    exact mul_pos h2 h1
  have hid : (0 : ℝ) < (id : ℝ) + 1 := by positivity
  have hbeta2 : 0 < beta ^ 2 := sq_pos_of_ne_zero hbeta
  positivity

/-- Polar-domain dictionary matrix $\mathbf{W} = [\mathbf{W}_1, \dots, \mathbf{W}_{N_d}]$
indexed by `Fin Nd × Fin Na`. -/
noncomputable def polarDictMatrix (N Na Nd : ℕ) (d c fc D beta : ℝ) :
    Matrix (Fin N) (Fin Nd × Fin Na) ℂ :=
  Matrix.of fun n p =>
    nearFieldArrayResponse N d c (polarSampleAngle Na p.2)
      (polarSampleDist Na Nd D beta (wavelength c fc) p.1 p.2) fc n

theorem polarDictMatrix_apply (N Na Nd : ℕ) (d c fc D beta : ℝ) (n : Fin N)
    (id : Fin Nd) (ia : Fin Na) :
    polarDictMatrix N Na Nd d c fc D beta n (id, ia) =
      nearFieldArrayResponse N d c (polarSampleAngle Na ia)
        (polarSampleDist Na Nd D beta (wavelength c fc) id ia) fc n := by rfl

/-- Canonical row-major equivalence `Fin Nd × Fin Na ≃ Fin (Na * Nd)` corresponding to the
1-based flattened index $(n_d - 1) N_a + n_a$. -/
def polarFlatIndex (Na Nd : ℕ) : Fin Nd × Fin Na ≃ Fin (Na * Nd) where
  toFun p := ⟨p.1.val * Na + p.2.val, by
    have h1 : p.1.val + 1 ≤ Nd := p.1.isLt
    calc p.1.val * Na + p.2.val < p.1.val * Na + Na := Nat.add_lt_add_left p.2.isLt _
      _ = (p.1.val + 1) * Na := by ring
      _ ≤ Nd * Na := Nat.mul_le_mul_right Na h1
      _ = Na * Nd := Nat.mul_comm Nd Na⟩
  invFun idx :=
    have hNa : 0 < Na := Nat.pos_of_ne_zero fun h0 => by
      have hlt := idx.isLt
      simp [h0] at hlt
    (⟨idx.val / Na, (Nat.div_lt_iff_lt_mul hNa).mpr (Nat.mul_comm Na Nd ▸ idx.isLt)⟩,
     ⟨idx.val % Na, Nat.mod_lt idx.val hNa⟩)
  left_inv p := by
    have hNa : 0 < Na := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    ext
    · dsimp
      rw [Nat.mul_comm p.1.val Na, Nat.mul_add_div hNa, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp
      rw [Nat.mul_comm p.1.val Na, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    ext
    dsimp
    rw [Nat.mul_comm (idx.val / Na) Na]
    exact Nat.div_add_mod idx.val Na

@[simp]
theorem polarFlatIndex_apply_val (Na Nd : ℕ) (id : Fin Nd) (ia : Fin Na) :
    (polarFlatIndex Na Nd (id, ia)).val = id.val * Na + ia.val := by rfl

/-- Flattened polar-domain representation matrix $\mathbf{W} \in \mathbb{C}^{N \times N_a N_d}$. -/
noncomputable def polarDictFlatMatrix (N Na Nd : ℕ) (d c fc D beta : ℝ) :
    Matrix (Fin N) (Fin (Na * Nd)) ℂ :=
  (polarDictMatrix N Na Nd d c fc D beta).submatrix id (polarFlatIndex Na Nd).symm

/-- Stacked hybrid combining matrix $\mathbf{A} = [\mathbf{A}_1^T, \dots, \mathbf{A}_P^T]^T
\in \mathbb{C}^{P N_{\mathrm{RF}} \times N}$. -/
def stackedCombiningMatrix (P Nrf N : ℕ) (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin N) ℂ :=
  Matrix.of fun pr n => Ap pr.1 pr.2 n

@[simp]
theorem stackedCombiningMatrix_apply (P Nrf N : ℕ)
    (Ap : Fin P → Matrix (Fin Nrf) (Fin N) ℂ) (p : Fin P) (r : Fin Nrf) (n : Fin N) :
    stackedCombiningMatrix P Nrf N Ap (p, r) n = Ap p r n := by rfl

/-- Multi-subcarrier received uplink pilot signal
$\mathbf{Y} = \mathbf{A}\mathbf{H} + \mathbf{N}$. -/
def uplinkReceivedSignal {P Nrf N M : ℕ}
    (A : Matrix (Fin P × Fin Nrf) (Fin N) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ)
    (Nmat : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin M) ℂ :=
  A * H + Nmat

/-- Polar-domain MMV sparse recovery signal model
$\mathbf{Y} = \mathbf{A}\mathbf{W}\bar{\mathbf{H}} + \mathbf{N}$. -/
def sparsePolarSignalModel {P Nrf N K M : ℕ}
    (A : Matrix (Fin P × Fin Nrf) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin K) ℂ)
    (Hbar : Matrix (Fin K) (Fin M) ℂ)
    (Nmat : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    Matrix (Fin P × Fin Nrf) (Fin M) ℂ :=
  A * W * Hbar + Nmat

/-- Consistency between antenna-domain channel $\mathbf{H} = \mathbf{W}\bar{\mathbf{H}}$ and the
polar-domain MMV observation model. -/
theorem uplinkReceivedSignal_eq_sparsePolarSignalModel {P Nrf N K M : ℕ}
    (A : Matrix (Fin P × Fin Nrf) (Fin N) ℂ)
    (W : Matrix (Fin N) (Fin K) ℂ)
    (Hbar : Matrix (Fin K) (Fin M) ℂ)
    (Nmat : Matrix (Fin P × Fin Nrf) (Fin M) ℂ) :
    uplinkReceivedSignal A (W * Hbar) Nmat = sparsePolarSignalModel A W Hbar Nmat := by
  simp only [uplinkReceivedSignal, sparsePolarSignalModel, Matrix.mul_assoc]

end Papers.arxiv_2212_08401
