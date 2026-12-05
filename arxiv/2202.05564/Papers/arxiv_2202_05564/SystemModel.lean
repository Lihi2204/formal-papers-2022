module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, Yandi Cao, Weidong
   Li, David Gesbert, "A Partial Reciprocity-based Channel Prediction Framework for FDD Massive
   MIMO with High Mobility", arXiv:2202.05564 (v1), https://arxiv.org/abs/2202.05564, DOI:
   https://doi.org/10.1109/TWC.2022.3178499. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Wideband FDD UPA Channel Model and Partial Reciprocity

Formalizes the wideband frequency-division duplex (FDD) uniform planar array (UPA) OFDM system
model, horizontal and vertical spatial steering vectors, unitary FDD steering-vector rotation
matrices, Doppler-frequency reciprocity, multipath uplink/downlink channels, and a standing
non-vacuity witness on the 3GPP NR band n65 parameters from Section 2 of `arXiv:2202.05564v1`.

## Main declarations

- `Papers.arxiv_2202_05564.UpaArray`: UPA and OFDM parameters (`N_f`, `N_h`, `N_v`, `f_Δ`,
  `f^u`, `f^d`, `l_h`, `l_v`, `c`), physical positivity `UpaArray.IsPhysical`, and the 3GPP NR
  band n65 array `nrN65Array`.
- `Papers.arxiv_2202_05564.MultipathChannel`: shared multipath parameters across uplink and
  downlink with physical validity `MultipathChannel.IsPhysical` and a 2-path high-mobility witness
  `nrN65SampleChannel`, plus `standing_hypotheses_nonvacuous`.
- `Papers.arxiv_2202_05564.subcarrierFreq`, `Papers.arxiv_2202_05564.dopplerShift`, and
  `Papers.arxiv_2202_05564.dopplerShift_reciprocity`.
- `Papers.arxiv_2202_05564.steerHoriz`, `Papers.arxiv_2202_05564.steerVert`,
  `Papers.arxiv_2202_05564.steerVec`, unit-modulus and norm identities.
- `Papers.arxiv_2202_05564.horizRotMatrix`, `Papers.arxiv_2202_05564.vertRotMatrix`,
  `Papers.arxiv_2202_05564.spatialRotMatrix`, `spatialRotMatrix_mem_unitaryGroup`, and
  `steerVec_dl_eq_spatialRotMatrix_mulVec`.
- `Papers.arxiv_2202_05564.ulPathChannel` and `Papers.arxiv_2202_05564.dlPathChannel`.

## Source correspondence

- Section 2 (`bare_jrnl.tex`, lines 305–373): `UpaArray`, `MultipathChannel`, `subcarrierFreq`.
- `\eqref{ul mutiplath channel }`: `ulPathChannel`, `UpaArray.ulChannel`.
- `\eqref{ul steer vector}`, `\eqref{ul horizontal steer vector}`,
  `\eqref{ul vertical steer vector}`: `steerVec`, `steerHoriz`, `steerVert`.
- `\eqref{dl multipath channel}`: `dlPathChannel`, `UpaArray.dlChannel`.
- `\eqref{reciprocity}`: `dopplerShift_reciprocity`, shared angles/delays in `MultipathChannel`.
- `\eqref{steer vector rotation}`, `\eqref{horizontal steer vector rotation}`,
  `\eqref{vertical steer vector rotation}`: `spatialRotMatrix`, `horizRotMatrix`, `vertRotMatrix`,
  `steerVec_dl_eq_spatialRotMatrix_mulVec`.

## Formalization Notes

None for the definitions in this module.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2202_05564

/-! ### 1. UPA/OFDM Array Parameters and Shared Multipath Specification -/

/-- Wideband FDD UPA/OFDM parameters: subcarrier count `numSubcarriers`, horizontal antenna
count `numHoriz`, vertical antenna count `numVert`, subcarrier spacing `subcarrierSpacing`,
uplink and downlink carrier frequencies `ulCenterFreq` and `dlCenterFreq`, horizontal and vertical
element spacings `horizSpacing` and `vertSpacing`, and propagation speed `speedOfLight`. -/
@[ext]
structure UpaArray where
  /-- Number of OFDM subcarriers (`N_f`). -/
  numSubcarriers : ℕ
  /-- Number of horizontal antenna elements (`N_h`). -/
  numHoriz : ℕ
  /-- Number of vertical antenna elements (`N_v`). -/
  numVert : ℕ
  /-- OFDM subcarrier spacing (`f_Δ > 0`). -/
  subcarrierSpacing : ℝ
  /-- Uplink carrier center frequency (`f^u > 0`). -/
  ulCenterFreq : ℝ
  /-- Downlink carrier center frequency (`f^d > 0`). -/
  dlCenterFreq : ℝ
  /-- Horizontal antenna element spacing (`l_h > 0`). -/
  horizSpacing : ℝ
  /-- Vertical antenna element spacing (`l_v > 0`). -/
  vertSpacing : ℝ
  /-- Propagation speed (`c > 0`). -/
  speedOfLight : ℝ

/-- Total number of base-station antennas `N_t = N_h * N_v`. -/
def UpaArray.numAntennas (arr : UpaArray) : ℕ :=
  arr.numHoriz * arr.numVert

/-- Definitional expansion of `UpaArray.numAntennas`. -/
theorem UpaArray.numAntennas_def (arr : UpaArray) :
    arr.numAntennas = arr.numHoriz * arr.numVert := by rfl

/-- Physical positivity predicate for a wideband FDD UPA array. -/
def UpaArray.IsPhysical (arr : UpaArray) : Prop :=
  0 < arr.numSubcarriers ∧ 0 < arr.numHoriz ∧ 0 < arr.numVert ∧
    0 < arr.subcarrierSpacing ∧ 0 < arr.ulCenterFreq ∧ 0 < arr.dlCenterFreq ∧
    0 < arr.horizSpacing ∧ 0 < arr.vertSpacing ∧ 0 < arr.speedOfLight

/-- Definitional characterization of `UpaArray.IsPhysical`. -/
theorem UpaArray.isPhysical_def (arr : UpaArray) :
    arr.IsPhysical ↔
      0 < arr.numSubcarriers ∧ 0 < arr.numHoriz ∧ 0 < arr.numVert ∧
      0 < arr.subcarrierSpacing ∧ 0 < arr.ulCenterFreq ∧ 0 < arr.dlCenterFreq ∧
      0 < arr.horizSpacing ∧ 0 < arr.vertSpacing ∧ 0 < arr.speedOfLight := Iff.rfl

/-- Characterization of `UpaArray.IsPhysical` via positivity of all parameters. -/
@[simp, grind =]
theorem UpaArray.isPhysical_iff (arr : UpaArray) :
    arr.IsPhysical ↔
      0 < arr.numSubcarriers ∧ 0 < arr.numHoriz ∧ 0 < arr.numVert ∧
      0 < arr.subcarrierSpacing ∧ 0 < arr.ulCenterFreq ∧ 0 < arr.dlCenterFreq ∧
      0 < arr.horizSpacing ∧ 0 < arr.vertSpacing ∧ 0 < arr.speedOfLight := Iff.rfl

/-- Number of antennas of a physical UPA array is strictly positive. -/
theorem UpaArray.numAntennas_pos {arr : UpaArray} (harr : arr.IsPhysical) :
    0 < arr.numAntennas :=
  Nat.mul_pos harr.2.1 harr.2.2.1

/-- Concrete 3GPP NR band n65 wideband FDD UPA array (`N_v = 2`, `N_h = 8`, `N_f = 612`
corresponding to 51 resource blocks at `30 kHz` subcarrier spacing, `f^u = 1.92 GHz`,
`f^d = 2.11 GHz`, half-wavelength DL element spacing `l_h = l_v = c / (2 f^d)`). -/
noncomputable def nrN65Array : UpaArray where
  numSubcarriers := 612
  numHoriz := 8
  numVert := 2
  subcarrierSpacing := 30000
  ulCenterFreq := 1920000000
  dlCenterFreq := 2110000000
  horizSpacing := 300000000 / (2 * 2110000000)
  vertSpacing := 300000000 / (2 * 2110000000)
  speedOfLight := 300000000

@[simp]
theorem nrN65Array_numSubcarriers : nrN65Array.numSubcarriers = 612 := by rfl

@[simp]
theorem nrN65Array_numHoriz : nrN65Array.numHoriz = 8 := by rfl

@[simp]
theorem nrN65Array_numVert : nrN65Array.numVert = 2 := by rfl

@[simp]
theorem nrN65Array_subcarrierSpacing : nrN65Array.subcarrierSpacing = 30000 := by rfl

@[simp]
theorem nrN65Array_ulCenterFreq : nrN65Array.ulCenterFreq = 1920000000 := by rfl

@[simp]
theorem nrN65Array_dlCenterFreq : nrN65Array.dlCenterFreq = 2110000000 := by rfl

@[simp]
theorem nrN65Array_horizSpacing : nrN65Array.horizSpacing = 300000000 / (2 * 2110000000) := by rfl

@[simp]
theorem nrN65Array_vertSpacing : nrN65Array.vertSpacing = 300000000 / (2 * 2110000000) := by rfl

@[simp]
theorem nrN65Array_speedOfLight : nrN65Array.speedOfLight = 300000000 := by rfl

@[simp]
theorem nrN65Array_numAntennas : nrN65Array.numAntennas = 16 := by rfl

/-- The concrete 3GPP NR n65 array satisfies `UpaArray.IsPhysical`. -/
theorem isPhysical_nrN65Array : nrN65Array.IsPhysical := by
  rw [UpaArray.isPhysical_iff, nrN65Array_numSubcarriers, nrN65Array_numHoriz,
    nrN65Array_numVert, nrN65Array_subcarrierSpacing, nrN65Array_ulCenterFreq,
    nrN65Array_dlCenterFreq, nrN65Array_horizSpacing, nrN65Array_vertSpacing,
    nrN65Array_speedOfLight]
  norm_num

/-- Shared multipath physical parameters across uplink and downlink with `P` propagation paths,
encoding reciprocal zenith angle `θ_p`, azimuth angle `φ_p`, propagation delay `τ_p`, velocity
direction cosine `cos φ_p^v`, user speed `v`, and frequency-dependent path complex gains. -/
@[ext]
structure MultipathChannel (P : ℕ) where
  /-- Uplink complex path gains (`β_p^u`). -/
  ulGain : Fin P → ℂ
  /-- Downlink complex path gains (`β_p^d`). -/
  dlGain : Fin P → ℂ
  /-- Reciprocal zenith angles (`θ_p`). -/
  zenith : Fin P → ℝ
  /-- Reciprocal azimuth angles (`φ_p`). -/
  azimuth : Fin P → ℝ
  /-- Reciprocal path delays (`τ_p`). -/
  delay : Fin P → ℝ
  /-- Cosine of angle between path direction and user velocity vector (`cos \varphi_p`). -/
  speedAngleCos : Fin P → ℝ
  /-- User speed (`v`). -/
  velocity : ℝ

/-- Physical validity predicate for a `P`-path channel: at least one active path, nonnegative
user speed, nonnegative propagation delays, valid velocity-direction cosines `|cos φ_p| ≤ 1`, and
nonzero uplink/downlink path gains. -/
def MultipathChannel.IsPhysical {P : ℕ} (ch : MultipathChannel P) : Prop :=
  0 < P ∧ 0 ≤ ch.velocity ∧ (∀ p, 0 ≤ ch.delay p) ∧ (∀ p, |ch.speedAngleCos p| ≤ 1) ∧
    (∀ p, ch.ulGain p ≠ 0) ∧ (∀ p, ch.dlGain p ≠ 0)

/-- Definitional expansion of `MultipathChannel.IsPhysical`. -/
theorem MultipathChannel.isPhysical_def {P : ℕ} (ch : MultipathChannel P) :
    ch.IsPhysical ↔
      0 < P ∧ 0 ≤ ch.velocity ∧ (∀ p, 0 ≤ ch.delay p) ∧ (∀ p, |ch.speedAngleCos p| ≤ 1) ∧
        (∀ p, ch.ulGain p ≠ 0) ∧ (∀ p, ch.dlGain p ≠ 0) := Iff.rfl

/-- Characterization of `MultipathChannel.IsPhysical`. -/
@[simp, grind =]
theorem MultipathChannel.isPhysical_iff {P : ℕ} (ch : MultipathChannel P) :
    ch.IsPhysical ↔
      0 < P ∧ 0 ≤ ch.velocity ∧ (∀ p, 0 ≤ ch.delay p) ∧ (∀ p, |ch.speedAngleCos p| ≤ 1) ∧
        (∀ p, ch.ulGain p ≠ 0) ∧ (∀ p, ch.dlGain p ≠ 0) := Iff.rfl

/-- Concrete two-path FDD channel instance (distinct delays, distinct non-trivial angles, distinct
nonzero complex gains, and `350 km/h ≈ 97.22 m/s` high-mobility user speed). -/
noncomputable def nrN65SampleChannel : MultipathChannel 2 where
  ulGain := fun p ↦ if (p : ℕ) = 0 then 1 else (1 : ℂ) / 2 + Complex.I / 3
  dlGain := fun p ↦ if (p : ℕ) = 0 then (3 : ℂ) / 4 - Complex.I / 5 else (2 : ℂ) / 5
  zenith := fun p ↦ if (p : ℕ) = 0 then Real.pi / 3 else Real.pi / 4
  azimuth := fun p ↦ if (p : ℕ) = 0 then Real.pi / 6 else Real.pi / 3
  delay := fun p ↦ if (p : ℕ) = 0 then (1 : ℝ) / 10000000 else (3 : ℝ) / 10000000
  speedAngleCos := fun p ↦ if (p : ℕ) = 0 then (4 : ℝ) / 5 else -(3 : ℝ) / 5
  velocity := 350 / 3.6

@[simp]
theorem nrN65SampleChannel_ulGain (p : Fin 2) :
    nrN65SampleChannel.ulGain p =
      if (p : ℕ) = 0 then 1 else (1 : ℂ) / 2 + Complex.I / 3 := by rfl

@[simp]
theorem nrN65SampleChannel_dlGain (p : Fin 2) :
    nrN65SampleChannel.dlGain p =
      if (p : ℕ) = 0 then (3 : ℂ) / 4 - Complex.I / 5 else (2 : ℂ) / 5 := by rfl

@[simp]
theorem nrN65SampleChannel_zenith (p : Fin 2) :
    nrN65SampleChannel.zenith p = if (p : ℕ) = 0 then Real.pi / 3 else Real.pi / 4 := by rfl

@[simp]
theorem nrN65SampleChannel_azimuth (p : Fin 2) :
    nrN65SampleChannel.azimuth p = if (p : ℕ) = 0 then Real.pi / 6 else Real.pi / 3 := by rfl

@[simp]
theorem nrN65SampleChannel_delay (p : Fin 2) :
    nrN65SampleChannel.delay p =
      if (p : ℕ) = 0 then (1 : ℝ) / 10000000 else (3 : ℝ) / 10000000 := by rfl

@[simp]
theorem nrN65SampleChannel_speedAngleCos (p : Fin 2) :
    nrN65SampleChannel.speedAngleCos p =
      if (p : ℕ) = 0 then (4 : ℝ) / 5 else -(3 : ℝ) / 5 := by rfl

@[simp]
theorem nrN65SampleChannel_velocity : nrN65SampleChannel.velocity = 350 / 3.6 := by rfl

/-- The sample two-path channel satisfies `MultipathChannel.IsPhysical`. -/
theorem isPhysical_nrN65SampleChannel : nrN65SampleChannel.IsPhysical := by
  rw [MultipathChannel.isPhysical_iff]
  refine ⟨by norm_num, by rw [nrN65SampleChannel_velocity]; norm_num, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p
    · simp
    · simp; norm_num
  · intro p; fin_cases p <;> simp <;> norm_num
  · intro p; fin_cases p
    · simp
    · simp [Complex.ext_iff]
  · intro p; fin_cases p
    · simp [Complex.ext_iff]
    · simp

/-! ### 2. Subcarrier Grid and Doppler Partial Reciprocity -/

/-- The `n`-th OFDM subcarrier frequency `f_0 + n f_Δ` for `0 ≤ n < N_f`. -/
def subcarrierFreq (f0 fΔ : ℝ) {N_f : ℕ} (n : Fin N_f) : ℝ :=
  f0 + (n : ℝ) * fΔ

/-- Definitional expansion of `subcarrierFreq`. -/
theorem subcarrierFreq_def (f0 fΔ : ℝ) {N_f : ℕ} (n : Fin N_f) :
    subcarrierFreq f0 fΔ n = f0 + (n : ℝ) * fΔ := by rfl

/-- Pointwise evaluation of `subcarrierFreq`. -/
@[simp, grind =]
theorem subcarrierFreq_apply (f0 fΔ : ℝ) {N_f : ℕ} (n : Fin N_f) :
    subcarrierFreq f0 fΔ n = f0 + (n : ℝ) * fΔ := by rfl

/-- Doppler frequency shift `v cos(φ) f / c` for user speed `v`, velocity direction cosine
`cos(φ)`, carrier frequency `f`, and propagation speed `c`. -/
noncomputable def dopplerShift (velocity speedAngleCos freq speedOfLight : ℝ) : ℝ :=
  velocity * speedAngleCos * freq / speedOfLight

/-- Definitional expansion of `dopplerShift`. -/
theorem dopplerShift_def (velocity speedAngleCos freq speedOfLight : ℝ) :
    dopplerShift velocity speedAngleCos freq speedOfLight =
      velocity * speedAngleCos * freq / speedOfLight := by rfl

/-- Pointwise evaluation of `dopplerShift`. -/
@[simp, grind =]
theorem dopplerShift_apply (velocity speedAngleCos freq speedOfLight : ℝ) :
    dopplerShift velocity speedAngleCos freq speedOfLight =
      velocity * speedAngleCos * freq / speedOfLight := by rfl

/-- Partial Doppler reciprocity between uplink and downlink carrier frequencies: when velocity,
direction cosine, downlink frequency, and propagation speed are nonzero,
`w^u / w^d = f^u / f^d`. -/
theorem dopplerShift_reciprocity {velocity speedAngleCos fU fD c : ℝ}
    (hv : velocity ≠ 0) (hu : speedAngleCos ≠ 0) (hfD : fD ≠ 0) (hc : c ≠ 0) :
    dopplerShift velocity speedAngleCos fU c / dopplerShift velocity speedAngleCos fD c =
      fU / fD := by
  rw [dopplerShift_def, dopplerShift_def]
  field_simp [hv, hu, hfD, hc]

/-- Joint non-vacuity of all standing system-model and partial-reciprocity assumptions on the
concrete 3GPP NR band n65 array and 2-path high-mobility witness. -/
theorem standing_hypotheses_nonvacuous :
    nrN65Array.IsPhysical ∧ nrN65SampleChannel.IsPhysical ∧
      nrN65Array.ulCenterFreq < nrN65Array.dlCenterFreq ∧
      nrN65SampleChannel.delay 0 ≠ nrN65SampleChannel.delay 1 ∧
      ∀ p : Fin 2,
        dopplerShift nrN65SampleChannel.velocity (nrN65SampleChannel.speedAngleCos p)
            nrN65Array.ulCenterFreq nrN65Array.speedOfLight /
          dopplerShift nrN65SampleChannel.velocity (nrN65SampleChannel.speedAngleCos p)
            nrN65Array.dlCenterFreq nrN65Array.speedOfLight =
          nrN65Array.ulCenterFreq / nrN65Array.dlCenterFreq := by
  refine ⟨isPhysical_nrN65Array, isPhysical_nrN65SampleChannel, by simp; norm_num,
    by simp; norm_num, fun p ↦ ?_⟩
  refine dopplerShift_reciprocity (by simp; norm_num) ?_ (by simp) (by simp)
  fin_cases p <;> simp

/-! ### 3. Horizontal, Vertical, and Full UPA Steering Vectors -/

/-- Horizontal UPA steering vector component
`i ↦ exp(j 2π (l_h f / c) i cos θ cos φ)`. -/
noncomputable def steerHoriz (N_h : ℕ) (lh freq c θ φ : ℝ) (i : Fin N_h) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (lh * freq / c) * (i : ℝ) *
    Real.cos θ * Real.cos φ : ℝ) : ℂ))

/-- Definitional expansion of `steerHoriz`. -/
theorem steerHoriz_def (N_h : ℕ) (lh freq c θ φ : ℝ) (i : Fin N_h) :
    steerHoriz N_h lh freq c θ φ i =
      Complex.exp (Complex.I * ((2 * Real.pi * (lh * freq / c) * (i : ℝ) *
        Real.cos θ * Real.cos φ : ℝ) : ℂ)) := by rfl

/-- Entrywise evaluation of `steerHoriz`. -/
@[simp, grind =]
theorem steerHoriz_apply (N_h : ℕ) (lh freq c θ φ : ℝ) (i : Fin N_h) :
    steerHoriz N_h lh freq c θ φ i =
      Complex.exp (Complex.I * ((2 * Real.pi * (lh * freq / c) * (i : ℝ) *
        Real.cos θ * Real.cos φ : ℝ) : ℂ)) := by rfl

/-- Vertical UPA steering vector component `i ↦ exp(j 2π (l_v f / c) i cos θ)`. -/
noncomputable def steerVert (N_v : ℕ) (lv freq c θ : ℝ) (i : Fin N_v) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (lv * freq / c) * (i : ℝ) * Real.cos θ : ℝ) : ℂ))

/-- Definitional expansion of `steerVert`. -/
theorem steerVert_def (N_v : ℕ) (lv freq c θ : ℝ) (i : Fin N_v) :
    steerVert N_v lv freq c θ i =
      Complex.exp (Complex.I * ((2 * Real.pi * (lv * freq / c) * (i : ℝ) *
        Real.cos θ : ℝ) : ℂ)) := by rfl

/-- Entrywise evaluation of `steerVert`. -/
@[simp, grind =]
theorem steerVert_apply (N_v : ℕ) (lv freq c θ : ℝ) (i : Fin N_v) :
    steerVert N_v lv freq c θ i =
      Complex.exp (Complex.I * ((2 * Real.pi * (lv * freq / c) * (i : ℝ) *
        Real.cos θ : ℝ) : ℂ)) := by rfl

/-- Full UPA steering vector as the Kronecker product `α_h(θ, φ) ⊗ α_v(θ)` indexed by
`Fin N_h × Fin N_v`. -/
noncomputable def steerVec (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) : Fin N_h × Fin N_v → ℂ :=
  fun ij ↦ steerHoriz N_h lh freq c θ φ ij.1 * steerVert N_v lv freq c θ ij.2

/-- Definitional expansion of `steerVec`. -/
theorem steerVec_def (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) :
    steerVec N_h N_v lh lv freq c θ φ =
      fun ij ↦ steerHoriz N_h lh freq c θ φ ij.1 * steerVert N_v lv freq c θ ij.2 := by rfl

/-- Entrywise evaluation of `steerVec`. -/
@[simp, grind =]
theorem steerVec_apply (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) (ij : Fin N_h × Fin N_v) :
    steerVec N_h N_v lh lv freq c θ φ ij =
      steerHoriz N_h lh freq c θ φ ij.1 * steerVert N_v lv freq c θ ij.2 := by rfl

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma star_exp_I_ofReal_mul_self (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- Every entry of `steerHoriz` has unit modulus. -/
theorem norm_steerHoriz (N_h : ℕ) (lh freq c θ φ : ℝ) (i : Fin N_h) :
    ‖steerHoriz N_h lh freq c θ φ i‖ = 1 :=
  norm_exp_I_ofReal _

/-- Every entry of `steerVert` has unit modulus. -/
theorem norm_steerVert (N_v : ℕ) (lv freq c θ : ℝ) (i : Fin N_v) :
    ‖steerVert N_v lv freq c θ i‖ = 1 :=
  norm_exp_I_ofReal _

/-- Every entry of `steerVec` has unit modulus. -/
theorem norm_steerVec (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) (ij : Fin N_h × Fin N_v) :
    ‖steerVec N_h N_v lh lv freq c θ φ ij‖ = 1 := by
  rw [steerVec_apply, norm_mul, norm_steerHoriz, norm_steerVert, one_mul]

/-- Squared Euclidean norm of `steerVec` equals the number of UPA antennas `N_h * N_v`. -/
theorem sum_normSq_steerVec (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) :
    ∑ ij : Fin N_h × Fin N_v, Complex.normSq (steerVec N_h N_v lh lv freq c θ φ ij) =
      (N_h * N_v : ℝ) := by
  simp only [Complex.normSq_eq_norm_sq, norm_steerVec, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]

/-- Self inner product `αᴴ α` of `steerVec` equals `(N_h * N_v : ℂ)`. -/
theorem star_steerVec_dotProduct_self (N_h N_v : ℕ) (lh lv freq c θ φ : ℝ) :
    star (steerVec N_h N_v lh lv freq c θ φ) ⬝ᵥ steerVec N_h N_v lh lv freq c θ φ =
      ((N_h * N_v : ℕ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, steerVec_apply, star_mul']
  calc
    ∑ ij : Fin N_h × Fin N_v,
        star (steerHoriz N_h lh freq c θ φ ij.1) * star (steerVert N_v lv freq c θ ij.2) *
          (steerHoriz N_h lh freq c θ φ ij.1 * steerVert N_v lv freq c θ ij.2)
      = ∑ _ij : Fin N_h × Fin N_v, (1 : ℂ) := Finset.sum_congr rfl fun ij _ ↦ by
          rw [mul_mul_mul_comm, steerHoriz_apply, star_exp_I_ofReal_mul_self, steerVert_apply,
            star_exp_I_ofReal_mul_self, one_mul]
    _ = ((N_h * N_v : ℕ) : ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ### 4. FDD Uplink-to-Downlink Steering Rotation Matrices -/

/-- Horizontal frequency-shift diagonal rotation matrix `R_h(θ, φ)` mapping uplink horizontal
steering phases to downlink phases. -/
noncomputable def horizRotMatrix (N_h : ℕ) (lh fU fD c θ φ : ℝ) : Matrix (Fin N_h) (Fin N_h) ℂ :=
  Matrix.diagonal fun i ↦ Complex.exp (Complex.I * ((2 * Real.pi * (lh * (fD - fU) / c) *
    (i : ℝ) * Real.cos θ * Real.cos φ : ℝ) : ℂ))

/-- Definitional expansion of `horizRotMatrix`. -/
theorem horizRotMatrix_def (N_h : ℕ) (lh fU fD c θ φ : ℝ) :
    horizRotMatrix N_h lh fU fD c θ φ =
      Matrix.diagonal fun (i : Fin N_h) ↦ Complex.exp (Complex.I * ((2 * Real.pi *
        (lh * (fD - fU) / c) * (i : ℝ) * Real.cos θ * Real.cos φ : ℝ) : ℂ)) := by rfl

/-- Entrywise evaluation of `horizRotMatrix`. -/
@[simp, grind =]
theorem horizRotMatrix_apply (N_h : ℕ) (lh fU fD c θ φ : ℝ) (i j : Fin N_h) :
    horizRotMatrix N_h lh fU fD c θ φ i j =
      if i = j then
        Complex.exp (Complex.I * ((2 * Real.pi * (lh * (fD - fU) / c) *
          (i : ℝ) * Real.cos θ * Real.cos φ : ℝ) : ℂ))
      else 0 := by
  rw [horizRotMatrix_def, Matrix.diagonal_apply]

/-- Vertical frequency-shift diagonal rotation matrix `R_v(θ)` mapping uplink vertical steering
phases to downlink phases. -/
noncomputable def vertRotMatrix (N_v : ℕ) (lv fU fD c θ : ℝ) : Matrix (Fin N_v) (Fin N_v) ℂ :=
  Matrix.diagonal fun i ↦ Complex.exp (Complex.I * ((2 * Real.pi * (lv * (fD - fU) / c) *
    (i : ℝ) * Real.cos θ : ℝ) : ℂ))

/-- Definitional expansion of `vertRotMatrix`. -/
theorem vertRotMatrix_def (N_v : ℕ) (lv fU fD c θ : ℝ) :
    vertRotMatrix N_v lv fU fD c θ =
      Matrix.diagonal fun (i : Fin N_v) ↦ Complex.exp (Complex.I * ((2 * Real.pi *
        (lv * (fD - fU) / c) * (i : ℝ) * Real.cos θ : ℝ) : ℂ)) := by rfl

/-- Entrywise evaluation of `vertRotMatrix`. -/
@[simp, grind =]
theorem vertRotMatrix_apply (N_v : ℕ) (lv fU fD c θ : ℝ) (i j : Fin N_v) :
    vertRotMatrix N_v lv fU fD c θ i j =
      if i = j then
        Complex.exp (Complex.I * ((2 * Real.pi * (lv * (fD - fU) / c) *
          (i : ℝ) * Real.cos θ : ℝ) : ℂ))
      else 0 := by
  rw [vertRotMatrix_def, Matrix.diagonal_apply]

/-- Full spatial rotation matrix `R(θ, φ) = R_h(θ, φ) ⊗ R_v(θ)` converting an uplink UPA
steering vector into a downlink UPA steering vector. -/
noncomputable def spatialRotMatrix (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    Matrix (Fin N_h × Fin N_v) (Fin N_h × Fin N_v) ℂ :=
  horizRotMatrix N_h lh fU fD c θ φ ⊗ₖ vertRotMatrix N_v lv fU fD c θ

/-- Definitional expansion of `spatialRotMatrix`. -/
theorem spatialRotMatrix_def (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    spatialRotMatrix N_h N_v lh lv fU fD c θ φ =
      horizRotMatrix N_h lh fU fD c θ φ ⊗ₖ vertRotMatrix N_v lv fU fD c θ := by rfl

/-- Entrywise evaluation of `spatialRotMatrix`. -/
@[simp, grind =]
theorem spatialRotMatrix_apply (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ)
    (ij₁ ij₂ : Fin N_h × Fin N_v) :
    spatialRotMatrix N_h N_v lh lv fU fD c θ φ ij₁ ij₂ =
      horizRotMatrix N_h lh fU fD c θ φ ij₁.1 ij₂.1 *
        vertRotMatrix N_v lv fU fD c θ ij₁.2 ij₂.2 := by rfl

private lemma diagonal_exp_mem_unitary {ι : Type*} [DecidableEq ι] [Fintype ι] (θ : ι → ℝ) :
    Matrix.diagonal (fun i ↦ Complex.exp (Complex.I * (θ i : ℂ))) ∈
      Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
  constructor
  · ext i
    exact star_exp_I_ofReal_mul_self (θ i)
  · ext i
    rw [Pi.mul_apply, Pi.star_apply, mul_comm]
    exact star_exp_I_ofReal_mul_self (θ i)

/-- `horizRotMatrix` is a unitary matrix. -/
theorem horizRotMatrix_mem_unitaryGroup (N_h : ℕ) (lh fU fD c θ φ : ℝ) :
    horizRotMatrix N_h lh fU fD c θ φ ∈ Matrix.unitaryGroup (Fin N_h) ℂ :=
  diagonal_exp_mem_unitary _

/-- `vertRotMatrix` is a unitary matrix. -/
theorem vertRotMatrix_mem_unitaryGroup (N_v : ℕ) (lv fU fD c θ : ℝ) :
    vertRotMatrix N_v lv fU fD c θ ∈ Matrix.unitaryGroup (Fin N_v) ℂ :=
  diagonal_exp_mem_unitary _

/-- `spatialRotMatrix` is a unitary matrix. -/
theorem spatialRotMatrix_mem_unitaryGroup (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    spatialRotMatrix N_h N_v lh lv fU fD c θ φ ∈ Matrix.unitaryGroup (Fin N_h × Fin N_v) ℂ :=
  Matrix.kronecker_mem_unitary
    (horizRotMatrix_mem_unitaryGroup N_h lh fU fD c θ φ)
    (vertRotMatrix_mem_unitaryGroup N_v lv fU fD c θ)

/-- Unitary property `(R(θ, φ))ᴴ * R(θ, φ) = 1`. -/
@[simp]
theorem spatialRotMatrix_conjTranspose_mul_self (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    (spatialRotMatrix N_h N_v lh lv fU fD c θ φ)ᴴ * spatialRotMatrix N_h N_v lh lv fU fD c θ φ =
      1 := by
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff'.mp (spatialRotMatrix_mem_unitaryGroup N_h N_v lh lv fU fD c θ φ))

/-- Unitary property `R(θ, φ) * (R(θ, φ))ᴴ = 1`. -/
@[simp]
theorem spatialRotMatrix_mul_conjTranspose_self (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    spatialRotMatrix N_h N_v lh lv fU fD c θ φ * (spatialRotMatrix N_h N_v lh lv fU fD c θ φ)ᴴ =
      1 := by
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.mem_unitaryGroup_iff.mp (spatialRotMatrix_mem_unitaryGroup N_h N_v lh lv fU fD c θ φ))

/-- Horizontal steering rotation relation: `R_h(θ, φ) *ᵥ α_h^u(θ, φ) = α_h^d(θ, φ)`. -/
theorem steerHoriz_dl_eq_horizRotMatrix_mulVec (N_h : ℕ) (lh fU fD c θ φ : ℝ) :
    horizRotMatrix N_h lh fU fD c θ φ *ᵥ steerHoriz N_h lh fU c θ φ =
      steerHoriz N_h lh fD c θ φ := by
  ext i
  rw [horizRotMatrix_def, Matrix.mulVec_diagonal, steerHoriz_apply, steerHoriz_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Vertical steering rotation relation: `R_v(θ) *ᵥ α_v^u(θ) = α_v^d(θ)`. -/
theorem steerVert_dl_eq_vertRotMatrix_mulVec (N_v : ℕ) (lv fU fD c θ : ℝ) :
    vertRotMatrix N_v lv fU fD c θ *ᵥ steerVert N_v lv fU c θ =
      steerVert N_v lv fD c θ := by
  ext i
  rw [vertRotMatrix_def, Matrix.mulVec_diagonal, steerVert_apply, steerVert_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Uplink-to-downlink steering vector transformation via `R_h(θ, φ) ⊗ R_v(θ)`. -/
theorem steerVec_dl_eq_spatialRotMatrix_mulVec (N_h N_v : ℕ) (lh lv fU fD c θ φ : ℝ) :
    spatialRotMatrix N_h N_v lh lv fU fD c θ φ *ᵥ steerVec N_h N_v lh lv fU c θ φ =
      steerVec N_h N_v lh lv fD c θ φ := by
  rw [spatialRotMatrix_def, steerVec_def, Matrix.kronecker_mulVec_mul,
    steerHoriz_dl_eq_horizRotMatrix_mulVec, steerVert_dl_eq_vertRotMatrix_mulVec]
  rfl

/-! ### 5. Multipath Uplink and Downlink Frequency-Domain Channels -/

/-- Uplink spatial channel vector at time `t` and frequency `freq` in the `P`-path model. -/
noncomputable def ulPathChannel (N_h N_v P : ℕ) (lh lv fU c : ℝ) (ch : MultipathChannel P)
    (t freq : ℝ) : Fin N_h × Fin N_v → ℂ :=
  fun ij ↦ ∑ p : Fin P, ch.ulGain p *
    steerVec N_h N_v lh lv fU c (ch.zenith p) (ch.azimuth p) ij *
    Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p +
      dopplerShift ch.velocity (ch.speedAngleCos p) fU c * t : ℝ) : ℂ))

/-- Definitional expansion of `ulPathChannel`. -/
theorem ulPathChannel_def (N_h N_v P : ℕ) (lh lv fU c : ℝ) (ch : MultipathChannel P)
    (t freq : ℝ) :
    ulPathChannel N_h N_v P lh lv fU c ch t freq =
      fun ij ↦ ∑ p : Fin P, ch.ulGain p *
        steerVec N_h N_v lh lv fU c (ch.zenith p) (ch.azimuth p) ij *
        Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p +
          dopplerShift ch.velocity (ch.speedAngleCos p) fU c * t : ℝ) : ℂ)) := by rfl

/-- Entrywise formula for `ulPathChannel`. -/
@[simp, grind =]
theorem ulPathChannel_apply (N_h N_v P : ℕ) (lh lv fU c : ℝ) (ch : MultipathChannel P)
    (t freq : ℝ) (ij : Fin N_h × Fin N_v) :
    ulPathChannel N_h N_v P lh lv fU c ch t freq ij =
      ∑ p : Fin P, ch.ulGain p *
        steerVec N_h N_v lh lv fU c (ch.zenith p) (ch.azimuth p) ij *
        Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p +
          dopplerShift ch.velocity (ch.speedAngleCos p) fU c * t : ℝ) : ℂ)) := by rfl

/-- Downlink spatial channel vector at time `t` and relative frequency `freq` in the `P`-path
model, incorporating the carrier-frequency shift `-(f^d - f^u) τ_p`. -/
noncomputable def dlPathChannel (N_h N_v P : ℕ) (lh lv fU fD c : ℝ) (ch : MultipathChannel P)
    (t freq : ℝ) : Fin N_h × Fin N_v → ℂ :=
  fun ij ↦ ∑ p : Fin P, ch.dlGain p *
    steerVec N_h N_v lh lv fD c (ch.zenith p) (ch.azimuth p) ij *
    Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p -
      2 * Real.pi * (fD - fU) * ch.delay p +
      dopplerShift ch.velocity (ch.speedAngleCos p) fD c * t : ℝ) : ℂ))

/-- Definitional expansion of `dlPathChannel`. -/
theorem dlPathChannel_def (N_h N_v P : ℕ) (lh lv fU fD c : ℝ) (ch : MultipathChannel P)
    (t freq : ℝ) :
    dlPathChannel N_h N_v P lh lv fU fD c ch t freq =
      fun ij ↦ ∑ p : Fin P, ch.dlGain p *
        steerVec N_h N_v lh lv fD c (ch.zenith p) (ch.azimuth p) ij *
        Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p -
          2 * Real.pi * (fD - fU) * ch.delay p +
          dopplerShift ch.velocity (ch.speedAngleCos p) fD c * t : ℝ) : ℂ)) := by rfl

/-- Entrywise formula for `dlPathChannel`. -/
@[simp, grind =]
theorem dlPathChannel_apply (N_h N_v P : ℕ) (lh lv fU fD c : ℝ) (ch : MultipathChannel P)
    (t freq : ℝ) (ij : Fin N_h × Fin N_v) :
    dlPathChannel N_h N_v P lh lv fU fD c ch t freq ij =
      ∑ p : Fin P, ch.dlGain p *
        steerVec N_h N_v lh lv fD c (ch.zenith p) (ch.azimuth p) ij *
        Complex.exp (Complex.I * ((-2 * Real.pi * freq * ch.delay p -
          2 * Real.pi * (fD - fU) * ch.delay p +
          dopplerShift ch.velocity (ch.speedAngleCos p) fD c * t : ℝ) : ℂ)) := by rfl

/-- Uplink spatial channel vector evaluated using a bundled `UpaArray`. -/
noncomputable def UpaArray.ulChannel (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t freq : ℝ) : Fin arr.numHoriz × Fin arr.numVert → ℂ :=
  ulPathChannel arr.numHoriz arr.numVert P arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
    arr.speedOfLight ch t freq

/-- Definitional expansion of `UpaArray.ulChannel`. -/
theorem UpaArray.ulChannel_def (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t freq : ℝ) :
    arr.ulChannel ch t freq =
      ulPathChannel arr.numHoriz arr.numVert P arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
        arr.speedOfLight ch t freq := by rfl

/-- Entrywise formula for `UpaArray.ulChannel`. -/
@[simp, grind =]
theorem UpaArray.ulChannel_apply (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t freq : ℝ) (ij : Fin arr.numHoriz × Fin arr.numVert) :
    arr.ulChannel ch t freq ij =
      ulPathChannel arr.numHoriz arr.numVert P arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
        arr.speedOfLight ch t freq ij := by rfl

/-- Downlink spatial channel vector evaluated using a bundled `UpaArray`. -/
noncomputable def UpaArray.dlChannel (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t freq : ℝ) : Fin arr.numHoriz × Fin arr.numVert → ℂ :=
  dlPathChannel arr.numHoriz arr.numVert P arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
    arr.dlCenterFreq arr.speedOfLight ch t freq

/-- Definitional expansion of `UpaArray.dlChannel`. -/
theorem UpaArray.dlChannel_def (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t freq : ℝ) :
    arr.dlChannel ch t freq =
      dlPathChannel arr.numHoriz arr.numVert P arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
        arr.dlCenterFreq arr.speedOfLight ch t freq := by rfl

/-- Entrywise formula for `UpaArray.dlChannel`. -/
@[simp, grind =]
theorem UpaArray.dlChannel_apply (arr : UpaArray) {P : ℕ} (ch : MultipathChannel P)
    (t freq : ℝ) (ij : Fin arr.numHoriz × Fin arr.numVert) :
    arr.dlChannel ch t freq ij =
      dlPathChannel arr.numHoriz arr.numVert P arr.horizSpacing arr.vertSpacing arr.ulCenterFreq
        arr.dlCenterFreq arr.speedOfLight ch t freq ij := by rfl

end Papers.arxiv_2202_05564
