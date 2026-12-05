module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weidong Li, Haifan Yin, Ziao Qin, Yandi
   Cao, Merouane Debbah, "A Multi-Dimensional Matrix Pencil-Based Channel Prediction Method for
   Massive MIMO with Mobility", arXiv:2208.01935 (v1), https://arxiv.org/abs/2208.01935.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.RowCol

import Mathlib.Tactic.Ring

/-!
# Wideband Massive MIMO Channel Model with Time-Varying Path Delays

This module formalizes Section II (`sec:system model`) of `arXiv:2208.01935v1`:
the 3-D multipath wideband massive MIMO channel between a base station (BS) equipped with a
uniform planar array (UPA) and a mobile user equipment (UE) antenna, together with its
angular-frequency-domain and angular-time-domain matrix factorizations.

## Main declarations

- `Papers.arxiv_2208_01935.WidebandMimoArray` and `KnownChannelSystemParams`: physical array,
  subcarrier, and UE-velocity layout, and the known BS/OFDM system parameters.
- `Papers.arxiv_2208_01935.PropagationPath`: multipath parameters
  `(β_p, θ_EOA, φ_AOA, θ_EOD, φ_AOD, τ_{p,0})`.
- `Papers.arxiv_2208_01935.channelResponse`: channel frequency response `h_{u, s_h, s_v}(t, f)`.
- `Papers.arxiv_2208_01935.channelMat`: BS-antenna × subcarrier channel matrix `H_u(t)`.
- `Papers.arxiv_2208_01935.channelMat_eq_angularFrequency`: `H_u(t) = A_u^{tx} * C_u * B_u`.
- `Papers.arxiv_2208_01935.channelMat_eq_angularTime`:
  `H_u(t) = A_u^{tx} * D_u * (E_u ⊙ F_u)`.

## Source correspondence

- `A_Super_Resolution_Multiple_Dimension_Matrix_Pencil_`
  `Channel_Prediction_Method_for_Massive_MIMO_with_Mobility.tex` (`arXiv:2208.01935v1`):
  - Section II (`sec:system model`), Eqs. `ChannelModel`–`Time_vector`.

## Formalization Notes

- In Eq. `Time_matrix` (L764), `F_u` is printed with a trailing transpose `^T` (`N_f × P`), which
  cannot be Hadamard-multiplied with `E_u` (`P × N_f`) unless `P = N_f`; `timePhaseMatrix` drops
  that transpose so `H_u(t) = A_u^{tx} D_u (E_u ⊙ F_u)` holds for all `P` and `N_f`.
- In Eq. `Channel_UE_all subcarriers` (L699), the columns of `H_u(t)` are printed as row vectors
  `h_u^T(t, f_{n_f})`; `channelMat` stores them as columns `N_t × N_f` matching Eq. (12).
-/

public section

open Matrix
open scoped Kronecker Matrix

namespace Papers.arxiv_2208_01935

/-- Physical layout of a wideband TDD massive MIMO BS UPA serving a mobile UE antenna. -/
@[ext]
structure WidebandMimoArray where
  /-- Speed of light `c`. -/
  speedOfLight : ℝ
  /-- Central carrier frequency `f_c`. -/
  carrierFreq : ℝ
  /-- Number of horizontal columns `N_h^{BS}` on the BS antenna panel. -/
  numHoriz : ℕ
  /-- Number of vertical rows `N_v^{BS}` on the BS antenna panel. -/
  numVert : ℕ
  /-- Number of OFDM subcarriers `N_f`. -/
  numSubcarriers : ℕ
  /-- Horizontal antenna spacing `d_h^{tx}`. -/
  horizSpacing : ℝ
  /-- Vertical antenna spacing `d_v^{tx}`. -/
  vertSpacing : ℝ
  /-- First subcarrier frequency `f_1`. -/
  firstSubcarrier : ℝ
  /-- Subcarrier spacing `Δf`. -/
  subcarrierSpacing : ℝ
  /-- Channel sample interval `T`. -/
  samplePeriod : ℝ
  /-- Location vector `d_u^{rx}` of the `u`-th UE antenna in `ℝ^3`. -/
  uePos : Fin 3 → ℝ
  /-- UE speed `v`. -/
  speed : ℝ
  /-- Elevation angle `θ_v` of UE velocity. -/
  velElev : ℝ
  /-- Azimuth angle `φ_v` of UE velocity. -/
  velAzim : ℝ

/-- Known BS array and OFDM system parameters `(c, f_c, d_h^{tx}, d_v^{tx}, f_1, Δf, T)`
available to a causal channel predictor (excluding unknown UE kinematics and path states). -/
@[ext]
structure KnownChannelSystemParams where
  /-- Speed of light `c`. -/
  speedOfLight : ℝ
  /-- Central carrier frequency `f_c`. -/
  carrierFreq : ℝ
  /-- Horizontal antenna spacing `d_h^{tx}`. -/
  horizSpacing : ℝ
  /-- Vertical antenna spacing `d_v^{tx}`. -/
  vertSpacing : ℝ
  /-- First subcarrier frequency `f_1`. -/
  firstSubcarrier : ℝ
  /-- Subcarrier spacing `Δf`. -/
  subcarrierSpacing : ℝ
  /-- Channel sample interval `T`. -/
  samplePeriod : ℝ

/-- Extract the known BS array and OFDM parameters from a `WidebandMimoArray`. -/
@[expose] def WidebandMimoArray.knownParams (arr : WidebandMimoArray) :
    KnownChannelSystemParams where
  speedOfLight := arr.speedOfLight
  carrierFreq := arr.carrierFreq
  horizSpacing := arr.horizSpacing
  vertSpacing := arr.vertSpacing
  firstSubcarrier := arr.firstSubcarrier
  subcarrierSpacing := arr.subcarrierSpacing
  samplePeriod := arr.samplePeriod

/-- Parameters of a single propagation path `p` in the multipath channel. -/
@[ext]
structure PropagationPath where
  /-- Complex path amplitude `β_p`. -/
  amplitude : ℂ
  /-- Elevation angle of arrival `θ_{p,EOA}`. -/
  eoa : ℝ
  /-- Azimuth angle of arrival `φ_{p,AOA}`. -/
  aoa : ℝ
  /-- Elevation angle of departure `θ_{p,EOD}`. -/
  eod : ℝ
  /-- Azimuth angle of departure `φ_{p,AOD}`. -/
  aod : ℝ
  /-- Initial path delay `τ_{p,0}`. -/
  initDelay : ℝ

/-- Physical positivity conditions for a wideband MIMO array: positive speed of light,
carrier frequency, antenna spacings, subcarrier spacing, sample period, and dimensions. -/
@[expose] def WidebandMimoArray.IsPhysical (arr : WidebandMimoArray) : Prop :=
  0 < arr.speedOfLight ∧ 0 < arr.carrierFreq ∧ 0 < arr.numHoriz ∧ 0 < arr.numVert ∧
    0 < arr.numSubcarriers ∧ 0 < arr.horizSpacing ∧ 0 < arr.vertSpacing ∧
    0 < arr.subcarrierSpacing ∧ 0 < arr.samplePeriod

/-- Definitional expansion of `WidebandMimoArray.IsPhysical`. -/
theorem WidebandMimoArray.isPhysical_def (arr : WidebandMimoArray) :
    arr.IsPhysical ↔
      0 < arr.speedOfLight ∧ 0 < arr.carrierFreq ∧ 0 < arr.numHoriz ∧ 0 < arr.numVert ∧
        0 < arr.numSubcarriers ∧ 0 < arr.horizSpacing ∧ 0 < arr.vertSpacing ∧
        0 < arr.subcarrierSpacing ∧ 0 < arr.samplePeriod :=
  Iff.rfl

/-- Total number of BS antennas `N_t = N_h^{BS} * N_v^{BS}`. -/
@[expose] def WidebandMimoArray.numAntennas (arr : WidebandMimoArray) : ℕ :=
  arr.numHoriz * arr.numVert

/-- Definitional expansion of `WidebandMimoArray.numAntennas`. -/
theorem WidebandMimoArray.numAntennas_def (arr : WidebandMimoArray) :
    arr.numAntennas = arr.numHoriz * arr.numVert :=
  rfl

/-- Carrier wavelength `λ_0 = c / f_c`. -/
@[expose] noncomputable def WidebandMimoArray.wavelength (arr : WidebandMimoArray) : ℝ :=
  arr.speedOfLight / arr.carrierFreq

/-- Definitional expansion of `WidebandMimoArray.wavelength`. -/
theorem WidebandMimoArray.wavelength_def (arr : WidebandMimoArray) :
    arr.wavelength = arr.speedOfLight / arr.carrierFreq :=
  rfl

/-- Carrier wavelength is positive when speed of light and carrier frequency are positive. -/
theorem WidebandMimoArray.wavelength_pos {arr : WidebandMimoArray}
    (hc : 0 < arr.speedOfLight) (hfc : 0 < arr.carrierFreq) :
    0 < arr.wavelength :=
  div_pos hc hfc

/-- Frequency of the `n_f`-th subcarrier `f_1 + n_f * Δf` (0-based `n_f`). -/
@[expose] noncomputable def WidebandMimoArray.subcarrierFreq (arr : WidebandMimoArray)
    (n_f : Fin arr.numSubcarriers) : ℝ :=
  arr.firstSubcarrier + (n_f : ℝ) * arr.subcarrierSpacing

/-- Definitional expansion of `WidebandMimoArray.subcarrierFreq`. -/
theorem WidebandMimoArray.subcarrierFreq_def (arr : WidebandMimoArray)
    (n_f : Fin arr.numSubcarriers) :
    arr.subcarrierFreq n_f = arr.firstSubcarrier + (n_f : ℝ) * arr.subcarrierSpacing :=
  rfl

/-- Spherical unit direction vector `[cos θ * cos φ, cos θ * sin φ, sin θ]` in `ℝ^3`
(Eqs. `R_rx` and `R_tx`). -/
@[expose] noncomputable def sphericalUnitVec (elev azim : ℝ) : Fin 3 → ℝ :=
  ![Real.cos elev * Real.cos azim, Real.cos elev * Real.sin azim, Real.sin elev]

/-- Definitional expansion of `sphericalUnitVec`. -/
theorem sphericalUnitVec_def (elev azim : ℝ) :
    sphericalUnitVec elev azim =
      ![Real.cos elev * Real.cos azim, Real.cos elev * Real.sin azim, Real.sin elev] :=
  rfl

/-- Receive spherical unit vector `r_p^{rx}` of a propagation path (Eq. `R_rx`). -/
@[expose] noncomputable def PropagationPath.rxUnitVec (path : PropagationPath) : Fin 3 → ℝ :=
  sphericalUnitVec path.eoa path.aoa

/-- Definitional expansion of `PropagationPath.rxUnitVec`. -/
theorem PropagationPath.rxUnitVec_def (path : PropagationPath) :
    path.rxUnitVec = sphericalUnitVec path.eoa path.aoa :=
  rfl

/-- Transmit spherical unit vector `r_p^{tx}` of a propagation path (Eq. `R_tx`). -/
@[expose] noncomputable def PropagationPath.txUnitVec (path : PropagationPath) : Fin 3 → ℝ :=
  sphericalUnitVec path.eod path.aod

/-- Definitional expansion of `PropagationPath.txUnitVec`. -/
theorem PropagationPath.txUnitVec_def (path : PropagationPath) :
    path.txUnitVec = sphericalUnitVec path.eod path.aod :=
  rfl

/-- BS antenna element position vector `d_{s_h, s_v}^{tx} = [0, d_h * s_h, d_v * s_v]`
(Eq. `Vector_BS`, 0-based `s_h, s_v`). -/
@[expose] noncomputable def WidebandMimoArray.bsAntennaPos (arr : WidebandMimoArray)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) : Fin 3 → ℝ :=
  ![0, arr.horizSpacing * (s_h : ℝ), arr.vertSpacing * (s_v : ℝ)]

/-- Definitional expansion of `WidebandMimoArray.bsAntennaPos`. -/
theorem WidebandMimoArray.bsAntennaPos_def (arr : WidebandMimoArray)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    arr.bsAntennaPos s_h s_v = ![0, arr.horizSpacing * (s_h : ℝ), arr.vertSpacing * (s_v : ℝ)] :=
  rfl

/-- UE velocity vector `v = v_speed • sphericalUnitVec θ_v φ_v` (Eq. `Velocity`). -/
@[expose] noncomputable def WidebandMimoArray.velocityVec (arr : WidebandMimoArray) : Fin 3 → ℝ :=
  arr.speed • sphericalUnitVec arr.velElev arr.velAzim

/-- Definitional expansion of `WidebandMimoArray.velocityVec`. -/
theorem WidebandMimoArray.velocityVec_def (arr : WidebandMimoArray) :
    arr.velocityVec = arr.speed • sphericalUnitVec arr.velElev arr.velAzim :=
  rfl

/-- Doppler shift `ω_p = (r_p^{rx} ⬝ᵥ v) / λ_0` of path `p` (Section II). -/
@[expose] noncomputable def dopplerFreq (arr : WidebandMimoArray) (path : PropagationPath) : ℝ :=
  (path.rxUnitVec ⬝ᵥ arr.velocityVec) / arr.wavelength

/-- Definitional expansion of `dopplerFreq`. -/
theorem dopplerFreq_def (arr : WidebandMimoArray) (path : PropagationPath) :
    dopplerFreq arr path = (path.rxUnitVec ⬝ᵥ arr.velocityVec) / arr.wavelength :=
  rfl

/-- Delay changing rate `k_{τ_p} = -(r_p^{rx} ⬝ᵥ v) / c` of path `p` (Eq. `Delay`). -/
@[expose] noncomputable def delayRate (arr : WidebandMimoArray) (path : PropagationPath) : ℝ :=
  -(path.rxUnitVec ⬝ᵥ arr.velocityVec) / arr.speedOfLight

/-- Definitional expansion of `delayRate`. -/
theorem delayRate_def (arr : WidebandMimoArray) (path : PropagationPath) :
    delayRate arr path = -(path.rxUnitVec ⬝ᵥ arr.velocityVec) / arr.speedOfLight :=
  rfl

/-- Relation `k_{τ_p} = -ω_p / f_c` from Eq. `Delay`. -/
theorem delayRate_eq_neg_dopplerFreq_div (arr : WidebandMimoArray) (path : PropagationPath)
    (hc : arr.speedOfLight ≠ 0) (hfc : arr.carrierFreq ≠ 0) :
    delayRate arr path = -(dopplerFreq arr path) / arr.carrierFreq := by
  rw [delayRate_def, dopplerFreq_def, WidebandMimoArray.wavelength_def]
  field_simp

/-- Time-varying path delay `τ_p(t) = τ_{p,0} + k_{τ_p} * t` (Eq. `Delay`). -/
@[expose] noncomputable def pathDelay (arr : WidebandMimoArray) (path : PropagationPath) (t : ℝ) :
    ℝ :=
  path.initDelay + delayRate arr path * t

/-- Definitional expansion of `pathDelay`. -/
theorem pathDelay_def (arr : WidebandMimoArray) (path : PropagationPath) (t : ℝ) :
    pathDelay arr path t = path.initDelay + delayRate arr path * t :=
  rfl

/-- Horizontal spatial signature `a_h^{tx} = exp(j * 2π * d_h * cos θ_p * sin φ_p / λ_0)`
(Eq. `ah`). -/
@[expose] noncomputable def horizSignature (arr : WidebandMimoArray) (path : PropagationPath) :
    ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi *
    (arr.horizSpacing * Real.cos path.eod * Real.sin path.aod) / arr.wavelength : ℝ))

/-- Definitional expansion of `horizSignature`. -/
theorem horizSignature_def (arr : WidebandMimoArray) (path : PropagationPath) :
    horizSignature arr path = Complex.exp (Complex.I * (2 * Real.pi *
      (arr.horizSpacing * Real.cos path.eod * Real.sin path.aod) / arr.wavelength : ℝ)) :=
  rfl

/-- Vertical spatial signature `a_v^{tx} = exp(j * 2π * d_v * sin θ_p / λ_0)` (Eq. `av`). -/
@[expose] noncomputable def vertSignature (arr : WidebandMimoArray) (path : PropagationPath) :
    ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi *
    (arr.vertSpacing * Real.sin path.eod) / arr.wavelength : ℝ))

/-- Definitional expansion of `vertSignature`. -/
theorem vertSignature_def (arr : WidebandMimoArray) (path : PropagationPath) :
    vertSignature arr path = Complex.exp (Complex.I * (2 * Real.pi *
      (arr.vertSpacing * Real.sin path.eod) / arr.wavelength : ℝ)) :=
  rfl

/-- Horizontal spatial signature has unit modulus (`‖a_h‖ = 1`). -/
theorem norm_horizSignature (arr : WidebandMimoArray) (path : PropagationPath) :
    ‖horizSignature arr path‖ = 1 := by
  rw [horizSignature_def]
  exact Complex.norm_exp_I_mul_ofReal _

/-- Vertical spatial signature has unit modulus (`‖a_v‖ = 1`). -/
theorem norm_vertSignature (arr : WidebandMimoArray) (path : PropagationPath) :
    ‖vertSignature arr path‖ = 1 := by
  rw [vertSignature_def]
  exact Complex.norm_exp_I_mul_ofReal _

/-- 1-D horizontal steering vector `[(a_h)^0, ..., (a_h)^{N_h - 1}]`. -/
@[expose] noncomputable def horizSteeringVec (arr : WidebandMimoArray) (path : PropagationPath) :
    Fin arr.numHoriz → ℂ :=
  fun s_h ↦ horizSignature arr path ^ (s_h : ℕ)

/-- Entrywise evaluation of `horizSteeringVec`. -/
@[simp, grind =]
theorem horizSteeringVec_apply (arr : WidebandMimoArray) (path : PropagationPath)
    (s_h : Fin arr.numHoriz) :
    horizSteeringVec arr path s_h = horizSignature arr path ^ (s_h : ℕ) :=
  rfl

/-- 1-D vertical steering vector `[(a_v)^0, ..., (a_v)^{N_v - 1}]`. -/
@[expose] noncomputable def vertSteeringVec (arr : WidebandMimoArray) (path : PropagationPath) :
    Fin arr.numVert → ℂ :=
  fun s_v ↦ vertSignature arr path ^ (s_v : ℕ)

/-- Entrywise evaluation of `vertSteeringVec`. -/
@[simp, grind =]
theorem vertSteeringVec_apply (arr : WidebandMimoArray) (path : PropagationPath)
    (s_v : Fin arr.numVert) :
    vertSteeringVec arr path s_v = vertSignature arr path ^ (s_v : ℕ) :=
  rfl

/-- 3-D transmit steering vector `a^{tx}(θ_p, φ_p)` on `Fin N_h × Fin N_v`
(Eq. `SteeringVector`). -/
@[expose] noncomputable def steeringVec (arr : WidebandMimoArray) (path : PropagationPath) :
    Fin arr.numHoriz × Fin arr.numVert → ℂ :=
  fun s ↦ horizSignature arr path ^ (s.1 : ℕ) * vertSignature arr path ^ (s.2 : ℕ)

/-- Entrywise evaluation of `steeringVec`. -/
@[simp, grind =]
theorem steeringVec_apply (arr : WidebandMimoArray) (path : PropagationPath)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    steeringVec arr path (s_h, s_v) =
      horizSignature arr path ^ (s_h : ℕ) * vertSignature arr path ^ (s_v : ℕ) :=
  rfl

/-- Kronecker-product characterization of `steeringVec` as `(a_h ⊗ₖ a_v)`
(Eq. `SteeringVector`). -/
theorem steeringVec_eq_kronecker (arr : WidebandMimoArray) (path : PropagationPath)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    steeringVec arr path (s_h, s_v) =
      (Matrix.replicateCol (Fin 1) (horizSteeringVec arr path) ⊗ₖ
        Matrix.replicateCol (Fin 1) (vertSteeringVec arr path)) (s_h, s_v) (0, 0) := by
  simp [Matrix.kroneckerMap_apply, Matrix.replicateCol_apply]

/-- Spatial phase identity relating `txUnitVec ⬝ᵥ bsAntennaPos` to `steeringVec`. -/
theorem exp_tx_phase_eq_steeringVec (arr : WidebandMimoArray) (path : PropagationPath)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    Complex.exp (Complex.I * (2 * Real.pi *
        (path.txUnitVec ⬝ᵥ arr.bsAntennaPos s_h s_v) / arr.wavelength : ℝ)) =
      steeringVec arr path (s_h, s_v) := by
  have hdot : path.txUnitVec ⬝ᵥ arr.bsAntennaPos s_h s_v =
      (arr.horizSpacing * Real.cos path.eod * Real.sin path.aod) * (s_h : ℝ) +
      (arr.vertSpacing * Real.sin path.eod) * (s_v : ℝ) := by
    simp [PropagationPath.txUnitVec_def, sphericalUnitVec_def,
      WidebandMimoArray.bsAntennaPos_def, dotProduct, Fin.sum_univ_three]
    ring
  rw [hdot]
  have hsplit : Complex.I * ((2 * Real.pi *
      ((arr.horizSpacing * Real.cos path.eod * Real.sin path.aod) * (s_h : ℝ) +
        (arr.vertSpacing * Real.sin path.eod) * (s_v : ℝ)) / arr.wavelength : ℝ) : ℂ) =
      ((s_h : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi *
        (arr.horizSpacing * Real.cos path.eod * Real.sin path.aod) / arr.wavelength : ℝ) : ℂ)) +
      ((s_v : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi *
        (arr.vertSpacing * Real.sin path.eod) / arr.wavelength : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul]
  rw [steeringVec_apply, horizSignature_def, vertSignature_def]

/-- Channel frequency response `h_{u, s_h, s_v}(t, f)` between BS element `(s_h, s_v)` and the UE
antenna at time `t` and frequency `f` (Eq. `ChannelModel`). -/
@[expose] noncomputable def channelResponse {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t f : ℝ)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) : ℂ :=
  ∑ p : Fin P,
    (paths p).amplitude *
      Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
        arr.wavelength : ℝ)) *
      Complex.exp (Complex.I * (2 * Real.pi *
        ((paths p).txUnitVec ⬝ᵥ arr.bsAntennaPos s_h s_v) / arr.wavelength : ℝ)) *
      Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ)) *
      Complex.exp (-Complex.I * (2 * Real.pi * f * pathDelay arr (paths p) t : ℝ))

/-- Definitional expansion of `channelResponse`. -/
theorem channelResponse_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t f : ℝ)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    channelResponse arr paths t f s_h s_v =
      ∑ p : Fin P,
        (paths p).amplitude *
          Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
            arr.wavelength : ℝ)) *
          Complex.exp (Complex.I * (2 * Real.pi *
            ((paths p).txUnitVec ⬝ᵥ arr.bsAntennaPos s_h s_v) / arr.wavelength : ℝ)) *
          Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ)) *
          Complex.exp (-Complex.I * (2 * Real.pi * f * pathDelay arr (paths p) t : ℝ)) :=
  rfl

/-- Channel vector `h_u(t, f)` across all BS antennas at time `t` and frequency `f`
(Eq. `Channel_UE_frequency`). -/
@[expose] noncomputable def channelVecAtFreq {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t f : ℝ) :
    Fin arr.numHoriz × Fin arr.numVert → ℂ :=
  fun s ↦ channelResponse arr paths t f s.1 s.2

/-- Entrywise evaluation of `channelVecAtFreq`. -/
@[simp, grind =]
theorem channelVecAtFreq_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t f : ℝ)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    channelVecAtFreq arr paths t f (s_h, s_v) = channelResponse arr paths t f s_h s_v :=
  rfl

/-- Eq. `Channel_UE_frequency`: `channelVecAtFreq` written as a sum of steering vectors. -/
theorem channelVecAtFreq_eq {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t f : ℝ)
    (s_h : Fin arr.numHoriz) (s_v : Fin arr.numVert) :
    channelVecAtFreq arr paths t f (s_h, s_v) =
      ∑ p : Fin P,
        (paths p).amplitude *
          Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
            arr.wavelength : ℝ)) *
          Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ)) *
          Complex.exp (-Complex.I * (2 * Real.pi * f * pathDelay arr (paths p) t : ℝ)) *
          steeringVec arr (paths p) (s_h, s_v) := by
  rw [channelVecAtFreq_apply, channelResponse_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [exp_tx_phase_eq_steeringVec]
  ring

/-- Wideband MIMO channel matrix `H_u(t)` across BS antennas and subcarriers
(Eq. `Channel_UE_all subcarriers`). -/
@[expose] noncomputable def channelMat {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix (Fin arr.numHoriz × Fin arr.numVert) (Fin arr.numSubcarriers) ℂ :=
  Matrix.of fun s n_f ↦ channelVecAtFreq arr paths t (arr.subcarrierFreq n_f) s

/-- Entrywise evaluation of `channelMat`. -/
@[simp, grind =]
theorem channelMat_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ)
    (s : Fin arr.numHoriz × Fin arr.numVert) (n_f : Fin arr.numSubcarriers) :
    channelMat arr paths t s n_f =
      channelResponse arr paths t (arr.subcarrierFreq n_f) s.1 s.2 :=
  rfl

/-- Angular steering matrix `A_u^{tx}` whose columns are `steeringVec`
(Eq. `Steering_vector_EOD-AOD`). -/
@[expose] noncomputable def steeringMatrix {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    Matrix (Fin arr.numHoriz × Fin arr.numVert) (Fin P) ℂ :=
  Matrix.of fun s p ↦ steeringVec arr (paths p) s

/-- Entrywise evaluation of `steeringMatrix`. -/
@[simp, grind =]
theorem steeringMatrix_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (s : Fin arr.numHoriz × Fin arr.numVert) (p : Fin P) :
    steeringMatrix arr paths s p = steeringVec arr (paths p) s :=
  rfl

/-- Frequency-domain delay response matrix `B_u` (Eq. `Delay_matrix` and Eq. `Delay_vector`). -/
@[expose] noncomputable def delayMatrix {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    Matrix (Fin P) (Fin arr.numSubcarriers) ℂ :=
  Matrix.of fun p n_f ↦
    Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierFreq n_f *
      pathDelay arr (paths p) t : ℝ))

/-- Entrywise evaluation of `delayMatrix`. -/
@[simp, grind =]
theorem delayMatrix_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (p : Fin P) (n_f : Fin arr.numSubcarriers) :
    delayMatrix arr paths t p n_f =
      Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierFreq n_f *
        pathDelay arr (paths p) t : ℝ)) :=
  rfl

/-- Diagonal path-gain and Doppler phase vector for `C_u` (Eq. `Diagonal_Cu`). -/
@[expose] noncomputable def dopplerGainVec {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Fin P → ℂ :=
  fun p ↦ (paths p).amplitude *
    Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
      arr.wavelength : ℝ)) *
    Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ))

/-- Entrywise evaluation of `dopplerGainVec`. -/
@[simp, grind =]
theorem dopplerGainVec_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (p : Fin P) :
    dopplerGainVec arr paths t p = (paths p).amplitude *
      Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
        arr.wavelength : ℝ)) *
      Complex.exp (Complex.I * (2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ)) :=
  rfl

/-- Diagonal matrix `C_u` (Eq. `Diagonal_Cu`). -/
@[expose] noncomputable def dopplerGainDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal (dopplerGainVec arr paths t)

/-- Definitional expansion of `dopplerGainDiag`. -/
theorem dopplerGainDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    dopplerGainDiag arr paths t = Matrix.diagonal (dopplerGainVec arr paths t) :=
  rfl

/-- Angular-frequency-domain factorization `H_u(t) = A_u^{tx} * C_u * B_u`
(Eq. `Channel_UE_angular-frequency`). -/
theorem channelMat_eq_angularFrequency {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    channelMat arr paths t =
      steeringMatrix arr paths * dopplerGainDiag arr paths t * delayMatrix arr paths t := by
  rw [Matrix.mul_assoc]
  ext s n_f
  rw [channelMat_apply, Matrix.mul_apply, ← channelVecAtFreq_apply, channelVecAtFreq_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [dopplerGainDiag_def, Matrix.diagonal_mul, steeringMatrix_apply, dopplerGainVec_apply,
    delayMatrix_apply]
  ring

/-- Time-independent path gain vector for `D_u` (Eq. `Diagonal_Du`). -/
@[expose] noncomputable def initialGainVec {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Fin P → ℂ :=
  fun p ↦ (paths p).amplitude *
    Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
      arr.wavelength : ℝ))

/-- Entrywise evaluation of `initialGainVec`. -/
@[simp, grind =]
theorem initialGainVec_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (p : Fin P) :
    initialGainVec arr paths p = (paths p).amplitude *
      Complex.exp (Complex.I * (2 * Real.pi * ((paths p).rxUnitVec ⬝ᵥ arr.uePos) /
        arr.wavelength : ℝ)) :=
  rfl

/-- Diagonal matrix `D_u` (Eq. `Diagonal_Du`). -/
@[expose] noncomputable def initialGainDiag {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin P) (Fin P) ℂ :=
  Matrix.diagonal (initialGainVec arr paths)

/-- Definitional expansion of `initialGainDiag`. -/
theorem initialGainDiag_def {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) :
    initialGainDiag arr paths = Matrix.diagonal (initialGainVec arr paths) :=
  rfl

/-- Initial-delay matrix `E_u` (Eq. `Delay_initial_matrix` and Eq. `Delay_initial_vector`). -/
@[expose] noncomputable def initialDelayMatrix {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) : Matrix (Fin P) (Fin arr.numSubcarriers) ℂ :=
  Matrix.of fun p n_f ↦
    Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierFreq n_f *
      (paths p).initDelay : ℝ))

/-- Entrywise evaluation of `initialDelayMatrix`. -/
@[simp, grind =]
theorem initialDelayMatrix_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (p : Fin P) (n_f : Fin arr.numSubcarriers) :
    initialDelayMatrix arr paths p n_f =
      Complex.exp (-Complex.I * (2 * Real.pi * arr.subcarrierFreq n_f *
        (paths p).initDelay : ℝ)) :=
  rfl

/-- Time-domain phase matrix `F_u` (Eq. `Time_matrix` without the extraneous `^T`,
matching `P × N_f`). -/
@[expose] noncomputable def timePhaseMatrix {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) : Matrix (Fin P) (Fin arr.numSubcarriers) ℂ :=
  Matrix.of fun p n_f ↦
    Complex.exp (Complex.I * (2 * Real.pi *
      (dopplerFreq arr (paths p) - arr.subcarrierFreq n_f * delayRate arr (paths p)) * t : ℝ))

/-- Entrywise evaluation of `timePhaseMatrix`. -/
@[simp, grind =]
theorem timePhaseMatrix_apply {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) (p : Fin P) (n_f : Fin arr.numSubcarriers) :
    timePhaseMatrix arr paths t p n_f =
      Complex.exp (Complex.I * (2 * Real.pi *
        (dopplerFreq arr (paths p) - arr.subcarrierFreq n_f * delayRate arr (paths p)) *
        t : ℝ)) :=
  rfl

/-- Angular-time-domain factorization `H_u(t) = A_u^{tx} * D_u * (E_u ⊙ F_u)`
(Eq. `Channel_UE_angular-time`, with `F_u` oriented `P × N_f`). -/
theorem channelMat_eq_angularTime {P : ℕ} (arr : WidebandMimoArray)
    (paths : Fin P → PropagationPath) (t : ℝ) :
    channelMat arr paths t =
      steeringMatrix arr paths * initialGainDiag arr paths *
        (initialDelayMatrix arr paths ⊙ timePhaseMatrix arr paths t) := by
  rw [channelMat_eq_angularFrequency, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  ext p n_f
  simp only [dopplerGainDiag_def, initialGainDiag_def, Matrix.diagonal_mul,
    dopplerGainVec_apply, initialGainVec_apply, delayMatrix_apply, Matrix.hadamard_apply,
    initialDelayMatrix_apply, timePhaseMatrix_apply, pathDelay_def]
  have hexp :
      Complex.exp (Complex.I * ((2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
          (paths p).initDelay + 2 * Real.pi * arr.subcarrierFreq n_f *
          (delayRate arr (paths p) * t) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
        (paths p).initDelay : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi *
          (dopplerFreq arr (paths p) - arr.subcarrierFreq n_f *
            delayRate arr (paths p)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcast :
      (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
        (paths p).initDelay + 2 * Real.pi * arr.subcarrierFreq n_f *
        (delayRate arr (paths p) * t) : ℝ) : ℂ)) =
      (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
        ((paths p).initDelay + delayRate arr (paths p) * t) : ℝ) : ℂ)) := by
    push_cast; ring
  calc
    initialGainVec arr paths p *
        Complex.exp (Complex.I * ((2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
          ((paths p).initDelay + delayRate arr (paths p) * t) : ℝ) : ℂ))
      = initialGainVec arr paths p *
          (Complex.exp (Complex.I * ((2 * Real.pi * dopplerFreq arr (paths p) * t : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
              (paths p).initDelay + 2 * Real.pi * arr.subcarrierFreq n_f *
              (delayRate arr (paths p) * t) : ℝ) : ℂ))) := by
        rw [← hcast, mul_assoc]
    _ = initialGainVec arr paths p *
          (Complex.exp (-Complex.I * ((2 * Real.pi * arr.subcarrierFreq n_f *
            (paths p).initDelay : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi *
            (dopplerFreq arr (paths p) - arr.subcarrierFreq n_f *
              delayRate arr (paths p)) * t : ℝ) : ℂ))) := by
        rw [hexp]

/-- Concrete 3GPP-style non-degenerate 5G wideband array (64 antennas, 3.5 GHz, 30 kHz spacing). -/
@[expose] noncomputable def sample5gArray : WidebandMimoArray where
  speedOfLight := 3e8
  carrierFreq := 3.5e9
  numHoriz := 8
  numVert := 8
  numSubcarriers := 16
  horizSpacing := 3e8 / (2 * 3.5e9)
  vertSpacing := 3e8 / (2 * 3.5e9)
  firstSubcarrier := 3.5e9
  subcarrierSpacing := 3e4
  samplePeriod := 5e-4
  uePos := ![0, 0, 0]
  speed := 100 / 3
  velElev := 0
  velAzim := 0

/-- Concrete non-degenerate two-path propagation collection with distinct EOD/AOD pairs. -/
@[expose] noncomputable def sampleTwoPaths : Fin 2 → PropagationPath
  | 0 => { amplitude := 1, eoa := 0.1, aoa := 0.2, eod := 0.15, aod := 0.25, initDelay := 1e-7 }
  | 1 => { amplitude := 0.5, eoa := -0.2, aoa := 0.5, eod := -0.1, aod := 0.6, initDelay := 3e-7 }

/-- First path of `sampleTwoPaths`. -/
@[simp]
theorem sampleTwoPaths_zero :
    sampleTwoPaths 0 =
      { amplitude := 1, eoa := 0.1, aoa := 0.2, eod := 0.15, aod := 0.25, initDelay := 1e-7 } :=
  rfl

/-- Second path of `sampleTwoPaths`. -/
@[simp]
theorem sampleTwoPaths_one :
    sampleTwoPaths 1 =
      { amplitude := 0.5, eoa := -0.2, aoa := 0.5, eod := -0.1, aod := 0.6, initDelay := 3e-7 } :=
  rfl

/-- Non-vacuity check: `sample5gArray` satisfies `WidebandMimoArray.IsPhysical`, and the two
paths in `sampleTwoPaths` have nonzero amplitudes and distinct `(eod, aod)` pairs. -/
theorem sample5gArray_nonvacuous :
    sample5gArray.IsPhysical ∧
      sample5gArray.numAntennas = 64 ∧
      (sampleTwoPaths 0).amplitude ≠ 0 ∧
      (sampleTwoPaths 1).amplitude ≠ 0 ∧
      ((sampleTwoPaths 0).eod, (sampleTwoPaths 0).aod) ≠
        ((sampleTwoPaths 1).eod, (sampleTwoPaths 1).aod) := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · rw [WidebandMimoArray.isPhysical_def]; simp only [sample5gArray]; norm_num
  · simp
  · simp; norm_num
  · simp; norm_num

end Papers.arxiv_2208_01935
