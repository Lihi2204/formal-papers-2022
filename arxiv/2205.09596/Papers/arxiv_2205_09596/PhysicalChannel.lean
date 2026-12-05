module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongliang Jing, Yongzhao Li, Andrew W.
   Eckford, "An Extended Kalman Filter for Distance Estimation and Power Control in Mobile
   Molecular Communication", arXiv:2205.09596 (v1), https://arxiv.org/abs/2205.09596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Physical Vessel Flow and Dispersion Channel Model

Formalization of Sections II and III of Dongliang Jing, Yongzhao Li, and Andrew W. Eckford,
"An Extended Kalman Filter for Distance Estimation and Power Control in Mobile Molecular
Communication" (`arXiv:2205.09596v1`), under standard Lean axioms.

## Main Definitions

* `pressureGradientPerLength`, `poiseuilleVelocity`: Hagen–Poiseuille parabolic laminar flow
  velocity profile in a narrow cylindrical vessel (Section II.A, Eq. 1).
* `perpendicularDistance`, `nanomachineFlowVelocity`: radial distance of a mobile nanomachine
  from the vessel centerline and its induced longitudinal drift velocity (Section III.B,
  Eqs. 4–5).
* `meanFluidVelocity`, `arisTaylorEffectiveDiffusion`, `totalDiffusion`,
  `channelImpulseResponse`: dispersion-regime effective velocity, Aris–Taylor effective
  diffusion coefficient, total diffusion coefficient, and 1D advection–diffusion impulse
  response (Section III.A, Eqs. 2–3).
* `walkSum`, `longitudinalIncrement`, `longitudinalDistance`: discrete-time 3D random walk
  trajectory updates and longitudinal separation (Section III.B, Eqs. 6–8).

## Main Results

* `poiseuilleVelocity_zero`, `poiseuilleVelocity_radius`, `poiseuilleVelocity_neg_radius`,
  `poiseuilleVelocity_nonneg`, `poiseuilleVelocity_antitone_on_nonneg`: centerline peak, wall
  no-slip boundary conditions, nonnegativity across `[-R_v, R_v]`, and radial monotonicity of
  the parabolic velocity profile.
* `nanomachineFlowVelocity_eq`: algebraic identity `v_n^k = (κ / (4 * μ)) * (R_v^2 - y^2 - z^2)`.
* `channelImpulseResponse_pos`, `channelImpulseResponse_symm`,
  `channelImpulseResponse_le_at_advection`: positivity, symmetry about the advective center
  `v_eff * t`, and global spatial maximum at `d_x = v_eff * t`.
* `walkSum_hasLaw_gaussianReal`: after `k` independent centered Gaussian steps of variance `v`
  from initial coordinate `x₀`, the transverse coordinate has law `gaussianReal x₀ (k • v)`
  (Section III.B, Eqs. 3a–3b).
-/

public section

open scoped NNReal
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_09596

/-! ### Section II.A: Hagen–Poiseuille Laminar Velocity Profile -/

/-- Constant pressure gradient parameter `κ = Δp / L` along a cylindrical vessel segment of
length `L` with pressure drop `Δp` (Section II.A, following Eq. 1). -/
noncomputable def pressureGradientPerLength (Δp L : ℝ) : ℝ := Δp / L

theorem pressureGradientPerLength_def :
    pressureGradientPerLength = fun Δp L ↦ Δp / L := by
  ext Δp L
  simp only [pressureGradientPerLength]

@[simp]
theorem pressureGradientPerLength_apply (Δp L : ℝ) :
    pressureGradientPerLength Δp L = Δp / L := by
  simp only [pressureGradientPerLength]

/-- Hagen–Poiseuille parabolic axial velocity profile
`v(r) = (1 / (4 * μ)) * κ * (R_v ^ 2 - r ^ 2)` at radial offset `r` from the centerline of a
cylindrical vessel of radius `R_v` and fluid viscosity `μ` (Section II.A, Eq. 1). -/
noncomputable def poiseuilleVelocity (μ κ R_v r : ℝ) : ℝ :=
  (1 / (4 * μ)) * κ * (R_v ^ 2 - r ^ 2)

theorem poiseuilleVelocity_def :
    poiseuilleVelocity = fun μ κ R_v r ↦ (1 / (4 * μ)) * κ * (R_v ^ 2 - r ^ 2) := by
  ext μ κ R_v r
  simp only [poiseuilleVelocity]

@[simp]
theorem poiseuilleVelocity_apply (μ κ R_v r : ℝ) :
    poiseuilleVelocity μ κ R_v r = (1 / (4 * μ)) * κ * (R_v ^ 2 - r ^ 2) := by
  simp only [poiseuilleVelocity]

/-- Hagen–Poiseuille velocity expressed directly in terms of pressure drop `Δp` and vessel
length `L` via `κ = Δp / L` (Section II.A, Eq. 1). -/
theorem poiseuilleVelocity_eq_pressureGradient (μ Δp L R_v r : ℝ) :
    poiseuilleVelocity μ (pressureGradientPerLength Δp L) R_v r =
      (1 / (4 * μ)) * (Δp / L) * (R_v ^ 2 - r ^ 2) := by
  simp only [poiseuilleVelocity_apply, pressureGradientPerLength_apply]

/-- Centerline flow velocity at `r = 0` (Section II.A, Eq. 1). -/
theorem poiseuilleVelocity_zero (μ κ R_v : ℝ) :
    poiseuilleVelocity μ κ R_v 0 = κ * R_v ^ 2 / (4 * μ) := by
  simp only [poiseuilleVelocity_apply]
  ring

/-- No-slip boundary condition at the upper vessel wall `r = R_v` (Section II.A, Eq. 1). -/
theorem poiseuilleVelocity_radius (μ κ R_v : ℝ) :
    poiseuilleVelocity μ κ R_v R_v = 0 := by
  simp only [poiseuilleVelocity_apply]
  ring

/-- No-slip boundary condition at the lower vessel wall `r = -R_v` (Section II.A, Eq. 1). -/
theorem poiseuilleVelocity_neg_radius (μ κ R_v : ℝ) :
    poiseuilleVelocity μ κ R_v (-R_v) = 0 := by
  simp only [poiseuilleVelocity_apply]
  ring

/-- Symmetry of the parabolic velocity profile with respect to signed radial offset `r`. -/
theorem poiseuilleVelocity_neg (μ κ R_v r : ℝ) :
    poiseuilleVelocity μ κ R_v (-r) = poiseuilleVelocity μ κ R_v r := by
  simp only [poiseuilleVelocity_apply]
  ring

/-- Inside the vessel cross-section `[-R_v, R_v]`, the Hagen–Poiseuille flow velocity is
nonnegative when `μ > 0` and `κ ≥ 0`. -/
theorem poiseuilleVelocity_nonneg {μ κ R_v r : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hr_lo : -R_v ≤ r) (hr_hi : r ≤ R_v) :
    0 ≤ poiseuilleVelocity μ κ R_v r := by
  simp only [poiseuilleVelocity_apply]
  have hdiff : 0 ≤ R_v ^ 2 - r ^ 2 := by
    have h1 : 0 ≤ R_v - r := sub_nonneg.mpr hr_hi
    have h2 : 0 ≤ R_v + r := by linarith
    nlinarith
  positivity

/-- The Hagen–Poiseuille velocity decreases monotonically with radial distance `r ≥ 0` from the
center of the vessel (Section II.A, Fig. 3). -/
theorem poiseuilleVelocity_antitone_on_nonneg {μ κ R_v r₁ r₂ : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    poiseuilleVelocity μ κ R_v r₂ ≤ poiseuilleVelocity μ κ R_v r₁ := by
  simp only [poiseuilleVelocity_apply]
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := sq_le_sq' (by linarith) hr
  have hfactor : 0 ≤ (1 / (4 * μ)) * κ := by positivity
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hsq _) hfactor

/-- The Hagen–Poiseuille velocity attains its global maximum at the vessel centerline `r = 0`
(Section II.A, Fig. 3). -/
theorem poiseuilleVelocity_le_center {μ κ R_v r : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ) :
    poiseuilleVelocity μ κ R_v r ≤ poiseuilleVelocity μ κ R_v 0 := by
  simp only [poiseuilleVelocity_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero]
  have hfactor : 0 ≤ (1 / (4 * μ)) * κ := by positivity
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg r)) hfactor

/-! ### Section III.B: Cross-Sectional Distance and Nanomachine Drift Velocity -/

/-- Radial distance `d_{n⊥}^k = √((Y_n^k)^2 + (Z_n^k)^2)` of a nanomachine from the vessel
centerline in the transverse `(y, z)` plane (Section III.B, Eq. 4). -/
noncomputable def perpendicularDistance (y z : ℝ) : ℝ :=
  Real.sqrt (y ^ 2 + z ^ 2)

theorem perpendicularDistance_def :
    perpendicularDistance = fun y z ↦ Real.sqrt (y ^ 2 + z ^ 2) := by
  ext y z
  simp only [perpendicularDistance]

@[simp]
theorem perpendicularDistance_apply (y z : ℝ) :
    perpendicularDistance y z = Real.sqrt (y ^ 2 + z ^ 2) := by
  simp only [perpendicularDistance]

theorem perpendicularDistance_nonneg (y z : ℝ) :
    0 ≤ perpendicularDistance y z := by
  simp only [perpendicularDistance_apply]
  exact Real.sqrt_nonneg _

/-- Squared perpendicular distance `(d_{n⊥}^k)^2 = y^2 + z^2` (Section III.B, Eqs. 4–5). -/
theorem perpendicularDistance_sq (y z : ℝ) :
    (perpendicularDistance y z) ^ 2 = y ^ 2 + z ^ 2 := by
  simp only [perpendicularDistance_apply]
  exact Real.sq_sqrt (by positivity)

theorem perpendicularDistance_comm (y z : ℝ) :
    perpendicularDistance y z = perpendicularDistance z y := by
  simp only [perpendicularDistance_apply, add_comm]

/-- Longitudinal drift velocity `v_n^k = (1 / (4 * μ)) * κ * (R_v^2 - (d_{n⊥}^k)^2)` of a
nanomachine at transverse coordinates `(y, z)` inside the vessel (Section III.B, Eq. 5). -/
noncomputable def nanomachineFlowVelocity (μ κ R_v y z : ℝ) : ℝ :=
  poiseuilleVelocity μ κ R_v (perpendicularDistance y z)

theorem nanomachineFlowVelocity_def :
    nanomachineFlowVelocity =
      fun μ κ R_v y z ↦ poiseuilleVelocity μ κ R_v (perpendicularDistance y z) := by
  ext μ κ R_v y z
  simp only [nanomachineFlowVelocity]

@[simp]
theorem nanomachineFlowVelocity_apply (μ κ R_v y z : ℝ) :
    nanomachineFlowVelocity μ κ R_v y z =
      poiseuilleVelocity μ κ R_v (perpendicularDistance y z) := by
  simp only [nanomachineFlowVelocity]

/-- Explicit quadratic expansion `v_n^k = (κ / (4 * μ)) * (R_v^2 - y^2 - z^2)` in the transverse
coordinates `(y, z)` (Section III.B, Eq. 5). -/
theorem nanomachineFlowVelocity_eq (μ κ R_v y z : ℝ) :
    nanomachineFlowVelocity μ κ R_v y z = (κ / (4 * μ)) * (R_v ^ 2 - y ^ 2 - z ^ 2) := by
  simp only [nanomachineFlowVelocity_apply, poiseuilleVelocity_apply, perpendicularDistance_sq]
  ring

/-- Nonnegativity of nanomachine flow velocity inside the cylindrical vessel
`y^2 + z^2 ≤ R_v^2`. -/
theorem nanomachineFlowVelocity_nonneg {μ κ R_v y z : ℝ} (hμ : 0 < μ) (hκ : 0 ≤ κ)
    (h_in : y ^ 2 + z ^ 2 ≤ R_v ^ 2) :
    0 ≤ nanomachineFlowVelocity μ κ R_v y z := by
  rw [nanomachineFlowVelocity_eq]
  have hsub : 0 ≤ R_v ^ 2 - y ^ 2 - z ^ 2 := by linarith
  positivity

/-! ### Section III.A: Dispersion Regime Channel Impulse Response -/

/-- Mean axial fluid velocity `v_eff = |∂_x P| * R_v^2 / (8 * η)` across the cylindrical vessel
cross-section (Section III.A, Eq. 2). -/
noncomputable def meanFluidVelocity (dpDx R_v η : ℝ) : ℝ :=
  |dpDx| * R_v ^ 2 / (8 * η)

theorem meanFluidVelocity_def :
    meanFluidVelocity = fun dpDx R_v η ↦ |dpDx| * R_v ^ 2 / (8 * η) := by
  ext dpDx R_v η
  simp only [meanFluidVelocity]

@[simp]
theorem meanFluidVelocity_apply (dpDx R_v η : ℝ) :
    meanFluidVelocity dpDx R_v η = |dpDx| * R_v ^ 2 / (8 * η) := by
  simp only [meanFluidVelocity]

theorem meanFluidVelocity_nonneg {dpDx R_v η : ℝ} (hη : 0 ≤ η) :
    0 ≤ meanFluidVelocity dpDx R_v η := by
  simp only [meanFluidVelocity_apply]
  positivity

/-- The cross-sectional mean velocity `v_eff` equals half the centerline Hagen–Poiseuille
velocity when `κ = |∂_x P|` and `μ = η`. -/
theorem meanFluidVelocity_eq_half_center (dpDx R_v η : ℝ) :
    meanFluidVelocity dpDx R_v η = poiseuilleVelocity η |dpDx| R_v 0 / 2 := by
  simp only [meanFluidVelocity_apply, poiseuilleVelocity_zero]
  ring

/-- Aris–Taylor effective axial diffusion coefficient
`D_eff = D_m + (v_eff * R_v)^2 / (48 * D_m)` in the dispersion regime (Section III.A, line 226;
see `README.md#formalization-notes`). -/
noncomputable def arisTaylorEffectiveDiffusion (D_m v_eff R_v : ℝ) : ℝ :=
  D_m + (v_eff * R_v) ^ 2 / (48 * D_m)

theorem arisTaylorEffectiveDiffusion_def :
    arisTaylorEffectiveDiffusion =
      fun D_m v_eff R_v ↦ D_m + (v_eff * R_v) ^ 2 / (48 * D_m) := by
  ext D_m v_eff R_v
  simp only [arisTaylorEffectiveDiffusion]

@[simp]
theorem arisTaylorEffectiveDiffusion_apply (D_m v_eff R_v : ℝ) :
    arisTaylorEffectiveDiffusion D_m v_eff R_v = D_m + (v_eff * R_v) ^ 2 / (48 * D_m) := by
  simp only [arisTaylorEffectiveDiffusion]

theorem arisTaylorEffectiveDiffusion_pos {D_m : ℝ} (v_eff R_v : ℝ) (hDm : 0 < D_m) :
    0 < arisTaylorEffectiveDiffusion D_m v_eff R_v := by
  simp only [arisTaylorEffectiveDiffusion_apply]
  positivity

/-- Total effective axial diffusion coefficient `D_tot = D_eff + D_rx` accounting for receiver
Brownian motion with diffusion coefficient `D_rx` (Section III.A, line 225). -/
noncomputable def totalDiffusion (D_m v_eff R_v D_rx : ℝ) : ℝ :=
  arisTaylorEffectiveDiffusion D_m v_eff R_v + D_rx

theorem totalDiffusion_def :
    totalDiffusion =
      fun D_m v_eff R_v D_rx ↦ arisTaylorEffectiveDiffusion D_m v_eff R_v + D_rx := by
  ext D_m v_eff R_v D_rx
  simp only [totalDiffusion]

@[simp]
theorem totalDiffusion_apply (D_m v_eff R_v D_rx : ℝ) :
    totalDiffusion D_m v_eff R_v D_rx = arisTaylorEffectiveDiffusion D_m v_eff R_v + D_rx := by
  simp only [totalDiffusion]

theorem totalDiffusion_pos {D_m D_rx : ℝ} (v_eff R_v : ℝ) (hDm : 0 < D_m) (hDrx : 0 ≤ D_rx) :
    0 < totalDiffusion D_m v_eff R_v D_rx := by
  have heff := arisTaylorEffectiveDiffusion_pos v_eff R_v hDm
  simp only [totalDiffusion_apply]
  linarith

/-- Dispersion-regime channel impulse response
`P(t, k) = (V_rx / (π * R_v^2)) * (1 / √(4 * π * D_tot * t)) * exp(-(d_x - v_eff * t)^2 / ...)`
giving the single-molecule observation probability at time `t` and longitudinal separation `d_x`
(Section III.A, Eq. 3). -/
noncomputable def channelImpulseResponse (V_rx R_v D_tot v_eff d_x t : ℝ) : ℝ :=
  (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) *
    Real.exp (-((d_x - v_eff * t) ^ 2) / (4 * D_tot * t))

theorem channelImpulseResponse_def :
    channelImpulseResponse =
      fun V_rx R_v D_tot v_eff d_x t ↦
        (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) *
          Real.exp (-((d_x - v_eff * t) ^ 2) / (4 * D_tot * t)) := by
  ext V_rx R_v D_tot v_eff d_x t
  simp only [channelImpulseResponse]

@[simp]
theorem channelImpulseResponse_apply (V_rx R_v D_tot v_eff d_x t : ℝ) :
    channelImpulseResponse V_rx R_v D_tot v_eff d_x t =
      (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) *
        Real.exp (-((d_x - v_eff * t) ^ 2) / (4 * D_tot * t)) := by
  simp only [channelImpulseResponse]

/-- Strict positivity of the channel impulse response for positive receiver volume `V_rx`,
nonzero vessel radius `R_v`, positive total diffusion `D_tot`, and positive elapsed time `t`. -/
theorem channelImpulseResponse_pos {V_rx R_v D_tot t : ℝ} (v_eff d_x : ℝ)
    (hV : 0 < V_rx) (hR : R_v ≠ 0) (hD : 0 < D_tot) (ht : 0 < t) :
    0 < channelImpulseResponse V_rx R_v D_tot v_eff d_x t := by
  simp only [channelImpulseResponse_apply]
  have hR2 : 0 < R_v ^ 2 := sq_pos_of_ne_zero hR
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Symmetry of the channel impulse response around the advective center `d_x = v_eff * t`. -/
theorem channelImpulseResponse_symm (V_rx R_v D_tot v_eff t δ : ℝ) :
    channelImpulseResponse V_rx R_v D_tot v_eff (v_eff * t - δ) t =
      channelImpulseResponse V_rx R_v D_tot v_eff (v_eff * t + δ) t := by
  simp only [channelImpulseResponse_apply]
  congr 2
  ring

/-- Value of the channel impulse response at the advective center `d_x = v_eff * t`. -/
theorem channelImpulseResponse_at_advection (V_rx R_v D_tot v_eff t : ℝ) :
    channelImpulseResponse V_rx R_v D_tot v_eff (v_eff * t) t =
      (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) := by
  simp [channelImpulseResponse_apply]

/-- For fixed `t ≥ 0` and physical parameters `V_rx ≥ 0`, `D_tot ≥ 0`, the channel impulse
response achieves its global spatial maximum at `d_x = v_eff * t`. -/
theorem channelImpulseResponse_le_at_advection {V_rx R_v D_tot t : ℝ} (v_eff d_x : ℝ)
    (hV : 0 ≤ V_rx) (hD : 0 ≤ D_tot) (ht : 0 ≤ t) :
    channelImpulseResponse V_rx R_v D_tot v_eff d_x t ≤
      channelImpulseResponse V_rx R_v D_tot v_eff (v_eff * t) t := by
  rw [channelImpulseResponse_apply, channelImpulseResponse_at_advection]
  have hpi : 0 ≤ Real.pi := Real.pi_nonneg
  have hpref : 0 ≤ (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) := by
    positivity
  have hexp_arg : -((d_x - v_eff * t) ^ 2) / (4 * D_tot * t) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact neg_nonpos.mpr (sq_nonneg _)
  have hexp : Real.exp (-((d_x - v_eff * t) ^ 2) / (4 * D_tot * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr hexp_arg
  calc
    (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) *
        Real.exp (-((d_x - v_eff * t) ^ 2) / (4 * D_tot * t))
      ≤ (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) * 1 :=
        mul_le_mul_of_nonneg_left hexp hpref
    _ = (V_rx / (Real.pi * R_v ^ 2)) * (1 / Real.sqrt (4 * Real.pi * D_tot * t)) := mul_one _

/-! ### Section III.B: Discrete-Time 3D Random Walk and Gaussian Marginals -/

/-- Discrete-time random walk coordinate `X_n^k = X_n^0 + ∑_{j < k} Δ_j` after `k` time slots
(Section III.B, Eq. 7; 0-indexed over `Finset.range k`). -/
def walkSum (x₀ : ℝ) (Δ : ℕ → ℝ) (k : ℕ) : ℝ :=
  x₀ + ∑ i ∈ Finset.range k, Δ i

theorem walkSum_def :
    walkSum = fun x₀ Δ k ↦ x₀ + ∑ i ∈ Finset.range k, Δ i := by
  ext x₀ Δ k
  simp only [walkSum]

@[simp]
theorem walkSum_apply (x₀ : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    walkSum x₀ Δ k = x₀ + ∑ i ∈ Finset.range k, Δ i := by
  simp only [walkSum]

theorem walkSum_zero (x₀ : ℝ) (Δ : ℕ → ℝ) :
    walkSum x₀ Δ 0 = x₀ := by
  simp [walkSum_apply]

/-- Single-step recurrence `X_n^{k+1} = X_n^k + Δ_k` (Section III.B, Eq. 7). -/
theorem walkSum_succ (x₀ : ℝ) (Δ : ℕ → ℝ) (k : ℕ) :
    walkSum x₀ Δ (k + 1) = walkSum x₀ Δ k + Δ k := by
  simp only [walkSum_apply, Finset.sum_range_succ]
  ring

/-- Longitudinal displacement increment `ΔX_n^k = B_n^k + v_n^k * T` combining axial Brownian
diffusion `B_n^k` and laminar flow advection `V_n^k = v_n^k * T` over slot duration `T`
(Section III.B, Eq. 6). -/
def longitudinalIncrement (B_x v T : ℝ) : ℝ :=
  B_x + v * T

theorem longitudinalIncrement_def :
    longitudinalIncrement = fun B_x v T ↦ B_x + v * T := by
  ext B_x v T
  simp only [longitudinalIncrement]

@[simp]
theorem longitudinalIncrement_apply (B_x v T : ℝ) :
    longitudinalIncrement B_x v T = B_x + v * T := by
  simp only [longitudinalIncrement]

/-- Longitudinal distance `d_x^k = |X_{rx}^k - X_{tx}^k|` between the receiver and transmitter
nanomachines along the vessel axis (Section III.B, Eq. 8). -/
def longitudinalDistance (x_rx x_tx : ℝ) : ℝ :=
  |x_rx - x_tx|

theorem longitudinalDistance_def :
    longitudinalDistance = fun x_rx x_tx ↦ |x_rx - x_tx| := by
  ext x_rx x_tx
  simp only [longitudinalDistance]

@[simp]
theorem longitudinalDistance_apply (x_rx x_tx : ℝ) :
    longitudinalDistance x_rx x_tx = |x_rx - x_tx| := by
  simp only [longitudinalDistance]

theorem longitudinalDistance_nonneg (x_rx x_tx : ℝ) :
    0 ≤ longitudinalDistance x_rx x_tx := by
  simp only [longitudinalDistance_apply]
  exact abs_nonneg _

theorem longitudinalDistance_comm (x_rx x_tx : ℝ) :
    longitudinalDistance x_rx x_tx = longitudinalDistance x_tx x_rx := by
  simp only [longitudinalDistance_apply]
  exact abs_sub_comm x_rx x_tx

theorem longitudinalDistance_self (x : ℝ) :
    longitudinalDistance x x = 0 := by
  simp [longitudinalDistance_apply]

theorem longitudinalDistance_eq_zero_iff (x_rx x_tx : ℝ) :
    longitudinalDistance x_rx x_tx = 0 ↔ x_rx = x_tx := by
  simp [longitudinalDistance_apply, abs_eq_zero, sub_eq_zero]

/-- If `Δ : ℕ → Ω → ℝ` are mutually independent centered Gaussian increments with variance `v`,
then after `k` steps from initial coordinate `x₀`, the random walk coordinate
`ω ↦ walkSum x₀ (fun j ↦ Δ j ω) k` has Gaussian law `gaussianReal x₀ (k • v)`
(Section III.B, Eqs. 3a–3b). -/
theorem walkSum_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x₀ : ℝ) {v : ℝ≥0} {Δ : ℕ → Ω → ℝ}
    (hindep : iIndepFun Δ P) (hΔ : ∀ j, HasLaw (Δ j) (gaussianReal 0 v) P) (k : ℕ) :
    HasLaw (fun ω ↦ walkSum x₀ (fun j ↦ Δ j ω) k) (gaussianReal x₀ (k • v)) P := by
  have hsum : ∀ n : ℕ, HasLaw (∑ j ∈ Finset.range n, Δ j) (gaussianReal 0 (n • v)) P := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_smul, gaussianReal_zero_var]
      have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | succ n ih =>
      have hind : IndepFun (∑ j ∈ Finset.range n, Δ j) (Δ n) P :=
        hindep.indepFun_sum_range_succ₀ (fun j ↦ (hΔ j).aemeasurable) n
      have hadd : P.map ((∑ j ∈ Finset.range n, Δ j) + Δ n) =
          gaussianReal (0 + 0) (n • v + v) :=
        gaussianReal_add_gaussianReal_of_indepFun hind ih (hΔ n)
      rw [Finset.sum_range_succ]
      refine ⟨ih.aemeasurable.add (hΔ n).aemeasurable, ?_⟩
      simpa only [add_zero, succ_nsmul] using hadd
  have hsum_fun :
      HasLaw (fun ω ↦ ∑ j ∈ Finset.range k, Δ j ω) (gaussianReal 0 (k • v)) P := by
    convert hsum k using 1
    funext ω
    exact (Finset.sum_apply ω (Finset.range k) Δ).symm
  simpa only [walkSum_apply, zero_add] using gaussianReal_const_add hsum_fun x₀

/-- Transverse Wiener-process marginal specialization for nanomachine diffusion coefficient `D_n`
and step interval `T`: if each transverse step has law `gaussianReal 0 ⟨2 * D_n * T, _⟩`, then
the coordinate after `k` steps has Gaussian law with mean `x₀` and variance `2 * k * D_n * T`
(Section III.B, Eqs. 3a–3b). -/
theorem transverseCoord_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (x₀ : ℝ) {D_n T : ℝ} (hDn : 0 ≤ D_n) (hT : 0 ≤ T) {Δ : ℕ → Ω → ℝ}
    (hindep : iIndepFun Δ P)
    (hΔ : ∀ j, HasLaw (Δ j) (gaussianReal 0 ⟨2 * D_n * T, by positivity⟩) P) (k : ℕ) :
    HasLaw (fun ω ↦ walkSum x₀ (fun j ↦ Δ j ω) k)
      (gaussianReal x₀ ⟨2 * k * D_n * T, by positivity⟩) P := by
  let v : ℝ≥0 := ⟨2 * D_n * T, by positivity⟩
  have hlaw : HasLaw (fun ω ↦ walkSum x₀ (fun j ↦ Δ j ω) k) (gaussianReal x₀ (k • v)) P :=
    walkSum_hasLaw_gaussianReal x₀ hindep hΔ k
  have hvar : k • v = ⟨2 * k * D_n * T, by positivity⟩ := by
    apply NNReal.eq
    rw [NNReal.coe_nsmul, nsmul_eq_mul]
    change (k : ℝ) * (2 * D_n * T) = 2 * (k : ℝ) * D_n * T
    ring
  rw [hvar] at hlaw
  exact hlaw

end Papers.arxiv_2205_09596
