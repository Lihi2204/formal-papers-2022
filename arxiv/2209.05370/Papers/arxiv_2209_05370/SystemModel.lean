module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Naby Ndiaye, El Houcine Bergou,
   Mounir Ghogho, Hajar El Hammouti, "Age-of-Updates Optimization for UAV-assisted Networks",
   arXiv:2209.05370, https://arxiv.org/abs/2209.05370. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# System Model for UAV-Assisted Networks

Formalization of the communication and UAV energy consumption models from Section II.A and
Section II.B of Ndiaye, Bergou, Ghogho, and El Hammouti, "Age-of-Updates Optimization for
UAV-assisted Networks" (`arXiv:2209.05370`).

## Main declarations

- `Papers.arxiv_2209_05370.UavNetwork`: network configuration bundling time horizon, slot
  duration, device and base-station coordinates, Rician factor, line-of-sight phases, channel
  parameters, transmit powers, bandwidths, UAV propulsion/hovering powers, speed, QoS/energy/spacing
  thresholds, and 3D flight-box bounds.
- `Papers.arxiv_2209_05370.UavNetwork.IsWellPosed`: physical positivity, ground-plane,
  unit-modulus, and bounding-box conditions on a `UavNetwork`.
- `Papers.arxiv_2209_05370.ricianChannel`, `deviceUavChannel`, `uavBsChannel`: air-to-ground
  Rician fading channel realization and its link instantiations.
- `Papers.arxiv_2209_05370.deviceUavDist`, `uavBsDist`: 3D Euclidean distances for device-to-UAV
  and UAV-to-BS links.
- `Papers.arxiv_2209_05370.deviceUavSnr`, `uavBsSnr`: instantaneous signal-to-noise ratios.
- `Papers.arxiv_2209_05370.deviceUavRate`, `uavBsRate`: Shannon-rate expressions in base 2.
- `Papers.arxiv_2209_05370.flightTime`, `flyingEnergy`, `hoveringEnergy`, `commEnergy`,
  `uavEnergy`: rotary-wing UAV travel time and per-slot energy consumption decomposition.
- `Papers.arxiv_2209_05370.sampleNetwork`: concrete non-degenerate well-posed network witness.

## Source correspondence

Corresponds to Section II.A (communication model: Rician fading channel, 3D Euclidean distances,
SNRs, and achievable rates) and Section II.B (UAV propulsion, hovering, and communication energy
model) of `main.tex`.

## Formalization Notes

None for the Section II.A–II.B definitions formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_05370

section NetworkParameters

/-- System parameters for a multi-UAV-assisted IoT data collection network with time
horizon `K`, slot duration `τ`, ground IoT positions `q`, macro base station position `qBS`,
Rician factor `ricianFactor`, line-of-sight phases, channel gain `β₀`, noise power `σSq`,
transmit powers, bandwidths, rotary-wing propulsion/hovering powers, speed, thresholds, and
3D flight-box bounds. -/
@[ext]
structure UavNetwork (I U : Type*) where
  /-- Number of discrete time slots in the horizon. -/
  K : ℕ
  /-- Duration of each time slot. -/
  τ : ℝ
  /-- Ground positions of IoT devices in 3D Euclidean space. -/
  q : I → EuclideanSpace ℝ (Fin 3)
  /-- Position of the macro base station in 3D Euclidean space. -/
  qBS : EuclideanSpace ℝ (Fin 3)
  /-- Rician fading factor `Ω`. -/
  ricianFactor : ℝ
  /-- Line-of-sight component for the link from IoT device `i` to UAV `u` at slot `k`. -/
  losDeviceUav : I → U → ℕ → ℂ
  /-- Line-of-sight component for the link from UAV `u` to the base station at slot `k`. -/
  losUavBs : U → ℕ → ℂ
  /-- Reference channel power gain at reference distance `1` m. -/
  β₀ : ℝ
  /-- Thermal noise power `σ^2`. -/
  σSq : ℝ
  /-- Transmit power of IoT device `i` during slot `k`. -/
  pDevice : I → ℕ → ℝ
  /-- Transmit power of UAV `u` during slot `k`. -/
  pUav : U → ℕ → ℝ
  /-- Allocated bandwidth between IoT device `i` and UAV `u` during slot `k`. -/
  bwDeviceUav : I → U → ℕ → ℝ
  /-- Allocated bandwidth between UAV `u` and the base station during slot `k`. -/
  bwUavBs : U → ℕ → ℝ
  /-- Propulsion (flying) power of UAV `u`. -/
  pFly : U → ℝ
  /-- Hovering power of UAV `u`. -/
  pHover : U → ℝ
  /-- Constant flight speed of the UAVs. -/
  speed : ℝ
  /-- Minimum required expected rate threshold for IoT devices. -/
  rBarI : ℝ
  /-- Minimum required expected rate threshold for UAVs. -/
  rBarU : ℝ
  /-- Maximum energy budget for UAV `u` per slot. -/
  eMax : U → ℝ
  /-- Minimum inter-UAV collision-avoidance distance. -/
  dMin : ℝ
  /-- Lower `x`-coordinate bound for UAV `u`. -/
  xMin : U → ℝ
  /-- Upper `x`-coordinate bound for UAV `u`. -/
  xMax : U → ℝ
  /-- Lower `y`-coordinate bound for UAV `u`. -/
  yMin : U → ℝ
  /-- Upper `y`-coordinate bound for UAV `u`. -/
  yMax : U → ℝ
  /-- Lower altitude (`z`-coordinate) bound for UAV `u`. -/
  zMin : U → ℝ
  /-- Upper altitude (`z`-coordinate) bound for UAV `u`. -/
  zMax : U → ℝ

/-- Physical well-posedness conditions on a `UavNetwork`: positive horizon and slot duration,
ground-plane IoT positions, nonnegative Rician factor, unit-modulus LoS phases, positive channel
gain, noise power, transmit powers, bandwidths, and speed, nonnegative propulsion/hovering
powers, rate/energy/spacing thresholds, and nonempty positive-altitude 3D box bounds. -/
structure UavNetwork.IsWellPosed {I U : Type*} (net : UavNetwork I U) : Prop where
  /-- Positive number of time slots. -/
  K_pos : 0 < net.K
  /-- Positive time slot duration. -/
  τ_pos : 0 < net.τ
  /-- Nonnegative Rician fading factor. -/
  ricianFactor_nonneg : 0 ≤ net.ricianFactor
  /-- Ground IoT devices lie on the `z = 0` plane. -/
  ground_iot : ∀ i, net.q i 2 = 0
  /-- Unit-modulus LoS component on every device-to-UAV link. -/
  losDeviceUav_unit : ∀ i u k, ‖net.losDeviceUav i u k‖ = 1
  /-- Unit-modulus LoS component on every UAV-to-BS link. -/
  losUavBs_unit : ∀ u k, ‖net.losUavBs u k‖ = 1
  /-- Positive reference channel power gain. -/
  β₀_pos : 0 < net.β₀
  /-- Positive thermal noise power. -/
  σSq_pos : 0 < net.σSq
  /-- Positive IoT transmit powers. -/
  pDevice_pos : ∀ i k, 0 < net.pDevice i k
  /-- Positive UAV transmit powers. -/
  pUav_pos : ∀ u k, 0 < net.pUav u k
  /-- Positive device-to-UAV bandwidths. -/
  bwDeviceUav_pos : ∀ i u k, 0 < net.bwDeviceUav i u k
  /-- Positive UAV-to-BS bandwidths. -/
  bwUavBs_pos : ∀ u k, 0 < net.bwUavBs u k
  /-- Nonnegative propulsion powers. -/
  pFly_nonneg : ∀ u, 0 ≤ net.pFly u
  /-- Nonnegative hovering powers. -/
  pHover_nonneg : ∀ u, 0 ≤ net.pHover u
  /-- Positive UAV flight speed. -/
  speed_pos : 0 < net.speed
  /-- Nonnegative IoT rate threshold. -/
  rBarI_nonneg : 0 ≤ net.rBarI
  /-- Nonnegative UAV rate threshold. -/
  rBarU_nonneg : 0 ≤ net.rBarU
  /-- Nonnegative UAV energy budgets. -/
  eMax_nonneg : ∀ u, 0 ≤ net.eMax u
  /-- Nonnegative collision-avoidance distance. -/
  dMin_nonneg : 0 ≤ net.dMin
  /-- Valid `x`-coordinate interval for every UAV. -/
  x_bounds : ∀ u, net.xMin u ≤ net.xMax u
  /-- Valid `y`-coordinate interval for every UAV. -/
  y_bounds : ∀ u, net.yMin u ≤ net.yMax u
  /-- Strictly positive minimum UAV altitude. -/
  zMin_pos : ∀ u, 0 < net.zMin u
  /-- Valid `z`-coordinate interval for every UAV. -/
  z_bounds : ∀ u, net.zMin u ≤ net.zMax u

end NetworkParameters

section RicianChannel

/-- Air-to-ground Rician fading channel realization combining a line-of-sight component `los`
and a non-line-of-sight component `nlos` with Rician factor `Ω`. -/
noncomputable def ricianChannel (Ω : ℝ) (los nlos : ℂ) : ℂ :=
  Real.sqrt (Ω / (Ω + 1)) • los + Real.sqrt (1 / (Ω + 1)) • nlos

/-- Unfolding lemma for `ricianChannel`. -/
theorem ricianChannel_def (Ω : ℝ) (los nlos : ℂ) :
    ricianChannel Ω los nlos =
      Real.sqrt (Ω / (Ω + 1)) • los + Real.sqrt (1 / (Ω + 1)) • nlos := rfl

/-- Complex-multiplication form of `ricianChannel`. -/
theorem ricianChannel_eq_cast (Ω : ℝ) (los nlos : ℂ) :
    ricianChannel Ω los nlos =
      (Real.sqrt (Ω / (Ω + 1)) : ℂ) * los + (Real.sqrt (1 / (Ω + 1)) : ℂ) * nlos := by
  simp [ricianChannel, Complex.real_smul]

/-- When the non-line-of-sight component vanishes, `ricianChannel` reduces to the scaled LoS
component. -/
@[simp]
theorem ricianChannel_nlos_zero (Ω : ℝ) (los : ℂ) :
    ricianChannel Ω los 0 = Real.sqrt (Ω / (Ω + 1)) • los := by simp [ricianChannel]

/-- Squared modulus of `ricianChannel` when the LoS component has unit modulus, the NLoS
component vanishes, and `0 ≤ Ω`. -/
theorem ricianChannel_normSq_of_nlos_zero {Ω : ℝ} {los nlos : ℂ}
    (hΩ : 0 ≤ Ω) (hlos : ‖los‖ = 1) (hnlos : nlos = 0) :
    ‖ricianChannel Ω los nlos‖ ^ 2 = Ω / (Ω + 1) := by
  subst hnlos
  rw [ricianChannel_nlos_zero, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hlos, mul_one]
  exact Real.sq_sqrt (div_nonneg hΩ (by linarith))

/-- `Complex.normSq` of `ricianChannel` when the LoS component has unit modulus, the NLoS
component vanishes, and `0 ≤ Ω`. -/
theorem ricianChannel_complex_normSq_of_nlos_zero {Ω : ℝ} {los nlos : ℂ}
    (hΩ : 0 ≤ Ω) (hlos : ‖los‖ = 1) (hnlos : nlos = 0) :
    Complex.normSq (ricianChannel Ω los nlos) = Ω / (Ω + 1) := by
  rw [Complex.normSq_eq_norm_sq]
  exact ricianChannel_normSq_of_nlos_zero hΩ hlos hnlos

/-- When `Ω = 0` (pure Rayleigh fading), the squared modulus of `ricianChannel` equals
`‖nlos‖ ^ 2`. -/
theorem ricianChannel_normSq_of_ricianFactor_zero {Ω : ℝ} {los nlos : ℂ} (hΩ : Ω = 0) :
    ‖ricianChannel Ω los nlos‖ ^ 2 = ‖nlos‖ ^ 2 := by
  subst hΩ
  simp [ricianChannel]

/-- Device-to-UAV Rician channel realization for device `i`, UAV `u`, slot `k`, and NLoS
realization `nlos`. -/
noncomputable def deviceUavChannel {I U : Type*} (net : UavNetwork I U)
    (nlos : ℂ) (i : I) (u : U) (k : ℕ) : ℂ :=
  ricianChannel net.ricianFactor (net.losDeviceUav i u k) nlos

/-- Unfolding lemma for `deviceUavChannel`. -/
theorem deviceUavChannel_def {I U : Type*} (net : UavNetwork I U) (nlos : ℂ) (i : I) (u : U)
    (k : ℕ) :
    deviceUavChannel net nlos i u k =
      ricianChannel net.ricianFactor (net.losDeviceUav i u k) nlos := rfl

/-- UAV-to-BS Rician channel realization for UAV `u`, slot `k`, and NLoS realization `nlos`. -/
noncomputable def uavBsChannel {I U : Type*} (net : UavNetwork I U)
    (nlos : ℂ) (u : U) (k : ℕ) : ℂ :=
  ricianChannel net.ricianFactor (net.losUavBs u k) nlos

/-- Unfolding lemma for `uavBsChannel`. -/
theorem uavBsChannel_def {I U : Type*} (net : UavNetwork I U) (nlos : ℂ) (u : U) (k : ℕ) :
    uavBsChannel net nlos u k = ricianChannel net.ricianFactor (net.losUavBs u k) nlos := rfl

/-- Squared modulus of `deviceUavChannel` in the pure-LoS (`nlos = 0`) case for a well-posed
network. -/
theorem deviceUavChannel_normSq_of_nlos_zero {I U : Type*} {net : UavNetwork I U}
    (hnet : net.IsWellPosed) {nlos : ℂ} (hnlos : nlos = 0) (i : I) (u : U) (k : ℕ) :
    ‖deviceUavChannel net nlos i u k‖ ^ 2 = net.ricianFactor / (net.ricianFactor + 1) :=
  ricianChannel_normSq_of_nlos_zero hnet.ricianFactor_nonneg (hnet.losDeviceUav_unit i u k) hnlos

/-- Squared modulus of `uavBsChannel` in the pure-LoS (`nlos = 0`) case for a well-posed
network. -/
theorem uavBsChannel_normSq_of_nlos_zero {I U : Type*} {net : UavNetwork I U}
    (hnet : net.IsWellPosed) {nlos : ℂ} (hnlos : nlos = 0) (u : U) (k : ℕ) :
    ‖uavBsChannel net nlos u k‖ ^ 2 = net.ricianFactor / (net.ricianFactor + 1) :=
  ricianChannel_normSq_of_nlos_zero hnet.ricianFactor_nonneg (hnet.losUavBs_unit u k) hnlos

end RicianChannel

section Distances

variable {I U : Type*}

/-- Euclidean distance between IoT device `i` and UAV `u` at time slot `k` along trajectory `w`. -/
noncomputable def deviceUavDist (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (i : I) (u : U) (k : ℕ) : ℝ :=
  dist (net.q i) (w u k)

/-- Unfolding lemma for `deviceUavDist`. -/
theorem deviceUavDist_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (i : I) (u : U) (k : ℕ) : deviceUavDist net w i u k = dist (net.q i) (w u k) := rfl

/-- Nonnegativity of `deviceUavDist`. -/
theorem deviceUavDist_nonneg (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (i : I) (u : U) (k : ℕ) : 0 ≤ deviceUavDist net w i u k := dist_nonneg

/-- Norm expression for `deviceUavDist`. -/
theorem deviceUavDist_eq_norm (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (i : I) (u : U) (k : ℕ) : deviceUavDist net w i u k = ‖net.q i - w u k‖ := dist_eq_norm _ _

/-- Squared distance between device `i` and UAV `u` expanded over the three spatial coordinates. -/
theorem deviceUavDist_sq_eq_coords (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (i : I) (u : U) (k : ℕ) :
    deviceUavDist net w i u k ^ 2 =
      (w u k 0 - net.q i 0) ^ 2 + (w u k 1 - net.q i 1) ^ 2 + (w u k 2 - net.q i 2) ^ 2 := by
  rw [deviceUavDist_def, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]
  ring

/-- Squared distance between ground device `i` (`z = 0`) and UAV `u`. -/
theorem deviceUavDist_sq_eq_of_ground (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) {i : I} (hq : net.q i 2 = 0) (u : U) (k : ℕ) :
    deviceUavDist net w i u k ^ 2 =
      (w u k 0 - net.q i 0) ^ 2 + (w u k 1 - net.q i 1) ^ 2 + (w u k 2) ^ 2 := by
  rw [deviceUavDist_sq_eq_coords, hq, sub_zero]

/-- Positivity of `deviceUavDist` whenever the device lies on the ground plane and the UAV has
strictly positive altitude. -/
theorem deviceUavDist_pos_of_pos_altitude (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) {i : I} {u : U} {k : ℕ}
    (hq : net.q i 2 = 0) (hw : 0 < w u k 2) : 0 < deviceUavDist net w i u k := by
  rw [deviceUavDist_def, dist_pos]
  intro h
  have h2 : net.q i 2 = w u k 2 := congrArg (fun x => x 2) h
  linarith

/-- Positivity of `deviceUavDist` for a well-posed network when the UAV altitude satisfies its
lower box bound. -/
theorem deviceUavDist_pos_of_min_altitude {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {i : I} {u : U} {k : ℕ} (hw : net.zMin u ≤ w u k 2) :
    0 < deviceUavDist net w i u k :=
  deviceUavDist_pos_of_pos_altitude net w (hnet.ground_iot i) ((hnet.zMin_pos u).trans_le hw)

/-- Euclidean distance between UAV `u` and the macro base station at time slot `k`. -/
noncomputable def uavBsDist (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : ℝ :=
  dist (w u k) net.qBS

/-- Unfolding lemma for `uavBsDist`. -/
theorem uavBsDist_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : uavBsDist net w u k = dist (w u k) net.qBS := rfl

/-- Nonnegativity of `uavBsDist`. -/
theorem uavBsDist_nonneg (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : 0 ≤ uavBsDist net w u k := dist_nonneg

/-- Norm expression for `uavBsDist`. -/
theorem uavBsDist_eq_norm (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : uavBsDist net w u k = ‖w u k - net.qBS‖ := dist_eq_norm _ _

/-- Squared distance between UAV `u` and the base station expanded over the three spatial
coordinates. -/
theorem uavBsDist_sq_eq_coords (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) :
    uavBsDist net w u k ^ 2 =
      (w u k 0 - net.qBS 0) ^ 2 + (w u k 1 - net.qBS 1) ^ 2 + (w u k 2 - net.qBS 2) ^ 2 := by
  rw [uavBsDist_def, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Real.dist_eq, sq_abs]

/-- Positivity of `uavBsDist` when the UAV position differs from the base station position. -/
theorem uavBsDist_pos_of_ne (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    {u : U} {k : ℕ} (hne : w u k ≠ net.qBS) : 0 < uavBsDist net w u k := dist_pos.mpr hne

/-- Positivity of `uavBsDist` when the UAV altitude exceeds the base station altitude. -/
theorem uavBsDist_pos_of_altitude_lt (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) {u : U} {k : ℕ} (halt : net.qBS 2 < w u k 2) :
    0 < uavBsDist net w u k := by
  apply uavBsDist_pos_of_ne
  intro h
  have h2 : w u k 2 = net.qBS 2 := congrArg (fun x => x 2) h
  linarith

end Distances

section SnrAndRates

variable {I U : Type*}

/-- Signal-to-noise ratio of IoT device `i` with respect to UAV `u` during time slot `k` for
channel realization `Δ`. -/
noncomputable def deviceUavSnr (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) : ℝ :=
  net.pDevice i k * ‖Δ‖ ^ 2 * net.β₀ * (deviceUavDist net w i u k) ^ (-2 : ℤ) / net.σSq

/-- Unfolding lemma for `deviceUavSnr`. -/
theorem deviceUavSnr_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    deviceUavSnr net w Δ i u k =
      net.pDevice i k * ‖Δ‖ ^ 2 * net.β₀ * (deviceUavDist net w i u k) ^ (-2 : ℤ) /
        net.σSq := rfl

private theorem snr_eq_div_sq (P : ℝ) (Δ : ℂ) (β₀ d σSq : ℝ) :
    P * ‖Δ‖ ^ 2 * β₀ * d ^ (-2 : ℤ) / σSq = P * ‖Δ‖ ^ 2 * β₀ / (σSq * d ^ 2) := by
  rw [zpow_neg, zpow_two, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  ring

private theorem snr_nonneg_of_pos {P : ℝ} (Δ : ℂ) {β₀ d σSq : ℝ}
    (hP : 0 < P) (hβ : 0 < β₀) (hd : 0 ≤ d) (hσ : 0 < σSq) :
    0 ≤ P * ‖Δ‖ ^ 2 * β₀ * d ^ (-2 : ℤ) / σSq := by
  have hz : 0 ≤ d ^ (-2 : ℤ) := zpow_nonneg hd _
  positivity

private theorem snr_pos_of_pos {P : ℝ} {Δ : ℂ} {β₀ d σSq : ℝ}
    (hP : 0 < P) (hΔ : Δ ≠ 0) (hβ : 0 < β₀) (hd : 0 < d) (hσ : 0 < σSq) :
    0 < P * ‖Δ‖ ^ 2 * β₀ * d ^ (-2 : ℤ) / σSq := by
  have hnorm : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  have hz : 0 < d ^ (-2 : ℤ) := zpow_pos hd _
  positivity

private theorem snr_pos_iff_of_pos {P : ℝ} {Δ : ℂ} {β₀ d σSq : ℝ}
    (hP : 0 < P) (hβ : 0 < β₀) (hd : 0 ≤ d) (hσ : 0 < σSq) :
    0 < P * ‖Δ‖ ^ 2 * β₀ * d ^ (-2 : ℤ) / σSq ↔ Δ ≠ 0 ∧ 0 < d := by
  constructor
  · intro h
    rw [snr_eq_div_sq] at h
    have hnum_nonneg : 0 ≤ P * ‖Δ‖ ^ 2 * β₀ := by positivity
    rcases div_pos_iff.mp h with ⟨hnum, hden⟩ | ⟨hnum, _⟩
    · refine ⟨fun h0 => by subst h0; simp at hnum, ?_⟩
      have hd2 : 0 < d ^ 2 := by nlinarith
      exact hd.lt_of_ne' (fun hd0 => by simp [hd0] at hd2)
    · exact absurd hnum (not_lt_of_ge hnum_nonneg)
  · rintro ⟨hΔ, hdpos⟩
    exact snr_pos_of_pos hP hΔ hβ hdpos hσ

private theorem rate_nonneg_of_nonneg {bw snr : ℝ} (hbw : 0 ≤ bw) (hsnr : 0 ≤ snr) :
    0 ≤ bw * Real.logb 2 (1 + snr) :=
  mul_nonneg hbw (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right hsnr))

private theorem rate_pos_iff_of_pos {bw snr : ℝ} (hbw : 0 < bw) (hsnr : 0 ≤ snr) :
    0 < bw * Real.logb 2 (1 + snr) ↔ 0 < snr := by
  rw [mul_pos_iff_of_pos_left hbw, Real.logb_pos_iff one_lt_two (by linarith)]
  exact lt_add_iff_pos_right 1

private theorem rate_ge_iff_of_pos {bw snr r : ℝ} (hbw : 0 < bw) (hsnr : 0 ≤ snr) :
    r ≤ bw * Real.logb 2 (1 + snr) ↔ (2 : ℝ) ^ (r / bw) - 1 ≤ snr := by
  have h1 : 0 < 1 + snr := add_pos_of_pos_of_nonneg one_pos hsnr
  rw [← div_le_iff₀' hbw, Real.le_logb_iff_rpow_le one_lt_two h1, sub_le_iff_le_add']

/-- Fraction form of `deviceUavSnr` with squared distance in the denominator. -/
theorem deviceUavSnr_eq_div_sq (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    deviceUavSnr net w Δ i u k =
      net.pDevice i k * ‖Δ‖ ^ 2 * net.β₀ / (net.σSq * deviceUavDist net w i u k ^ 2) :=
  snr_eq_div_sq _ _ _ _ _

/-- Factored form of `deviceUavSnr` isolating the inverse squared distance. -/
theorem deviceUavSnr_eq_mul_inv_dist_sq (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    deviceUavSnr net w Δ i u k =
      (net.pDevice i k * ‖Δ‖ ^ 2 * net.β₀ / net.σSq) * (deviceUavDist net w i u k ^ 2)⁻¹ := by
  rw [deviceUavSnr_def, zpow_neg, zpow_two]
  ring

/-- Nonnegativity of `deviceUavSnr` on a well-posed network. -/
theorem deviceUavSnr_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    0 ≤ deviceUavSnr net w Δ i u k :=
  snr_nonneg_of_pos Δ (hnet.pDevice_pos i k) hnet.β₀_pos
    (deviceUavDist_nonneg net w i u k) hnet.σSq_pos

/-- Positivity of `deviceUavSnr` when the channel realization is nonzero and the device-UAV
distance is strictly positive. -/
theorem deviceUavSnr_pos {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {Δ : ℂ} {i : I} {u : U} {k : ℕ}
    (hΔ : Δ ≠ 0) (hd : 0 < deviceUavDist net w i u k) : 0 < deviceUavSnr net w Δ i u k :=
  snr_pos_of_pos (hnet.pDevice_pos i k) hΔ hnet.β₀_pos hd hnet.σSq_pos

/-- Characterization of strict positivity of `deviceUavSnr` on a well-posed network. -/
theorem deviceUavSnr_pos_iff {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    0 < deviceUavSnr net w Δ i u k ↔ Δ ≠ 0 ∧ 0 < deviceUavDist net w i u k :=
  snr_pos_iff_of_pos (hnet.pDevice_pos i k) hnet.β₀_pos
    (deviceUavDist_nonneg net w i u k) hnet.σSq_pos

/-- Signal-to-noise ratio of UAV `u` when transmitting to the base station during time slot `k`
for channel realization `Δ`. -/
noncomputable def uavBsSnr (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) : ℝ :=
  net.pUav u k * ‖Δ‖ ^ 2 * net.β₀ * (uavBsDist net w u k) ^ (-2 : ℤ) / net.σSq

/-- Unfolding lemma for `uavBsSnr`. -/
theorem uavBsSnr_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (u : U) (k : ℕ) :
    uavBsSnr net w Δ u k =
      net.pUav u k * ‖Δ‖ ^ 2 * net.β₀ * (uavBsDist net w u k) ^ (-2 : ℤ) / net.σSq := rfl

/-- Fraction form of `uavBsSnr` with squared distance in the denominator. -/
theorem uavBsSnr_eq_div_sq (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (u : U) (k : ℕ) :
    uavBsSnr net w Δ u k =
      net.pUav u k * ‖Δ‖ ^ 2 * net.β₀ / (net.σSq * uavBsDist net w u k ^ 2) :=
  snr_eq_div_sq _ _ _ _ _

/-- Factored form of `uavBsSnr` isolating the inverse squared distance. -/
theorem uavBsSnr_eq_mul_inv_dist_sq (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (u : U) (k : ℕ) :
    uavBsSnr net w Δ u k =
      (net.pUav u k * ‖Δ‖ ^ 2 * net.β₀ / net.σSq) * (uavBsDist net w u k ^ 2)⁻¹ := by
  rw [uavBsSnr_def, zpow_neg, zpow_two]
  ring

/-- Nonnegativity of `uavBsSnr` on a well-posed network. -/
theorem uavBsSnr_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) :
    0 ≤ uavBsSnr net w Δ u k :=
  snr_nonneg_of_pos Δ (hnet.pUav_pos u k) hnet.β₀_pos (uavBsDist_nonneg net w u k) hnet.σSq_pos

/-- Positivity of `uavBsSnr` when the channel realization is nonzero and the UAV-BS distance is
strictly positive. -/
theorem uavBsSnr_pos {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {Δ : ℂ} {u : U} {k : ℕ}
    (hΔ : Δ ≠ 0) (hd : 0 < uavBsDist net w u k) : 0 < uavBsSnr net w Δ u k :=
  snr_pos_of_pos (hnet.pUav_pos u k) hΔ hnet.β₀_pos hd hnet.σSq_pos

/-- Characterization of strict positivity of `uavBsSnr` on a well-posed network. -/
theorem uavBsSnr_pos_iff {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) :
    0 < uavBsSnr net w Δ u k ↔ Δ ≠ 0 ∧ 0 < uavBsDist net w u k :=
  snr_pos_iff_of_pos (hnet.pUav_pos u k) hnet.β₀_pos (uavBsDist_nonneg net w u k) hnet.σSq_pos

/-- Achievable uplink rate of IoT device `i` when associated with UAV `u` during time slot `k`
for channel realization `Δ`. -/
noncomputable def deviceUavRate (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) : ℝ :=
  net.bwDeviceUav i u k * Real.logb 2 (1 + deviceUavSnr net w Δ i u k)

/-- Unfolding lemma for `deviceUavRate`. -/
theorem deviceUavRate_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    deviceUavRate net w Δ i u k =
      net.bwDeviceUav i u k * Real.logb 2 (1 + deviceUavSnr net w Δ i u k) := rfl

/-- Nonnegativity of `deviceUavRate` on a well-posed network. -/
theorem deviceUavRate_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    0 ≤ deviceUavRate net w Δ i u k :=
  rate_nonneg_of_nonneg (hnet.bwDeviceUav_pos i u k).le (deviceUavSnr_nonneg hnet w Δ i u k)

/-- `deviceUavRate` is strictly positive iff `deviceUavSnr` is strictly positive. -/
theorem deviceUavRate_pos_iff {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    0 < deviceUavRate net w Δ i u k ↔ 0 < deviceUavSnr net w Δ i u k :=
  rate_pos_iff_of_pos (hnet.bwDeviceUav_pos i u k) (deviceUavSnr_nonneg hnet w Δ i u k)

/-- `deviceUavRate` is strictly positive iff `Δ ≠ 0` and the device-UAV distance is positive. -/
theorem deviceUavRate_pos_iff_ne_zero_and_dist_pos {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) :
    0 < deviceUavRate net w Δ i u k ↔ Δ ≠ 0 ∧ 0 < deviceUavDist net w i u k :=
  (deviceUavRate_pos_iff hnet w Δ i u k).trans (deviceUavSnr_pos_iff hnet w Δ i u k)

/-- Positivity of `deviceUavRate` from nonzero channel realization and positive distance. -/
theorem deviceUavRate_pos {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {Δ : ℂ} {i : I} {u : U} {k : ℕ}
    (hΔ : Δ ≠ 0) (hd : 0 < deviceUavDist net w i u k) : 0 < deviceUavRate net w Δ i u k :=
  (deviceUavRate_pos_iff hnet w Δ i u k).mpr (deviceUavSnr_pos hnet hΔ hd)

/-- Equivalence between a rate lower bound `r ≤ deviceUavRate` and an SNR lower bound via base-2
exponentiation. -/
theorem deviceUavRate_ge_iff_snr_ge {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (i : I) (u : U) (k : ℕ) (r : ℝ) :
    r ≤ deviceUavRate net w Δ i u k ↔
      (2 : ℝ) ^ (r / net.bwDeviceUav i u k) - 1 ≤ deviceUavSnr net w Δ i u k :=
  rate_ge_iff_of_pos (hnet.bwDeviceUav_pos i u k) (deviceUavSnr_nonneg hnet w Δ i u k)

/-- Achievable transmission rate of UAV `u` to the base station during time slot `k` for channel
realization `Δ`. -/
noncomputable def uavBsRate (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) : ℝ :=
  net.bwUavBs u k * Real.logb 2 (1 + uavBsSnr net w Δ u k)

/-- Unfolding lemma for `uavBsRate`. -/
theorem uavBsRate_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (Δ : ℂ) (u : U) (k : ℕ) :
    uavBsRate net w Δ u k = net.bwUavBs u k * Real.logb 2 (1 + uavBsSnr net w Δ u k) := rfl

/-- Nonnegativity of `uavBsRate` on a well-posed network. -/
theorem uavBsRate_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) :
    0 ≤ uavBsRate net w Δ u k :=
  rate_nonneg_of_nonneg (hnet.bwUavBs_pos u k).le (uavBsSnr_nonneg hnet w Δ u k)

/-- `uavBsRate` is strictly positive iff `uavBsSnr` is strictly positive. -/
theorem uavBsRate_pos_iff {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) :
    0 < uavBsRate net w Δ u k ↔ 0 < uavBsSnr net w Δ u k :=
  rate_pos_iff_of_pos (hnet.bwUavBs_pos u k) (uavBsSnr_nonneg hnet w Δ u k)

/-- `uavBsRate` is strictly positive iff `Δ ≠ 0` and the UAV-BS distance is positive. -/
theorem uavBsRate_pos_iff_ne_zero_and_dist_pos {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) :
    0 < uavBsRate net w Δ u k ↔ Δ ≠ 0 ∧ 0 < uavBsDist net w u k :=
  (uavBsRate_pos_iff hnet w Δ u k).trans (uavBsSnr_pos_iff hnet w Δ u k)

/-- Positivity of `uavBsRate` from nonzero channel realization and positive distance. -/
theorem uavBsRate_pos {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {Δ : ℂ} {u : U} {k : ℕ}
    (hΔ : Δ ≠ 0) (hd : 0 < uavBsDist net w u k) : 0 < uavBsRate net w Δ u k :=
  (uavBsRate_pos_iff hnet w Δ u k).mpr (uavBsSnr_pos hnet hΔ hd)

/-- Equivalence between a rate lower bound `r ≤ uavBsRate` and an SNR lower bound via base-2
exponentiation. -/
theorem uavBsRate_ge_iff_snr_ge {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (Δ : ℂ) (u : U) (k : ℕ) (r : ℝ) :
    r ≤ uavBsRate net w Δ u k ↔
      (2 : ℝ) ^ (r / net.bwUavBs u k) - 1 ≤ uavBsSnr net w Δ u k :=
  rate_ge_iff_of_pos (hnet.bwUavBs_pos u k) (uavBsSnr_nonneg hnet w Δ u k)

end SnrAndRates

section EnergyModel

variable {I U : Type*}

/-- Travel time of UAV `u` moving from `w u k` to `w u (k + 1)` at constant speed `net.speed`. -/
noncomputable def flightTime (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : ℝ :=
  net.speed⁻¹ * dist (w u k) (w u (k + 1))

/-- Unfolding lemma for `flightTime`. -/
theorem flightTime_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : flightTime net w u k = net.speed⁻¹ * dist (w u k) (w u (k + 1)) := rfl

/-- Norm expression for `flightTime`. -/
theorem flightTime_eq_norm (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : flightTime net w u k = net.speed⁻¹ * ‖w u k - w u (k + 1)‖ := by
  rw [flightTime_def, dist_eq_norm]

/-- Nonnegativity of `flightTime` on a well-posed network. -/
theorem flightTime_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : 0 ≤ flightTime net w u k :=
  mul_nonneg (inv_nonneg.mpr hnet.speed_pos.le) dist_nonneg

/-- Propulsion (flying) energy consumed by UAV `u` during time slot `k`. -/
noncomputable def flyingEnergy (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : ℝ :=
  net.pFly u * flightTime net w u k

/-- Unfolding lemma for `flyingEnergy`. -/
theorem flyingEnergy_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : flyingEnergy net w u k = net.pFly u * flightTime net w u k := rfl

/-- Hovering energy consumed by UAV `u` during time slot `k`. -/
noncomputable def hoveringEnergy (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : ℝ :=
  net.pHover u * (net.τ - flightTime net w u k)

/-- Unfolding lemma for `hoveringEnergy`. -/
theorem hoveringEnergy_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) :
    hoveringEnergy net w u k = net.pHover u * (net.τ - flightTime net w u k) := rfl

/-- Communication (transmission) energy consumed by UAV `u` during time slot `k`. -/
noncomputable def commEnergy (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : ℝ :=
  net.pUav u k * (net.τ - flightTime net w u k)

/-- Unfolding lemma for `commEnergy`. -/
theorem commEnergy_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) : commEnergy net w u k = net.pUav u k * (net.τ - flightTime net w u k) := rfl

/-- Total energy consumed by UAV `u` during time slot `k`. -/
noncomputable def uavEnergy (net : UavNetwork I U)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : ℝ :=
  net.pFly u * flightTime net w u k +
    (net.pHover u + net.pUav u k) * (net.τ - flightTime net w u k)

/-- Unfolding lemma for `uavEnergy`. -/
theorem uavEnergy_def (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) :
    uavEnergy net w u k = net.pFly u * flightTime net w u k +
      (net.pHover u + net.pUav u k) * (net.τ - flightTime net w u k) := rfl

/-- Decomposition of `uavEnergy` into flying, hovering, and communication energy components. -/
theorem uavEnergy_eq_sum (net : UavNetwork I U) (w : U → ℕ → EuclideanSpace ℝ (Fin 3))
    (u : U) (k : ℕ) :
    uavEnergy net w u k =
      flyingEnergy net w u k + hoveringEnergy net w u k + commEnergy net w u k := by
  rw [uavEnergy_def, flyingEnergy_def, hoveringEnergy_def, commEnergy_def]
  ring

/-- Nonnegativity of `flyingEnergy` on a well-posed network. -/
theorem flyingEnergy_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    (w : U → ℕ → EuclideanSpace ℝ (Fin 3)) (u : U) (k : ℕ) : 0 ≤ flyingEnergy net w u k :=
  mul_nonneg (hnet.pFly_nonneg u) (flightTime_nonneg hnet w u k)

/-- Nonnegativity of `hoveringEnergy` when the flight time does not exceed the slot duration. -/
theorem hoveringEnergy_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {u : U} {k : ℕ}
    (ht : flightTime net w u k ≤ net.τ) : 0 ≤ hoveringEnergy net w u k :=
  mul_nonneg (hnet.pHover_nonneg u) (sub_nonneg.mpr ht)

/-- Nonnegativity of `commEnergy` when the flight time does not exceed the slot duration. -/
theorem commEnergy_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {u : U} {k : ℕ}
    (ht : flightTime net w u k ≤ net.τ) : 0 ≤ commEnergy net w u k :=
  mul_nonneg (hnet.pUav_pos u k).le (sub_nonneg.mpr ht)

/-- Nonnegativity of `uavEnergy` on a well-posed network when the flight time does not exceed the
slot duration `τ`. -/
theorem uavEnergy_nonneg {net : UavNetwork I U} (hnet : net.IsWellPosed)
    {w : U → ℕ → EuclideanSpace ℝ (Fin 3)} {u : U} {k : ℕ}
    (ht : flightTime net w u k ≤ net.τ) : 0 ≤ uavEnergy net w u k := by
  rw [uavEnergy_eq_sum]
  exact add_nonneg
    (add_nonneg (flyingEnergy_nonneg hnet w u k) (hoveringEnergy_nonneg hnet ht))
    (commEnergy_nonneg hnet ht)

end EnergyModel

section BenchmarkExample

/-- Non-degenerate benchmark UAV-assisted network with `2` ground IoT devices, `2` UAVs,
horizon `K = 10`, Rician factor `Ω = 3`, unit-modulus LoS phases, and `100 × 100 × 100`
flight box bounds. -/
noncomputable def sampleNetwork : UavNetwork (Fin 2) (Fin 2) where
  K := 10
  τ := 1
  q := fun i => if i = 0 then !₂[10, 20, 0] else !₂[80, 70, 0]
  qBS := !₂[50, 50, 0]
  ricianFactor := 3
  losDeviceUav := fun i u _ => if i.val = u.val then 1 else Complex.I
  losUavBs := fun u _ => if u = 0 then 1 else -1
  β₀ := 1 / 1000
  σSq := 1 / 1000000
  pDevice := fun _ _ => 1 / 10
  pUav := fun _ _ => 1
  bwDeviceUav := fun _ _ _ => 1
  bwUavBs := fun _ _ => 2
  pFly := fun _ => 100
  pHover := fun _ => 80
  speed := 15
  rBarI := 1
  rBarU := 1
  eMax := fun _ => 500
  dMin := 15
  xMin := fun _ => 0
  xMax := fun _ => 100
  yMin := fun _ => 0
  yMax := fun _ => 100
  zMin := fun _ => 10
  zMax := fun _ => 100

/-- Proof that `sampleNetwork` satisfies every condition of `UavNetwork.IsWellPosed`. -/
theorem sampleNetwork_isWellPosed : sampleNetwork.IsWellPosed where
  K_pos := by norm_num [sampleNetwork]
  τ_pos := by norm_num [sampleNetwork]
  ricianFactor_nonneg := by norm_num [sampleNetwork]
  ground_iot i := by fin_cases i <;> simp [sampleNetwork]
  losDeviceUav_unit i u k := by simp only [sampleNetwork]; split_ifs <;> simp
  losUavBs_unit u k := by simp only [sampleNetwork]; split_ifs <;> simp
  β₀_pos := by norm_num [sampleNetwork]
  σSq_pos := by norm_num [sampleNetwork]
  pDevice_pos _ _ := by norm_num [sampleNetwork]
  pUav_pos _ _ := by norm_num [sampleNetwork]
  bwDeviceUav_pos _ _ _ := by norm_num [sampleNetwork]
  bwUavBs_pos _ _ := by norm_num [sampleNetwork]
  pFly_nonneg _ := by norm_num [sampleNetwork]
  pHover_nonneg _ := by norm_num [sampleNetwork]
  speed_pos := by norm_num [sampleNetwork]
  rBarI_nonneg := by norm_num [sampleNetwork]
  rBarU_nonneg := by norm_num [sampleNetwork]
  eMax_nonneg _ := by norm_num [sampleNetwork]
  dMin_nonneg := by norm_num [sampleNetwork]
  x_bounds _ := by norm_num [sampleNetwork]
  y_bounds _ := by norm_num [sampleNetwork]
  zMin_pos _ := by norm_num [sampleNetwork]
  z_bounds _ := by norm_num [sampleNetwork]

/-- Concrete UAV trajectory within the `sampleNetwork` flight box. -/
noncomputable def sampleTrajectory : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 3) :=
  fun u k => if u = 0 then !₂[20 + (k : ℝ), 30, 25] else !₂[75, 65, 35]

/-- Along `sampleTrajectory`, every device-to-UAV distance is strictly positive. -/
theorem sampleTrajectory_deviceUavDist_pos (i u : Fin 2) (k : ℕ) :
    0 < deviceUavDist sampleNetwork sampleTrajectory i u k := by
  refine deviceUavDist_pos_of_min_altitude sampleNetwork_isWellPosed ?_
  fin_cases u <;> simp [sampleNetwork, sampleTrajectory] <;> norm_num

/-- Along `sampleTrajectory` under pure-LoS Rician fading, every device-to-UAV rate is strictly
positive. -/
theorem sampleTrajectory_deviceUavRate_pos (i u : Fin 2) (k : ℕ) :
    0 < deviceUavRate sampleNetwork sampleTrajectory
      (deviceUavChannel sampleNetwork 0 i u k) i u k := by
  refine deviceUavRate_pos sampleNetwork_isWellPosed ?_
    (sampleTrajectory_deviceUavDist_pos i u k)
  intro h0
  have hsq : ‖deviceUavChannel sampleNetwork 0 i u k‖ ^ 2 =
      sampleNetwork.ricianFactor / (sampleNetwork.ricianFactor + 1) :=
    deviceUavChannel_normSq_of_nlos_zero sampleNetwork_isWellPosed rfl i u k
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  norm_num [sampleNetwork] at hsq

/-- Along `sampleTrajectory`, the flight time in every slot is at most `τ = 1`, so `uavEnergy` is
nonnegative. -/
theorem sampleTrajectory_uavEnergy_nonneg (u : Fin 2) (k : ℕ) :
    0 ≤ uavEnergy sampleNetwork sampleTrajectory u k := by
  refine uavEnergy_nonneg sampleNetwork_isWellPosed ?_
  rw [flightTime_eq_norm]
  rcases eq_or_ne u 0 with rfl | hu
  · have hdiff : sampleTrajectory 0 k - sampleTrajectory 0 (k + 1) = !₂[-1, 0, 0] := by
      ext c
      fin_cases c <;> simp [sampleTrajectory]
    have hnorm : ‖sampleTrajectory 0 k - sampleTrajectory 0 (k + 1)‖ = 1 := by
      rw [hdiff, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    rw [hnorm]
    norm_num [sampleNetwork]
  · simp [sampleTrajectory, hu, sampleNetwork]

end BenchmarkExample

end Papers.arxiv_2209_05370
