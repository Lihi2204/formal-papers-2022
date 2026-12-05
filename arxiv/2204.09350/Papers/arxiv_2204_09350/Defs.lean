module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wireless-Powered Multiantenna UAV NOMA Network Carriers and Problem Formulation

Core mathematical structures and physical-layer definitions for a wireless-powered multiantenna
rotary-wing UAV downlink non-orthogonal multiple access (NOMA) network (`arXiv:2204.09350v1`,
Section II).

## Main declarations

* `Papers.arxiv_2204_09350.RotaryWingRotor`, `Papers.arxiv_2204_09350.propulsionPower`:
  rotary-wing UAV aerodynamic parameters and flight-speed propulsion power consumption
  $P_{\mathrm{prop}}(V)$.
* `Papers.arxiv_2204_09350.NomaNetwork`: 3D Cartesian geometry of the coverage disc, power
  beacon, $N$ paired cell-center (CC) and cell-edge (CE) ground users, $M$-element uniform linear
  array (ULA), harvest-then-transmit parameters, and placement box bounds.
* `Papers.arxiv_2204_09350.uavPos`, `Papers.arxiv_2204_09350.beaconPos`,
  `Papers.arxiv_2204_09350.distPB`, `Papers.arxiv_2204_09350.distUser`,
  `Papers.arxiv_2204_09350.pathLossPB`, `Papers.arxiv_2204_09350.pathLossUser`: 3D Euclidean
  distances and large-scale path losses.
* `Papers.arxiv_2204_09350.ulaSteeringVec`, `Papers.arxiv_2204_09350.wptChannelMatrix`,
  `Papers.arxiv_2204_09350.userChannelVec`, `Papers.arxiv_2204_09350.wptHarvestedPower`: LoS
  ULA array steering vectors in `EuclideanSpace ℂ (Fin M)`, WPT channel matrix $\mathbf{H}_{PU}$,
  user channel vectors $\mathbf{h}_{n,k}$, and harvested UAV transmit power $P_T$.
* `Papers.arxiv_2204_09350.IsZeroForcingPrecoder`,
  `Papers.arxiv_2204_09350.IsCeInterPairNullCombiner`, `Papers.arxiv_2204_09350.ccSnr`,
  `Papers.arxiv_2204_09350.ceSinr`, `Papers.arxiv_2204_09350.userRate`,
  `Papers.arxiv_2204_09350.sumThroughput`, `Papers.arxiv_2204_09350.totalEnergy`,
  `Papers.arxiv_2204_09350.energyEfficiency`: ZF precoding and CE combining orthogonality
  conditions, post-SIC SNR/SINR, Shannon rates, rotary-wing energy consumption $E_{\mathrm{sum}}$,
  and energy efficiency $\Xi_{\mathrm{EE}}$.
* `Papers.arxiv_2204_09350.tableRotaryWing`, `Papers.arxiv_2204_09350.tableNomaNetwork`:
  concrete non-degenerate instantiations from the system configuration parameters.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section II-A (`ll. 235–434`, `eq0`–`eq16`): `RotaryWingRotor`, `NomaNetwork`, `distPB`,
    `distUser`, `ulaSteeringVec`, `wptChannelMatrix`, `userChannelVec`, `wptHarvestedPower`,
    `IsZeroForcingPrecoder`, `IsCeInterPairNullCombiner`, `ccSnr`, `ceSinr`, `sumThroughput`,
    `totalEnergy`, `energyEfficiency`.
  * Section IV (`ll. 868–902`, Tables I–II): `tableRotaryWing`, `tableNomaNetwork`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

/-- Rotary-wing UAV aerodynamic and propulsion parameters: hovering blade profile power $P_0$,
hovering induced power $P_i$, rotor tip speed $U_{\mathrm{tip}}$, mean rotor-induced velocity
$v_0$, fuselage drag ratio $d_0$, rotor solidity $s$, air density $\rho$, and rotor disc area
$A$. -/
@[ext]
structure RotaryWingRotor where
  /-- Hovering blade profile power $P_0$. -/
  p0 : ℝ
  /-- Hovering induced power $P_i$. -/
  pi : ℝ
  /-- Rotor blade tip speed $U_{\mathrm{tip}}$. -/
  uTip : ℝ
  /-- Mean rotor-induced velocity in hover $v_0$. -/
  v0 : ℝ
  /-- Fuselage drag ratio $d_0$. -/
  d0 : ℝ
  /-- Rotor solidity $s$. -/
  solidity : ℝ
  /-- Air density $\rho$. -/
  airDensity : ℝ
  /-- Rotor disc area $A$. -/
  discArea : ℝ
  p0_pos : 0 < p0
  pi_pos : 0 < pi
  uTip_pos : 0 < uTip
  v0_pos : 0 < v0
  d0_pos : 0 < d0
  solidity_pos : 0 < solidity
  airDensity_pos : 0 < airDensity
  discArea_pos : 0 < discArea

/-- Rotary-wing UAV propulsion power consumption $P_{\mathrm{prop}}(V)$ as a function of
horizontal flight speed $V \ge 0$. -/
noncomputable def propulsionPower (rw : RotaryWingRotor) (V : ℝ) : ℝ :=
  rw.p0 * (1 + 3 * V ^ 2 / rw.uTip ^ 2) +
    rw.pi * Real.sqrt (Real.sqrt (1 + V ^ 4 / (4 * rw.v0 ^ 4)) - V ^ 2 / (2 * rw.v0 ^ 2)) +
    rw.d0 * rw.airDensity * rw.solidity * rw.discArea * V ^ 3 / 2

/-- Definitional equation for `Papers.arxiv_2204_09350.propulsionPower`. -/
theorem propulsionPower_def (rw : RotaryWingRotor) (V : ℝ) :
    propulsionPower rw V =
      rw.p0 * (1 + 3 * V ^ 2 / rw.uTip ^ 2) +
        rw.pi * Real.sqrt (Real.sqrt (1 + V ^ 4 / (4 * rw.v0 ^ 4)) - V ^ 2 / (2 * rw.v0 ^ 2)) +
        rw.d0 * rw.airDensity * rw.solidity * rw.discArea * V ^ 3 / 2 :=
  rfl

@[simp, grind =]
theorem propulsionPower_apply (rw : RotaryWingRotor) (V : ℝ) :
    propulsionPower rw V =
      rw.p0 * (1 + 3 * V ^ 2 / rw.uTip ^ 2) +
        rw.pi * Real.sqrt (Real.sqrt (1 + V ^ 4 / (4 * rw.v0 ^ 4)) - V ^ 2 / (2 * rw.v0 ^ 2)) +
        rw.d0 * rw.airDensity * rw.solidity * rw.discArea * V ^ 3 / 2 :=
  rfl

/-- Physical parameters and 3D geometry of a wireless-powered multiantenna UAV downlink NOMA
network with $N$ user pairs ($k = 0$ for CC user, $k = 1$ for CE user), $M$ ULA antennas,
power beacon at $(x_b, y_b, 0)$ outside the coverage disc of radius $R$, and UAV altitude $h$. -/
@[ext]
structure NomaNetwork where
  /-- Number of NOMA user pairs $N \ge 1$. -/
  numPairs : ℕ
  /-- Number of ULA antenna elements $M \ge 1$. -/
  numAntennas : ℕ
  /-- Coverage disc radius $R > 0$. -/
  radius : ℝ
  /-- Fixed hovering UAV altitude $h > 0$. -/
  altitude : ℝ
  /-- Power beacon $x$-coordinate $x_b$. -/
  beaconX : ℝ
  /-- Power beacon $y$-coordinate $y_b$. -/
  beaconY : ℝ
  /-- 3D Cartesian coordinates $(x_{n,k}, y_{n,k}, z_{n,k})$ of user $k \in \{0,1\}$ in pair $n$. -/
  userPos : Fin numPairs → Fin 2 → EuclideanSpace ℝ (Fin 3)
  /-- Total harvest-then-transmit cycle duration $T > 0$. -/
  cycleTime : ℝ
  /-- System downlink bandwidth $B > 0$. -/
  bandwidth : ℝ
  /-- Reference channel power gain $\beta_0 > 0$ at unit distance. -/
  refPathLoss : ℝ
  /-- Path-loss exponent $\beta > 0$. -/
  pathLossExp : ℝ
  /-- Carrier wavelength $\lambda > 0$. -/
  wavelength : ℝ
  /-- ULA inter-element spacing $d > 0$. -/
  antennaSpacing : ℝ
  /-- Power beacon transmit power $P > 0$. -/
  beaconPower : ℝ
  /-- RF-to-DC energy harvesting efficiency $\xi \in (0, 1]$. -/
  harvestEff : ℝ
  /-- Circuit power per antenna RF chain $P_a > 0$. -/
  rfChainPower : ℝ
  /-- Circuit power consumption per ground user $P_{\mathrm{user}} > 0$. -/
  userCircuitPower : ℝ
  /-- Rotary-wing UAV aerodynamic parameter bundle. -/
  rotaryWing : RotaryWingRotor
  /-- Minimum QoS rate threshold $R_{\min} \ge 0$. -/
  minRate : ℝ
  /-- Per-antenna transmit power budget $P_{\max} > 0$. -/
  perAntennaMaxPower : ℝ
  /-- Lower $x$-bound $x_{\min}$ of the UAV placement region. -/
  xMin : ℝ
  /-- Upper $x$-bound $x_{\max}$ of the UAV placement region. -/
  xMax : ℝ
  /-- Lower $y$-bound $y_{\min}$ of the UAV placement region. -/
  yMin : ℝ
  /-- Upper $y$-bound $y_{\max}$ of the UAV placement region. -/
  yMax : ℝ
  numPairs_pos : 0 < numPairs
  numAntennas_pos : 0 < numAntennas
  radius_pos : 0 < radius
  altitude_pos : 0 < altitude
  beacon_outside : radius ^ 2 < beaconX ^ 2 + beaconY ^ 2
  cycleTime_pos : 0 < cycleTime
  bandwidth_pos : 0 < bandwidth
  refPathLoss_pos : 0 < refPathLoss
  pathLossExp_pos : 0 < pathLossExp
  wavelength_pos : 0 < wavelength
  antennaSpacing_pos : 0 < antennaSpacing
  beaconPower_pos : 0 < beaconPower
  harvestEff_pos : 0 < harvestEff
  harvestEff_le : harvestEff ≤ 1
  rfChainPower_pos : 0 < rfChainPower
  userCircuitPower_pos : 0 < userCircuitPower
  minRate_nonneg : 0 ≤ minRate
  perAntennaMaxPower_pos : 0 < perAntennaMaxPower
  xBounds_lt : xMin < xMax
  yBounds_lt : yMin < yMax

/-- 3D Cartesian position $(x_0, y_0, h)$ of the hovering UAV in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def uavPos (net : NomaNetwork) (x₀ y₀ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₀, y₀, net.altitude]

/-- Definitional equation for `Papers.arxiv_2204_09350.uavPos`. -/
theorem uavPos_def (net : NomaNetwork) (x₀ y₀ : ℝ) :
    uavPos net x₀ y₀ = WithLp.toLp 2 ![x₀, y₀, net.altitude] :=
  rfl

@[simp, grind =]
theorem uavPos_apply (net : NomaNetwork) (x₀ y₀ : ℝ) :
    uavPos net x₀ y₀ = WithLp.toLp 2 ![x₀, y₀, net.altitude] :=
  rfl

/-- 3D Cartesian position $(x_b, y_b, 0)$ of the ground power beacon in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def beaconPos (net : NomaNetwork) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![net.beaconX, net.beaconY, 0]

/-- Definitional equation for `Papers.arxiv_2204_09350.beaconPos`. -/
theorem beaconPos_def (net : NomaNetwork) :
    beaconPos net = WithLp.toLp 2 ![net.beaconX, net.beaconY, 0] :=
  rfl

@[simp, grind =]
theorem beaconPos_apply (net : NomaNetwork) :
    beaconPos net = WithLp.toLp 2 ![net.beaconX, net.beaconY, 0] :=
  rfl

/-- 3D Euclidean distance $d_{PU} = \sqrt{(x_b - x_0)^2 + (y_b - y_0)^2 + h^2}$ between the
power beacon and the UAV. -/
noncomputable def distPB (net : NomaNetwork) (x₀ y₀ : ℝ) : ℝ :=
  ‖uavPos net x₀ y₀ - beaconPos net‖

/-- Definitional equation for `Papers.arxiv_2204_09350.distPB`. -/
theorem distPB_def (net : NomaNetwork) (x₀ y₀ : ℝ) :
    distPB net x₀ y₀ = ‖uavPos net x₀ y₀ - beaconPos net‖ :=
  rfl

@[simp, grind =]
theorem distPB_apply (net : NomaNetwork) (x₀ y₀ : ℝ) :
    distPB net x₀ y₀ = ‖uavPos net x₀ y₀ - beaconPos net‖ :=
  rfl

/-- 3D Euclidean distance $d_{n,k}$ between the UAV at $(x_0, y_0, h)$ and $\mathrm{User}_{n,k}$
at $(x_{n,k}, y_{n,k}, z_{n,k})$. -/
noncomputable def distUser (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs)
    (k : Fin 2) : ℝ :=
  ‖uavPos net x₀ y₀ - net.userPos n k‖

/-- Definitional equation for `Papers.arxiv_2204_09350.distUser`. -/
theorem distUser_def (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    distUser net x₀ y₀ n k = ‖uavPos net x₀ y₀ - net.userPos n k‖ :=
  rfl

@[simp, grind =]
theorem distUser_apply (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    distUser net x₀ y₀ n k = ‖uavPos net x₀ y₀ - net.userPos n k‖ :=
  rfl

/-- Large-scale path loss $\beta_{PU} = \beta_0 d_{PU}^{-\beta}$ between the power beacon and
the UAV. -/
noncomputable def pathLossPB (net : NomaNetwork) (x₀ y₀ : ℝ) : ℝ :=
  net.refPathLoss * (distPB net x₀ y₀) ^ (-net.pathLossExp)

/-- Definitional equation for `Papers.arxiv_2204_09350.pathLossPB`. -/
theorem pathLossPB_def (net : NomaNetwork) (x₀ y₀ : ℝ) :
    pathLossPB net x₀ y₀ = net.refPathLoss * (distPB net x₀ y₀) ^ (-net.pathLossExp) :=
  rfl

@[simp, grind =]
theorem pathLossPB_apply (net : NomaNetwork) (x₀ y₀ : ℝ) :
    pathLossPB net x₀ y₀ = net.refPathLoss * (distPB net x₀ y₀) ^ (-net.pathLossExp) :=
  rfl

/-- Large-scale path loss $\beta_{n,k} = \beta_0 d_{n,k}^{-\beta}$ between the UAV and
$\mathrm{User}_{n,k}$. -/
noncomputable def pathLossUser (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs)
    (k : Fin 2) : ℝ :=
  net.refPathLoss * (distUser net x₀ y₀ n k) ^ (-net.pathLossExp)

/-- Definitional equation for `Papers.arxiv_2204_09350.pathLossUser`. -/
theorem pathLossUser_def (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    pathLossUser net x₀ y₀ n k =
      net.refPathLoss * (distUser net x₀ y₀ n k) ^ (-net.pathLossExp) :=
  rfl

@[simp, grind =]
theorem pathLossUser_apply (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    pathLossUser net x₀ y₀ n k =
      net.refPathLoss * (distUser net x₀ y₀ n k) ^ (-net.pathLossExp) :=
  rfl

/-- Uniform linear array (ULA) steering vector $\mathbf{a}(\theta) \in \mathbb{C}^M$ with
$m$-th component $\frac{1}{\sqrt{M}} e^{j 2\pi \frac{m d}{\lambda} \cos \theta}$. -/
noncomputable def ulaSteeringVec (M : ℕ) (d lam θ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m : Fin M ↦
    ((1 / Real.sqrt M : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.cos θ : ℝ) : ℂ))

/-- Definitional equation for `Papers.arxiv_2204_09350.ulaSteeringVec`. -/
theorem ulaSteeringVec_def (M : ℕ) (d lam θ : ℝ) :
    ulaSteeringVec M d lam θ =
      WithLp.toLp 2 fun m : Fin M ↦
        ((1 / Real.sqrt M : ℝ) : ℂ) *
          Complex.exp
            (Complex.I * ((2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.cos θ : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
theorem ulaSteeringVec_apply (M : ℕ) (d lam θ : ℝ) (m : Fin M) :
    ulaSteeringVec M d lam θ m =
      ((1 / Real.sqrt M : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * ((m : ℕ) : ℝ) * d / lam * Real.cos θ : ℝ) : ℂ)) :=
  rfl

/-- Azimuth angle of departure $\theta_{PU} = \arcsin(h / d_{PU})$ from the power beacon to
the UAV. -/
noncomputable def aodPB (net : NomaNetwork) (x₀ y₀ : ℝ) : ℝ :=
  Real.arcsin (net.altitude / distPB net x₀ y₀)

/-- Definitional equation for `Papers.arxiv_2204_09350.aodPB`. -/
theorem aodPB_def (net : NomaNetwork) (x₀ y₀ : ℝ) :
    aodPB net x₀ y₀ = Real.arcsin (net.altitude / distPB net x₀ y₀) :=
  rfl

@[simp, grind =]
theorem aodPB_apply (net : NomaNetwork) (x₀ y₀ : ℝ) :
    aodPB net x₀ y₀ = Real.arcsin (net.altitude / distPB net x₀ y₀) :=
  rfl

/-- Azimuth angle of departure $\theta_{n,k} = \arcsin(h / d_{n,k})$ from the UAV to
$\mathrm{User}_{n,k}$. -/
noncomputable def aodUser (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs)
    (k : Fin 2) : ℝ :=
  Real.arcsin (net.altitude / distUser net x₀ y₀ n k)

/-- Definitional equation for `Papers.arxiv_2204_09350.aodUser`. -/
theorem aodUser_def (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    aodUser net x₀ y₀ n k = Real.arcsin (net.altitude / distUser net x₀ y₀ n k) :=
  rfl

@[simp, grind =]
theorem aodUser_apply (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    aodUser net x₀ y₀ n k = Real.arcsin (net.altitude / distUser net x₀ y₀ n k) :=
  rfl

/-- LoS WPT MIMO channel matrix
$\mathbf{H}_{PU} = \sqrt{M^2 \beta_{PU}} \mathbf{a}_T(\theta_{PU}) \mathbf{a}_R(\theta_{PU})^H$
between the $M$-antenna power beacon and the $M$-antenna UAV. -/
noncomputable def wptChannelMatrix (net : NomaNetwork) (x₀ y₀ : ℝ) :
    Matrix (Fin net.numAntennas) (Fin net.numAntennas) ℂ :=
  let a := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀)
  ((Real.sqrt ((net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀) : ℝ) : ℂ) •
    Matrix.vecMulVec (fun m ↦ a m) (fun m ↦ star (a m))

/-- Definitional equation for `Papers.arxiv_2204_09350.wptChannelMatrix`. -/
theorem wptChannelMatrix_def (net : NomaNetwork) (x₀ y₀ : ℝ) :
    wptChannelMatrix net x₀ y₀ =
      let a := ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀)
      ((Real.sqrt ((net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀) : ℝ) : ℂ) •
        Matrix.vecMulVec (fun m ↦ a m) (fun m ↦ star (a m)) :=
  rfl

@[simp, grind =]
theorem wptChannelMatrix_apply (net : NomaNetwork) (x₀ y₀ : ℝ) (i j : Fin net.numAntennas) :
    wptChannelMatrix net x₀ y₀ i j =
      ((Real.sqrt ((net.numAntennas : ℝ) ^ 2 * pathLossPB net x₀ y₀) : ℝ) : ℂ) *
        (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodPB net x₀ y₀) i *
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodPB net x₀ y₀) j)) :=
  rfl

/-- LoS downlink channel vector $\mathbf{h}_{n,k} = \sqrt{M \beta_{n,k}} \mathbf{a}(\theta_{n,k})$
between the UAV and $\mathrm{User}_{n,k}$. -/
noncomputable def userChannelVec (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs)
    (k : Fin 2) : EuclideanSpace ℂ (Fin net.numAntennas) :=
  ((Real.sqrt ((net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k) : ℝ) : ℂ) •
    ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodUser net x₀ y₀ n k)

/-- Definitional equation for `Papers.arxiv_2204_09350.userChannelVec`. -/
theorem userChannelVec_def (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs) (k : Fin 2) :
    userChannelVec net x₀ y₀ n k =
      ((Real.sqrt ((net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k) : ℝ) : ℂ) •
        ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength (aodUser net x₀ y₀ n k) :=
  rfl

@[simp, grind =]
theorem userChannelVec_apply (net : NomaNetwork) (x₀ y₀ : ℝ) (n : Fin net.numPairs)
    (k : Fin 2) (m : Fin net.numAntennas) :
    userChannelVec net x₀ y₀ n k m =
      ((Real.sqrt ((net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k) : ℝ) : ℂ) *
        ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x₀ y₀ n k) m :=
  rfl

/-- Harvested UAV transmit power $P_T = \frac{\tau \|\mathbf{H}_{PU} \mathbf{W}_{PU}\|_2^2 P \xi}
{T - \tau}$ during the $(T - \tau)$ information-transmission phase. -/
noncomputable def wptHarvestedPower (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) : ℝ :=
  let rxVec : EuclideanSpace ℂ (Fin net.numAntennas) :=
    WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp)
  τ * ‖rxVec‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ)

/-- Definitional equation for `Papers.arxiv_2204_09350.wptHarvestedPower`. -/
theorem wptHarvestedPower_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    wptHarvestedPower net x₀ y₀ τ wPU =
      let rxVec : EuclideanSpace ℂ (Fin net.numAntennas) :=
        WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp)
      τ * ‖rxVec‖ ^ 2 * net.beaconPower * net.harvestEff / (net.cycleTime - τ) :=
  rfl

@[simp, grind =]
theorem wptHarvestedPower_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    wptHarvestedPower net x₀ y₀ τ wPU =
      τ * ‖(WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp) :
          EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 *
        net.beaconPower * net.harvestEff / (net.cycleTime - τ) :=
  rfl

/-- Zero-forcing (ZF) precoding condition canceling inter-pair interference among all CC users:
$\langle \mathbf{g}_{m,1}, \mathbf{q}_n \rangle = 0$ for all $m \neq n$, where
$\mathbf{g}_{m,1} = w_{m,1} \mathbf{h}_{m,1}$. -/
def IsZeroForcingPrecoder (net : NomaNetwork) (x₀ y₀ : ℝ) (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) : Prop :=
  ∀ m n : Fin net.numPairs, m ≠ n →
    inner ℂ (wCC m • userChannelVec net x₀ y₀ m 0) (q n) = 0

/-- Definitional equation for `Papers.arxiv_2204_09350.IsZeroForcingPrecoder`. -/
theorem isZeroForcingPrecoder_def (net : NomaNetwork) (x₀ y₀ : ℝ) (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) :
    IsZeroForcingPrecoder net x₀ y₀ wCC q =
      (∀ m n : Fin net.numPairs, m ≠ n →
        inner ℂ (wCC m • userChannelVec net x₀ y₀ m 0) (q n) = 0) :=
  rfl

@[simp, grind =]
theorem isZeroForcingPrecoder_iff (net : NomaNetwork) (x₀ y₀ : ℝ) (wCC : Fin net.numPairs → ℂ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) :
    IsZeroForcingPrecoder net x₀ y₀ wCC q ↔
      ∀ m n : Fin net.numPairs, m ≠ n →
        inner ℂ (wCC m • userChannelVec net x₀ y₀ m 0) (q n) = 0 :=
  Iff.rfl

/-- Receive combining null-space condition canceling inter-pair interference at CE user $n$:
$\langle \mathbf{v}_{n,2}, \mathbf{g}_{m,2} \rangle = 0$ for all $m \neq n$, where
$\mathbf{g}_{m,2} = \langle \mathbf{h}_{m,2}, \mathbf{q}_m \rangle \mathbf{h}_{m,2}$. -/
def IsCeInterPairNullCombiner (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) : Prop :=
  ∀ n m : Fin net.numPairs, n ≠ m →
    inner ℂ (vCE n)
      (inner ℂ (userChannelVec net x₀ y₀ m 1) (q m) • userChannelVec net x₀ y₀ m 1) = 0

/-- Definitional equation for `Papers.arxiv_2204_09350.IsCeInterPairNullCombiner`. -/
theorem isCeInterPairNullCombiner_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) :
    IsCeInterPairNullCombiner net x₀ y₀ q vCE =
      (∀ n m : Fin net.numPairs, n ≠ m →
        inner ℂ (vCE n)
          (inner ℂ (userChannelVec net x₀ y₀ m 1) (q m) • userChannelVec net x₀ y₀ m 1) = 0) :=
  rfl

@[simp, grind =]
theorem isCeInterPairNullCombiner_iff (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q vCE : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas)) :
    IsCeInterPairNullCombiner net x₀ y₀ q vCE ↔
      ∀ n m : Fin net.numPairs, n ≠ m →
        inner ℂ (vCE n)
          (inner ℂ (userChannelVec net x₀ y₀ m 1) (q m) • userChannelVec net x₀ y₀ m 1) = 0 :=
  Iff.rfl

/-- Post-SIC receive SNR $\gamma_{n,1}^{\mathrm{CC}} = \alpha_{n,1} p_n
|\langle \mathbf{h}_{n,1}, \mathbf{q}_n \rangle|^2$ of the CC user in pair $n$. -/
noncomputable def ccSnr (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) (n : Fin net.numPairs) : ℝ :=
  α n 0 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 0) (q n)‖ ^ 2

/-- Definitional equation for `Papers.arxiv_2204_09350.ccSnr`. -/
theorem ccSnr_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) (n : Fin net.numPairs) :
    ccSnr net x₀ y₀ q p α n =
      α n 0 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 0) (q n)‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem ccSnr_apply (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) (n : Fin net.numPairs) :
    ccSnr net x₀ y₀ q p α n =
      α n 0 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 0) (q n)‖ ^ 2 :=
  rfl

/-- Receive SINR
$\gamma_{n,2}^{\mathrm{CE}} = \frac{\alpha_{n,2} p_n
|\langle \mathbf{h}_{n,2}, \mathbf{q}_n \rangle|^2}{1 + \alpha_{n,1} p_n
|\langle \mathbf{h}_{n,2}, \mathbf{q}_n \rangle|^2}$
of the CE user in pair $n$. -/
noncomputable def ceSinr (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) (n : Fin net.numPairs) : ℝ :=
  (α n 1 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 1) (q n)‖ ^ 2) /
    (1 + α n 0 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 1) (q n)‖ ^ 2)

/-- Definitional equation for `Papers.arxiv_2204_09350.ceSinr`. -/
theorem ceSinr_def (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) (n : Fin net.numPairs) :
    ceSinr net x₀ y₀ q p α n =
      (α n 1 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 1) (q n)‖ ^ 2) /
        (1 + α n 0 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 1) (q n)‖ ^ 2) :=
  rfl

@[simp, grind =]
theorem ceSinr_apply (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) (n : Fin net.numPairs) :
    ceSinr net x₀ y₀ q p α n =
      (α n 1 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 1) (q n)‖ ^ 2) /
        (1 + α n 0 * p n * ‖inner ℂ (userChannelVec net x₀ y₀ n 1) (q n)‖ ^ 2) :=
  rfl

/-- Shannon data rate $R = B \log_2(1 + \gamma)$ for bandwidth $B$ and SNR/SINR $\gamma$. -/
noncomputable def userRate (B γ : ℝ) : ℝ :=
  B * Real.logb 2 (1 + γ)

/-- Definitional equation for `Papers.arxiv_2204_09350.userRate`. -/
theorem userRate_def (B γ : ℝ) :
    userRate B γ = B * Real.logb 2 (1 + γ) :=
  rfl

@[simp, grind =]
theorem userRate_apply (B γ : ℝ) :
    userRate B γ = B * Real.logb 2 (1 + γ) :=
  rfl

/-- System sum throughput
$R_{\mathrm{sum}} = (T - \tau) \sum_{n=1}^N (R_{n,1}^{\mathrm{CC}} + R_{n,2}^{\mathrm{CE}})$
over the $(T - \tau)$ downlink NOMA phase. -/
noncomputable def sumThroughput (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) : ℝ :=
  (net.cycleTime - τ) * ∑ n : Fin net.numPairs,
    (userRate net.bandwidth (ccSnr net x₀ y₀ q p α n) +
      userRate net.bandwidth (ceSinr net x₀ y₀ q p α n))

/-- Definitional equation for `Papers.arxiv_2204_09350.sumThroughput`. -/
theorem sumThroughput_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    sumThroughput net x₀ y₀ τ q p α =
      (net.cycleTime - τ) * ∑ n : Fin net.numPairs,
        (userRate net.bandwidth (ccSnr net x₀ y₀ q p α n) +
          userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) :=
  rfl

@[simp, grind =]
theorem sumThroughput_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    sumThroughput net x₀ y₀ τ q p α =
      (net.cycleTime - τ) * ∑ n : Fin net.numPairs,
        (userRate net.bandwidth (ccSnr net x₀ y₀ q p α n) +
          userRate net.bandwidth (ceSinr net x₀ y₀ q p α n)) :=
  rfl

/-- Hovering UAV power $P_{\mathrm{uav}} = P_T + M P_a + P_{\mathrm{prop}}(0)$. -/
noncomputable def uavHoverPower (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) : ℝ :=
  wptHarvestedPower net x₀ y₀ τ wPU + (net.numAntennas : ℝ) * net.rfChainPower +
    propulsionPower net.rotaryWing 0

/-- Definitional equation for `Papers.arxiv_2204_09350.uavHoverPower`. -/
theorem uavHoverPower_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    uavHoverPower net x₀ y₀ τ wPU =
      wptHarvestedPower net x₀ y₀ τ wPU + (net.numAntennas : ℝ) * net.rfChainPower +
        propulsionPower net.rotaryWing 0 :=
  rfl

@[simp, grind =]
theorem uavHoverPower_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    uavHoverPower net x₀ y₀ τ wPU =
      wptHarvestedPower net x₀ y₀ τ wPU + (net.numAntennas : ℝ) * net.rfChainPower +
        propulsionPower net.rotaryWing 0 :=
  rfl

/-- Total system energy consumption
$E_{\mathrm{sum}} = M P_a \tau + P_{\mathrm{uav}} T + 2 N P_{\mathrm{user}} T$
across the power beacon, hovering UAV, and $2N$ ground users. -/
noncomputable def totalEnergy (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) : ℝ :=
  (net.numAntennas : ℝ) * net.rfChainPower * τ +
    uavHoverPower net x₀ y₀ τ wPU * net.cycleTime +
    2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime

/-- Definitional equation for `Papers.arxiv_2204_09350.totalEnergy`. -/
theorem totalEnergy_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    totalEnergy net x₀ y₀ τ wPU =
      (net.numAntennas : ℝ) * net.rfChainPower * τ +
        uavHoverPower net x₀ y₀ τ wPU * net.cycleTime +
        2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime :=
  rfl

@[simp, grind =]
theorem totalEnergy_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    totalEnergy net x₀ y₀ τ wPU =
      (net.numAntennas : ℝ) * net.rfChainPower * τ +
        uavHoverPower net x₀ y₀ τ wPU * net.cycleTime +
        2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime :=
  rfl

/-- System energy efficiency $\Xi_{\mathrm{EE}} = R_{\mathrm{sum}} / E_{\mathrm{sum}}$. -/
noncomputable def energyEfficiency (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) : ℝ :=
  sumThroughput net x₀ y₀ τ q p α / totalEnergy net x₀ y₀ τ wPU

/-- Definitional equation for `Papers.arxiv_2204_09350.energyEfficiency`. -/
theorem energyEfficiency_def (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    energyEfficiency net x₀ y₀ τ wPU q p α =
      sumThroughput net x₀ y₀ τ q p α / totalEnergy net x₀ y₀ τ wPU :=
  rfl

@[simp, grind =]
theorem energyEfficiency_apply (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ) :
    energyEfficiency net x₀ y₀ τ wPU q p α =
      sumThroughput net x₀ y₀ τ q p α / totalEnergy net x₀ y₀ τ wPU :=
  rfl

/-- Concrete rotary-wing UAV configuration from Table I of `arXiv:2204.09350v1`. -/
noncomputable def tableRotaryWing : RotaryWingRotor where
  p0 := 1 / 10
  pi := 1 / 5
  uTip := 200
  v0 := 36 / 5
  d0 := 3 / 10
  solidity := 1 / 20
  airDensity := 49 / 40
  discArea := 79 / 100
  p0_pos := by norm_num
  pi_pos := by norm_num
  uTip_pos := by norm_num
  v0_pos := by norm_num
  d0_pos := by norm_num
  solidity_pos := by norm_num
  airDensity_pos := by norm_num
  discArea_pos := by norm_num

scoped instance instNonemptyRotaryWingRotor : Nonempty RotaryWingRotor := ⟨tableRotaryWing⟩

@[simp] theorem tableRotaryWing_p0 : tableRotaryWing.p0 = 1 / 10 := rfl
@[simp] theorem tableRotaryWing_pi : tableRotaryWing.pi = 1 / 5 := rfl
@[simp] theorem tableRotaryWing_uTip : tableRotaryWing.uTip = 200 := rfl
@[simp] theorem tableRotaryWing_v0 : tableRotaryWing.v0 = 36 / 5 := rfl
@[simp] theorem tableRotaryWing_d0 : tableRotaryWing.d0 = 3 / 10 := rfl
@[simp] theorem tableRotaryWing_solidity : tableRotaryWing.solidity = 1 / 20 := rfl
@[simp] theorem tableRotaryWing_airDensity : tableRotaryWing.airDensity = 49 / 40 := rfl
@[simp] theorem tableRotaryWing_discArea : tableRotaryWing.discArea = 79 / 100 := rfl

/-- Concrete 10-pair, 16-antenna UAV NOMA network configuration matching Table I–II of
`arXiv:2204.09350v1`, with ground users radially ordered inside the $50\,\mathrm{m}$ coverage
disc and the power beacon at $(-60, 0, 0)$ outside the disc. -/
noncomputable def tableNomaNetwork : NomaNetwork where
  numPairs := 10
  numAntennas := 16
  radius := 50
  altitude := 20
  beaconX := -60
  beaconY := 0
  userPos := fun n k ↦
    let r : ℝ := if k = 0 then (2 : ℝ) * ((n : ℕ) : ℝ) + 2 else (2 : ℝ) * ((n : ℕ) : ℝ) + 25
    WithLp.toLp 2 ![r, 0, 0]
  cycleTime := 1
  bandwidth := 1
  refPathLoss := 9 / 5
  pathLossExp := 21 / 20
  wavelength := 1 / 8
  antennaSpacing := 1 / 16
  beaconPower := 40
  harvestEff := 4 / 5
  rfChainPower := 1 / 10
  userCircuitPower := 1 / 20
  rotaryWing := tableRotaryWing
  minRate := 1 / 10
  perAntennaMaxPower := 50
  xMin := -50
  xMax := 50
  yMin := -50
  yMax := 50
  numPairs_pos := by decide
  numAntennas_pos := by decide
  radius_pos := by norm_num
  altitude_pos := by norm_num
  beacon_outside := by norm_num
  cycleTime_pos := by norm_num
  bandwidth_pos := by norm_num
  refPathLoss_pos := by norm_num
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  antennaSpacing_pos := by norm_num
  beaconPower_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le := by norm_num
  rfChainPower_pos := by norm_num
  userCircuitPower_pos := by norm_num
  minRate_nonneg := by norm_num
  perAntennaMaxPower_pos := by norm_num
  xBounds_lt := by norm_num
  yBounds_lt := by norm_num

scoped instance instNonemptyNomaNetwork : Nonempty NomaNetwork := ⟨tableNomaNetwork⟩

theorem tableNomaNetwork_numPairs : tableNomaNetwork.numPairs = 10 := rfl
theorem tableNomaNetwork_numAntennas : tableNomaNetwork.numAntennas = 16 := rfl
@[simp] theorem tableNomaNetwork_radius : tableNomaNetwork.radius = 50 := rfl
@[simp] theorem tableNomaNetwork_altitude : tableNomaNetwork.altitude = 20 := rfl
@[simp] theorem tableNomaNetwork_beaconX : tableNomaNetwork.beaconX = -60 := rfl
@[simp] theorem tableNomaNetwork_beaconY : tableNomaNetwork.beaconY = 0 := rfl
@[simp]
theorem tableNomaNetwork_userPos (n : Fin tableNomaNetwork.numPairs) (k : Fin 2) :
    tableNomaNetwork.userPos n k =
      WithLp.toLp 2 ![if k = 0 then (2 : ℝ) * ((n : ℕ) : ℝ) + 2 else (2 : ℝ) * ((n : ℕ) : ℝ) + 25,
        0, 0] :=
  rfl
@[simp] theorem tableNomaNetwork_cycleTime : tableNomaNetwork.cycleTime = 1 := rfl
@[simp] theorem tableNomaNetwork_bandwidth : tableNomaNetwork.bandwidth = 1 := rfl
@[simp] theorem tableNomaNetwork_refPathLoss : tableNomaNetwork.refPathLoss = 9 / 5 := rfl
@[simp] theorem tableNomaNetwork_pathLossExp : tableNomaNetwork.pathLossExp = 21 / 20 := rfl
@[simp] theorem tableNomaNetwork_wavelength : tableNomaNetwork.wavelength = 1 / 8 := rfl
@[simp] theorem tableNomaNetwork_antennaSpacing : tableNomaNetwork.antennaSpacing = 1 / 16 := rfl
@[simp] theorem tableNomaNetwork_beaconPower : tableNomaNetwork.beaconPower = 40 := rfl
@[simp] theorem tableNomaNetwork_harvestEff : tableNomaNetwork.harvestEff = 4 / 5 := rfl
@[simp] theorem tableNomaNetwork_rfChainPower : tableNomaNetwork.rfChainPower = 1 / 10 := rfl
@[simp]
theorem tableNomaNetwork_userCircuitPower : tableNomaNetwork.userCircuitPower = 1 / 20 := rfl
@[simp]
theorem tableNomaNetwork_rotaryWing : tableNomaNetwork.rotaryWing = tableRotaryWing := rfl
@[simp] theorem tableNomaNetwork_minRate : tableNomaNetwork.minRate = 1 / 10 := rfl
@[simp]
theorem tableNomaNetwork_perAntennaMaxPower : tableNomaNetwork.perAntennaMaxPower = 50 := rfl
@[simp] theorem tableNomaNetwork_xMin : tableNomaNetwork.xMin = -50 := rfl
@[simp] theorem tableNomaNetwork_xMax : tableNomaNetwork.xMax = 50 := rfl
@[simp] theorem tableNomaNetwork_yMin : tableNomaNetwork.yMin = -50 := rfl
@[simp] theorem tableNomaNetwork_yMax : tableNomaNetwork.yMax = 50 := rfl

end Papers.arxiv_2204_09350

end
