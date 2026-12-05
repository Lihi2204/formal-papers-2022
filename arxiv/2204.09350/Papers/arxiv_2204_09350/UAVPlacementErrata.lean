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

public import Papers.arxiv_2204_09350.UAVPlacement

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
# Section III-C Errata Counterexamples for Subproblem P5, KKT Sign, and `eqn_long1`

Concrete $\mathbf{P1}$-feasible counterexamples (with $\tau = 1/2 > 0$ and all constraints
`C1`–`C8` satisfied) documenting three mathematical errors in Section III-C of `arXiv:2204.09350v1`:
1. Subproblem $\mathbf{P5}$ (`equP5`) is not concave on $[x_{\min}, x_{\max}] \times
   [y_{\min}, y_{\max}]$ (`exists_not_concaveOn_p5`).
2. The printed maximization Lagrangian `uavLagrangianPrinted` reverses the inequality-multiplier
   sign, forcing $\gamma_1 < 0$ at a left-boundary global maximizer
   (`exists_printed_kkt_negative_multiplier`).
3. The printed derivative formula `uavLagrangianDerivPrintedX` (`eqn_long1`) disagrees with the
   exact horizontal derivative of `uavLagrangianPrinted` (`exists_eqn_long1_ne_deriv`).

## Main declarations

* `Papers.arxiv_2204_09350.exists_not_concaveOn_p5`
* `Papers.arxiv_2204_09350.exists_printed_kkt_negative_multiplier`
* `Papers.arxiv_2204_09350.exists_eqn_long1_ne_deriv`

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-C (`ll. 725, 734`): `exists_not_concaveOn_p5`.
  * Section III-C (`ll. 738–753`): `exists_printed_kkt_negative_multiplier`.
  * Section III-C (`ll. 757–787`, `eqn_long1`): `exists_eqn_long1_ne_deriv`.

## Formalization Notes

* **Section III-C (`ll. 725, 734`)**: $\mathbf{P5}$ is claimed to be convex, whereas
  $\Xi_{\mathrm{EE}}(x_0, y_0)$ violates midpoint concavity along $x_0$ on a concrete
  $\mathbf{P1}$-feasible 1-pair network (`exists_not_concaveOn_p5`).
* **Section III-C (`ll. 738–753`)**: the printed maximization Lagrangian adds
  $\gamma_1(x_{\min} - x_0) + \gamma_2(x_0 - x_{\max}) + \gamma_3(y_{\min} - y_0) +
  \gamma_4(y_0 - y_{\max})$, forcing $\gamma_1 < 0$ at an active left-boundary global maximizer
  (`exists_printed_kkt_negative_multiplier`).
* **Section III-C (`ll. 757–787`, `eqn_long1`)**: the printed derivative adds a spurious
  $\tau P$ term in $\mathcal{R}_3$, inserts a spurious $\beta$ factor in $\mathcal{Q}_1$ and
  $\mathcal{Q}_2$ propagating into $\mathcal{R}_2, \mathcal{R}_4, \mathcal{R}_6$, drops
  $\sum_{n=1}^N$, and omits steering-vector angular derivatives (`exists_eqn_long1_ne_deriv`).
-/

public section

namespace Papers.arxiv_2204_09350

section SectionIIICCounterexamples

private lemma logb_two_ge_tenth_of_ge {x : ℝ} (hx : (718 : ℝ) / 10000 ≤ x) :
    (1 : ℝ) / 10 ≤ Real.logb 2 (1 + x) := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_rpow zero_lt_two]
  refine Real.log_le_log (by positivity) ?_
  have h2_10 : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (5359 / 5000 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 5359 / 5000 :=
    le_of_pow_le_pow_left₀ (by decide) (by norm_num) h2_10
  linarith

private lemma logb_two_ge_twentieth_of_ge {x : ℝ} (hx : (1 : ℝ) / 23 ≤ x) :
    (1 : ℝ) / 20 ≤ Real.logb 2 (1 + x) := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_rpow zero_lt_two]
  refine Real.log_le_log (by positivity) ?_
  have h2_20 : ((2 : ℝ) ^ ((1 : ℝ) / 20)) ^ (20 : ℕ) ≤ (24 / 23 : ℝ) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have h2_le : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 24 / 23 :=
    le_of_pow_le_pow_left₀ (by decide) (by norm_num) h2_20
  linarith

private noncomputable def uavCounterexampleNet
    (beaconP refPL minR xMinVal xMaxVal yMinVal yMaxVal : ℝ)
    (hbp : 0 < beaconP) (hrpl : 0 < refPL) (hmr : 0 ≤ minR)
    (hxMin : xMinVal < xMaxVal) (hyMin : yMinVal < yMaxVal) :
    NomaNetwork where
  numPairs := 1
  numAntennas := 1
  radius := 3 / 2
  altitude := 1
  beaconX := 2
  beaconY := 0
  userPos := fun _ k ↦ if k = 0 then WithLp.toLp 2 ![0, 0, 0] else WithLp.toLp 2 ![-1, 0, 0]
  cycleTime := 1
  bandwidth := 1
  refPathLoss := refPL
  pathLossExp := 2
  wavelength := 1
  antennaSpacing := 1 / 2
  beaconPower := beaconP
  harvestEff := 1
  rfChainPower := 1
  userCircuitPower := 1
  rotaryWing :=
    { p0 := 1, pi := 1, uTip := 1, v0 := 1, d0 := 1, solidity := 1, airDensity := 1,
      discArea := 1, p0_pos := by norm_num, pi_pos := by norm_num, uTip_pos := by norm_num,
      v0_pos := by norm_num, d0_pos := by norm_num, solidity_pos := by norm_num,
      airDensity_pos := by norm_num, discArea_pos := by norm_num }
  minRate := minR
  perAntennaMaxPower := 10
  xMin := xMinVal
  xMax := xMaxVal
  yMin := yMinVal
  yMax := yMaxVal
  numPairs_pos := by decide
  numAntennas_pos := by decide
  radius_pos := by norm_num
  altitude_pos := by norm_num
  beacon_outside := by norm_num
  cycleTime_pos := by norm_num
  bandwidth_pos := by norm_num
  refPathLoss_pos := hrpl
  pathLossExp_pos := by norm_num
  wavelength_pos := by norm_num
  antennaSpacing_pos := by norm_num
  beaconPower_pos := hbp
  harvestEff_pos := by norm_num
  harvestEff_le := by norm_num
  rfChainPower_pos := by norm_num
  userCircuitPower_pos := by norm_num
  minRate_nonneg := hmr
  perAntennaMaxPower_pos := by norm_num
  xBounds_lt := hxMin
  yBounds_lt := hyMin

private noncomputable def uavCounterexampleWPU
    (beaconP refPL minR xMinVal xMaxVal yMinVal yMaxVal : ℝ)
    (hbp : 0 < beaconP) (hrpl : 0 < refPL) (hmr : 0 ≤ minR)
    (hxMin : xMinVal < xMaxVal) (hyMin : yMinVal < yMaxVal) :
    EuclideanSpace ℂ (Fin (uavCounterexampleNet beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin).numAntennas) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℂ)

private noncomputable def uavCounterexampleQ
    (beaconP refPL minR xMinVal xMaxVal yMinVal yMaxVal : ℝ)
    (hbp : 0 < beaconP) (hrpl : 0 < refPL) (hmr : 0 ≤ minR)
    (hxMin : xMinVal < xMaxVal) (hyMin : yMinVal < yMaxVal) :
    Fin (uavCounterexampleNet beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin).numPairs →
      EuclideanSpace ℂ (Fin (uavCounterexampleNet beaconP refPL minR
        xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin).numAntennas) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)

private noncomputable def uavCounterexampleAlpha
    (beaconP refPL minR xMinVal xMaxVal yMinVal yMaxVal : ℝ)
    (hbp : 0 < beaconP) (hrpl : 0 < refPL) (hmr : 0 ≤ minR)
    (hxMin : xMinVal < xMaxVal) (hyMin : yMinVal < yMaxVal) :
    Fin (uavCounterexampleNet beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin).numPairs → Fin 2 → ℝ :=
  fun _ _ ↦ 1 / 2

private lemma uavCounterexample_standing
    (beaconP refPL minR xMinVal xMaxVal yMinVal yMaxVal : ℝ)
    (hbp : 0 < beaconP) (hrpl : 0 < refPL) (hmr : 0 ≤ minR)
    (hxMin : xMinVal < xMaxVal) (hyMin : yMinVal < yMaxVal) :
    let net := uavCounterexampleNet beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    let wPU := uavCounterexampleWPU beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    let q := uavCounterexampleQ beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    (∀ m k, net.userPos m k 2 = 0) ∧
      (∀ m k, ‖net.userPos m k‖ < net.radius) ∧
      ‖wPU‖ = 1 ∧ (∀ m, ‖q m‖ = 1) := by
  intro net wPU q
  have hM_nat : net.numAntennas = 1 := rfl
  have hi_eq : ∀ i : Fin net.numAntennas, i = ⟨0, net.numAntennas_pos⟩ :=
    fun i ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ i.isLt))
  have hwPU : ‖wPU‖ = 1 := by
    have hsq : ‖wPU‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, net.numAntennas_pos⟩
        (fun i _ hi ↦ absurd (hi_eq i) hi) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [wPU, uavCounterexampleWPU]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hq : ∀ m : Fin net.numPairs, ‖q m‖ = 1 := by
    intro m
    have hsq : ‖q m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, net.numAntennas_pos⟩
        (fun i _ hi ↦ absurd (hi_eq i) hi) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [q, uavCounterexampleQ]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
  refine ⟨fun m k ↦ by fin_cases k <;> rfl, fun m k ↦ ?_, hwPU, hq⟩
  have hrad : net.radius = 3 / 2 := rfl
  rw [hrad]
  fin_cases k
  · change ‖net.userPos m 0‖ < 3 / 2
    have hnorm0 : ‖net.userPos m 0‖ = 0 := by
      have hsq : ‖net.userPos m 0‖ ^ 2 = 0 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [net, uavCounterexampleNet]
      exact sq_eq_zero_iff.mp hsq
    rw [hnorm0]; norm_num
  · change ‖net.userPos m 1‖ < 3 / 2
    have hnorm1 : ‖net.userPos m 1‖ = 1 := by
      have hsq : ‖net.userPos m 1‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [net, uavCounterexampleNet]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
    rw [hnorm1]; norm_num

private lemma uavCounterexample_props
    (beaconP refPL minR xMinVal xMaxVal yMinVal yMaxVal : ℝ)
    (hbp : 0 < beaconP) (hrpl : 0 < refPL) (hmr : 0 ≤ minR)
    (hxMin : xMinVal < xMaxVal) (hyMin : yMinVal < yMaxVal)
    (pVal x y : ℝ) (hp0 : 0 ≤ pVal) :
    let net := uavCounterexampleNet beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    let wPU := uavCounterexampleWPU beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    let q := uavCounterexampleQ beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    let p : Fin net.numPairs → ℝ := fun _ ↦ pVal
    let α := uavCounterexampleAlpha beaconP refPL minR
      xMinVal xMaxVal yMinVal yMaxVal hbp hrpl hmr hxMin hyMin
    let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
    let g₀ : ℝ := refPL / (x ^ 2 + y ^ 2 + 1)
    let g₁ : ℝ := refPL / ((x + 1) ^ 2 + y ^ 2 + 1)
    let wpt : ℝ := beaconP * refPL / ((x - 2) ^ 2 + y ^ 2 + 1)
    wptHarvestedPower net x y (1 / 2) wPU = wpt ∧
      totalEnergy net x y (1 / 2) wPU = 11 / 2 + wpt ∧
      beamformedGain net x y q n0 0 = g₀ ∧
      beamformedGain net x y q n0 1 = g₁ ∧
      energyEfficiency net x y (1 / 2) wPU q p α =
        (Real.log (1 + pVal * g₀ / 2) +
          Real.log ((1 + pVal * g₁) / (1 + pVal * g₁ / 2))) /
          (2 * Real.log 2 * (11 / 2 + wpt)) := by
  intro net wPU q p α n0 g₀ g₁ wpt
  have hN_nat : net.numPairs = 1 := rfl
  have hM_nat : net.numAntennas = 1 := rfl
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  have hi_eq : ∀ m : Fin net.numAntennas, m = i0 :=
    fun m ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ m.isLt))
  have hM : (net.numAntennas : ℝ) = 1 := by simp [hM_nat]
  have hN : (net.numPairs : ℝ) = 1 := by simp [hN_nat]
  have ha_one : ∀ θ (m : Fin net.numAntennas),
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength θ m = 1 := by
    intro θ m
    have hm0 : (m : ℕ) = 0 := by rw [hi_eq m]
    have hM_sqrt : Real.sqrt (net.numAntennas : ℝ) = 1 := by rw [hM, Real.sqrt_one]
    rw [ulaSteeringVec_apply, hM_sqrt, hm0]
    simp only [div_one, Nat.cast_zero, mul_zero, zero_mul, zero_div,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have hwpt : wptHarvestedPower net x y (1 / 2) wPU = wpt := by
    rw [wptHarvestedPower_eq_product]
    have hsum : (∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net x y) j) * wPU j) = 1 := by
      refine Finset.sum_eq_single i0 (fun j _ hj ↦ absurd (hi_eq j) hj)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one]; simp [wPU, uavCounterexampleWPU, i0]
    have hsq : distPB net x y ^ 2 = (x - 2) ^ 2 + y ^ 2 + 1 := by
      rw [distPB_sq_eq]; change (x - 2) ^ 2 + (y - 0) ^ 2 + 1 ^ 2 = _; ring
    have hpl : pathLossPB net x y = refPL / ((x - 2) ^ 2 + y ^ 2 + 1) := by
      rw [pathLossPB_apply]
      have hexp : net.pathLossExp = 2 := rfl
      have href : net.refPathLoss = refPL := rfl
      rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (distPB_pos net x y).le, Real.rpow_natCast, hsq, div_eq_mul_inv]
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = beaconP := rfl
    have hxi : net.harvestEff = 1 := rfl
    rw [hsum, norm_one, one_pow, mul_one, hM, hpl, hT, hP, hxi]
    dsimp [wpt]; ring
  have hE : totalEnergy net x y (1 / 2) wPU = 11 / 2 + wpt := by
    rw [totalEnergy_apply, uavHoverPower_apply, propulsionPower_zero, hwpt]
    have hT : net.cycleTime = 1 := rfl
    have hpa : net.rfChainPower = 1 := rfl
    have hpu : net.userCircuitPower = 1 := rfl
    have hp0_rw : net.rotaryWing.p0 = 1 := rfl
    have hpi_rw : net.rotaryWing.pi = 1 := rfl
    rw [hM, hN, hT, hpa, hpu, hp0_rw, hpi_rw]
    ring
  have hg₀_eq : beamformedGain net x y q n0 0 = g₀ := by
    rw [beamformedGain_eq_product]
    have hsum : (∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x y n0 0) m) * q n0 m) = 1 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one]; simp [q, uavCounterexampleQ, i0]
    have hd_pos : 0 < distUser net x y n0 0 :=
      distUser_pos net x y n0 0 (by change (0 : ℝ) < 1; norm_num)
    have hpl : pathLossUser net x y n0 0 = g₀ := by
      rw [pathLossUser_apply]
      have hexp : net.pathLossExp = 2 := rfl
      have href : net.refPathLoss = refPL := rfl
      have hsq : distUser net x y n0 0 ^ 2 = x ^ 2 + y ^ 2 + 1 := by
        rw [distUser_sq_eq]; change (x - 0) ^ 2 + (y - 0) ^ 2 + (1 - 0) ^ 2 = _; ring
      rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hd_pos.le, Real.rpow_natCast, hsq, ← div_eq_mul_inv]
    rw [hsum, norm_one, one_pow, mul_one, hM, one_mul, hpl]
  have hg₁_eq : beamformedGain net x y q n0 1 = g₁ := by
    rw [beamformedGain_eq_product]
    have hsum : (∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net x y n0 1) m) * q n0 m) = 1 := by
      refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
        (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
      rw [ha_one]; simp [q, uavCounterexampleQ, i0]
    have hd_pos : 0 < distUser net x y n0 1 :=
      distUser_pos net x y n0 1 (by change (0 : ℝ) < 1; norm_num)
    have hpl : pathLossUser net x y n0 1 = g₁ := by
      rw [pathLossUser_apply]
      have hexp : net.pathLossExp = 2 := rfl
      have href : net.refPathLoss = refPL := rfl
      have hsq : distUser net x y n0 1 ^ 2 = (x + 1) ^ 2 + y ^ 2 + 1 := by
        rw [distUser_sq_eq]; change (x - (-1)) ^ 2 + (y - 0) ^ 2 + (1 - 0) ^ 2 = _; ring
      rw [hexp, href, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hd_pos.le, Real.rpow_natCast, hsq, ← div_eq_mul_inv]
    rw [hsum, norm_one, one_pow, mul_one, hM, one_mul, hpl]
  refine ⟨hwpt, hE, hg₀_eq, hg₁_eq, ?_⟩
  rw [energyEfficiency_apply, hE, sumThroughput_apply]
  have hsum_n : (∑ n : Fin net.numPairs,
      (userRate net.bandwidth (ccSnr net x y q p α n) +
        userRate net.bandwidth (ceSinr net x y q p α n))) =
      userRate net.bandwidth (ccSnr net x y q p α n0) +
        userRate net.bandwidth (ceSinr net x y q p α n0) :=
    Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
      (fun h ↦ absurd (Finset.mem_univ n0) h)
  rw [hsum_n]
  have hT : net.cycleTime = 1 := rfl
  have hB : net.bandwidth = 1 := rfl
  rw [hT, hB, userRate_apply, userRate_apply, one_mul, one_mul,
    ccSnr_apply, ceSinr_apply, ← beamformedGain_apply, ← beamformedGain_apply, hg₀_eq, hg₁_eq]
  have ha0 : α n0 0 = 1 / 2 := rfl
  have ha1 : α n0 1 = 1 / 2 := rfl
  rw [ha0, ha1, Real.logb, Real.logb]
  dsimp only [p]
  have hg₁_pos : 0 < g₁ := by dsimp [g₁]; positivity
  have hcc_arg : 1 + 1 / 2 * pVal * g₀ = 1 + pVal * g₀ / 2 := by ring
  have hce_arg :
      1 + 1 / 2 * pVal * g₁ / (1 + 1 / 2 * pVal * g₁) =
        (1 + pVal * g₁) / (1 + pVal * g₁ / 2) := by
    have hden : 1 + pVal * g₁ / 2 ≠ 0 := by positivity
    field_simp; ring
  rw [hcc_arg, hce_arg]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hwpt_nn : 0 ≤ wpt := by dsimp [wpt]; positivity
  have hEnz : 11 / 2 + wpt ≠ 0 := by linarith
  field_simp; ring

/-- **Erratum Counterexample 1 for Section III-C (`ll. 725, 734`)**: subproblem $\mathbf{P5}$ is
not convex (nor concave in maximization form) on the placement box
$[x_{\min}, x_{\max}] \times [y_{\min}, y_{\max}]$: on a concrete $\mathbf{P1}$-feasible 1-pair,
1-antenna network with $\tau = 1/2 > 0$, $(0, 0)$, $(1, 0)$, and $(2, 0)$ all satisfy
`IsFeasibleP1` (`C1`–`C8`), yet $\Xi_{\mathrm{EE}}(1, 0) < \frac{1}{2}\Xi_{\mathrm{EE}}(0, 0) +
\frac{1}{2}\Xi_{\mathrm{EE}}(2, 0)$. -/
theorem exists_not_concaveOn_p5 :
    ∃ (net : NomaNetwork) (y₀ τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ),
      0 < τ ∧ τ < net.cycleTime ∧
      net.cycleTime = 1 ∧ 0 < net.minRate ∧
      (∀ m k, net.userPos m k 2 = 0) ∧
      (∀ m k, ‖net.userPos m k‖ < net.radius) ∧
      ‖wPU‖ = 1 ∧ (∀ m, ‖q m‖ = 1) ∧
      (∀ m, beamformedGain net 0 y₀ q m 1 < beamformedGain net 0 y₀ q m 0) ∧
      IsFeasibleP1 net 0 y₀ τ wPU q p α ∧
      IsFeasibleP1 net 1 y₀ τ wPU q p α ∧
      IsFeasibleP1 net 2 y₀ τ wPU q p α ∧
      ¬ ConcaveOn ℝ (Set.Icc net.xMin net.xMax)
          (fun x ↦ energyEfficiency net x y₀ τ wPU q p α) ∧
      ¬ ConcaveOn ℝ (Set.Icc net.xMin net.xMax ×ˢ Set.Icc net.yMin net.yMax)
          (fun xy : ℝ × ℝ ↦ energyEfficiency net xy.1 xy.2 τ wPU q p α) := by
  let net := uavCounterexampleNet 45 1 (1 / 10) (-1) 3 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let wPU := uavCounterexampleWPU 45 1 (1 / 10) (-1) 3 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q := uavCounterexampleQ 45 1 (1 / 10) (-1) 3 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p : Fin net.numPairs → ℝ := fun _ ↦ 4
  let α := uavCounterexampleAlpha 45 1 (1 / 10) (-1) 3 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  have hN_nat : net.numPairs = 1 := rfl
  have hM_nat : net.numAntennas = 1 := rfl
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  have hq_norm : ∀ n : Fin net.numPairs, ‖q n‖ = 1 := by
    intro n
    have hsq : ‖q n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hi_eq : ∀ m : Fin net.numAntennas, m = ⟨0, net.numAntennas_pos⟩ :=
        fun m ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ m.isLt))
      rw [Finset.sum_eq_single ⟨0, net.numAntennas_pos⟩
        (fun m _ hm ↦ absurd (hi_eq m) hm) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [q, uavCounterexampleQ]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hxMin : net.xMin = -1 := rfl
  have hxMax : net.xMax = 3 := rfl
  have hyMin : net.yMin = -1 := rfl
  have hyMax : net.yMax = 1 := rfl
  have hfeas_of : ∀ x : ℝ, -1 ≤ x → x ≤ 2 → IsFeasibleP1 net x 0 (1 / 2) wPU q p α := by
    intro x hx1 hx2
    obtain ⟨hwpt, _, hg₀, hg₁, _⟩ := uavCounterexample_props 45 1 (1 / 10) (-1) 3 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 x 0 (by norm_num)
    have hsum1 : ∀ f : Fin net.numPairs → ℝ, ∑ n : Fin net.numPairs, f n = f n0 := fun f ↦
      Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h)
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hmin : net.minRate = 1 / 10 := rfl
    have hPmax : net.perAntennaMaxPower = 10 := rfl
    refine ⟨fun _ ↦ by norm_num, ?_, ⟨by norm_num, by rw [hT]; norm_num⟩,
      fun n ↦ ?_, fun n ↦ ?_,
      ⟨by rw [hxMin]; exact hx1, by rw [hxMax]; linarith⟩,
      ⟨by rw [hyMin]; norm_num, by rw [hyMax]; norm_num⟩,
      fun _ _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num,
      fun _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num,
      fun _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num, ?_⟩
    · rw [hsum1, hwpt]
      change (4 : ℝ) ≤ 45 * 1 / ((x - 2) ^ 2 + 0 ^ 2 + 1)
      have hsq : (x - 2) ^ 2 ≤ 9 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ccSnr_apply, ← beamformedGain_apply, hg₀]
      have ha0 : α n0 0 = 1 / 2 := rfl
      have hp0 : p n0 = 4 := rfl
      rw [ha0, hp0]
      have hsq : x ^ 2 + 0 ^ 2 + 1 ≤ 5 := by nlinarith
      rw [show (1 : ℝ) / 2 * 4 * (1 / (x ^ 2 + 0 ^ 2 + 1)) = 2 / (x ^ 2 + 0 ^ 2 + 1) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ceSinr_apply, ← beamformedGain_apply, hg₁]
      have ha0 : α n0 0 = 1 / 2 := rfl
      have ha1 : α n0 1 = 1 / 2 := rfl
      have hp0 : p n0 = 4 := rfl
      rw [ha0, ha1, hp0]
      have hsq : (x + 1) ^ 2 + 0 ^ 2 + 1 ≤ 10 := by nlinarith
      have hg_ge : (1 : ℝ) / 10 ≤ 1 / ((x + 1) ^ 2 + 0 ^ 2 + 1) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      set g := (1 : ℝ) / ((x + 1) ^ 2 + 0 ^ 2 + 1)
      have hg_pos : 0 < g := by positivity
      have hden : 0 < 1 + 1 / 2 * 4 * g := by positivity
      rw [le_div_iff₀ hden]; linarith
    · rw [hsum1, hq_norm n0, one_pow, mul_one, hPmax]; change (4 : ℝ) ≤ 10; norm_num
  have hf0 := hfeas_of 0 (by norm_num) (by norm_num)
  have hf1 := hfeas_of 1 (by norm_num) (by norm_num)
  have hf2 := hfeas_of 2 (by norm_num) (by norm_num)
  have hee0 : energyEfficiency net 0 0 (1 / 2) wPU q p α =
      Real.log (9 / 2) / (29 * Real.log 2) := by
    obtain ⟨_, _, _, _, hee⟩ := uavCounterexample_props 45 1 (1 / 10) (-1) 3 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 0 0 (by norm_num)
    rw [hee]
    have h1 : (1 : ℝ) + 4 * (1 / ((0 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2 = 3 := by norm_num
    have h2 : (1 + 4 * (1 / (((0 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
        (1 + 4 * (1 / (((0 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2) = 3 / 2 := by norm_num
    have h3 : (11 : ℝ) / 2 + 45 * 1 / (((0 : ℝ) - 2) ^ 2 + 0 ^ 2 + 1) = 29 / 2 := by norm_num
    rw [h1, h2, h3, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    ring
  have hee1 : energyEfficiency net 1 0 (1 / 2) wPU q p α =
      Real.log (18 / 7) / (56 * Real.log 2) := by
    obtain ⟨_, _, _, _, hee⟩ := uavCounterexample_props 45 1 (1 / 10) (-1) 3 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 1 0 (by norm_num)
    rw [hee]
    have h1 : (1 : ℝ) + 4 * (1 / ((1 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2 = 2 := by norm_num
    have h2 : (1 + 4 * (1 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
        (1 + 4 * (1 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2) = 9 / 7 := by norm_num
    have h3 : (11 : ℝ) / 2 + 45 * 1 / (((1 : ℝ) - 2) ^ 2 + 0 ^ 2 + 1) = 28 := by norm_num
    rw [h1, h2, h3, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    ring
  have hee2 : energyEfficiency net 2 0 (1 / 2) wPU q p α =
      Real.log (49 / 30) / (101 * Real.log 2) := by
    obtain ⟨_, _, _, _, hee⟩ := uavCounterexample_props 45 1 (1 / 10) (-1) 3 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 2 0 (by norm_num)
    rw [hee]
    have h1 : (1 : ℝ) + 4 * (1 / ((2 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2 = 7 / 5 := by norm_num
    have h2 : (1 + 4 * (1 / (((2 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
        (1 + 4 * (1 / (((2 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2) = 7 / 6 := by norm_num
    have h3 : (11 : ℝ) / 2 + 45 * 1 / (((2 : ℝ) - 2) ^ 2 + 0 ^ 2 + 1) = 101 / 2 := by norm_num
    rw [h1, h2, h3, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    ring
  have hmid_lt : energyEfficiency net 1 0 (1 / 2) wPU q p α <
      (1 / 2 : ℝ) * energyEfficiency net 0 0 (1 / 2) wPU q p α +
        (1 / 2 : ℝ) * energyEfficiency net 2 0 (1 / 2) wPU q p α := by
    rw [hee0, hee1, hee2]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog18_7_lt : Real.log (18 / 7) < 1 := by
      have hexp1 : ((11 : ℝ) / 10) ^ (10 : ℕ) ≤ Real.exp 1 := by
        have h := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (1 / 10 : ℝ)) 10
        rw [← Real.exp_nat_mul] at h
        simpa only [one_add_div, Nat.cast_ofNat] using by norm_num at h ⊢; exact h
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (lt_of_lt_of_le (by norm_num) hexp1)
    have hlog9_2_gt : (5 : ℝ) / 4 < Real.log (9 / 2) := by
      have h_inv : (3 : ℝ) / 4 ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have hexp_14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h_inv
        rw [inv_inv] at h
        norm_num at h
        exact h
      have hexp_54 : Real.exp (5 / 4 : ℝ) < 9 / 2 := by
        have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp_14 5
        rw [← Real.exp_nat_mul] at hpow
        have h54 : ((5 : ℕ) : ℝ) * (1 / 4 : ℝ) = 5 / 4 := by norm_num
        rw [h54] at hpow
        linarith
      exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_54
    have hlog49_30_nn : 0 ≤ Real.log (49 / 30) := Real.log_nonneg (by norm_num)
    have h1 : Real.log (18 / 7) / (56 * Real.log 2) < 1 / (56 * Real.log 2) :=
      div_lt_div_of_pos_right hlog18_7_lt (by positivity)
    have h2 : (1 : ℝ) / (56 * Real.log 2) < (5 / 4 : ℝ) / (58 * Real.log 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h3 : (5 / 4 : ℝ) / (58 * Real.log 2) < Real.log (9 / 2) / (58 * Real.log 2) :=
      div_lt_div_of_pos_right hlog9_2_gt (by positivity)
    have h4 : (0 : ℝ) ≤ Real.log (49 / 30) / (202 * Real.log 2) := by positivity
    have hsplit : (1 / 2 : ℝ) * (Real.log (9 / 2) / (29 * Real.log 2)) +
        (1 / 2 : ℝ) * (Real.log (49 / 30) / (101 * Real.log 2)) =
        Real.log (9 / 2) / (58 * Real.log 2) + Real.log (49 / 30) / (202 * Real.log 2) := by ring
    linarith
  have hT : (1 / 2 : ℝ) < net.cycleTime := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨hz0, hrad, hwPU_norm, hq_norm'⟩ := uavCounterexample_standing 45 1 (1 / 10) (-1) 3 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgain_ord : ∀ m, beamformedGain net 0 0 q m 1 < beamformedGain net 0 0 q m 0 := by
    intro m
    rw [hn_eq m]
    obtain ⟨_, _, hg₀, hg₁, _⟩ := uavCounterexample_props 45 1 (1 / 10) (-1) 3 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 0 0 (by norm_num)
    rw [hg₀, hg₁]
    norm_num
  refine ⟨net, 0, 1 / 2, wPU, q, p, α, by norm_num, hT, rfl, by change (0 : ℝ) < 1 / 10; norm_num,
    hz0, hrad, hwPU_norm, hq_norm', hgain_ord, hf0, hf1, hf2, fun hconc1d ↦ ?_, fun hconc2d ↦ ?_⟩
  · have hineq := hconc1d.2 hf0.2.2.2.2.2.1 hf2.2.2.2.2.2.1
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid_x : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (2 : ℝ) = 1 := by norm_num
    rw [hmid_x] at hineq
    simp only [smul_eq_mul] at hineq
    linarith
  · have hineq := hconc2d.2
      (Set.mk_mem_prod hf0.2.2.2.2.2.1 hf0.2.2.2.2.2.2.1)
      (Set.mk_mem_prod hf2.2.2.2.2.2.1 hf2.2.2.2.2.2.2.1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid_xy : (1 / 2 : ℝ) • ((0 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((2 : ℝ), (0 : ℝ)) =
        ((1 : ℝ), (0 : ℝ)) := by ext <;> norm_num
    rw [hmid_xy] at hineq
    simp only [smul_eq_mul] at hineq
    linarith

private lemma uavCounterexample_opt_aux (x' y' : ℝ)
    (hx1 : 1 ≤ x') (hx2 : x' ≤ 2) (hy1 : -1 ≤ y') (hy2 : y' ≤ 1) :
    (Real.log (1 + 1 / 10 ^ 5 * (10 ^ 5 / (x' ^ 2 + y' ^ 2 + 1)) / 2) +
      Real.log ((1 + 1 / 10 ^ 5 * (10 ^ 5 / ((x' + 1) ^ 2 + y' ^ 2 + 1))) /
        (1 + 1 / 10 ^ 5 * (10 ^ 5 / ((x' + 1) ^ 2 + y' ^ 2 + 1)) / 2))) /
      (2 * Real.log 2 * (11 / 2 + 1 / 10 ^ 9 * 10 ^ 5 / ((x' - 2) ^ 2 + y' ^ 2 + 1))) ≤
    (Real.log (1 + 1 / 10 ^ 5 * (10 ^ 5 / ((1 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2) +
      Real.log ((1 + 1 / 10 ^ 5 * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
        (1 + 1 / 10 ^ 5 * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2))) /
      (2 * Real.log 2 * (11 / 2 + 1 / 10 ^ 9 * 10 ^ 5 / (((1 : ℝ) - 2) ^ 2 + 0 ^ 2 + 1))) := by
  let δ : ℝ := (x' ^ 2 - 1) + y' ^ 2
  have hδ0 : 0 ≤ δ := by
    have h1 : 0 ≤ (x' - 1) * (x' + 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ y' ^ 2 := sq_nonneg y'
    dsimp [δ]; linarith
  have hδ4 : δ ≤ 4 := by
    have hx_sq : x' ^ 2 ≤ 4 := by
      have : (x' - 2) * (x' + 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    have hy_sq : y' ^ 2 ≤ 1 := by
      have : (y' - 1) * (y' + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      linarith
    dsimp [δ]; linarith
  let g0' : ℝ := 10 ^ 5 / (x' ^ 2 + y' ^ 2 + 1)
  let g1' : ℝ := 10 ^ 5 / ((x' + 1) ^ 2 + y' ^ 2 + 1)
  let P' : ℝ := (1 + (1 / 10 ^ 5) * g0' / 2) *
    ((1 + (1 / 10 ^ 5) * g1') / (1 + (1 / 10 ^ 5) * g1' / 2))
  let E' : ℝ := 11 / 2 + (1 / 10 ^ 9) * 10 ^ 5 / ((x' - 2) ^ 2 + y' ^ 2 + 1)
  let E0 : ℝ := 11 / 2 + (1 / 10 ^ 9) * 10 ^ 5 / (((1 : ℝ) - 2) ^ 2 + 0 ^ 2 + 1)
  have hg0_eq : (1 / 10 ^ 5 : ℝ) * g0' / 2 = 1 / (4 + 2 * δ) := by
    dsimp [g0', δ]
    have h1 : x' ^ 2 + y' ^ 2 + 1 ≠ 0 := by positivity
    have h2 : 4 + 2 * (x' ^ 2 - 1 + y' ^ 2) ≠ 0 := by dsimp [δ] at hδ0; linarith
    field_simp; ring
  have hcc_eq : 1 + (1 / 10 ^ 5 : ℝ) * g0' / 2 = (5 + 2 * δ) / (4 + 2 * δ) := by
    rw [hg0_eq]; have hdn : 4 + 2 * δ ≠ 0 := by linarith
    field_simp; ring
  have hg1_pos : 0 < (1 / 10 ^ 5 : ℝ) * g1' := by dsimp [g1']; positivity
  have hg1_le : (1 / 10 ^ 5 : ℝ) * g1' ≤ 1 / (5 + δ) := by
    dsimp [g1']
    have hd1 : 5 + δ ≤ (x' + 1) ^ 2 + y' ^ 2 + 1 := by dsimp [δ]; linarith
    have hdn : (x' + 1) ^ 2 + y' ^ 2 + 1 ≠ 0 := by positivity
    rw [show (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / ((x' + 1) ^ 2 + y' ^ 2 + 1)) =
      1 / ((x' + 1) ^ 2 + y' ^ 2 + 1) by field_simp]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) hd1
  have hce_le : (1 + (1 / 10 ^ 5 : ℝ) * g1') / (1 + (1 / 10 ^ 5 : ℝ) * g1' / 2) ≤ 12 / 11 := by
    set a := (1 / 10 ^ 5 : ℝ) * g1'
    have h1 : (1 + a) / (1 + a / 2) ≤ (1 + 1 / (5 + δ)) / (1 + 1 / (5 + δ) / 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (1 + a) * (1 + 1 / (5 + δ) / 2) - (1 + 1 / (5 + δ)) * (1 + a / 2) =
          (a - 1 / (5 + δ)) / 2 := by ring
      linarith [hg1_le]
    have h2 : (1 + 1 / (5 + δ)) / (1 + 1 / (5 + δ) / 2) ≤ 12 / 11 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hdiv_le : 5 / (5 + δ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hlin : (1 + 1 / (5 + δ)) * 11 - 12 * (1 + 1 / (5 + δ) / 2) = 5 / (5 + δ) - 1 := by ring
      linarith [hdiv_le, hlin]
    exact h1.trans h2
  have hP_pos : 0 < P' := by dsimp [P']; positivity
  have hP_le : P' ≤ (15 / 11 : ℝ) * Real.exp (-(δ / 30)) := by
    have hcc_le : (5 + 2 * δ) / (4 + 2 * δ) ≤ (5 / 4 : ℝ) * (1 - δ / 30) := by
      rw [div_le_iff₀ (by linarith)]
      have hdiff : (5 / 4 : ℝ) * (1 - δ / 30) * (4 + 2 * δ) - (5 + 2 * δ) =
          δ * (4 - δ) / 12 := by ring
      have hprod_nn : 0 ≤ δ * (4 - δ) / 12 :=
        div_nonneg (mul_nonneg hδ0 (sub_nonneg.mpr hδ4)) (by norm_num)
      linarith
    have hprod : P' ≤ (5 / 4 * (1 - δ / 30)) * (12 / 11) := by
      dsimp [P']; rw [hcc_eq]
      exact mul_le_mul hcc_le hce_le (by positivity) (by linarith)
    have hexp := Real.add_one_le_exp (-(δ / 30))
    have h15 : (5 / 4 * (1 - δ / 30)) * (12 / 11) = (15 / 11 : ℝ) * (-(δ / 30) + 1) := by ring
    rw [h15] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left hexp (by norm_num))
  have hlogP_le : Real.log P' ≤ Real.log (15 / 11) - δ / 30 := by
    have h := Real.log_le_log hP_pos hP_le
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h
    linarith
  have hlog_lhs_eq :
      Real.log (1 + (1 / 10 ^ 5 : ℝ) * g0' / 2) +
        Real.log ((1 + (1 / 10 ^ 5 : ℝ) * g1') / (1 + (1 / 10 ^ 5 : ℝ) * g1' / 2)) =
      Real.log P' := by
    rw [← Real.log_mul (by positivity) (by positivity)]
  have hlog_rhs_eq :
      Real.log (1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / ((1 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2) +
        Real.log ((1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
          (1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2)) =
      Real.log (15 / 11) := by
    have h1 : (1 : ℝ) + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / ((1 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2 =
        5 / 4 := by norm_num
    have h2 : (1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
        (1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2) =
        12 / 11 := by norm_num
    rw [h1, h2, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hE0_eq : E0 = 110001 / 20000 := by dsimp [E0]; norm_num
  have hE'_pos : 0 < E' := by dsimp [E']; positivity
  have hE0_pos : 0 < E0 := by dsimp [E0]; positivity
  have hE_diff : E0 - E' ≤ δ / 40000 := by
    have hpb_le : (x' - 2) ^ 2 + y' ^ 2 + 1 ≤ 2 + δ := by dsimp [δ]; linarith
    have hinv : 1 / (2 + δ) ≤ 1 / ((x' - 2) ^ 2 + y' ^ 2 + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hpb_le
    have hgap : (1 : ℝ) / 2 - 1 / (2 + δ) ≤ δ / 4 := by
      have hd : (2 + δ) ≠ 0 := by linarith
      have hid : (1 : ℝ) / 2 - 1 / (2 + δ) = δ / (2 * (2 + δ)) := by field_simp; ring
      rw [hid]
      exact div_le_div_of_nonneg_left hδ0 (by norm_num) (by linarith)
    have hstep : (1 : ℝ) / 2 - 1 / ((x' - 2) ^ 2 + y' ^ 2 + 1) ≤ δ / 4 := by linarith [hinv, hgap]
    have hdiff_id :
        E0 - E' = (1 / 10000 : ℝ) * ((1 : ℝ) / 2 - 1 / ((x' - 2) ^ 2 + y' ^ 2 + 1)) := by
      dsimp [E0, E']; norm_num; ring
    rw [hdiff_id]; linarith
  have hlog15_nn : 0 ≤ Real.log (15 / 11) := Real.log_nonneg (by norm_num)
  have hlog15_le : Real.log (15 / 11) ≤ 1 := by
    have hexp1 : (15 : ℝ) / 11 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_iff_le_exp (by norm_num)).mpr hexp1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  change (Real.log (1 + (1 / 10 ^ 5 : ℝ) * g0' / 2) +
      Real.log ((1 + (1 / 10 ^ 5 : ℝ) * g1') / (1 + (1 / 10 ^ 5 : ℝ) * g1' / 2))) /
      (2 * Real.log 2 * E') ≤
    (Real.log (1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / ((1 : ℝ) ^ 2 + 0 ^ 2 + 1)) / 2) +
      Real.log ((1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1))) /
        (1 + (1 / 10 ^ 5 : ℝ) * (10 ^ 5 / (((1 : ℝ) + 1) ^ 2 + 0 ^ 2 + 1)) / 2))) /
      (2 * Real.log 2 * E0)
  rw [hlog_lhs_eq, hlog_rhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcross : Real.log P' * E0 ≤ Real.log (15 / 11) * E' := by
    have h1 : (Real.log P' - Real.log (15 / 11)) * E0 ≤ -(δ / 30) * E0 :=
      mul_le_mul_of_nonneg_right (by linarith) hE0_pos.le
    have h2 : -(δ / 30) * E0 ≤ -(11 / 60 : ℝ) * δ := by rw [hE0_eq]; linarith
    have h3 : Real.log (15 / 11) * (E0 - E') ≤ 1 * (δ / 40000) :=
      (mul_le_mul_of_nonneg_left hE_diff hlog15_nn).trans
        (mul_le_mul_of_nonneg_right hlog15_le (by positivity))
    have hcomb : Real.log P' * E0 - Real.log (15 / 11) * E' =
        (Real.log P' - Real.log (15 / 11)) * E0 + Real.log (15 / 11) * (E0 - E') := by ring
    linarith
  calc Real.log P' * (2 * Real.log 2 * E0)
      = (2 * Real.log 2) * (Real.log P' * E0) := by ring
    _ ≤ (2 * Real.log 2) * (Real.log (15 / 11) * E') :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = Real.log (15 / 11) * (2 * Real.log 2 * E') := by ring

/-- **Erratum Counterexample 2 for Section III-C (`ll. 738–753`, `eqn_long1`)**: on a concrete
$\mathbf{P1}$-feasible 1-pair, 1-antenna network with $\tau = 1/2 > 0$ and $x_{\min} = 1$,
$(x_0^*, y_0^*) = (1, 0)$ is $\mathbf{P1}$-feasible, is the unique global maximizer of
$\mathbf{P5}$ (`IsOptimalP5`), satisfies the repaired KKT conditions `IsKKTP5` with $\gamma_1 > 0$,
and forces $\gamma_1 < 0$ in any solution to the printed Lagrangian's KKT stationarity +
complementary slackness equations. -/
theorem exists_printed_kkt_negative_multiplier :
    ∃ (net : NomaNetwork) (τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
      (x₀ y₀ γ₁ : ℝ),
      0 < τ ∧ τ < net.cycleTime ∧
      net.cycleTime = 1 ∧ 0 < net.minRate ∧
      (∀ m k, net.userPos m k 2 = 0) ∧
      (∀ m k, ‖net.userPos m k‖ < net.radius) ∧
      ‖wPU‖ = 1 ∧ (∀ m, ‖q m‖ = 1) ∧
      (∀ m, beamformedGain net x₀ y₀ q m 1 < beamformedGain net x₀ y₀ q m 0) ∧
      IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
      IsOptimalP5 net τ wPU q p α x₀ y₀ ∧
      0 < γ₁ ∧
      IsKKTP5 net τ wPU q p α x₀ y₀ γ₁ 0 0 0 ∧
      ∀ γ₁' γ₂' γ₃' γ₄' : ℝ,
        HasDerivAt (fun x ↦ uavLagrangianPrinted net τ wPU q p α x y₀ γ₁' γ₂' γ₃' γ₄') 0 x₀ →
        γ₂' * (x₀ - net.xMax) = 0 →
        γ₁' < 0 := by
  let net := uavCounterexampleNet (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let wPU := uavCounterexampleWPU (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q := uavCounterexampleQ (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p : Fin net.numPairs → ℝ := fun _ ↦ 1 / 10 ^ 5
  let α := uavCounterexampleAlpha (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  have hN_nat : net.numPairs = 1 := rfl
  have hM_nat : net.numAntennas = 1 := rfl
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  have hsum1 : ∀ f : Fin net.numPairs → ℝ, ∑ n : Fin net.numPairs, f n = f n0 := fun f ↦
    Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
      (fun h ↦ absurd (Finset.mem_univ n0) h)
  have hq_norm : ∀ n : Fin net.numPairs, ‖q n‖ = 1 := by
    intro n
    have hsq : ‖q n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hi_eq : ∀ m : Fin net.numAntennas, m = ⟨0, net.numAntennas_pos⟩ :=
        fun m ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ m.isLt))
      rw [Finset.sum_eq_single ⟨0, net.numAntennas_pos⟩
        (fun m _ hm ↦ absurd (hi_eq m) hm) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [q, uavCounterexampleQ]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hsq)
  have hxMin : net.xMin = 1 := rfl
  have hxMax : net.xMax = 2 := rfl
  have hyMin : net.yMin = -1 := rfl
  have hyMax : net.yMax = 1 := rfl
  have hfeas1_10 : IsFeasibleP1 net 1 0 (1 / 2) wPU q p α := by
    obtain ⟨hwpt, _, hg₀, hg₁, _⟩ := uavCounterexample_props (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2
      (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 10 ^ 5) 1 0 (by norm_num)
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hmin : net.minRate = 1 / 20 := rfl
    have hPmax : net.perAntennaMaxPower = 10 := rfl
    refine ⟨fun _ ↦ by norm_num, ?_, ⟨by norm_num, by rw [hT]; norm_num⟩,
      fun n ↦ ?_, fun n ↦ ?_,
      ⟨by rw [hxMin], by rw [hxMax]; norm_num⟩,
      ⟨by rw [hyMin]; norm_num, by rw [hyMax]; norm_num⟩,
      fun _ _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num,
      fun _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num,
      fun _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num, ?_⟩
    · rw [hsum1, hwpt]; change (1 : ℝ) / 10 ^ 5 ≤ _; norm_num
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_twentieth_of_ge ?_
      rw [ccSnr_apply, ← beamformedGain_apply, hg₀]
      have ha0 : α n0 0 = 1 / 2 := rfl
      have hp0 : p n0 = 1 / 10 ^ 5 := rfl
      rw [ha0, hp0]; norm_num
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_twentieth_of_ge ?_
      rw [ceSinr_apply, ← beamformedGain_apply, hg₁]
      have ha0 : α n0 0 = 1 / 2 := rfl
      have ha1 : α n0 1 = 1 / 2 := rfl
      have hp0 : p n0 = 1 / 10 ^ 5 := rfl
      rw [ha0, ha1, hp0]; norm_num
    · rw [hsum1, hq_norm n0, one_pow, mul_one, hPmax]; change (1 : ℝ) / 10 ^ 5 ≤ 10; norm_num
  have hfeas10 : IsFeasibleP5 net 1 0 := hfeas1_10.to_isFeasibleP5
  have hopt : IsOptimalP5 net (1 / 2) wPU q p α 1 0 := by
    refine ⟨hfeas10, fun x' y' hfeas' ↦ ?_⟩
    have hx1 : 1 ≤ x' := by rw [← hxMin]; exact hfeas'.1.1
    have hx2 : x' ≤ 2 := by rw [← hxMax]; exact hfeas'.1.2
    have hy1 : -1 ≤ y' := by rw [← hyMin]; exact hfeas'.2.1
    have hy2 : y' ≤ 1 := by rw [← hyMax]; exact hfeas'.2.2
    obtain ⟨_, _, _, _, hee'⟩ := uavCounterexample_props (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2
      (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 10 ^ 5) x' y' (by norm_num)
    obtain ⟨_, _, _, _, hee0⟩ := uavCounterexample_props (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2
      (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 10 ^ 5) 1 0 (by norm_num)
    rw [hee', hee0]
    exact uavCounterexample_opt_aux x' y' hx1 hx2 hy1 hy2
  have hd_pos : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 < distUser net 1 0 n k := fun n k ↦
    distUser_pos net 1 0 n k (by fin_cases k <;> simp [net, uavCounterexampleNet])
  have hα_nonneg : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 ≤ α n k :=
    fun _ _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num
  have hx_deriv := hasDerivAt_energyEfficiency_x_of_one_antenna net rfl 1 0 (1 / 2) wPU q p α
    (by norm_num) (by change (1 : ℝ) / 2 < 1; norm_num) (fun _ ↦ by norm_num) hα_nonneg hd_pos
  have hy_deriv := hasDerivAt_energyEfficiency_y_of_one_antenna net rfl 1 0 (1 / 2) wPU q p α
    (by norm_num) (by change (1 : ℝ) / 2 < 1; norm_num) (fun _ ↦ by norm_num) hα_nonneg hd_pos
  set eeDerivX := deriv (fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α) 1
  have heeDerivX_eq : HasDerivAt (fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α) eeDerivX 1 :=
    hx_deriv.differentiableAt.hasDerivAt
  have heeDerivY_zero : HasDerivAt (fun y ↦ energyEfficiency net 1 y (1 / 2) wPU q p α) 0 0 := by
    have hyb : net.beaconY = 0 := rfl
    have hyu : ∀ n : Fin net.numPairs, ∀ k : Fin 2, net.userPos n k 1 = 0 := by
      intro n k; fin_cases k <;> rfl
    refine hy_deriv.congr_deriv ?_
    dsimp only; rw [sumThroughputDeriv_apply]; simp_rw [hyb, hyu]
    have h0 : (0 : ℝ) - 0 = 0 := sub_self 0
    rw [h0]; simp only [mul_zero, zero_mul, zero_div, add_zero, Finset.sum_const_zero, sub_zero]
  have heeDerivX_neg : eeDerivX < 0 := by
    have hee_eq : (fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α) =
        fun x ↦ (Real.log (1 + 1 / (2 * (x ^ 2 + 1))) +
          Real.log ((1 + 1 / ((x + 1) ^ 2 + 1)) / (1 + 1 / (2 * ((x + 1) ^ 2 + 1))))) /
          (2 * Real.log 2 * (11 / 2 + 1 / (10000 * ((x - 2) ^ 2 + 1)))) := by
      ext x
      obtain ⟨_, _, _, _, hee⟩ := uavCounterexample_props (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2
        (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (1 / 10 ^ 5) x 0 (by norm_num)
      rw [hee]
      have hcc_eq : 1 + 1 / 10 ^ 5 * (10 ^ 5 / (x ^ 2 + 0 ^ 2 + 1)) / 2 =
          1 + 1 / (2 * (x ^ 2 + 1)) := by
        have hpos : x ^ 2 + 1 ≠ 0 := by positivity
        field_simp; ring
      have hce_eq : 1 / 10 ^ 5 * (10 ^ 5 / ((x + 1) ^ 2 + 0 ^ 2 + 1)) =
          1 / ((x + 1) ^ 2 + 1) := by
        have hpos : (x + 1) ^ 2 + 1 ≠ 0 := by positivity
        field_simp; ring
      have hwpt_eq : (1 / 10 ^ 9 : ℝ) * 10 ^ 5 / ((x - 2) ^ 2 + 0 ^ 2 + 1) =
          1 / (10000 * ((x - 2) ^ 2 + 1)) := by
        have hpos : (x - 2) ^ 2 + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hcc_eq, hce_eq, hwpt_eq, div_div, mul_comm ((x + 1) ^ 2 + 1) 2]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + 1 / (2 * (x ^ 2 + 1)))) (-1 / 5) 1 := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 + 1 / (2 * (x ^ 2 + 1))) (-1 / 4) 1 := by
        have hs : HasDerivAt (fun x : ℝ ↦ 2 * (x ^ 2 + 1)) 4 1 := by
          have h := (((hasDerivAt_id (1 : ℝ)).pow 2).add_const 1).const_mul 2
          refine h.congr_deriv ?_; norm_num
        have hi : HasDerivAt (fun x : ℝ ↦ 1 / (2 * (x ^ 2 + 1))) (-4 / 16) 1 := by
          have h := hs.inv (by norm_num)
          refine (h.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun x ↦ one_div _)).congr_deriv ?_; norm_num
        refine (hi.const_add 1).congr_deriv ?_; norm_num
      refine (ha.log (by norm_num)).congr_deriv ?_; norm_num
    have h2 : HasDerivAt
        (fun x : ℝ ↦ Real.log ((1 + 1 / ((x + 1) ^ 2 + 1)) / (1 + 1 / (2 * ((x + 1) ^ 2 + 1)))))
        (-2 / 33) 1 := by
      have hu : HasDerivAt (fun x : ℝ ↦ 1 / ((x + 1) ^ 2 + 1)) (-4 / 25) 1 := by
        have hs : HasDerivAt (fun x : ℝ ↦ (x + 1) ^ 2 + 1) 4 1 := by
          have h := (((hasDerivAt_id (1 : ℝ)).add_const 1).pow 2).add_const 1
          refine h.congr_deriv ?_; norm_num
        have h := hs.inv (by norm_num)
        refine (h.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ one_div _)).congr_deriv ?_; norm_num
      have hnum : HasDerivAt (fun x : ℝ ↦ 1 + 1 / ((x + 1) ^ 2 + 1)) (-4 / 25) 1 :=
        hu.const_add 1
      have hden : HasDerivAt (fun x : ℝ ↦ 1 + 1 / (2 * ((x + 1) ^ 2 + 1))) (-2 / 25) 1 := by
        have h := (hu.div_const 2).const_add 1
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv
          (by norm_num)
        dsimp only
        have hpos : (x + 1) ^ 2 + 1 ≠ 0 := by positivity
        field_simp
      have hdiv := hnum.div hden (by norm_num)
      refine (hdiv.log (by norm_num)).congr_deriv ?_; norm_num
    have hE : HasDerivAt (fun x : ℝ ↦ 2 * Real.log 2 * (11 / 2 + 1 / (10000 * ((x - 2) ^ 2 + 1))))
        (2 * Real.log 2 * (1 / 20000)) 1 := by
      have hs : HasDerivAt (fun x : ℝ ↦ 10000 * ((x - 2) ^ 2 + 1)) (-20000) 1 := by
        have h := (((hasDerivAt_id (1 : ℝ)).sub_const 2).pow 2).add_const 1 |>.const_mul 10000
        refine h.congr_deriv ?_; norm_num
      have hi : HasDerivAt (fun x : ℝ ↦ 1 / (10000 * ((x - 2) ^ 2 + 1))) (1 / 20000) 1 := by
        have h := hs.inv (by norm_num)
        refine (h.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ one_div _)).congr_deriv ?_; norm_num
      exact (hi.const_add (11 / 2)).const_mul (2 * Real.log 2)
    have hcomb := (h1.add h2).div hE (by norm_num [hlog2.ne'])
    have heq_deriv : eeDerivX =
        ((-1 / 5 + -2 / 33) * (2 * Real.log 2 * (110001 / 20000)) -
          Real.log (15 / 11) * (2 * Real.log 2 * (1 / 20000))) /
          (2 * Real.log 2 * (110001 / 20000)) ^ 2 := by
      have hcomb' : HasDerivAt (fun x ↦
          (Real.log (1 + 1 / (2 * (x ^ 2 + 1))) +
            Real.log ((1 + 1 / ((x + 1) ^ 2 + 1)) / (1 + 1 / (2 * ((x + 1) ^ 2 + 1))))) /
          (2 * Real.log 2 * (11 / 2 + 1 / (10000 * ((x - 2) ^ 2 + 1)))))
          (((-1 / 5 + -2 / 33) * (2 * Real.log 2 * (11 / 2 + 1 / (10000 * ((1 - 2) ^ 2 + 1)))) -
            (Real.log (1 + 1 / (2 * ((1 : ℝ) ^ 2 + 1))) +
              Real.log ((1 + 1 / (((1 : ℝ) + 1) ^ 2 + 1)) /
                (1 + 1 / (2 * (((1 : ℝ) + 1) ^ 2 + 1))))) *
            (2 * Real.log 2 * (1 / 20000))) /
            (2 * Real.log 2 * (11 / 2 + 1 / (10000 * ((1 - 2) ^ 2 + 1)))) ^ 2) 1 := hcomb
      rw [← heeDerivX_eq.deriv, hee_eq, hcomb'.deriv]
      have hlog15 :
          Real.log (1 + 1 / (2 * ((1 : ℝ) ^ 2 + 1))) +
            Real.log ((1 + 1 / (((1 : ℝ) + 1) ^ 2 + 1)) /
              (1 + 1 / (2 * (((1 : ℝ) + 1) ^ 2 + 1)))) = Real.log (15 / 11) := by
        have ha : (1 : ℝ) + 1 / (2 * ((1 : ℝ) ^ 2 + 1)) = 5 / 4 := by norm_num
        have hb : (1 + 1 / (((1 : ℝ) + 1) ^ 2 + 1)) /
            (1 + 1 / (2 * (((1 : ℝ) + 1) ^ 2 + 1))) = 12 / 11 := by norm_num
        rw [ha, hb, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have hEv : (2 * Real.log 2 * (11 / 2 + 1 / (10000 * (((1 : ℝ) - 2) ^ 2 + 1)))) =
          2 * Real.log 2 * (110001 / 20000) := by ring
      rw [hlog15, hEv]
    rw [heq_deriv]
    have hlog15_pos : 0 < Real.log (15 / 11) := Real.log_pos (by norm_num)
    have ht1 : (-1 / 5 + -2 / 33 : ℝ) * (2 * Real.log 2 * (110001 / 20000)) < 0 :=
      mul_neg_of_neg_of_pos (by norm_num) (by positivity)
    have ht2 : 0 < Real.log (15 / 11) * (2 * Real.log 2 * (1 / 20000)) := by positivity
    have hnum_neg : (-1 / 5 + -2 / 33) * (2 * Real.log 2 * (110001 / 20000)) -
        Real.log (15 / 11) * (2 * Real.log 2 * (1 / 20000)) < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum_neg (by positivity)
  have hcs1 : (-eeDerivX) * (net.xMin - 1) = 0 := by rw [hxMin]; ring
  have hcs2 : (0 : ℝ) * (1 - net.xMax) = 0 := zero_mul _
  have hcs3 : (0 : ℝ) * (net.yMin - 0) = 0 := zero_mul _
  have hcs4 : (0 : ℝ) * (0 - net.yMax) = 0 := zero_mul _
  have hT : (1 / 2 : ℝ) < net.cycleTime := by change (1 / 2 : ℝ) < 1; norm_num
  obtain ⟨hz0, hrad, hwPU_norm, hq_norm'⟩ :=
    uavCounterexample_standing (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgain_ord : ∀ m, beamformedGain net 1 0 q m 1 < beamformedGain net 1 0 q m 0 := by
    intro m
    rw [hn_eq m]
    obtain ⟨_, _, hg₀, hg₁, _⟩ :=
      uavCounterexample_props (1 / 10 ^ 9) (10 ^ 5) (1 / 20) 1 2 (-1) 1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (1 / 10 ^ 5) 1 0 (by norm_num)
    rw [hg₀, hg₁]
    norm_num
  refine ⟨net, 1 / 2, wPU, q, p, α, 1, 0, -eeDerivX, by norm_num, hT, rfl,
    by change (0 : ℝ) < 1 / 20; norm_num, hz0, hrad, hwPU_norm, hq_norm', hgain_ord,
    hfeas1_10, hopt, neg_pos.mpr heeDerivX_neg, ?_, ?_⟩
  · refine ⟨?_, ?_, hopt.1, ⟨(neg_pos.mpr heeDerivX_neg).le, le_rfl, le_rfl, le_rfl⟩,
      hcs1, hcs2, hcs3, hcs4⟩
    · have hlin : HasDerivAt (fun x : ℝ ↦ -((-eeDerivX) * (net.xMin - x))) (-eeDerivX) 1 := by
        have h := ((hasDerivAt_id (1 : ℝ)).const_sub net.xMin).const_mul (-eeDerivX) |>.neg
        refine (h.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.neg_apply, id])).congr_deriv ?_
        ring
      have hfull := heeDerivX_eq.add hlin
      refine (hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
      · dsimp only [Pi.add_apply]; rw [uavLagrangian_apply]; ring
      · ring
    · refine heeDerivY_zero.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [uavLagrangian_apply, hxMin]; ring
  · intro γ₁' γ₂' γ₃' γ₄' hprinted hcs2'
    have hxMax' : (1 : ℝ) - net.xMax = -1 := by rw [hxMax]; norm_num
    have hγ₂' : γ₂' = 0 := (mul_eq_zero.mp hcs2').resolve_right (by rw [hxMax']; norm_num)
    have hlin : HasDerivAt
        (fun x : ℝ ↦ γ₁' * (net.xMin - x) + γ₂' * (x - net.xMax) +
          γ₃' * (net.yMin - 0) + γ₄' * (0 - net.yMax))
        (-γ₁' + γ₂') 1 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ γ₁' * (net.xMin - x)) (-γ₁') 1 := by
        have h := ((hasDerivAt_id (1 : ℝ)).const_sub net.xMin).const_mul γ₁'
        refine h.congr_deriv ?_; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ γ₂' * (x - net.xMax)) γ₂' 1 := by
        have h := ((hasDerivAt_id (1 : ℝ)).sub_const net.xMax).const_mul γ₂'
        refine h.congr_deriv ?_; ring
      exact ((h1.add h2).add_const _).add_const _
    have hdiff := hprinted.sub hlin
    have hee_deriv_zero : HasDerivAt (fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α)
        (0 - (-γ₁' + γ₂')) 1 := by
      refine hdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Pi.sub_apply, uavLagrangianPrinted_apply]; ring
    have heq := heeDerivX_eq.unique hee_deriv_zero
    linarith

/-- **Counterexample for Section III-C (`ll. 757–781`, `eqn_long1`)**: on a concrete
$\mathbf{P1}$-feasible 1-pair, 1-antenna network with active WPT ($\tau = 1/2 > 0$), the true
$x_0$-derivative (`HasDerivAt`) of `uavLagrangianPrinted` disagrees with
`uavLagrangianDerivPrintedX` due to the spurious $\tau P$ term in $\mathcal{R}_3$ and the
spurious $\beta$ factor in $\mathcal{Q}_1, \mathcal{Q}_2$ propagating into
$\mathcal{R}_2, \mathcal{R}_4, \mathcal{R}_6$. -/
theorem exists_eqn_long1_ne_deriv :
    ∃ (net : NomaNetwork) (τ : ℝ)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
      (n : Fin net.numPairs) (x₀ y₀ γ₁ γ₂ γ₃ γ₄ : ℝ),
      0 < τ ∧ τ < net.cycleTime ∧
      net.cycleTime = 1 ∧ 0 < net.minRate ∧
      (∀ m k, net.userPos m k 2 = 0) ∧
      (∀ m k, ‖net.userPos m k‖ < net.radius) ∧
      ‖wPU‖ = 1 ∧ (∀ m, ‖q m‖ = 1) ∧
      (∀ m, beamformedGain net x₀ y₀ q m 1 < beamformedGain net x₀ y₀ q m 0) ∧
      (net.xMin < x₀ ∧ x₀ < net.xMax ∧ net.yMin < y₀ ∧ y₀ < net.yMax) ∧
      (0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ 0 ≤ γ₃ ∧ 0 ≤ γ₄) ∧
      IsFeasibleP1 net x₀ y₀ τ wPU q p α ∧
      ∃ d : ℝ,
        HasDerivAt (fun x ↦ uavLagrangianPrinted net τ wPU q p α x y₀ γ₁ γ₂ γ₃ γ₄) d x₀ ∧
        d ≠ uavLagrangianDerivPrintedX net τ wPU q q p α n x₀ y₀ γ₁ γ₂ := by
  let net := uavCounterexampleNet 5 1 (1 / 10) (-50) 50 (-50) 50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hN_nat : net.numPairs = 1 := rfl
  have hM_nat : net.numAntennas = 1 := rfl
  let wPU := uavCounterexampleWPU 5 1 (1 / 10) (-50) 50 (-50) 50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let q := uavCounterexampleQ 5 1 (1 / 10) (-50) 50 (-50) 50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p : Fin net.numPairs → ℝ := fun _ ↦ 1
  let α := uavCounterexampleAlpha 5 1 (1 / 10) (-50) 50 (-50) 50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  have hi_eq : ∀ m : Fin net.numAntennas, m = i0 :=
    fun m ↦ Fin.ext (Nat.lt_one_iff.mp (hM_nat ▸ m.isLt))
  have hsum1 : ∀ f : Fin net.numPairs → ℝ, ∑ n : Fin net.numPairs, f n = f n0 := fun f ↦
    Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
      (fun h ↦ absurd (Finset.mem_univ n0) h)
  have hM : (net.numAntennas : ℝ) = 1 := by simp [hM_nat]
  have hN : (net.numPairs : ℝ) = 1 := by simp [hN_nat]
  obtain ⟨hwpt, hE', hgain0, hgain1, _⟩ := uavCounterexample_props 5 1 (1 / 10) (-50) 50 (-50) 50
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 0 0 (by norm_num)
  have hwpt_1 : wptHarvestedPower net 0 0 (1 / 2) wPU = 1 := by
    rw [hwpt]; norm_num
  have hE : totalEnergy net 0 0 (1 / 2) wPU = 13 / 2 := by
    rw [hE']; norm_num
  have hgain0_1 : beamformedGain net 0 0 q n0 0 = 1 := by rw [hgain0]; norm_num
  have hgain1_12 : beamformedGain net 0 0 q n0 1 = 1 / 2 := by rw [hgain1]; norm_num
  have hqn : ‖q n0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_eq_single i0 (fun m _ hm ↦ absurd (hi_eq m) hm)
      (fun h ↦ absurd (Finset.mem_univ i0) h) |>.trans ?_
    simp [q, uavCounterexampleQ, i0]
  have hT_gt : (1 : ℝ) / 2 < net.cycleTime := by change (1 : ℝ) / 2 < 1; norm_num
  have hfeas : IsFeasibleP1 net 0 0 (1 / 2) wPU q p α := by
    have hB : net.bandwidth = 1 := rfl
    have hmin : net.minRate = 1 / 10 := rfl
    have hPmax : net.perAntennaMaxPower = 10 := rfl
    refine ⟨fun _ ↦ zero_le_one, ?_, ⟨by norm_num, hT_gt⟩, fun n ↦ ?_, fun n ↦ ?_,
      ⟨by change (-50 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 50; norm_num⟩,
      ⟨by change (-50 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 50; norm_num⟩,
      fun _ _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num,
      fun _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num,
      fun _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num, ?_⟩
    · rw [hsum1, hwpt_1]
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ccSnr_apply, ← beamformedGain_apply, hgain0_1]
      have ha0 : α n0 0 = 1 / 2 := rfl
      have hp0 : p n0 = 1 := rfl
      rw [ha0, hp0]; norm_num
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge ?_
      rw [ceSinr_apply, ← beamformedGain_apply, hgain1_12]
      have ha0 : α n0 0 = 1 / 2 := rfl
      have ha1 : α n0 1 = 1 / 2 := rfl
      have hp0 : p n0 = 1 := rfl
      rw [ha0, ha1, hp0]; norm_num
    · rw [hsum1, hqn, hPmax]; change (1 : ℝ) * 1 ≤ 10; norm_num
  obtain ⟨hz0, hrad, hwPU_norm, hq_norm'⟩ :=
    uavCounterexample_standing 5 1 (1 / 10) (-50) 50 (-50) 50
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hgain_ord : ∀ m, beamformedGain net 0 0 q m 1 < beamformedGain net 0 0 q m 0 := by
    intro m; rw [hn_eq m, hgain0_1, hgain1_12]; norm_num
  have hbox_int : net.xMin < (0 : ℝ) ∧ (0 : ℝ) < net.xMax ∧
      net.yMin < (0 : ℝ) ∧ (0 : ℝ) < net.yMax :=
    ⟨by change (-50 : ℝ) < 0; norm_num, by change (0 : ℝ) < 50; norm_num,
      by change (-50 : ℝ) < 0; norm_num, by change (0 : ℝ) < 50; norm_num⟩
  refine ⟨net, 1 / 2, wPU, q, p, α, n0, 0, 0, 0, 0, 0, 0, by norm_num, hT_gt, rfl,
    by change (0 : ℝ) < 1 / 10; norm_num, hz0, hrad, hwPU_norm, hq_norm', hgain_ord,
    hbox_int, ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, hfeas, ?_⟩
  have hlag_eq : (fun x ↦ uavLagrangianPrinted net (1 / 2) wPU q p α x 0 0 0 0 0) =
      fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α := by
    ext x; rw [uavLagrangianPrinted_apply]; ring
  have hd_pos : ∀ k : Fin 2, 0 < distUser net 0 0 n0 k := fun k ↦
    distUser_pos net 0 0 n0 k (by fin_cases k <;> simp [net, uavCounterexampleNet])
  have hd_all : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 < distUser net 0 0 n k :=
    fun n k ↦ hn_eq n ▸ hd_pos k
  have hα_nonneg : ∀ (n : Fin net.numPairs) (k : Fin 2), 0 ≤ α n k :=
    fun _ _ ↦ by dsimp [α, uavCounterexampleAlpha]; norm_num
  have hderiv := hasDerivAt_energyEfficiency_x_of_one_antenna net hM_nat 0 0 (1 / 2) wPU q p α
    (by norm_num) hT_gt (fun _ ↦ zero_le_one) hα_nonneg hd_all
  refine ⟨deriv (fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α) 0, ?_, ?_⟩
  · rw [hlag_eq]
    exact hderiv.differentiableAt.hasDerivAt
  have hdistPB_sq : distPB net 0 0 ^ 2 = 5 := by
    rw [distPB_sq_eq]; change (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 + 1 ^ 2 = 5; norm_num
  have hdistPB_pos : 0 < distPB net 0 0 := distPB_pos net 0 0
  have hdistPB_pow2 : distPB net 0 0 ^ (2 : ℝ) = 5 := by
    conv_lhs => rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hdistPB_sq
  have hdistPB_neg4 : distPB net 0 0 ^ (-(4 : ℝ)) = 1 / 25 := by
    rw [show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hdistPB_pos.le,
      Real.rpow_natCast, show distPB net 0 0 ^ 4 = (distPB net 0 0 ^ 2) ^ 2 by ring, hdistPB_sq]
    norm_num
  have hdist0_sq : distUser net 0 0 n0 0 ^ 2 = 1 := by
    rw [distUser_sq_eq]; change (0 - 0 : ℝ) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 1; norm_num
  have hdist0_neg4 : distUser net 0 0 n0 0 ^ (-(4 : ℝ)) = 1 := by
    rw [show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hd_pos 0).le,
      Real.rpow_natCast, show distUser net 0 0 n0 0 ^ 4 = (distUser net 0 0 n0 0 ^ 2) ^ 2 by ring,
      hdist0_sq]
    norm_num
  have hdist1_sq : distUser net 0 0 n0 1 ^ 2 = 2 := by
    rw [distUser_sq_eq]; change (0 - (-1) : ℝ) ^ 2 + (0 - 0) ^ 2 + (1 - 0) ^ 2 = 2; norm_num
  have hdist1_pow2 : distUser net 0 0 n0 1 ^ (2 : ℝ) = 2 := by
    conv_lhs => rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact hdist1_sq
  have hdist1_neg4 : distUser net 0 0 n0 1 ^ (-(4 : ℝ)) = 1 / 4 := by
    rw [show -(4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hd_pos 1).le,
      Real.rpow_natCast, show distUser net 0 0 n0 1 ^ 4 = (distUser net 0 0 n0 1 ^ 2) ^ 2 by ring,
      hdist1_sq]
    norm_num
  have ha0 : α n0 0 = 1 / 2 := rfl
  have ha1 : α n0 1 = 1 / 2 := rfl
  have hR : sumThroughput net 0 0 (1 / 2) q p α = Real.log (9 / 5) / (2 * Real.log 2) := by
    rw [sumThroughput_apply]
    have hsum : (∑ n : Fin net.numPairs,
        (userRate net.bandwidth (ccSnr net 0 0 q p α n) +
          userRate net.bandwidth (ceSinr net 0 0 q p α n))) =
        userRate net.bandwidth (ccSnr net 0 0 q p α n0) +
          userRate net.bandwidth (ceSinr net 0 0 q p α n0) :=
      Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h)
    rw [hsum, userRate_apply, userRate_apply, ccSnr_apply, ceSinr_apply,
      ← beamformedGain_apply, ← beamformedGain_apply, hgain0_1, hgain1_12]
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hp0 : p n0 = 1 := rfl
    rw [hT, hB, hp0, ha0, ha1, Real.logb, Real.logb]
    have h1 : (1 : ℝ) + 1 / 2 * 1 * 1 = 3 / 2 := by norm_num
    have h2 : (1 : ℝ) + 1 / 2 * 1 * (1 / 2) / (1 + 1 / 2 * 1 * (1 / 2)) = 6 / 5 := by norm_num
    rw [h1, h2, one_mul, one_mul, ← add_div, ← Real.log_mul (by norm_num) (by norm_num),
      show (3 / 2 : ℝ) * (6 / 5) = 9 / 5 by norm_num]
    ring
  have hderiv_val : deriv (fun x ↦ energyEfficiency net x 0 (1 / 2) wPU q p α) 0 =
      ((-(1 / 15 : ℝ) / Real.log 2) * (13 / 2) -
        (Real.log (9 / 5) / (2 * Real.log 2)) * (4 / 5)) / (13 / 2) ^ 2 := by
    rw [hderiv.deriv, sumThroughputDeriv_apply, hE, hR]
    have hi0_eq : (⟨0, net.numAntennas_pos⟩ : Fin net.numAntennas) = i0 := rfl
    have hqni : ‖q n0 i0‖ ^ 2 = 1 := by simp [q, uavCounterexampleQ, i0]
    have hwn : ‖wPU i0‖ ^ 2 = 1 := by simp [wPU, uavCounterexampleWPU, i0]
    have hpow0 : distUser net 0 0 n0 0 ^ (-net.pathLossExp - 2) = 1 := by
      have hexp : net.pathLossExp = 2 := rfl
      rw [hexp, show (-(2 : ℝ) - 2) = -(4 : ℝ) by norm_num, hdist0_neg4]
    have hpow1 : distUser net 0 0 n0 1 ^ (-net.pathLossExp - 2) = 1 / 4 := by
      have hexp : net.pathLossExp = 2 := rfl
      rw [hexp, show (-(2 : ℝ) - 2) = -(4 : ℝ) by norm_num, hdist1_neg4]
    have hpowpb : distPB net 0 0 ^ (-net.pathLossExp - 2) = 1 / 25 := by
      have hexp : net.pathLossExp = 2 := rfl
      rw [hexp, show (-(2 : ℝ) - 2) = -(4 : ℝ) by norm_num, hdistPB_neg4]
    have hx0 : net.userPos n0 0 0 = 0 := rfl
    have hx1 : net.userPos n0 1 0 = -1 := rfl
    have hxb : net.beaconX = 2 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    have href : net.refPathLoss = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = 5 := rfl
    have hxi : net.harvestEff = 1 := rfl
    have hp0 : p n0 = 1 := rfl
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    have hsum : (∑ n : Fin net.numPairs,
        (net.bandwidth * (α n 0 * p n *
          (-net.pathLossExp * net.refPathLoss * (0 - net.userPos n 0 0) *
            distUser net 0 0 n 0 ^ (-net.pathLossExp - 2) *
            ‖q n ⟨0, net.numAntennas_pos⟩‖ ^ 2)) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net 0 0 q n 0)) +
          net.bandwidth * (α n 1 * p n *
            (-net.pathLossExp * net.refPathLoss * (0 - net.userPos n 1 0) *
              distUser net 0 0 n 1 ^ (-net.pathLossExp - 2) *
              ‖q n ⟨0, net.numAntennas_pos⟩‖ ^ 2)) /
            (Real.log 2 * (1 + α n 0 * p n * beamformedGain net 0 0 q n 1 +
                α n 1 * p n * beamformedGain net 0 0 q n 1) *
              (1 + α n 0 * p n * beamformedGain net 0 0 q n 1)))) =
        -(2 / 15 : ℝ) / Real.log 2 := by
      refine (Finset.sum_eq_single n0 (fun n _ hn ↦ absurd (hn_eq n) hn)
        (fun h ↦ absurd (Finset.mem_univ n0) h)).trans ?_
      rw [hi0_eq, hgain0_1, hgain1_12, hpow0, hpow1, hx0, hx1, hexp, href, hB, hp0, ha0, ha1, hqni]
      field_simp; ring
    rw [hsum, hi0_eq, hpowpb, hxb, hexp, href, hT, hP, hxi, hwn]
    ring
  have hprinted_val : uavLagrangianDerivPrintedX net (1 / 2) wPU q q p α n0 0 0 0 0 =
      -(2 : ℝ) * (Real.log (8 / 3) / Real.log 2) / 405 -
        (5 : ℝ) / (864 * Real.log 2) := by
    rw [uavLagrangianDerivPrintedX_def]
    have hB : net.bandwidth = 1 := rfl
    have hT : net.cycleTime = 1 := rfl
    have hβ : net.pathLossExp = 2 := rfl
    have hβ₀ : net.refPathLoss = 1 := rfl
    have hp0 : p n0 = 1 := rfl
    have hxb : net.beaconX = 2 := rfl
    have hx0 : net.userPos n0 0 0 = 0 := rfl
    have hx1 : net.userPos n0 1 0 = -1 := rfl
    have hP : net.beaconPower = 5 := rfl
    have hxi : net.harvestEff = 1 := rfl
    have hpa : net.rfChainPower = 1 := rfl
    have hpu : net.userCircuitPower = 1 := rfl
    have hp0_rw : net.rotaryWing.p0 = 1 := rfl
    have hpi_rw : net.rotaryWing.pi = 1 := rfl
    have hwpt_rx_sq :
        ‖(WithLp.toLp 2 ((wptChannelMatrix net 0 0).mulVec wPU.ofLp) :
          EuclideanSpace ℂ (Fin net.numAntennas))‖ ^ 2 = 1 / 5 := by
      have hwpt' := hwpt_1
      rw [wptHarvestedPower_apply, hT, hP, hxi,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hwpt'
      linarith
    have hdist0_pow2 : distUser net 0 0 n0 0 ^ (2 : ℝ) = 1 := by
      conv_lhs => rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact hdist0_sq
    have hdist0_pow4 : distUser net 0 0 n0 0 ^ (4 : ℝ) = 1 := by
      conv_lhs => rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show distUser net 0 0 n0 0 ^ 4 = (distUser net 0 0 n0 0 ^ 2) ^ 2 by ring, hdist0_sq]
      norm_num
    have hdist1_pow3 : distUser net 0 0 n0 1 ^ (3 : ℝ) = 2 * distUser net 0 0 n0 1 := by
      conv_lhs => rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show distUser net 0 0 n0 1 ^ 3 =
        distUser net 0 0 n0 1 ^ 2 * distUser net 0 0 n0 1 by ring, hdist1_sq]
    have hdistPB_pow4 : distPB net 0 0 ^ (4 : ℝ) = 25 := by
      conv_lhs => rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [show distPB net 0 0 ^ 4 = (distPB net 0 0 ^ 2) ^ 2 by ring, hdistPB_sq]
      norm_num
    have h4 : (2 : ℝ) + 2 = 4 := by norm_num
    have h3 : (2 : ℝ) + 1 = 3 := by norm_num
    rw [sq_norm_ulaSteeringVec net.numAntennas_pos,
      sq_norm_ulaSteeringVec net.numAntennas_pos, hwpt_rx_sq]
    simp only [hM, hN, hB, hT, hβ, hβ₀, ha0, ha1, hp0, hxb, hx0, hx1, hP, hxi, hpa, hpu,
      hp0_rw, hpi_rw, hqn]
    rw [hdist0_pow2, hdist1_pow2, hdistPB_pow2, h4, h3,
      hdist1_pow3, hdistPB_pow4, hdist0_pow4]
    have hd1ne : distUser net 0 0 n0 1 ≠ 0 := (hd_pos 1).ne'
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp
    rw [hdist1_sq]
    norm_num
    ring
  rw [hderiv_val, hprinted_val]
  intro heq
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hmul := congrArg (· * Real.log 2) heq
  have hlhs_eq : ((-(1 / 15 : ℝ) / Real.log 2) * (13 / 2) -
      (Real.log (9 / 5) / (2 * Real.log 2)) * (4 / 5)) / (13 / 2) ^ 2 * Real.log 2 =
      -(2 : ℝ) / 195 - (8 : ℝ) / 845 * Real.log (9 / 5) := by
    field_simp; ring
  have hrhs_eq : (-(2 : ℝ) * (Real.log (8 / 3) / Real.log 2) / 405 -
      (5 : ℝ) / (864 * Real.log 2)) * Real.log 2 =
      -(2 : ℝ) / 405 * Real.log (8 / 3) - (5 : ℝ) / 864 := by
    field_simp
  rw [hlhs_eq, hrhs_eq] at hmul
  have hlog95_gt : (1 : ℝ) / 2 < Real.log (9 / 5) := by
    have h_inv : (3 : ℝ) / 4 ≤ (Real.exp (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    have hexp_14 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h_inv
      rw [inv_inv] at h
      norm_num at h
      exact h
    have hexp_12 : Real.exp (1 / 2 : ℝ) < 9 / 5 := by
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le hexp_14 2
      rw [← Real.exp_nat_mul] at hpow
      have h12 : ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 := by norm_num
      rw [h12] at hpow
      linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_12
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog43_le : Real.log (4 / 3) ≤ 1 / 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have hlog83_le : Real.log (8 / 3) ≤ 4 / 3 := by
    have hmul83 : (8 : ℝ) / 3 = 2 * (4 / 3) := by norm_num
    rw [hmul83, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  linarith

end SectionIIICCounterexamples

end Papers.arxiv_2204_09350

end
