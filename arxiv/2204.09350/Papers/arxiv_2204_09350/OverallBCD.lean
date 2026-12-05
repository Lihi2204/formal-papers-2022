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

public import Papers.arxiv_2204_09350.OverallBCDSteps

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Section III-D & Appendix C: Overall Block Coordinate Descent Convergence

Formalization of uniform energy-efficiency upper bounds over the $\mathbf{P1}$ feasible region,
Weierstrass attainment of the three block updates (`IsOptimalAlphaBlockP1`, `IsOptimalP4Exact`,
`IsOptimalPlacementBlockP1`), the recursive Algorithm 4 (`algorithm4`) block-coordinate-descent
trajectory, monotone bounded convergence of $\Xi_{\mathrm{EE}}^{(r)}$, convergence of the
fractional energy-efficiency increase to $0$ (ensuring termination of the `until` stopping rule for
every $\varpi > 0$), and concrete 10-pair, 16-antenna instantiation on `tableNomaNetwork`
(`arXiv:2204.09350v1`, Section III-D and Appendix C).

## Main declarations

* `Papers.arxiv_2204_09350.minTotalEnergy`, `Papers.arxiv_2204_09350.pairMaxSnr`,
  `Papers.arxiv_2204_09350.eeUniformUpperBound`: static energy floor, per-user Cauchy–Schwarz
  SNR ceiling, and uniform energy-efficiency upper bound across all $\mathbf{P1}$-feasible states.
* `Papers.arxiv_2204_09350.energyEfficiency_le_uniformBound_of_isFeasibleP1`: proof that
  $\Xi_{\mathrm{EE}} \le \mathrm{eeUniformUpperBound}(\mathrm{net})$ on every `IsFeasibleP1` point
  when $z_{n,k} < h$.
* `Papers.arxiv_2204_09350.exists_isOptimalAlphaBlockP1`,
  `Papers.arxiv_2204_09350.exists_isOptimalP4Exact`,
  `Papers.arxiv_2204_09350.exists_isOptimalPlacementBlockP1`,
  `Papers.arxiv_2204_09350.exists_isAlgorithm4Step`: Weierstrass attainment of each coordinate
  block update and of one full Algorithm 4 iteration.
* `Papers.arxiv_2204_09350.Algorithm4Iterate`, `Papers.arxiv_2204_09350.algorithm4Seq`,
  `Papers.arxiv_2204_09350.tendsto_algorithm4_energyEfficiency`,
  `Papers.arxiv_2204_09350.algorithm4FractionalIncrease`,
  `Papers.arxiv_2204_09350.exists_algorithm4_stopping_step`,
  `Papers.arxiv_2204_09350.exists_algorithm4_tableNomaNetwork`: global convergence and stopping
  guarantees for Algorithm 4 (`algorithm4`), instantiated on `tableNomaNetwork`.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-D (`ll. 824–858`, Algorithm 4 `algorithm4`): `Algorithm4Iterate`, `algorithm4Seq`,
    `algorithm4FractionalIncrease`, `exists_algorithm4_stopping_step`.
  * Appendix C (`ll. 1160–1210`, `EQ:AP4-final` & convergence claim):
    `energyEfficiency_le_uniformBound_of_isFeasibleP1`, `tendsto_algorithm4_energyEfficiency`,
    `exists_algorithm4_tableNomaNetwork`.

## Formalization Notes

* **Appendix C (`l. 1208`)**: Appendix C concludes convergence of $\Xi_{\mathrm{EE}}^{(r)}$ solely
  from nondecreasing monotonicity (`EQ:AP4-final`) without establishing an upper bound on
  $\Xi_{\mathrm{EE}}$ over the feasible set; `energyEfficiency_le_uniformBound_of_isFeasibleP1`
  supplies the required uniform upper bound under $z_{n,k} < h$.
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section UniformEnergyEfficiencyBound

/-- Baseline circuit and hovering energy floor
$(M P_a + P_{\mathrm{prop}}(0) + 2 N P_{\mathrm{user}}) T > 0$ independent of $(x_0, y_0, \tau,
\mathbf{w}_{PU})$. -/
noncomputable def minTotalEnergy (net : NomaNetwork) : ℝ :=
  ((net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0 +
    2 * (net.numPairs : ℝ) * net.userCircuitPower) * net.cycleTime

/-- Definitional equation for `Papers.arxiv_2204_09350.minTotalEnergy`. -/
theorem minTotalEnergy_def (net : NomaNetwork) :
    minTotalEnergy net =
      ((net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0 +
        2 * (net.numPairs : ℝ) * net.userCircuitPower) * net.cycleTime :=
  rfl

@[simp, grind =]
theorem minTotalEnergy_apply (net : NomaNetwork) :
    minTotalEnergy net =
      ((net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0 +
        2 * (net.numPairs : ℝ) * net.userCircuitPower) * net.cycleTime :=
  rfl

/-- Strict positivity $0 < \mathrm{minTotalEnergy}(\mathrm{net})$. -/
theorem minTotalEnergy_pos (net : NomaNetwork) : 0 < minTotalEnergy net := by
  rw [minTotalEnergy_apply, propulsionPower_zero]
  have hM : 0 < (net.numAntennas : ℝ) := Nat.cast_pos.mpr net.numAntennas_pos
  have hN : 0 < (net.numPairs : ℝ) := Nat.cast_pos.mpr net.numPairs_pos
  have hp0 := net.rotaryWing.p0_pos
  have hpi := net.rotaryWing.pi_pos
  have hrf := net.rfChainPower_pos
  have huc := net.userCircuitPower_pos
  have hT := net.cycleTime_pos
  positivity

/-- Uniform positive lower bound $\mathrm{minTotalEnergy}(\mathrm{net}) \le E_{\mathrm{sum}}$
whenever $0 \le \tau < T$. -/
theorem minTotalEnergy_le_totalEnergy (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (hτ0 : 0 ≤ τ) (hτT : τ < net.cycleTime) :
    minTotalEnergy net ≤ totalEnergy net x₀ y₀ τ wPU := by
  rw [minTotalEnergy_apply, totalEnergy_apply, uavHoverPower_apply]
  have hwpt : 0 ≤ wptHarvestedPower net x₀ y₀ τ wPU := by
    rw [wptHarvestedPower_apply]
    have hT : 0 < net.cycleTime - τ := sub_pos.mpr hτT
    have hb := net.beaconPower_pos
    have hxi := net.harvestEff_pos
    positivity
  have htau_term : 0 ≤ (net.numAntennas : ℝ) * net.rfChainPower * τ := by
    have hrf := net.rfChainPower_pos
    positivity
  have hT := net.cycleTime_pos
  nlinarith

/-- Per-user Cauchy–Schwarz and vertical-clearance SNR ceiling
$P_{\max} M \beta_0 (h - z_{n,k})^{-\beta}$. -/
noncomputable def pairMaxSnr (net : NomaNetwork) (n : Fin net.numPairs) (k : Fin 2) : ℝ :=
  net.perAntennaMaxPower * (net.numAntennas : ℝ) *
    (net.refPathLoss * (net.altitude - net.userPos n k 2) ^ (-net.pathLossExp))

/-- Definitional equation for `Papers.arxiv_2204_09350.pairMaxSnr`. -/
theorem pairMaxSnr_def (net : NomaNetwork) (n : Fin net.numPairs) (k : Fin 2) :
    pairMaxSnr net n k =
      net.perAntennaMaxPower * (net.numAntennas : ℝ) *
        (net.refPathLoss * (net.altitude - net.userPos n k 2) ^ (-net.pathLossExp)) :=
  rfl

@[simp, grind =]
theorem pairMaxSnr_apply (net : NomaNetwork) (n : Fin net.numPairs) (k : Fin 2) :
    pairMaxSnr net n k =
      net.perAntennaMaxPower * (net.numAntennas : ℝ) *
        (net.refPathLoss * (net.altitude - net.userPos n k 2) ^ (-net.pathLossExp)) :=
  rfl

/-- Nonnegativity of `pairMaxSnr` whenever $z_{n,k} < h$. -/
theorem pairMaxSnr_nonneg (net : NomaNetwork) (n : Fin net.numPairs) (k : Fin 2)
    (hz : net.userPos n k 2 < net.altitude) :
    0 ≤ pairMaxSnr net n k := by
  rw [pairMaxSnr_apply]
  have hsub : 0 < net.altitude - net.userPos n k 2 := sub_pos.mpr hz
  have hP := net.perAntennaMaxPower_pos
  have href := net.refPathLoss_pos
  positivity

/-- Uniform upper bound on system energy efficiency $\Xi_{\mathrm{EE}}$ across all
$\mathbf{P1}$-feasible configurations. -/
noncomputable def eeUniformUpperBound (net : NomaNetwork) : ℝ :=
  (net.cycleTime * net.bandwidth *
    ∑ n : Fin net.numPairs,
      (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
    minTotalEnergy net

/-- Definitional equation for `Papers.arxiv_2204_09350.eeUniformUpperBound`. -/
theorem eeUniformUpperBound_def (net : NomaNetwork) :
    eeUniformUpperBound net =
      (net.cycleTime * net.bandwidth *
        ∑ n : Fin net.numPairs,
          (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
        minTotalEnergy net :=
  rfl

@[simp, grind =]
theorem eeUniformUpperBound_apply (net : NomaNetwork) :
    eeUniformUpperBound net =
      (net.cycleTime * net.bandwidth *
        ∑ n : Fin net.numPairs,
          (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
        minTotalEnergy net :=
  rfl

private lemma power_mul_gain_le_pairMaxSnr (net : NomaNetwork) (x₀ y₀ : ℝ)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (n : Fin net.numPairs) (k : Fin 2)
    (hz : net.userPos n k 2 < net.altitude)
    (hp : ∀ m, 0 ≤ p m)
    (hpac : ∑ m : Fin net.numPairs, p m * ‖q m‖ ^ 2 ≤ net.perAntennaMaxPower) :
    p n * beamformedGain net x₀ y₀ q n k ≤ pairMaxSnr net n k := by
  have hsub : 0 < net.altitude - net.userPos n k 2 := sub_pos.mpr hz
  have hd_pos : 0 < distUser net x₀ y₀ n k := distUser_pos net x₀ y₀ n k hz
  have hd_ge : net.altitude - net.userPos n k 2 ≤ distUser net x₀ y₀ n k := by
    have hsq : (net.altitude - net.userPos n k 2) ^ 2 ≤ distUser net x₀ y₀ n k ^ 2 := by
      rw [distUser_sq_eq]
      nlinarith [sq_nonneg (x₀ - net.userPos n k 0), sq_nonneg (y₀ - net.userPos n k 1)]
    nlinarith
  have hpl_le : pathLossUser net x₀ y₀ n k ≤
      net.refPathLoss * (net.altitude - net.userPos n k 2) ^ (-net.pathLossExp) := by
    rw [pathLossUser_apply]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hsub hd_ge (neg_nonpos.mpr net.pathLossExp_pos.le))
      net.refPathLoss_pos.le
  have hcs : beamformedGain net x₀ y₀ q n k ≤
      ((net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k) * ‖q n‖ ^ 2 := by
    rw [beamformedGain_apply]
    have h1 : ‖inner ℂ (userChannelVec net x₀ y₀ n k) (q n)‖ ≤
        ‖userChannelVec net x₀ y₀ n k‖ * ‖q n‖ := norm_inner_le_norm _ _
    have h2 : ‖inner ℂ (userChannelVec net x₀ y₀ n k) (q n)‖ ^ 2 ≤
        (‖userChannelVec net x₀ y₀ n k‖ * ‖q n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, sq_norm_userChannelVec net x₀ y₀ n k hd_pos] at h2
    exact h2
  have hpn_le : p n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower := by
    have hsingle : p n * ‖q n‖ ^ 2 ≤ ∑ m : Fin net.numPairs, p m * ‖q m‖ ^ 2 :=
      Finset.single_le_sum (f := fun m ↦ p m * ‖q m‖ ^ 2)
        (fun m _ ↦ mul_nonneg (hp m) (sq_nonneg _)) (Finset.mem_univ n)
    exact hsingle.trans hpac
  calc p n * beamformedGain net x₀ y₀ q n k
      ≤ p n * (((net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k) * ‖q n‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (hp n)
    _ = (p n * ‖q n‖ ^ 2) * (net.numAntennas : ℝ) * pathLossUser net x₀ y₀ n k := by ring
    _ ≤ net.perAntennaMaxPower * (net.numAntennas : ℝ) *
          (net.refPathLoss * (net.altitude - net.userPos n k 2) ^ (-net.pathLossExp)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hpn_le (Nat.cast_nonneg _)) hpl_le
          (pathLossUser_pos net x₀ y₀ n k hd_pos).le ?_
        have hP := net.perAntennaMaxPower_pos
        positivity
    _ = pairMaxSnr net n k := rfl

/-- Time-scaled upper bound on $\Xi_{\mathrm{EE}}$ over `IsFeasibleP3` showing that
$\Xi_{\mathrm{EE}}$ vanishes at least linearly in $(T - \tau)$ as $\tau \to T^-$. -/
theorem energyEfficiency_le_timeScaledBound_of_isFeasibleP3 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ) (p : Fin net.numPairs → ℝ)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hα0 : ∀ n k, 0 ≤ α n k) (hαsum : ∀ n, α n 0 + α n 1 = 1)
    (hFeas3 : IsFeasibleP3 net x₀ y₀ wPU q α p τ) :
    energyEfficiency net x₀ y₀ τ wPU q p α ≤
      (net.cycleTime - τ) *
        ((net.bandwidth *
          ∑ n : Fin net.numPairs,
            (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
          minTotalEnergy net) := by
  rcases hFeas3 with ⟨hp, _, ⟨hτ0, hτT⟩, _, _, hpac⟩
  have hα_le1 : ∀ n k, α n k ≤ 1 := by
    intro n k
    have hs := hαsum n
    have h0 := hα0 n 0
    have h1 := hα0 n 1
    fin_cases k
    · change α n 0 ≤ 1; linarith
    · change α n 1 ≤ 1; linarith
  have hsum_le : sumThroughput net x₀ y₀ τ q p α ≤
      (net.cycleTime - τ) *
        (net.bandwidth *
          ∑ n : Fin net.numPairs,
            (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) := by
    rw [sumThroughput_apply]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hτT.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [userRate_apply, userRate_apply, mul_add]
    refine add_le_add
      (mul_le_mul_of_nonneg_left ?_ net.bandwidth_pos.le)
      (mul_le_mul_of_nonneg_left ?_ net.bandwidth_pos.le)
    · rw [ccSnr_apply, ← beamformedGain_apply]
      have hpg := power_mul_gain_le_pairMaxSnr net x₀ y₀ q p n 0 (hz n 0) hp hpac
      have hle : α n 0 * p n * beamformedGain net x₀ y₀ q n 0 ≤ pairMaxSnr net n 0 := by
        calc α n 0 * p n * beamformedGain net x₀ y₀ q n 0
            = α n 0 * (p n * beamformedGain net x₀ y₀ q n 0) := by ring
          _ ≤ 1 * pairMaxSnr net n 0 :=
              mul_le_mul (hα_le1 n 0) hpg
                (mul_nonneg (hp n) (beamformedGain_nonneg net x₀ y₀ q n 0)) zero_le_one
          _ = pairMaxSnr net n 0 := one_mul _
      have hnn : 0 ≤ α n 0 * p n * beamformedGain net x₀ y₀ q n 0 :=
        mul_nonneg (mul_nonneg (hα0 n 0) (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 0)
      exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    · rw [ceSinr_apply, ← beamformedGain_apply]
      have hpg := power_mul_gain_le_pairMaxSnr net x₀ y₀ q p n 1 (hz n 1) hp hpac
      have hnum_nn : 0 ≤ α n 1 * p n * beamformedGain net x₀ y₀ q n 1 :=
        mul_nonneg (mul_nonneg (hα0 n 1) (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 1)
      have hden_ge1 : 1 ≤ 1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1 :=
        le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (hα0 n 0) (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 1))
      have hdiv_le : (α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
          (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) ≤
          α n 1 * p n * beamformedGain net x₀ y₀ q n 1 :=
        div_le_self hnum_nn hden_ge1
      have hle : α n 1 * p n * beamformedGain net x₀ y₀ q n 1 ≤ pairMaxSnr net n 1 := by
        calc α n 1 * p n * beamformedGain net x₀ y₀ q n 1
            = α n 1 * (p n * beamformedGain net x₀ y₀ q n 1) := by ring
          _ ≤ 1 * pairMaxSnr net n 1 :=
              mul_le_mul (hα_le1 n 1) hpg
                (mul_nonneg (hp n) (beamformedGain_nonneg net x₀ y₀ q n 1)) zero_le_one
          _ = pairMaxSnr net n 1 := one_mul _
      have hdiv_nn : 0 ≤ (α n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
          (1 + α n 0 * p n * beamformedGain net x₀ y₀ q n 1) :=
        div_nonneg hnum_nn (by linarith)
      exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hE_min : 0 < minTotalEnergy net := minTotalEnergy_pos net
  have hE_le : minTotalEnergy net ≤ totalEnergy net x₀ y₀ τ wPU :=
    minTotalEnergy_le_totalEnergy net x₀ y₀ τ wPU hτ0 hτT
  have hnum_nn : 0 ≤ (net.cycleTime - τ) *
      (net.bandwidth *
        ∑ n : Fin net.numPairs,
          (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) := by
    refine mul_nonneg (sub_nonneg.mpr hτT.le) (mul_nonneg net.bandwidth_pos.le ?_)
    refine Finset.sum_nonneg fun n _ ↦ add_nonneg ?_ ?_
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 0 (hz n 0)))
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 1 (hz n 1)))
  rw [energyEfficiency_apply, ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right hsum_le (hE_min.trans_le hE_le).le).trans
    (div_le_div_of_nonneg_left hnum_nn hE_min hE_le)

/-- Uniform upper bound $\Xi_{\mathrm{EE}} \le \mathrm{eeUniformUpperBound}(\mathrm{net})$ across
all $\mathbf{P1}$-feasible configurations when $z_{n,k} < h$. -/
theorem energyEfficiency_le_uniformBound_of_isFeasibleP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    energyEfficiency net x₀ y₀ τ wPU q p α ≤ eeUniformUpperBound net := by
  have hts := energyEfficiency_le_timeScaledBound_of_isFeasibleP3 net x₀ y₀ τ wPU q α p hz
    hFeas.2.2.2.2.2.2.2.1 hFeas.2.2.2.2.2.2.2.2.1 hFeas.to_isFeasibleP3
  have hτ0 : 0 ≤ τ := hFeas.2.2.1.1
  have hC_nn : 0 ≤ (net.bandwidth *
      ∑ n : Fin net.numPairs,
        (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
      minTotalEnergy net := by
    refine div_nonneg (mul_nonneg net.bandwidth_pos.le ?_) (minTotalEnergy_pos net).le
    refine Finset.sum_nonneg fun n _ ↦ add_nonneg ?_ ?_
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 0 (hz n 0)))
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 1 (hz n 1)))
  refine hts.trans ?_
  rw [eeUniformUpperBound_apply, mul_assoc]
  exact (mul_le_mul_of_nonneg_right (sub_le_self net.cycleTime hτ0) hC_nn).trans_eq
    (mul_div_assoc _ _ _).symm

end UniformEnergyEfficiencyBound

section BlockAttainment

private lemma continuous_sum_finset {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isCompact_sep_of_isClosed_subtype {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {P : X → Prop}
    (hclosed : IsClosed { x : K | P x.1 }) :
    IsCompact { x ∈ K | P x } := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have himg : Subtype.val '' { x : K | P x.1 } = { x ∈ K | P x } := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [← himg]
  exact hclosed.isCompact.image continuous_subtype_val

/-- Strict positivity $0 < \Xi_{\mathrm{EE}}$ at any `IsFeasibleP3` point when $0 < R_{\min}$. -/
theorem energyEfficiency_pos_of_isFeasibleP3 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ) (p : Fin net.numPairs → ℝ)
    (hRmin : 0 < net.minRate)
    (hFeas3 : IsFeasibleP3 net x₀ y₀ wPU q α p τ) :
    0 < energyEfficiency net x₀ y₀ τ wPU q p α := by
  rcases hFeas3 with ⟨_, _, ⟨hτ0, hτT⟩, hcc, hce, _⟩
  rw [energyEfficiency_apply]
  refine div_pos ?_ (totalEnergy_pos net x₀ y₀ τ wPU hτ0 hτT)
  rw [sumThroughput_apply]
  refine mul_pos (sub_pos.mpr hτT) ?_
  refine Finset.sum_pos (fun n _ ↦ by linarith [hcc n, hce n])
    ⟨⟨0, net.numPairs_pos⟩, Finset.mem_univ _⟩

/-- Weierstrass attainment of an optimal intra-pair NOMA coefficient update
(`IsOptimalAlphaBlockP1`) from any $\mathbf{P1}$-feasible configuration. -/
theorem exists_isOptimalAlphaBlockP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    ∃ αNext : Fin net.numPairs → Fin 2 → ℝ,
      IsOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p αNext := by
  have hp : ∀ n, 0 ≤ p n := hFeas.1
  let K : Set (Fin net.numPairs → Fin 2 → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have ha_apply : ∀ (n : Fin net.numPairs) (k : Fin 2), Continuous (fun a : K ↦ a.1 n k) :=
    fun n k ↦ (continuous_apply k).comp ((continuous_apply n).comp continuous_subtype_val)
  have hcc_cont : ∀ n : Fin net.numPairs,
      Continuous (fun a : K ↦ userRate net.bandwidth (ccSnr net x₀ y₀ q p a.1 n)) := by
    intro n
    have hfun : (fun a : K ↦ userRate net.bandwidth (ccSnr net x₀ y₀ q p a.1 n)) =
        fun a : K ↦ net.bandwidth *
          (Real.log (1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 0) / Real.log 2) := by
      ext a
      rw [userRate_apply, ccSnr_apply, ← beamformedGain_apply, Real.logb]
    rw [hfun]
    have harg : Continuous (fun a : K ↦ 1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 0) :=
      continuous_const.add (((ha_apply n 0).mul continuous_const).mul continuous_const)
    refine continuous_const.mul ((Continuous.log harg fun a ↦ ?_).div_const _)
    have ha0 : 0 ≤ a.1 n 0 := (a.2 n trivial 0 trivial).1
    have hnn : 0 ≤ a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 0 :=
      mul_nonneg (mul_nonneg ha0 (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 0)
    linarith
  have hce_cont : ∀ n : Fin net.numPairs,
      Continuous (fun a : K ↦ userRate net.bandwidth (ceSinr net x₀ y₀ q p a.1 n)) := by
    intro n
    have hfun : (fun a : K ↦ userRate net.bandwidth (ceSinr net x₀ y₀ q p a.1 n)) =
        fun a : K ↦ net.bandwidth *
          (Real.log (1 + (a.1 n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
            (1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 1)) / Real.log 2) := by
      ext a
      rw [userRate_apply, ceSinr_apply, ← beamformedGain_apply, Real.logb]
    rw [hfun]
    have hden_ne : ∀ a : K, 1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 1 ≠ 0 := by
      intro a
      have ha0 : 0 ≤ a.1 n 0 := (a.2 n trivial 0 trivial).1
      have hnn : 0 ≤ a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 1 :=
        mul_nonneg (mul_nonneg ha0 (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 1)
      linarith
    have hdiv_cont : Continuous (fun a : K ↦
        (a.1 n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
          (1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 1)) :=
      (((ha_apply n 1).mul continuous_const).mul continuous_const).div
        (continuous_const.add (((ha_apply n 0).mul continuous_const).mul continuous_const)) hden_ne
    have harg : Continuous (fun a : K ↦
        1 + (a.1 n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
          (1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 1)) :=
      continuous_const.add hdiv_cont
    refine continuous_const.mul ((Continuous.log harg fun a ↦ ?_).div_const _)
    have ha0 : 0 ≤ a.1 n 0 := (a.2 n trivial 0 trivial).1
    have ha1 : 0 ≤ a.1 n 1 := (a.2 n trivial 1 trivial).1
    have hnn : 0 ≤ (a.1 n 1 * p n * beamformedGain net x₀ y₀ q n 1) /
        (1 + a.1 n 0 * p n * beamformedGain net x₀ y₀ q n 1) :=
      div_nonneg (mul_nonneg (mul_nonneg ha1 (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 1))
        (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg ha0 (hp n)) (beamformedGain_nonneg net x₀ y₀ q n 1)) |>.trans_lt'
          zero_lt_one).le
    linarith
  let S : Set (Fin net.numPairs → Fin 2 → ℝ) :=
    { α' ∈ K | IsFeasibleAlphaBlockP1 net x₀ y₀ q p α' }
  have hS_comp : IsCompact S := by
    refine isCompact_sep_of_isClosed_subtype hK_comp ?_
    have heq_set : { a : K | IsFeasibleAlphaBlockP1 net x₀ y₀ q p a.1 } =
        (⋂ n, { a : K | net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q p a.1 n) }) ∩
        (⋂ n, { a : K | net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q p a.1 n) }) ∩
        (⋂ n, ⋂ k, { a : K | 0 ≤ a.1 n k }) ∩
        (⋂ n, { a : K | a.1 n 0 + a.1 n 1 = 1 }) ∩
        (⋂ n, { a : K | a.1 n 0 ≤ a.1 n 1 }) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isFeasibleAlphaBlockP1_iff]
      tauto
    rw [heq_set]
    refine ((((isClosed_iInter fun n ↦ isClosed_le continuous_const (hcc_cont n)).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hce_cont n))).inter
      (isClosed_iInter fun n ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const (ha_apply n k))).inter
      (isClosed_iInter fun n ↦ isClosed_eq
        ((ha_apply n 0).add (ha_apply n 1)) continuous_const)).inter
      (isClosed_iInter fun n ↦ isClosed_le (ha_apply n 0) (ha_apply n 1))
  have hα_mem_K : ∀ α', IsFeasibleAlphaBlockP1 net x₀ y₀ q p α' → α' ∈ K := by
    intro α' hα' n _ k _
    have hsum := hα'.2.2.2.1 n
    have h0 := hα'.2.2.1 n 0
    have h1 := hα'.2.2.1 n 1
    fin_cases k
    · change α' n 0 ∈ Set.Icc 0 1; exact ⟨h0, by linarith⟩
    · change α' n 1 ∈ Set.Icc 0 1; exact ⟨h1, by linarith⟩
  have hα_mem_S : α ∈ S :=
    ⟨hα_mem_K α hFeas.to_isFeasibleAlphaBlockP1, hFeas.to_isFeasibleAlphaBlockP1⟩
  have hee_cont_K : Continuous (fun a : K ↦ energyEfficiency net x₀ y₀ τ wPU q p a.1) := by
    have hfun : (fun a : K ↦ energyEfficiency net x₀ y₀ τ wPU q p a.1) =
        fun a : K ↦ ((net.cycleTime - τ) *
          ∑ n : Fin net.numPairs,
            (userRate net.bandwidth (ccSnr net x₀ y₀ q p a.1 n) +
              userRate net.bandwidth (ceSinr net x₀ y₀ q p a.1 n))) /
          totalEnergy net x₀ y₀ τ wPU := by
      ext a
      rw [energyEfficiency_apply, sumThroughput_apply]
    rw [hfun]
    exact (continuous_const.mul
      (continuous_sum_finset _ fun n _ ↦ (hcc_cont n).add (hce_cont n))).div_const _
  have hee_cont_S : ContinuousOn (fun α' ↦ energyEfficiency net x₀ y₀ τ wPU q p α') S :=
    (continuousOn_iff_continuous_domRestrict.mpr hee_cont_K).mono fun _ h ↦ h.1
  obtain ⟨αNext, hmem, hmax⟩ := hS_comp.exists_isMaxOn ⟨α, hα_mem_S⟩ hee_cont_S
  exact ⟨αNext, hmem.2, fun α' hα' ↦ isMaxOn_iff.mp hmax α' ⟨hα_mem_K α' hα', hα'⟩⟩

/-- Weierstrass attainment of an optimal $(p, \tau)$ update (`IsOptimalP4Exact`) for the exact
$(T - \tau)$-scaled SCA subproblem when $0 < R_{\min}$ and $z_{n,k} < h$. -/
theorem exists_isOptimalP4Exact (net : NomaNetwork) (x₀ y₀ τRef : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (pRef : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hRmin : 0 < net.minRate)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hFeas : IsFeasibleP1 net x₀ y₀ τRef wPU q pRef α) :
    ∃ (pNext : Fin net.numPairs → ℝ) (τNext : ℝ),
      IsOptimalP4Exact net x₀ y₀ wPU q α pRef pNext τNext := by
  have hFeas3 : IsFeasibleP3 net x₀ y₀ wPU q α pRef τRef := hFeas.to_isFeasibleP3
  have hα0 : ∀ n k, 0 ≤ α n k := hFeas.2.2.2.2.2.2.2.1
  have hαsum : ∀ n, α n 0 + α n 1 = 1 := hFeas.2.2.2.2.2.2.2.2.1
  have hpRef : ∀ n, 0 ≤ pRef n := hFeas3.1
  have hτRef0 : 0 ≤ τRef := hFeas3.2.2.1.1
  have hτRefT : τRef < net.cycleTime := hFeas3.2.2.1.2
  let v₀ : ℝ := energyEfficiency net x₀ y₀ τRef wPU q pRef α
  have hv₀_pos : 0 < v₀ :=
    energyEfficiency_pos_of_isFeasibleP3 net x₀ y₀ τRef wPU q α pRef hRmin hFeas3
  let C₀ : ℝ := (net.bandwidth *
      ∑ n : Fin net.numPairs,
        (Real.logb 2 (1 + pairMaxSnr net n 0) + Real.logb 2 (1 + pairMaxSnr net n 1))) /
      minTotalEnergy net
  have hC₀_nn : 0 ≤ C₀ := by
    refine div_nonneg (mul_nonneg net.bandwidth_pos.le ?_) (minTotalEnergy_pos net).le
    refine Finset.sum_nonneg fun n _ ↦ add_nonneg ?_ ?_
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 0 (hz n 0)))
    · exact Real.logb_nonneg one_lt_two
        (le_add_of_nonneg_right (pairMaxSnr_nonneg net n 1 (hz n 1)))
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by linarith
  let τCut : ℝ := max τRef (net.cycleTime - v₀ / (2 * C))
  have hτRef_le : τRef ≤ τCut := le_max_left _ _
  have hτCut_lt : τCut < net.cycleTime := by
    refine max_lt hτRefT ?_
    have hdiv : 0 < v₀ / (2 * C) := div_pos hv₀_pos (by positivity)
    linarith
  let rxNormSq : ℝ :=
    ‖WithLp.toLp 2 ((wptChannelMatrix net x₀ y₀).mulVec wPU.ofLp)‖ ^ 2
  let pMax : ℝ := τCut * rxNormSq * net.beaconPower * net.harvestEff / (net.cycleTime - τCut)
  have hwpt_le_pMax : ∀ τ', 0 ≤ τ' → τ' ≤ τCut →
      wptHarvestedPower net x₀ y₀ τ' wPU ≤ pMax := by
    intro τ' _ hτ'le
    rw [wptHarvestedPower_apply]
    change τ' * rxNormSq * net.beaconPower * net.harvestEff / (net.cycleTime - τ') ≤ pMax
    have h1 : τ' * rxNormSq * net.beaconPower * net.harvestEff ≤
        τCut * rxNormSq * net.beaconPower * net.harvestEff := by
      have hb := net.beaconPower_pos
      have hxi := net.harvestEff_pos
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ'le (sq_nonneg _)) hb.le) hxi.le
    have h2 : 0 < net.cycleTime - τCut := sub_pos.mpr hτCut_lt
    have h3 : net.cycleTime - τCut ≤ net.cycleTime - τ' := by linarith
    have hnum_nn : 0 ≤ τCut * rxNormSq * net.beaconPower * net.harvestEff := by
      have hb := net.beaconPower_pos
      have hxi := net.harvestEff_pos
      have hτCut_nn : 0 ≤ τCut := hτRef0.trans hτRef_le
      positivity
    exact (div_le_div_of_nonneg_right h1 (h2.trans_le h3).le).trans
      (div_le_div_of_nonneg_left hnum_nn h2 h3)
  let K : Set ((Fin net.numPairs → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) pMax) ×ˢ Set.Icc (0 : ℝ) τCut
  have hK_comp : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hmem_K_of_feas : ∀ p' τ', IsFeasibleP3 net x₀ y₀ wPU q α p' τ' → τ' ≤ τCut →
      (p', τ') ∈ K := by
    intro p' τ' hf hle
    refine ⟨fun n _ ↦ ⟨hf.1 n, ?_⟩, ⟨hf.2.2.1.1, hle⟩⟩
    have hs : p' n ≤ ∑ m : Fin net.numPairs, p' m :=
      Finset.single_le_sum (fun m _ ↦ hf.1 m) (Finset.mem_univ n)
    exact hs.trans (hf.2.1.trans (hwpt_le_pMax τ' hf.2.2.1.1 hle))
  have hwpt_cont : Continuous (fun z : K ↦ wptHarvestedPower net x₀ y₀ z.1.2 wPU) := by
    have hτ_cont : Continuous (fun z : K ↦ z.1.2) := continuous_snd.comp continuous_subtype_val
    have hfun : (fun z : K ↦ wptHarvestedPower net x₀ y₀ z.1.2 wPU) =
        fun z : K ↦ z.1.2 * rxNormSq * net.beaconPower * net.harvestEff /
          (net.cycleTime - z.1.2) := by
      ext z; rfl
    rw [hfun]
    refine (((hτ_cont.mul continuous_const).mul continuous_const).mul continuous_const).div
      (continuous_const.sub hτ_cont) fun z ↦ ?_
    have hz_le : z.1.2 ≤ τCut := z.2.2.2
    linarith
  have hE_cont : Continuous (fun z : K ↦ totalEnergy net x₀ y₀ z.1.2 wPU) := by
    have hτ_cont : Continuous (fun z : K ↦ z.1.2) := continuous_snd.comp continuous_subtype_val
    have hfun : (fun z : K ↦ totalEnergy net x₀ y₀ z.1.2 wPU) =
        fun z : K ↦ (net.numAntennas : ℝ) * net.rfChainPower * z.1.2 +
          (wptHarvestedPower net x₀ y₀ z.1.2 wPU +
            (net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0) *
            net.cycleTime +
          2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime := by
      ext z
      rw [totalEnergy_apply, uavHoverPower_apply]
    rw [hfun]
    exact (((continuous_const.mul hτ_cont).add
      (((hwpt_cont.add continuous_const).add continuous_const).mul continuous_const)).add
      continuous_const)
  have hE_ne : ∀ z : K, totalEnergy net x₀ y₀ z.1.2 wPU ≠ 0 := fun z ↦
    (totalEnergy_pos net x₀ y₀ z.1.2 wPU z.2.2.1 (z.2.2.2.trans_lt hτCut_lt)).ne'
  have hp_apply : ∀ n, Continuous (fun z : K ↦ z.1.1 n) := fun n ↦
    (continuous_apply n).comp (continuous_fst.comp continuous_subtype_val)
  have hcc_cont : ∀ n : Fin net.numPairs,
      Continuous (fun z : K ↦ userRate net.bandwidth (ccSnr net x₀ y₀ q z.1.1 α n)) := by
    intro n
    have hfun : (fun z : K ↦ userRate net.bandwidth (ccSnr net x₀ y₀ q z.1.1 α n)) =
        fun z : K ↦ net.bandwidth *
          (Real.log (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0) / Real.log 2) := by
      ext z
      rw [userRate_apply, ccSnr_apply, ← beamformedGain_apply, Real.logb]
    rw [hfun]
    have harg : Continuous (fun z : K ↦ 1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0) :=
      continuous_const.add ((continuous_const.mul (hp_apply n)).mul continuous_const)
    refine continuous_const.mul ((Continuous.log harg fun z ↦ ?_).div_const _)
    have hpz : 0 ≤ z.1.1 n := (z.2.1 n trivial).1
    have hnn : 0 ≤ α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0 :=
      mul_nonneg (mul_nonneg (hα0 n 0) hpz) (beamformedGain_nonneg net x₀ y₀ q n 0)
    linarith
  have hce_cont : ∀ n : Fin net.numPairs,
      Continuous (fun z : K ↦ userRate net.bandwidth (ceSinr net x₀ y₀ q z.1.1 α n)) := by
    intro n
    have hfun : (fun z : K ↦ userRate net.bandwidth (ceSinr net x₀ y₀ q z.1.1 α n)) =
        fun z : K ↦ net.bandwidth *
          (Real.log (1 + (α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) /
            (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) / Real.log 2) := by
      ext z
      rw [userRate_apply, ceSinr_apply, ← beamformedGain_apply, Real.logb]
    rw [hfun]
    have hden_ne : ∀ z : K, 1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 ≠ 0 := by
      intro z
      have hpz : 0 ≤ z.1.1 n := (z.2.1 n trivial).1
      have hnn : 0 ≤ α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 :=
        mul_nonneg (mul_nonneg (hα0 n 0) hpz) (beamformedGain_nonneg net x₀ y₀ q n 1)
      linarith
    have hdiv_cont : Continuous (fun z : K ↦
        (α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) /
          (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) :=
      ((continuous_const.mul (hp_apply n)).mul continuous_const).div
        (continuous_const.add ((continuous_const.mul (hp_apply n)).mul continuous_const)) hden_ne
    have harg : Continuous (fun z : K ↦
        1 + (α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) /
          (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) :=
      continuous_const.add hdiv_cont
    refine continuous_const.mul ((Continuous.log harg fun z ↦ ?_).div_const _)
    have hpz : 0 ≤ z.1.1 n := (z.2.1 n trivial).1
    have hnn : 0 ≤ (α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) /
        (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) :=
      div_nonneg (mul_nonneg (mul_nonneg (hα0 n 1) hpz) (beamformedGain_nonneg net x₀ y₀ q n 1))
        (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (hα0 n 0) hpz) (beamformedGain_nonneg net x₀ y₀ q n 1))
          |>.trans_lt' zero_lt_one).le
    linarith
  let S : Set ((Fin net.numPairs → ℝ) × ℝ) :=
    { pt ∈ K | IsFeasibleP3 net x₀ y₀ wPU q α pt.1 pt.2 }
  have hS_comp : IsCompact S := by
    refine isCompact_sep_of_isClosed_subtype hK_comp ?_
    have heq_set : { z : K | IsFeasibleP3 net x₀ y₀ wPU q α z.1.1 z.1.2 } =
        (⋂ n, { z : K | 0 ≤ z.1.1 n }) ∩
        { z : K | ∑ n : Fin net.numPairs, z.1.1 n ≤ wptHarvestedPower net x₀ y₀ z.1.2 wPU } ∩
        (⋂ n, { z : K | net.minRate ≤ userRate net.bandwidth (ccSnr net x₀ y₀ q z.1.1 α n) }) ∩
        (⋂ n, { z : K | net.minRate ≤ userRate net.bandwidth (ceSinr net x₀ y₀ q z.1.1 α n) }) ∩
        { z : K | ∑ n : Fin net.numPairs, z.1.1 n * ‖q n‖ ^ 2 ≤ net.perAntennaMaxPower } := by
      ext z
      have hτz : 0 ≤ z.1.2 ∧ z.1.2 < net.cycleTime :=
        ⟨z.2.2.1, z.2.2.2.trans_lt hτCut_lt⟩
      simp only [isFeasibleP3_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hτz,
        true_and]
      tauto
    rw [heq_set]
    refine ((((isClosed_iInter fun n ↦ isClosed_le continuous_const (hp_apply n)).inter
      (isClosed_le (continuous_sum_finset _ fun n _ ↦ hp_apply n) hwpt_cont)).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hcc_cont n))).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hce_cont n))).inter
      (isClosed_le (continuous_sum_finset _ fun n _ ↦ (hp_apply n).mul continuous_const)
        continuous_const)
  have href_mem_S : (pRef, τRef) ∈ S := ⟨hmem_K_of_feas pRef τRef hFeas3 hτRef_le, hFeas3⟩
  have hmaj_cont_K : Continuous
      (fun z : K ↦ scaMajorantP4Exact net x₀ y₀ wPU q α pRef z.1.1 z.1.2) := by
    have hτ_cont : Continuous (fun z : K ↦ z.1.2) := continuous_snd.comp continuous_subtype_val
    have hlog1 : ∀ n, Continuous (fun z : K ↦
        Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0)) := by
      intro n
      have hf : (fun z : K ↦ Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0)) =
          fun z : K ↦
            Real.log (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0) / Real.log 2 :=
        funext fun _ ↦ rfl
      rw [hf]
      have harg : Continuous (fun z : K ↦ 1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0) :=
        continuous_const.add ((continuous_const.mul (hp_apply n)).mul continuous_const)
      refine (Continuous.log harg fun z ↦ ?_).div_const _
      have hpz : 0 ≤ z.1.1 n := (z.2.1 n trivial).1
      have hnn : 0 ≤ α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0 :=
        mul_nonneg (mul_nonneg (hα0 n 0) hpz) (beamformedGain_nonneg net x₀ y₀ q n 0)
      linarith
    have hlog2 : ∀ n, Continuous (fun z : K ↦
        Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 +
          α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) := by
      intro n
      have hf : (fun z : K ↦ Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 +
            α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) =
          fun z : K ↦ Real.log (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 +
            α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) / Real.log 2 :=
        funext fun _ ↦ rfl
      rw [hf]
      have harg : Continuous (fun z : K ↦
          1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 +
            α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1) :=
        (continuous_const.add ((continuous_const.mul (hp_apply n)).mul continuous_const)).add
          ((continuous_const.mul (hp_apply n)).mul continuous_const)
      refine (Continuous.log harg fun z ↦ ?_).div_const _
      have hpz : 0 ≤ z.1.1 n := (z.2.1 n trivial).1
      have hnn0 : 0 ≤ α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 :=
        mul_nonneg (mul_nonneg (hα0 n 0) hpz) (beamformedGain_nonneg net x₀ y₀ q n 1)
      have hnn1 : 0 ≤ α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 :=
        mul_nonneg (mul_nonneg (hα0 n 1) hpz) (beamformedGain_nonneg net x₀ y₀ q n 1)
      linarith
    have hfun : (fun z : K ↦ scaMajorantP4Exact net x₀ y₀ wPU q α pRef z.1.1 z.1.2) =
        fun z : K ↦
          -(∑ n : Fin net.numPairs,
              ((net.cycleTime - z.1.2) * net.bandwidth *
                Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0)) /
                totalEnergy net x₀ y₀ z.1.2 wPU) -
          (∑ n : Fin net.numPairs,
              ((net.cycleTime - z.1.2) * net.bandwidth *
                Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 +
                  α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) /
                totalEnergy net x₀ y₀ z.1.2 wPU) +
          (∑ n : Fin net.numPairs,
              ((net.cycleTime - z.1.2) * net.bandwidth *
                Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) /
                totalEnergy net x₀ y₀ z.1.2 wPU) +
          (∑ n : Fin net.numPairs,
              ((net.cycleTime - z.1.2) * net.bandwidth * α n 0 *
                beamformedGain net x₀ y₀ q n 1 /
                (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1))) *
                ((z.1.1 n - pRef n) / totalEnergy net x₀ y₀ z.1.2 wPU)) := by
      ext z
      rw [scaMajorantP4Exact_def]
    rw [hfun]
    have hTτ : Continuous (fun z : K ↦ (net.cycleTime - z.1.2) * net.bandwidth) :=
      (continuous_const.sub hτ_cont).mul continuous_const
    have hs1 : Continuous (fun z : K ↦ ∑ n : Fin net.numPairs,
        ((net.cycleTime - z.1.2) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 0)) /
          totalEnergy net x₀ y₀ z.1.2 wPU) :=
      continuous_sum_finset _ fun n _ ↦ (hTτ.mul (hlog1 n)).div hE_cont hE_ne
    have hs2 : Continuous (fun z : K ↦ ∑ n : Fin net.numPairs,
        ((net.cycleTime - z.1.2) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * z.1.1 n * beamformedGain net x₀ y₀ q n 1 +
            α n 1 * z.1.1 n * beamformedGain net x₀ y₀ q n 1)) /
          totalEnergy net x₀ y₀ z.1.2 wPU) :=
      continuous_sum_finset _ fun n _ ↦ (hTτ.mul (hlog2 n)).div hE_cont hE_ne
    have hs3 : Continuous (fun z : K ↦ ∑ n : Fin net.numPairs,
        ((net.cycleTime - z.1.2) * net.bandwidth *
          Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1)) /
          totalEnergy net x₀ y₀ z.1.2 wPU) :=
      continuous_sum_finset _ fun n _ ↦ (hTτ.mul continuous_const).div hE_cont hE_ne
    have hs4 : Continuous (fun z : K ↦ ∑ n : Fin net.numPairs,
        ((net.cycleTime - z.1.2) * net.bandwidth * α n 0 *
          beamformedGain net x₀ y₀ q n 1 /
          (Real.log 2 * (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1))) *
          ((z.1.1 n - pRef n) / totalEnergy net x₀ y₀ z.1.2 wPU)) :=
      continuous_sum_finset _ fun n _ ↦
        (((hTτ.mul continuous_const).mul continuous_const).div_const _).mul
          (((hp_apply n).sub continuous_const).div hE_cont hE_ne)
    exact ((hs1.neg.sub hs2).add hs3).add hs4
  have hmaj_cont_S : ContinuousOn
      (fun pt : (Fin net.numPairs → ℝ) × ℝ ↦
        scaMajorantP4Exact net x₀ y₀ wPU q α pRef pt.1 pt.2) S :=
    (continuousOn_iff_continuous_domRestrict.mpr hmaj_cont_K).mono fun _ h ↦ h.1
  obtain ⟨⟨pNext, τNext⟩, hmem, hmin⟩ :=
    hS_comp.exists_isMinOn ⟨(pRef, τRef), href_mem_S⟩ hmaj_cont_S
  refine ⟨pNext, τNext, hmem.2, fun p' τ' hf' ↦ ?_⟩
  by_cases hle : τ' ≤ τCut
  · exact isMinOn_iff.mp hmin (p', τ') ⟨hmem_K_of_feas p' τ' hf' hle, hf'⟩
  · have hlt_cut : τCut < τ' := lt_of_not_ge hle
    have hmin_ref : scaMajorantP4Exact net x₀ y₀ wPU q α pRef pNext τNext ≤
        scaMajorantP4Exact net x₀ y₀ wPU q α pRef pRef τRef :=
      isMinOn_iff.mp hmin (pRef, τRef) href_mem_S
    have href_eq : scaMajorantP4Exact net x₀ y₀ wPU q α pRef pRef τRef = -v₀ := by
      have hs := scaMinorantP4Exact_self net x₀ y₀ wPU q α pRef τRef hpRef hα0
      rw [scaMinorantP4Exact_def] at hs
      linarith
    have hlb : scaMinorantP4Exact net x₀ y₀ wPU q α pRef p' τ' ≤
        energyEfficiency net x₀ y₀ τ' wPU q p' α :=
      energyEfficiency_ge_scaMinorantP4Exact net x₀ y₀ wPU q α pRef p' τ'
        hf'.2.2.1.1 hf'.2.2.1.2 hpRef hf'.1 hα0
    have hts : energyEfficiency net x₀ y₀ τ' wPU q p' α ≤ (net.cycleTime - τ') * C₀ :=
      energyEfficiency_le_timeScaledBound_of_isFeasibleP3 net x₀ y₀ τ' wPU q α p' hz hα0 hαsum hf'
    have hsub_nn : 0 ≤ net.cycleTime - τ' := sub_nonneg.mpr hf'.2.2.1.2.le
    have hts_C : (net.cycleTime - τ') * C₀ ≤ (net.cycleTime - τ') * C :=
      mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) hsub_nn
    have hτ_gt : net.cycleTime - v₀ / (2 * C) < τ' := (le_max_right _ _).trans_lt hlt_cut
    have hgap : net.cycleTime - τ' < v₀ / (2 * C) := by linarith
    have hprod_lt : (net.cycleTime - τ') * C < v₀ / 2 := by
      have h1 := mul_lt_mul_of_pos_right hgap hC_pos
      have h2 : v₀ / (2 * C) * C = v₀ / 2 := by
        have hC_ne : C ≠ 0 := hC_pos.ne'
        field_simp
      rwa [h2] at h1
    have hmin_lt : scaMinorantP4Exact net x₀ y₀ wPU q α pRef p' τ' < v₀ := by
      linarith
    rw [scaMinorantP4Exact_def] at hmin_lt
    linarith

private lemma continuous_distPB_xy (net : NomaNetwork) :
    Continuous (fun xy : ℝ × ℝ ↦ distPB net xy.1 xy.2) := by
  have hfun : (fun xy : ℝ × ℝ ↦ distPB net xy.1 xy.2) =
      fun xy : ℝ × ℝ ↦
        Real.sqrt ((xy.1 - net.beaconX) ^ 2 + (xy.2 - net.beaconY) ^ 2 + net.altitude ^ 2) := by
    ext xy
    rw [← Real.sqrt_sq (distPB_pos net xy.1 xy.2).le, distPB_sq_eq]
  rw [hfun]
  fun_prop

private lemma continuous_distUser_xy (net : NomaNetwork) (n : Fin net.numPairs) (k : Fin 2) :
    Continuous (fun xy : ℝ × ℝ ↦ distUser net xy.1 xy.2 n k) := by
  have hfun : (fun xy : ℝ × ℝ ↦ distUser net xy.1 xy.2 n k) =
      fun xy : ℝ × ℝ ↦
        Real.sqrt ((xy.1 - net.userPos n k 0) ^ 2 + (xy.2 - net.userPos n k 1) ^ 2 +
          (net.altitude - net.userPos n k 2) ^ 2) := by
    ext xy
    rw [distUser_apply, ← Real.sqrt_sq (norm_nonneg _), ← distUser_apply, distUser_sq_eq]
  rw [hfun]
  fun_prop

private lemma continuous_wptHarvestedPower_xy (net : NomaNetwork) (τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas)) :
    Continuous (fun xy : ℝ × ℝ ↦ wptHarvestedPower net xy.1 xy.2 τ wPU) := by
  have hd_cont := continuous_distPB_xy net
  have hd_ne : ∀ xy : ℝ × ℝ, distPB net xy.1 xy.2 ≠ 0 :=
    fun xy ↦ (distPB_pos net xy.1 xy.2).ne'
  have hpl_cont : Continuous (fun xy : ℝ × ℝ ↦ pathLossPB net xy.1 xy.2) := by
    have hf : (fun xy : ℝ × ℝ ↦ pathLossPB net xy.1 xy.2) =
        fun xy : ℝ × ℝ ↦ net.refPathLoss * distPB net xy.1 xy.2 ^ (-net.pathLossExp) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact continuous_const.mul (Continuous.rpow_const hd_cont fun xy ↦ Or.inl (hd_ne xy))
  have haod_cont : Continuous (fun xy : ℝ × ℝ ↦ aodPB net xy.1 xy.2) := by
    have hf : (fun xy : ℝ × ℝ ↦ aodPB net xy.1 xy.2) =
        fun xy : ℝ × ℝ ↦ Real.arcsin (net.altitude / distPB net xy.1 xy.2) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact Real.continuous_arcsin.comp (continuous_const.div hd_cont hd_ne)
  have hsteer_cont : ∀ j : Fin net.numAntennas, Continuous (fun xy : ℝ × ℝ ↦
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
        (aodPB net xy.1 xy.2) j) := by
    intro j
    have hf : (fun xy : ℝ × ℝ ↦
        ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net xy.1 xy.2) j) =
        fun xy : ℝ × ℝ ↦ ((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((2 * Real.pi * ((j : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
              Real.cos (aodPB net xy.1 xy.2)) : ℝ) : ℂ)) :=
      funext fun xy ↦ ulaSteeringVec_apply _ _ _ _ j
    rw [hf]
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp haod_cont)))))
  have hsum_cont : Continuous (fun xy : ℝ × ℝ ↦
      ‖∑ j : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodPB net xy.1 xy.2) j) * wPU j‖ ^ 2) :=
    ((continuous_sum_finset _ fun j _ ↦
      (continuous_star.comp (hsteer_cont j)).mul continuous_const).norm).pow 2
  have hf : (fun xy : ℝ × ℝ ↦ wptHarvestedPower net xy.1 xy.2 τ wPU) =
      fun xy : ℝ × ℝ ↦ τ * (net.numAntennas : ℝ) ^ 2 * pathLossPB net xy.1 xy.2 *
        ‖∑ j : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodPB net xy.1 xy.2) j) * wPU j‖ ^ 2 *
        net.beaconPower * net.harvestEff / (net.cycleTime - τ) :=
    funext fun xy ↦ wptHarvestedPower_eq_product net xy.1 xy.2 τ wPU
  rw [hf]
  exact (((((continuous_const.mul hpl_cont).mul hsum_cont).mul continuous_const).mul
    continuous_const).div_const _)

private lemma continuous_beamformedGain_xy (net : NomaNetwork)
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (n : Fin net.numPairs) (k : Fin 2)
    (hz : net.userPos n k 2 < net.altitude) :
    Continuous (fun xy : ℝ × ℝ ↦ beamformedGain net xy.1 xy.2 q n k) := by
  have hd_cont := continuous_distUser_xy net n k
  have hd_ne : ∀ xy : ℝ × ℝ, distUser net xy.1 xy.2 n k ≠ 0 :=
    fun xy ↦ (distUser_pos net xy.1 xy.2 n k hz).ne'
  have hpl_cont : Continuous (fun xy : ℝ × ℝ ↦ pathLossUser net xy.1 xy.2 n k) := by
    have hf : (fun xy : ℝ × ℝ ↦ pathLossUser net xy.1 xy.2 n k) =
        fun xy : ℝ × ℝ ↦ net.refPathLoss * distUser net xy.1 xy.2 n k ^ (-net.pathLossExp) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact continuous_const.mul (Continuous.rpow_const hd_cont fun xy ↦ Or.inl (hd_ne xy))
  have haod_cont : Continuous (fun xy : ℝ × ℝ ↦ aodUser net xy.1 xy.2 n k) := by
    have hf : (fun xy : ℝ × ℝ ↦ aodUser net xy.1 xy.2 n k) =
        fun xy : ℝ × ℝ ↦ Real.arcsin (net.altitude / distUser net xy.1 xy.2 n k) :=
      funext fun _ ↦ rfl
    rw [hf]
    exact Real.continuous_arcsin.comp (continuous_const.div hd_cont hd_ne)
  have hsteer_cont : ∀ m : Fin net.numAntennas, Continuous (fun xy : ℝ × ℝ ↦
      ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
        (aodUser net xy.1 xy.2 n k) m) := by
    intro m
    have hf : (fun xy : ℝ × ℝ ↦
        ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net xy.1 xy.2 n k) m) =
        fun xy : ℝ × ℝ ↦ ((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((2 * Real.pi * ((m : ℕ) : ℝ) * net.antennaSpacing / net.wavelength *
              Real.cos (aodUser net xy.1 xy.2 n k)) : ℝ) : ℂ)) :=
      funext fun xy ↦ ulaSteeringVec_apply _ _ _ _ m
    rw [hf]
    exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_cos.comp haod_cont)))))
  have hsum_cont : Continuous (fun xy : ℝ × ℝ ↦
      ‖∑ m : Fin net.numAntennas,
        star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
          (aodUser net xy.1 xy.2 n k) m) * q n m‖ ^ 2) :=
    ((continuous_sum_finset _ fun m _ ↦
      (continuous_star.comp (hsteer_cont m)).mul continuous_const).norm).pow 2
  have hf : (fun xy : ℝ × ℝ ↦ beamformedGain net xy.1 xy.2 q n k) =
      fun xy : ℝ × ℝ ↦ (net.numAntennas : ℝ) * pathLossUser net xy.1 xy.2 n k *
        ‖∑ m : Fin net.numAntennas,
          star (ulaSteeringVec net.numAntennas net.antennaSpacing net.wavelength
            (aodUser net xy.1 xy.2 n k) m) * q n m‖ ^ 2 :=
    funext fun xy ↦ beamformedGain_eq_product net xy.1 xy.2 q n k
  rw [hf]
  exact (continuous_const.mul hpl_cont).mul hsum_cont

/-- Weierstrass attainment of an optimal $\mathbf{P1}$-feasible UAV horizontal placement update
(`IsOptimalPlacementBlockP1`) when $z_{n,k} < h$. -/
theorem exists_isOptimalPlacementBlockP1 (net : NomaNetwork) (x₀ y₀ τ : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    ∃ x₀Next y₀Next : ℝ, IsOptimalPlacementBlockP1 net τ wPU q p α x₀Next y₀Next := by
  have hp : ∀ n, 0 ≤ p n := hFeas.1
  have hτ0 : 0 ≤ τ := hFeas.2.2.1.1
  have hτT : τ < net.cycleTime := hFeas.2.2.1.2
  have hα0 : ∀ n k, 0 ≤ α n k := hFeas.2.2.2.2.2.2.2.1
  let K : Set (ℝ × ℝ) := Set.Icc net.xMin net.xMax ×ˢ Set.Icc net.yMin net.yMax
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hwpt_cont : Continuous (fun z : K ↦ wptHarvestedPower net z.1.1 z.1.2 τ wPU) :=
    (continuous_wptHarvestedPower_xy net τ wPU).comp continuous_subtype_val
  have hcc_cont : ∀ n : Fin net.numPairs,
      Continuous (fun z : K ↦ userRate net.bandwidth (ccSnr net z.1.1 z.1.2 q p α n)) := by
    intro n
    have hg_cont : Continuous (fun z : K ↦ beamformedGain net z.1.1 z.1.2 q n 0) :=
      (continuous_beamformedGain_xy net q n 0 (hz n 0)).comp continuous_subtype_val
    have hf : (fun z : K ↦ userRate net.bandwidth (ccSnr net z.1.1 z.1.2 q p α n)) =
        fun z : K ↦ net.bandwidth *
          (Real.log (1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 0) / Real.log 2) := by
      ext z
      rw [userRate_apply, ccSnr_apply, ← beamformedGain_apply, Real.logb]
    rw [hf]
    have harg : Continuous (fun z : K ↦ 1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 0) :=
      continuous_const.add (continuous_const.mul hg_cont)
    refine continuous_const.mul ((Continuous.log harg fun z ↦ ?_).div_const _)
    have hnn : 0 ≤ α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 0 :=
      mul_nonneg (mul_nonneg (hα0 n 0) (hp n)) (beamformedGain_nonneg net z.1.1 z.1.2 q n 0)
    linarith
  have hce_cont : ∀ n : Fin net.numPairs,
      Continuous (fun z : K ↦ userRate net.bandwidth (ceSinr net z.1.1 z.1.2 q p α n)) := by
    intro n
    have hg_cont : Continuous (fun z : K ↦ beamformedGain net z.1.1 z.1.2 q n 1) :=
      (continuous_beamformedGain_xy net q n 1 (hz n 1)).comp continuous_subtype_val
    have hf : (fun z : K ↦ userRate net.bandwidth (ceSinr net z.1.1 z.1.2 q p α n)) =
        fun z : K ↦ net.bandwidth *
          (Real.log (1 + (α n 1 * p n * beamformedGain net z.1.1 z.1.2 q n 1) /
            (1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 1)) / Real.log 2) := by
      ext z
      rw [userRate_apply, ceSinr_apply, ← beamformedGain_apply, Real.logb]
    rw [hf]
    have hden_ne : ∀ z : K, 1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 1 ≠ 0 := by
      intro z
      have hnn : 0 ≤ α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 1 :=
        mul_nonneg (mul_nonneg (hα0 n 0) (hp n)) (beamformedGain_nonneg net z.1.1 z.1.2 q n 1)
      linarith
    have hdiv_cont : Continuous (fun z : K ↦
        (α n 1 * p n * beamformedGain net z.1.1 z.1.2 q n 1) /
          (1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 1)) :=
      (continuous_const.mul hg_cont).div (continuous_const.add (continuous_const.mul hg_cont))
        hden_ne
    have harg : Continuous (fun z : K ↦
        1 + (α n 1 * p n * beamformedGain net z.1.1 z.1.2 q n 1) /
          (1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 1)) :=
      continuous_const.add hdiv_cont
    refine continuous_const.mul ((Continuous.log harg fun z ↦ ?_).div_const _)
    have hnn : 0 ≤ (α n 1 * p n * beamformedGain net z.1.1 z.1.2 q n 1) /
        (1 + α n 0 * p n * beamformedGain net z.1.1 z.1.2 q n 1) :=
      div_nonneg (mul_nonneg (mul_nonneg (hα0 n 1) (hp n))
        (beamformedGain_nonneg net z.1.1 z.1.2 q n 1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hα0 n 0) (hp n))
          (beamformedGain_nonneg net z.1.1 z.1.2 q n 1)) |>.trans_lt' zero_lt_one).le
    linarith
  let S : Set (ℝ × ℝ) := { xy ∈ K | IsFeasibleP1 net xy.1 xy.2 τ wPU q p α }
  have hS_comp : IsCompact S := by
    refine isCompact_sep_of_isClosed_subtype hK_comp ?_
    have heq_set : { z : K | IsFeasibleP1 net z.1.1 z.1.2 τ wPU q p α } =
        { z : K | ∑ n : Fin net.numPairs, p n ≤ wptHarvestedPower net z.1.1 z.1.2 τ wPU } ∩
        (⋂ n,
          { z : K | net.minRate ≤ userRate net.bandwidth (ccSnr net z.1.1 z.1.2 q p α n) }) ∩
        (⋂ n,
          { z : K | net.minRate ≤ userRate net.bandwidth (ceSinr net z.1.1 z.1.2 q p α n) }) := by
      ext z
      rcases hFeas with ⟨hp0, _, htau, _, _, _, _, ha0, hasum, hale, hpac⟩
      have hx : net.xMin ≤ z.1.1 ∧ z.1.1 ≤ net.xMax := z.2.1
      have hy : net.yMin ≤ z.1.2 ∧ z.1.2 ≤ net.yMax := z.2.2
      simp only [isFeasibleP1_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        hp0, htau, hx, hy, ha0, hasum, hale, hpac, true_and, and_true]
      tauto
    rw [heq_set]
    exact ((isClosed_le continuous_const hwpt_cont).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hcc_cont n))).inter
      (isClosed_iInter fun n ↦ isClosed_le continuous_const (hce_cont n))
  have hinit_S : (x₀, y₀) ∈ S := ⟨⟨hFeas.2.2.2.2.2.1, hFeas.2.2.2.2.2.2.1⟩, hFeas⟩
  have hE_cont : Continuous (fun z : K ↦ totalEnergy net z.1.1 z.1.2 τ wPU) := by
    have hf : (fun z : K ↦ totalEnergy net z.1.1 z.1.2 τ wPU) =
        fun z : K ↦ (net.numAntennas : ℝ) * net.rfChainPower * τ +
          (wptHarvestedPower net z.1.1 z.1.2 τ wPU +
            (net.numAntennas : ℝ) * net.rfChainPower + propulsionPower net.rotaryWing 0) *
            net.cycleTime +
          2 * (net.numPairs : ℝ) * net.userCircuitPower * net.cycleTime := by
      ext z
      rw [totalEnergy_apply, uavHoverPower_apply]
    rw [hf]
    exact ((continuous_const.add
      (((hwpt_cont.add continuous_const).add continuous_const).mul continuous_const)).add
      continuous_const)
  have hE_ne : ∀ z : K, totalEnergy net z.1.1 z.1.2 τ wPU ≠ 0 :=
    fun z ↦ (totalEnergy_pos net z.1.1 z.1.2 τ wPU hτ0 hτT).ne'
  have hee_cont_K : Continuous (fun z : K ↦ energyEfficiency net z.1.1 z.1.2 τ wPU q p α) := by
    have hf : (fun z : K ↦ energyEfficiency net z.1.1 z.1.2 τ wPU q p α) =
        fun z : K ↦ ((net.cycleTime - τ) *
          ∑ n : Fin net.numPairs,
            (userRate net.bandwidth (ccSnr net z.1.1 z.1.2 q p α n) +
              userRate net.bandwidth (ceSinr net z.1.1 z.1.2 q p α n))) /
          totalEnergy net z.1.1 z.1.2 τ wPU := by
      ext z
      rw [energyEfficiency_apply, sumThroughput_apply]
    rw [hf]
    exact (continuous_const.mul
      (continuous_sum_finset _ fun n _ ↦ (hcc_cont n).add (hce_cont n))).div hE_cont hE_ne
  have hee_cont_S : ContinuousOn
      (fun xy : ℝ × ℝ ↦ energyEfficiency net xy.1 xy.2 τ wPU q p α) S :=
    (continuousOn_iff_continuous_domRestrict.mpr hee_cont_K).mono fun _ h ↦ h.1
  obtain ⟨⟨x₀Next, y₀Next⟩, hmem, hmax⟩ :=
    hS_comp.exists_isMaxOn ⟨(x₀, y₀), hinit_S⟩ hee_cont_S
  exact ⟨x₀Next, y₀Next, hmem.2, fun x' y' hf' ↦
    isMaxOn_iff.mp hmax (x', y') ⟨⟨hf'.2.2.2.2.2.1, hf'.2.2.2.2.2.2.1⟩, hf'⟩⟩

/-- Existence of a full three-block Algorithm 4 iteration (`IsAlgorithm4Step`) from any
$\mathbf{P1}$-feasible state when $0 < R_{\min}$ and $z_{n,k} < h$. -/
theorem exists_isAlgorithm4Step (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (x₀ y₀ τ : ℝ) (p : Fin net.numPairs → ℝ) (α : Fin net.numPairs → Fin 2 → ℝ)
    (hRmin : 0 < net.minRate)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hFeas : IsFeasibleP1 net x₀ y₀ τ wPU q p α) :
    ∃ (x₀Next y₀Next τNext : ℝ) (pNext : Fin net.numPairs → ℝ)
      (αNext : Fin net.numPairs → Fin 2 → ℝ),
      IsAlgorithm4Step net wPU q x₀ y₀ τ p x₀Next y₀Next τNext pNext αNext := by
  obtain ⟨αNext, hOpt3⟩ := exists_isOptimalAlphaBlockP1 net x₀ y₀ τ wPU q p α hFeas
  have hFeas3 := (algorithm4_step3_mono_ee net x₀ y₀ τ wPU q p α αNext hFeas hOpt3).1
  obtain ⟨pNext, τNext, hOpt4⟩ :=
    exists_isOptimalP4Exact net x₀ y₀ τ wPU q p αNext hRmin hz hFeas3
  have hFeas4 :=
    (algorithm4_step4_two_step_chain net x₀ y₀ τ τNext wPU q p pNext α αNext hFeas hOpt3 hOpt4).1
  obtain ⟨x₀Next, y₀Next, hOpt5⟩ :=
    exists_isOptimalPlacementBlockP1 net x₀ y₀ τNext wPU q pNext αNext hz hFeas4
  exact ⟨x₀Next, y₀Next, τNext, pNext, αNext, hOpt3, hOpt4, hOpt5⟩

end BlockAttainment

section Algorithm4TrajectoryAndConvergence

/-- Joint three-block iterate $(x_0^{(r)}, y_0^{(r)}, \tau^{(r)}, p^{(r)}, \alpha^{(r)})$ of
Algorithm 4 (`algorithm4`). -/
@[ext]
structure Algorithm4Iterate (net : NomaNetwork) where
  /-- UAV horizontal $x$-coordinate $x_0^{(r)}$. -/
  x₀ : ℝ
  /-- UAV horizontal $y$-coordinate $y_0^{(r)}$. -/
  y₀ : ℝ
  /-- WPT duration $\tau^{(r)}$. -/
  τ : ℝ
  /-- Inter-pair transmit power vector $p^{(r)}$. -/
  p : Fin net.numPairs → ℝ
  /-- Intra-pair NOMA power-allocation coefficients $\alpha^{(r)}$. -/
  α : Fin net.numPairs → Fin 2 → ℝ

/-- Feasibility of an `Algorithm4Iterate` for joint problem $\mathbf{P1}$. -/
def Algorithm4Iterate.IsFeasible (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (it : Algorithm4Iterate net) : Prop :=
  IsFeasibleP1 net it.x₀ it.y₀ it.τ wPU q it.p it.α

@[simp, grind =]
theorem Algorithm4Iterate.isFeasible_iff (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (it : Algorithm4Iterate net) :
    it.IsFeasible net wPU q ↔ IsFeasibleP1 net it.x₀ it.y₀ it.τ wPU q it.p it.α :=
  Iff.rfl

/-- System energy efficiency $\Xi_{\mathrm{EE}}$ evaluated at an `Algorithm4Iterate`. -/
noncomputable def Algorithm4Iterate.ee (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (it : Algorithm4Iterate net) : ℝ :=
  energyEfficiency net it.x₀ it.y₀ it.τ wPU q it.p it.α

@[simp, grind =]
theorem Algorithm4Iterate.ee_apply (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (it : Algorithm4Iterate net) :
    it.ee net wPU q = energyEfficiency net it.x₀ it.y₀ it.τ wPU q it.p it.α :=
  rfl

/-- Classical choice of a successor `Algorithm4Iterate` satisfying `IsAlgorithm4Step` when one
exists, returning `cur` otherwise. -/
noncomputable def Algorithm4Iterate.next (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (cur : Algorithm4Iterate net) : Algorithm4Iterate net := by
  classical
  exact if h : ∃ nxt : Algorithm4Iterate net,
      IsAlgorithm4Step net wPU q cur.x₀ cur.y₀ cur.τ cur.p
        nxt.x₀ nxt.y₀ nxt.τ nxt.p nxt.α then
    Classical.choose h
  else
    cur

/-- Recursive sequence of Algorithm 4 (`algorithm4`) block-coordinate-descent iterates starting
from `init`. -/
noncomputable def algorithm4Seq (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (init : Algorithm4Iterate net) : ℕ → Algorithm4Iterate net
  | 0 => init
  | r + 1 => (algorithm4Seq net wPU q init r).next net wPU q

@[simp]
theorem algorithm4Seq_zero (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (init : Algorithm4Iterate net) :
    algorithm4Seq net wPU q init 0 = init :=
  rfl

@[simp]
theorem algorithm4Seq_succ (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (init : Algorithm4Iterate net) (r : ℕ) :
    algorithm4Seq net wPU q init (r + 1) =
      (algorithm4Seq net wPU q init r).next net wPU q :=
  rfl

/-- Every step of `algorithm4Seq` from a $\mathbf{P1}$-feasible initialization under
$0 < R_{\min}$ and $z_{n,k} < h$ remains $\mathbf{P1}$-feasible and satisfies the genuine
three-block optimality relation `IsAlgorithm4Step`. -/
theorem isAlgorithm4Step_algorithm4Seq (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (init : Algorithm4Iterate net)
    (hRmin : 0 < net.minRate)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hInit : init.IsFeasible net wPU q) :
    ∀ r : ℕ,
      (algorithm4Seq net wPU q init r).IsFeasible net wPU q ∧
      IsAlgorithm4Step net wPU q
        (algorithm4Seq net wPU q init r).x₀
        (algorithm4Seq net wPU q init r).y₀
        (algorithm4Seq net wPU q init r).τ
        (algorithm4Seq net wPU q init r).p
        (algorithm4Seq net wPU q init (r + 1)).x₀
        (algorithm4Seq net wPU q init (r + 1)).y₀
        (algorithm4Seq net wPU q init (r + 1)).τ
        (algorithm4Seq net wPU q init (r + 1)).p
        (algorithm4Seq net wPU q init (r + 1)).α := by
  have hstep_from : ∀ cur : Algorithm4Iterate net, cur.IsFeasible net wPU q →
      IsAlgorithm4Step net wPU q cur.x₀ cur.y₀ cur.τ cur.p
        (cur.next net wPU q).x₀
        (cur.next net wPU q).y₀
        (cur.next net wPU q).τ
        (cur.next net wPU q).p
        (cur.next net wPU q).α := by
    intro cur hcur
    obtain ⟨xN, yN, τN, pN, αN, hS⟩ :=
      exists_isAlgorithm4Step net wPU q cur.x₀ cur.y₀ cur.τ cur.p cur.α hRmin hz hcur
    have hex : ∃ nxt : Algorithm4Iterate net,
        IsAlgorithm4Step net wPU q cur.x₀ cur.y₀ cur.τ cur.p
          nxt.x₀ nxt.y₀ nxt.τ nxt.p nxt.α :=
      ⟨⟨xN, yN, τN, pN, αN⟩, hS⟩
    dsimp only [Algorithm4Iterate.next]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact Classical.choose_spec hex
  have hfeas_all : ∀ r : ℕ, (algorithm4Seq net wPU q init r).IsFeasible net wPU q := by
    intro r
    induction r with
    | zero => exact hInit
    | succ r ih =>
      have hs := hstep_from (algorithm4Seq net wPU q init r) ih
      exact (algorithm4_iter_mono_ee net wPU q
        (algorithm4Seq net wPU q init r).x₀
        (algorithm4Seq net wPU q init r).y₀
        (algorithm4Seq net wPU q init r).τ
        (algorithm4Seq net wPU q init r).p
        (algorithm4Seq net wPU q init r).α
        (algorithm4Seq net wPU q init (r + 1)).x₀
        (algorithm4Seq net wPU q init (r + 1)).y₀
        (algorithm4Seq net wPU q init (r + 1)).τ
        (algorithm4Seq net wPU q init (r + 1)).p
        (algorithm4Seq net wPU q init (r + 1)).α ih hs).1
  exact fun r ↦ ⟨hfeas_all r, hstep_from _ (hfeas_all r)⟩

/-- **Global Convergence of Algorithm 4 (`algorithm4`, Appendix C)**: from any
$\mathbf{P1}$-feasible initial iterate under $0 < R_{\min}$ and $z_{n,k} < h$, the
energy-efficiency sequence $r \mapsto \Xi_{\mathrm{EE}}^{(r)}$ along `algorithm4Seq` is monotone
nondecreasing, bounded above by `eeUniformUpperBound net`, and converges to a finite positive
limit $\Xi_{\mathrm{EE}}^*$. -/
theorem tendsto_algorithm4_energyEfficiency (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (init : Algorithm4Iterate net)
    (hRmin : 0 < net.minRate)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hInit : init.IsFeasible net wPU q) :
    Monotone (fun r ↦ (algorithm4Seq net wPU q init r).ee net wPU q) ∧
      BddAbove (Set.range fun r ↦ (algorithm4Seq net wPU q init r).ee net wPU q) ∧
      ∃ eeLim : ℝ,
        init.ee net wPU q ≤ eeLim ∧
        eeLim ≤ eeUniformUpperBound net ∧
        Filter.Tendsto (fun r ↦ (algorithm4Seq net wPU q init r).ee net wPU q)
          Filter.atTop (nhds eeLim) := by
  have hsteps := isAlgorithm4Step_algorithm4Seq net wPU q init hRmin hz hInit
  have hmono : Monotone (fun r ↦ (algorithm4Seq net wPU q init r).ee net wPU q) :=
    monotone_nat_of_le_succ fun r ↦
      (algorithm4_iter_mono_ee net wPU q
        (algorithm4Seq net wPU q init r).x₀
        (algorithm4Seq net wPU q init r).y₀
        (algorithm4Seq net wPU q init r).τ
        (algorithm4Seq net wPU q init r).p
        (algorithm4Seq net wPU q init r).α
        (algorithm4Seq net wPU q init (r + 1)).x₀
        (algorithm4Seq net wPU q init (r + 1)).y₀
        (algorithm4Seq net wPU q init (r + 1)).τ
        (algorithm4Seq net wPU q init (r + 1)).p
        (algorithm4Seq net wPU q init (r + 1)).α
        (hsteps r).1 (hsteps r).2).2
  have hbound : ∀ r, (algorithm4Seq net wPU q init r).ee net wPU q ≤ eeUniformUpperBound net :=
    fun r ↦ energyEfficiency_le_uniformBound_of_isFeasibleP1 net
      (algorithm4Seq net wPU q init r).x₀
      (algorithm4Seq net wPU q init r).y₀
      (algorithm4Seq net wPU q init r).τ
      wPU q
      (algorithm4Seq net wPU q init r).p
      (algorithm4Seq net wPU q init r).α hz (hsteps r).1
  have hbdd : BddAbove (Set.range fun r ↦ (algorithm4Seq net wPU q init r).ee net wPU q) := by
    refine ⟨eeUniformUpperBound net, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact hbound r
  have htend := tendsto_atTop_ciSup hmono hbdd
  refine ⟨hmono, hbdd, ⨆ r, (algorithm4Seq net wPU q init r).ee net wPU q, ?_, ?_, htend⟩
  · exact le_ciSup_of_le hbdd 0 le_rfl
  · exact ciSup_le hbound

/-- Fractional increase $(\Xi_{\mathrm{EE}}^{(r+1)} - \Xi_{\mathrm{EE}}^{(r)}) /
\Xi_{\mathrm{EE}}^{(r)}$ tested in Step 6 (`until`) of Algorithm 4 (`algorithm4`). -/
noncomputable def algorithm4FractionalIncrease (eeCur eeNext : ℝ) : ℝ :=
  (eeNext - eeCur) / eeCur

/-- Definitional equation for `Papers.arxiv_2204_09350.algorithm4FractionalIncrease`. -/
theorem algorithm4FractionalIncrease_def (eeCur eeNext : ℝ) :
    algorithm4FractionalIncrease eeCur eeNext = (eeNext - eeCur) / eeCur :=
  rfl

@[simp, grind =]
theorem algorithm4FractionalIncrease_apply (eeCur eeNext : ℝ) :
    algorithm4FractionalIncrease eeCur eeNext = (eeNext - eeCur) / eeCur :=
  rfl

/-- Along `algorithm4Seq`, the fractional energy-efficiency increase converges to $0$, and
therefore Algorithm 4's `until` stopping criterion (`algorithm4FractionalIncrease < ϖ`) is met in
finitely many iterations for every threshold $\varpi > 0$. -/
theorem exists_algorithm4_stopping_step (net : NomaNetwork)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (init : Algorithm4Iterate net)
    (hRmin : 0 < net.minRate)
    (hz : ∀ n k, net.userPos n k 2 < net.altitude)
    (hInit : init.IsFeasible net wPU q) :
    Filter.Tendsto
        (fun r ↦ algorithm4FractionalIncrease
          ((algorithm4Seq net wPU q init r).ee net wPU q)
          ((algorithm4Seq net wPU q init (r + 1)).ee net wPU q))
        Filter.atTop (nhds 0) ∧
      ∀ ϖ : ℝ, 0 < ϖ → ∃ r : ℕ,
        0 ≤ algorithm4FractionalIncrease
          ((algorithm4Seq net wPU q init r).ee net wPU q)
          ((algorithm4Seq net wPU q init (r + 1)).ee net wPU q) ∧
        algorithm4FractionalIncrease
          ((algorithm4Seq net wPU q init r).ee net wPU q)
          ((algorithm4Seq net wPU q init (r + 1)).ee net wPU q) < ϖ := by
  obtain ⟨hmono, _, eeLim, hle_lim, _, htend⟩ :=
    tendsto_algorithm4_energyEfficiency net wPU q init hRmin hz hInit
  have hee0_pos : 0 < init.ee net wPU q :=
    energyEfficiency_pos_of_isFeasibleP3 net init.x₀ init.y₀ init.τ wPU q init.α init.p hRmin
      hInit.to_isFeasibleP3
  have hlim_pos : 0 < eeLim := hee0_pos.trans_le hle_lim
  have htend_succ : Filter.Tendsto
      (fun r ↦ (algorithm4Seq net wPU q init (r + 1)).ee net wPU q)
      Filter.atTop (nhds eeLim) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have htend_frac : Filter.Tendsto
      (fun r ↦ algorithm4FractionalIncrease
        ((algorithm4Seq net wPU q init r).ee net wPU q)
        ((algorithm4Seq net wPU q init (r + 1)).ee net wPU q))
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = (eeLim - eeLim) / eeLim := by rw [sub_self, zero_div]
    rw [h0]
    exact (htend_succ.sub htend).div htend hlim_pos.ne'
  refine ⟨htend_frac, fun ϖ hϖ ↦ ?_⟩
  have hev := (tendsto_order.mp htend_frac).2 ϖ hϖ
  obtain ⟨r, hr⟩ := hev.exists
  refine ⟨r, ?_, hr⟩
  rw [algorithm4FractionalIncrease_apply]
  have heer_pos : 0 < (algorithm4Seq net wPU q init r).ee net wPU q :=
    hee0_pos.trans_le (hmono (Nat.zero_le r))
  exact div_nonneg (sub_nonneg.mpr (hmono (Nat.le_succ r))) heer_pos.le

/-- Concrete non-degenerate intended-domain joint non-vacuity witness on the 10-pair, 16-antenna
network `tableNomaNetwork`: there exist beamforming vectors $(\mathbf{w}_{PU}, \mathbf{q})$ and a
$\mathbf{P1}$-feasible initial iterate `init` with $0 < \Xi_{\mathrm{EE}}(\mathrm{init})$ from
which `algorithm4Seq` executes genuine three-block optimal updates at every step, converges
monotonically to a finite positive limit, and satisfies the `until` stopping criterion for every
$\varpi > 0$. -/
theorem exists_algorithm4_tableNomaNetwork :
    ∃ (wPU : EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (q : Fin tableNomaNetwork.numPairs → EuclideanSpace ℂ (Fin tableNomaNetwork.numAntennas))
      (init : Algorithm4Iterate tableNomaNetwork)
      (eeLim : ℝ),
      0 < init.ee tableNomaNetwork wPU q ∧
      (∀ r : ℕ,
        (algorithm4Seq tableNomaNetwork wPU q init r).IsFeasible tableNomaNetwork wPU q ∧
        IsAlgorithm4Step tableNomaNetwork wPU q
          (algorithm4Seq tableNomaNetwork wPU q init r).x₀
          (algorithm4Seq tableNomaNetwork wPU q init r).y₀
          (algorithm4Seq tableNomaNetwork wPU q init r).τ
          (algorithm4Seq tableNomaNetwork wPU q init r).p
          (algorithm4Seq tableNomaNetwork wPU q init (r + 1)).x₀
          (algorithm4Seq tableNomaNetwork wPU q init (r + 1)).y₀
          (algorithm4Seq tableNomaNetwork wPU q init (r + 1)).τ
          (algorithm4Seq tableNomaNetwork wPU q init (r + 1)).p
          (algorithm4Seq tableNomaNetwork wPU q init (r + 1)).α) ∧
      Monotone (fun r ↦ (algorithm4Seq tableNomaNetwork wPU q init r).ee tableNomaNetwork wPU q) ∧
      Filter.Tendsto
        (fun r ↦ (algorithm4Seq tableNomaNetwork wPU q init r).ee tableNomaNetwork wPU q)
        Filter.atTop (nhds eeLim) ∧
      ∀ ϖ : ℝ, 0 < ϖ → ∃ r : ℕ,
        algorithm4FractionalIncrease
          ((algorithm4Seq tableNomaNetwork wPU q init r).ee tableNomaNetwork wPU q)
          ((algorithm4Seq tableNomaNetwork wPU q init (r + 1)).ee tableNomaNetwork wPU q) < ϖ := by
  obtain ⟨x₀, y₀, τ, wPU, q, p, α, hFeas, hee_pos⟩ := exists_feasibleP1_tableNomaNetwork
  let init : Algorithm4Iterate tableNomaNetwork := ⟨x₀, y₀, τ, p, α⟩
  have hRmin : 0 < tableNomaNetwork.minRate := by simp
  have hz : ∀ n k, tableNomaNetwork.userPos n k 2 < tableNomaNetwork.altitude := by
    intro n k
    fin_cases k <;> simp
  have hsteps := isAlgorithm4Step_algorithm4Seq tableNomaNetwork wPU q init hRmin hz hFeas
  obtain ⟨hmono, _, eeLim, _, _, htend⟩ :=
    tendsto_algorithm4_energyEfficiency tableNomaNetwork wPU q init hRmin hz hFeas
  obtain ⟨_, hstop⟩ :=
    exists_algorithm4_stopping_step tableNomaNetwork wPU q init hRmin hz hFeas
  exact ⟨wPU, q, init, eeLim, hee_pos, hsteps, hmono, htend,
    fun ϖ hϖ ↦ let ⟨r, _, hr⟩ := hstop ϖ hϖ; ⟨r, hr⟩⟩

end Algorithm4TrajectoryAndConvergence

end Papers.arxiv_2204_09350

end
