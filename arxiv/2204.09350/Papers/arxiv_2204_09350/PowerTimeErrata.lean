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

public import Papers.arxiv_2204_09350.PowerTimeSCA

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.Compact

/-!
# Section III-B Errata Counterexamples for Printed SCA Subproblem P4

Formal counterexamples demonstrating that freezing $(T - \tau[j])$ in the third and fourth sums
of `equPT4` while varying $(T - \tau)$ in the first two sums breaks the global lower-bound
property in eq. (31) and causes every global minimizer of $\mathbf{P4}$ (`IsOptimalP4`) on a
concrete 1-pair network to strictly decrease $\Xi_{\mathrm{EE}}$, refuting Appendix C `EQ:AP4-2`
step `(b)` (`arXiv:2204.09350v1`).

## Main declarations

* `Papers.arxiv_2204_09350.exists_not_sca_lower_bound_of_tau_lt`: counterexample showing eq. (31)
  fails strictly whenever $0 \le \tau < \tau_{\mathrm{ref}} < T$ and $p = p_{\mathrm{ref}}$ has
  at least one pair with $\alpha_{n,0} p_{\mathrm{ref},n} |h_{n,1}|^2 > 0$.
* `Papers.arxiv_2204_09350.exists_isOptimalP4_decreases_ee`: concrete 1-pair, 1-antenna network
  counterexample where $(p_{\mathrm{ref}}, \tau_{\mathrm{ref}}) = (17/40, 17/25)$ is feasible for
  $\mathbf{P3}$/$\mathbf{P4}$ and every global minimizer $(p^*, \tau^*)$ of `IsOptimalP4`
  strictly decreases $\Xi_{\mathrm{EE}}$.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-B eq. (31) (`ll. 683–689`): `exists_not_sca_lower_bound_of_tau_lt`.
  * Section III-B `equPT4` (`ll. 694–702`) & Appendix C `EQ:AP4-2` step `(b)` (`ll. 1181–1187`):
    `exists_isOptimalP4_decreases_ee`.

## Formalization Notes

* **Section III-B eq. (31), `equPT4`, and Appendix C `EQ:AP4-2` step `(b)`**: freezing
  $(T - \tau[j])$ in the linear minorant terms breaks the global lower bound when $\tau < \tau[j]$
  (`exists_not_sca_lower_bound_of_tau_lt`) and causes exact global minimization of `equPT4` to
  strictly decrease $\Xi_{\mathrm{EE}}$ (`exists_isOptimalP4_decreases_ee`).
-/

@[expose] public section

namespace Papers.arxiv_2204_09350

section ErrataCounterexamples

/-- **Erratum Counterexample 1 for Section III-B eq. (31) and Appendix C `EQ:AP4-2` step `(b)`**:
whenever $0 \le \tau < \tau_{\mathrm{ref}} < T$ and $p = p_{\mathrm{ref}}$ has at least one pair
$n$ with $\alpha_{n,0} > 0$, $p_{\mathrm{ref},n} > 0$, and $|h_{n,1}|^2 > 0$, both the printed
eq. (31) lower bound fails strictly and $\Xi_{\mathrm{EE}}(\tau, p_{\mathrm{ref}}) <
\mathrm{scaMinorantP4}(\tau_{\mathrm{ref}}, p_{\mathrm{ref}}; \tau, p_{\mathrm{ref}})$. -/
theorem exists_not_sca_lower_bound_of_tau_lt (net : NomaNetwork) (x₀ y₀ τ τRef : ℝ)
    (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
    (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
    (α : Fin net.numPairs → Fin 2 → ℝ) (pRef : Fin net.numPairs → ℝ) (n : Fin net.numPairs)
    (hτ0 : 0 ≤ τ) (hτlt : τ < τRef) (hτRefT : τRef < net.cycleTime)
    (hpRef : ∀ m, 0 ≤ pRef m) (hα : ∀ m k, 0 ≤ α m k)
    (hαn : 0 < α n 0) (hpn : 0 < pRef n) (hgn : 0 < beamformedGain net x₀ y₀ q n 1) :
    -∑ m : Fin net.numPairs,
        (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1) /
          totalEnergy net x₀ y₀ τ wPU <
      -∑ m : Fin net.numPairs,
          (net.cycleTime - τRef) * net.bandwidth *
            Real.logb 2 (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1) /
            totalEnergy net x₀ y₀ τ wPU -
        ∑ m : Fin net.numPairs,
          (net.cycleTime - τRef) * net.bandwidth * α m 0 * beamformedGain net x₀ y₀ q m 1 /
            (Real.log 2 * (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1)) *
            ((pRef m - pRef m) / totalEnergy net x₀ y₀ τ wPU) ∧
    energyEfficiency net x₀ y₀ τ wPU q pRef α <
      scaMinorantP4 net x₀ y₀ wPU q α pRef τRef pRef τ := by
  have hτT : τ < net.cycleTime := hτlt.trans hτRefT
  have hE : 0 < totalEnergy net x₀ y₀ τ wPU := totalEnergy_pos net x₀ y₀ τ wPU hτ0 hτT
  have hB : 0 < net.bandwidth := net.bandwidth_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : ∀ m ∈ (Finset.univ : Finset (Fin net.numPairs)),
      (net.cycleTime - τRef) * net.bandwidth *
          Real.logb 2 (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1) /
          totalEnergy net x₀ y₀ τ wPU ≤
        (net.cycleTime - τ) * net.bandwidth *
          Real.logb 2 (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1) /
          totalEnergy net x₀ y₀ τ wPU := by
    intro m _
    have hm1 : 0 ≤ α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1 :=
      mul_nonneg (mul_nonneg (hα m 0) (hpRef m)) (beamformedGain_nonneg net x₀ y₀ q m 1)
    have hlogm : 0 ≤ Real.logb 2 (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1) :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hB.le) hlogm) hE.le
  have hlt_n : (net.cycleTime - τRef) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
        totalEnergy net x₀ y₀ τ wPU <
      (net.cycleTime - τ) * net.bandwidth *
        Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) /
        totalEnergy net x₀ y₀ τ wPU := by
    have hn1 : 0 < α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1 :=
      mul_pos (mul_pos hαn hpn) hgn
    have hlogn : 0 < Real.logb 2 (1 + α n 0 * pRef n * beamformedGain net x₀ y₀ q n 1) :=
      div_pos (Real.log_pos (by linarith)) hlog2
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hB) hlogn) hE
  have hsum_lt := Finset.sum_lt_sum hle ⟨n, Finset.mem_univ n, hlt_n⟩
  have hzero : (∑ m : Fin net.numPairs,
      (net.cycleTime - τRef) * net.bandwidth * α m 0 * beamformedGain net x₀ y₀ q m 1 /
        (Real.log 2 * (1 + α m 0 * pRef m * beamformedGain net x₀ y₀ q m 1)) *
        ((pRef m - pRef m) / totalEnergy net x₀ y₀ τ wPU)) = 0 := by
    simp
  refine ⟨?_, ?_⟩
  · linarith
  · rw [energyEfficiency_eq_diff_of_logs net x₀ y₀ τ wPU q pRef α hpRef hα,
      scaMinorantP4_apply]
    linarith

private lemma log_lt_of_exp_bound {r q : ℝ} (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (hn : 0 < n)
    (h : r < (∑ m ∈ Finset.range n, q ^ m / (m.factorial : ℝ)) -
      q ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) :
    Real.log r < q := by
  refine (Real.log_lt_iff_lt_exp hr).mpr (lt_of_lt_of_le h ?_)
  have habs : |q| ≤ 1 := by rwa [abs_of_nonneg hq0]
  have hb := Real.exp_bound habs hn
  rw [abs_of_nonneg hq0] at hb
  have hsub := (abs_sub_le_iff.mp hb).2
  rw [Nat.succ_eq_add_one] at hsub
  push_cast at hsub
  rw [← mul_div_assoc] at hsub
  linarith

private lemma lt_log_of_exp_bound {r q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : ℕ) (hn : 0 < n)
    (h : (∑ m ∈ Finset.range n, q ^ m / (m.factorial : ℝ)) +
      q ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) < r) :
    q < Real.log r := by
  have hb := Real.exp_bound' hq0 hq1 hn
  have hexp : Real.exp q < r := lt_of_le_of_lt hb (by simpa [mul_div_assoc] using h)
  exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos q) hexp)).mpr hexp

private lemma logb_two_ge_tenth_of_ge_tenth {x : ℝ} (hx : (1 : ℝ) / 10 ≤ x) :
    (1 : ℝ) / 10 ≤ Real.logb 2 (1 + x) := by
  rw [Real.logb, le_div_iff₀ (Real.log_pos one_lt_two), ← Real.log_rpow zero_lt_two]
  refine Real.log_le_log (by positivity) ?_
  have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ (10 : ℕ) ≤ (11 / 10 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have hle : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 11 / 10 :=
    le_of_pow_le_pow_left₀ (by decide) (by norm_num) hpow
  linarith

private lemma sum_fin_one {net : NomaNetwork} (h : net.numPairs = 1)
    (f : Fin net.numPairs → ℝ) :
    ∑ n : Fin net.numPairs, f n = f ⟨0, net.numPairs_pos⟩ :=
  Finset.sum_eq_single ⟨0, net.numPairs_pos⟩
    (fun m _ hm ↦ absurd (Fin.ext (by omega)) hm)
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)

private lemma sum_ant_one {net : NomaNetwork} (h : net.numAntennas = 1) {α : Type*}
    [AddCommMonoid α] (f : Fin net.numAntennas → α) :
    ∑ i : Fin net.numAntennas, f i = f ⟨0, net.numAntennas_pos⟩ :=
  Finset.sum_eq_single ⟨0, net.numAntennas_pos⟩
    (fun m _ hm ↦ absurd (Fin.ext (by omega)) hm)
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)

private noncomputable def scaCounterexampleNet : NomaNetwork where
  numPairs := 1
  numAntennas := 1
  radius := 50
  altitude := 100
  beaconX := -100
  beaconY := 0
  userPos := fun _ k ↦ WithLp.toLp 2 ![if k = 0 then 0 else 1, 0, 0]
  cycleTime := 1
  bandwidth := 1
  refPathLoss := 10001
  pathLossExp := 2
  wavelength := 1 / 8
  antennaSpacing := 1 / 16
  beaconPower := 5000 / 10001
  harvestEff := 4 / 5
  rfChainPower := 1 / 10
  userCircuitPower := 14 / 10
  rotaryWing :=
    { p0 := 1, pi := 1, uTip := 200, v0 := 36 / 5, d0 := 3 / 10, solidity := 1 / 20,
      airDensity := 49 / 40, discArea := 79 / 100, p0_pos := by norm_num, pi_pos := by norm_num,
      uTip_pos := by norm_num, v0_pos := by norm_num, d0_pos := by norm_num,
      solidity_pos := by norm_num, airDensity_pos := by norm_num, discArea_pos := by norm_num }
  minRate := 1 / 10
  perAntennaMaxPower := 17 / 40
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

private noncomputable def scaCounterexampleWPU :
    EuclideanSpace ℂ (Fin scaCounterexampleNet.numAntennas) :=
  ulaSteeringVec scaCounterexampleNet.numAntennas scaCounterexampleNet.antennaSpacing
    scaCounterexampleNet.wavelength (aodPB scaCounterexampleNet 0 0)

private noncomputable def scaCounterexampleQ :
    Fin scaCounterexampleNet.numPairs → EuclideanSpace ℂ (Fin scaCounterexampleNet.numAntennas) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)

private noncomputable def scaCounterexampleAlpha :
    Fin scaCounterexampleNet.numPairs → Fin 2 → ℝ :=
  fun _ _ ↦ 1 / 2

private lemma scaCounterexample_props :
    let net := scaCounterexampleNet
    let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
    (∀ τ : ℝ, wptHarvestedPower net 0 0 τ scaCounterexampleWPU = τ / (5 * (1 - τ))) ∧
      (∀ τ : ℝ, totalEnergy net 0 0 τ scaCounterexampleWPU =
        (1 / 10) * τ + τ / (5 * (1 - τ)) + 49 / 10) ∧
      (∀ m, ‖scaCounterexampleQ m‖ = 1) ∧
      beamformedGain net 0 0 scaCounterexampleQ n0 0 = 10001 / 10000 ∧
      beamformedGain net 0 0 scaCounterexampleQ n0 1 = 1 := by
  intro net n0
  let i0 : Fin net.numAntennas := ⟨0, net.numAntennas_pos⟩
  have hM : (net.numAntennas : ℝ) = 1 := Nat.cast_one
  have hN : (net.numPairs : ℝ) = 1 := Nat.cast_one
  have hdistPB_pos : 0 < distPB net 0 0 := distPB_pos net 0 0
  have hdistPB_sq : distPB net 0 0 ^ 2 = 20000 := by
    rw [distPB_sq_eq]; simp [net, scaCounterexampleNet]; norm_num
  have hplPB : pathLossPB net 0 0 = 10001 / 20000 := by
    rw [pathLossPB_apply]
    have href : net.refPathLoss = 10001 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hdistPB_pos.le, Real.rpow_natCast, hdistPB_sq]
    norm_num
  have hPT : ∀ τ : ℝ, wptHarvestedPower net 0 0 τ scaCounterexampleWPU = τ / (5 * (1 - τ)) := by
    intro τ
    rw [scaCounterexampleWPU, wptHarvestedPower_eq_of_steering]
    have hT : net.cycleTime = 1 := rfl
    have hP : net.beaconPower = 5000 / 10001 := rfl
    have hxi : net.harvestEff = 4 / 5 := rfl
    rw [hM, hplPB, hT, hP, hxi, show (1 : ℝ) - τ = 1 - τ by ring,
      div_eq_mul_inv (τ : ℝ) (5 * (1 - τ)), mul_inv_rev]
    ring
  have hEsum : ∀ τ : ℝ,
      totalEnergy net 0 0 τ scaCounterexampleWPU = (1 / 10) * τ + τ / (5 * (1 - τ)) + 49 / 10 := by
    intro τ
    rw [totalEnergy_apply, uavHoverPower_apply, propulsionPower_zero, hPT τ]
    have hpa : net.rfChainPower = 1 / 10 := rfl
    have hpu : net.userCircuitPower = 14 / 10 := rfl
    have hp0 : net.rotaryWing.p0 = 1 := rfl
    have hpi : net.rotaryWing.pi = 1 := rfl
    have hT : net.cycleTime = 1 := rfl
    rw [hM, hN, hpa, hpu, hp0, hpi, hT]
    ring
  have hq_norm : ∀ m, ‖scaCounterexampleQ m‖ = 1 := by
    intro m
    have hsq : ‖scaCounterexampleQ m‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, sum_ant_one rfl]
      simp [scaCounterexampleQ]
    exact (sq_eq_sq₀ (norm_nonneg (scaCounterexampleQ m)) zero_le_one).mp
      (by simpa only [one_pow] using hsq)
  have hdpos : ∀ k : Fin 2, 0 < distUser net 0 0 n0 k := fun k ↦
    distUser_pos net 0 0 n0 k (by fin_cases k <;> simp [net, scaCounterexampleNet])
  have hg_eq : ∀ k : Fin 2,
      beamformedGain net 0 0 scaCounterexampleQ n0 k = pathLossUser net 0 0 n0 k := by
    intro k
    have hplpos : 0 < pathLossUser net 0 0 n0 k := pathLossUser_pos net 0 0 n0 k (hdpos k)
    rw [beamformedGain_apply]
    have hinner : inner ℂ (userChannelVec net 0 0 n0 k) (scaCounterexampleQ n0) =
        star (userChannelVec net 0 0 n0 k i0) := by
      rw [PiLp.inner_apply, sum_ant_one rfl]
      simp [scaCounterexampleQ, i0]
    let ang : ℝ := 2 * Real.pi * ((i0 : ℕ) : ℝ) * net.antennaSpacing /
      net.wavelength * Real.cos (aodUser net 0 0 n0 k)
    have hexp_norm : ‖Complex.exp (Complex.I * (ang : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hentry : ‖userChannelVec net 0 0 n0 k i0‖ =
        Real.sqrt (1 * pathLossUser net 0 0 n0 k) * (1 / Real.sqrt 1) := by
      change ‖((Real.sqrt ((net.numAntennas : ℝ) * pathLossUser net 0 0 n0 k) : ℝ) : ℂ) *
        (((1 / Real.sqrt (net.numAntennas : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ang : ℂ)))‖ = _
      rw [hM, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    rw [hinner, norm_star, hentry, Real.sqrt_one, div_one, mul_one, one_mul,
      Real.sq_sqrt hplpos.le]
  have hgain_val : ∀ (k : Fin 2) (dsq : ℝ), distUser net 0 0 n0 k ^ 2 = dsq →
      beamformedGain net 0 0 scaCounterexampleQ n0 k = 10001 / dsq := by
    intro k dsq hdsq
    rw [hg_eq k, pathLossUser_apply]
    have href : net.refPathLoss = 10001 := rfl
    have hexp : net.pathLossExp = 2 := rfl
    rw [href, hexp, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hdpos k).le, Real.rpow_natCast, hdsq, div_eq_mul_inv]
  have hg0 : beamformedGain net 0 0 scaCounterexampleQ n0 0 = 10001 / 10000 :=
    hgain_val 0 10000 (by rw [distUser_sq_eq]; simp [net, scaCounterexampleNet]; norm_num)
  have hg1 : beamformedGain net 0 0 scaCounterexampleQ n0 1 = 1 := by
    rw [hgain_val 1 10001 (by rw [distUser_sq_eq]; simp [net, scaCounterexampleNet]; norm_num)]
    norm_num
  exact ⟨hPT, hEsum, hq_norm, hg0, hg1⟩

private lemma scaCounterexample_ee_formula (p0 τ0 : ℝ) (hp0 : 0 ≤ p0) :
    energyEfficiency scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU scaCounterexampleQ
        (fun _ ↦ p0) scaCounterexampleAlpha =
      (1 - τ0) * (Real.log (1 + (1 / 2) * p0 * (10001 / 10000)) +
        Real.log (1 + p0) - Real.log (1 + (1 / 2) * p0)) /
        (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) := by
  obtain ⟨_, _, _, hg0, hg1⟩ := scaCounterexample_props
  have hα_nonneg : ∀ n k, 0 ≤ scaCounterexampleAlpha n k :=
    fun _ _ ↦ by dsimp [scaCounterexampleAlpha]; norm_num
  rw [energyEfficiency_eq_diff_of_logs scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU
      scaCounterexampleQ (fun _ ↦ p0) scaCounterexampleAlpha (fun _ ↦ hp0) hα_nonneg,
    sum_fin_one rfl, sum_fin_one rfl, sum_fin_one rfl]
  have hT : scaCounterexampleNet.cycleTime = 1 := rfl
  have hB : scaCounterexampleNet.bandwidth = 1 := rfl
  have hα0 : scaCounterexampleAlpha ⟨0, scaCounterexampleNet.numPairs_pos⟩ 0 = 1 / 2 := rfl
  have hα1 : scaCounterexampleAlpha ⟨0, scaCounterexampleNet.numPairs_pos⟩ 1 = 1 / 2 := rfl
  rw [hα0, hα1, hg0, hg1, hT, hB, mul_one, Real.logb, Real.logb, Real.logb,
    show (1 : ℝ) + (1 / 2 : ℝ) * p0 * 1 + (1 / 2 : ℝ) * p0 * 1 = 1 + p0 by ring,
    show (1 : ℝ) + (1 / 2 : ℝ) * p0 * 1 = 1 + (1 / 2 : ℝ) * p0 by ring]
  ring

private lemma scaCounterexample_sca_formula (pRef0 τRef p0 τ0 : ℝ) :
    scaMinorantP4 scaCounterexampleNet 0 0 scaCounterexampleWPU scaCounterexampleQ
        scaCounterexampleAlpha (fun _ ↦ pRef0) τRef (fun _ ↦ p0) τ0 =
      ((1 - τ0) * (Real.log (1 + (1 / 2) * p0 * (10001 / 10000)) + Real.log (1 + p0)) -
        (1 - τRef) * (Real.log (1 + (1 / 2) * pRef0) +
          ((1 / 2) / (1 + (1 / 2) * pRef0)) * (p0 - pRef0))) /
        (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) := by
  obtain ⟨_, _, _, hg0, hg1⟩ := scaCounterexample_props
  rw [scaMinorantP4_apply, sum_fin_one rfl, sum_fin_one rfl, sum_fin_one rfl, sum_fin_one rfl]
  have hT : scaCounterexampleNet.cycleTime = 1 := rfl
  have hB : scaCounterexampleNet.bandwidth = 1 := rfl
  have hα0 : scaCounterexampleAlpha ⟨0, scaCounterexampleNet.numPairs_pos⟩ 0 = 1 / 2 := rfl
  have hα1 : scaCounterexampleAlpha ⟨0, scaCounterexampleNet.numPairs_pos⟩ 1 = 1 / 2 := rfl
  rw [hα0, hα1, hg0, hg1, hT, hB, mul_one, Real.logb, Real.logb, Real.logb,
    show (1 : ℝ) + (1 / 2 : ℝ) * p0 * 1 + (1 / 2 : ℝ) * p0 * 1 = 1 + p0 by ring,
    show (1 : ℝ) + (1 / 2 : ℝ) * pRef0 * 1 = 1 + (1 / 2 : ℝ) * pRef0 by ring,
    div_eq_mul_inv _ (Real.log 2 * (1 + (1 / 2 : ℝ) * pRef0)),
    mul_inv_rev (Real.log 2) (1 + (1 / 2 : ℝ) * pRef0)]
  ring

private lemma scaCounterexample_ee_decrease_of (p0 τ0 : ℝ) (hp0 : 0 ≤ p0)
    (hτ_lt : τ0 < 17 / 25) (hτ_0 : 0 ≤ τ0) (hpt0 : p0 ≤ τ0 / (5 * (1 - τ0)))
    (hlog_57_40 : Real.log (57 / 40) < 355 / 1000)
    (hlog_97_80_lb : (192 : ℝ) / 1000 < Real.log (97 / 80))
    (hlog_cc_ref_ub : Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) < 193 / 1000) :
    energyEfficiency scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU scaCounterexampleQ
        (fun _ ↦ p0) scaCounterexampleAlpha <
      energyEfficiency scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU scaCounterexampleQ
        (fun _ ↦ 17 / 40) scaCounterexampleAlpha := by
  obtain ⟨_, hEsum, _, _, _⟩ := scaCounterexample_props
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ_lt1 : τ0 < 1 := by linarith
  have hE0_pos : 0 < totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU :=
    totalEnergy_pos scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU hτ_0
      (by change τ0 < 1; exact hτ_lt1)
  have hE_ref_pos : 0 < totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU :=
    totalEnergy_pos scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU (by norm_num)
      (by change (17 : ℝ) / 25 < 1; norm_num)
  rw [scaCounterexample_ee_formula p0 τ0 hp0,
    scaCounterexample_ee_formula (17 / 40) (17 / 25) (by norm_num),
    div_lt_div_iff₀ (mul_pos hlog2_pos hE0_pos) (mul_pos hlog2_pos hE_ref_pos)]
  have hp_ub_num : p0 ≤ 17 / 40 := by
    have h1 : 0 < 1 - τ0 := sub_pos.mpr hτ_lt1
    have h2 : τ0 / (5 * (1 - τ0)) ≤ 17 / 40 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    exact hpt0.trans h2
  have h1τp0 : (1 - τ0) * p0 ≤ τ0 / 5 := by
    have h1 : 0 < 1 - τ0 := sub_pos.mpr hτ_lt1
    rw [le_div_iff₀ (by positivity)] at hpt0
    linarith
  have htan_main :
      Real.log (1 + p0) ≤ Real.log (1 + (17 / 40 : ℝ)) + (40 / 57) * (p0 - 17 / 40) := by
    have hpos : 0 < (1 + p0) / (57 / 40) := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by norm_num)] at hle
    rw [show (1 : ℝ) + (17 / 40 : ℝ) = 57 / 40 by norm_num]
    linarith
  have hcc_mono_diff : Real.log (1 + (1 / 2 : ℝ) * p0 * (10001 / 10000)) -
        Real.log (1 + (1 / 2 : ℝ) * p0) ≤
      Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) -
        Real.log (1 + (1 / 2 : ℝ) * (17 / 40)) := by
    rw [← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (by norm_num) (by norm_num)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hp_ub_num]
  set Φ := Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
    Real.log (1 + (17 / 40 : ℝ)) - Real.log (1 + (1 / 2 : ℝ) * (17 / 40))
  set A0 := (1 - τ0) * (Real.log (1 + (1 / 2 : ℝ) * p0 * (10001 / 10000)) +
    Real.log (1 + p0) - Real.log (1 + (1 / 2 : ℝ) * p0))
  set Aref := (1 - (17 / 25 : ℝ)) * Φ
  have hφ_le : Real.log (1 + (1 / 2 : ℝ) * p0 * (10001 / 10000)) +
      Real.log (1 + p0) - Real.log (1 + (1 / 2 : ℝ) * p0) ≤
      Φ + (40 / 57) * (p0 - 17 / 40) := by
    dsimp [Φ]
    linarith [htan_main, hcc_mono_diff]
  have hΦ_ub : Φ < 356 / 1000 := by
    dsimp [Φ]
    rw [show (1 : ℝ) + (17 / 40 : ℝ) = 57 / 40 by norm_num,
      show (1 : ℝ) + (1 / 2 : ℝ) * (17 / 40) = 97 / 80 by norm_num]
    linarith [hlog_cc_ref_ub, hlog_57_40, hlog_97_80_lb]
  have hAref_ub : Aref < 114 / 1000 := by
    dsimp [Aref]
    linarith [hΦ_ub]
  have hA0_diff : A0 - Aref < -(8 / 100 : ℝ) * (17 / 25 - τ0) := by
    have hmul_le : A0 ≤ (1 - τ0) * (Φ + (40 / 57) * (p0 - 17 / 40)) :=
      mul_le_mul_of_nonneg_left hφ_le (sub_pos.mpr hτ_lt1).le
    have hexp1 : (1 - τ0) * (Φ + (40 / 57) * (p0 - 17 / 40)) - Aref =
        Φ * (17 / 25 - τ0) + (40 / 57) * ((1 - τ0) * p0 - (1 - τ0) * (17 / 40)) := by
      dsimp [Aref]
      ring
    have hexp2 : (1 - τ0) * p0 - (1 - τ0) * (17 / 40) ≤ -(5 / 8 : ℝ) * (17 / 25 - τ0) := by
      linarith [h1τp0]
    have hgap : 0 < (17 : ℝ) / 25 - τ0 := sub_pos.mpr hτ_lt
    have hΦ_gap : Φ * (17 / 25 - τ0) < (356 / 1000 : ℝ) * (17 / 25 - τ0) :=
      mul_lt_mul_of_pos_right hΦ_ub hgap
    linarith
  have hE_diff : totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU -
      totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU ≤
      (21 / 10) * (17 / 25 - τ0) := by
    rw [hEsum (17 / 25), hEsum τ0]
    have h1 : 0 < 1 - τ0 := sub_pos.mpr hτ_lt1
    have hfrac : (17 / 25 : ℝ) / (5 * (1 - 17 / 25)) - τ0 / (5 * (1 - τ0)) =
        5 * (17 / 25 - τ0) / (8 * (1 - τ0)) := by
      field_simp
      ring
    have h8 : 5 * (17 / 25 - τ0) / (8 * (1 - τ0)) ≤ 5 * (17 / 25 - τ0) / (64 / 25) := by
      refine div_le_div_of_nonneg_left (by linarith) (by norm_num) ?_
      linarith
    linarith
  have hE0_lb : (49 : ℝ) / 10 ≤ totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU := by
    rw [hEsum τ0]
    have h1 : 0 ≤ (1 / 10 : ℝ) * τ0 := by positivity
    have h2 : 0 ≤ τ0 / (5 * (1 - τ0)) := div_nonneg hτ_0 (by linarith)
    linarith
  have hA0_pos_or : A0 * totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU <
      Aref * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU := by
    have hsplit : A0 * totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU -
        Aref * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU =
        (A0 - Aref) * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU +
          A0 * (totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU -
            totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) := by
      ring
    have hgap : 0 < (17 : ℝ) / 25 - τ0 := sub_pos.mpr hτ_lt
    have h1 : (A0 - Aref) * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU <
        (-(8 / 100 : ℝ) * (17 / 25 - τ0)) * (49 / 10) := by
      nlinarith [hA0_diff, hE0_lb, hgap]
    have h2 : A0 * (totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU -
          totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) ≤
        (114 / 1000 : ℝ) * ((21 / 10) * (17 / 25 - τ0)) := by
      have hA0_ub2 : A0 ≤ 114 / 1000 := by linarith [hA0_diff, hAref_ub, hgap]
      have hEdiff_nonneg : 0 ≤ totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU -
          totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU := by
        rw [hEsum (17 / 25), hEsum τ0]
        have h1 : 0 < 1 - τ0 := sub_pos.mpr hτ_lt1
        have hfrac : τ0 / (5 * (1 - τ0)) ≤ (17 / 25 : ℝ) / (5 * (1 - 17 / 25)) := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
      by_cases hA0_nn : 0 ≤ A0
      · exact mul_le_mul hA0_ub2 hE_diff hEdiff_nonneg (by norm_num)
      · push Not at hA0_nn
        have hneg : A0 * (totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU -
            totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hA0_nn.le hEdiff_nonneg
        have hpos : (0 : ℝ) ≤ (114 / 1000 : ℝ) * ((21 / 10) * (17 / 25 - τ0)) := by positivity
        linarith
    linarith [hsplit, h1, h2]
  calc A0 * (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU)
    _ = Real.log 2 *
          (A0 * totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU) := by
        ring
    _ < Real.log 2 * (Aref * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) :=
        mul_lt_mul_of_pos_left hA0_pos_or hlog2_pos
    _ = Aref * (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 τ0 scaCounterexampleWPU) := by
        ring

private lemma scaCounterexample_sca_le_of (pStar0 τStar : ℝ) (hpStar0 : 0 ≤ pStar0)
    (hpStar_ub : pStar0 ≤ 17 / 40) (hτ_ge : 17 / 25 ≤ τStar) (hτ_lt1 : τStar < 1) :
    scaMinorantP4 scaCounterexampleNet 0 0 scaCounterexampleWPU scaCounterexampleQ
        scaCounterexampleAlpha (fun _ ↦ 17 / 40) (17 / 25) (fun _ ↦ pStar0) τStar ≤
      scaMinorantP4 scaCounterexampleNet 0 0 scaCounterexampleWPU scaCounterexampleQ
        scaCounterexampleAlpha (fun _ ↦ 17 / 40) (17 / 25) (fun _ ↦ 17 / 40) (17 / 25) := by
  obtain ⟨_, hEsum, _, _, _⟩ := scaCounterexample_props
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hE_ref_pos : 0 < totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU :=
    totalEnergy_pos scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU (by norm_num)
      (by change (17 : ℝ) / 25 < 1; norm_num)
  have hEStar_pos : 0 < totalEnergy scaCounterexampleNet 0 0 τStar scaCounterexampleWPU :=
    totalEnergy_pos scaCounterexampleNet 0 0 τStar scaCounterexampleWPU (by linarith)
      (by change τStar < 1; exact hτ_lt1)
  have hE_ge : totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU ≤
      totalEnergy scaCounterexampleNet 0 0 τStar scaCounterexampleWPU := by
    rw [hEsum (17 / 25), hEsum τStar]
    have h1 : 0 < 1 - τStar := sub_pos.mpr hτ_lt1
    have hfrac : (17 / 25 : ℝ) / (5 * (1 - 17 / 25)) ≤ τStar / (5 * (1 - τStar)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith [hfrac]
  have hφ_le : Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) +
        Real.log (1 + pStar0) - Real.log (97 / 80) - (40 / 97) * (pStar0 - 17 / 40) ≤
      Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
        Real.log (1 + (17 / 40 : ℝ)) - Real.log (97 / 80) -
        (40 / 97) * ((17 / 40 : ℝ) - 17 / 40) := by
    have hcc_mono : Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) ≤
        Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) :=
      Real.log_le_log (by positivity) (by linarith)
    have hce_tan : Real.log (1 + (17 / 40 : ℝ)) - Real.log (1 + pStar0) ≥
        (40 / 57) * (17 / 40 - pStar0) := by
      have hpos : 0 < (1 + pStar0) / (57 / 40) := by positivity
      have hle1 := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by norm_num)] at hle1
      rw [show (1 : ℝ) + (17 / 40 : ℝ) = 57 / 40 by norm_num]
      linarith
    have hslope : (40 / 97 : ℝ) * (17 / 40 - pStar0) ≤ (40 / 57) * (17 / 40 - pStar0) :=
      mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hpStar_ub)
    linarith [hcc_mono, hce_tan, hslope]
  have hnum_le : (1 - τStar) * (Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) +
        Real.log (1 + pStar0)) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * (pStar0 - 17 / 40)) ≤
      (1 - (17 / 25 : ℝ)) * (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
        Real.log (1 + (17 / 40 : ℝ))) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * ((17 / 40 : ℝ) - 17 / 40)) := by
    have hsum_nonneg : 0 ≤ Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) +
        Real.log (1 + pStar0) :=
      add_nonneg (Real.log_nonneg (by linarith [hpStar0])) (Real.log_nonneg (by linarith [hpStar0]))
    have hmul_le : (1 - τStar) * (Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) +
          Real.log (1 + pStar0)) ≤
        (8 / 25 : ℝ) * (Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) +
          Real.log (1 + pStar0)) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
    linarith [hmul_le, hφ_le]
  have hnum_ref_nonneg : 0 ≤ (1 - (17 / 25 : ℝ)) *
      (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
        Real.log (1 + (17 / 40 : ℝ))) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * ((17 / 40 : ℝ) - 17 / 40)) := by
    have hcc_pos : 0 ≤ Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) -
        Real.log (97 / 80) :=
      sub_nonneg.mpr (Real.log_le_log (by norm_num) (by norm_num))
    have hce_pos : 0 ≤ Real.log (1 + (17 / 40 : ℝ)) := Real.log_nonneg (by norm_num)
    have hsplit : (1 - (17 / 25 : ℝ)) *
        (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
          Real.log (1 + (17 / 40 : ℝ))) -
        (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * ((17 / 40 : ℝ) - 17 / 40)) =
        (8 / 25 : ℝ) * ((Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) -
          Real.log (97 / 80)) + Real.log (1 + (17 / 40 : ℝ))) := by ring
    rw [hsplit]
    exact mul_nonneg (by norm_num) (add_nonneg hcc_pos hce_pos)
  rw [scaCounterexample_sca_formula (17 / 40) (17 / 25) pStar0 τStar,
    scaCounterexample_sca_formula (17 / 40) (17 / 25) (17 / 40) (17 / 25)]
  rw [show (1 : ℝ) - 17 / 25 = 8 / 25 by norm_num,
    show (1 : ℝ) + 1 / 2 * (17 / 40) = 97 / 80 by norm_num,
    show (1 / 2 : ℝ) / (97 / 80) = 40 / 97 by norm_num]
  have h1 : ((1 - τStar) * (Real.log (1 + (1 / 2 : ℝ) * pStar0 * (10001 / 10000)) +
        Real.log (1 + pStar0)) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * (pStar0 - 17 / 40))) /
      (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 τStar scaCounterexampleWPU) ≤
      ((8 / 25 : ℝ) * (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
        Real.log (1 + (17 / 40 : ℝ))) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * ((17 / 40 : ℝ) - 17 / 40))) /
      (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 τStar scaCounterexampleWPU) :=
    div_le_div_of_nonneg_right (by linarith [hnum_le]) (mul_pos hlog2_pos hEStar_pos).le
  have h2 : ((8 / 25 : ℝ) * (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
        Real.log (1 + (17 / 40 : ℝ))) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * ((17 / 40 : ℝ) - 17 / 40))) /
      (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 τStar scaCounterexampleWPU) ≤
      ((8 / 25 : ℝ) * (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
        Real.log (1 + (17 / 40 : ℝ))) -
      (8 / 25 : ℝ) * (Real.log (97 / 80) + (40 / 97) * ((17 / 40 : ℝ) - 17 / 40))) /
      (Real.log 2 * totalEnergy scaCounterexampleNet 0 0 (17 / 25) scaCounterexampleWPU) :=
    div_le_div_of_nonneg_left (by linarith [hnum_ref_nonneg]) (mul_pos hlog2_pos hE_ref_pos)
      (mul_le_mul_of_nonneg_left hE_ge hlog2_pos.le)
  exact h1.trans h2

/-- **Erratum Counterexample 2 for `equPT4` and Appendix C `EQ:AP4-2` step `(b)`**: on a concrete
1-pair, 1-antenna network with $R_{\min} = 1/10$, $(p_{\mathrm{ref}}, \tau_{\mathrm{ref}}) =
(17/40, 17/25)$ is feasible for $\mathbf{P3}$/$\mathbf{P4}$, the feasible point
$(p', \tau') = (33/85, 33/50)$ strictly decreases `scaMajorantP4` while strictly decreasing
$\Xi_{\mathrm{EE}}$, and **every** global minimizer $(p^*, \tau^*)$ of the printed subproblem
$\mathbf{P4}$ (`IsOptimalP4`) achieves strictly smaller energy efficiency $\Xi_{\mathrm{EE}}(p^*,
\tau^*) < \Xi_{\mathrm{EE}}(p_{\mathrm{ref}}, \tau_{\mathrm{ref}})$. -/
theorem exists_isOptimalP4_decreases_ee :
    ∃ (net : NomaNetwork)
      (wPU : EuclideanSpace ℂ (Fin net.numAntennas))
      (q : Fin net.numPairs → EuclideanSpace ℂ (Fin net.numAntennas))
      (α : Fin net.numPairs → Fin 2 → ℝ)
      (pRef : Fin net.numPairs → ℝ) (τRef : ℝ)
      (p' : Fin net.numPairs → ℝ) (τ' : ℝ),
      IsFeasibleP3 net 0 0 wPU q α pRef τRef ∧
      IsFeasibleP3 net 0 0 wPU q α p' τ' ∧
      scaMajorantP4 net 0 0 wPU q α pRef τRef p' τ' <
        scaMajorantP4 net 0 0 wPU q α pRef τRef pRef τRef ∧
      energyEfficiency net 0 0 τ' wPU q p' α <
        energyEfficiency net 0 0 τRef wPU q pRef α ∧
      (∃ pStar τStar, IsOptimalP4 net 0 0 wPU q α pRef τRef pStar τStar) ∧
      ∀ pStar τStar, IsOptimalP4 net 0 0 wPU q α pRef τRef pStar τStar →
        energyEfficiency net 0 0 τStar wPU q pStar α <
          energyEfficiency net 0 0 τRef wPU q pRef α := by
  let net := scaCounterexampleNet
  have hN_nat : net.numPairs = 1 := rfl
  let wPU := scaCounterexampleWPU
  let q := scaCounterexampleQ
  let α := scaCounterexampleAlpha
  let n0 : Fin net.numPairs := ⟨0, net.numPairs_pos⟩
  let pRef : Fin net.numPairs → ℝ := fun _ ↦ 17 / 40
  let τRef : ℝ := 17 / 25
  let p' : Fin net.numPairs → ℝ := fun _ ↦ 33 / 85
  let τ' : ℝ := 33 / 50
  have hn_eq : ∀ n : Fin net.numPairs, n = n0 :=
    fun n ↦ Fin.ext (Nat.lt_one_iff.mp (hN_nat ▸ n.isLt))
  obtain ⟨hPT, hEsum, hq_norm, hg0, hg1⟩ := scaCounterexample_props
  have hfeas_of : ∀ (p0 τ0 : ℝ), (1 / 4 : ℝ) ≤ p0 → p0 ≤ 17 / 40 →
      0 ≤ τ0 → τ0 < 1 → p0 ≤ τ0 / (5 * (1 - τ0)) →
      IsFeasibleP3 net 0 0 wPU q α (fun _ ↦ p0) τ0 := by
    intro p0 τ0 hp0_lb hp0_ub hτ0_0 hτ0_1 hpt_le
    have hT : net.cycleTime = 1 := rfl
    have hB : net.bandwidth = 1 := rfl
    have hmin : net.minRate = 1 / 10 := rfl
    have hPmax : net.perAntennaMaxPower = 17 / 40 := rfl
    refine ⟨fun _ ↦ by linarith, ?_, ⟨hτ0_0, by linarith⟩, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
    · rw [sum_fin_one rfl, hPT τ0]
      exact hpt_le
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge_tenth ?_
      rw [ccSnr_apply, ← beamformedGain_apply, hg0]
      change (1 : ℝ) / 10 ≤ (1 / 2) * p0 * (10001 / 10000)
      linarith
    · rw [hn_eq n, userRate_apply, hB, hmin, one_mul]
      refine logb_two_ge_tenth_of_ge_tenth ?_
      rw [ceSinr_apply, ← beamformedGain_apply, hg1]
      change (1 : ℝ) / 10 ≤ (1 / 2 * p0 * 1) / (1 + 1 / 2 * p0 * 1)
      have hden : 0 < 1 + (1 / 2 : ℝ) * p0 * 1 := by linarith
      rw [le_div_iff₀ hden]
      linarith
    · rw [sum_fin_one rfl, hq_norm n0, one_pow, mul_one, hPmax]
      exact hp0_ub
  have hFeasRef : IsFeasibleP3 net 0 0 wPU q α pRef τRef :=
    hfeas_of (17 / 40) (17 / 25) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hFeasP' : IsFeasibleP3 net 0 0 wPU q α p' τ' :=
    hfeas_of (33 / 85) (33 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_57_40 : Real.log (57 / 40) < 35418 / 100000 := by
    refine log_lt_of_exp_bound (by norm_num) (by norm_num) (by norm_num) 8 (by decide) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hlog_118_85 : (32803 : ℝ) / 100000 < Real.log (118 / 85) := by
    refine lt_log_of_exp_bound (by norm_num) (by norm_num) 8 (by decide) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hlog_97_80_lb : (19268 : ℝ) / 100000 < Real.log (97 / 80) := by
    refine lt_log_of_exp_bound (by norm_num) (by norm_num) 8 (by decide) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hlog_97_80_ub : Real.log (97 / 80) < 19269 / 100000 := by
    refine log_lt_of_exp_bound (by norm_num) (by norm_num) (by norm_num) 8 (by decide) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hlog_cc_p'_lb : (17742 : ℝ) / 100000 <
      Real.log (1 + (1 / 2 : ℝ) * (33 / 85) * (10001 / 10000)) := by
    refine lt_log_of_exp_bound (by norm_num) (by norm_num) 8 (by decide) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hlog_cc_ref_ub :
      Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) < 19271 / 100000 := by
    refine log_lt_of_exp_bound (by norm_num) (by norm_num) (by norm_num) 8 (by decide) ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hE_ref_pos : 0 < totalEnergy net 0 0 τRef wPU :=
    totalEnergy_pos net 0 0 τRef wPU (by norm_num) (by change (17 : ℝ) / 25 < 1; norm_num)
  have hE_p'_pos : 0 < totalEnergy net 0 0 τ' wPU :=
    totalEnergy_pos net 0 0 τ' wPU (by norm_num) (by change (33 : ℝ) / 50 < 1; norm_num)
  have hE_p'_lt : totalEnergy net 0 0 τ' wPU < totalEnergy net 0 0 τRef wPU := by
    rw [hEsum τ', hEsum τRef]
    norm_num [τ', τRef]
  have hSca_lt : scaMajorantP4 net 0 0 wPU q α pRef τRef p' τ' <
      scaMajorantP4 net 0 0 wPU q α pRef τRef pRef τRef := by
    rw [← neg_scaMinorantP4, ← neg_scaMinorantP4, neg_lt_neg_iff]
    change scaMinorantP4 net 0 0 wPU q α (fun _ ↦ 17 / 40) (17 / 25) (fun _ ↦ 17 / 40) (17 / 25) <
      scaMinorantP4 net 0 0 wPU q α (fun _ ↦ 17 / 40) (17 / 25) (fun _ ↦ 33 / 85) (33 / 50)
    rw [scaCounterexample_sca_formula (17 / 40) (17 / 25) (17 / 40) (17 / 25),
      scaCounterexample_sca_formula (17 / 40) (17 / 25) (33 / 85) (33 / 50)]
    rw [show (1 : ℝ) - 17 / 25 = 8 / 25 by norm_num,
      show (1 : ℝ) - 33 / 50 = 17 / 50 by norm_num,
      show (1 : ℝ) + (17 / 40 : ℝ) = 57 / 40 by norm_num,
      show (1 : ℝ) + (33 / 85 : ℝ) = 118 / 85 by norm_num,
      show (1 : ℝ) + 1 / 2 * (17 / 40) = 97 / 80 by norm_num]
    have hnum_ref_ub : (8 / 25 : ℝ) * (Real.log (1 + (1 / 2 : ℝ) * (17 / 40) * (10001 / 10000)) +
          Real.log (57 / 40)) -
        (8 / 25 : ℝ) * (Real.log (97 / 80) + (1 / 2 / (97 / 80)) * ((17 / 40 : ℝ) - 17 / 40)) <
        (1134 : ℝ) / 10000 := by linarith [hlog_cc_ref_ub, hlog_57_40, hlog_97_80_lb]
    have hnum_p'_lb : (1150 : ℝ) / 10000 <
        (17 / 50 : ℝ) * (Real.log (1 + (1 / 2 : ℝ) * (33 / 85) * (10001 / 10000)) +
          Real.log (118 / 85)) -
        (8 / 25 : ℝ) * (Real.log (97 / 80) + (1 / 2 / (97 / 80)) * ((33 / 85 : ℝ) - 17 / 40)) := by
      linarith [hlog_cc_p'_lb, hlog_118_85, hlog_97_80_ub]
    have hdiv1 := div_lt_div_of_pos_right hnum_ref_ub (mul_pos hlog2_pos hE_ref_pos)
    have hdiv2 := div_lt_div_of_pos_right hnum_p'_lb (mul_pos hlog2_pos hE_p'_pos)
    have hdiv_mid : ((1134 : ℝ) / 10000) / (Real.log 2 * totalEnergy net 0 0 (17 / 25) wPU) ≤
        ((1150 : ℝ) / 10000) / (Real.log 2 * totalEnergy net 0 0 (33 / 50) wPU) := by
      have h1 : ((1134 : ℝ) / 10000) / (Real.log 2 * totalEnergy net 0 0 (17 / 25) wPU) ≤
          ((1150 : ℝ) / 10000) / (Real.log 2 * totalEnergy net 0 0 (17 / 25) wPU) :=
        div_le_div_of_nonneg_right (by norm_num) (mul_pos hlog2_pos hE_ref_pos).le
      have h2 : ((1150 : ℝ) / 10000) / (Real.log 2 * totalEnergy net 0 0 (17 / 25) wPU) ≤
          ((1150 : ℝ) / 10000) / (Real.log 2 * totalEnergy net 0 0 (33 / 50) wPU) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hlog2_pos hE_p'_pos)
          (mul_le_mul_of_nonneg_left hE_p'_lt.le hlog2_pos.le)
      exact h1.trans h2
    exact lt_trans hdiv1 (lt_of_le_of_lt hdiv_mid hdiv2)
  have hexists_opt4 :
      ∃ pStar τStar, IsOptimalP4 net 0 0 wPU q α pRef τRef pStar τStar := by
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (17 / 40) ×ˢ Set.Icc (0 : ℝ) (17 / 25)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    let S : Set (ℝ × ℝ) := { pt ∈ K | IsFeasibleP3 net 0 0 wPU q α (fun _ ↦ pt.1) pt.2 }
    have hp0_cont : Continuous (fun pt : K ↦ pt.1.1) := continuous_fst.comp continuous_subtype_val
    have hτ_cont : Continuous (fun pt : K ↦ pt.1.2) := continuous_snd.comp continuous_subtype_val
    have hS_closed :
        IsClosed { pt : K | IsFeasibleP3 net 0 0 wPU q α (fun _ ↦ pt.1.1) pt.1.2 } := by
      have hwpt_cont : Continuous (fun pt : K ↦ wptHarvestedPower net 0 0 pt.1.2 wPU) := by
        have hfun : (fun pt : K ↦ wptHarvestedPower net 0 0 pt.1.2 wPU) =
            fun pt : K ↦ pt.1.2 / (5 * (1 - pt.1.2)) := funext fun pt ↦ hPT pt.1.2
        rw [hfun]
        exact hτ_cont.div (continuous_const.mul (continuous_const.sub hτ_cont)) fun pt ↦ by
          change (5 : ℝ) * (1 - pt.1.2) ≠ 0
          have hτ : pt.1.2 ≤ 17 / 25 := pt.2.2.2
          linarith
      have hcc_cont : Continuous
          (fun pt : K ↦ userRate net.bandwidth (ccSnr net 0 0 q (fun _ ↦ pt.1.1) α n0)) := by
        have hfun : (fun pt : K ↦
              userRate net.bandwidth (ccSnr net 0 0 q (fun _ ↦ pt.1.1) α n0)) =
            fun pt : K ↦
              Real.log (1 + (1 / 2 : ℝ) * pt.1.1 * (10001 / 10000)) / Real.log 2 := by
          ext pt
          have hB : net.bandwidth = 1 := rfl
          have hα0 : α n0 0 = 1 / 2 := rfl
          rw [userRate_apply, ccSnr_apply, ← beamformedGain_apply, hB, one_mul, hα0, hg0,
            Real.logb]
        rw [hfun]
        refine (Continuous.log
          (continuous_const.add ((continuous_const.mul hp0_cont).mul continuous_const))
          fun pt ↦ ?_).div_const _
        change 1 + (1 / 2 : ℝ) * pt.1.1 * (10001 / 10000) ≠ 0
        have hp_nn : 0 ≤ pt.1.1 := pt.2.1.1
        positivity
      have hce_cont : Continuous
          (fun pt : K ↦ userRate net.bandwidth (ceSinr net 0 0 q (fun _ ↦ pt.1.1) α n0)) := by
        have hfun : (fun pt : K ↦
              userRate net.bandwidth (ceSinr net 0 0 q (fun _ ↦ pt.1.1) α n0)) =
            fun pt : K ↦ Real.log (1 + ((1 / 2 : ℝ) * pt.1.1) / (1 + (1 / 2 : ℝ) * pt.1.1)) /
              Real.log 2 := by
          ext pt
          have hB : net.bandwidth = 1 := rfl
          have hα0 : α n0 0 = 1 / 2 := rfl
          have hα1 : α n0 1 = 1 / 2 := rfl
          rw [userRate_apply, ceSinr_apply, ← beamformedGain_apply, hB, one_mul, hα0, hα1, hg1]
          simp only [mul_one, Real.logb]
        rw [hfun]
        refine (Continuous.log (continuous_const.add ((continuous_const.mul hp0_cont).div
          (continuous_const.add (continuous_const.mul hp0_cont)) fun pt ↦ by
            change 1 + (1 / 2 : ℝ) * pt.1.1 ≠ 0
            have hp_nn : 0 ≤ pt.1.1 := pt.2.1.1
            positivity))
          fun pt ↦ ?_).div_const _
        change 1 + (1 / 2 : ℝ) * pt.1.1 / (1 + (1 / 2 : ℝ) * pt.1.1) ≠ 0
        have hp_nn : 0 ≤ pt.1.1 := pt.2.1.1
        positivity
      have heq_set :
          { pt : K | IsFeasibleP3 net 0 0 wPU q α (fun _ ↦ pt.1.1) pt.1.2 } =
          { pt : K | pt.1.1 ≤ wptHarvestedPower net 0 0 pt.1.2 wPU } ∩
          { pt : K |
            net.minRate ≤ userRate net.bandwidth (ccSnr net 0 0 q (fun _ ↦ pt.1.1) α n0) } ∩
          { pt : K |
            net.minRate ≤ userRate net.bandwidth (ceSinr net 0 0 q (fun _ ↦ pt.1.1) α n0) } := by
        ext pt
        have hp0 : 0 ≤ pt.1.1 := pt.2.1.1
        have hτ0 : 0 ≤ pt.1.2 := pt.2.2.1
        have hτT : pt.1.2 < net.cycleTime := by
          have hT : net.cycleTime = 1 := rfl
          linarith [pt.2.2.2]
        have hpac : (∑ n : Fin net.numPairs, pt.1.1 * ‖q n‖ ^ 2) ≤ net.perAntennaMaxPower := by
          rw [sum_fin_one rfl, hq_norm n0, one_pow, mul_one]
          exact pt.2.1.2
        have hsum_p :
            (∑ _n : Fin net.numPairs, pt.1.1) = pt.1.1 :=
          sum_fin_one (net := net) rfl (fun _ ↦ pt.1.1)
        simp only [isFeasibleP3_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · intro hf
          exact ⟨⟨hsum_p ▸ hf.2.1, hf.2.2.2.1 n0⟩, hf.2.2.2.2.1 n0⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨fun _ ↦ hp0, by rw [hsum_p]; exact h1, ⟨hτ0, hτT⟩,
            fun n ↦ (hn_eq n).symm ▸ h2, fun n ↦ (hn_eq n).symm ▸ h3, hpac⟩
      rw [heq_set]
      exact ((isClosed_le hp0_cont hwpt_cont).inter (isClosed_le continuous_const hcc_cont)).inter
        (isClosed_le continuous_const hce_cont)
    have hS_comp : IsCompact S := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
      have himg : Subtype.val ''
          { pt : K | IsFeasibleP3 net 0 0 wPU q α (fun _ ↦ pt.1.1) pt.1.2 } = S := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
          exists_eq_right, S]
        tauto
      rw [← himg]
      exact hS_closed.isCompact.image continuous_subtype_val
    have hmaj_cont : Continuous (fun pt : K ↦
        scaMajorantP4 net 0 0 wPU q α pRef τRef (fun _ ↦ pt.1.1) pt.1.2) := by
      have hfun : (fun pt : K ↦
            scaMajorantP4 net 0 0 wPU q α pRef τRef (fun _ ↦ pt.1.1) pt.1.2) =
          fun pt : K ↦ -(((1 - pt.1.2) *
            (Real.log (1 + (1 / 2 : ℝ) * pt.1.1 * (10001 / 10000)) +
              Real.log (1 + pt.1.1)) -
            (1 - τRef) * (Real.log (1 + (1 / 2 : ℝ) * (17 / 40)) +
              ((1 / 2 : ℝ) / (1 + (1 / 2 : ℝ) * (17 / 40))) * (pt.1.1 - 17 / 40))) /
            (Real.log 2 * totalEnergy net 0 0 pt.1.2 wPU)) := by
        ext pt
        rw [← neg_scaMinorantP4]
        congr 1
        exact scaCounterexample_sca_formula (17 / 40) τRef pt.1.1 pt.1.2
      rw [hfun]
      have hE_cont : Continuous (fun pt : K ↦ totalEnergy net 0 0 pt.1.2 wPU) := by
        have hEfun : (fun pt : K ↦ totalEnergy net 0 0 pt.1.2 wPU) =
            fun pt : K ↦ (1 / 10 : ℝ) * pt.1.2 + pt.1.2 / (5 * (1 - pt.1.2)) + 49 / 10 :=
          funext fun pt ↦ hEsum pt.1.2
        rw [hEfun]
        exact ((continuous_const.mul hτ_cont).add
          (hτ_cont.div (continuous_const.mul (continuous_const.sub hτ_cont)) fun pt ↦ by
            change (5 : ℝ) * (1 - pt.1.2) ≠ 0
            have hτ : pt.1.2 ≤ 17 / 25 := pt.2.2.2
            linarith)).add continuous_const
      have hlog_cc : Continuous (fun pt : K ↦
          Real.log (1 + (1 / 2 : ℝ) * pt.1.1 * (10001 / 10000))) :=
        Continuous.log (continuous_const.add ((continuous_const.mul hp0_cont).mul continuous_const))
          fun pt ↦ by
            have hp_nn : 0 ≤ pt.1.1 := pt.2.1.1
            positivity
      have hlog_ce : Continuous (fun pt : K ↦ Real.log (1 + pt.1.1)) :=
        Continuous.log (continuous_const.add hp0_cont) fun pt ↦ by
          have hp_nn : 0 ≤ pt.1.1 := pt.2.1.1
          positivity
      refine (((((continuous_const.sub hτ_cont).mul (hlog_cc.add hlog_ce)).sub
        (continuous_const.mul (continuous_const.add (continuous_const.mul
          (hp0_cont.sub continuous_const))))).div
        (continuous_const.mul hE_cont) fun pt ↦ ?_).neg)
      change Real.log 2 * totalEnergy net 0 0 pt.1.2 wPU ≠ 0
      have hτT : pt.1.2 < net.cycleTime := by
        have hT : net.cycleTime = 1 := rfl
        linarith [pt.2.2.2]
      exact (mul_pos hlog2_pos (totalEnergy_pos net 0 0 pt.1.2 wPU pt.2.2.1 hτT)).ne'
    have hmaj_cont_S : ContinuousOn
        (fun pt : ℝ × ℝ ↦ scaMajorantP4 net 0 0 wPU q α pRef τRef (fun _ ↦ pt.1) pt.2) S :=
      (continuousOn_iff_continuous_domRestrict.mpr hmaj_cont).mono fun _ h ↦ h.1
    have hp'_mem_S : ((33 : ℝ) / 85, τ') ∈ S :=
      ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, hFeasP'⟩
    obtain ⟨⟨p0Star, τStar⟩, hmem, hmin⟩ :=
      hS_comp.exists_isMinOn ⟨((33 : ℝ) / 85, τ'), hp'_mem_S⟩ hmaj_cont_S
    refine ⟨fun _ ↦ p0Star, τStar, hmem.2, fun p'' τ'' hf'' ↦ ?_⟩
    have hp''_fun : p'' = fun _ ↦ p'' n0 := by ext n; rw [hn_eq n]
    have hp''0 : 0 ≤ p'' n0 := hf''.1 n0
    have hp''_ub : p'' n0 ≤ 17 / 40 := by
      have hpac := hf''.2.2.2.2.2
      rw [sum_fin_one rfl, hq_norm n0, one_pow, mul_one] at hpac
      exact hpac
    have hτ''0 : 0 ≤ τ'' := hf''.2.2.1.1
    have hτ''1 : τ'' < 1 := hf''.2.2.1.2
    rw [hp''_fun]
    by_cases hτ_le : τ'' ≤ 17 / 25
    · exact isMinOn_iff.mp hmin (p'' n0, τ'')
        ⟨⟨⟨hp''0, hp''_ub⟩, ⟨hτ''0, hτ_le⟩⟩, hp''_fun ▸ hf''⟩
    · have hτ_ge : 17 / 25 ≤ τ'' := (lt_of_not_ge hτ_le).le
      have hSca_le := scaCounterexample_sca_le_of (p'' n0) τ'' hp''0 hp''_ub hτ_ge hτ''1
      have hMaj_ref_le :
          scaMajorantP4 net 0 0 wPU q α pRef τRef pRef τRef ≤
            scaMajorantP4 net 0 0 wPU q α pRef τRef (fun _ ↦ p'' n0) τ'' := by
        rw [← neg_scaMinorantP4, ← neg_scaMinorantP4, neg_le_neg_iff]
        exact hSca_le
      have hStar_le_p' :
          scaMajorantP4 net 0 0 wPU q α pRef τRef (fun _ ↦ p0Star) τStar ≤
            scaMajorantP4 net 0 0 wPU q α pRef τRef p' τ' :=
        isMinOn_iff.mp hmin (33 / 85, τ') hp'_mem_S
      linarith [hStar_le_p', hSca_lt, hMaj_ref_le]
  refine ⟨net, wPU, q, α, pRef, τRef, p', τ', hFeasRef, hFeasP', hSca_lt,
    scaCounterexample_ee_decrease_of (33 / 85) τ' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith [hlog_57_40]) (by linarith [hlog_97_80_lb])
      (by linarith [hlog_cc_ref_ub]),
    hexists_opt4, fun pStar τStar hOpt ↦ ?_⟩
  have hpStar_fun : pStar = fun _ ↦ pStar n0 := by
    ext n
    rw [hn_eq n]
  rw [hpStar_fun]
  have hpStar0 : 0 ≤ pStar n0 := hOpt.1.1 n0
  have hτStar0 : 0 ≤ τStar := hOpt.1.2.2.1.1
  have hτStar1 : τStar < 1 := hOpt.1.2.2.1.2
  have hptStar : pStar n0 ≤ τStar / (5 * (1 - τStar)) := by
    have hsum := hOpt.1.2.1
    rw [sum_fin_one rfl, hPT τStar] at hsum
    exact hsum
  have hτStar_lt : τStar < 17 / 25 := by
    by_contra! hge
    have hpStar_ub : pStar n0 ≤ 17 / 40 := by
      have hpac := hOpt.1.2.2.2.2.2
      rw [sum_fin_one rfl, hq_norm n0, one_pow, mul_one] at hpac
      exact hpac
    have hSca_star_le := scaCounterexample_sca_le_of (pStar n0) τStar hpStar0 hpStar_ub hge hτStar1
    have hOpt_le := hOpt.2 p' τ' hFeasP'
    rw [hpStar_fun] at hOpt_le
    rw [← neg_scaMinorantP4, ← neg_scaMinorantP4, neg_le_neg_iff] at hOpt_le
    rw [← neg_scaMinorantP4, ← neg_scaMinorantP4, neg_lt_neg_iff] at hSca_lt
    change scaMinorantP4 net 0 0 wPU q α (fun _ ↦ 17 / 40) (17 / 25) (fun _ ↦ 17 / 40) (17 / 25) <
      scaMinorantP4 net 0 0 wPU q α (fun _ ↦ 17 / 40) (17 / 25) p' τ' at hSca_lt
    change scaMinorantP4 net 0 0 wPU q α (fun _ ↦ 17 / 40) (17 / 25) p' τ' ≤
      scaMinorantP4 net 0 0 wPU q α (fun _ ↦ 17 / 40) (17 / 25) (fun _ ↦ pStar n0) τStar at hOpt_le
    linarith [hSca_lt, hOpt_le, hSca_star_le]
  exact scaCounterexample_ee_decrease_of (pStar n0) τStar hpStar0 hτStar_lt hτStar0 hptStar
    (by linarith [hlog_57_40]) (by linarith [hlog_97_80_lb]) (by linarith [hlog_cc_ref_ub])

end ErrataCounterexamples

end Papers.arxiv_2204_09350

end
