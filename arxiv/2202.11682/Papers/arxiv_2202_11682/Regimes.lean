module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryAmpMask
public import Papers.arxiv_2202_11682.Policies
public import Papers.arxiv_2202_11682.NoBattery

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytical Operating Regimes, Operational Synthesis, and Section V Numerical Analysis

Formalization of Section V (*Numerical Results*), the missing analytical properties from
Sections III-A and III-C (`isit_final.tex:129-188`), operational synthesis bridges, and
numerical counterexamples with sharp repairs (`isit_final.tex:253`) for Omur Ozel, Aylin Yener,
and Sennur Ulukus, *"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`):

1. **Zero-wait, geometric, and age-constrained capacity bridge**:
   `zeroWaitPMF_eq_geomInterUpdatePMF`, `isAgeFeasible_zeroWaitPMF_iff`, and
   `zeroWaitOptimalRate_le_ageConstrainedCapacity`.
2. **Loose average AoI regime ($0 < q \le 1 / 2$, $1 / q \le c_p$, $\frac{2 - q}{2 q} \le c_a$)**:
   `ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI`,
   `zeroWaitOptimalRate_eq_ageConstrainedCapacity_of_loose_avgAoI`,
   `inInfBatteryAmpRegion_sub_of_loose_avgAoI`, `inInfBatteryAmpRegion_max_delta_of_loose_avgAoI`,
   and `waitAndTransmit_rate_lt_zeroWait_of_two_le`.
3. **Low-energy benchmark $q = 1 / 5$**:
   `minPeakAoIZero_one_fifth`, `minPeakAoIInf_one_fifth`, `minAvgAoIZero_one_fifth`,
   `minAvgAoIInf_one_fifth`, `zeroWaitFeasibleG_empty_of_lt_four_point_five`,
   `ageFeasibleSet_empty_of_lt_two_point_five`,
   `eq_pureInterUpdatePMF_five_of_mem_ageFeasibleSet_two_point_five`,
   `ageConstrainedCapacity_two_point_five_one_fifth`,
   `waitAndTransmitPMF_four_half_mem_ageFeasibleSet`,
   `timingRate_waitAndTransmitPMF_four_half`,
   `two_fifths_le_ageConstrainedCapacity_three_one_fifth`,
   and `inInfBatteryAmpRegion_three_one_fifth_witness`.
4. **Infinite-battery dominance over zero-battery**:
   `minAvgAoIInf_lt_minAvgAoIZero`, `zeroBatteryAmp_subset_infBatteryAmp`, and
   `strict_amp_gap_zero_vs_inf_battery`.
5. **State masking regimes and $c_a \leftrightarrow c_p$ redundancy for $B_{\max} = 0$**:
   `zeroBattery_avgAoI_le_iff_peakAoI_le`, `minPeakAoIZero_half`,
   `zeroBatteryPeakAoI_half_le_three_iff`, `peakOnlyCapacity_half_eq_one`,
   `relaxed_branch_rate_and_mask_strictMono`, `stringent_branch_rate_strictAnti_mask_strictMono`,
   and `stringent_branch_half_three`.
6. **Operational synthesis links**:
   `loose_avgAoI_operational_attainment`, `zeroBatteryAmp_operational_subset_infBatteryAmp`,
   `infBatteryAmp_three_one_fifth_operational`, and `infBattery_vs_zeroBattery_masking_half_three`.
7. **Section III-A and III-C structural results (`isit_final.tex:129-188`)**:
   infinitely many minimum-peak-AoI distributions with strictly increasing average AoI
   (`exists_infinitely_many_minPeakAoIInf_distinct_avgAoI`), strict peak-AoI vs. capacity
   trade-off for $1 / 2 < q \le 1$ (`minPeakAoIInf_lt_two_of_half_lt`,
   `peakOnlyCapacity_strictMono_of_half_lt_of_lt_two`, `peakOnlyCapacity_lt_one_of_lt_two`), and
   fixed-mean variance/tail-decay bounds (`firstMoment_sq_le_secondMoment`,
   `fixedMeanFeasibleSet_empty_of_two_mul_lt`, `fixedMeanCapacity_eq_zero_of_two_mul_lt`,
   `fixedMeanCapacity_le_realBinaryEntropyBits_inv`, `strictAntiOn_realBinaryEntropyBits_inv`).
8. **Section V numerical case-1 counterexamples and sharp repairs (`isit_final.tex:253`)**:
   `loose_avgAoI_four_point_five_infeasible_at_one_fifth`, `V_threePoint`,
   `threePoint_interUpdate_exceeds_point_zero_five_at_two_point_five_one`,
   `zeroBattery_point_eight_two_and_boundary_rate`, and
   `zeroBattery_one_fifth_point_zero_five_sharp`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `zeroWaitPMF_eq_geomInterUpdatePMF`, `isAgeFeasible_zeroWaitPMF_iff`,
  `zeroWaitOptimalRate_le_ageConstrainedCapacity`.
- `ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI`,
  `zeroWaitOptimalRate_eq_ageConstrainedCapacity_of_loose_avgAoI`,
  `inInfBatteryAmpRegion_sub_of_loose_avgAoI`, `inInfBatteryAmpRegion_max_delta_of_loose_avgAoI`,
  `waitAndTransmit_rate_lt_zeroWait_of_two_le`.
- `minPeakAoIZero_one_fifth`, `minPeakAoIInf_one_fifth`, `minAvgAoIZero_one_fifth`,
  `minAvgAoIInf_one_fifth`, `zeroWaitFeasibleG_empty_of_lt_four_point_five`,
  `ageFeasibleSet_empty_of_lt_two_point_five`,
  `eq_pureInterUpdatePMF_five_of_mem_ageFeasibleSet_two_point_five`,
  `ageConstrainedCapacity_two_point_five_one_fifth`,
  `waitAndTransmitPMF_four_half_mem_ageFeasibleSet`,
  `timingRate_waitAndTransmitPMF_four_half`,
  `two_fifths_le_ageConstrainedCapacity_three_one_fifth`,
  `inInfBatteryAmpRegion_three_one_fifth_witness`.
- `minAvgAoIInf_lt_minAvgAoIZero`, `zeroBatteryAmp_subset_infBatteryAmp`,
  `strict_amp_gap_zero_vs_inf_battery`.
- `zeroBattery_avgAoI_le_iff_peakAoI_le`, `minPeakAoIZero_half`,
  `zeroBatteryPeakAoI_half_le_three_iff`, `peakOnlyCapacity_half_eq_one`,
  `relaxed_branch_rate_and_mask_strictMono`, `stringent_branch_rate_strictAnti_mask_strictMono`,
  `stringent_branch_half_three`.
- `loose_avgAoI_operational_attainment`, `zeroBatteryAmp_operational_subset_infBatteryAmp`,
  `infBatteryAmp_three_one_fifth_operational`, `infBattery_vs_zeroBattery_masking_half_three`.
- `exists_infinitely_many_minPeakAoIInf_distinct_avgAoI`, `minPeakAoIInf_lt_two_of_half_lt`,
  `peakOnlyCapacity_strictMono_of_half_lt_of_lt_two`, `peakOnlyCapacity_lt_one_of_lt_two`,
  `firstMoment_sq_le_secondMoment`, `fixedMeanFeasibleSet_empty_of_two_mul_lt`,
  `fixedMeanCapacity_eq_zero_of_two_mul_lt`, `fixedMeanCapacity_le_realBinaryEntropyBits_inv`,
  `strictAntiOn_realBinaryEntropyBits_inv`.
- `loose_avgAoI_four_point_five_infeasible_at_one_fifth`, `V_threePoint`, `V_threePoint_def`,
  `threePoint_interUpdate_exceeds_point_zero_five_at_two_point_five_one`,
  `zeroBattery_point_eight_two_and_boundary_rate`, `zeroBattery_one_fifth_point_zero_five_sharp`.

## Source correspondence

Corresponds to `isit_final.tex`:
- Section III-A (ll. 129–157): `exists_infinitely_many_minPeakAoIInf_distinct_avgAoI`,
  `minPeakAoIInf_lt_two_of_half_lt`, `peakOnlyCapacity_strictMono_of_half_lt_of_lt_two`,
  `peakOnlyCapacity_lt_one_of_lt_two`.
- Section III-C (l. 188): `firstMoment_sq_le_secondMoment`,
  `fixedMeanFeasibleSet_empty_of_two_mul_lt`, `fixedMeanCapacity_eq_zero_of_two_mul_lt`,
  `fixedMeanCapacity_le_realBinaryEntropyBits_inv`, `strictAntiOn_realBinaryEntropyBits_inv`.
- Section V (, ll. 242–262, Figs.  and
  ): all Section V regime, benchmark, operational synthesis, and
  numerical Case-1 results.

## Formalization Notes

- In `isit_final.tex:253` (`arXiv:2202.11682v1`), the paper writes
  that in the loose average AoI regime zero-wait optimality holds for *"any $q \le \frac{1}{2}$ and
  $c_p \ge 4.5$"*. At $q = 1 / 5 \le 1 / 2$, $c_p = 9 / 2 = 4.5 < 1 / q = 5$ violates long-term
  energy causality and renders the problem infeasible
  (`loose_avgAoI_four_point_five_infeasible_at_one_fifth`); the intended condition is
  $c_p \ge 1 / q$ (matching $c_p \ge 5$ at $q = 1 / 5$, formalized in
  `ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI`).
- In `isit_final.tex:253` (`arXiv:2202.11682v1`), the text states
  that at $q = 0.2$ and $R \ge 0.05$, *"this rate is below the required level when
  $2.5 < c_a < 2.52$"*. At $c_p = 5$ and $c_a = 2.51 = 251 / 100 < 2.52$, the three-point
  distribution `V_threePoint` on $\{4, 5, 6\}$ with weights $(1 / 20, 9 / 10, 1 / 20)$ has
  $\mathbb{E}[V] = 5$, $A_a = 2.51$, and rate strictly exceeding $1 / 20 = 0.05$, achieving
  $R = 1 / 20$ and positive state amplification operationally
  (`threePoint_interUpdate_exceeds_point_zero_five_at_two_point_five_one`).
- In `isit_final.tex:253` (`arXiv:2202.11682v1`), the text pairs
  $p = 0.82$ at $q = 0.2$ with thresholds $c_a \ge 5.54$ and $c_p \ge 6.04$. Under $q = 1 / 5$,
  $p = 41 / 50 = 0.82$ has $A_p = 250 / 41 \approx 6.098 > 6.04$ and
  $A_a = 459 / 82 \approx 5.598 > 5.54$, whereas $(c_p, c_a) = (151 / 25, 277 / 50) = (6.04, 5.54)$
  enforces $p \ge 125 / 151 \approx 0.828$, where $R_{\max}^0(1/5, p) < 0.05$
  (`zeroBattery_point_eight_two_and_boundary_rate`). The sharp thresholds guaranteeing $p = 0.82$
  with $R = 0.05$ and $\Delta_a = 0.59$ are $c_p \ge 250 / 41$ and $c_a \ge 459 / 82$
  (`zeroBattery_one_fifth_point_zero_five_sharp`).
-/

public section

noncomputable section

open scoped BigOperators NNReal
open Set

namespace Papers.arxiv_2202_11682

open InterUpdatePMF

/-! ### 1. Bridge Between `zeroWaitPMF`, `geomInterUpdatePMF`, and `ageConstrainedCapacity` -/

section ZeroWaitGeometricBridge

/-- The zero-wait inter-update distribution ($\omega = 1$) with transmission probability
$g \in (0, 1]$ coincides with the geometric inter-update distribution `geomInterUpdatePMF g`. -/
theorem zeroWaitPMF_eq_geomInterUpdatePMF (g : ℝ) (hg0 : 0 < g) (hg1 : g ≤ 1) :
    zeroWaitPMF g hg0 hg1 = geomInterUpdatePMF g hg0 hg1 := by
  ext v
  rw [zeroWaitPMF_def]
  rcases v with _ | n
  · rw [(waitAndTransmitPMF 1 le_rfl g hg0 hg1).apply_zero,
      (geomInterUpdatePMF g hg0 hg1).apply_zero]
  · rw [waitAndTransmitPMF_apply_of_le le_rfl hg0 hg1 (Nat.le_add_left 1 n),
      Nat.add_sub_cancel, geomInterUpdatePMF_pmf_apply_succ]

/-- For $g \in (0, 1]$ and $q, c_p, c_a > 0$, the zero-wait distribution `zeroWaitPMF g` satisfies
`IsAgeFeasible c_p c_a q` if and only if $g \in \mathrm{zeroWaitFeasibleG}(c_p, c_a, q)$. -/
theorem isAgeFeasible_zeroWaitPMF_iff {g c_p c_a q : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hq0 : 0 < q) (hcp : 0 < c_p) (hca : 0 < c_a) :
    IsAgeFeasible c_p c_a q (zeroWaitPMF g hg0 hg1) ↔ g ∈ zeroWaitFeasibleG c_p c_a q := by
  rw [isAgeFeasible_iff, zeroWait_secondMoment_le_iff hg0 hg1 hca,
    zeroWait_peak_and_causal_iff hg0 hg1 hq0 hcp, mem_zeroWaitFeasibleG_iff]
  exact ⟨fun ⟨_, hca', hcp', hq'⟩ ↦ ⟨hg0, hg1, hcp, hca, hcp', hq', hca'⟩,
    fun ⟨_, _, _, _, hcp', hq', hca'⟩ ↦ ⟨hq0, hca', hcp', hq'⟩⟩

/-- For $q, c_p, c_a > 0$, the optimal zero-wait rate `zeroWaitOptimalRate c_p c_a q` is a lower
bound on the single-letter age-constrained channel capacity `ageConstrainedCapacity c_p c_a q`. -/
theorem zeroWaitOptimalRate_le_ageConstrainedCapacity {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hcp : 0 < c_p) (hca : 0 < c_a) :
    zeroWaitOptimalRate c_p c_a q ≤ ageConstrainedCapacity c_p c_a q := by
  rw [zeroWaitOptimalRate_def]
  rcases
    (InformationTheory.realBinaryEntropyBits '' zeroWaitFeasibleG c_p c_a q).eq_empty_or_nonempty
    with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact ageConstrainedCapacity_nonneg c_p c_a q
  · refine csSup_le hne ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg_bounds := mem_zeroWaitFeasibleG_iff.mp hg
    have hfeas : zeroWaitPMF g hg_bounds.1 hg_bounds.2.1 ∈ ageFeasibleSet c_p c_a q := by
      rw [mem_ageFeasibleSet_iff, ← isAgeFeasible_iff,
        isAgeFeasible_zeroWaitPMF_iff hg_bounds.1 hg_bounds.2.1 hq0 hcp hca]
      exact hg
    rw [← timingRate_zeroWaitPMF g hg_bounds.1 hg_bounds.2.1]
    exact timingRate_le_ageConstrainedCapacity hfeas

end ZeroWaitGeometricBridge

/-! ### 2. Loose Average AoI Regime: Zero-Wait Capacity Attainment & Wait-and-Transmit Reduction -/

section LooseAverageAoIRegime

private lemma loose_avgAoI_zeroWait_bounds {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp : 1 / q ≤ c_p) (hca : (2 - q) / (2 * q) ≤ c_a) :
    0 < c_p ∧ 0 < c_a ∧ 1 / c_p ≤ q ∧ 2 / (1 + 2 * c_a) ≤ q := by
  have hcp_pos : 0 < c_p := (one_div_pos.mpr hq0).trans_le hcp
  have hca_min_pos : 0 < (2 - q) / (2 * q) :=
    div_pos (by linarith) (mul_pos zero_lt_two hq0)
  have hca_pos : 0 < c_a := hca_min_pos.trans_le hca
  have hcp_inv : 1 / c_p ≤ q := (one_div_le hcp_pos hq0).mpr hcp
  have hca_inv : 2 / (1 + 2 * c_a) ≤ q := by
    rw [div_le_iff₀ (by linarith)]
    have hmul := (div_le_iff₀ (mul_pos zero_lt_two hq0)).mp hca
    linarith
  exact ⟨hcp_pos, hca_pos, hcp_inv, hca_inv⟩

/-- In the low-energy regime $0 < q \le 1 / 2$ with loose AoI constraints $1 / q \le c_p$ and
$\frac{2 - q}{2 q} \le c_a$, the age-constrained channel capacity equals the unconstrained
energy-arrival entropy $C(c_p, c_a, q) = H_b(q)$. -/
theorem ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp : 1 / q ≤ c_p) (hca : (2 - q) / (2 * q) ≤ c_a) :
    ageConstrainedCapacity c_p c_a q = InformationTheory.realBinaryEntropyBits q := by
  obtain ⟨hcp_pos, hca_pos, hcp_inv, hca_inv⟩ :=
    loose_avgAoI_zeroWait_bounds hq0 hqhalf hcp hca
  refine le_antisymm (ageConstrainedCapacity_le_realBinaryEntropyBits_of_le_half hq0 hqhalf) ?_
  rw [← zeroWaitOptimalRate_eq_realBinaryEntropyBits_of_le_half hq0 hqhalf hcp_pos hca_pos
    hcp_inv hca_inv]
  exact zeroWaitOptimalRate_le_ageConstrainedCapacity hq0 hcp_pos hca_pos

/-- In the low-energy regime $0 < q \le 1 / 2$ with $1 / q \le c_p$ and $\frac{2 - q}{2 q} \le c_a$,
the zero-wait policy achieves the full age-constrained channel capacity $C(c_p, c_a, q)$. -/
theorem zeroWaitOptimalRate_eq_ageConstrainedCapacity_of_loose_avgAoI {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp : 1 / q ≤ c_p) (hca : (2 - q) / (2 * q) ≤ c_a) :
    zeroWaitOptimalRate c_p c_a q = ageConstrainedCapacity c_p c_a q := by
  obtain ⟨hcp_pos, hca_pos, hcp_inv, hca_inv⟩ := loose_avgAoI_zeroWait_bounds hq0 hqhalf hcp hca
  rw [zeroWaitOptimalRate_eq_realBinaryEntropyBits_of_le_half hq0 hqhalf hcp_pos hca_pos
      hcp_inv hca_inv,
    ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI hq0 hqhalf hcp hca]

/-- In the low-energy regime $0 < q \le 1 / 2$ with $1 / q \le c_p$ and $\frac{2 - q}{2 q} \le c_a$,
for any required message rate $0 \le R \le H_b(q)$, the maximum state amplification rate
$\Delta_a = H_b(q) - R$ belongs to `InInfBatteryAmpRegion c_p c_a q`. -/
theorem inInfBatteryAmpRegion_sub_of_loose_avgAoI {c_p c_a q R : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp : 1 / q ≤ c_p) (hca : (2 - q) / (2 * q) ≤ c_a)
    (hR0 : 0 ≤ R) (hR : R ≤ InformationTheory.realBinaryEntropyBits q) :
    InInfBatteryAmpRegion c_p c_a q R (InformationTheory.realBinaryEntropyBits q - R) := by
  rw [inInfBatteryAmpRegion_iff,
    ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI hq0 hqhalf hcp hca]
  exact ⟨hR0, sub_nonneg.mpr hR, sub_le_self _ hR0, (add_sub_cancel R _).le⟩

/-- In the low-energy regime $0 < q \le 1 / 2$ with $1 / q \le c_p$ and $\frac{2 - q}{2 q} \le c_a$,
for any message rate $0 \le R \le H_b(q)$, the infinite-battery state amplification region is
precisely $0 \le \Delta_a \le H_b(q) - R$. -/
theorem inInfBatteryAmpRegion_max_delta_of_loose_avgAoI {c_p c_a q R Δ_a : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp : 1 / q ≤ c_p) (hca : (2 - q) / (2 * q) ≤ c_a)
    (hR0 : 0 ≤ R) (hR : R ≤ InformationTheory.realBinaryEntropyBits q) :
    InInfBatteryAmpRegion c_p c_a q R Δ_a ↔
      0 ≤ Δ_a ∧ Δ_a ≤ InformationTheory.realBinaryEntropyBits q - R := by
  have hmax := inInfBatteryAmpRegion_iff.mp
    (inInfBatteryAmpRegion_sub_of_loose_avgAoI hq0 hqhalf hcp hca hR0 hR)
  have hcap := ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI hq0 hqhalf hcp hca
  rw [inInfBatteryAmpRegion_iff]
  refine ⟨fun ⟨_, hΔ0, _, hsum⟩ ↦ ⟨hΔ0, by linarith [hcap]⟩,
    fun ⟨hΔ0, hΔ⟩ ↦ ⟨hmax.1, hΔ0, by linarith [hmax.1], by linarith [hmax.2.2.2]⟩⟩

/-- For $0 < q \le 1 / 2$, any energy-causal wait-and-transmit policy with waiting threshold
$\omega \ge 2$ and transmission probability $g \in (0, 1]$ achieves strictly smaller timing channel
rate than the zero-wait policy ($\omega = 1$) at $g = q$. -/
theorem waitAndTransmit_rate_lt_zeroWait_of_two_le {ω : ℕ} (hω : 2 ≤ ω) {g q : ℝ}
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2)
    (hcausal : 1 / q ≤ (waitAndTransmitPMF ω (by omega) g hg0 hg1).firstMoment) :
    (waitAndTransmitPMF ω (by omega) g hg0 hg1).timingRate <
      (zeroWaitPMF q hq0 (by linarith)).timingRate := by
  rw [firstMoment_waitAndTransmitPMF] at hcausal
  rw [timingRate_waitAndTransmitPMF, timingRate_zeroWaitPMF]
  let M := (ω : ℝ) - 1 + 1 / g
  let β := 1 / M
  have hω_cast : (2 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hinv_g : 0 < 1 / g := one_div_pos.mpr hg0
  have hM_gt : 1 / g < M := by dsimp [M]; linarith
  have hM_pos : 0 < M := hinv_g.trans hM_gt
  have hβ_pos : 0 < β := one_div_pos.mpr hM_pos
  have hβ_lt_g : β < g := by
    dsimp [β]
    rw [div_lt_iff₀ hM_pos]
    have h := (div_lt_iff₀ hg0).mp hM_gt
    linarith
  have hβ_le_q : β ≤ q := by
    dsimp [β]
    rw [div_le_iff₀ hM_pos]
    have h := (div_le_iff₀ hq0).mp hcausal
    linarith
  have hconc := InformationTheory.strictConcaveOn_realBinaryEntropyBits.2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨hg0.le, hg1⟩ : g ∈ Icc 0 1)
    hg0.ne (sub_pos.mpr ((div_lt_one hg0).mpr hβ_lt_g)) (div_pos hβ_pos hg0)
    (sub_add_cancel 1 (β / g))
  simp only [smul_eq_mul, InformationTheory.realBinaryEntropyBits_zero, mul_zero, zero_add,
    div_mul_cancel₀ _ hg0.ne'] at hconc
  have hrate_eq : (InformationTheory.realBinaryEntropyBits g / g) / M =
      (β / g) * InformationTheory.realBinaryEntropyBits g := by
    dsimp [β]
    ring
  have hmono : InformationTheory.realBinaryEntropyBits β ≤
      InformationTheory.realBinaryEntropyBits q :=
    InformationTheory.strictMonoOn_realBinaryEntropyBits.monotoneOn
      ⟨hβ_pos.le, hβ_le_q.trans hqhalf⟩ ⟨hq0.le, hqhalf⟩ hβ_le_q
  exact (hrate_eq ▸ hconc).trans_le hmono

end LooseAverageAoIRegime

/-! ### 3. Low-Energy Benchmark $q = 0.2 = 1 / 5$ -/

section LowEnergyBenchmark

/-- At energy arrival rate $q = 1 / 5$, the minimum zero-battery peak AoI is
$A_p^{\min, 0}(1 / 5) = 5$. -/
theorem minPeakAoIZero_one_fifth : minPeakAoIZero (1 / 5) = 5 := by
  rw [minPeakAoIZero_def]
  norm_num

/-- At energy arrival rate $q = 1 / 5$, the minimum infinite-battery peak AoI is
$A_p^{\min, \infty}(1 / 5) = 5$. -/
theorem minPeakAoIInf_one_fifth : minPeakAoIInf (1 / 5) = 5 := by
  rw [minPeakAoIInf_def]
  norm_num

/-- At energy arrival rate $q = 1 / 5$, the minimum zero-battery average AoI is
$A_a^{\min, 0}(1 / 5) = 9 / 2 = 4.5$. -/
theorem minAvgAoIZero_one_fifth : minAvgAoIZero (1 / 5) = 9 / 2 := by
  rw [minAvgAoIZero_def]
  norm_num

/-- At energy arrival rate $q = 1 / 5$, the minimum infinite-battery average AoI is
$A_a^{\min, \infty}(1 / 5) = 5 / 2 = 2.5$. -/
theorem minAvgAoIInf_one_fifth : minAvgAoIInf (1 / 5) = 5 / 2 := by
  rw [minAvgAoIInf_of_inv_eq_nat (k := 5) (by norm_num)]
  norm_num

/-- At $q = 1 / 5$, any average AoI constraint $0 < c_a < 9 / 2$ is infeasible for the zero-wait
policy. -/
theorem zeroWaitFeasibleG_empty_of_lt_four_point_five {c_p c_a : ℝ}
    (hca0 : 0 < c_a) (hca : c_a < 9 / 2) :
    zeroWaitFeasibleG c_p c_a (1 / 5) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro g hg
  rw [mem_zeroWaitFeasibleG_iff] at hg
  have hgt : (1 : ℝ) / 5 < 2 / (1 + 2 * c_a) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  linarith [hg.2.2.2.2.2.1, hg.2.2.2.2.2.2]

/-- At $q = 1 / 5$, any average AoI constraint $c_a < 5 / 2$ is infeasible across all energy-causal
inter-update distributions. -/
theorem ageFeasibleSet_empty_of_lt_two_point_five {c_p c_a : ℝ} (hca : c_a < 5 / 2) :
    ageFeasibleSet c_p c_a (1 / 5) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro V hV
  rw [mem_ageFeasibleSet_iff] at hV
  have hmin := minAvgAoIInf_le_avgAoI (q := 1 / 5) (by norm_num) (by norm_num) hV.2.2.1
  have hle := (V.avgAoI_le_iff c_a).mpr hV.2.1
  rw [minAvgAoIInf_one_fifth] at hmin
  linarith

/-- At $q = 1 / 5$ and the minimum average AoI threshold $c_a = 5 / 2$, the only age-feasible
inter-update distribution is the deterministic periodic distribution with period $5$. -/
theorem eq_pureInterUpdatePMF_five_of_mem_ageFeasibleSet_two_point_five {c_p : ℝ}
    {V : InterUpdatePMF} (hV : V ∈ ageFeasibleSet c_p (5 / 2) (1 / 5)) :
    V = pureInterUpdatePMF 5 (by decide) := by
  rw [mem_ageFeasibleSet_iff] at hV
  have hmean : ((5 : ℕ) : ℝ) ≤ V.firstMoment := by
    norm_num
    linarith [hV.2.2.1]
  refine eq_pureInterUpdatePMF_of_avgAoI_le (by decide) hmean ?_
  exact (V.avgAoI_le_iff (((5 : ℕ) : ℝ) / 2)).mpr (by norm_num; linarith [hV.2.1])

/-- At $q = 1 / 5$ and $c_a = 5 / 2$, the age-constrained channel capacity vanishes for every peak
AoI constraint $c_p$ because only the deterministic period-$5$ policy is feasible. -/
theorem ageConstrainedCapacity_two_point_five_one_fifth (c_p : ℝ) :
    ageConstrainedCapacity c_p (5 / 2) (1 / 5) = 0 := by
  refine le_antisymm ?_ (ageConstrainedCapacity_nonneg c_p (5 / 2) (1 / 5))
  rw [ageConstrainedCapacity_def]
  rcases (timingRate '' ageFeasibleSet c_p (5 / 2) (1 / 5)).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
  · refine csSup_le hne ?_
    rintro _ ⟨V, hV, rfl⟩
    rw [eq_pureInterUpdatePMF_five_of_mem_ageFeasibleSet_two_point_five hV,
      timingRate_pureInterUpdatePMF]

/-- In the intermediate average AoI regime $c_a = 3 \in (5 / 2, 9 / 2)$ at $q = 1 / 5$, the
wait-and-transmit distribution with waiting threshold $\omega = 4$ and post-threshold transmission
probability $g = 1 / 2$ has mean $\mathbb{E}[V] = 5$ and average AoI $A_a = 27 / 10 \le 3$, and is
therefore age-feasible whenever $5 \le c_p$. -/
theorem waitAndTransmitPMF_four_half_mem_ageFeasibleSet {c_p : ℝ} (hcp : 5 ≤ c_p) :
    waitAndTransmitPMF 4 (by decide) (1 / 2) (by norm_num) (by norm_num) ∈
      ageFeasibleSet c_p 3 (1 / 5) := by
  rw [mem_ageFeasibleSet_iff, secondMoment_waitAndTransmitPMF, firstMoment_waitAndTransmitPMF]
  refine ⟨by norm_num, by norm_num, by norm_num, by linarith⟩

/-- The wait-and-transmit policy with $\omega = 4$ and $g = 1 / 2$ achieves a timing channel
information rate of $2 / 5 = 0.4$ bits per channel use. -/
theorem timingRate_waitAndTransmitPMF_four_half :
    (waitAndTransmitPMF 4 (by decide) (1 / 2) (by norm_num) (by norm_num)).timingRate = 2 / 5 := by
  rw [timingRate_waitAndTransmitPMF, InformationTheory.realBinaryEntropyBits_half]
  norm_num

/-- In the intermediate regime $c_a = 3 < 9 / 2$ at $q = 1 / 5$, the infinite-battery
age-constrained capacity satisfies $2 / 5 \le C(c_p, 3, 1 / 5)$ for all $5 \le c_p$. -/
theorem two_fifths_le_ageConstrainedCapacity_three_one_fifth {c_p : ℝ} (hcp : 5 ≤ c_p) :
    2 / 5 ≤ ageConstrainedCapacity c_p 3 (1 / 5) := by
  rw [← timingRate_waitAndTransmitPMF_four_half]
  exact timingRate_le_ageConstrainedCapacity (waitAndTransmitPMF_four_half_mem_ageFeasibleSet hcp)

/-- At $q = 1 / 5$ and $c_a = 3 < 9 / 2$ with $5 \le c_p$, the wait-and-transmit policy enables the
rate-amplification pair $(R, \Delta_a) = (1 / 20, 7 / 20) = (0.05, 0.35)$ inside
`InInfBatteryAmpRegion c_p 3 (1 / 5)`, whereas the zero-wait feasible set is empty. -/
theorem inInfBatteryAmpRegion_three_one_fifth_witness {c_p : ℝ} (hcp : 5 ≤ c_p) :
    InInfBatteryAmpRegion c_p 3 (1 / 5) (1 / 20) (7 / 20) ∧
      zeroWaitFeasibleG c_p 3 (1 / 5) = ∅ := by
  refine ⟨?_, zeroWaitFeasibleG_empty_of_lt_four_point_five (by norm_num) (by norm_num)⟩
  rw [inInfBatteryAmpRegion_iff_of_le_half (by norm_num) (by norm_num)]
  have hcap := two_fifths_le_ageConstrainedCapacity_three_one_fifth hcp
  refine ⟨by norm_num, by norm_num, by linarith⟩

end LowEnergyBenchmark

/-! ### 4. Infinite-Battery Dominance over Zero-Battery -/

section InfiniteVsZeroBattery

/-- For every energy arrival rate $q \in (0, 1)$, the minimum achievable average AoI with an
infinite battery is strictly smaller than the minimum achievable average AoI with zero battery:
$A_a^{\min, \infty}(q) < A_a^{\min, 0}(q)$. -/
theorem minAvgAoIInf_lt_minAvgAoIZero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    minAvgAoIInf q < minAvgAoIZero q := by
  rw [minAvgAoIInf_def, minAvgAoIZero_def]
  rcases le_or_gt q (1 / 2) with hqhalf | hqhalf
  · have hprod : fracProb q * (1 - fracProb q) ≤ 1 / 4 := by
      have hsq : 0 ≤ (fracProb q - 1 / 2) ^ 2 := sq_nonneg _
      linarith
    have hqprod : q * fracProb q * (1 - fracProb q) ≤ 1 / 8 := by
      calc q * fracProb q * (1 - fracProb q)
          = q * (fracProb q * (1 - fracProb q)) := by ring
        _ ≤ (1 / 2) * (1 / 4) :=
            mul_le_mul hqhalf hprod (mul_nonneg (fracProb_pos q).le
              (sub_nonneg.mpr (fracProb_le_one hq0))) (by norm_num)
        _ = 1 / 8 := by norm_num
    have hdiff : 1 / (2 * q) < (2 - q) / (2 * q) - q * fracProb q * (1 - fracProb q) / 2 := by
      have hsub : (2 - q) / (2 * q) - 1 / (2 * q) = (1 - q) / (2 * q) := by ring
      have h1 : 1 / 2 ≤ (1 - q) / (2 * q) := by
        rw [div_le_div_iff₀ zero_lt_two (mul_pos zero_lt_two hq0)]
        linarith
      linarith
    linarith
  · have hfloor : ⌊1 / q⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (one_div_nonneg.mpr hq0.le)]
      refine ⟨by exact_mod_cast one_le_one_div hq0 hq1.le, ?_⟩
      rw [div_lt_iff₀ hq0]
      norm_num
      linarith
    rw [fracProb_def, hfloor, Nat.cast_one]
    have hdiff : (2 - q) / (2 * q) -
        (1 / (2 * q) + q * (1 + 1 - 1 / q) * (1 - (1 + 1 - 1 / q)) / 2) =
        (1 - q) ^ 2 / q := by
      have hq_ne : q ≠ 0 := hq0.ne'
      field_simp
      ring
    have hpos : 0 < (1 - q) ^ 2 / q :=
      div_pos (sq_pos_of_pos (sub_pos.mpr hq1)) hq0
    linarith

/-- Whenever a zero-battery transmission policy with probability $p \in (0, 1]$ satisfies peak AoI
constraint $c_p$ and average AoI constraint $c_a$, its state amplification region
`InZeroBatteryAmpRegion q p` is contained in `InInfBatteryAmpRegion c_p c_a q`. -/
theorem zeroBatteryAmp_subset_infBatteryAmp {c_p c_a q p R Δ_a : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcp : zeroBatteryPeakAoI q p ≤ c_p) (hca : zeroBatteryAvgAoI q p ≤ c_a)
    (hamp : InZeroBatteryAmpRegion q p R Δ_a) :
    InInfBatteryAmpRegion c_p c_a q R Δ_a := by
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q ≤ 1 := (mul_le_of_le_one_left hq0.le hp1).trans hq1
  have hfeas : geomInterUpdatePMF (p * q) hpq0 hpq1 ∈ ageFeasibleSet c_p c_a q := by
    rw [mem_ageFeasibleSet_iff, ← (geomInterUpdatePMF (p * q) hpq0 hpq1).avgAoI_le_iff c_a,
      avgAoI_geomInterUpdatePMF, firstMoment_geomInterUpdatePMF,
      ← zeroBatteryAvgAoI_def, ← zeroBatteryPeakAoI_def]
    refine ⟨hq0, hca, ?_, hcp⟩
    rw [← minPeakAoIZero_def]
    exact minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1
  have hcap : InformationTheory.realBinaryEntropyBits (p * q) ≤
      ageConstrainedCapacity c_p c_a q := by
    rw [← timingRate_geomInterUpdatePMF (p * q) hpq0 hpq1]
    exact timingRate_le_ageConstrainedCapacity hfeas
  rw [inZeroBatteryAmpRegion_iff] at hamp
  rw [inInfBatteryAmpRegion_iff]
  exact ⟨hamp.1, hamp.2.1, hamp.2.2.2.1, hamp.2.2.2.2.trans hcap⟩

/-- In the low-energy regime $0 < q \le 1 / 2$, at any AoI levels $(c_p, c_a)$ achievable by a
randomized zero-battery policy with $p \in (0, 1)$, the infinite-battery age-constrained capacity
$C(c_p, c_a, q)$ strictly exceeds the zero-battery sum-rate bound $H_b(p q)$. -/
theorem strict_amp_gap_zero_vs_inf_battery {c_p c_a q p : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hp0 : 0 < p) (hp1 : p < 1)
    (hcp : zeroBatteryPeakAoI q p ≤ c_p) (hca : zeroBatteryAvgAoI q p ≤ c_a) :
    InformationTheory.realBinaryEntropyBits (p * q) < ageConstrainedCapacity c_p c_a q := by
  have hcp_min : 1 / q ≤ c_p := by
    rw [← minPeakAoIZero_def]
    exact (minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1.le).trans hcp
  have hca_min : (2 - q) / (2 * q) ≤ c_a := by
    rw [← minAvgAoIZero_def]
    exact (minAvgAoIZero_le_zeroBatteryAvgAoI hq0 hp0 hp1.le).trans hca
  rw [ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI hq0 hqhalf hcp_min hca_min]
  have hpq_lt : p * q < q := mul_lt_of_lt_one_left hq0 hp1
  exact InformationTheory.strictMonoOn_realBinaryEntropyBits ⟨(mul_pos hp0 hq0).le,
    hpq_lt.le.trans hqhalf⟩ ⟨hq0.le, hqhalf⟩ hpq_lt

end InfiniteVsZeroBattery

/-! ### 5. State Masking Regimes and $c_a \leftrightarrow c_p$ Redundancy for $B_{\max} = 0$ -/

section StateMaskingRegimes

/-- For $B_{\max} = 0$ with $q > 0$ and $p > 0$, an average AoI constraint $A_a \le c_a$ is
equivalent to the peak AoI constraint $A_p \le \frac{1 + 2 c_a}{2}$, making separate average AoI
constraints redundant once translated into $c_p$. -/
theorem zeroBattery_avgAoI_le_iff_peakAoI_le {q p c_a : ℝ} (hq0 : 0 < q) (hp0 : 0 < p) :
    zeroBatteryAvgAoI q p ≤ c_a ↔ zeroBatteryPeakAoI q p ≤ (1 + 2 * c_a) / 2 := by
  rw [zeroBatteryAvgAoI_le_iff_peakAoI_le hq0.ne' hp0.ne']
  ring_nf

/-- At energy arrival rate $q = 1 / 2$, the minimum zero-battery peak AoI is
$A_p^{\min, 0}(1 / 2) = 2$. -/
theorem minPeakAoIZero_half : minPeakAoIZero (1 / 2) = 2 := by
  rw [minPeakAoIZero_def]
  norm_num

/-- At energy arrival rate $q = 1 / 2$ and transmission probability $p > 0$, the zero-battery peak
AoI constraint $A_p \le 3$ is equivalent to $2 / 3 \le p$. -/
theorem zeroBatteryPeakAoI_half_le_three_iff {p : ℝ} (hp0 : 0 < p) :
    zeroBatteryPeakAoI (1 / 2) p ≤ 3 ↔ 2 / 3 ≤ p := by
  rw [zeroBatteryPeakAoI_le_iff (by norm_num) hp0 (by norm_num)]
  norm_num

/-- At energy arrival rate $q = 1 / 2$ with no average AoI constraint ($c_a = \infty$) and peak AoI
constraint $2 \le c_p$, the infinite-battery peak-AoI-only capacity equals $1$ bit per channel
use. -/
theorem peakOnlyCapacity_half_eq_one {c_p : ℝ} (hcp : 2 ≤ c_p) :
    peakOnlyCapacity c_p (1 / 2) = 1 := by
  have hcp' : 1 / (1 / 2 : ℝ) ≤ c_p := by linarith
  rw [peakOnlyCapacity_eq_realBinaryEntropyBits (by norm_num) (by norm_num) hcp',
    peakOnlyAlpha_def]
  simp only [hcp, ↓reduceIte, min_self, InformationTheory.realBinaryEntropyBits_half]

/-- On the relaxed AoI branch $0 \le p_1 < p_2 \le p^*(q)$ for $q \in (0, 1)$, both the maximum
zero-battery message rate $R_{\max}^0(q, p)$ and the minimum state masking leakage
$\Delta_{m, \min}^0(q, p)$ strictly increase with $p$, so higher message rates entail greater state
information leakage. -/
theorem relaxed_branch_rate_and_mask_strictMono {q p₁ p₂ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp₁ : 0 ≤ p₁) (hlt : p₁ < p₂)
    (hp₂ : p₂ ≤ zeroBatteryOptProb q) :
    zeroBatteryMaxRate q p₁ < zeroBatteryMaxRate q p₂ ∧
      zeroBatteryMinMask q p₁ < zeroBatteryMinMask q p₂ := by
  refine ⟨strictMonoOn_zeroBatteryMaxRate hq0 hq1.le
    ⟨hp₁, hlt.le.trans hp₂⟩ ⟨hp₁.trans hlt.le, hp₂⟩ hlt, ?_⟩
  rw [zeroBatteryMinMask_def, zeroBatteryMinMask_def]
  exact mul_lt_mul_of_pos_right hlt (InformationTheory.realBinaryEntropyBits_pos hq0 hq1)

/-- On the stringent AoI branch $p^*(q) \le p_1 < p_2 \le 1$ for $q \in (0, 1)$, the maximum
zero-battery message rate $R_{\max}^0(q, p)$ strictly decreases with $p$ while the minimum state
masking leakage $\Delta_{m, \min}^0(q, p)$ strictly increases with $p$, so higher message rates
simultaneously allow smaller state information leakage. -/
theorem stringent_branch_rate_strictAnti_mask_strictMono {q p₁ p₂ : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp₁ : zeroBatteryOptProb q ≤ p₁) (hlt : p₁ < p₂)
    (hp₂ : p₂ ≤ 1) :
    zeroBatteryMaxRate q p₂ < zeroBatteryMaxRate q p₁ ∧
      zeroBatteryMinMask q p₁ < zeroBatteryMinMask q p₂ := by
  refine ⟨strictAntiOn_zeroBatteryMaxRate hq0 hq1.le
    ⟨hp₁, hlt.le.trans hp₂⟩ ⟨hp₁.trans hlt.le, hp₂⟩ hlt, ?_⟩
  rw [zeroBatteryMinMask_def, zeroBatteryMinMask_def]
  exact mul_lt_mul_of_pos_right hlt (InformationTheory.realBinaryEntropyBits_pos hq0 hq1)

/-- At $q = 1 / 2$ under the stringent peak AoI constraint $c_p = 3$ ($2 / 3 \le p_1 < p_2 \le 1$,
where $p^*(1 / 2) = 2 / 5 < 2 / 3$), increasing $p$ strictly decreases the maximum message rate
while strictly increasing the minimum state masking leakage. -/
theorem stringent_branch_half_three {p₁ p₂ : ℝ}
    (hp₁ : 2 / 3 ≤ p₁) (hlt : p₁ < p₂) (hp₂ : p₂ ≤ 1) :
    zeroBatteryMaxRate (1 / 2) p₂ < zeroBatteryMaxRate (1 / 2) p₁ ∧
      zeroBatteryMinMask (1 / 2) p₁ < zeroBatteryMinMask (1 / 2) p₂ := by
  refine stringent_branch_rate_strictAnti_mask_strictMono (by norm_num) (by norm_num) ?_ hlt hp₂
  rw [zeroBatteryOptProb_half]
  linarith

end StateMaskingRegimes

/-! ### 6. Operational Synthesis Links for Section V -/

section OperationalSynthesis

/-- Operational attainment in the loose average AoI regime ($0 < q \le 1 / 2$, $1 / q \le c_p$,
$\frac{2 - q}{2 q} \le c_a$): the full energy-arrival entropy $H_b(q)$ is operationally achievable
for channel capacity, perfect masking ($0$ ESU leakage), and every state-amplification trade-off
pair $(R, H_b(q) - R)$ with $R \in [0, H_b(q)]$. -/
theorem loose_avgAoI_operational_attainment {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) (hcp : 1 / q ≤ c_p)
    (hca : (2 - q) / (2 * q) ≤ c_a) :
    IsInfBatteryRateAchievable c_p c_a q (InformationTheory.realBinaryEntropyBits q) ∧
      IsInfBatteryMaskAchievable c_p c_a q (InformationTheory.realBinaryEntropyBits q) 0 ∧
      ∀ R ∈ Set.Icc 0 (InformationTheory.realBinaryEntropyBits q),
        IsInfBatteryAmpAchievable c_p c_a q R (InformationTheory.realBinaryEntropyBits q - R) := by
  have hq1 : q ≤ 1 := hqhalf.trans (by norm_num)
  have hca_min : minAvgAoIInf q ≤ c_a := by
    have hlt := minAvgAoIInf_lt_minAvgAoIZero hq0 (hqhalf.trans_lt (by norm_num))
    rw [minAvgAoIZero_def] at hlt
    exact hlt.le.trans hca
  have hcap := ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI hq0 hqhalf hcp hca
  have hH_nn : 0 ≤ InformationTheory.realBinaryEntropyBits q :=
    InformationTheory.realBinaryEntropyBits_nonneg hq0.le hq1
  refine ⟨(isInfBatteryRateAchievable_iff hq0 hq1 hca_min hcp hH_nn).mpr hcap.ge,
    isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion hq0 hq1 hca_min hcp
      (inInfBatteryMaskRegion_iff.mpr ⟨hH_nn, hcap.ge, le_rfl⟩), fun R hR ↦ ?_⟩
  exact (isInfBatteryAmpAchievable_iff hq0 hq1 hca_min hcp).mpr
    (inInfBatteryAmpRegion_sub_of_loose_avgAoI hq0 hqhalf hcp hca hR.1 hR.2)

/-- Operational inclusion of zero-battery deterministic state amplification inside infinite-battery
state amplification whenever the zero-battery policy's peak and average AoI levels satisfy
$(c_p, c_a)$. -/
theorem zeroBatteryAmp_operational_subset_infBatteryAmp {c_p c_a q p R Δ_a : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hcp : zeroBatteryPeakAoI q p ≤ c_p) (hca : zeroBatteryAvgAoI q p ≤ c_a)
    (hamp : InZeroBatteryAmpRegion q p R Δ_a) :
    IsZeroBatteryDetAmpAchievable q R Δ_a ∧ IsInfBatteryAmpAchievable c_p c_a q R Δ_a := by
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q ≤ 1 := (mul_le_of_le_one_left hq0.le hp1).trans hq1
  have hcp_min : 1 / q ≤ c_p := by
    rw [← minPeakAoIZero_def]
    exact (minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1).trans hcp
  have hca_min : minAvgAoIInf q ≤ c_a := by
    have havg_geom : (geomInterUpdatePMF (p * q) hpq0 hpq1).avgAoI ≤ c_a := by
      rw [avgAoI_geomInterUpdatePMF, ← zeroBatteryAvgAoI_def]
      exact hca
    have hfirst_geom : 1 / q ≤ (geomInterUpdatePMF (p * q) hpq0 hpq1).firstMoment := by
      rw [firstMoment_geomInterUpdatePMF, ← zeroBatteryPeakAoI_def, ← minPeakAoIZero_def]
      exact minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1
    exact (minAvgAoIInf_le_avgAoI hq0 hq1 hfirst_geom).trans havg_geom
  refine ⟨(isZeroBatteryDetAmpAchievable_iff hq0.le hq1).mpr ⟨p, ⟨hp0.le, hp1⟩, hamp⟩, ?_⟩
  exact (isInfBatteryAmpAchievable_iff hq0 hq1 hca_min hcp_min).mpr
    (zeroBatteryAmp_subset_infBatteryAmp hq0 hq1 hp0 hp1 hcp hca hamp)

/-- Operational benchmark at $q = 1 / 5$, $c_a = 3$, and $5 \le c_p$: both the state-amplification
pair $(1 / 20, 7 / 20)$ and perfect masking at rate $2 / 5$ are operationally achievable with an
infinite battery. -/
theorem infBatteryAmp_three_one_fifth_operational {c_p : ℝ} (hcp : 5 ≤ c_p) :
    IsInfBatteryAmpAchievable c_p 3 (1 / 5) (1 / 20) (7 / 20) ∧
      IsInfBatteryMaskAchievable c_p 3 (1 / 5) (2 / 5) 0 := by
  have hca : minAvgAoIInf (1 / 5) ≤ 3 := by
    rw [minAvgAoIInf_one_fifth]
    norm_num
  have hcp' : 1 / (1 / 5 : ℝ) ≤ c_p := by linarith
  refine ⟨(isInfBatteryAmpAchievable_iff (by norm_num) (by norm_num) hca hcp').mpr
    (inInfBatteryAmpRegion_three_one_fifth_witness hcp).1,
    isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion (by norm_num) (by norm_num) hca hcp' ?_⟩
  exact inInfBatteryMaskRegion_iff.mpr
    ⟨by norm_num, two_fifths_le_ageConstrainedCapacity_three_one_fifth hcp, le_rfl⟩

/-- Operational masking separation at $q = 1 / 2$, $c_p = 3$, $c_a = 2$: with an infinite battery,
every rate $R \in [0, 1]$ is operationally achievable with zero ESU leakage ($\Delta_m = 0$),
whereas
any deterministic zero-battery code under $c_p = 3$ suffers $\Delta_m \ge 2 / 3$ and rate
$R \le R_{\max}^0(1 / 2, 2 / 3)$. -/
theorem infBattery_vs_zeroBattery_masking_half_three :
    (∀ R ∈ Set.Icc (0 : ℝ) 1, IsInfBatteryMaskAchievable 3 2 (1 / 2) R 0) ∧
      ∀ R Δ_m : ℝ, IsZeroBatteryDetPeakMaskAchievable 3 (1 / 2) R Δ_m →
        2 / 3 ≤ Δ_m ∧ R ≤ zeroBatteryMaxRate (1 / 2) (2 / 3) := by
  refine ⟨fun R hR ↦ ?_, fun R Δ_m hach ↦ ?_⟩
  · have hca : minAvgAoIInf (1 / 2) ≤ 2 := by
      rw [minAvgAoIInf_of_inv_eq_nat (k := 2) (by norm_num)]
      norm_num
    have hcap : ageConstrainedCapacity 3 2 (1 / 2) = 1 := by
      rw [ageConstrainedCapacity_eq_realBinaryEntropyBits_of_loose_avgAoI
          (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        InformationTheory.realBinaryEntropyBits_half]
    exact isInfBatteryMaskAchievable_of_inInfBatteryMaskRegion
      (by norm_num) (by norm_num) hca (by norm_num)
      (inInfBatteryMaskRegion_iff.mpr ⟨hR.1, hR.2.trans_eq hcap.symm, le_rfl⟩)
  · obtain ⟨p, ⟨hp0, hp1⟩, hreg, hpeak⟩ :=
      (isZeroBatteryDetPeakMaskAchievable_iff (by norm_num) (by norm_num) (by norm_num)).mp hach
    have hp_ge : 2 / 3 ≤ p := (zeroBatteryPeakAoI_half_le_three_iff hp0).mp hpeak
    rcases (inZeroBatteryMaskRegion_iff (1 / 2) p R Δ_m).mp hreg with ⟨_, hR_le, hΔ_ge⟩
    have hmask_le : 2 / 3 ≤ Δ_m := by
      rw [zeroBatteryMinMask_def, InformationTheory.realBinaryEntropyBits_half, mul_one] at hΔ_ge
      exact hp_ge.trans hΔ_ge
    have hopt_le : zeroBatteryOptProb (1 / 2) ≤ 2 / 3 := by
      rw [zeroBatteryOptProb_half]
      norm_num
    have hrate_le : zeroBatteryMaxRate (1 / 2) p ≤ zeroBatteryMaxRate (1 / 2) (2 / 3) :=
      (strictAntiOn_zeroBatteryMaxRate (q := 1 / 2) (by norm_num) (by norm_num)).antitoneOn
        ⟨hopt_le, by norm_num⟩ ⟨hopt_le.trans hp_ge, hp1⟩ hp_ge
    exact ⟨hmask_le, hR_le.trans hrate_le⟩

end OperationalSynthesis

/-! ### 7. Missing Section III-A and III-C Analytical Properties -/

section InfiniteBatteryAnalyticalProperties

/-- For every energy arrival rate $q \in (0, 1)$, there exist infinitely many distinct inter-update
distributions $V_k$ ($k \in \mathbb{N}$), formed by mixing `pureInterUpdatePMF 1` and
`pureInterUpdatePMF (⌈1 / q⌉₊ + 1 + k)`, all achieving $\mathbb{E}[V_k] = 1 / q$ and minimum
peak AoI $A_p(V_k) = A_p^{\min, \infty}(q)$, while having strictly increasing average AoI
$A_a(V_k) > A_a^{\min, \infty}(q)$. -/
theorem exists_infinitely_many_minPeakAoIInf_distinct_avgAoI {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ V : ℕ → InterUpdatePMF,
      (∀ k, (V k).firstMoment = 1 / q) ∧
      (∀ k, (V k).peakAoI = minPeakAoIInf q) ∧
      StrictMono (fun k ↦ (V k).avgAoI) ∧
      Function.Injective V ∧
      (∀ k, minAvgAoIInf q < (V k).avgAoI) := by
  have hμ_gt : 1 < 1 / q := one_lt_one_div hq0 hq1
  have hceil_ge : 1 / q ≤ (⌈1 / q⌉₊ : ℝ) := Nat.le_ceil (1 / q)
  have hceil_gt_one : (1 : ℝ) < (⌈1 / q⌉₊ : ℝ) := hμ_gt.trans_le hceil_ge
  have hceil_ge2 : 2 ≤ ⌈1 / q⌉₊ := by
    by_contra hlt
    have hle1 : (⌈1 / q⌉₊ : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (not_le.mp hlt)
    linarith
  let b : ℕ → ℕ := fun k ↦ ⌈1 / q⌉₊ + 1 + k
  have hb_ge1 : ∀ k, 1 ≤ b k := fun k ↦ by dsimp [b]; omega
  have hden_pos : ∀ k, 0 < (b k : ℝ) - 1 := fun k ↦ by
    dsimp [b]; push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  let w : ℕ → ℝ := fun k ↦ (1 / q - 1) / ((b k : ℝ) - 1)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ div_pos (by linarith) (hden_pos k)
  have hw_lt_one : ∀ k, w k < 1 := fun k ↦ by
    dsimp [w]
    rw [div_lt_one (hden_pos k)]
    have hb_ge_ceil : 1 / q ≤ (b k : ℝ) - 1 := by
      dsimp [b]; push_cast; linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
    linarith
  let aNN : ℕ → ℝ≥0 := fun k ↦ ⟨1 - w k, sub_nonneg.mpr (hw_lt_one k).le⟩
  let bNN : ℕ → ℝ≥0 := fun k ↦ ⟨w k, (hw_pos k).le⟩
  have hab : ∀ k, aNN k + bNN k = 1 := fun k ↦ Subtype.ext (sub_add_cancel 1 (w k))
  let V : ℕ → InterUpdatePMF := fun k ↦
    mixInterUpdatePMF (hab k) (pureInterUpdatePMF 1 le_rfl) (pureInterUpdatePMF (b k) (hb_ge1 k))
  have hV_m1 : ∀ k, (V k).firstMoment = 1 / q := fun k ↦ by
    dsimp only [V]
    rw [firstMoment_mixInterUpdatePMF, firstMoment_pureInterUpdatePMF,
      firstMoment_pureInterUpdatePMF]
    have ha : (aNN k : ℝ) = 1 - w k := rfl
    have hb : (bNN k : ℝ) = w k := rfl
    rw [ha, hb]
    have hmul : w k * ((b k : ℝ) - 1) = 1 / q - 1 := div_mul_cancel₀ _ (hden_pos k).ne'
    linarith
  have hV_peak : ∀ k, (V k).peakAoI = minPeakAoIInf q := fun k ↦ by
    rw [InterUpdatePMF.peakAoI_def, hV_m1 k, minPeakAoIInf_def]
  have hV_m2 : ∀ k, (V k).secondMoment = 1 + (1 / q - 1) * ((b k : ℝ) + 1) := fun k ↦ by
    dsimp only [V]
    rw [secondMoment_mixInterUpdatePMF, secondMoment_pureInterUpdatePMF,
      secondMoment_pureInterUpdatePMF]
    have ha : (aNN k : ℝ) = 1 - w k := rfl
    have hb : (bNN k : ℝ) = w k := rfl
    rw [ha, hb]
    have hmul : w k * ((b k : ℝ) - 1) = 1 / q - 1 := div_mul_cancel₀ _ (hden_pos k).ne'
    have hsq : w k * ((b k : ℝ) ^ 2 - 1) = (w k * ((b k : ℝ) - 1)) * ((b k : ℝ) + 1) := by ring
    have hexp : (1 - w k) * (1 : ℝ) ^ 2 + w k * (b k : ℝ) ^ 2 =
        1 + w k * ((b k : ℝ) ^ 2 - 1) := by ring
    rw [Nat.cast_one, hexp, hsq, hmul]
  have hV_avg_strict : StrictMono (fun k ↦ (V k).avgAoI) := by
    intro k₁ k₂ hlt
    dsimp only
    rw [InterUpdatePMF.avgAoI_def, InterUpdatePMF.avgAoI_def, hV_m1 k₁, hV_m1 k₂]
    refine div_lt_div_of_pos_right ?_ (mul_pos zero_lt_two (one_div_pos.mpr hq0))
    rw [hV_m2 k₁, hV_m2 k₂]
    have hb_lt : (b k₁ : ℝ) < (b k₂ : ℝ) := by
      dsimp [b]; exact_mod_cast Nat.add_lt_add_left hlt (⌈1 / q⌉₊ + 1)
    nlinarith [show 0 < 1 / q - 1 by linarith]
  have hV_min_lt_0 : minAvgAoIInf q < (V 0).avgAoI := by
    rw [← avgAoI_optimalPeriodicPMF q hq0 hq1.le, InterUpdatePMF.avgAoI_def,
      InterUpdatePMF.avgAoI_def, firstMoment_optimalPeriodicPMF, hV_m1 0]
    refine div_lt_div_of_pos_right ?_ (mul_pos zero_lt_two (one_div_pos.mpr hq0))
    rw [secondMoment_optimalPeriodicPMF, hV_m2 0]
    let n : ℕ := ⌊1 / q⌋₊
    have hfl : ⌊1 / q⌋₊ = n := rfl
    have hn_le : (n : ℝ) ≤ 1 / q := Nat.floor_le (one_div_nonneg.mpr hq0.le)
    have hlt_n1 : 1 / q < (n : ℝ) + 1 := Nat.lt_floor_add_one (1 / q)
    rw [hfl]
    rcases hn_le.eq_or_lt with h_eq | h_lt
    · have hceil_eq : ⌈1 / q⌉₊ = n := by rw [← h_eq, Nat.ceil_natCast]
      have hn_gt1 : 1 < n := by
        have : (1 : ℝ) < (n : ℝ) := h_eq.symm ▸ hμ_gt
        exact_mod_cast this
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_gt1
      have hb0 : (b 0 : ℝ) = (n : ℝ) + 1 := by dsimp [b]; rw [hceil_eq]; push_cast; ring
      rw [hb0, ← h_eq]
      nlinarith
    · have hceil_eq : ⌈1 / q⌉₊ = n + 1 := by
        rw [Nat.ceil_eq_iff (Nat.succ_ne_zero n)]
        exact ⟨by simpa using h_lt, by push_cast; exact hlt_n1.le⟩
      have hb0 : (b 0 : ℝ) = (n : ℝ) + 2 := by dsimp [b]; rw [hceil_eq]; push_cast; ring
      rw [hb0]
      rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn2
      · have hn_zero : n = 0 := by omega
        rw [hn_zero] at hlt_n1
        norm_num at hlt_n1
        linarith
      · rw [hn1]; push_cast; linarith
      · have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
  exact ⟨V, hV_m1, hV_peak, hV_avg_strict,
    fun k₁ k₂ h ↦ hV_avg_strict.injective (congrArg InterUpdatePMF.avgAoI h),
    fun k ↦ hV_min_lt_0.trans_le (hV_avg_strict.monotone (Nat.zero_le k))⟩

/-- For $1 / 2 < q$, the minimum infinite-battery peak AoI satisfies $A_p^{\min, \infty}(q) < 2$. -/
theorem minPeakAoIInf_lt_two_of_half_lt {q : ℝ} (hq : 1 / 2 < q) : minPeakAoIInf q < 2 := by
  rw [minPeakAoIInf_def, div_lt_iff₀ (by linarith)]
  linarith

/-- For $1 / 2 < q \le 1$, the peak-AoI-only capacity $C(c_p, \infty, q)$ is strictly increasing on
$[1 / q, 2]$, exhibiting a strict trade-off between peak AoI and channel capacity. -/
theorem peakOnlyCapacity_strictMono_of_half_lt_of_lt_two {q c_p₁ c_p₂ : ℝ}
    (hq : 1 / 2 < q) (hq1 : q ≤ 1) (hcp₁ : 1 / q ≤ c_p₁) (hlt : c_p₁ < c_p₂) (hcp₂ : c_p₂ ≤ 2) :
    peakOnlyCapacity c_p₁ q < peakOnlyCapacity c_p₂ q := by
  have hq0 : 0 < q := by linarith
  have hcp₂_q : 1 / q ≤ c_p₂ := hcp₁.trans hlt.le
  rw [peakOnlyCapacity_eq_realBinaryEntropyBits hq0 hq1 hcp₁,
    peakOnlyCapacity_eq_realBinaryEntropyBits hq0 hq1 hcp₂_q, peakOnlyAlpha_def, peakOnlyAlpha_def]
  have hcp₁_pos : 0 < c_p₁ := (one_div_pos.mpr hq0).trans_le hcp₁
  have hcp₁_lt2 : c_p₁ < 2 := hlt.trans_le hcp₂
  have hinv_le1 : 1 / c_p₁ ≤ 1 :=
    div_le_one_of_le₀ ((one_le_one_div hq0 hq1).trans hcp₁) hcp₁_pos.le
  have hhalf_lt1 : 1 / 2 < 1 / c_p₁ := one_div_lt_one_div_of_lt hcp₁_pos hcp₁_lt2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hcp₁_lt2)]
  split_ifs with hc2
  · rw [min_eq_right hq.le]
    exact InformationTheory.strictAntiOn_realBinaryEntropyBits
      ⟨le_rfl, by norm_num⟩ ⟨hhalf_lt1.le, hinv_le1⟩ hhalf_lt1
  · have hinv_lt : 1 / c_p₂ < 1 / c_p₁ := one_div_lt_one_div_of_lt hcp₁_pos hlt
    have hhalf_lt2 : 1 / 2 < 1 / c_p₂ :=
      one_div_lt_one_div_of_lt (hcp₁_pos.trans hlt) (not_le.mp hc2)
    exact InformationTheory.strictAntiOn_realBinaryEntropyBits
      ⟨hhalf_lt2.le, hinv_lt.le.trans hinv_le1⟩ ⟨hhalf_lt1.le, hinv_le1⟩ hinv_lt

/-- For $1 / 2 < q \le 1$ and $1 / q \le c_p < 2$, the peak-AoI-only capacity satisfies
$C(c_p, \infty, q) < 1 = C(2, \infty, q)$. -/
theorem peakOnlyCapacity_lt_one_of_lt_two {q c_p : ℝ}
    (hq : 1 / 2 < q) (hq1 : q ≤ 1) (hcp₁ : 1 / q ≤ c_p) (hcp₂ : c_p < 2) :
    peakOnlyCapacity c_p q < 1 ∧ peakOnlyCapacity 2 q = 1 := by
  have hq0 : 0 < q := by linarith
  have h2q : 1 / q ≤ 2 := hcp₁.trans hcp₂.le
  have heq2 : peakOnlyCapacity 2 q = 1 := by
    rw [peakOnlyCapacity_eq_realBinaryEntropyBits hq0 hq1 h2q, peakOnlyAlpha_def,
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, min_eq_right hq.le,
      InformationTheory.realBinaryEntropyBits_half]
  refine ⟨?_, heq2⟩
  rw [← heq2]
  exact peakOnlyCapacity_strictMono_of_half_lt_of_lt_two hq hq1 hcp₁ hcp₂ le_rfl

/-- Variance nonnegativity for any inter-update distribution:
$\mathbb{E}[V]^2 \le \mathbb{E}[V^2]$. -/
theorem firstMoment_sq_le_secondMoment (V : InterUpdatePMF) :
    V.firstMoment ^ 2 ≤ V.secondMoment := by
  let μ := V.firstMoment
  let f : ℕ → ℝ := fun v ↦ (V.pmf v).toReal * ((v : ℝ) - μ) ^ 2
  have hfun : f = fun v ↦ ((V.pmf v).toReal * (v : ℝ) ^ 2 -
      2 * μ * ((V.pmf v).toReal * (v : ℝ))) + μ ^ 2 * (V.pmf v).toReal := by
    ext v; dsimp [f]; ring
  have hs1 := V.summable_secondMoment
  have hs2 := V.summable_firstMoment.mul_left (2 * μ)
  have hs3 := (summable_toReal_pmf V.pmf).mul_left (μ ^ 2)
  have htsum_eq : (∑' v : ℕ, f v) = V.secondMoment - μ ^ 2 := by
    rw [hfun, (hs1.sub hs2).tsum_add hs3, hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
      tsum_toReal_pmf, mul_one, ← firstMoment_def, ← secondMoment_def]
    dsimp [μ]; ring
  have htsum_nn : 0 ≤ ∑' v : ℕ, f v :=
    tsum_nonneg fun v ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  linarith

/-- In the fixed-mean decomposition (`isit_final.tex:188`), any target mean $K > 2 c_a$ has empty
feasible slice `fixedMeanFeasibleSet K c_a = ∅` (since $K^2 \le \mathbb{E}[V^2] \le 2 c_a K$). -/
theorem fixedMeanFeasibleSet_empty_of_two_mul_lt {K c_a : ℝ} (hc : 0 ≤ c_a) (hK : 2 * c_a < K) :
    fixedMeanFeasibleSet K c_a = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro V hV
  rw [mem_fixedMeanFeasibleSet_iff] at hV
  have hK_pos : 0 < K := (mul_nonneg zero_le_two hc).trans_lt hK
  have hsq : K ^ 2 ≤ V.secondMoment := hV.2 ▸ firstMoment_sq_le_secondMoment V
  nlinarith [hV.1, hV.2]

/-- Consequently, `fixedMeanCapacity K c_a = 0` whenever $K > 2 c_a$. -/
theorem fixedMeanCapacity_eq_zero_of_two_mul_lt {K c_a : ℝ} (hc : 0 ≤ c_a) (hK : 2 * c_a < K) :
    fixedMeanCapacity K c_a = 0 := by
  rw [fixedMeanCapacity_def, fixedMeanFeasibleSet_empty_of_two_mul_lt hc hK,
    Set.image_empty, Real.sSup_empty]

/-- For every target mean $1 \le K$, the fixed-mean capacity is bounded above by the unconstrained
geometric rate $H_b(1 / K)$. -/
theorem fixedMeanCapacity_le_realBinaryEntropyBits_inv {K c_a : ℝ} (hK : 1 ≤ K) :
    fixedMeanCapacity K c_a ≤ InformationTheory.realBinaryEntropyBits (1 / K) := by
  rw [fixedMeanCapacity_def]
  rcases (timingRate '' fixedMeanFeasibleSet K c_a).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    exact InformationTheory.realBinaryEntropyBits_nonneg (one_div_nonneg.mpr hK_pos.le)
      (div_le_one_of_le₀ hK hK_pos.le)
  · refine csSup_le hne ?_
    rintro _ ⟨V, hV, rfl⟩
    rw [mem_fixedMeanFeasibleSet_iff] at hV
    rw [← hV.2]
    exact timingRate_le_realBinaryEntropyBits V

/-- The geometric upper bound $K \mapsto H_b(1 / K)$ is strictly decreasing on $[2, \infty)$,
confirming the monotone rate decay as $K$ increases (`isit_final.tex:188`). -/
theorem strictAntiOn_realBinaryEntropyBits_inv :
    StrictAntiOn (fun K : ℝ ↦ InformationTheory.realBinaryEntropyBits (1 / K)) (Set.Ici 2) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  have hK₁_pos : 0 < K₁ := by linarith [Set.mem_Ici.mp hK₁]
  have h1 : 1 / K₂ < 1 / K₁ := one_div_lt_one_div_of_lt hK₁_pos hlt
  have h2 : 1 / K₁ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (Set.mem_Ici.mp hK₁)
  have h3 : 0 ≤ 1 / K₂ := one_div_nonneg.mpr (hK₁_pos.trans hlt).le
  exact InformationTheory.strictMonoOn_realBinaryEntropyBits ⟨h3, h1.le.trans h2⟩ ⟨h3.trans h1.le,
    h2⟩ h1

end InfiniteBatteryAnalyticalProperties

/-! ### 8. Section V Case-1 Source Counterexamples and Sharp Repairs (`isit_final.tex:253`) -/

section SectionVCounterexamples

private lemma log_div_gt_of_exp_bound' {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n)
    (hbd : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) < a / b) :
    x < Real.log (a / b) := by
  have hexp : Real.exp x < a / b := (Real.exp_bound' hx0 hx1 hn).trans_lt hbd
  exact (Real.lt_log_iff_exp_lt (div_pos ha hb)).mpr hexp

private lemma log_div_lt_of_sum_le_exp {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (n : ℕ) (hbd : a / b < ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) :
    Real.log (a / b) < x := by
  have hexp : a / b < Real.exp x := hbd.trans_le (Real.sum_le_exp_of_nonneg hx0 n)
  exact (Real.log_lt_iff_lt_exp (div_pos ha hb)).mpr hexp

/-- **Section V Counterexample 1 (`isit_final.tex:253`)**: At $q = 1 / 5 \le 1 / 2$ and
$c_a = 10 \ge (2 - 1 / 5) / (2 / 5) = 9 / 2$, the paper's loose-regime condition $c_p \ge 4.5$
violates long-term energy causality ($1 / q = 5 > 9 / 2$): at $c_p = 9 / 2$, the age-feasible set,
zero-wait feasible set, peak-only capacity, and operationally achievable rates $R > 0$ are all
empty or zero. -/
theorem loose_avgAoI_four_point_five_infeasible_at_one_fifth :
    ageFeasibleSet (9 / 2) 10 (1 / 5) = ∅ ∧
    zeroWaitFeasibleG (9 / 2) 10 (1 / 5) = ∅ ∧
    peakOnlyCapacity (9 / 2) (1 / 5) = 0 ∧
    ∀ R > 0, ¬ IsInfBatteryRateAchievable (9 / 2) 10 (1 / 5) R := by
  have hage_empty : ageFeasibleSet (9 / 2) 10 (1 / 5) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro V hV
    rw [mem_ageFeasibleSet_iff] at hV
    linarith [hV.2.2.1, hV.2.2.2]
  have hzw_empty : zeroWaitFeasibleG (9 / 2) 10 (1 / 5) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg
    rw [mem_zeroWaitFeasibleG_iff] at hg
    linarith [hg.2.2.2.2.1, hg.2.2.2.2.2.1]
  have hpeak_empty : peakOnlyFeasibleSet (9 / 2) (1 / 5) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro V hV
    rw [mem_peakOnlyFeasibleSet_iff] at hV
    linarith [hV.2.1, hV.2.2]
  have hpeak_cap : peakOnlyCapacity (9 / 2) (1 / 5) = 0 := by
    rw [peakOnlyCapacity_def, hpeak_empty, Set.image_empty, Real.sSup_empty]
  have hno_ach : ∀ R > 0, ¬ IsInfBatteryRateAchievable (9 / 2) 10 (1 / 5) R := by
    intro R hR hach
    have hle := rate_le_ageConstrainedCapacity_of_isInfBatteryRateAchievable
      (by norm_num) (by norm_num) hach
    have hcap0 : ageConstrainedCapacity (9 / 2) 10 (1 / 5) = 0 := by
      rw [ageConstrainedCapacity_def, hage_empty, Set.image_empty, Real.sSup_empty]
    linarith
  exact ⟨hage_empty, hzw_empty, hpeak_cap, hno_ach⟩

/-- Explicit three-point inter-update distribution supported on $\{4, 5, 6\}$ with probability
masses $(1 / 20, 9 / 10, 1 / 20)$, constructed via `mixInterUpdatePMF`. -/
def V_threePoint : InterUpdatePMF :=
  mixInterUpdatePMF (by norm_num : (1 / 10 : ℝ≥0) + 9 / 10 = 1)
    (mixInterUpdatePMF (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
      (pureInterUpdatePMF 4 (by decide)) (pureInterUpdatePMF 6 (by decide)))
    (pureInterUpdatePMF 5 (by decide))

/-- Definitional unfolding of `V_threePoint`. -/
lemma V_threePoint_def :
    V_threePoint =
      mixInterUpdatePMF (by norm_num : (1 / 10 : ℝ≥0) + 9 / 10 = 1)
        (mixInterUpdatePMF (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
          (pureInterUpdatePMF 4 (by decide)) (pureInterUpdatePMF 6 (by decide)))
        (pureInterUpdatePMF 5 (by decide)) := by rfl

/-- **Section V Counterexample 2 (`isit_final.tex:253`)**: At $q = 1 / 5$, $c_p = 5$, and
$c_a = 251 / 100 = 2.51 < 2.52$, `V_threePoint` satisfies $\mathbb{E}[V] = 5$,
$A_a = 251 / 100 \in (2.5, 2.52)$, and timing rate $R > 1 / 20 = 0.05$, proving
$0.05 < C(5, 2.51, 0.2)$ and operational achievability of $R = 0.05$ with strictly positive
state amplification. -/
theorem threePoint_interUpdate_exceeds_point_zero_five_at_two_point_five_one :
    V_threePoint.firstMoment = 5 ∧
    V_threePoint.avgAoI = 251 / 100 ∧
    (5 / 2 : ℝ) < 251 / 100 ∧ (251 / 100 : ℝ) < 63 / 25 ∧
    V_threePoint ∈ ageFeasibleSet 5 (251 / 100) (1 / 5) ∧
    1 / 20 < V_threePoint.timingRate ∧
    1 / 20 < ageConstrainedCapacity 5 (251 / 100) (1 / 5) ∧
    IsInfBatteryRateAchievable 5 (251 / 100) (1 / 5) (1 / 20) ∧
    ∃ Δ_a > 0, IsInfBatteryAmpAchievable 5 (251 / 100) (1 / 5) (1 / 20) Δ_a := by
  have hm1 : V_threePoint.firstMoment = 5 := by
    rw [V_threePoint_def, firstMoment_mixInterUpdatePMF, firstMoment_mixInterUpdatePMF,
      firstMoment_pureInterUpdatePMF, firstMoment_pureInterUpdatePMF,
      firstMoment_pureInterUpdatePMF]
    norm_num
  have hm2 : V_threePoint.secondMoment = 251 / 10 := by
    rw [V_threePoint_def, secondMoment_mixInterUpdatePMF, secondMoment_mixInterUpdatePMF,
      secondMoment_pureInterUpdatePMF, secondMoment_pureInterUpdatePMF,
      secondMoment_pureInterUpdatePMF]
    norm_num
  have havg : V_threePoint.avgAoI = 251 / 100 := by
    rw [InterUpdatePMF.avgAoI_def, hm2, hm1]
    norm_num
  have hmem : V_threePoint ∈ ageFeasibleSet 5 (251 / 100) (1 / 5) := by
    rw [mem_ageFeasibleSet_iff, hm1, hm2]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hp_out : ∀ v : ℕ, v ∉ ({4, 5, 6} : Finset ℕ) → (V_threePoint.pmf v).toReal = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [V_threePoint_def, mixInterUpdatePMF_pmf, PMF.mix_apply, mixInterUpdatePMF_pmf,
      PMF.mix_apply, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf,
      PMF.pure_apply_of_ne _ _ hv.1, PMF.pure_apply_of_ne _ _ hv.2.2,
      PMF.pure_apply_of_ne _ _ hv.2.1]
    simp
  have hp4 : (V_threePoint.pmf 4).toReal = 1 / 20 := by
    rw [V_threePoint_def, mixInterUpdatePMF_pmf, PMF.mix_apply, mixInterUpdatePMF_pmf,
      PMF.mix_apply, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf,
      PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ (by decide),
      PMF.pure_apply_of_ne _ _ (by decide)]
    norm_num
  have hp5 : (V_threePoint.pmf 5).toReal = 9 / 10 := by
    rw [V_threePoint_def, mixInterUpdatePMF_pmf, PMF.mix_apply, mixInterUpdatePMF_pmf,
      PMF.mix_apply, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf,
      PMF.pure_apply_of_ne _ _ (by decide), PMF.pure_apply_of_ne _ _ (by decide),
      PMF.pure_apply_self]
    norm_num
  have hp6 : (V_threePoint.pmf 6).toReal = 1 / 20 := by
    rw [V_threePoint_def, mixInterUpdatePMF_pmf, PMF.mix_apply, mixInterUpdatePMF_pmf,
      PMF.mix_apply, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf, pureInterUpdatePMF_pmf,
      PMF.pure_apply_of_ne _ _ (by decide), PMF.pure_apply_self,
      PMF.pure_apply_of_ne _ _ (by decide)]
    norm_num
  have hent : V_threePoint.entropyBits =
      ((1 / 10 : ℝ) * Real.log 20 + Real.negMulLog (9 / 10)) / Real.log 2 := by
    rw [InterUpdatePMF.entropyBits_def, tsum_eq_sum (s := ({4, 5, 6} : Finset ℕ))
      fun v hv ↦ by rw [hp_out v hv, Real.negMulLog_zero]]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hp4, hp5, hp6]
    have hlog20 : Real.negMulLog (1 / 20 : ℝ) = (1 / 20 : ℝ) * Real.log 20 := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [hlog20]
    congr 1
    ring
  have hrate_gt : 1 / 20 < V_threePoint.timingRate := by
    rw [InterUpdatePMF.timingRate_def, hm1, hent]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hneg_nn : 0 ≤ Real.negMulLog (9 / 10 : ℝ) :=
      Real.negMulLog_nonneg (by norm_num) (by norm_num)
    have hlog_ineq : (1 / 4 : ℝ) * Real.log 2 < (1 / 10 : ℝ) * Real.log 20 := by
      have hpow : Real.log ((2 : ℝ) ^ 5) < Real.log ((20 : ℝ) ^ 2) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hpow
      push_cast at hpow
      linarith
    rw [div_div, lt_div_iff₀ (mul_pos hlog2 (by norm_num))]
    linarith
  have hcap_gt : 1 / 20 < ageConstrainedCapacity 5 (251 / 100) (1 / 5) :=
    hrate_gt.trans_le (timingRate_le_ageConstrainedCapacity hmem)
  have hca_min : minAvgAoIInf (1 / 5) ≤ 251 / 100 := by
    rw [minAvgAoIInf_one_fifth]
    norm_num
  have hach_rate : IsInfBatteryRateAchievable 5 (251 / 100) (1 / 5) (1 / 20) :=
    (isInfBatteryRateAchievable_iff (by norm_num) (by norm_num) hca_min (by norm_num)
      (by norm_num)).mpr hcap_gt.le
  let Δ_a := ageConstrainedCapacity 5 (251 / 100) (1 / 5) - 1 / 20
  have hΔ_pos : 0 < Δ_a := sub_pos.mpr hcap_gt
  have hΔ_le_H : Δ_a ≤ InformationTheory.realBinaryEntropyBits (1 / 5) := by
    have hcap_le := ageConstrainedCapacity_le_realBinaryEntropyBits_of_le_half
      (c_p := 5) (c_a := 251 / 100) (q := 1 / 5) (by norm_num) (by norm_num)
    dsimp only [Δ_a]
    linarith
  have hach_amp : IsInfBatteryAmpAchievable 5 (251 / 100) (1 / 5) (1 / 20) Δ_a :=
    (isInfBatteryAmpAchievable_iff (by norm_num) (by norm_num) hca_min (by norm_num)).mpr
      (inInfBatteryAmpRegion_iff.mpr ⟨by norm_num, hΔ_pos.le, hΔ_le_H, (add_sub_cancel _ _).le⟩)
  exact ⟨hm1, havg, by norm_num, by norm_num, hmem, hrate_gt, hcap_gt, hach_rate,
    ⟨Δ_a, hΔ_pos, hach_amp⟩⟩

private lemma realBinaryEntropy_one_fifth_eq :
    InformationTheory.realBinaryEntropy (1 / 5) = Real.log 5 - (8 / 5) * Real.log 2 := by
  rw [InformationTheory.realBinaryEntropy_def, Real.negMulLog_def]
  dsimp only
  have h1 : 1 - (1 / 5 : ℝ) = 4 / 5 := by norm_num
  have h2 : Real.log (1 / 5 : ℝ) = -Real.log 5 := by rw [one_div, Real.log_inv]
  have h3 : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [h1, h2, h3]
  ring

private lemma zeroBattery_point_eight_two_entropy_bounds :
    1 / 20 < zeroBatteryMaxRate (1 / 5) (41 / 50) ∧
    59 / 100 < InformationTheory.realBinaryEntropyBits (41 / 250) - 1 / 20 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog125 : (16129 / 1000000 : ℝ) < Real.log (125 / 123) := by
    refine log_div_gt_of_exp_bound' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (n := 4) (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlog627 : Real.log (627 / 625) < (3195 / 1000000 : ℝ) := by
    refine log_div_lt_of_sum_le_exp (by norm_num) (by norm_num) (by norm_num) 3 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h250_41 : Real.log (250 / 41 : ℝ) = Real.log 2 + Real.log 3 + Real.log (125 / 123) := by
    have h : (250 / 41 : ℝ) = (2 * 3) * (125 / 123) := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h250_209 : Real.log (250 / 209 : ℝ) =
      Real.log 2 + Real.log 3 - Real.log 5 - Real.log (627 / 625) := by
    have h : (250 / 209 : ℝ) = (2 * 3 / 5) / (627 / 625) := by norm_num
    rw [h, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hE41 : InformationTheory.realBinaryEntropy (41 / 250) =
      Real.log 2 + Real.log 3 - (209 / 250) * Real.log 5 +
        (41 / 250) * Real.log (125 / 123) - (209 / 250) * Real.log (627 / 625) := by
    rw [InformationTheory.realBinaryEntropy_def, Real.negMulLog_def]
    dsimp only
    have h1 : 1 - (41 / 250 : ℝ) = 209 / 250 := by norm_num
    have h2 : Real.log (41 / 250 : ℝ) = -Real.log (250 / 41) := by rw [← Real.log_inv, inv_div]
    have h3 : Real.log (209 / 250 : ℝ) = -Real.log (250 / 209) := by rw [← Real.log_inv, inv_div]
    rw [h1, h2, h3, h250_41, h250_209]
    ring
  have hnat1 : (1 / 20 : ℝ) * Real.log 2 <
      InformationTheory.realBinaryEntropy (41 / 250) -
        (41 / 50) * InformationTheory.realBinaryEntropy (1 / 5) := by
    rw [hE41, realBinaryEntropy_one_fifth_eq]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  have hnat2 : (16 / 25 : ℝ) * Real.log 2 < InformationTheory.realBinaryEntropy (41 / 250) := by
    rw [hE41]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]
  refine ⟨?_, ?_⟩
  · rw [zeroBatteryMaxRate_def, show (41 / 50 : ℝ) * (1 / 5) = 41 / 250 by norm_num,
      InformationTheory.realBinaryEntropyBits_def, InformationTheory.realBinaryEntropyBits_def]
    have hdiv := div_lt_div_of_pos_right hnat1 hlog2
    rw [mul_div_cancel_right₀ _ hlog2.ne', sub_div, mul_div_assoc] at hdiv
    linarith
  · rw [InformationTheory.realBinaryEntropyBits_def]
    have hdiv := div_lt_div_of_pos_right hnat2 hlog2
    rw [mul_div_cancel_right₀ _ hlog2.ne'] at hdiv
    linarith

private lemma zeroBattery_boundary_rate_lt :
    zeroBatteryMaxRate (1 / 5) (125 / 151) < 1 / 20 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog151 : Real.log (151 / 150 : ℝ) ≤ 1 / 150 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 151 / 150)
    linarith
  have hlog756 : (1323 / 1000000 : ℝ) < Real.log (756 / 755) := by
    refine log_div_gt_of_exp_bound' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (n := 3) (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h151_25 : Real.log (151 / 25 : ℝ) = Real.log 2 + Real.log 3 + Real.log (151 / 150) := by
    have h : (151 / 25 : ℝ) = (2 * 3) * (151 / 150) := by norm_num
    rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h151_126 : Real.log (151 / 126 : ℝ) =
      Real.log 2 + Real.log 3 - Real.log 5 - Real.log (756 / 755) := by
    have h : (151 / 126 : ℝ) = (2 * 3 / 5) / (756 / 755) := by norm_num
    rw [h, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  have hE25 : InformationTheory.realBinaryEntropy (25 / 151) =
      Real.log 2 + Real.log 3 - (126 / 151) * Real.log 5 +
        (25 / 151) * Real.log (151 / 150) - (126 / 151) * Real.log (756 / 755) := by
    rw [InformationTheory.realBinaryEntropy_def, Real.negMulLog_def]
    dsimp only
    have h1 : 1 - (25 / 151 : ℝ) = 126 / 151 := by norm_num
    have h2 : Real.log (25 / 151 : ℝ) = -Real.log (151 / 25) := by rw [← Real.log_inv, inv_div]
    have h3 : Real.log (126 / 151 : ℝ) = -Real.log (151 / 126) := by rw [← Real.log_inv, inv_div]
    rw [h1, h2, h3, h151_25, h151_126]
    ring
  have hnat : InformationTheory.realBinaryEntropy (25 / 151) -
      (125 / 151) * InformationTheory.realBinaryEntropy (1 / 5) < (1 / 20 : ℝ) * Real.log 2 := by
    rw [hE25, realBinaryEntropy_one_fifth_eq]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9]
  rw [zeroBatteryMaxRate_def, show (125 / 151 : ℝ) * (1 / 5) = 25 / 151 by norm_num,
    InformationTheory.realBinaryEntropyBits_def, InformationTheory.realBinaryEntropyBits_def,
    ← mul_div_assoc, ← sub_div, div_lt_iff₀ hlog2]
  exact hnat

/-- **Section V Counterexample 3 (`isit_final.tex:253`)**: At $q = 1 / 5$, $p = 41 / 50 = 0.82$
has peak AoI $250 / 41 > 151 / 25 = 6.04$ and average AoI $459 / 82 > 277 / 50 = 5.54$, while
$(c_p, c_a) = (151 / 25, 277 / 50)$ forces $p \ge 125 / 151 > p^*(1 / 5)$, where every
deterministic zero-battery code has message rate strictly below $1 / 20 = 0.05$ and cannot
achieve $R = 0.05$. -/
theorem zeroBattery_point_eight_two_and_boundary_rate :
    zeroBatteryPeakAoI (1 / 5) (41 / 50) = 250 / 41 ∧
    (151 / 25 : ℝ) < 250 / 41 ∧
    zeroBatteryAvgAoI (1 / 5) (41 / 50) = 459 / 82 ∧
    (277 / 50 : ℝ) < 459 / 82 ∧
    1 / 20 < zeroBatteryMaxRate (1 / 5) (41 / 50) ∧
    59 / 100 < InformationTheory.realBinaryEntropyBits (41 / 250) - 1 / 20 ∧
    (∀ p : ℝ, 0 < p → (zeroBatteryPeakAoI (1 / 5) p ≤ 151 / 25 ↔ 125 / 151 ≤ p)) ∧
    (∀ p : ℝ, 0 < p → (zeroBatteryAvgAoI (1 / 5) p ≤ 277 / 50 ↔ 125 / 151 ≤ p)) ∧
    zeroBatteryOptProb (1 / 5) < 125 / 151 ∧
    (∀ p ∈ Set.Icc (125 / 151 : ℝ) 1,
      zeroBatteryMaxRate (1 / 5) p ≤ zeroBatteryMaxRate (1 / 5) (125 / 151)) ∧
    zeroBatteryMaxRate (1 / 5) (125 / 151) < 1 / 20 ∧
    (∀ Δ_m : ℝ, ¬ IsZeroBatteryDetPeakMaskAchievable (151 / 25) (1 / 5) (1 / 20) Δ_m) ∧
    (∀ p ∈ Set.Ioc (0 : ℝ) 1, ∀ Δ_a : ℝ,
      zeroBatteryPeakAoI (1 / 5) p ≤ 151 / 25 ∨ zeroBatteryAvgAoI (1 / 5) p ≤ 277 / 50 →
      ¬ InZeroBatteryAmpRegion (1 / 5) p (1 / 20) Δ_a) := by
  have hpeak_eq : zeroBatteryPeakAoI (1 / 5) (41 / 50) = 250 / 41 := by
    rw [zeroBatteryPeakAoI_def]; norm_num
  have havg_eq : zeroBatteryAvgAoI (1 / 5) (41 / 50) = 459 / 82 := by
    rw [zeroBatteryAvgAoI_def]; norm_num
  obtain ⟨hR82, hΔ82⟩ := zeroBattery_point_eight_two_entropy_bounds
  have hpeak_iff : ∀ p : ℝ, 0 < p →
      (zeroBatteryPeakAoI (1 / 5) p ≤ 151 / 25 ↔ 125 / 151 ≤ p) := fun p hp ↦ by
    rw [zeroBatteryPeakAoI_le_iff (by norm_num) hp (by norm_num)]
    norm_num
  have havg_iff : ∀ p : ℝ, 0 < p →
      (zeroBatteryAvgAoI (1 / 5) p ≤ 277 / 50 ↔ 125 / 151 ≤ p) := fun p hp ↦ by
    rw [zeroBatteryAvgAoI_le_iff_peakAoI_le (by norm_num) hp.ne']
    have heq : (277 / 50 : ℝ) + 1 / 2 = 151 / 25 := by norm_num
    rw [heq]
    exact hpeak_iff p hp
  have hopt_lt : zeroBatteryOptProb (1 / 5) < 125 / 151 := by
    have hHb : (16 / 25 : ℝ) ≤ InformationTheory.realBinaryEntropyBits (1 / 5) := by
      have h := InformationTheory.four_mul_self_mul_one_sub_le_realBinaryEntropyBits
        (p := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
      linarith
    have hexp : (3 : ℝ) ≤ InformationTheory.realBinaryEntropyBits (1 / 5) / (1 / 5) := by
      linarith
    have hpow : (8 : ℝ) ≤
      (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits (1 / 5) / (1 / 5)) := by
      calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits (1 / 5) / (1 / 5)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp
    rw [zeroBatteryOptProb_def]
    have hden : (9 / 5 : ℝ) ≤ (1 / 5) *
        (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits (1 / 5) / (1 / 5))) := by linarith
    have hle : 1 / ((1 / 5 : ℝ) *
        (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits (1 / 5) / (1 / 5)))) ≤ 5 / 9 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hmono_bd : ∀ p ∈ Set.Icc (125 / 151 : ℝ) 1,
      zeroBatteryMaxRate (1 / 5) p ≤ zeroBatteryMaxRate (1 / 5) (125 / 151) := fun p hp ↦
    (strictAntiOn_zeroBatteryMaxRate (q := 1 / 5) (by norm_num) (by norm_num)).antitoneOn
      ⟨hopt_lt.le, by norm_num⟩ ⟨hopt_lt.le.trans hp.1, hp.2⟩ hp.1
  have hrate_lt := zeroBattery_boundary_rate_lt
  have hno_det : ∀ Δ_m : ℝ,
    ¬ IsZeroBatteryDetPeakMaskAchievable (151 / 25) (1 / 5) (1 / 20) Δ_m := by
    intro Δ_m hach
    obtain ⟨p, ⟨hp0, hp1⟩, hreg, hpk⟩ :=
      (isZeroBatteryDetPeakMaskAchievable_iff (by norm_num) (by norm_num) (by norm_num)).mp hach
    have hp_ge := (hpeak_iff p hp0).mp hpk
    have hR_le := ((inZeroBatteryMaskRegion_iff (1 / 5) p (1 / 20) Δ_m).mp hreg).2.1
    linarith [hmono_bd p ⟨hp_ge, hp1⟩]
  have hno_amp : ∀ p ∈ Set.Ioc (0 : ℝ) 1, ∀ Δ_a : ℝ,
      zeroBatteryPeakAoI (1 / 5) p ≤ 151 / 25 ∨ zeroBatteryAvgAoI (1 / 5) p ≤ 277 / 50 →
      ¬ InZeroBatteryAmpRegion (1 / 5) p (1 / 20) Δ_a := by
    intro p ⟨hp0, hp1⟩ Δ_a hcond hamp
    have hp_ge : 125 / 151 ≤ p := by
      rcases hcond with h1 | h2
      · exact (hpeak_iff p hp0).mp h1
      · exact (havg_iff p hp0).mp h2
    have hR_le := ((inZeroBatteryAmpRegion_iff (1 / 5) p (1 / 20) Δ_a).mp hamp).2.2.1
    linarith [hmono_bd p ⟨hp_ge, hp1⟩]
  exact ⟨hpeak_eq, by norm_num, havg_eq, by norm_num, hR82, hΔ82, hpeak_iff, havg_iff,
    hopt_lt, hmono_bd, hrate_lt, hno_det, hno_amp⟩

/-- **Sharp Repair for Section V Counterexample 3 (`isit_final.tex:253`)**: For $q = 1 / 5$,
$c_p \ge 250 / 41$, and $c_a \ge 459 / 82$, the transmission probability $p = 41 / 50 = 0.82$
satisfies both AoI constraints and achieves $(R, \Delta_a) = (1 / 20, 59 / 100)$ both single-letter
and operationally under zero battery and infinite battery. -/
theorem zeroBattery_one_fifth_point_zero_five_sharp {c_p c_a : ℝ}
    (hcp : 250 / 41 ≤ c_p) (hca : 459 / 82 ≤ c_a) :
    zeroBatteryPeakAoI (1 / 5) (41 / 50) ≤ c_p ∧
    zeroBatteryAvgAoI (1 / 5) (41 / 50) ≤ c_a ∧
    InZeroBatteryAmpRegion (1 / 5) (41 / 50) (1 / 20) (59 / 100) ∧
    IsZeroBatteryDetAmpAchievable (1 / 5) (1 / 20) (59 / 100) ∧
    IsInfBatteryAmpAchievable c_p c_a (1 / 5) (1 / 20) (59 / 100) := by
  obtain ⟨hpeak_eq, _, havg_eq, _, hR82, hΔ82, _⟩ := zeroBattery_point_eight_two_and_boundary_rate
  have hpeak_le : zeroBatteryPeakAoI (1 / 5) (41 / 50) ≤ c_p := hpeak_eq.le.trans hcp
  have havg_le : zeroBatteryAvgAoI (1 / 5) (41 / 50) ≤ c_a := havg_eq.le.trans hca
  have hHb : (59 / 100 : ℝ) ≤ InformationTheory.realBinaryEntropyBits (1 / 5) := by
    have h := InformationTheory.four_mul_self_mul_one_sub_le_realBinaryEntropyBits
      (p := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hreg : InZeroBatteryAmpRegion (1 / 5) (41 / 50) (1 / 20) (59 / 100) := by
    rw [inZeroBatteryAmpRegion_iff]
    refine ⟨by norm_num, by norm_num, hR82.le, hHb, ?_⟩
    rw [show (41 / 50 : ℝ) * (1 / 5) = 41 / 250 by norm_num]
    linarith
  obtain ⟨hdet, hinf⟩ := zeroBatteryAmp_operational_subset_infBatteryAmp
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpeak_le havg_le hreg
  exact ⟨hpeak_le, havg_le, hreg, hdet, hinf⟩

end SectionVCounterexamples

end Papers.arxiv_2202_11682

end
