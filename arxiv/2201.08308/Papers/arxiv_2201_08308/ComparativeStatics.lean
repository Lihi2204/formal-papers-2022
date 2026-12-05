module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wen Shang and Vasilis Friderikos,
"The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave HetNets",
arXiv:2201.08308 (v1), https://arxiv.org/abs/2201.08308.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2201_08308.ParetoOptimization

/-!
# Comparative Statics, Baseline Dominance, and Multi-Cell Euclidean Benchmark

This module formalizes the comparative statics, single-objective and no-edge-caching baseline
comparisons, greedy Zipf delay-only optimality, capacity saturation, unweighted-sum capacity
degradation witness, and multi-SBS 2D Euclidean HetNet verification from Wen Shang and Vasilis
Friderikos, *The Energy-Delay Pareto Front in Cache-enabled Integrated Access and Backhaul mmWave
HetNets*, arXiv:2201.08308v1.

## Main declarations

- **Pareto competitiveness, $\alpha$-monotonicity, and $\alpha = 1 / 2$ normalized-sum dominance**:
  - `Papers.arxiv_2201_08308.delay_lt_of_energy_lt_of_pareto`,
    `Papers.arxiv_2201_08308.energy_lt_of_delay_lt_of_pareto`, and
    `Papers.arxiv_2201_08308.energy_lt_iff_delay_gt_of_pareto`: strict energy–delay trade-off
    competitiveness along `Multiobjective.paretoSet`.
  - `Papers.arxiv_2201_08308.energy_antitone_alpha`,
    `Papers.arxiv_2201_08308.delay_monotone_alpha`, and
    `Papers.arxiv_2201_08308.energy_antitone_and_delay_monotone_alpha`: monotone comparative
    statics of optimal energy and delay across preference weights $0 \le \alpha_1 < \alpha_2 \le 1$.
  - `Papers.arxiv_2201_08308.normalizedEDSum`,
    `Papers.arxiv_2201_08308.isMinOn_normalizedEDSum_iff_half`,
    `Papers.arxiv_2201_08308.normalizedEDSum_half_le_extremes`, and
    `Papers.arxiv_2201_08308.normalizedEDSum_half_lt_of_not_isMinOn`: equal-weight
    ($\alpha = 1 / 2$) optimality for the normalized energy–delay sum and dominance over arbitrary
    feasible baselines (including $\alpha = 0$ delay-only and $\alpha = 1$ energy-only solutions).
- **Caching life-cycle time $T$ and optimal access/backhaul spectrum shift**:
  - `Papers.arxiv_2201_08308.totalCachedFiles_antitone_cachingTime`: increasing caching
    duration $T_1 < T_2$ monotonically reduces the optimal total number of cached files at SBSs.
  - `Papers.arxiv_2201_08308.optEtaUnconstrained_antitone_backhaul`,
    `Papers.arxiv_2201_08308.optEtaUnconstrained_strictAnti_backhaul`,
    `Papers.arxiv_2201_08308.backhaulShare_monotone_backhaul`, and
    `Papers.arxiv_2201_08308.backhaulShare_strictMono_backhaul`: optimal spectrum shift from
    access to backhaul as the backhaul coefficient $B_c$ increases.
- **Cache capacity monotonicity, delay-only top-$N$ optimality, saturation, degradation witness, and
  no-edge-caching baseline**:
  - `Papers.arxiv_2201_08308.scalarizedObj_min_antitone_capacity`: monotonicity of the optimal
    scalarized objective with respect to per-SBS cache capacity $N_1 \le N_2$.
  - `Papers.arxiv_2201_08308.topNCache_mem_feasibleSet_of_mem_relaxed`,
    `Papers.arxiv_2201_08308.aggregatedDelayClosedForm_topNCache_le`, and
    `Papers.arxiv_2201_08308.isMinOn_delayOnly_topNCache`: closed-form global optimality of
    `(optEtaForCache 0 ... (topNCache B K N), topNCache B K N)` for the $\alpha = 0$ delay-only
    problem over both `feasibleSet` and `relaxedFeasibleSet`.
  - `Papers.arxiv_2201_08308.isMinOn_of_capacity_saturation`: persistence of optimal solutions
    across intermediate capacities $N \in [N_1, N_2]$ once capacity saturates at $N_1$.
  - `Papers.arxiv_2201_08308.normalizedEDSum_antitone_capacity_at_half` and
    `Papers.arxiv_2201_08308.exists_capacity_increase_degrades_normalizedEDSum`: capacity
    monotonicity of `normalizedEDSum` at $\alpha = 1 / 2$ contrasted with a concrete two-tier
    HetNet witness at $\alpha \in (0, 1 / 2)$ where enlarging cache capacity from $N_1 = 0$ to
    $N_2 = 1$ lowers `scalarizedObj` while strictly increasing `normalizedEDSum`.
  - `Papers.arxiv_2201_08308.noCache_mem_feasibleSet_zero` and
    `Papers.arxiv_2201_08308.scalarizedObj_min_le_noCache`: embedding of the no-edge-caching
    baseline at $N = 0$ and dominance of cache-enabled optima.
- **Multi-SBS, multi-UE, multi-file 2D Euclidean HetNet benchmark**:
  - `Papers.arxiv_2201_08308.benchmarkBsPos`, `Papers.arxiv_2201_08308.benchmarkUePos`,
    `Papers.arxiv_2201_08308.benchmarkAssoc`, `Papers.arxiv_2201_08308.benchmarkAssoc_spec`,
    `Papers.arxiv_2201_08308.benchmarkSINR`, `Papers.arxiv_2201_08308.benchmarkSNR`,
    `Papers.arxiv_2201_08308.benchmarkGamma`, `Papers.arxiv_2201_08308.benchmarkTau`, and
    `Papers.arxiv_2201_08308.benchmark_joint_pareto_and_relaxed_completeness`: concrete 3-BS
    (1 MBS + 2 SBSs), 3-UE (two SBS-covered, one MBS-fallback), 4-file Zipf, $N = 2$ capacity
    2D Euclidean HetNet satisfying all Table I physical parameters, mixed-integer Pareto attainment,
    and convex-relaxation Geoffrion completeness.

## Source correspondence

Source file: `EDPareto.tex` (arXiv:2201.08308v1):

- Section I (line 56) & Section IV (`\label{results}`), Subsection IV-2 (lines 276–313):
  `Papers.arxiv_2201_08308.delay_lt_of_energy_lt_of_pareto`,
  `Papers.arxiv_2201_08308.energy_lt_of_delay_lt_of_pareto`,
  `Papers.arxiv_2201_08308.energy_antitone_alpha`,
  `Papers.arxiv_2201_08308.delay_monotone_alpha`,
  `Papers.arxiv_2201_08308.normalizedEDSum`,
  `Papers.arxiv_2201_08308.isMinOn_normalizedEDSum_iff_half`,
  `Papers.arxiv_2201_08308.normalizedEDSum_half_le_extremes`,
  `Papers.arxiv_2201_08308.totalCachedFiles_antitone_cachingTime`,
  `Papers.arxiv_2201_08308.optEtaUnconstrained_antitone_backhaul`,
  `Papers.arxiv_2201_08308.optEtaUnconstrained_strictAnti_backhaul`,
  `Papers.arxiv_2201_08308.backhaulShare_monotone_backhaul`.
- Section IV-3 (lines 315–368):
  `Papers.arxiv_2201_08308.scalarizedObj_min_antitone_capacity`,
  `Papers.arxiv_2201_08308.topNCache_mem_feasibleSet_of_mem_relaxed`,
  `Papers.arxiv_2201_08308.aggregatedDelayClosedForm_topNCache_le`,
  `Papers.arxiv_2201_08308.isMinOn_delayOnly_topNCache`,
  `Papers.arxiv_2201_08308.isMinOn_of_capacity_saturation`,
  `Papers.arxiv_2201_08308.normalizedEDSum_antitone_capacity_at_half`,
  `Papers.arxiv_2201_08308.exists_capacity_increase_degrades_normalizedEDSum`.
- Section IV-4 (lines 370–379) & Table I (`\label{tab:parameter}`, lines 232–274):
  `Papers.arxiv_2201_08308.noCache_mem_feasibleSet_zero`,
  `Papers.arxiv_2201_08308.scalarizedObj_min_le_noCache`,
  `Papers.arxiv_2201_08308.benchmarkBsPos`, `Papers.arxiv_2201_08308.benchmarkUePos`,
  `Papers.arxiv_2201_08308.benchmarkAssoc`, `Papers.arxiv_2201_08308.benchmarkAssoc_spec`,
  `Papers.arxiv_2201_08308.benchmarkSINR`, `Papers.arxiv_2201_08308.benchmarkSNR`,
  `Papers.arxiv_2201_08308.benchmarkGamma`, `Papers.arxiv_2201_08308.benchmarkTau`,
  `Papers.arxiv_2201_08308.benchmark_joint_pareto_and_relaxed_completeness`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2201_08308

/-! ### 1. Pareto Competitiveness, Alpha-Monotonicity, and Normalized-Sum Dominance -/

section ParetoCompetitivenessAndAlphaMonotonicity

/-- Along `Multiobjective.paretoSet` for `energyDelayVec`, strictly smaller total energy forces
strictly larger aggregated delay. -/
theorem delay_lt_of_energy_lt_of_pareto {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {w_ca T Q W : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hu₁ : u₁ ∈ Multiobjective.paretoSet S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh))
    (hu₂ : u₂ ∈ Multiobjective.paretoSet S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh))
    (hlt : totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 <
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2) :
    aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 <
      aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 := by
  have heff₁ := Multiobjective.mem_paretoSet_iff.mp hu₁
  have heff₂ := Multiobjective.mem_paretoSet_iff.mp hu₂
  by_contra! hle
  have hnot := (Multiobjective.isEfficient_iff_forall_lt.mp heff₂).2 u₁ heff₁.mem
  refine hnot (fun i ↦ ?_) 0 ?_
  · fin_cases i
    · simpa only [Fin.zero_eta, energyDelayVec_zero] using hlt.le
    · simpa only [Fin.mk_one, energyDelayVec_one] using hle
  · simpa only [Fin.zero_eta, energyDelayVec_zero] using hlt

/-- Along `Multiobjective.paretoSet` for `energyDelayVec`, strictly smaller aggregated delay forces
strictly larger total energy. -/
theorem energy_lt_of_delay_lt_of_pareto {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {w_ca T Q W : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hu₁ : u₁ ∈ Multiobjective.paretoSet S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh))
    (hu₂ : u₂ ∈ Multiobjective.paretoSet S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh))
    (hlt : aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 <
      aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2) :
    totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 <
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 := by
  have heff₁ := Multiobjective.mem_paretoSet_iff.mp hu₁
  have heff₂ := Multiobjective.mem_paretoSet_iff.mp hu₂
  by_contra! hle
  have hnot := (Multiobjective.isEfficient_iff_forall_lt.mp heff₂).2 u₁ heff₁.mem
  refine hnot (fun i ↦ ?_) 1 ?_
  · fin_cases i
    · simpa only [Fin.zero_eta, energyDelayVec_zero] using hle
    · simpa only [Fin.mk_one, energyDelayVec_one] using hlt.le
  · simpa only [Fin.mk_one, energyDelayVec_one] using hlt

/-- Equivalence between strict energy order and reversed strict delay order for two points in
`Multiobjective.paretoSet`. -/
theorem energy_lt_iff_delay_gt_of_pareto {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {w_ca T Q W : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hu₁ : u₁ ∈ Multiobjective.paretoSet S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh))
    (hu₂ : u₂ ∈ Multiobjective.paretoSet S (energyDelayVec w_ca T Q W a p sinr snr P_ue P_bh)) :
    totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 <
        totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 ↔
      aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 <
        aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 :=
  ⟨delay_lt_of_energy_lt_of_pareto hu₁ hu₂, energy_lt_of_delay_lt_of_pareto hu₂ hu₁⟩

/-- **Monotonicity of optimal energy in $\alpha$**: for any feasible set $S$, preference weights
$\alpha_1 < \alpha_2 \le 1$, and positive energy normalizer $\delta_e > 0$, any minimizer $u_2$ at
$\alpha_2$ achieves energy no greater than any minimizer $u_1$ at $\alpha_1$ (covering endpoints
$\alpha_1 = 0$ and $\alpha_2 = 1$). -/
theorem energy_antitone_alpha {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α₁ α₂ δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα₁₂ : α₁ < α₂) (hα₂ : α₂ ≤ 1) (hδe : 0 < δ_e)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (hmin₁ : IsMinOn (scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u₁)
    (hmin₂ : IsMinOn (scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u₂) :
    totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 ≤
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 := by
  have h12 :
      scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ ≤
        scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₂ := hmin₁ hu₂
  have h21 :
      scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₂ ≤
        scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ := hmin₂ hu₁
  rw [scalarizedObj_apply, scalarizedObj_apply] at h12 h21
  have h1m2 : 0 ≤ 1 - α₂ := sub_nonneg.mpr hα₂
  have h1m1 : 0 ≤ 1 - α₁ := by linarith
  have hc₁ : 0 ≤ (1 - α₂) * (α₁ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh
      u₂.1 u₂.2 + (1 - α₁) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 -
      (α₁ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 +
      (1 - α₁) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2)) :=
    mul_nonneg h1m2 (sub_nonneg.mpr h12)
  have hc₂ : 0 ≤ (1 - α₁) * (α₂ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh
      u₁.1 u₁.2 + (1 - α₂) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 -
      (α₂ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 +
      (1 - α₂) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2)) :=
    mul_nonneg h1m1 (sub_nonneg.mpr h21)
  have hsum : 0 ≤ (α₂ - α₁) * δ_e *
      (totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 -
        totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2) := by
    linarith
  have hpos : 0 < (α₂ - α₁) * δ_e := mul_pos (sub_pos.mpr hα₁₂) hδe
  have hdiff : 0 ≤ totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 -
      totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 :=
    nonneg_of_mul_nonneg_right hsum hpos
  linarith

/-- **Monotonicity of optimal delay in $\alpha$**: for any feasible set $S$, preference weights
$0 \le \alpha_1 < \alpha_2$, and positive delay normalizer $\delta_d > 0$, any minimizer $u_1$ at
$\alpha_1$ achieves delay no greater than any minimizer $u_2$ at $\alpha_2$ (covering endpoint cases
$\alpha_1 = 0$ and $\alpha_2 = 1$). -/
theorem delay_monotone_alpha {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α₁ α₂ δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ < α₂) (hδd : 0 < δ_d)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (hmin₁ : IsMinOn (scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u₁)
    (hmin₂ : IsMinOn (scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u₂) :
    aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 ≤
      aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 := by
  have h12 :
      scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ ≤
        scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₂ := hmin₁ hu₂
  have h21 :
      scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₂ ≤
        scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ := hmin₂ hu₁
  rw [scalarizedObj_apply, scalarizedObj_apply] at h12 h21
  have hα₂ : 0 ≤ α₂ := hα₁.trans hα₁₂.le
  have hc₁ : 0 ≤ α₂ * (α₁ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh
      u₂.1 u₂.2 + (1 - α₁) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 -
      (α₁ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 +
      (1 - α₁) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2)) :=
    mul_nonneg hα₂ (sub_nonneg.mpr h12)
  have hc₂ : 0 ≤ α₁ * (α₂ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh
      u₁.1 u₁.2 + (1 - α₂) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 -
      (α₂ * δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 +
      (1 - α₂) * δ_d * aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2)) :=
    mul_nonneg hα₁ (sub_nonneg.mpr h21)
  have hsum : 0 ≤ (α₂ - α₁) * δ_d *
      (aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 -
        aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2) := by
    linarith
  have hpos : 0 < (α₂ - α₁) * δ_d := mul_pos (sub_pos.mpr hα₁₂) hδd
  have hdiff : 0 ≤ aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 -
      aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 :=
    nonneg_of_mul_nonneg_right hsum hpos
  linarith

/-- Joint monotone comparative statics in preference weight $0 \le \alpha_1 < \alpha_2 \le 1$:
optimal energy decreases while optimal delay increases. -/
theorem energy_antitone_and_delay_monotone_alpha {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α₁ α₂ δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hα₁ : 0 ≤ α₁) (hα₁₂ : α₁ < α₂) (hα₂ : α₂ ≤ 1) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (hmin₁ : IsMinOn (scalarizedObj α₁ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u₁)
    (hmin₂ : IsMinOn (scalarizedObj α₂ δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u₂) :
    totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₂.1 u₂.2 ≤
        totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u₁.1 u₁.2 ∧
      aggregatedDelayClosedForm Q W a p sinr snr u₁.1 u₁.2 ≤
        aggregatedDelayClosedForm Q W a p sinr snr u₂.1 u₂.2 :=
  ⟨energy_antitone_alpha hα₁₂ hα₂ hδe hu₁ hu₂ hmin₁ hmin₂,
   delay_monotone_alpha hα₁ hα₁₂ hδd hu₁ hu₂ hmin₁ hmin₂⟩

/-- Normalized sum $\delta_e E(\eta, x) + \delta_d D(\eta, x)$ of total energy consumption and
aggregated delivery delay used to evaluate joint operating points across preference weights. -/
noncomputable def normalizedEDSum {B U K : ℕ} (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) : ℝ :=
  δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
    δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2

theorem normalizedEDSum_def {B U K : ℕ} (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ) :
    normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh =
      fun u ↦ δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
        δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2 :=
  rfl

@[simp, grind =]
theorem normalizedEDSum_apply {B U K : ℕ} (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      δ_e * totalEnergyClosedForm w_ca T Q W a p sinr snr P_ue P_bh u.1 u.2 +
        δ_d * aggregatedDelayClosedForm Q W a p sinr snr u.1 u.2 :=
  rfl

/-- Exact scaling relation `scalarizedObj (1 / 2) ... u = (1 / 2) * normalizedEDSum ... u`. -/
theorem scalarizedObj_half_eq_half_mul_normalizedEDSum {B U K : ℕ}
    (δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj (1 / 2) δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      (1 / 2) * normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u := by
  rw [scalarizedObj_half_alpha, normalizedEDSum_apply]

/-- Minimizing the normalized energy–delay sum `normalizedEDSum` on any feasible set $S$ is
equivalent to minimizing `scalarizedObj (1 / 2)` on $S$. -/
theorem isMinOn_normalizedEDSum_iff_half {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)} :
    IsMinOn (normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar ↔
      IsMinOn (scalarizedObj (1 / 2) δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S uStar := by
  simp only [isMinOn_iff, scalarizedObj_half_eq_half_mul_normalizedEDSum]
  refine forall₂_congr fun u _ ↦ ?_
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)).symm

/-- Any minimizer `u_half` of `scalarizedObj (1 / 2)` on $S$ achieves a `normalizedEDSum` value at
most that of any two feasible baseline decisions $u_0, u_1 \in S$ (in particular any delay-only
$\alpha = 0$ minimizer and any energy-only $\alpha = 1$ minimizer). -/
theorem normalizedEDSum_half_le_extremes {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u_half u₀ u₁ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hmin : IsMinOn (scalarizedObj (1 / 2) δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u_half)
    (hu₀ : u₀ ∈ S) (hu₁ : u₁ ∈ S) :
    normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u_half ≤
        normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₀ ∧
      normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u_half ≤
        normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ := by
  have hmin_sum := isMinOn_normalizedEDSum_iff_half.mpr hmin
  exact ⟨hmin_sum hu₀, hmin_sum hu₁⟩

/-- Any minimizer `u_half` of `scalarizedObj (1 / 2)` on $S$ achieves strictly smaller
`normalizedEDSum` than any feasible point $u \in S$ that is not itself a global minimizer of
`normalizedEDSum`. -/
theorem normalizedEDSum_half_lt_of_not_isMinOn {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u_half u : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hmin : IsMinOn (scalarizedObj (1 / 2) δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u_half)
    (hu : u ∈ S)
    (hnot : ¬ IsMinOn (normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh) S u) :
    normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u_half <
      normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u := by
  have hmin_sum := isMinOn_normalizedEDSum_iff_half.mpr hmin
  refine lt_of_le_of_ne (hmin_sum hu) fun heq ↦ hnot fun v hv ↦ ?_
  rw [← heq]
  exact hmin_sum hv

end ParetoCompetitivenessAndAlphaMonotonicity

/-! ### 2. Caching Life-Cycle Time and Optimal Spectrum Shift -/

section CachingTimeAndBandwidthShift

/-- Decomposition of `scalarizedObj` at caching duration $T$ into the $T = 0$ baseline objective
plus the linear caching-time term $(\alpha \delta_e w^{ca} Q) T \cdot \mathrm{totalCachedFiles}$. -/
theorem scalarizedObj_eq_zero_time_add {B U K : ℕ}
    (α δ_e δ_d w_ca T Q W : ℝ)
    (a : Fin U → Fin (B + 1) → ℝ) (p : Fin K → ℝ)
    (sinr : Fin U → Fin (B + 1) → ℝ) (snr : Fin (B + 1) → ℝ)
    (P_ue : Fin U → Fin (B + 1) → ℝ) (P_bh : Fin (B + 1) → ℝ)
    (u : ℝ × (Fin (B + 1) → Fin K → ℝ)) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u =
      scalarizedObj α δ_e δ_d w_ca 0 Q W a p sinr snr P_ue P_bh u +
        (α * δ_e * w_ca * Q) * T * totalCachedFiles B u.2 := by
  rcases u with ⟨η, x⟩
  rw [scalarizedObj_eq_decomp, scalarizedObj_eq_decomp,
    cachingEnergy_eq_mul_totalCachedFiles, cachingEnergy_eq_mul_totalCachedFiles]
  dsimp only
  ring

/-- **Caching life-cycle time comparative statics**: for any feasible set $S$, caching durations
$T_1 < T_2$, and positive parameters $\alpha, \delta_e, w^{ca}, Q > 0$, any minimizer $u_2$ at $T_2$
caches no more total files across SBSs than any minimizer $u_1$ at $T_1$. -/
theorem totalCachedFiles_antitone_cachingTime {B U K : ℕ}
    {S : Set (ℝ × (Fin (B + 1) → Fin K → ℝ))}
    {α δ_e δ_d w_ca T₁ T₂ Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hT : T₁ < T₂) (hα : 0 < α) (hδe : 0 < δ_e) (hw_ca : 0 < w_ca) (hQ : 0 < Q)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S)
    (hmin₁ : IsMinOn (scalarizedObj α δ_e δ_d w_ca T₁ Q W a p sinr snr P_ue P_bh) S u₁)
    (hmin₂ : IsMinOn (scalarizedObj α δ_e δ_d w_ca T₂ Q W a p sinr snr P_ue P_bh) S u₂) :
    totalCachedFiles B u₂.2 ≤ totalCachedFiles B u₁.2 := by
  have h12 :
      scalarizedObj α δ_e δ_d w_ca T₁ Q W a p sinr snr P_ue P_bh u₁ ≤
        scalarizedObj α δ_e δ_d w_ca T₁ Q W a p sinr snr P_ue P_bh u₂ := hmin₁ hu₂
  have h21 :
      scalarizedObj α δ_e δ_d w_ca T₂ Q W a p sinr snr P_ue P_bh u₂ ≤
        scalarizedObj α δ_e δ_d w_ca T₂ Q W a p sinr snr P_ue P_bh u₁ := hmin₂ hu₁
  rw [scalarizedObj_eq_zero_time_add (T := T₁) (u := u₁),
    scalarizedObj_eq_zero_time_add (T := T₁) (u := u₂)] at h12
  rw [scalarizedObj_eq_zero_time_add (T := T₂) (u := u₂),
    scalarizedObj_eq_zero_time_add (T := T₂) (u := u₁)] at h21
  have hcomb :
      0 ≤ (α * δ_e * w_ca * Q) * (T₂ - T₁) *
        (totalCachedFiles B u₁.2 - totalCachedFiles B u₂.2) := by
    linear_combination h12 + h21
  have hc : 0 < (α * δ_e * w_ca * Q) * (T₂ - T₁) := by
    have hT' : 0 < T₂ - T₁ := sub_pos.mpr hT
    positivity
  have hdiff : 0 ≤ totalCachedFiles B u₁.2 - totalCachedFiles B u₂.2 :=
    nonneg_of_mul_nonneg_right hcomb hc
  linarith

/-- For fixed positive access coefficient $A > 0$, `optEtaUnconstrained A B_c` is nonincreasing as
the backhaul coefficient $B_c$ increases ($B_1 \le B_2$). -/
theorem optEtaUnconstrained_antitone_backhaul {A B₁ B₂ : ℝ} (hA : 0 < A) (hB : B₁ ≤ B₂) :
    optEtaUnconstrained A B₂ ≤ optEtaUnconstrained A B₁ := by
  rw [optEtaUnconstrained_apply, optEtaUnconstrained_apply]
  have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsqB : √B₁ ≤ √B₂ := Real.sqrt_le_sqrt hB
  have hden : 0 < √A + √B₁ := by positivity
  exact div_le_div_of_nonneg_left hsqA.le hden (by linarith)

/-- For fixed positive access coefficient $A > 0$ and nonnegative backhaul coefficients
$0 \le B_1 < B_2$, `optEtaUnconstrained A` strictly decreases from $B_1$ to $B_2$. -/
theorem optEtaUnconstrained_strictAnti_backhaul {A B₁ B₂ : ℝ}
    (hA : 0 < A) (hB₁ : 0 ≤ B₁) (hB : B₁ < B₂) :
    optEtaUnconstrained A B₂ < optEtaUnconstrained A B₁ := by
  rw [optEtaUnconstrained_apply, optEtaUnconstrained_apply]
  have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
  have hsqB : √B₁ < √B₂ := Real.sqrt_lt_sqrt hB₁ hB
  have hden : 0 < √A + √B₁ := by positivity
  exact div_lt_div_of_pos_left hsqA hden (by linarith)

/-- As the backhaul coefficient increases ($B_1 \le B_2$), the unconstrained optimal backhaul
spectrum share $1 - \eta^*(A, B_c)$ increases monotonically. -/
theorem backhaulShare_monotone_backhaul {A B₁ B₂ : ℝ} (hA : 0 < A) (hB : B₁ ≤ B₂) :
    1 - optEtaUnconstrained A B₁ ≤ 1 - optEtaUnconstrained A B₂ :=
  sub_le_sub_left (optEtaUnconstrained_antitone_backhaul hA hB) 1

/-- As the backhaul coefficient strictly increases ($0 \le B_1 < B_2$), the unconstrained optimal
backhaul spectrum share $1 - \eta^*(A, B_c)$ strictly increases. -/
theorem backhaulShare_strictMono_backhaul {A B₁ B₂ : ℝ}
    (hA : 0 < A) (hB₁ : 0 ≤ B₁) (hB : B₁ < B₂) :
    1 - optEtaUnconstrained A B₁ < 1 - optEtaUnconstrained A B₂ :=
  sub_lt_sub_left (optEtaUnconstrained_strictAnti_backhaul hA hB₁ hB) 1

end CachingTimeAndBandwidthShift

/-! ### 3. Cache Capacity, Delay-Only Top-`N` Optimality, Saturation, Degradation Witness, and
No-Caching Baseline -/

section CapacityMonotonicityDelayOnlyAndSaturation

/-- **Capacity monotonicity of the scalarized value**: for $N_1 \le N_2$, any global minimizer $u_2$
on `feasibleSet N₂` achieves a `scalarizedObj` value no larger than any point $u_1$ in
`feasibleSet N₁` (in particular any minimizer on `feasibleSet N₁`). -/
theorem scalarizedObj_min_antitone_capacity {B U K N₁ N₂ : ℕ}
    {α δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hN : N₁ ≤ N₂)
    (hu₁ : u₁ ∈ feasibleSet N₁ a p sinr snr W γ τ)
    (hmin₂ : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
      (feasibleSet N₂ a p sinr snr W γ τ) u₂) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₂ ≤
      scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ :=
  hmin₂ (feasibleSet_mono_capacity hN hu₁)

/-- For any nonincreasing nonnegative popularity distribution $p$, positive bandwidth $W$,
nonnegative associations $a$, positive backhaul SNRs, and nonnegative backhaul thresholds $\tau$,
replacing the caching placement $x$ of any relaxed feasible point $(\eta, x)$ by `topNCache B K N`
yields a mixed-integer feasible pair $(\eta, \mathrm{topNCache}\,B\,K\,N)$ in `feasibleSet N`. -/
theorem topNCache_mem_feasibleSet_of_mem_relaxed {B U K N : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {η : ℝ} {x : Fin (B + 1) → Fin K → ℝ}
    (hp_anti : Antitone p) (hp0 : ∀ m, 0 ≤ p m)
    (hW : 0 < W) (ha : ∀ i j, 0 ≤ a i j)
    (hsnr : ∀ j ≠ 0, 0 < snr j) (hτ : ∀ j ≠ 0, 0 ≤ τ j)
    (hmem : (η, x) ∈ relaxedFeasibleSet N a p sinr snr W γ τ) :
    (η, topNCache B K N) ∈ feasibleSet N a p sinr snr W γ τ := by
  obtain ⟨hrel, hcap, hbw, hact, hacc, hbh⟩ := mem_relaxedFeasibleSet_iff.mp hmem
  obtain ⟨hact0, hact1⟩ := isBandwidthActive_iff.mp hact
  have htop_bin : IsBinaryCache (topNCache B K N) := isBinaryCache_topNCache B K N
  have htop_cap : IsCapacityFeasible N (topNCache B K N) := isCapacityFeasible_topNCache B K N
  have hload_le : ∀ j ≠ 0,
      backhaulTrafficLoad a p (topNCache B K N) j ≤ backhaulTrafficLoad a p x j :=
    fun j hj ↦ backhaulTrafficLoad_topNCache_le hp_anti hp0 ha hrel hcap hj
  have htop_act : IsBandwidthActive a p η (topNCache B K N) := by
    refine isBandwidthActive_iff.mpr ⟨hact0, fun j hj hpos ↦ ?_⟩
    exact hact1 j hj (lt_of_lt_of_le hpos (hload_le j hj))
  have htop_bh : IsBackhaulQoS a p snr W τ η (topNCache B K N) := by
    rw [isBackhaulQoS_iff_affine hbw.le_one hW ha hp0 hsnr htop_bin.le_one]
    have hbh_aff := (isBackhaulQoS_iff_affine hbw.le_one hW ha hp0 hsnr hrel.le_one).mp hbh
    intro j hj
    have hmul : τ j * (B : ℝ) * backhaulTrafficLoad a p (topNCache B K N) j ≤
        τ j * (B : ℝ) * backhaulTrafficLoad a p x j :=
      mul_le_mul_of_nonneg_left (hload_le j hj) (mul_nonneg (hτ j hj) (Nat.cast_nonneg B))
    exact hmul.trans (hbh_aff j hj)
  exact mem_feasibleSet_iff.mpr ⟨htop_bin, htop_cap, hbw, htop_act, hacc, htop_bh⟩

/-- At fixed spectrum split $\eta \le 1$, `topNCache B K N` achieves aggregated delivery delay no
greater than any relaxed capacity-feasible cache matrix $x$ for any nonincreasing nonnegative
popularity vector $p$. -/
theorem aggregatedDelayClosedForm_topNCache_le {B U K N : ℕ}
    {Q W η : ℝ} {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {x : Fin (B + 1) → Fin K → ℝ}
    (hp_anti : Antitone p) (hp0 : ∀ m, 0 ≤ p m)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (ha : ∀ i j, 0 ≤ a i j) (hsnr : ∀ j ≠ 0, 0 ≤ snr j)
    (hη1 : η ≤ 1) (hx : IsRelaxedCache x) (hcap : IsCapacityFeasible N x) :
    aggregatedDelayClosedForm Q W a p sinr snr η (topNCache B K N) ≤
      aggregatedDelayClosedForm Q W a p sinr snr η x := by
  rw [aggregatedDelayClosedForm_apply, aggregatedDelayClosedForm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj_mem ↦ ?_)
  have hj : j ≠ 0 := mem_sbsFinset_iff.mp hj_mem
  have hload_nonneg : 0 ≤ backhaulTrafficLoad a p (topNCache B K N) j :=
    backhaulTrafficLoad_nonneg (fun i ↦ ha i j) hp0
      ((isBinaryCache_topNCache B K N).le_one j)
  have hload_le : backhaulTrafficLoad a p (topNCache B K N) j ≤ backhaulTrafficLoad a p x j :=
    backhaulTrafficLoad_topNCache_le hp_anti hp0 ha hx hcap hj
  have hsq : (backhaulTrafficLoad a p (topNCache B K N) j) ^ 2 ≤
      (backhaulTrafficLoad a p x j) ^ 2 :=
    sq_le_sq' (by linarith) hload_le
  have hnum : Q * (B : ℝ) * (backhaulTrafficLoad a p (topNCache B K N) j) ^ 2 ≤
      Q * (B : ℝ) * (backhaulTrafficLoad a p x j) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hQ (Nat.cast_nonneg B))
  have hden : 0 ≤ (1 - η) * W * Real.logb 2 (1 + snr j) := by
    have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
    have hlog : 0 ≤ Real.logb 2 (1 + snr j) :=
      Real.logb_nonneg one_lt_two (by linarith [hsnr j hj])
    positivity
  exact div_le_div_of_nonneg_right hnum hden

/-- **Delay-only ($\alpha = 0$) closed-form greedy Zipf top-$N$ global optimality**: whenever
`relaxedFeasibleSet N` is nonempty under nonincreasing unit-mass popularities, single-BS user
association, $U > 0$, positive physical/normalization parameters, and nonnegative backhaul QoS
thresholds, the explicit pair `(optEtaForCache 0 ... (topNCache B K N), topNCache B K N)` belongs to
the mixed-integer `feasibleSet N` and globally minimizes the delay-only objective `scalarizedObj 0`
over **both** `feasibleSet N` and `relaxedFeasibleSet N`. -/
theorem isMinOn_delayOnly_topNCache {B U K N : ℕ}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    (hp_anti : Antitone p) (hp0 : ∀ m, 0 ≤ p m) (hp1 : ∑ m : Fin K, p m = 1)
    (ha : IsSingleAssociation a) (hU : 0 < U) (hQ : 0 < Q) (hW : 0 < W)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 < P_ue i j) (hP_bh : ∀ j ≠ 0, 0 < P_bh j)
    (hτ : ∀ j ≠ 0, 0 ≤ τ j) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hfeas : (relaxedFeasibleSet N a p sinr snr W γ τ).Nonempty) :
    (optEtaForCache 0 δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) ∈ feasibleSet N a p sinr snr W γ τ ∧
      IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
        (feasibleSet N a p sinr snr W γ τ)
        (optEtaForCache 0 δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) ∧
      IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
        (relaxedFeasibleSet N a p sinr snr W γ τ)
        (optEtaForCache 0 δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) := by
  obtain ⟨⟨η₀, x₀⟩, hmem₀⟩ := hfeas
  have htop₀ : (η₀, topNCache B K N) ∈ feasibleSet N a p sinr snr W γ τ :=
    topNCache_mem_feasibleSet_of_mem_relaxed hp_anti hp0 hW ha.nonneg hsnr hτ hmem₀
  have hα : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hopt_mem :
      (optEtaForCache 0 δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) ∈ feasibleSet N a p sinr snr W γ τ :=
    (optEtaForCache_mem_and_le_of_mem_feasibleSet (w_ca := w_ca) (T := T)
      ha hU hQ hW hp0 hp1 hsinr hsnr hP_ue hP_bh hα hδe hδd htop₀).1
  have hmin_rel :
      IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
        (relaxedFeasibleSet N a p sinr snr W γ τ)
        (optEtaForCache 0 δ_e δ_d Q W a p sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) := by
    rintro ⟨η, x⟩ hmem
    have htop : (η, topNCache B K N) ∈ feasibleSet N a p sinr snr W γ τ :=
      topNCache_mem_feasibleSet_of_mem_relaxed hp_anti hp0 hW ha.nonneg hsnr hτ hmem
    have hopt_le := (optEtaForCache_mem_and_le_of_mem_feasibleSet (w_ca := w_ca) (T := T)
      ha hU hQ hW hp0 hp1 hsinr hsnr hP_ue hP_bh hα hδe hδd htop).2
    obtain ⟨hrel, hcap, hbw, _, _, _⟩ := mem_relaxedFeasibleSet_iff.mp hmem
    have hdelay_le := aggregatedDelayClosedForm_topNCache_le (sinr := sinr) hp_anti hp0
      hQ.le hW.le ha.nonneg (fun j hj ↦ (hsnr j hj).le) hbw.le_one hrel hcap
    have hobj_le :
        scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (η, topNCache B K N) ≤
          scalarizedObj 0 δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (η, x) := by
      rw [scalarizedObj_zero_alpha, scalarizedObj_zero_alpha]
      exact mul_le_mul_of_nonneg_left hdelay_le hδd.le
    exact hopt_le.trans hobj_le
  exact ⟨hopt_mem, fun u hu ↦ hmin_rel (feasibleSet_subset_relaxedFeasibleSet hu), hmin_rel⟩

/-- Specialization of `isMinOn_delayOnly_topNCache` to Zipf file popularities `zipfProb K r` with
nonnegative skewness $r \ge 0$. -/
theorem isMinOn_delayOnly_topNCache_zipf {B U K N : ℕ} [NeZero K]
    {r δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    (hr : 0 ≤ r) (ha : IsSingleAssociation a) (hU : 0 < U) (hQ : 0 < Q) (hW : 0 < W)
    (hsinr : ∀ i j, 0 < sinr i j) (hsnr : ∀ j ≠ 0, 0 < snr j)
    (hP_ue : ∀ i j, 0 < P_ue i j) (hP_bh : ∀ j ≠ 0, 0 < P_bh j)
    (hτ : ∀ j ≠ 0, 0 ≤ τ j) (hδe : 0 < δ_e) (hδd : 0 < δ_d)
    (hfeas : (relaxedFeasibleSet N a (zipfProb K r) sinr snr W γ τ).Nonempty) :
    (optEtaForCache 0 δ_e δ_d Q W a (zipfProb K r) sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) ∈ feasibleSet N a (zipfProb K r) sinr snr W γ τ ∧
      IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh)
        (feasibleSet N a (zipfProb K r) sinr snr W γ τ)
        (optEtaForCache 0 δ_e δ_d Q W a (zipfProb K r) sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) ∧
      IsMinOn (scalarizedObj 0 δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh)
        (relaxedFeasibleSet N a (zipfProb K r) sinr snr W γ τ)
        (optEtaForCache 0 δ_e δ_d Q W a (zipfProb K r) sinr snr P_ue P_bh γ τ (topNCache B K N),
          topNCache B K N) :=
  isMinOn_delayOnly_topNCache (antitone_zipfProb hr) (zipfProb_nonneg r) (sum_zipfProb r)
    ha hU hQ hW hsinr hsnr hP_ue hP_bh hτ hδe hδd hfeas

/-- **Capacity saturation**: if a minimizer `uStar` on `feasibleSet N₂` already uses at most $N_1$
files per SBS (`IsCapacityFeasible N₁ uStar.2`), then `uStar` remains feasible and optimal on
`feasibleSet N` for every intermediate capacity $N_1 \le N \le N_2$. -/
theorem isMinOn_of_capacity_saturation {B U K N₁ N N₂ : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {f : ℝ × (Fin (B + 1) → Fin K → ℝ) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (h1 : N₁ ≤ N) (h2 : N ≤ N₂)
    (hu : uStar ∈ feasibleSet N₂ a p sinr snr W γ τ)
    (hmin : IsMinOn f (feasibleSet N₂ a p sinr snr W γ τ) uStar)
    (hcap : IsCapacityFeasible N₁ uStar.2) :
    uStar ∈ feasibleSet N a p sinr snr W γ τ ∧
      IsMinOn f (feasibleSet N a p sinr snr W γ τ) uStar := by
  obtain ⟨hbin, _, hbw, hact, hacc, hbh⟩ := mem_feasibleSet_iff.mp hu
  exact ⟨mem_feasibleSet_iff.mpr ⟨hbin, hcap.mono h1, hbw, hact, hacc, hbh⟩,
    fun u huN ↦ hmin (feasibleSet_mono_capacity h2 huN)⟩

/-- At equal preference $\alpha = 1 / 2$, `normalizedEDSum` is nonincreasing with respect to per-SBS
cache capacity $N_1 \le N_2$: any minimizer $u_2$ of `scalarizedObj (1 / 2)` on `feasibleSet N₂`
achieves `normalizedEDSum` no larger than any point $u_1 \in \mathrm{feasibleSet}\,N_1$. -/
theorem normalizedEDSum_antitone_capacity_at_half {B U K N₁ N₂ : ℕ}
    {δ_e δ_d w_ca T Q W : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hN : N₁ ≤ N₂)
    (hu₁ : u₁ ∈ feasibleSet N₁ a p sinr snr W γ τ)
    (hmin₂ : IsMinOn (scalarizedObj (1 / 2) δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
      (feasibleSet N₂ a p sinr snr W γ τ) u₂) :
    normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₂ ≤
      normalizedEDSum δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh u₁ :=
  (isMinOn_normalizedEDSum_iff_half.mpr hmin₂) (feasibleSet_mono_capacity hN hu₁)

private lemma sum_sbsFinset_one {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ j ∈ sbsFinset 1, f j = f 1 := by
  refine Finset.sum_eq_single 1 ?_ ?_
  · intro j hj hne
    have hj0 : j ≠ 0 := mem_sbsFinset_iff.mp hj
    fin_cases j
    · contradiction
    · contradiction
  · intro hnot
    exact absurd (mem_sbsFinset_iff.mpr one_ne_zero) hnot

private lemma witness_coeffs_eq_one :
    accessScalarCoeff (1 / 10 : ℝ) 1 1 1 1 erratum14dAssoc
        (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) = 1 ∧
      ∀ x : Fin 2 → Fin 1 → ℝ,
        backhaulTrafficLoad erratum14dAssoc (zipfProb 1 1) x 1 = 1 - x 1 0 ∧
        backhaulScalarCoeff (1 / 10 : ℝ) 1 1 1 1 erratum14dAssoc
          (zipfProb 1 1) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) x = (1 - x 1 0) ^ 2 := by
  have hp1 : zipfProb 1 1 0 = 1 := by
    have hsum : ∑ m : Fin 1, zipfProb 1 1 m = 1 := sum_zipfProb 1
    simpa only [Fin.sum_univ_one] using hsum
  have hlog : Real.logb 2 (1 + (1 : ℝ)) = 1 := by
    norm_num [Real.logb_self_eq_one one_lt_two]
  have ha0 : erratum14dAssoc 0 0 = 0 := erratum14dAssoc_values.1
  have ha1 : erratum14dAssoc 0 1 = 1 := erratum14dAssoc_values.2
  refine ⟨?_, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [accessScalarCoeff_apply, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_one]
    rw [ha0, ha1, hlog]
    norm_num
  · rw [backhaulTrafficLoad_apply, Fin.sum_univ_one, Fin.sum_univ_one, hp1, ha1]
    ring
  · rw [backhaulScalarCoeff_apply, sum_sbsFinset_one]
    have hload : backhaulTrafficLoad erratum14dAssoc (zipfProb 1 1) x 1 = 1 - x 1 0 := by
      rw [backhaulTrafficLoad_apply, Fin.sum_univ_one, Fin.sum_univ_one, hp1, ha1]
      ring
    rw [hload, hlog]
    ring

/-- **Capacity increase can degrade the unweighted normalized energy–delay sum**: when delay
optimization is prioritized ($\alpha \in (0, 1 / 2)$), enlarging cache capacity from $N_1 = 0$ to
$N_2 = 1$ can strictly improve `scalarizedObj` while strictly worsening `normalizedEDSum`. -/
theorem exists_capacity_increase_degrades_normalizedEDSum :
    ∃ (B U K N₁ N₂ : ℕ) (w_ca T Q W r α δ_e δ_d : ℝ)
      (a : Fin U → Fin (B + 1) → ℝ) (sinr : Fin U → Fin (B + 1) → ℝ)
      (snr : Fin (B + 1) → ℝ) (P_ue : Fin U → Fin (B + 1) → ℝ)
      (P_bh : Fin (B + 1) → ℝ) (γ : Fin U → ℝ) (τ : Fin (B + 1) → ℝ)
      (u₁ u₂ : ℝ × (Fin (B + 1) → Fin K → ℝ)),
      0 < B ∧ 0 < U ∧ 0 < K ∧ N₁ < N₂ ∧
      0 < w_ca ∧ 0 < T ∧ 0 < Q ∧ 0 < W ∧ 0 ≤ r ∧
      α ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ 0 < δ_e ∧ 0 < δ_d ∧
      IsSingleAssociation a ∧
      (∀ i j, 0 < sinr i j) ∧ (∀ j ≠ 0, 0 < snr j) ∧
      (∀ i j, 0 < P_ue i j) ∧ (∀ j ≠ 0, 0 < P_bh j) ∧
      (∀ i, 0 < γ i) ∧ (∀ j ≠ 0, 0 < τ j) ∧
      u₁ ∈ feasibleSet N₁ a (zipfProb K r) sinr snr W γ τ ∧
      IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh)
        (feasibleSet N₁ a (zipfProb K r) sinr snr W γ τ) u₁ ∧
      u₂ ∈ feasibleSet N₂ a (zipfProb K r) sinr snr W γ τ ∧
      IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh)
        (feasibleSet N₂ a (zipfProb K r) sinr snr W γ τ) u₂ ∧
      scalarizedObj α δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh u₂ <
        scalarizedObj α δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh u₁ ∧
      normalizedEDSum δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh u₁ <
        normalizedEDSum δ_e δ_d w_ca T Q W a (zipfProb K r) sinr snr P_ue P_bh u₂ := by
  let a : Fin 1 → Fin 2 → ℝ := erratum14dAssoc
  let p : Fin 1 → ℝ := zipfProb 1 1
  let sinr : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let snr : Fin 2 → ℝ := fun _ ↦ 1
  let P_ue : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
  let P_bh : Fin 2 → ℝ := fun _ ↦ 1
  let γ : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let τ : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 4
  let u₁ : ℝ × (Fin 2 → Fin 1 → ℝ) := ((1 / 2 : ℝ), noCacheMatrix 1 1)
  let u₂ : ℝ × (Fin 2 → Fin 1 → ℝ) := ((1 : ℝ), topNCache 1 1 1)
  have hsa : IsSingleAssociation a := by
    change IsSingleAssociation erratum14dAssoc
    rw [erratum14dAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius erratum14dBsPos erratum14dUePos
  have hlog : Real.logb 2 (1 + (1 : ℝ)) = 1 := by
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hp1 : zipfProb 1 1 0 = 1 := by
    have hsum : ∑ m : Fin 1, zipfProb 1 1 m = 1 := sum_zipfProb 1
    simpa only [Fin.sum_univ_one] using hsum
  obtain ⟨hA_eq, hB_eq⟩ := witness_coeffs_eq_one
  have heval : ∀ η : ℝ, ∀ x : Fin 2 → Fin 1 → ℝ,
      scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh (η, x) =
        x 1 0 + 1 / η + (1 - x 1 0) ^ 2 / (1 - η) := by
    intro η x
    rw [scalarizedObj_eq_decomp, cachingEnergy_eq_mul_totalCachedFiles, totalCachedFiles_apply,
      sum_sbsFinset_one, Fin.sum_univ_one, hA_eq, (hB_eq x).2]
    ring
  have hge4_of_zero : ∀ η : ℝ, ∀ x : Fin 2 → Fin 1 → ℝ,
      η ∈ Set.Ioo (0 : ℝ) 1 → x 1 0 = 0 →
      (4 : ℝ) ≤ scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh (η, x) := by
    intro η x hη hx0
    rw [heval η x, hx0]
    simp only [sub_zero, one_pow, zero_add]
    rw [div_add_div_one_sub_eq_sq_add zero_le_one zero_le_one hη, Real.sqrt_one]
    have h1η : 0 < 1 - η := sub_pos.mpr hη.2
    have hsq : 0 ≤ (1 * (1 - η) - 1 * η) ^ 2 / (η * (1 - η)) :=
      div_nonneg (sq_nonneg _) (mul_pos hη.1 h1η).le
    linarith
  have ha0 : a 0 0 = 0 := erratum14dAssoc_values.1
  have ha1 : a 0 1 = 1 := erratum14dAssoc_values.2
  have hu₁_mem : u₁ ∈ feasibleSet 0 a p sinr snr 1 γ τ := by
    have hbw₁ : IsBandwidthFraction (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
    have hacc₁ : IsAccessQoS a p sinr 1 γ (1 / 2) := by
      intro i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      rw [Fin.sum_univ_two]
      simp only [accessRate_apply, accessTrafficLoad_apply, Fin.sum_univ_one,
        p, hp1, sinr, hlog]
      rw [ha0, ha1]
      norm_num [γ]
    have hbh₁ : IsBackhaulQoS a p snr 1 τ (1 / 2) (noCacheMatrix 1 1) := by
      intro j hj _
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      rw [backhaulRate_apply, (hB_eq (noCacheMatrix 1 1)).1, noCacheMatrix_apply]
      simp only [sub_zero, snr, hlog, τ, one_ne_zero, ↓reduceIte]
      norm_num
    exact mem_feasibleSet_iff.mpr
      ⟨isBinaryCache_noCacheMatrix 1 1, isCapacityFeasible_noCacheMatrix 1 1 0, hbw₁,
        isBandwidthActive_of_pos_qos hbw₁ ⟨0, by norm_num [γ]⟩
          (fun j hj ↦ by fin_cases j <;> simp_all [τ]) hacc₁ hbh₁,
        hacc₁, hbh₁⟩
  have hmin₁ :
      IsMinOn (scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh)
        (feasibleSet 0 a p sinr snr 1 γ τ) u₁ := by
    rintro ⟨η, x⟩ hmem
    obtain ⟨hbin, hcap, _, hact, _, _⟩ := mem_feasibleSet_iff.mp hmem
    dsimp only at hbin hcap hact
    have hx_le : x 1 0 ≤ 0 := by
      have hc := hcap 1 one_ne_zero
      rwa [Fin.sum_univ_one, Nat.cast_zero] at hc
    have hx0 : x 1 0 = 0 := le_antisymm hx_le (hbin.nonneg 1 0)
    have hη0 : 0 < η := (isBandwidthActive_iff.mp hact).1 0 1 (by simp [ha1])
    have hload1 : 0 < backhaulTrafficLoad a p x 1 := by
      rw [(hB_eq x).1, hx0]
      norm_num
    have hη1 : η < 1 := (isBandwidthActive_iff.mp hact).2 1 one_ne_zero hload1
    change scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₁ ≤
      scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh (η, x)
    have hu₁_val :
        scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₁ = 4 := by
      rw [heval (1 / 2) (noCacheMatrix 1 1), noCacheMatrix_apply]
      norm_num
    rw [hu₁_val]
    exact hge4_of_zero η x ⟨hη0, hη1⟩ hx0
  have hu₂_mem : u₂ ∈ feasibleSet 1 a p sinr snr 1 γ τ := by
    have hbw₂ : IsBandwidthFraction (1 : ℝ) := ⟨zero_le_one, le_rfl⟩
    have hacc₂ : IsAccessQoS a p sinr 1 γ 1 := by
      intro i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      rw [Fin.sum_univ_two]
      simp only [accessRate_apply, accessTrafficLoad_apply, Fin.sum_univ_one,
        p, hp1, sinr, hlog]
      rw [ha0, ha1]
      norm_num [γ]
    have hbh₂ : IsBackhaulQoS a p snr 1 τ 1 (topNCache 1 1 1) := by
      intro j hj hload
      have hj1 : j = 1 := by fin_cases j <;> simp_all
      subst hj1
      rw [(hB_eq (topNCache 1 1 1)).1, topNCache_apply] at hload
      norm_num at hload
    exact mem_feasibleSet_iff.mpr
      ⟨isBinaryCache_topNCache 1 1 1, isCapacityFeasible_topNCache 1 1 1, hbw₂,
        isBandwidthActive_of_pos_qos hbw₂ ⟨0, by norm_num [γ]⟩
          (fun j hj ↦ by fin_cases j <;> simp_all [τ]) hacc₂ hbh₂,
        hacc₂, hbh₂⟩
  have hmin₂ :
      IsMinOn (scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh)
        (feasibleSet 1 a p sinr snr 1 γ τ) u₂ := by
    rintro ⟨η, x⟩ hmem
    obtain ⟨hbin, _, hbw, hact, _, _⟩ := mem_feasibleSet_iff.mp hmem
    dsimp only at hbin hbw hact
    change scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₂ ≤
      scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh (η, x)
    have hu₂_val :
        scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₂ = 2 := by
      rw [heval 1 (topNCache 1 1 1), topNCache_apply]
      norm_num
    rw [hu₂_val]
    have hη0 : 0 < η := (isBandwidthActive_iff.mp hact).1 0 1 (by simp [ha1])
    rcases hbin 1 0 with hx0 | hx1
    · have hload1 : 0 < backhaulTrafficLoad a p x 1 := by
        rw [(hB_eq x).1, hx0]
        norm_num
      have hη1 : η < 1 := (isBandwidthActive_iff.mp hact).2 1 one_ne_zero hload1
      exact (by norm_num : (2 : ℝ) ≤ 4).trans (hge4_of_zero η x ⟨hη0, hη1⟩ hx0)
    · rw [heval η x, hx1]
      simp only [sub_self, zero_pow two_ne_zero, zero_div, add_zero]
      have h1div : (1 : ℝ) ≤ 1 / η := (one_le_div hη0).mpr hbw.le_one
      linarith
  have hobj_val₁ :
      scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₁ = 4 := by
    rw [heval (1 / 2) (noCacheMatrix 1 1), noCacheMatrix_apply]
    norm_num
  have hobj_val₂ :
      scalarizedObj (1 / 10 : ℝ) 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₂ = 2 := by
    rw [heval 1 (topNCache 1 1 1), topNCache_apply]
    norm_num
  have hsum_val₁ : normalizedEDSum 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₁ = 8 := by
    rw [normalizedEDSum_apply, totalEnergyClosedForm_apply, aggregatedDelayClosedForm_apply]
    simp_rw [sum_sbsFinset_one]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [u₁, noCacheMatrix_apply, ha0, ha1, p, hp1, sinr, snr, P_ue, P_bh, hlog,
      backhaulTrafficLoad_apply, Fin.sum_univ_one, sub_zero, mul_zero, zero_mul]
    norm_num
  have hsum_val₂ : normalizedEDSum 1 1 1 10 1 1 a p sinr snr P_ue P_bh u₂ = 12 := by
    rw [normalizedEDSum_apply, totalEnergyClosedForm_apply, aggregatedDelayClosedForm_apply]
    simp_rw [sum_sbsFinset_one]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [u₂, topNCache_apply, one_ne_zero, ↓reduceIte, Fin.val_zero, Nat.zero_lt_one,
      ha0, ha1, p, hp1, sinr, snr, P_ue, P_bh, hlog, backhaulTrafficLoad_apply,
      Fin.sum_univ_one, sub_self, mul_zero, zero_mul]
    norm_num
  refine ⟨1, 1, 1, 0, 1, 1, 10, 1, 1, 1, 1 / 10, 1, 1, a, sinr, snr, P_ue, P_bh, γ, τ, u₁, u₂,
    one_pos, one_pos, one_pos, Nat.zero_lt_one, one_pos, by norm_num, one_pos, one_pos,
    by norm_num, ⟨by norm_num, by norm_num⟩, one_pos, one_pos, hsa,
    fun _ _ ↦ one_pos, fun _ _ ↦ one_pos, fun _ _ ↦ one_pos, fun _ _ ↦ one_pos,
    fun _ ↦ by norm_num [γ], fun j hj ↦ by fin_cases j <;> simp_all [τ],
    hu₁_mem, hmin₁, hu₂_mem, hmin₂, ?_, ?_⟩
  · linarith
  · linarith

/-- Any feasible no-edge-caching baseline `(η, noCacheMatrix B K) ∈ feasibleSet N` already belongs
to `feasibleSet 0`. -/
theorem noCache_mem_feasibleSet_zero {B U K N : ℕ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ} {η : ℝ}
    (h : (η, noCacheMatrix B K) ∈ feasibleSet N a p sinr snr W γ τ) :
    (η, noCacheMatrix B K) ∈ feasibleSet 0 a p sinr snr W γ τ := by
  obtain ⟨hbin, _, hbw, hact, hacc, hbh⟩ := mem_feasibleSet_iff.mp h
  exact mem_feasibleSet_iff.mpr
    ⟨hbin, isCapacityFeasible_noCacheMatrix B K 0, hbw, hact, hacc, hbh⟩

/-- Characterization of feasibility for the no-edge-caching baseline `(η, noCacheMatrix B K)`:
membership in `feasibleSet N` is equivalent to membership in `feasibleSet 0`. -/
theorem noCache_mem_feasibleSet_iff {B U K : ℕ} (N : ℕ)
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {W : ℝ} {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ} {η : ℝ} :
    (η, noCacheMatrix B K) ∈ feasibleSet N a p sinr snr W γ τ ↔
      (η, noCacheMatrix B K) ∈ feasibleSet 0 a p sinr snr W γ τ :=
  ⟨noCache_mem_feasibleSet_zero, fun h ↦ feasibleSet_mono_capacity (Nat.zero_le N) h⟩

/-- Any minimizer `uStar` of `scalarizedObj` on `feasibleSet N` achieves objective value no worse
than any feasible no-edge-caching baseline `(η, noCacheMatrix B K)`. -/
theorem scalarizedObj_min_le_noCache {B U K N : ℕ}
    {α δ_e δ_d w_ca T Q W η : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hmin : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
      (feasibleSet N a p sinr snr W γ τ) uStar)
    (hno : (η, noCacheMatrix B K) ∈ feasibleSet N a p sinr snr W γ τ) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh uStar ≤
      scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (η, noCacheMatrix B K) :=
  hmin hno

/-- Variant of `scalarizedObj_min_le_noCache` taking feasibility in the zero-capacity baseline set
`feasibleSet 0`. -/
theorem scalarizedObj_min_le_noCache_of_zero {B U K N : ℕ}
    {α δ_e δ_d w_ca T Q W η : ℝ}
    {a : Fin U → Fin (B + 1) → ℝ} {p : Fin K → ℝ}
    {sinr : Fin U → Fin (B + 1) → ℝ} {snr : Fin (B + 1) → ℝ}
    {P_ue : Fin U → Fin (B + 1) → ℝ} {P_bh : Fin (B + 1) → ℝ}
    {γ : Fin U → ℝ} {τ : Fin (B + 1) → ℝ}
    {uStar : ℝ × (Fin (B + 1) → Fin K → ℝ)}
    (hmin : IsMinOn (scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh)
      (feasibleSet N a p sinr snr W γ τ) uStar)
    (hno : (η, noCacheMatrix B K) ∈ feasibleSet 0 a p sinr snr W γ τ) :
    scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh uStar ≤
      scalarizedObj α δ_e δ_d w_ca T Q W a p sinr snr P_ue P_bh (η, noCacheMatrix B K) :=
  hmin (feasibleSet_mono_capacity (Nat.zero_le N) hno)

end CapacityMonotonicityDelayOnlyAndSaturation

/-! ### 4. Multi-SBS, Multi-UE, Multi-File 2D Euclidean HetNet Benchmark -/

section MultiSbsEuclideanBenchmark

/-- Concrete 2D Euclidean base-station placement with center MBS `0` at $(0, 0)$, SBS `1` at
$(100, 0)$, and SBS `2` at $(-100, 0)$. -/
noncomputable def benchmarkBsPos (j : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if j = 0 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  else if j = 1 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![100, 0]
  else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-100, 0]

theorem benchmarkBsPos_def (j : Fin 3) :
    benchmarkBsPos j =
      if j = 0 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
      else if j = 1 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![100, 0]
      else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-100, 0] :=
  rfl

/-- Concrete 2D Euclidean user placement with UE `0` at $(90, 0)$ (inside SBS `1` coverage),
UE `1` at $(-90, 0)$ (inside SBS `2` coverage), and UE `2` at $(0, 100)$ (outside all SBS
coverage radii, served by MBS `0`). -/
noncomputable def benchmarkUePos (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![90, 0]
  else if i = 1 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-90, 0]
  else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 100]

theorem benchmarkUePos_def (i : Fin 3) :
    benchmarkUePos i =
      if i = 0 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![90, 0]
      else if i = 1 then (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-90, 0]
      else (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 100] :=
  rfl

private lemma dist_sq_eval (x₁ y₁ x₂ y₂ : ℝ) :
    dist ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₁, y₁])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x₂, y₂]) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma fin3_cases (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by
  fin_cases j <;> simp

/-- Every base station in `benchmarkBsPos` lies within macro coverage radius `table1MbsRadius` of
MBS `0`. -/
theorem dist_benchmarkBsPos_le_mbsRadius (j : Fin 3) :
    dist (benchmarkBsPos j) (benchmarkBsPos 0) ≤ table1MbsRadius := by
  have hRm : table1MbsRadius = 400 := rfl
  rw [← sq_le_sq₀ dist_nonneg table1MbsRadius_pos.le, hRm]
  rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [benchmarkBsPos_def, ↓reduceIte, one_ne_zero, Fin.ext_iff, Fin.val_two,
      Fin.val_zero, Fin.val_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, dist_sq_eval] <;>
    norm_num

private lemma benchmarkBsPos_ne_zero {j : Fin 3} (hj : j ≠ 0) :
    benchmarkBsPos j ≠ benchmarkBsPos 0 := by
  intro h
  have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
  fin_cases j <;> simp_all [benchmarkBsPos_def]

private lemma benchmarkUePos_ne_bsPos (i j : Fin 3) :
    benchmarkUePos i ≠ benchmarkBsPos j := by
  intro h
  have h0 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 0
  have h1 := congr_fun (congr_arg (EuclideanSpace.equiv (Fin 2) ℝ) h) 1
  fin_cases i <;> fin_cases j <;>
    simp_all [benchmarkUePos_def, benchmarkBsPos_def] <;> norm_num at *

private lemma benchmark_dist_bounds :
    dist (benchmarkUePos 0) (benchmarkBsPos 1) ≤ table1SbsRadius ∧
      table1SbsRadius < dist (benchmarkUePos 0) (benchmarkBsPos 2) ∧
      dist (benchmarkUePos 1) (benchmarkBsPos 2) ≤ table1SbsRadius ∧
      table1SbsRadius < dist (benchmarkUePos 1) (benchmarkBsPos 1) ∧
      ∀ j ≠ 0, table1SbsRadius < dist (benchmarkUePos 2) (benchmarkBsPos j) := by
  have hRs : table1SbsRadius = 40 := rfl
  refine ⟨?_, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · rw [← sq_le_sq₀ dist_nonneg table1SbsRadius_pos.le, hRs]
    simp only [benchmarkUePos_def, benchmarkBsPos_def, ↓reduceIte, one_ne_zero, dist_sq_eval]
    norm_num
  · rw [← sq_lt_sq₀ table1SbsRadius_pos.le dist_nonneg, hRs]
    simp only [benchmarkUePos_def, benchmarkBsPos_def, ↓reduceIte, Fin.ext_iff, Fin.val_two,
      Fin.val_zero, Fin.val_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, dist_sq_eval]
    norm_num
  · rw [← sq_le_sq₀ dist_nonneg table1SbsRadius_pos.le, hRs]
    simp only [benchmarkUePos_def, benchmarkBsPos_def, one_ne_zero, ↓reduceIte, Fin.ext_iff,
      Fin.val_two, Fin.val_zero, Fin.val_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, dist_sq_eval]
    norm_num
  · rw [← sq_lt_sq₀ table1SbsRadius_pos.le dist_nonneg, hRs]
    simp only [benchmarkUePos_def, benchmarkBsPos_def, one_ne_zero, ↓reduceIte, dist_sq_eval]
    norm_num
  · rw [← sq_lt_sq₀ table1SbsRadius_pos.le dist_nonneg, hRs]
    rcases fin3_cases j with rfl | rfl | rfl
    · contradiction
    · simp only [benchmarkUePos_def, benchmarkBsPos_def, one_ne_zero, ↓reduceIte, Fin.ext_iff,
        Fin.val_two, Fin.val_zero, Fin.val_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, dist_sq_eval]
      norm_num
    · simp only [benchmarkUePos_def, benchmarkBsPos_def, ↓reduceIte, Fin.ext_iff, Fin.val_two,
        Fin.val_zero, Fin.val_one, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, dist_sq_eval]
      norm_num

/-- Geometric nearest-SBS / MBS-fallback association matrix on the 3-BS, 3-UE 2D Euclidean
benchmark (`benchmarkBsPos`, `benchmarkUePos`) with SBS coverage radius `table1SbsRadius`. -/
noncomputable def benchmarkAssoc : Fin 3 → Fin 3 → ℝ :=
  geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos

theorem benchmarkAssoc_def :
    benchmarkAssoc = geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos :=
  rfl

/-- Exact association verification on the 2D Euclidean benchmark: UE `0` associates with SBS `1`,
UE `1` associates with SBS `2`, and out-of-SBS-coverage UE `2` connects directly to MBS `0`. -/
theorem benchmarkAssoc_spec :
    benchmarkAssoc 0 1 = 1 ∧ benchmarkAssoc 1 2 = 1 ∧ benchmarkAssoc 2 0 = 1 := by
  have hsa : IsSingleAssociation benchmarkAssoc := by
    rw [benchmarkAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos
  obtain ⟨hd01, hd02, hd12, hd11, hd2⟩ := benchmark_dist_bounds
  have h20 : benchmarkAssoc 2 0 = 1 := by
    rw [benchmarkAssoc_def, geomAssoc_zero_eq_one_iff]
    exact hd2
  have h01 : benchmarkAssoc 0 1 = 1 := by
    have hnot0 : benchmarkAssoc 0 0 = 0 := by
      refine (hsa.1 0 0).resolve_right fun h1 ↦ ?_
      rw [benchmarkAssoc_def, geomAssoc_zero_eq_one_iff] at h1
      exact (h1 1 one_ne_zero).not_ge hd01
    have hnot2 : benchmarkAssoc 0 2 = 0 := by
      refine (hsa.1 0 2).resolve_right fun h1 ↦ ?_
      rw [benchmarkAssoc_def] at h1
      exact hd02.not_ge (dist_le_radius_of_geomAssoc_eq_one h1 (by decide))
    have hsum := hsa.2 0
    rw [Fin.sum_univ_three, hnot0, hnot2] at hsum
    linarith
  have h12 : benchmarkAssoc 1 2 = 1 := by
    have hnot0 : benchmarkAssoc 1 0 = 0 := by
      refine (hsa.1 1 0).resolve_right fun h1 ↦ ?_
      rw [benchmarkAssoc_def, geomAssoc_zero_eq_one_iff] at h1
      exact (h1 2 (by decide)).not_ge hd12
    have hnot1 : benchmarkAssoc 1 1 = 0 := by
      refine (hsa.1 1 1).resolve_right fun h1 ↦ ?_
      rw [benchmarkAssoc_def] at h1
      exact hd11.not_ge (dist_le_radius_of_geomAssoc_eq_one h1 one_ne_zero)
    have hsum := hsa.2 1
    rw [Fin.sum_univ_three, hnot0, hnot1] at hsum
    linarith
  exact ⟨h01, h12, h20⟩

/-- Base-station transmit powers in watts on the multi-SBS benchmark (`table1MbsPowerWatt` for MBS
`0`, `table1SbsPowerWatt 23` for SBSs `1` and `2`). -/
noncomputable def benchmarkPower (j : Fin 3) : ℝ :=
  if j = 0 then table1MbsPowerWatt else table1SbsPowerWatt 23

theorem benchmarkPower_def (j : Fin 3) :
    benchmarkPower j = if j = 0 then table1MbsPowerWatt else table1SbsPowerWatt 23 :=
  rfl

private lemma benchmarkPower_pos (j : Fin 3) : 0 < benchmarkPower j := by
  rw [benchmarkPower_def]
  split_ifs
  · exact table1MbsPowerWatt_pos
  · exact table1SbsPowerWatt_pos 23

/-- Genuine access-link SINR matrix on the 3-BS, 3-UE 2D Euclidean benchmark computed via
`accessSINR` with Table I parameters, Friis reference loss, and unit-mean LOS fading. -/
noncomputable def benchmarkSINR : Fin 3 → Fin 3 → ℝ :=
  accessSINR benchmarkPower table1AntennaGain
    (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
    table1NoisePsdWattPerHz table1BandwidthHz
    (fun _ _ ↦ 1) (fun _ _ ↦ table1LosExp)
    benchmarkBsPos benchmarkUePos

theorem benchmarkSINR_def :
    benchmarkSINR =
      accessSINR benchmarkPower table1AntennaGain
        (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
        table1NoisePsdWattPerHz table1BandwidthHz
        (fun _ _ ↦ 1) (fun _ _ ↦ table1LosExp)
        benchmarkBsPos benchmarkUePos :=
  rfl

/-- Strict positivity of `benchmarkSINR` on every user–BS link. -/
theorem benchmarkSINR_pos (i j : Fin 3) : 0 < benchmarkSINR i j := by
  rw [benchmarkSINR_def]
  exact accessSINR_pos (benchmarkPower_pos j) (fun j' ↦ (benchmarkPower_pos j').le)
    zero_lt_one (fun _ ↦ zero_le_one) table1AntennaGain_pos
    (friisRefLoss_pos (by positivity) table1CarrierFreqHz_pos)
    table1NoisePsdWattPerHz_pos table1BandwidthHz_pos (benchmarkUePos_ne_bsPos i j)

/-- Genuine wireless backhaul SNR vector on the 3-BS 2D Euclidean benchmark computed via
`backhaulSNR` with Table I parameters. -/
noncomputable def benchmarkSNR : Fin 3 → ℝ :=
  backhaulSNR table1MbsPowerWatt table1AntennaGain
    (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
    table1NoisePsdWattPerHz table1BandwidthHz
    (fun _ ↦ 1) (fun _ ↦ table1LosExp)
    benchmarkBsPos

theorem benchmarkSNR_def :
    benchmarkSNR =
      backhaulSNR table1MbsPowerWatt table1AntennaGain
        (friisRefLoss (3 * (10 : ℝ) ^ (8 : ℕ)) table1CarrierFreqHz)
        table1NoisePsdWattPerHz table1BandwidthHz
        (fun _ ↦ 1) (fun _ ↦ table1LosExp)
        benchmarkBsPos :=
  rfl

/-- Strict positivity of `benchmarkSNR` at every small cell base station $j \ne 0$. -/
theorem benchmarkSNR_pos {j : Fin 3} (hj : j ≠ 0) : 0 < benchmarkSNR j := by
  rw [benchmarkSNR_def]
  exact backhaulSNR_pos table1MbsPowerWatt_pos zero_lt_one table1AntennaGain_pos
    (friisRefLoss_pos (by positivity) table1CarrierFreqHz_pos)
    table1NoisePsdWattPerHz_pos table1BandwidthHz_pos (benchmarkBsPos_ne_zero hj)

/-- Strictly positive per-user access QoS thresholds on the multi-SBS benchmark, set to half the
total serving access rate at $\eta = 1 / 2$ under `zipfProb 4 1`. -/
noncomputable def benchmarkGamma (i : Fin 3) : ℝ :=
  (1 / 2) * ∑ j : Fin 3,
    accessRate benchmarkAssoc (zipfProb 4 1) benchmarkSINR table1BandwidthHz (1 / 2) i j *
      benchmarkAssoc i j

theorem benchmarkGamma_def (i : Fin 3) :
    benchmarkGamma i =
      (1 / 2) * ∑ j : Fin 3,
        accessRate benchmarkAssoc (zipfProb 4 1) benchmarkSINR table1BandwidthHz (1 / 2) i j *
          benchmarkAssoc i j :=
  rfl

private lemma benchmark_accessTrafficLoad_pos (j : Fin 3) :
    0 < accessTrafficLoad benchmarkAssoc (zipfProb 4 1) j := by
  have hsa : IsSingleAssociation benchmarkAssoc := by
    rw [benchmarkAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos
  rw [accessTrafficLoad_eq_sum_assoc benchmarkAssoc (sum_zipfProb 1) j, Fin.sum_univ_three]
  rcases fin3_cases j with rfl | rfl | rfl
  · have h0 := hsa.nonneg 0 0; have h1 := hsa.nonneg 1 0
    linarith [benchmarkAssoc_spec.2.2]
  · have h1 := hsa.nonneg 1 1; have h2 := hsa.nonneg 2 1
    linarith [benchmarkAssoc_spec.1]
  · have h0 := hsa.nonneg 0 2; have h2 := hsa.nonneg 2 2
    linarith [benchmarkAssoc_spec.2.1]

/-- Strict positivity of `benchmarkGamma` for all three UEs. -/
theorem benchmarkGamma_pos (i : Fin 3) : 0 < benchmarkGamma i := by
  have hsa : IsSingleAssociation benchmarkAssoc := by
    rw [benchmarkAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos
  rw [benchmarkGamma_def]
  have hr : ∀ j : Fin 3,
      0 < accessRate benchmarkAssoc (zipfProb 4 1) benchmarkSINR table1BandwidthHz (1 / 2) i j :=
    fun j ↦ accessRate_pos (by norm_num) table1BandwidthHz_pos
      (benchmark_accessTrafficLoad_pos j) (benchmarkSINR_pos i j)
  have hsum : 0 < ∑ j : Fin 3,
      accessRate benchmarkAssoc (zipfProb 4 1) benchmarkSINR table1BandwidthHz (1 / 2) i j *
        benchmarkAssoc i j := by
    obtain ⟨j₀, hj₀, _⟩ := hsa.existsUnique_eq_one i
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hr j).le (hsa.nonneg i j))
      ⟨j₀, Finset.mem_univ j₀, ?_⟩
    rw [hj₀, mul_one]
    exact hr j₀
  positivity

/-- Strictly positive SBS backhaul QoS thresholds on the multi-SBS benchmark, set to half the
achievable backhaul rate at $(1 / 2, \mathrm{topNCache}\,2\,4\,2)$ under `zipfProb 4 1`. -/
noncomputable def benchmarkTau (j : Fin 3) : ℝ :=
  if j = 0 then 0
  else (1 / 2) *
    backhaulRate benchmarkAssoc (zipfProb 4 1) benchmarkSNR table1BandwidthHz
      (1 / 2) (topNCache 2 4 2) j

theorem benchmarkTau_def (j : Fin 3) :
    benchmarkTau j =
      if j = 0 then 0
      else (1 / 2) *
        backhaulRate benchmarkAssoc (zipfProb 4 1) benchmarkSNR table1BandwidthHz
          (1 / 2) (topNCache 2 4 2) j :=
  rfl

private lemma benchmark_backhaulLoad_pos {j : Fin 3} (hj : j ≠ 0) :
    0 < backhaulTrafficLoad benchmarkAssoc (zipfProb 4 1) (topNCache 2 4 2) j := by
  have hsa : IsSingleAssociation benchmarkAssoc := by
    rw [benchmarkAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos
  rw [backhaulTrafficLoad_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg
      (sub_nonneg.mpr ((isBinaryCache_topNCache 2 4 2).le_one j m))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (zipfProb_nonneg 1 m) (hsa.nonneg i j)))
    ⟨2, Finset.mem_univ 2, ?_⟩
  have hmiss : 1 - topNCache 2 4 2 j 2 = 1 := by
    simp [topNCache_apply, hj]
  rw [hmiss, one_mul, Fin.sum_univ_three]
  have hp2 : 0 < zipfProb 4 1 2 := zipfProb_pos 1 2
  rcases fin3_cases j with rfl | rfl | rfl
  · contradiction
  · have h1 := hsa.nonneg 1 1; have h2 := hsa.nonneg 2 1
    have ha01 := benchmarkAssoc_spec.1
    nlinarith
  · have h0 := hsa.nonneg 0 2; have h2 := hsa.nonneg 2 2
    have ha12 := benchmarkAssoc_spec.2.1
    nlinarith

/-- Strict positivity of `benchmarkTau` at both small cell base stations $j \ne 0$. -/
theorem benchmarkTau_pos {j : Fin 3} (hj : j ≠ 0) : 0 < benchmarkTau j := by
  rw [benchmarkTau_def, ite_eq_right hj]
  have hr : 0 < backhaulRate benchmarkAssoc (zipfProb 4 1) benchmarkSNR table1BandwidthHz
      (1 / 2) (topNCache 2 4 2) j :=
    backhaulRate_pos (by decide) (by norm_num) table1BandwidthHz_pos
      (benchmark_backhaulLoad_pos hj) (benchmarkSNR_pos hj)
  positivity

/-- **Joint multi-SBS, multi-UE, multi-file 2D Euclidean benchmark theorem**: on the concrete
2D HetNet with $B = 2$ SBSs, $U = 3$ UEs (one served by each SBS and one MBS-fallback UE), $K = 4$
Zipf files, cache capacity $N = 2 < 4$, and Table I physical parameters:
1. `(1 / 2, topNCache 2 4 2)` belongs to `feasibleSet 2`;
2. `IsLiteralAccessQoS` fails for every $\eta \in \mathbb{R}$;
3. every $\alpha \in (0, 1)$, $\delta_e, \delta_d > 0$, and $T \in \mathbb{R}$ (in particular every
   $T > 0$) admits a global scalarized, Pareto-efficient, and Geoffrion properly efficient
   mixed-integer optimum in `feasibleSet 2`; and
4. for every $\delta_e, \delta_d > 0$ and $T \in \mathbb{R}$, Geoffrion proper efficiency on
   `relaxedFeasibleSet 2` holds iff `uStar` minimizes `scalarizedObj` for some
   $\alpha \in (0, 1)$. -/
theorem benchmark_joint_pareto_and_relaxed_completeness :
    ((1 / 2 : ℝ), topNCache 2 4 2) ∈
        feasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
          table1BandwidthHz benchmarkGamma benchmarkTau ∧
      (∀ η : ℝ, ¬ IsLiteralAccessQoS benchmarkAssoc (zipfProb 4 1) benchmarkSINR
          table1BandwidthHz benchmarkGamma η) ∧
      (∀ {α δ_e δ_d : ℝ} (T : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 → 0 < δ_e → 0 < δ_d →
        ∃ uStar ∈ feasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
            table1BandwidthHz benchmarkGamma benchmarkTau,
          IsMinOn
            (scalarizedObj α δ_e δ_d table1CachePowerPerBit T table1FileBits table1BandwidthHz
              benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              (fun _ j ↦ benchmarkPower j) (fun _ ↦ table1MbsPowerWatt))
            (feasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              table1BandwidthHz benchmarkGamma benchmarkTau) uStar ∧
          Multiobjective.IsEfficient
            (feasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              table1BandwidthHz benchmarkGamma benchmarkTau)
            (energyDelayVec table1CachePowerPerBit T table1FileBits table1BandwidthHz
              benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              (fun _ j ↦ benchmarkPower j) (fun _ ↦ table1MbsPowerWatt)) uStar ∧
          Multiobjective.IsGeoffrionProperlyEfficient
            (feasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              table1BandwidthHz benchmarkGamma benchmarkTau)
            (energyDelayVec table1CachePowerPerBit T table1FileBits table1BandwidthHz
              benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              (fun _ j ↦ benchmarkPower j) (fun _ ↦ table1MbsPowerWatt)) uStar) ∧
      (∀ {δ_e δ_d : ℝ} (T : ℝ) {uStar : ℝ × (Fin 3 → Fin 4 → ℝ)},
        0 < δ_e → 0 < δ_d →
        uStar ∈ relaxedFeasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
          table1BandwidthHz benchmarkGamma benchmarkTau →
        (Multiobjective.IsGeoffrionProperlyEfficient
            (relaxedFeasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              table1BandwidthHz benchmarkGamma benchmarkTau)
            (energyDelayVec table1CachePowerPerBit T table1FileBits table1BandwidthHz
              benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
              (fun _ j ↦ benchmarkPower j) (fun _ ↦ table1MbsPowerWatt)) uStar ↔
          ∃ α ∈ Set.Ioo (0 : ℝ) 1,
            IsMinOn
              (scalarizedObj α δ_e δ_d table1CachePowerPerBit T table1FileBits table1BandwidthHz
                benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
                (fun _ j ↦ benchmarkPower j) (fun _ ↦ table1MbsPowerWatt))
              (relaxedFeasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
                table1BandwidthHz benchmarkGamma benchmarkTau) uStar)) := by
  have hsa : IsSingleAssociation benchmarkAssoc := by
    rw [benchmarkAssoc_def]
    exact isSingleAssociation_geomAssoc table1SbsRadius benchmarkBsPos benchmarkUePos
  have hbw : IsBandwidthFraction (1 / 2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hacc : IsAccessQoS benchmarkAssoc (zipfProb 4 1) benchmarkSINR
      table1BandwidthHz benchmarkGamma (1 / 2) := by
    intro i
    rw [benchmarkGamma_def]
    linarith [benchmarkGamma_pos i, benchmarkGamma_def i]
  have hbh : IsBackhaulQoS benchmarkAssoc (zipfProb 4 1) benchmarkSNR
      table1BandwidthHz benchmarkTau (1 / 2) (topNCache 2 4 2) := by
    intro j hj _
    have hτj := benchmarkTau_pos hj
    rw [benchmarkTau_def, ite_eq_right hj] at hτj ⊢
    linarith
  have hmem :
      ((1 / 2 : ℝ), topNCache 2 4 2) ∈
        feasibleSet 2 benchmarkAssoc (zipfProb 4 1) benchmarkSINR benchmarkSNR
          table1BandwidthHz benchmarkGamma benchmarkTau :=
    mem_feasibleSet_iff.mpr
      ⟨isBinaryCache_topNCache 2 4 2, isCapacityFeasible_topNCache 2 4 2, hbw,
        isBandwidthActive_of_pos_qos hbw ⟨0, benchmarkGamma_pos 0⟩
          (fun _ hj ↦ benchmarkTau_pos hj) hacc hbh,
        hacc, hbh⟩
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro η
    exact not_isLiteralAccessQoS_of_singleAssociation (by decide) hsa ⟨0, benchmarkGamma_pos 0⟩
  · intro α δ_e δ_d T hα hδe hδd
    exact exists_paretoOptimal_scalarizedObj (w_ca := table1CachePowerPerBit) (T := T)
      hsa (by decide) table1FileBits_pos table1BandwidthHz_pos (zipfProb_nonneg 1)
      (sum_zipfProb 1) benchmarkSINR_pos (fun _ hj ↦ benchmarkSNR_pos hj)
      (fun _ j ↦ benchmarkPower_pos j) (fun _ _ ↦ table1MbsPowerWatt_pos)
      hα hδe hδd ⟨_, hmem⟩
  · intro δ_e δ_d T uStar hδe hδd huStar
    exact isGeoffrionProperlyEfficient_relaxed_iff_exists_alpha
      (w_ca := table1CachePowerPerBit) (T := T)
      hδe hδd table1FileBits_pos.le table1BandwidthHz_pos hsa.nonneg (zipfProb_pos 1)
      benchmarkSINR_pos (fun _ hj ↦ benchmarkSNR_pos hj)
      (fun _ j ↦ (benchmarkPower_pos j).le) (fun _ _ ↦ table1MbsPowerWatt_pos.le)
      (by decide) ⟨0, 1, one_ne_zero, by linarith [benchmarkAssoc_spec.1]⟩ huStar

end MultiSbsEuclideanBenchmark

end Papers.arxiv_2201_08308
