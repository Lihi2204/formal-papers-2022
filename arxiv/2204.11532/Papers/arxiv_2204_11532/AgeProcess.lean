module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Zhang, Yinfei Xu, "On Discrete Age
   of Information of Infinite Size Status Updating System", arXiv:2204.11532 (v1),
   https://arxiv.org/abs/2204.11532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Irreducible
public import Papers.arxiv_2204_11532.Defs

import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.Kernel.Reachability

/-!
# Sample-Path AoI Dynamics, Irreducibility, and Balance Equivalence

Sample-path Age of Information (AoI) positivity and empirical time-average ergodic theorems,
geometric interarrival tail summation, counting-measure irreducibility of `aoiInfKernel`, and the
exact equivalence between `Kernel.Invariant` and the four-family stationary balance equations
`SatisfiesAoIStationaryEqns` for the infinite-size $Ber/Geo/1/\infty$ status updating system.

## Main declarations

- `Papers.arxiv_2204_11532.one_le_aoiNextSlot`,
  `Papers.arxiv_2204_11532.one_le_aoiTrajectory`,
  `Papers.arxiv_2204_11532.aoiInfTransition_pos_imp_aoi_eq`,
  `Papers.arxiv_2204_11532.sum_aoi_eq_sum_mul_aoiSlotCount`,
  `Papers.arxiv_2204_11532.timeAvgAoI_eq_sum_empiricalFreq`,
  `Papers.arxiv_2204_11532.tendsto_timeAvgAoI_of_uniform_tail`: sample-path AoI positivity,
  level-set empirical decomposition, and convergence of time-average AoI to stationary expectation.
- `Papers.arxiv_2204_11532.hasSum_interarrival_tail`: geometric tail probability
  $\gamma \sum_{k=n}^{\infty} (1 - p)^{k-1} p = \gamma (1 - p)^{n-1}$ that service finishes and
  empties the system.
- `Papers.arxiv_2204_11532.isIrreducible_aoiInfKernel`,
  `Papers.arxiv_2204_11532.exists_isIrreducible_and_not_isIrreducible_aoiInfKernel`:
  counting-measure irreducibility of `aoiInfKernel` for $0 < p < 1$ and $0 < \gamma < 1$, plus
  non-vacuity and boundary reducibility witness.
- `Papers.arxiv_2204_11532.tsum_mul_aoiInfTransition_eq_iff`,
  `Papers.arxiv_2204_11532.invariant_aoiInfKernel_iff`: exact equivalence between global balance /
  kernel invariance and `SatisfiesAoIStationaryEqns`.

## Source correspondence

Labels below refer to `bare_conf.tex` (`arXiv:2204.11532v1`):

- `\label{sec2}` (`\label{E1}`–`\label{E4}`): `Papers.arxiv_2204_11532.one_le_aoiNextSlot`,
  `Papers.arxiv_2204_11532.one_le_aoiTrajectory`,
  `Papers.arxiv_2204_11532.sum_aoi_eq_sum_mul_aoiSlotCount`,
  `Papers.arxiv_2204_11532.timeAvgAoI_eq_sum_empiricalFreq`,
  `Papers.arxiv_2204_11532.tendsto_timeAvgAoI_of_uniform_tail`.
- `\label{sec3}` (`\label{table1}`, display at line 588):
  `Papers.arxiv_2204_11532.aoiInfTransition_pos_imp_aoi_eq`,
  `Papers.arxiv_2204_11532.hasSum_interarrival_tail`,
  `Papers.arxiv_2204_11532.isIrreducible_aoiInfKernel`,
  `Papers.arxiv_2204_11532.tsum_mul_aoiInfTransition_eq_iff`,
  `Papers.arxiv_2204_11532.invariant_aoiInfKernel_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_11532

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology unitInterval

section SamplePathAoI

/-- If the current AoI is at least `1` and any delivered packet has interarrival time at most `a`,
the next slot's AoI remains at least `1`. -/
theorem one_le_aoiNextSlot {a interarrival : ℕ} {arrived : Bool} (ha : 1 ≤ a)
    (hY : arrived = true → interarrival ≤ a) :
    1 ≤ aoiNextSlot a interarrival arrived := by
  cases arrived with
  | false => rw [aoiNextSlot_false]; omega
  | true => rw [aoiNextSlot_true]; have := hY rfl; omega

/-- Along any sample-path `aoiTrajectory a₀ arrivals` starting at `1 ≤ a₀` whose delivered packets
satisfy `Y ≤ a(k)`, the AoI remains at least `1` at every time slot `k`. -/
theorem one_le_aoiTrajectory {a₀ : ℕ} {arrivals : ℕ → Option ℕ} (ha₀ : 1 ≤ a₀)
    (hvalid : ∀ k Y, arrivals k = some Y → Y ≤ aoiTrajectory a₀ arrivals k) :
    ∀ k : ℕ, 1 ≤ aoiTrajectory a₀ arrivals k
  | 0 => ha₀
  | k + 1 => by
    have ih := one_le_aoiTrajectory ha₀ hvalid k
    cases h : arrivals k with
    | none =>
      rw [aoiTrajectory_succ_none a₀ arrivals k h]
      omega
    | some Y =>
      rw [aoiTrajectory_succ_some a₀ arrivals k Y h]
      have hY := hvalid k Y h
      omega

/-- Vanishing of `aoiSlotCount` above `aoiMaxOverHorizon a T`. -/
lemma aoiSlotCount_eq_zero_of_gt {a : ℕ → ℕ} {T i : ℕ} (hi : aoiMaxOverHorizon a T < i) :
    aoiSlotCount a T i = 0 := by
  rw [aoiSlotCount_def, card_eq_zero, filter_eq_empty_iff]
  intro k hk hki
  have hle : a k ≤ aoiMaxOverHorizon a T := by
    rw [aoiMaxOverHorizon_def]
    exact Finset.le_sup hk
  omega

/-- Vanishing of `aoiEmpiricalFreq` above `aoiMaxOverHorizon a T`. -/
lemma aoiEmpiricalFreq_eq_zero_of_gt {a : ℕ → ℕ} {T i : ℕ} (hi : aoiMaxOverHorizon a T < i) :
    aoiEmpiricalFreq a T i = 0 := by
  rw [aoiEmpiricalFreq_def, aoiSlotCount_eq_zero_of_gt hi, Nat.cast_zero, zero_div]

/-- Exact combinatorial grouping of the cumulative AoI sum over `1 ≤ k ≤ T` by level sets
`{1 ≤ k ≤ T : a k = i}` up to `M_T = max_{1 ≤ k ≤ T} a k`. -/
theorem sum_aoi_eq_sum_mul_aoiSlotCount (a : ℕ → ℕ) (T : ℕ)
    (ha : ∀ k ∈ Finset.Icc 1 T, 1 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 T, a k) =
      ∑ i ∈ Finset.Icc 1 (aoiMaxOverHorizon a T), i * aoiSlotCount a T i := by
  have hmaps : ∀ k ∈ Finset.Icc 1 T, a k ∈ Finset.Icc 1 (aoiMaxOverHorizon a T) := by
    intro k hk
    rw [aoiMaxOverHorizon_def]
    exact Finset.mem_Icc.mpr ⟨ha k hk, Finset.le_sup hk⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ k ∈ (Finset.Icc 1 T).filter (fun k ↦ a k = i), a k =
      ∑ _k ∈ (Finset.Icc 1 T).filter (fun k ↦ a k = i), i :=
    Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2
  rw [hconst, Finset.sum_const, smul_eq_mul, aoiSlotCount_def, mul_comm]

/-- Empirical frequency representation of the finite-horizon time-average AoI over `1 ≤ k ≤ T`. -/
theorem timeAvgAoI_eq_sum_empiricalFreq (a : ℕ → ℕ) (T : ℕ)
    (ha : ∀ k ∈ Finset.Icc 1 T, 1 ≤ a k) :
    (∑ k ∈ Finset.Icc 1 T, (a k : ℝ)) / T =
      ∑ i ∈ Finset.Icc 1 (aoiMaxOverHorizon a T), (i : ℝ) * aoiEmpiricalFreq a T i := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (sum_aoi_eq_sum_mul_aoiSlotCount a T ha)
  push_cast at hnat
  rw [hnat, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aoiEmpiricalFreq_def]
  ring

private lemma sum_empiricalFreq_tail_eq_tsum (a : ℕ → ℕ) (T N : ℕ) :
    (∑ i ∈ Finset.Icc 1 (aoiMaxOverHorizon a T), (i : ℝ) * aoiEmpiricalFreq a T i) =
      (∑ i ∈ Finset.range (N + 1), (i : ℝ) * aoiEmpiricalFreq a T i) +
        ∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0 := by
  set M := max N (aoiMaxOverHorizon a T)
  have hsub1 : Finset.Icc 1 (aoiMaxOverHorizon a T) ⊆ Finset.Icc 1 M :=
    Finset.Icc_subset_Icc_right (le_max_right N _)
  have hsum1 : (∑ i ∈ Finset.Icc 1 (aoiMaxOverHorizon a T), (i : ℝ) * aoiEmpiricalFreq a T i) =
      ∑ i ∈ Finset.Icc 1 M, (i : ℝ) * aoiEmpiricalFreq a T i := by
    refine Finset.sum_subset hsub1 fun i hi_mem hi ↦ ?_
    rw [Finset.mem_Icc, not_and, not_le] at hi
    exact mul_eq_zero_of_right _ (aoiEmpiricalFreq_eq_zero_of_gt (hi (Finset.mem_Icc.mp hi_mem).1))
  have hsplit : (∑ i ∈ Finset.Icc 1 M, (i : ℝ) * aoiEmpiricalFreq a T i) =
      (∑ i ∈ Finset.range (N + 1), (i : ℝ) * aoiEmpiricalFreq a T i) +
        ∑ i ∈ Finset.Ioc N M, (i : ℝ) * aoiEmpiricalFreq a T i := by
    have hdisj : Disjoint (Finset.range (N + 1)) (Finset.Ioc N M) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_range] at hi1
      rw [Finset.mem_Ioc] at hi2
      omega
    have hunion : Finset.range (N + 1) ∪ Finset.Ioc N M = insert 0 (Finset.Icc 1 M) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc, Finset.mem_insert,
        Finset.mem_Icc]
      have hNM : N ≤ M := le_max_left N _
      omega
    have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
    have hsum_ins : (∑ i ∈ insert 0 (Finset.Icc 1 M), (i : ℝ) * aoiEmpiricalFreq a T i) =
        ∑ i ∈ Finset.Icc 1 M, (i : ℝ) * aoiEmpiricalFreq a T i := by
      rw [Finset.sum_insert h0_not_mem]
      simp
    rw [← hsum_ins, ← hunion, Finset.sum_union hdisj]
  have htsum : (∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0) =
      ∑ i ∈ Finset.Ioc N M, (i : ℝ) * aoiEmpiricalFreq a T i := by
    have h1 : (∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0) =
        ∑ i ∈ Finset.Ioc N M, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0 := by
      refine tsum_eq_sum fun i hi ↦ ?_
      rw [Finset.mem_Ioc, not_and, not_le] at hi
      split_ifs with hNi
      · exact mul_eq_zero_of_right _ (aoiEmpiricalFreq_eq_zero_of_gt
          (lt_of_le_of_lt (le_max_right N _) (hi hNi)))
      · rfl
    rw [h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Ioc.mp hi, ↓reduceIte]
  rw [hsum1, hsplit, htsum]

/-- Convergence of the time-average AoI to the stationary expectation `∑' i, i * π i` whenever
empirical slot frequencies converge pointwise to `π` and the empirical tails vanish uniformly. -/
theorem tendsto_timeAvgAoI_of_uniform_tail (a : ℕ → ℕ) (π : ℕ → ℝ)
    (ha : ∀ k, 1 ≤ a k)
    (hπ_sum : Summable (fun i : ℕ ↦ (i : ℝ) * π i))
    (hfreq : ∀ i : ℕ, Tendsto (fun T : ℕ ↦ aoiEmpiricalFreq a T i) atTop (nhds (π i)))
    (htail : ∀ ε > 0, ∃ N : ℕ, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      |∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0| < ε) :
    Tendsto (fun T : ℕ ↦ (∑ k ∈ Finset.Icc 1 T, (a k : ℝ)) / T) atTop
      (nhds (∑' i : ℕ, (i : ℝ) * π i)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, T₀, hT₀⟩ := htail (ε / 3) (by linarith)
  have hcompl : ∀ N : ℕ,
      (∑' i : ℕ, if N < i then (i : ℝ) * π i else 0) =
        (∑' i : ℕ, (i : ℝ) * π i) - ∑ i ∈ Finset.range (N + 1), (i : ℝ) * π i := by
    intro N
    have hsplit := hπ_sum.sum_add_tsum_compl (s := Finset.range (N + 1))
    have hsub : (∑' x : ↥((Finset.range (N + 1) : Finset ℕ) : Set ℕ)ᶜ, ((x : ℕ) : ℝ) * π x) =
        ∑' i : ℕ, if N < i then (i : ℝ) * π i else 0 := by
      rw [tsum_subtype (α := ℝ) ((Finset.range (N + 1) : Finset ℕ) : Set ℕ)ᶜ
        (fun i : ℕ ↦ (i : ℝ) * π i)]
      refine tsum_congr fun i ↦ ?_
      simp [Set.indicator_apply]
    linarith
  have htend_part := hπ_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend_part
  obtain ⟨N₂, hN₂⟩ := htend_part (ε / 3) (by linarith)
  set N := max N₁ N₂
  have htail_N : ∀ T ≥ T₀,
      |∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0| < ε / 3 := by
    intro T hT
    have hnonneg : ∀ i : ℕ, 0 ≤ (i : ℝ) * aoiEmpiricalFreq a T i := by
      intro i; rw [aoiEmpiricalFreq_def]; positivity
    have hle : (∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0) ≤
        ∑' i : ℕ, if N₁ < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0 := by
      have hsumm1 :
          Summable (fun i : ℕ ↦ if N₁ < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0) := by
        refine summable_of_ne_finset_zero (s := Finset.Icc 1 (aoiMaxOverHorizon a T)) fun i hi ↦ ?_
        rw [Finset.mem_Icc, not_and, not_le] at hi
        split_ifs with hlt
        · rcases eq_or_ne i 0 with rfl | hi0
          · simp
          · exact mul_eq_zero_of_right _ (aoiEmpiricalFreq_eq_zero_of_gt (hi (by omega)))
        · rfl
      have hsummN : Summable (fun i : ℕ ↦ if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0) :=
        hsumm1.of_nonneg_of_le (fun i ↦ by split_ifs <;> [exact hnonneg i; exact le_rfl])
          (fun i ↦ by
            split_ifs with h1 h2
            · exact le_rfl
            · omega
            · exact hnonneg i
            · exact le_rfl)
      refine hsummN.tsum_le_tsum (fun i ↦ ?_) hsumm1
      split_ifs with h1 h2
      · exact le_rfl
      · omega
      · exact hnonneg i
      · exact le_rfl
    have h0le : 0 ≤ ∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0 :=
      tsum_nonneg fun i ↦ by split_ifs <;> [exact hnonneg i; exact le_rfl]
    rw [abs_of_nonneg h0le]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) (hT₀ T hT))
  have hpi_tail : |∑' i : ℕ, if N < i then (i : ℝ) * π i else 0| < ε / 3 := by
    rw [hcompl N, abs_sub_comm]
    exact hN₂ (N + 1) (by omega)
  have hfin_tend : Tendsto
      (fun T : ℕ ↦ ∑ i ∈ Finset.range (N + 1), (i : ℝ) * aoiEmpiricalFreq a T i)
      atTop (nhds (∑ i ∈ Finset.range (N + 1), (i : ℝ) * π i)) :=
    tendsto_finsetSum (Finset.range (N + 1)) fun i _ ↦ (hfreq i).const_mul (i : ℝ)
  rw [Metric.tendsto_atTop] at hfin_tend
  obtain ⟨T₁, hT₁⟩ := hfin_tend (ε / 3) (by linarith)
  refine ⟨max 1 (max T₀ T₁), fun T hT ↦ ?_⟩
  have hT_ge0 : T₀ ≤ T := by omega
  have hT_ge1 : T₁ ≤ T := by omega
  rw [timeAvgAoI_eq_sum_empiricalFreq a T (fun k _ ↦ ha k),
    sum_empiricalFreq_tail_eq_tsum a T N]
  have hpi_eq : (∑' i : ℕ, (i : ℝ) * π i) =
      (∑ i ∈ Finset.range (N + 1), (i : ℝ) * π i) +
        ∑' i : ℕ, if N < i then (i : ℝ) * π i else 0 := by
    linarith [hcompl N]
  rw [hpi_eq, Real.dist_eq]
  set S_T := ∑ i ∈ Finset.range (N + 1), (i : ℝ) * aoiEmpiricalFreq a T i
  set R_T := ∑' i : ℕ, if N < i then (i : ℝ) * aoiEmpiricalFreq a T i else 0
  set S_pi := ∑ i ∈ Finset.range (N + 1), (i : ℝ) * π i
  set R_pi := ∑' i : ℕ, if N < i then (i : ℝ) * π i else 0
  have h1 : |S_T - S_pi| < ε / 3 := by simpa [Real.dist_eq] using hT₁ T hT_ge1
  have h2 : |R_T| < ε / 3 := htail_N T hT_ge0
  have h3 : |R_pi| < ε / 3 := hpi_tail
  have htri : |(S_T + R_T) - (S_pi + R_pi)| ≤ |S_T - S_pi| + |R_T| + |R_pi| := by
    calc |(S_T + R_T) - (S_pi + R_pi)|
        = |(S_T - S_pi) + (R_T - R_pi)| := by ring_nf
      _ ≤ |S_T - S_pi| + |R_T - R_pi| := abs_add_le _ _
      _ ≤ |S_T - S_pi| + (|R_T| + |R_pi|) := add_le_add le_rfl (abs_sub R_T R_pi)
      _ = |S_T - S_pi| + |R_T| + |R_pi| := (add_assoc _ _ _).symm
  linarith

end SamplePathAoI

section IrreducibilityAndBalance

/-- Connection to the sample-path AoI update: every positive-probability transition `(x → y)`
either increments AoI by `1` (no packet delivered) or drops AoI to `aoiNextSlot x.aoi Y true` for
the interarrival time `1 ≤ Y ≤ x.aoi` of the newly delivered packet. -/
theorem aoiInfTransition_pos_imp_aoi_eq {p γ : ℝ} {x y : AoIState}
    (hpos : 0 < aoiInfTransition p γ x y) :
    y.aoi = aoiNextSlot x.aoi 0 false ∨
      ∃ Y : ℕ, 1 ≤ Y ∧ Y ≤ x.aoi ∧ y.aoi = aoiNextSlot x.aoi Y true := by
  rw [aoiInfTransition_def] at hpos
  split_ifs at hpos with hx0 h1 h2 h3 h4 h5 h6
  · exact Or.inl h1.1
  · exact Or.inl h2.1
  · refine Or.inr ⟨x.aoi, x.one_le_aoi, le_rfl, ?_⟩
    rw [aoiNextSlot_true, h3.1]
    omega
  · exact absurd hpos (lt_irrefl 0)
  · exact Or.inl h4.1
  · refine Or.inr ⟨x.aoi - x.serviceAge, ?_, Nat.sub_le _ _, ?_⟩
    · have := x.serviceAge_lt_aoi; omega
    · have := x.serviceAge_lt_aoi; rw [aoiNextSlot_true, h5.1]; omega
  · refine Or.inr ⟨x.aoi - x.serviceAge, ?_, Nat.sub_le _ _, ?_⟩
    · have := x.serviceAge_lt_aoi; omega
    · have := x.serviceAge_lt_aoi; rw [aoiNextSlot_true, h6.1]; omega
  · exact absurd hpos (lt_irrefl 0)

/-- Geometric interarrival tail identity: for `0 < p < 1` and `n ≥ 1`, summing the probability
`γ * (1 - p)^(k - 1) * p` over all interarrival times `k = n + j ≥ n` yields `γ * (1 - p)^(n - 1)`.
-/
theorem hasSum_interarrival_tail {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (γ : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun j : ℕ ↦ γ * ((1 - p) ^ (n + j - 1) * p)) (γ * (1 - p) ^ (n - 1)) := by
  have hgeom : HasSum (fun j : ℕ ↦ (1 - p) ^ j) (1 / p) := by
    simpa [one_div, sub_sub_cancel] using
      hasSum_geometric_of_lt_one (sub_nonneg.mpr hp1.le) (sub_lt_self 1 hp0)
  have h := hgeom.mul_left (γ * p * (1 - p) ^ (n - 1))
  have hfn : (fun j : ℕ ↦ γ * p * (1 - p) ^ (n - 1) * (1 - p) ^ j) =
      fun j : ℕ ↦ γ * ((1 - p) ^ (n + j - 1) * p) := by
    ext j
    have hexp : n + j - 1 = (n - 1) + j := by omega
    rw [hexp, pow_add]
    ring
  have hval : γ * p * (1 - p) ^ (n - 1) * (1 / p) = γ * (1 - p) ^ (n - 1) := by
    field_simp [hp0.ne']
  rwa [hfn, hval] at h

private lemma reaches_aoiInf_empty_to_base {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hq0 : 0 < (γ : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    (aoiInfKernel p γ).Reaches ⟨n, 0, hn⟩ ⟨1, 0, by omega⟩ := by
  refine Kernel.reaches_of_pos ?_
  rw [aoiInfKernel_apply_singleton, ENNReal.ofReal_pos, aoiInfTransition_empty_arrive_serve]
  exact mul_pos hp0 hq0

private lemma reaches_aoiInf_to_base {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (x : AoIState) :
    (aoiInfKernel p γ).Reaches x ⟨1, 0, by omega⟩ := by
  rcases x with ⟨n, m, hmn⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact reaches_aoiInf_empty_to_base hp0 hq0 n hmn
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    refine Kernel.Reaches.trans (Kernel.reaches_of_pos ?_)
      (reaches_aoiInf_empty_to_base hp0 hq0 (m + 1) (by omega))
    rw [aoiInfKernel_apply_singleton, ENNReal.ofReal_pos,
      aoiInfTransition_busy_serve_empty p γ hm1 hmn]
    exact mul_pos hq0 (pow_pos (sub_pos.mpr hp1) m)

private lemma reaches_aoiInf_base_to_empty {p γ : unitInterval} (hp1 : (p : ℝ) < 1) :
    ∀ k : ℕ, (aoiInfKernel p γ).Reaches ⟨1, 0, by omega⟩ ⟨k + 1, 0, by omega⟩
  | 0 => Kernel.Reaches.refl _
  | k + 1 => by
    refine (reaches_aoiInf_base_to_empty hp1 k).trans (Kernel.reaches_of_pos ?_)
    rw [aoiInfKernel_apply_singleton, ENNReal.ofReal_pos, aoiInfTransition_empty_idle]
    exact sub_pos.mpr hp1

private lemma reaches_aoiInf_empty_to_busy {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hq1 : (γ : ℝ) < 1) :
    ∀ m k : ℕ, (aoiInfKernel p γ).Reaches ⟨k + 1, 0, by omega⟩ ⟨k + m + 1, m, by omega⟩
  | 0, k => Kernel.Reaches.refl _
  | 1, k => by
    refine Kernel.reaches_of_pos ?_
    rw [aoiInfKernel_apply_singleton, ENNReal.ofReal_pos]
    simpa using mul_pos hp0 (sub_pos.mpr hq1)
  | m + 2, k => by
    refine (reaches_aoiInf_empty_to_busy hp0 hq1 (m + 1) k).trans (Kernel.reaches_of_pos ?_)
    rw [aoiInfKernel_apply_singleton, ENNReal.ofReal_pos]
    have h1 := aoiInfTransition_busy_stay (p : ℝ) (γ : ℝ) (n := k + (m + 1) + 1) (m := m + 1)
      (by omega) (by omega)
    have heq : (⟨k + (m + 1) + 1 + 1, m + 1 + 1, by omega⟩ : AoIState) =
        ⟨k + (m + 2) + 1, m + 2, by omega⟩ := AoIState.ext (by dsimp only; omega) rfl
    rw [heq] at h1
    rw [h1]
    exact sub_pos.mpr hq1

/-- Counting-measure irreducibility of `aoiInfKernel` whenever `0 < p < 1` and `0 < γ < 1`. -/
theorem isIrreducible_aoiInfKernel {p γ : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (γ : ℝ)) (hq1 : (γ : ℝ) < 1) :
    Kernel.IsIrreducible Measure.count (aoiInfKernel p γ) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  have h1 := reaches_aoiInf_to_base hp0 hp1 hq0 x
  rcases y with ⟨n, m, hmn⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show m + 1 ≤ n by omega)
  have h2 := (reaches_aoiInf_base_to_empty hp1 k).trans
    (reaches_aoiInf_empty_to_busy hp0 hq1 m k)
  have hy : (⟨k + m + 1, m, by omega⟩ : AoIState) = ⟨n, m, hmn⟩ :=
    AoIState.ext (by dsimp only; omega) rfl
  rw [hy] at h2
  exact h1.trans h2

private lemma pow_aoiInfKernel_zero_apply_of_serviceAge_ne_zero (γ : unitInterval) :
    ∀ (k : ℕ) (x y : AoIState), x.serviceAge = 0 → y.serviceAge ≠ 0 →
      (aoiInfKernel 0 γ ^ k) x {y} = 0
  | 0, x, y, hx, hy => by
    rw [show (aoiInfKernel 0 γ ^ 0 : Kernel AoIState AoIState) = Kernel.id from rfl,
      Kernel.id_apply, Measure.dirac_apply' x (measurableSet_singleton y)]
    have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
    simp [hxy]
  | k + 1, x, y, hx, hy => by
    rw [Nat.add_comm k 1, Kernel.pow_add_apply_singleton, pow_one, tsum_eq_zero_iff]
    intro z
    by_cases hz : z.serviceAge = 0
    · rw [pow_aoiInfKernel_zero_apply_of_serviceAge_ne_zero γ k z y hz hy, mul_zero]
    · have hzero : aoiInfTransition ((0 : unitInterval) : ℝ) γ x z = 0 := by
        rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, aoiInfTransition_def]
        simp only [hx, ↓reduceIte]
        split_ifs with h1 h2 h3
        · exact absurd h1.2 hz
        · simp
        · exact absurd h3.2 hz
        · rfl
      rw [aoiInfKernel_apply_singleton, hzero, ENNReal.ofReal_zero, zero_mul]

/-- Non-vacuity witness showing both an irreducible parameter pair and a reducible boundary pair
for `aoiInfKernel`. -/
theorem exists_isIrreducible_and_not_isIrreducible_aoiInfKernel :
    (∃ p γ : unitInterval, Kernel.IsIrreducible Measure.count (aoiInfKernel p γ)) ∧
      ∃ p γ : unitInterval, ¬ Kernel.IsIrreducible Measure.count (aoiInfKernel p γ) := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have h0 : 0 < (half : ℝ) := by change (0 : ℝ) < 1 / 2; norm_num
  have h1 : (half : ℝ) < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  refine ⟨⟨half, half, isIrreducible_aoiInfKernel h0 h1 h0 h1⟩, ⟨0, half, fun hirr ↦ ?_⟩⟩
  let s1 : AoIState := ⟨1, 0, by omega⟩
  let s2 : AoIState := ⟨2, 1, by omega⟩
  obtain ⟨n, hn⟩ := (Kernel.reaches_def s1 s2).mp
    (Kernel.isIrreducible_count_iff_forall_reaches.mp hirr s1 s2)
  have hzero := pow_aoiInfKernel_zero_apply_of_serviceAge_ne_zero half n s1 s2 rfl (by decide)
  rw [hzero] at hn
  exact lt_irrefl 0 hn

private lemma summable_mul_aoiInfTransition {p γ : ℝ} {π : AoIState → ℝ} (hπ : Summable π)
    (y : AoIState) :
    Summable (fun x : AoIState ↦ π x * aoiInfTransition p γ x y) := by
  let A : ℝ := |1 - p| + |p * (1 - γ)| + |p * γ| + |1 - γ|
  let B : ℝ := |p * γ| * (1 + |1 - p|) ^ y.aoi + |γ| * (1 + |1 - p|) ^ y.aoi
  let C : ℝ := A + B
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine Summable.of_norm_bounded (g := fun x ↦ C * ‖π x‖) (hπ.norm.mul_left C) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [aoiInfTransition_def]
  split_ifs with hx0 h1 h2 h3 h4 h5 h6
  · have h1p : |1 - p| ≤ A := by
      dsimp only [A]; linarith [show 0 ≤ |p * (1 - γ)| + |p * γ| + |1 - γ| by positivity]
    exact h1p.trans (le_add_of_nonneg_right hB0)
  · have hpq : |p * (1 - γ)| ≤ A := by
      dsimp only [A]; linarith [show 0 ≤ |1 - p| + |p * γ| + |1 - γ| by positivity]
    exact hpq.trans (le_add_of_nonneg_right hB0)
  · have hpq : |p * γ| ≤ A := by
      dsimp only [A]; linarith [show 0 ≤ |1 - p| + |p * (1 - γ)| + |1 - γ| by positivity]
    exact hpq.trans (le_add_of_nonneg_right hB0)
  · simp only [abs_zero]; positivity
  · have h1q : |1 - γ| ≤ A := by
      dsimp only [A]; linarith [show 0 ≤ |1 - p| + |p * (1 - γ)| + |p * γ| by positivity]
    exact h1q.trans (le_add_of_nonneg_right hB0)
  · rw [abs_mul, abs_pow]
    have hle1 : |1 - p| ^ (x.serviceAge - y.serviceAge) ≤ (1 + |1 - p|) ^ y.aoi :=
      (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega))
    have hle2 : |p * γ| * |1 - p| ^ (x.serviceAge - y.serviceAge) ≤
        |p * γ| * (1 + |1 - p|) ^ y.aoi := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
    have hleB : |p * γ| * (1 + |1 - p|) ^ y.aoi ≤ B :=
      le_add_of_nonneg_right (by positivity)
    exact (hle2.trans hleB).trans (le_add_of_nonneg_left hA0)
  · rw [abs_mul, abs_pow]
    have hle1 : |1 - p| ^ x.serviceAge ≤ (1 + |1 - p|) ^ y.aoi :=
      (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega))
    have hle2 : |γ| * |1 - p| ^ x.serviceAge ≤ |γ| * (1 + |1 - p|) ^ y.aoi :=
      mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
    have hleB : |γ| * (1 + |1 - p|) ^ y.aoi ≤ B :=
      le_add_of_nonneg_left (by positivity)
    exact (hle2.trans hleB).trans (le_add_of_nonneg_left hA0)
  · simp only [abs_zero]; positivity

private def tailCol (n : ℕ) (hn : 1 ≤ n) (k : ℕ) : AoIState :=
  ⟨k + n, n - 1, by omega⟩

private lemma tailCol_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (tailCol n hn) := by
  intro k1 k2 h
  have haoi := congrArg AoIState.aoi h
  dsimp only [tailCol] at haoi
  omega

private lemma tailCol_ne_of_aoi_lt {n : ℕ} (hn : 1 ≤ n) {x₀ : AoIState} (hx₀ : x₀.aoi < n)
    (k : ℕ) : tailCol n hn k ≠ x₀ := by
  intro h
  have haoi := congrArg AoIState.aoi h
  dsimp only [tailCol] at haoi
  omega

private lemma tsum_aoiState_of_support_option {f : AoIState → ℝ} (hf : Summable f)
    (x₀ : AoIState) (g : ℕ → AoIState) (hg_inj : Function.Injective g)
    (hdisj : ∀ k : ℕ, g k ≠ x₀)
    (hsupp : ∀ x : AoIState, x ≠ x₀ → (∀ k : ℕ, x ≠ g k) → f x = 0) :
    (∑' x : AoIState, f x) = f x₀ + ∑' k : ℕ, f (g k) := by
  have h1 : (∑' x : AoIState, f x) = f x₀ + ∑' x : AoIState, if x = x₀ then 0 else f x :=
    hf.tsum_eq_add_tsum_ite x₀
  have h2 : (∑' k : ℕ, f (g k)) = ∑' x : AoIState, if x = x₀ then 0 else f x := by
    have hfg : (fun k : ℕ ↦ f (g k)) = fun k : ℕ ↦ if g k = x₀ then 0 else f (g k) := by
      ext k; simp [hdisj k]
    rw [hfg]
    refine hg_inj.tsum_eq (f := fun x : AoIState ↦ if x = x₀ then 0 else f x) fun x hx ↦ ?_
    rw [Function.mem_support, ne_eq, ite_eq_left_iff] at hx
    push Not at hx
    by_contra hnot
    exact hx.2 (hsupp x hx.1 fun k hk ↦ hnot ⟨k, hk.symm⟩)
  rw [h1, h2]

private lemma tsum_mul_aoiInfTransition_busy_ge2 (p γ : ℝ) {π : AoIState → ℝ} (hπ : Summable π)
    {n m : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    (∑' x : AoIState, π x * aoiInfTransition p γ x ⟨n, m, hmn⟩) =
      π ⟨n - 1, m - 1, by omega⟩ * (1 - γ) +
        ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * p * γ * (1 - p) ^ (n - m - 1) := by
  let x₀ : AoIState := ⟨n - 1, m - 1, by omega⟩
  let g := tailCol n (by omega)
  have hsupp : ∀ x : AoIState, x ≠ x₀ → (∀ k : ℕ, x ≠ g k) →
      π x * aoiInfTransition p γ x ⟨n, m, hmn⟩ = 0 := by
    rintro ⟨xa, xm, hxm⟩ hx0 hgk
    suffices aoiInfTransition p γ ⟨xa, xm, hxm⟩ ⟨n, m, hmn⟩ = 0 by simp [this]
    rw [aoiInfTransition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · have h1 : ¬ (n = xa + 1 ∧ m = 0) := by omega
      have h2 : ¬ (n = xa + 1 ∧ m = 1) := by omega
      have h3 : ¬ (n = 1 ∧ m = 0) := by omega
      simp [h1, h2, h3]
    · have h1 : ¬ (n = xa + 1 ∧ m = xm + 1) := fun h ↦
        hx0 (AoIState.ext (show xa = n - 1 by omega) (show xm = m - 1 by omega))
      have h2 : ¬ (n = xm + 1 ∧ 1 ≤ m ∧ m ≤ xm) := by
        rintro ⟨hna, _, _⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show n ≤ xa by omega)
        exact hgk k (AoIState.ext (show xa = k + n by omega) (show xm = n - 1 by omega))
      have h3 : ¬ (n = xm + 1 ∧ m = 0) := by omega
      simp [hxm0, h1, h2, h3]
  rw [tsum_aoiState_of_support_option (summable_mul_aoiInfTransition hπ _) x₀ g
    (tailCol_injective n (by omega)) (tailCol_ne_of_aoi_lt (by omega) (by dsimp only [x₀]; omega))
    hsupp]
  have hx0_val : aoiInfTransition p γ x₀ ⟨n, m, hmn⟩ = 1 - γ := by
    have h := aoiInfTransition_busy_stay p γ (n := n - 1) (m := m - 1) (by omega) (by omega)
    have hy_eq : (⟨n - 1 + 1, m - 1 + 1, by omega⟩ : AoIState) = ⟨n, m, hmn⟩ :=
      AoIState.ext (by dsimp only; omega) (by dsimp only; omega)
    simpa [x₀, hy_eq] using h
  rw [hx0_val]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have h := aoiInfTransition_busy_serve_busy p γ (n := k + n) (m := n - 1) (k := m)
    (by omega) (by omega) (by omega)
  have hy_eq : (⟨n - 1 + 1, m, by omega⟩ : AoIState) = ⟨n, m, hmn⟩ :=
    AoIState.ext (by dsimp only; omega) rfl
  rw [hy_eq] at h
  dsimp only [g, tailCol]
  rw [h, show (n - 1) - m = n - m - 1 by omega]
  ring

private lemma tsum_mul_aoiInfTransition_busy_one (p γ : ℝ) {π : AoIState → ℝ} (hπ : Summable π)
    {n : ℕ} (hn : 2 ≤ n) :
    (∑' x : AoIState, π x * aoiInfTransition p γ x ⟨n, 1, by omega⟩) =
      π ⟨n - 1, 0, by omega⟩ * p * (1 - γ) +
        ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * p * γ * (1 - p) ^ (n - 2) := by
  let x₀ : AoIState := ⟨n - 1, 0, by omega⟩
  let g := tailCol n (by omega)
  have hsupp : ∀ x : AoIState, x ≠ x₀ → (∀ k : ℕ, x ≠ g k) →
      π x * aoiInfTransition p γ x ⟨n, 1, by omega⟩ = 0 := by
    rintro ⟨xa, xm, hxm⟩ hx0 hgk
    suffices aoiInfTransition p γ ⟨xa, xm, hxm⟩ ⟨n, 1, by omega⟩ = 0 by simp [this]
    rw [aoiInfTransition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · have h1 : n ≠ xa + 1 := fun h ↦ hx0 (AoIState.ext (show xa = n - 1 by omega) rfl)
      simp [h1]
    · have h2 : ¬ (n = xm + 1 ∧ 1 ≤ xm) := by
        rintro ⟨hna, _⟩
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show n ≤ xa by omega)
        exact hgk k (AoIState.ext (show xa = k + n by omega) (show xm = n - 1 by omega))
      simp [hxm0, h2]
  rw [tsum_aoiState_of_support_option (summable_mul_aoiInfTransition hπ _) x₀ g
    (tailCol_injective n (by omega)) (tailCol_ne_of_aoi_lt (by omega) (by dsimp only [x₀]; omega))
    hsupp]
  have hx0_val : aoiInfTransition p γ x₀ ⟨n, 1, by omega⟩ = p * (1 - γ) := by
    have h := aoiInfTransition_empty_arrive_stay p γ (n - 1) (by omega)
    have hy_eq : (⟨n - 1 + 1, 1, by omega⟩ : AoIState) = ⟨n, 1, by omega⟩ :=
      AoIState.ext (by dsimp only; omega) rfl
    simpa [x₀, hy_eq] using h
  rw [hx0_val, mul_assoc]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have h := aoiInfTransition_busy_serve_busy p γ (n := k + n) (m := n - 1) (k := 1)
    le_rfl (by omega) (by omega)
  have hy_eq : (⟨n - 1 + 1, 1, by omega⟩ : AoIState) = ⟨n, 1, by omega⟩ :=
    AoIState.ext (by dsimp only; omega) rfl
  rw [hy_eq] at h
  dsimp only [g, tailCol]
  rw [h, show (n - 1) - 1 = n - 2 by omega]
  ring

private lemma tsum_mul_aoiInfTransition_empty_ge2 (p γ : ℝ) {π : AoIState → ℝ} (hπ : Summable π)
    {n : ℕ} (hn : 2 ≤ n) :
    (∑' x : AoIState, π x * aoiInfTransition p γ x ⟨n, 0, by omega⟩) =
      π ⟨n - 1, 0, by omega⟩ * (1 - p) +
        ∑' k : ℕ, π ⟨k + n, n - 1, by omega⟩ * γ * (1 - p) ^ (n - 1) := by
  let x₀ : AoIState := ⟨n - 1, 0, by omega⟩
  let g := tailCol n (by omega)
  have hsupp : ∀ x : AoIState, x ≠ x₀ → (∀ k : ℕ, x ≠ g k) →
      π x * aoiInfTransition p γ x ⟨n, 0, by omega⟩ = 0 := by
    rintro ⟨xa, xm, hxm⟩ hx0 hgk
    suffices aoiInfTransition p γ ⟨xa, xm, hxm⟩ ⟨n, 0, by omega⟩ = 0 by simp [this]
    rw [aoiInfTransition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · have h1 : n ≠ xa + 1 := fun h ↦ hx0 (AoIState.ext (show xa = n - 1 by omega) rfl)
      have h3 : n ≠ 1 := by omega
      simp [h1, h3]
    · have h3 : n ≠ xm + 1 := fun hna ↦ by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show n ≤ xa by omega)
        exact hgk k (AoIState.ext (show xa = k + n by omega) (show xm = n - 1 by omega))
      simp [hxm0, h3]
  rw [tsum_aoiState_of_support_option (summable_mul_aoiInfTransition hπ _) x₀ g
    (tailCol_injective n (by omega)) (tailCol_ne_of_aoi_lt (by omega) (by dsimp only [x₀]; omega))
    hsupp]
  have hx0_val : aoiInfTransition p γ x₀ ⟨n, 0, by omega⟩ = 1 - p := by
    have h := aoiInfTransition_empty_idle p γ (n - 1) (by omega)
    have hy_eq : (⟨n - 1 + 1, 0, by omega⟩ : AoIState) = ⟨n, 0, by omega⟩ :=
      AoIState.ext (by dsimp only; omega) rfl
    simpa [x₀, hy_eq] using h
  rw [hx0_val]
  congr 1
  refine tsum_congr fun k ↦ ?_
  have h := aoiInfTransition_busy_serve_empty p γ (n := k + n) (m := n - 1) (by omega) (by omega)
  have hy_eq : (⟨n - 1 + 1, 0, by omega⟩ : AoIState) = ⟨n, 0, by omega⟩ :=
    AoIState.ext (by dsimp only; omega) rfl
  rw [hy_eq] at h
  dsimp only [g, tailCol]
  rw [h]
  ring

private lemma tsum_mul_aoiInfTransition_empty_one (p γ : ℝ) (π : AoIState → ℝ) :
    (∑' x : AoIState, π x * aoiInfTransition p γ x ⟨1, 0, by omega⟩) =
      ∑' k : ℕ, π ⟨k + 1, 0, by omega⟩ * p * γ := by
  let g : ℕ → AoIState := fun k ↦ ⟨k + 1, 0, by omega⟩
  have hg_inj : Function.Injective g := fun k1 k2 h ↦ by
    have haoi := congrArg AoIState.aoi h
    dsimp only [g] at haoi
    omega
  have hsupp : ∀ x : AoIState, (∀ k : ℕ, x ≠ g k) →
      π x * aoiInfTransition p γ x ⟨1, 0, by omega⟩ = 0 := by
    rintro ⟨xa, xm, hxm⟩ hgk
    suffices aoiInfTransition p γ ⟨xa, xm, hxm⟩ ⟨1, 0, by omega⟩ = 0 by simp [this]
    rw [aoiInfTransition_mk]
    rcases eq_or_ne xm 0 with rfl | hxm0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ xa by omega)
      exact False.elim (hgk k (AoIState.ext (show xa = k + 1 by omega) rfl))
    · simp [hxm0]
  have htsum : (∑' x : AoIState, π x * aoiInfTransition p γ x ⟨1, 0, by omega⟩) =
      ∑' k : ℕ, π (g k) * aoiInfTransition p γ (g k) ⟨1, 0, by omega⟩ := by
    refine (hg_inj.tsum_eq (f := fun x : AoIState ↦ π x * aoiInfTransition p γ x ⟨1, 0, by omega⟩)
      fun x hx ↦ ?_).symm
    by_contra hnot
    exact hx (hsupp x fun k hk ↦ hnot ⟨k, hk.symm⟩)
  rw [htsum]
  refine tsum_congr fun k ↦ ?_
  dsimp only [g]
  rw [aoiInfTransition_empty_arrive_serve, mul_assoc]

/-- Exact equivalence between the global balance condition `∑' x, π x * P(x, y) = π y` and the
four-family stationary equations `SatisfiesAoIStationaryEqns`. -/
theorem tsum_mul_aoiInfTransition_eq_iff (p γ : ℝ) {π : AoIState → ℝ} (hπ : Summable π) :
    (∀ y : AoIState, (∑' x : AoIState, π x * aoiInfTransition p γ x y) = π y) ↔
      SatisfiesAoIStationaryEqns p γ π := by
  rw [satisfiesAoIStationaryEqns_def]
  constructor
  · intro hstat
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n m hm hmn
      have h := (hstat ⟨n, m, hmn⟩).symm
      rwa [tsum_mul_aoiInfTransition_busy_ge2 p γ hπ hm hmn] at h
    · intro n hn
      have h := (hstat ⟨n, 1, by omega⟩).symm
      rwa [tsum_mul_aoiInfTransition_busy_one p γ hπ hn] at h
    · intro n hn
      have h := (hstat ⟨n, 0, by omega⟩).symm
      rwa [tsum_mul_aoiInfTransition_empty_ge2 p γ hπ hn] at h
    · have h := (hstat ⟨1, 0, by omega⟩).symm
      rwa [tsum_mul_aoiInfTransition_empty_one p γ π] at h
  · rintro ⟨h1, h2, h3, h4⟩ ⟨n, m, hmn⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
      · rw [tsum_mul_aoiInfTransition_empty_one p γ π]
        exact h4.symm
      · rw [tsum_mul_aoiInfTransition_empty_ge2 p γ hπ hn2]
        exact (h3 n hn2).symm
    · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
      · rw [tsum_mul_aoiInfTransition_busy_one p γ hπ (by omega)]
        exact (h2 n (by omega)).symm
      · rw [tsum_mul_aoiInfTransition_busy_ge2 p γ hπ hm2 hmn]
        exact (h1 n m hm2 hmn).symm

/-- For any probability measure `μ` on `AoIState`, kernel invariance under `aoiInfKernel p γ` is
equivalent to `SatisfiesAoIStationaryEqns` for the singleton probability mass function
`x ↦ μ.real {x}`. -/
theorem invariant_aoiInfKernel_iff (p γ : unitInterval) (μ : Measure AoIState)
    [IsProbabilityMeasure μ] :
    (aoiInfKernel p γ).Invariant μ ↔
      SatisfiesAoIStationaryEqns p γ (fun x ↦ μ.real {x}) := by
  rw [Kernel.invariant_iff_singleton]
  have hsum_enn : (∑' x : AoIState, μ {x}) ≠ ⊤ := by
    have huniv : (∑' x : AoIState, μ {x}) = μ Set.univ := by
      simpa using Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
    rw [huniv, measure_univ]
    exact ENNReal.one_ne_top
  have hsum_real : Summable (fun x : AoIState ↦ μ.real {x}) :=
    ENNReal.summable_toReal hsum_enn
  have hstat_real :
      (∀ y : AoIState, ∑' x : AoIState, μ {x} * aoiInfKernel p γ x {y} = μ {y}) ↔
        (∀ y : AoIState,
          (∑' x : AoIState, μ.real {x} * aoiInfTransition p γ x y) = μ.real {y}) := by
    refine forall_congr' fun y ↦ ?_
    have hsumm_mul : Summable (fun x : AoIState ↦ μ.real {x} * aoiInfTransition p γ x y) :=
      summable_mul_aoiInfTransition hsum_real y
    have hnn : ∀ x : AoIState, 0 ≤ μ.real {x} * aoiInfTransition p γ x y := fun x ↦
      mul_nonneg measureReal_nonneg (aoiInfTransition_nonneg p.2 γ.2 x y)
    have hterm : (fun x : AoIState ↦ μ {x} * aoiInfKernel p γ x {y}) =
        fun x : AoIState ↦ ENNReal.ofReal (μ.real {x} * aoiInfTransition p γ x y) := by
      ext x
      rw [aoiInfKernel_apply_singleton,
        ENNReal.ofReal_mul measureReal_nonneg,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {x})]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnn hsumm_mul]
    have hy_eq : μ {y} = ENNReal.ofReal (μ.real {y}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {y})]
    rw [hy_eq, ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) measureReal_nonneg]
  exact hstat_real.trans (tsum_mul_aoiInfTransition_eq_iff p γ hsum_real)

end IrreducibilityAndBalance

end Papers.arxiv_2204_11532
