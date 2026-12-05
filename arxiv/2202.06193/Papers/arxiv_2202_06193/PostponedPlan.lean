module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhang Zhu, Jie Gong, "Online Scheduling
   of Transmission and Processing for AoI Minimization with Edge Computing", arXiv:2202.06193
   (v1), https://arxiv.org/abs/2202.06193. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06193.PeakAgeThreshold

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peak Age Threshold Policy with Postponed Plan (PAoI-TP) (`arXiv:2202.06193v1`)

This module formalizes Section 3.3 (*Peak Age Threshold Policy With Postponed Plan*) and the
distributional characterizations referenced in Sections 3.3–4 of Jianhang Zhu and Jie Gong,
*Online Scheduling of Transmission and Processing for AoI Minimization with Edge Computing*
(`arXiv:2202.06193v1`).

## Main declarations

* `Papers.arxiv_2202_06193.postponedSet`,
  `Papers.arxiv_2202_06193.postponedThresholdTimeLow`: the postponed feasibility locus
  `Ω = {l ≥ 0 | l + E[T] ≥ E[C | C > l]}` and the postponed during-service dispatch epoch
  `\widetilde{t}_{pp}^g`.
* `Papers.arxiv_2202_06193.postponedSet_expMeasure_eq_Ici`,
  `Papers.arxiv_2202_06193.postponedThresholdTimeLow_expMeasure_eq`,
  `Papers.arxiv_2202_06193.postponedSet_expMeasure_eq_empty`,
  `Papers.arxiv_2202_06193.postponedPolicy_expMeasure_degrades_to_longWait`: complete exponential
  service-time dichotomy showing that for `C ~ Exp(r)` with `E[C] = r⁻¹`:
  - when `E[T] ≥ E[C]`, `Ω = [0, ∞)` and PAoI-TP coincides identically with PAoI-T;
  - when `E[T] < E[C]`, `Ω = ∅` and PAoI-TP degrades to the long-wait policy with optimal
    threshold `λ* = β* + E[T] + E[C]`.
* `Papers.arxiv_2202_06193.mem_postponedSet_uniformMeasure_iff`,
  `Papers.arxiv_2202_06193.Ico_subset_postponedSet_uniformMeasure`: closed-form characterization
  of `Ω ∩ [0, b)` for uniform processing times `C ~ Uniform(0, b]`, showing `l ∈ Ω ↔ b - 2 E[T] ≤ l`
  and full support coverage `[0, b) ⊆ Ω` whenever `E[T] ≥ E[C] = b / 2`.

## Source correspondence

- `conference.tex`: Section 3.3 (`conference.tex:225-237`),
  , and Section 4 (`conference.tex:269`).
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Filter Finset
open scoped Topology

namespace Papers.arxiv_2202_06193

section PostponedPlan

/-- The postponed feasibility locus
`Ω = {l ≥ 0 | l + E[T] ≥ E[C | C > l]}` of elapsed server busy durations `l` for which the
expected arrival epoch `t + E[T]` of a packet sent at `t = c_{k-1} + l` is at least the
conditional expected completion epoch `c_{k-1} + E[C_{k-1} | C_{k-1} > l]`. -/
def postponedSet {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Ω → ℝ) (meanT : ℝ) : Set ℝ :=
  {l : ℝ | 0 ≤ l ∧ condTailExpectation μ C l ≤ l + meanT}

/-- Membership characterization of `postponedSet`. -/
@[simp]
theorem mem_postponedSet_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C : Ω → ℝ) (meanT l : ℝ) :
    l ∈ postponedSet μ C meanT ↔ 0 ≤ l ∧ condTailExpectation μ C l ≤ l + meanT :=
  Iff.rfl

/-- Postponed during-service dispatch epoch `\widetilde{t}_{pp}^g`, minimizing `\hat{A}_k^g(t)`
over `t` with `t - c_{k-1} ∈ Ω` and `\hat{A}_k^g(t) ≥ λ`. -/
noncomputable def postponedThresholdTimeLow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (C_prev : Ω → ℝ) (meanT meanC t_prev c_prev lam : ℝ) : ℝ :=
  sInf {t : ℝ | t - c_prev ∈ postponedSet μ C_prev meanT ∧
    lam ≤ estPeakAoILow μ C_prev meanT meanC t_prev c_prev t}

/-- Exponential service-time regime `E[T] ≥ E[C]`: when `C` is exponentially distributed with rate
`r > 0` (so `E[C] = r⁻¹`) and `r⁻¹ ≤ meanT`, the postponed feasibility set is all of `[0, ∞)`. -/
theorem postponedSet_expMeasure_eq_Ici {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Ω → ℝ} {r meanT : ℝ}
    (hC : HasLaw C (expMeasure r) μ) (hr : 0 < r) (hge : r⁻¹ ≤ meanT) :
    postponedSet μ C meanT = Set.Ici 0 := by
  ext l
  simp only [mem_postponedSet_iff, Set.mem_Ici, and_iff_left_iff_imp]
  intro hl
  rw [condTailExpectation_of_hasLaw_expMeasure hC hr hl]
  linarith

/-- Equivalence of PAoI-TP and PAoI-T for exponential service times with `E[T] ≥ E[C]`:
`\widetilde{t}_{pp}^g = \widetilde{t}_p^g`. -/
theorem postponedThresholdTimeLow_expMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C_prev : Ω → ℝ} {r meanT meanC t_prev c_prev lam : ℝ}
    (hC : HasLaw C_prev (expMeasure r) μ) (hr : 0 < r) (hge : r⁻¹ ≤ meanT) :
    postponedThresholdTimeLow μ C_prev meanT meanC t_prev c_prev lam =
      paoiThresholdTimeLow μ C_prev meanT meanC t_prev c_prev lam := by
  rw [postponedThresholdTimeLow, paoiThresholdTimeLow_def,
    postponedSet_expMeasure_eq_Ici hC hr hge]
  congr 1
  ext t
  simp [sub_nonneg]

/-- Exponential service-time regime `E[T] < E[C]`: when `C` is exponentially distributed with rate
`r > 0` and `meanT < r⁻¹`, the postponed feasibility set `Ω` is empty. -/
theorem postponedSet_expMeasure_eq_empty {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Ω → ℝ} {r meanT : ℝ}
    (hC : HasLaw C (expMeasure r) μ) (hr : 0 < r) (hlt : meanT < r⁻¹) :
    postponedSet μ C meanT = ∅ := by
  ext l
  simp only [mem_postponedSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hl
  rw [condTailExpectation_of_hasLaw_expMeasure hC hr hl]
  linarith

/-- Degradation of PAoI-TP to the long-wait policy when `E[T] < E[C]` under exponential service
times: `Ω = ∅` leaves no feasible during-service dispatch times, so packet `k` waits until
delivery (`D_{k-1} = 0`) and is dispatched via `h_{pp}(T_{k-1}, 0, C_{k-1}) = max {C_{k-1},
(λ - E[T] - E[C]) - T_{k-1}}`, which matches the optimal long-wait policy when
`λ = β* + E[T] + E[C]`. -/
theorem postponedPolicy_expMeasure_degrades_to_longWait {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T C : Ω → ℝ} {r meanT meanC t_prev c_prev T_prev C_prev lam : ℝ}
    (hC : HasLaw C (expMeasure r) μ) (hr : 0 < r) (hlt : meanT < r⁻¹) :
    ({t : ℝ | t - c_prev ∈ postponedSet μ C meanT ∧
      lam ≤ estPeakAoILow μ C meanT meanC t_prev c_prev t} = ∅) ∧
    (paoiThresholdWaitHigh meanT meanC T_prev 0 C_prev lam =
      max C_prev ((lam - meanT - meanC) - T_prev)) ∧
    (paoiThresholdWaitHigh meanT meanC T_prev 0 C_prev
        (renewalAoIThreshold μ (fun ω ↦ T ω + C ω) + meanT + meanC) =
      optimalLongWaitWait μ T C T_prev C_prev) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [postponedSet_expMeasure_eq_empty hC hr hlt]
    simp
  · rw [paoiThresholdWaitHigh_def, zero_add]
    ring_nf
  · rw [paoiThresholdWaitHigh_def, optimalLongWaitWait_def, zero_add]
    ring_nf

/-- Uniform service-time characterization of the postponed feasibility set: when `C` is
uniformly distributed on `(0, b]` (`0 < b`), for `l ∈ [0, b)` one has
`l ∈ Ω ↔ b - 2 * meanT ≤ l`. -/
theorem mem_postponedSet_uniformMeasure_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Ω → ℝ} {b meanT l : ℝ}
    (hC : HasLaw C (TauCeti.Probability.uniformMeasure 0 b) μ)
    (hl0 : 0 ≤ l) (hlb : l < b) :
    l ∈ postponedSet μ C meanT ↔ b - 2 * meanT ≤ l := by
  rw [mem_postponedSet_iff, condTailExpectation_of_hasLaw_uniformMeasure hC hl0 hlb]
  refine ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨hl0, by linarith⟩⟩

/-- When `C` is uniformly distributed on `(0, b]` with `0 < b` and `E[T] ≥ E[C] = b / 2`, the
entire support `[0, b)` belongs to the postponed feasibility set `Ω`. -/
theorem Ico_subset_postponedSet_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {C : Ω → ℝ} {b meanT : ℝ}
    (hC : HasLaw C (TauCeti.Probability.uniformMeasure 0 b) μ)
    (hge : b / 2 ≤ meanT) :
    Set.Ico 0 b ⊆ postponedSet μ C meanT := by
  intro l hl
  rw [mem_postponedSet_uniformMeasure_iff hC hl.1 hl.2]
  linarith [hl.1]

end PostponedPlan

end Papers.arxiv_2202_06193
