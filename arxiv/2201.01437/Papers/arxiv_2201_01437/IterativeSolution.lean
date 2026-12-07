module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Papers.arxiv_2201_01437.FirstOrderApproximation

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.PSeries

/-!
# Iterative Solution Procedure, Trailing-Window MSA Convergence, and Randomized Deployment

This module formalizes the equal-marginal-cost characterization of smooth system-optimal traffic
assignment, the method of successive averages (MSA) fixed-point iteration with trailing-window
convergence, first-termination stopping time, and best-iterate selection, and randomized
single-path recommendation deployment from Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen,
and Jinhua Zhao, *Robust Path Recommendations During Public Transit Disruptions Under Demand
Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **System-optimal equal-marginal-cost characterization** (`Papers.arxiv_2201_01437`):
  `noFlowPaths`, `activePaths`, `feasibleFlows`, `convex_feasibleFlows`,
  `flowOfShares_mem_feasibleFlows`, `mem_activePaths_iff_pos_of_mem_feasibleFlows`,
  `isMinOn_feasibleFlows_marginal_le`, `isMinOn_feasibleFlows_marginal_eq_on_active`,
  `isMinOn_feasibleFlows_of_convexOn_of_marginal_le`, `isMinOn_feasibleFlows_iff_marginal_le`,
  `linearizedSystemTime_beta_eq_on_active`.
- **Method of successive averages, windowed convergence, and overall loop**
  (`Papers.arxiv_2201_01437`): `msaWeight`, `not_summable_msaWeight`, `summable_sq_msaWeight`,
  `msaStep`, `msaSeq`, `natCast_smul_msaSeq`, `msaSeq_eq_avg_of_pos`, `ValidPathShares.msaStep`,
  `validPathShares_msaSeq`, `abs_msaStep_sub_le`, `tendsto_msaSeq_of_tendsto`,
  `windowTrailingAvg`, `msaWindowConverged`, `msaWindowConverged_iff_not_continue`,
  `eventually_msaWindowConverged_of_tendsto`, `exists_msaWindowConverged_of_tendsto`,
  `bestWindowIndex`, `bestWindowShares`, `bestWindowIndex_mem_Icc`, `Z_seq_bestWindowIndex_le`,
  `Z_seq_bestWindowIndex_le_Z_seq_self`, `Z_seq_bestWindowIndex_le_windowTrailingAvg`,
  `validPathShares_bestWindowShares`, `algOverallStep`, `algOverallTrace`, `algOverallObjSeq`,
  `algOverallOutput`, `validPathShares_algOverallTrace`, `validPathShares_algOverallOutput`,
  `algOverallStoppingTime`, `msaWindowConverged_algOverallStoppingTime`,
  `not_msaWindowConverged_of_lt_algOverallStoppingTime`, `pos_algOverallStoppingTime`.
- **Randomized single-path recommendation deployment** (`Papers.arxiv_2201_01437`):
  `realizedRouteCount`, `recommendationPMF`, `sum_recommendationPMF_indicator_eq`,
  `integral_recommendationPMF_indicator_eq`, `iidRecommendationPMF`,
  `sum_iidRecommendationPMF_realizedRouteCount_eq`,
  `sum_iidRecommendationPMF_realizedRouteCount_eq_mul`,
  `integral_iidRecommendationPMF_realizedRouteCount_eq`.

## Source correspondence

- `main.tex`, Section 3.5 (Solution procedure, lines 568–660):
  - Lines 607–610 ($R_k^{\mathrm{NoFlow}}$, $R_k \setminus R_k^{\mathrm{NoFlow}}$, and equal
    marginal travel times across active paths): `noFlowPaths`, `activePaths`, `feasibleFlows`,
    `isMinOn_feasibleFlows_marginal_le`, `isMinOn_feasibleFlows_marginal_eq_on_active`,
    `isMinOn_feasibleFlows_of_convexOn_of_marginal_le`, `isMinOn_feasibleFlows_iff_marginal_le`,
    `linearizedSystemTime_beta_eq_on_active`.
  - Lines 623–630 (Eq. (33), trailing-window convergence criterion):
    `windowTrailingAvg`, `msaWindowConverged`, `msaWindowConverged_iff_not_continue`,
    `eventually_msaWindowConverged_of_tendsto`, `exists_msaWindowConverged_of_tendsto`.
  - Lines 633–651 (Algorithm 1: MSA step, `Do ... doWhile` stopping time,
    and best-iterate selection over $\{t - T^{\mathrm{Cvg}}, \dots, t\}$): `msaWeight`,
    `not_summable_msaWeight`, `summable_sq_msaWeight`, `msaStep`, `msaSeq`, `msaSeq_eq_avg_of_pos`,
    `ValidPathShares.msaStep`, `validPathShares_msaSeq`, `tendsto_msaSeq_of_tendsto`,
    `bestWindowIndex`, `bestWindowShares`, `validPathShares_bestWindowShares`, `algOverallStep`,
    `algOverallTrace`, `algOverallObjSeq`, `algOverallOutput`, `validPathShares_algOverallTrace`,
    `validPathShares_algOverallOutput`, `algOverallStoppingTime`,
    `msaWindowConverged_algOverallStoppingTime`,
    `not_msaWindowConverged_of_lt_algOverallStoppingTime`, `pos_algOverallStoppingTime`.
  - Lines 654–660 (probabilistic single-path recommendation deployment with probability $p_{hkr}^*$
    and expected realized flow matching $d_{hk} p_{hkr}^*$): `realizedRouteCount`,
    `recommendationPMF`, `sum_recommendationPMF_indicator_eq`,
    `integral_recommendationPMF_indicator_eq`, `iidRecommendationPMF`,
    `sum_iidRecommendationPMF_realizedRouteCount_eq`,
    `sum_iidRecommendationPMF_realizedRouteCount_eq_mul`,
    `integral_iidRecommendationPMF_realizedRouteCount_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

/-! ### 1. System-optimal traffic assignment equal-marginal-cost criterion -/

section EqualMarginalCost
variable {H_idx K_idx : Type*}

/-- Subset `R_k^{NoFlow}` of routes at `(h, k)` carrying zero flow `f ⟨(h, k), r⟩ = 0`. -/
def noFlowPaths {R : K_idx → Type*} (f : PathIndex H_idx K_idx R → ℝ) (h : H_idx) (k : K_idx) :
    Set (R k) := {r : R k | f ⟨(h, k), r⟩ = 0}
theorem noFlowPaths_def {R : K_idx → Type*} (f : PathIndex H_idx K_idx R → ℝ)
    (h : H_idx) (k : K_idx) : noFlowPaths f h k = {r : R k | f ⟨(h, k), r⟩ = 0} := by rfl
@[simp, grind =] theorem mem_noFlowPaths_iff {R : K_idx → Type*}
    {f : PathIndex H_idx K_idx R → ℝ} {h : H_idx} {k : K_idx} {r : R k} :
    r ∈ noFlowPaths f h k ↔ f ⟨(h, k), r⟩ = 0 := by rfl

/-- Active route set `R_k \ R_k^{NoFlow}` of routes at `(h, k)` carrying nonzero passenger flow. -/
def activePaths {R : K_idx → Type*} (f : PathIndex H_idx K_idx R → ℝ) (h : H_idx) (k : K_idx) :
    Set (R k) := (noFlowPaths f h k)ᶜ
theorem activePaths_def {R : K_idx → Type*} (f : PathIndex H_idx K_idx R → ℝ)
    (h : H_idx) (k : K_idx) : activePaths f h k = (noFlowPaths f h k)ᶜ := by rfl
@[simp, grind =] theorem mem_activePaths_iff {R : K_idx → Type*}
    {f : PathIndex H_idx K_idx R → ℝ} {h : H_idx} {k : K_idx} {r : R k} :
    r ∈ activePaths f h k ↔ f ⟨(h, k), r⟩ ≠ 0 := by rfl
/-- `activePaths f h k` equals the set difference `Set.univ \ noFlowPaths f h k`. -/
theorem activePaths_eq_univ_diff {R : K_idx → Type*} (f : PathIndex H_idx K_idx R → ℝ)
    (h : H_idx) (k : K_idx) : activePaths f h k = Set.univ \ noFlowPaths f h k := by ext r; simp

/-- Feasible passenger flow set conserving OD demands `d`. -/
def feasibleFlows (R : K_idx → Type*) [∀ k, Fintype (R k)] (d : H_idx × K_idx → ℝ) :
    Set (PathIndex H_idx K_idx R → ℝ) :=
  {f | (∀ idx, 0 ≤ f idx) ∧ ∀ h k, ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k)}
theorem feasibleFlows_def (R : K_idx → Type*) [∀ k, Fintype (R k)] (d : H_idx × K_idx → ℝ) :
    feasibleFlows R d =
      {f | (∀ idx, 0 ≤ f idx) ∧ ∀ h k, ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k)} := by rfl
@[simp, grind =] theorem mem_feasibleFlows_iff {R : K_idx → Type*} [∀ k, Fintype (R k)]
    {d : H_idx × K_idx → ℝ} {f : PathIndex H_idx K_idx R → ℝ} :
    f ∈ feasibleFlows R d ↔
      (∀ idx, 0 ≤ f idx) ∧ ∀ h k, ∑ r : R k, f ⟨(h, k), r⟩ = d (h, k) := by rfl

section FeasibleFlowsBasic
variable {R : K_idx → Type*} [∀ k, Fintype (R k)]
/-- The set `feasibleFlows R d` of nonnegative demand-conserving flow vectors is convex. -/
theorem convex_feasibleFlows (d : H_idx × K_idx → ℝ) : Convex ℝ (feasibleFlows R d) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  refine ⟨fun idx ↦ add_nonneg (mul_nonneg ha (hf₁.1 idx)) (mul_nonneg hb (hf₂.1 idx)),
    fun h k ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hf₁.2 h k, hf₂.2 h k]
  linear_combination d (h, k) * hab

/-- Any valid path-share vector `p` induces a feasible flow `flowOfShares d p` under nonnegative
OD demand `d`. -/
theorem flowOfShares_mem_feasibleFlows {d : H_idx × K_idx → ℝ} (hd : ∀ hk, 0 ≤ d hk)
    {p : PathIndex H_idx K_idx R → ℝ} (hp : ValidPathShares R p) :
    flowOfShares d p ∈ feasibleFlows R d :=
  ⟨flowOfShares_nonneg hd hp, sum_flowOfShares_eq_demand hp d⟩

/-- For any feasible flow `f ∈ feasibleFlows R d`, a route belongs to `activePaths f h k` if and
only if its flow is strictly positive. -/
theorem mem_activePaths_iff_pos_of_mem_feasibleFlows {d : H_idx × K_idx → ℝ}
    {f : PathIndex H_idx K_idx R → ℝ} (hf : f ∈ feasibleFlows R d) {h : H_idx} {k : K_idx}
    {r : R k} : r ∈ activePaths f h k ↔ 0 < f ⟨(h, k), r⟩ :=
  ⟨fun hr ↦ lt_of_le_of_ne (hf.1 ⟨(h, k), r⟩) (Ne.symm hr), fun hpos ↦ hpos.ne'⟩
end FeasibleFlowsBasic

private lemma tendsto_slope_line {R : K_idx → Type*} {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ}
    {L : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ} {f_opt : PathIndex H_idx K_idx R → ℝ}
    (hZ : HasFDerivAt Z L f_opt) (v : PathIndex H_idx K_idx R → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (Z (f_opt + t • v) - Z f_opt))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (L v)) := by
  refine (hZ.hasFDerivWithinAt (s := Set.univ)).lim ?_
    (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) ?_
  · simpa using ((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).smul_const v
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

section MarginalNecessity
variable {R : K_idx → Type*} [DecidableEq H_idx] [DecidableEq K_idx]
  [∀ k, Fintype (R k)] [∀ k, DecidableEq (R k)]

/-- First-order necessary optimality condition on `feasibleFlows R d`: shifting flow from any
positive-flow route `r₁` to an alternative route `r₂` at `(h, k)` cannot decrease `Z`. -/
theorem isMinOn_feasibleFlows_marginal_le {d : H_idx × K_idx → ℝ}
    {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ} {L : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ}
    {f_opt : PathIndex H_idx K_idx R → ℝ} (hf : f_opt ∈ feasibleFlows R d)
    (hZ : HasFDerivAt Z L f_opt) (hmin : IsMinOn Z (feasibleFlows R d) f_opt)
    (h : H_idx) (k : K_idx) {r₁ : R k} (r₂ : R k) (hpos : 0 < f_opt ⟨(h, k), r₁⟩) :
    L (Pi.single ⟨(h, k), r₁⟩ 1) ≤ L (Pi.single ⟨(h, k), r₂⟩ 1) := by
  by_cases hr : r₁ = r₂
  · subst hr; exact le_rfl
  · let idx₁ : PathIndex H_idx K_idx R := ⟨(h, k), r₁⟩
    let idx₂ : PathIndex H_idx K_idx R := ⟨(h, k), r₂⟩
    have hne : idx₂ ≠ idx₁ := fun heq ↦ hr (Sigma.mk.inj_iff.mp heq |>.2 |> eq_of_heq).symm
    let v : PathIndex H_idx K_idx R → ℝ := Pi.single idx₂ 1 - Pi.single idx₁ 1
    have hfeas : ∀ t ∈ Set.Ioo 0 (f_opt idx₁), f_opt + t • v ∈ feasibleFlows R d := by
      rintro t ⟨ht0, ht1⟩; refine ⟨fun idx ↦ ?_, fun h' k' ↦ ?_⟩
      · simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases h1 : idx = idx₁
        · subst h1; simp [Pi.single_eq_of_ne hne.symm]; linarith
        · by_cases h2 : idx = idx₂
          · subst h2; simp [Pi.single_eq_of_ne hne]; linarith [hf.1 idx₂]
          · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, hf.1 idx]
      · have hsum_v : ∑ r : R k', v ⟨(h', k'), r⟩ = 0 := by
          simp only [v, Pi.sub_apply, Finset.sum_sub_distrib]
          by_cases hhk : (h', k') = (h, k)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhk
            rw [Fintype.sum_eq_single r₂ fun r hr' ↦ by simp [idx₂, hr'],
              Fintype.sum_eq_single r₁ fun r hr' ↦ by simp [idx₁, hr']]
            simp [idx₁, idx₂]
          · simp [idx₁, idx₂, hhk]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsum_v, mul_zero, add_zero, hf.2 h' k']
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 ≤ t⁻¹ • (Z (f_opt + t • v) - Z f_opt) := by
      filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
      simp only [smul_eq_mul]
      have hZ_le := isMinOn_iff.mp hmin _ (hfeas t ht)
      exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hZ_le)
    simpa only [v, map_sub, sub_nonneg] using ge_of_tendsto (tendsto_slope_line hZ v) hev

/-- Equal-marginal-cost characterization on active routes (`R_k \ R_k^{NoFlow}`): at a system
optimal flow `f_opt`, any two active routes `r₁, r₂` have identical marginal system travel time. -/
theorem isMinOn_feasibleFlows_marginal_eq_on_active {d : H_idx × K_idx → ℝ}
    {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ} {L : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ}
    {f_opt : PathIndex H_idx K_idx R → ℝ} (hf : f_opt ∈ feasibleFlows R d)
    (hZ : HasFDerivAt Z L f_opt) (hmin : IsMinOn Z (feasibleFlows R d) f_opt)
    (h : H_idx) (k : K_idx) {r₁ r₂ : R k}
    (hr₁ : r₁ ∈ activePaths f_opt h k) (hr₂ : r₂ ∈ activePaths f_opt h k) :
    L (Pi.single ⟨(h, k), r₁⟩ 1) = L (Pi.single ⟨(h, k), r₂⟩ 1) :=
  le_antisymm
    (isMinOn_feasibleFlows_marginal_le hf hZ hmin h k r₂
      ((mem_activePaths_iff_pos_of_mem_feasibleFlows hf).mp hr₁))
    (isMinOn_feasibleFlows_marginal_le hf hZ hmin h k r₁
      ((mem_activePaths_iff_pos_of_mem_feasibleFlows hf).mp hr₂))
end MarginalNecessity

section MarginalSufficiency
variable {R : K_idx → Type*} [Finite H_idx] [DecidableEq H_idx] [Finite K_idx]
  [DecidableEq K_idx] [∀ k, Fintype (R k)] [∀ k, DecidableEq (R k)]

/-- Converse sufficiency under convexity: if `Z` is convex on `feasibleFlows R d` with derivative
`L` at `f_opt` and every positive-flow route has minimal marginal cost, `f_opt` minimizes `Z`. -/
theorem isMinOn_feasibleFlows_of_convexOn_of_marginal_le {d : H_idx × K_idx → ℝ}
    {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ} {L : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ}
    {f_opt : PathIndex H_idx K_idx R → ℝ} (hconv : ConvexOn ℝ (feasibleFlows R d) Z)
    (hf : f_opt ∈ feasibleFlows R d) (hZ : HasFDerivAt Z L f_opt)
    (hmarg : ∀ (h : H_idx) (k : K_idx) {r₁ : R k} (r₂ : R k),
      0 < f_opt ⟨(h, k), r₁⟩ → L (Pi.single ⟨(h, k), r₁⟩ 1) ≤ L (Pi.single ⟨(h, k), r₂⟩ 1)) :
    IsMinOn Z (feasibleFlows R d) f_opt := by
  have := Fintype.ofFinite H_idx; have := Fintype.ofFinite K_idx
  rw [isMinOn_iff]; intro f hf'
  have hdecomp : f - f_opt =
      ∑ idx : PathIndex H_idx K_idx R, (f idx - f_opt idx) • Pi.single idx 1 := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hL_nonneg : 0 ≤ L (f - f_opt) := by
    rw [hdecomp, map_sum]; simp_rw [L.map_smul, smul_eq_mul]; rw [sum_pathIndex]
    refine Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    by_cases hex : ∃ r₀ : R k, 0 < f_opt ⟨(h, k), r₀⟩
    · rcases hex with ⟨r₀, hr₀⟩
      let μ := L (Pi.single ⟨(h, k), r₀⟩ 1)
      have hterm : ∀ r : R k,
          0 ≤ (f ⟨(h, k), r⟩ - f_opt ⟨(h, k), r⟩) * L (Pi.single ⟨(h, k), r⟩ 1) -
            (f ⟨(h, k), r⟩ - f_opt ⟨(h, k), r⟩) * μ := fun r ↦ by
        by_cases hpos : 0 < f_opt ⟨(h, k), r⟩
        · simp [le_antisymm (hmarg h k r₀ hpos) (hmarg h k r hr₀), μ]
        · rw [le_antisymm (not_lt.mp hpos) (hf.1 ⟨(h, k), r⟩), sub_zero, ← mul_sub]
          exact mul_nonneg (hf'.1 ⟨(h, k), r⟩) (sub_nonneg.mpr (hmarg h k r hr₀))
      have hsum_zero : ∑ r : R k, (f ⟨(h, k), r⟩ - f_opt ⟨(h, k), r⟩) * μ = 0 := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib, hf'.2 h k, hf.2 h k, sub_self, zero_mul]
      have hsum_ge := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ hterm r
      rwa [Finset.sum_sub_distrib, hsum_zero, sub_zero] at hsum_ge
    · push Not at hex
      have hf_opt_zero : ∀ r : R k, f_opt ⟨(h, k), r⟩ = 0 := fun r ↦
        le_antisymm (hex r) (hf.1 ⟨(h, k), r⟩)
      have hd_zero : d (h, k) = 0 := by rw [← hf.2 h k]; simp [hf_opt_zero]
      have hf_zero : ∀ r : R k, f ⟨(h, k), r⟩ = 0 := fun r ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hf'.1 ⟨(h, k), r'⟩).mp
          ((hf'.2 h k).trans hd_zero) r (Finset.mem_univ r)
      simp [hf_opt_zero, hf_zero]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • (Z (f_opt + t • (f - f_opt)) - Z f_opt) ≤ Z f - Z f_opt := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    simp only [smul_eq_mul]
    have hcomb : f_opt + t • (f - f_opt) = (1 - t) • f_opt + t • f := by
      ext idx; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hcvx := hconv.2 hf hf' (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hcvx; rw [hcomb, inv_mul_le_iff₀ ht0]; linarith [hcvx]
  linarith [le_of_tendsto (tendsto_slope_line hZ (f - f_opt)) hev]

/-- Necessary and sufficient first-order equal-marginal-cost criterion for convex system-optimal
traffic assignment on `feasibleFlows R d`. -/
theorem isMinOn_feasibleFlows_iff_marginal_le {d : H_idx × K_idx → ℝ}
    {Z : (PathIndex H_idx K_idx R → ℝ) → ℝ} {L : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ}
    {f_opt : PathIndex H_idx K_idx R → ℝ} (hconv : ConvexOn ℝ (feasibleFlows R d) Z)
    (hf : f_opt ∈ feasibleFlows R d) (hZ : HasFDerivAt Z L f_opt) :
    IsMinOn Z (feasibleFlows R d) f_opt ↔
      ∀ (h : H_idx) (k : K_idx) {r₁ : R k} (r₂ : R k),
        0 < f_opt ⟨(h, k), r₁⟩ → L (Pi.single ⟨(h, k), r₁⟩ 1) ≤ L (Pi.single ⟨(h, k), r₂⟩ 1) :=
  ⟨fun hmin h k _ r₂ hpos ↦ isMinOn_feasibleFlows_marginal_le hf hZ hmin h k r₂ hpos,
    isMinOn_feasibleFlows_of_convexOn_of_marginal_le hconv hf hZ⟩
end MarginalSufficiency

section LinearizedMarginalCost
variable {R : K_idx → Type*} [Fintype H_idx] [Fintype K_idx] [∀ k, Fintype (R k)]

private lemma hasFDerivAt_linearizedSystemTime (Z_ref : ℝ)
    (f_ref β f_opt : PathIndex H_idx K_idx R → ℝ) :
    HasFDerivAt (linearizedSystemTime Z_ref f_ref β)
      (∑ idx : PathIndex H_idx K_idx R,
        β idx • (ContinuousLinearMap.proj idx : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ)) f_opt := by
  let π (idx : PathIndex H_idx K_idx R) : (PathIndex H_idx K_idx R → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj idx
  rw [funext (linearizedSystemTime_def Z_ref f_ref β)]
  have hsum : HasFDerivAt
      (fun f : PathIndex H_idx K_idx R → ℝ ↦
        ∑ idx : PathIndex H_idx K_idx R, β idx * (f idx - f_ref idx))
      (∑ idx : PathIndex H_idx K_idx R, β idx • π idx) f_opt :=
    HasFDerivAt.fun_sum fun idx _ ↦
      ((π idx).hasFDerivAt.sub_const (f_ref idx)).const_smul (β idx)
  simpa [π] using hsum.const_add Z_ref

/-- Specialization to `linearizedSystemTime`: at any optimal feasible flow `f_opt`, every pair of
active routes `r₁, r₂ ∈ activePaths f_opt h k` has equal marginal travel time
`β ⟨(h, k), r₁⟩ = β ⟨(h, k), r₂⟩`. -/
theorem linearizedSystemTime_beta_eq_on_active (Z_ref : ℝ)
    (f_ref β : PathIndex H_idx K_idx R → ℝ) {d : H_idx × K_idx → ℝ}
    {f_opt : PathIndex H_idx K_idx R → ℝ} (hf : f_opt ∈ feasibleFlows R d)
    (hmin : IsMinOn (linearizedSystemTime Z_ref f_ref β) (feasibleFlows R d) f_opt)
    (h : H_idx) (k : K_idx) {r₁ r₂ : R k}
    (hr₁ : r₁ ∈ activePaths f_opt h k) (hr₂ : r₂ ∈ activePaths f_opt h k) :
    β ⟨(h, k), r₁⟩ = β ⟨(h, k), r₂⟩ := by
  classical
  have heq := isMinOn_feasibleFlows_marginal_eq_on_active hf
    (hasFDerivAt_linearizedSystemTime Z_ref f_ref β f_opt) hmin h k hr₁ hr₂
  simpa [sum_apply, Pi.single_apply] using heq
end LinearizedMarginalCost
end EqualMarginalCost

/-! ### 2. Method of successive averages, windowed convergence, and overall loop -/

section MSAConvergence

/-- Step-size weight `1 / (t + 1)` at MSA iteration `t : ℕ`. -/
noncomputable def msaWeight (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)
theorem msaWeight_def (t : ℕ) : msaWeight t = 1 / ((t : ℝ) + 1) := by rfl
@[simp, grind =] theorem msaWeight_zero : msaWeight 0 = 1 := by norm_num [msaWeight]
/-- Every MSA step weight `msaWeight t` is strictly positive. -/
theorem msaWeight_pos (t : ℕ) : 0 < msaWeight t := by rw [msaWeight_def]; positivity
/-- Every MSA step weight `msaWeight t` is nonnegative. -/
theorem msaWeight_nonneg (t : ℕ) : 0 ≤ msaWeight t := (msaWeight_pos t).le
/-- Every MSA step weight `msaWeight t` is at most `1`. -/
theorem msaWeight_le_one (t : ℕ) : msaWeight t ≤ 1 := by
  rw [msaWeight_def, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) t]
/-- Complementary MSA weight `1 - msaWeight t` is nonnegative. -/
theorem one_sub_msaWeight_nonneg (t : ℕ) : 0 ≤ 1 - msaWeight t :=
  sub_nonneg.mpr (msaWeight_le_one t)

/-- Robbins–Monro divergence property: `∑ t, 1 / (t + 1)` is not summable. -/
theorem not_summable_msaWeight : ¬ Summable msaWeight := by
  let g : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  have heq : msaWeight = fun t : ℕ ↦ g (t + 1) := by ext t; simp [g, msaWeight]
  rw [heq, summable_nat_add_iff 1]; exact Real.not_summable_one_div_natCast

/-- Robbins–Monro square-summability property: `∑ t, (msaWeight t) ^ 2 < ∞`. -/
theorem summable_sq_msaWeight : Summable (fun t : ℕ ↦ (msaWeight t) ^ 2) := by
  let g : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ 2
  have heq : (fun t : ℕ ↦ (msaWeight t) ^ 2) = fun t : ℕ ↦ g (t + 1) := by
    ext t; simp [g, msaWeight]
  rw [heq, summable_nat_add_iff 1]; exact Real.summable_one_div_nat_pow.mpr one_lt_two

/-- Single MSA convex-combination update `p^{(t+1)} = (1 / (t + 1)) • pHat + (1 - ...) • pCurr`. -/
noncomputable def msaStep {ι : Type*} (t : ℕ) (pCurr pHat : ι → ℝ) : ι → ℝ :=
  msaWeight t • pHat + (1 - msaWeight t) • pCurr
theorem msaStep_def {ι : Type*} (t : ℕ) (pCurr pHat : ι → ℝ) :
    msaStep t pCurr pHat = msaWeight t • pHat + (1 - msaWeight t) • pCurr := by rfl
@[simp, grind =] theorem msaStep_apply {ι : Type*} (t : ℕ) (pCurr pHat : ι → ℝ) (i : ι) :
    msaStep t pCurr pHat i = msaWeight t * pHat i + (1 - msaWeight t) * pCurr i := by rfl
@[simp, grind =] theorem msaStep_zero {ι : Type*} (pCurr pHat : ι → ℝ) :
    msaStep 0 pCurr pHat = pHat := by ext i; simp [msaStep]

/-- Iterated MSA sequence starting at `p0` and incorporating subproblem iterates `pHat (t + 1)`. -/
noncomputable def msaSeq {ι : Type*} (p0 : ι → ℝ) (pHat : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => p0
  | t + 1 => msaStep t (msaSeq p0 pHat t) (pHat (t + 1))
@[simp, grind =] theorem msaSeq_zero {ι : Type*} (p0 : ι → ℝ) (pHat : ℕ → ι → ℝ) :
    msaSeq p0 pHat 0 = p0 := by rfl
theorem msaSeq_succ {ι : Type*} (p0 : ι → ℝ) (pHat : ℕ → ι → ℝ) (t : ℕ) :
    msaSeq p0 pHat (t + 1) = msaStep t (msaSeq p0 pHat t) (pHat (t + 1)) := by rfl
@[simp, grind =] theorem msaSeq_one {ι : Type*} (p0 : ι → ℝ) (pHat : ℕ → ι → ℝ) :
    msaSeq p0 pHat 1 = pHat 1 := by rw [msaSeq_succ, msaStep_zero]

/-- Scaled telescopic identity `(t : ℝ) • msaSeq p0 pHat t = ∑ s ∈ Finset.Icc 1 t, pHat s`. -/
theorem natCast_smul_msaSeq {ι : Type*} (p0 : ι → ℝ) (pHat : ℕ → ι → ℝ) (t : ℕ) :
    (t : ℝ) • msaSeq p0 pHat t = ∑ s ∈ Finset.Icc 1 t, pHat s := by
  induction t with
  | zero => simp
  | succ t ih =>
    ext i; have hpos : ((t : ℝ) + 1) ≠ 0 := by positivity
    have hstep : (((t + 1 : ℕ) : ℝ) * msaSeq p0 pHat (t + 1) i) =
        (t : ℝ) * msaSeq p0 pHat t i + pHat (t + 1) i := by
      simp only [Nat.cast_add, Nat.cast_one, msaSeq_succ, msaStep_apply, msaWeight_def]
      field_simp [hpos]; ring
    have hih := congr_fun ih i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hih ⊢
    rw [hstep, hih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t)]

/-- Exact Cesàro closed form of MSA iterates for `t ≥ 1`. -/
theorem msaSeq_eq_avg_of_pos {ι : Type*} (p0 : ι → ℝ) (pHat : ℕ → ι → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    msaSeq p0 pHat t = (t : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 t, pHat s := by
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [← natCast_smul_msaSeq p0 pHat t, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]

section MSASimplex
variable {H_idx K_idx : Type*} {R : K_idx → Type*} [∀ k, Fintype (R k)]
/-- `msaStep` preserves `ValidPathShares R`. -/
theorem ValidPathShares.msaStep {pCurr pHat : PathIndex H_idx K_idx R → ℝ}
    (hpCurr : ValidPathShares R pCurr) (hpHat : ValidPathShares R pHat) (t : ℕ) :
    ValidPathShares R (arxiv_2201_01437.msaStep t pCurr pHat) :=
  convex_setOf_validPathShares hpHat hpCurr (msaWeight_nonneg t) (one_sub_msaWeight_nonneg t)
    (add_sub_cancel (msaWeight t) 1)

/-- Every MSA iterate `msaSeq p0 pHat t` satisfies `ValidPathShares R` when `p0` and `pHat` do. -/
theorem validPathShares_msaSeq {p0 : PathIndex H_idx K_idx R → ℝ}
    {pHat : ℕ → PathIndex H_idx K_idx R → ℝ} (hp0 : ValidPathShares R p0)
    (hpHat : ∀ t, 1 ≤ t → ValidPathShares R (pHat t)) (t : ℕ) :
    ValidPathShares R (msaSeq p0 pHat t) := by
  induction t with
  | zero => exact hp0
  | succ t ih => exact ih.msaStep (hpHat (t + 1) (Nat.le_add_left 1 t)) t

/-- Step-change bound on valid path shares: each coordinate changes by at most `msaWeight t`. -/
theorem abs_msaStep_sub_le {pCurr pHat : PathIndex H_idx K_idx R → ℝ}
    (hpCurr : ValidPathShares R pCurr) (hpHat : ValidPathShares R pHat)
    (t : ℕ) (idx : PathIndex H_idx K_idx R) :
    |msaStep t pCurr pHat idx - pCurr idx| ≤ msaWeight t := by
  have hdiff : msaStep t pCurr pHat idx - pCurr idx = msaWeight t * (pHat idx - pCurr idx) := by
    rw [msaStep_apply]; ring
  have habs_le : |pHat idx - pCurr idx| ≤ 1 :=
    abs_sub_le_iff.mpr ⟨by linarith [hpHat.le_one idx, hpCurr.nonneg idx],
      by linarith [hpCurr.le_one idx, hpHat.nonneg idx]⟩
  rw [hdiff, abs_mul, abs_of_nonneg (msaWeight_nonneg t)]
  exact mul_le_of_le_one_right (msaWeight_nonneg t) habs_le
end MSASimplex

/-- Cesàro limit preservation: if `t ↦ pHat t idx` converges to `L`, so does `msaSeq p0 pHat`. -/
theorem tendsto_msaSeq_of_tendsto {ι : Type*} (p0 : ι → ℝ) {pHat : ℕ → ι → ℝ} {idx : ι} {L : ℝ}
    (h : Filter.Tendsto (fun t ↦ pHat t idx) Filter.atTop (nhds L)) :
    Filter.Tendsto (fun t ↦ msaSeq p0 pHat t idx) Filter.atTop (nhds L) := by
  refine (h.comp (Filter.tendsto_add_atTop_nat 1)).cesaro.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have havg := congr_fun (msaSeq_eq_avg_of_pos p0 pHat ht) idx
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at havg
  dsimp only [Function.comp_apply]; rw [havg]; congr 1
  have hbij : ∑ k ∈ Finset.range t, pHat (k + 1) idx = ∑ s ∈ Finset.Ico 1 (t + 1), pHat s idx := by
    simpa [add_comm] using (Finset.sum_Ico_eq_sum_range (fun s ↦ pHat s idx) 1 (t + 1)).symm
  rw [hbij, Finset.Ico_add_one_right_eq_Icc]

/-- Trailing-window average `(1 / T_cvg) * ∑_{t' = t - T_cvg}^{t - 1} Z_seq t'`. -/
noncomputable def windowTrailingAvg (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) : ℝ :=
  (1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, Z_seq t'
theorem windowTrailingAvg_def (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) :
    windowTrailingAvg Z_seq T_cvg t =
      (1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, Z_seq t' := by rfl

/-- Trailing-window MSA convergence predicate: `T_cvg < t` and `|Z_seq t - avg| ≤ eps`. -/
def msaWindowConverged (Z_seq : ℕ → ℝ) (T_cvg : ℕ) (eps : ℝ) (t : ℕ) : Prop :=
  T_cvg < t ∧ |Z_seq t - windowTrailingAvg Z_seq T_cvg t| ≤ eps
theorem msaWindowConverged_def (Z_seq : ℕ → ℝ) (T_cvg : ℕ) (eps : ℝ) (t : ℕ) :
    msaWindowConverged Z_seq T_cvg eps t =
      (T_cvg < t ∧ |Z_seq t - windowTrailingAvg Z_seq T_cvg t| ≤ eps) := by rfl
@[simp, grind =] theorem msaWindowConverged_iff {Z_seq : ℕ → ℝ} {T_cvg : ℕ} {eps : ℝ} {t : ℕ} :
    msaWindowConverged Z_seq T_cvg eps t ↔
      T_cvg < t ∧ |Z_seq t - windowTrailingAvg Z_seq T_cvg t| ≤ eps := by rfl

/-- Equivalence between `msaWindowConverged` and the negation of the `doWhile` condition. -/
theorem msaWindowConverged_iff_not_continue (Z_seq : ℕ → ℝ) (T_cvg : ℕ) (eps : ℝ) (t : ℕ) :
    msaWindowConverged Z_seq T_cvg eps t ↔
      ¬ (t ≤ T_cvg ∨ eps < |Z_seq t - windowTrailingAvg Z_seq T_cvg t|) := by
  rw [msaWindowConverged_iff, not_or, not_le, not_lt]

/-- If `Z_seq` converges to `Z_lim`, `1 ≤ T_cvg`, and `0 < eps`, `msaWindowConverged` holds
eventually. -/
theorem eventually_msaWindowConverged_of_tendsto {Z_seq : ℕ → ℝ} {Z_lim : ℝ} {T_cvg : ℕ}
    {eps : ℝ} (hZ : Filter.Tendsto Z_seq Filter.atTop (nhds Z_lim)) (hT : 1 ≤ T_cvg)
    (heps : 0 < eps) : ∀ᶠ t in Filter.atTop, msaWindowConverged Z_seq T_cvg eps t := by
  rw [Metric.tendsto_atTop] at hZ; rcases hZ (eps / 2) (half_pos heps) with ⟨N, hN⟩
  rw [Filter.eventually_atTop]; refine ⟨N + T_cvg + 1, fun t ht ↦ ⟨by omega, ?_⟩⟩
  have hT_pos : (0 : ℝ) < T_cvg := Nat.cast_pos.mpr (by omega)
  have hcard : (Finset.Ico (t - T_cvg) t).card = T_cvg := by rw [Nat.card_Ico]; omega
  have hconst : (1 / (T_cvg : ℝ)) * ∑ _t' ∈ Finset.Ico (t - T_cvg) t, Z_lim = Z_lim := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hT_pos.ne']
  have hrewrite : Z_seq t - windowTrailingAvg Z_seq T_cvg t = (Z_seq t - Z_lim) +
      (1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, (Z_lim - Z_seq t') := by
    rw [windowTrailingAvg_def, Finset.sum_sub_distrib, mul_sub, hconst]; ring
  have hterm1 : |Z_seq t - Z_lim| ≤ eps / 2 := (Real.dist_eq (Z_seq t) Z_lim ▸ hN t (by omega)).le
  have hterm2 :
      ∑ t' ∈ Finset.Ico (t - T_cvg) t, |Z_lim - Z_seq t'| ≤ (T_cvg : ℝ) * (eps / 2) := by
    calc ∑ t' ∈ Finset.Ico (t - T_cvg) t, |Z_lim - Z_seq t'|
        ≤ ∑ _t' ∈ Finset.Ico (t - T_cvg) t, (eps / 2) :=
          Finset.sum_le_sum fun t' ht' ↦ by
            rw [abs_sub_comm]
            exact (Real.dist_eq (Z_seq t') Z_lim ▸
              hN t' (by have := (Finset.mem_Ico.mp ht').1; omega)).le
      _ = (T_cvg : ℝ) * (eps / 2) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hscaled : (1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, |Z_lim - Z_seq t'| ≤
      eps / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hterm2 (one_div_nonneg.mpr hT_pos.le)
    have hcancel : (1 / (T_cvg : ℝ)) * ((T_cvg : ℝ) * (eps / 2)) = eps / 2 := by
      rw [one_div, inv_mul_cancel_left₀ hT_pos.ne']
    linarith
  rw [hrewrite]
  calc |(Z_seq t - Z_lim) +
          (1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, (Z_lim - Z_seq t')|
      ≤ |Z_seq t - Z_lim| +
          |(1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, (Z_lim - Z_seq t')| :=
        abs_add_le _ _
    _ ≤ eps / 2 + (1 / (T_cvg : ℝ)) * ∑ t' ∈ Finset.Ico (t - T_cvg) t, |Z_lim - Z_seq t'| := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
        exact add_le_add hterm1
          (mul_le_mul_of_nonneg_left
            (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hT_pos.le))
    _ ≤ eps := by linarith

/-- Termination existence when `Z_seq` converges to `Z_lim`, `1 ≤ T_cvg`, and `0 < eps`. -/
theorem exists_msaWindowConverged_of_tendsto {Z_seq : ℕ → ℝ} {Z_lim : ℝ} {T_cvg : ℕ}
    {eps : ℝ} (hZ : Filter.Tendsto Z_seq Filter.atTop (nhds Z_lim)) (hT : 1 ≤ T_cvg)
    (heps : 0 < eps) : ∃ t, msaWindowConverged Z_seq T_cvg eps t :=
  (eventually_msaWindowConverged_of_tendsto hZ hT heps).exists

/-- Best-iterate index `t* ∈ [t - T_cvg, t]` minimizing `Z_seq` over `{t - T_cvg, ..., t}`. -/
noncomputable def bestWindowIndex (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) : ℕ :=
  (Finset.exists_min_image (Finset.Icc (t - T_cvg) t) Z_seq
    (Finset.nonempty_Icc.mpr (Nat.sub_le t T_cvg))).choose
theorem bestWindowIndex_def (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) :
    bestWindowIndex Z_seq T_cvg t =
      (Finset.exists_min_image (Finset.Icc (t - T_cvg) t) Z_seq
        (Finset.nonempty_Icc.mpr (Nat.sub_le t T_cvg))).choose := by rfl

/-- Path-share profile `p^{(t*)}` at `bestWindowIndex Z_seq T_cvg t`. -/
noncomputable def bestWindowShares {ι : Type*} (Z_seq : ℕ → ℝ) (p_seq : ℕ → ι → ℝ)
    (T_cvg t : ℕ) : ι → ℝ := p_seq (bestWindowIndex Z_seq T_cvg t)
theorem bestWindowShares_def {ι : Type*} (Z_seq : ℕ → ℝ) (p_seq : ℕ → ι → ℝ) (T_cvg t : ℕ) :
    bestWindowShares Z_seq p_seq T_cvg t = p_seq (bestWindowIndex Z_seq T_cvg t) := by rfl
@[simp, grind =] theorem bestWindowShares_apply {ι : Type*} (Z_seq : ℕ → ℝ) (p_seq : ℕ → ι → ℝ)
    (T_cvg t : ℕ) (i : ι) :
    bestWindowShares Z_seq p_seq T_cvg t i = p_seq (bestWindowIndex Z_seq T_cvg t) i := by rfl

/-- `bestWindowIndex Z_seq T_cvg t` belongs to `Finset.Icc (t - T_cvg) t`. -/
theorem bestWindowIndex_mem_Icc (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) :
    bestWindowIndex Z_seq T_cvg t ∈ Finset.Icc (t - T_cvg) t :=
  (Finset.exists_min_image (Finset.Icc (t - T_cvg) t) Z_seq
    (Finset.nonempty_Icc.mpr (Nat.sub_le t T_cvg))).choose_spec.1

/-- `bestWindowIndex Z_seq T_cvg t` achieves `≤ Z_seq t'` across `Finset.Icc (t - T_cvg) t`. -/
theorem Z_seq_bestWindowIndex_le (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) {t' : ℕ}
    (ht' : t' ∈ Finset.Icc (t - T_cvg) t) :
    Z_seq (bestWindowIndex Z_seq T_cvg t) ≤ Z_seq t' :=
  (Finset.exists_min_image (Finset.Icc (t - T_cvg) t) Z_seq
    (Finset.nonempty_Icc.mpr (Nat.sub_le t T_cvg))).choose_spec.2 t' ht'

/-- In particular, `Z_seq (bestWindowIndex Z_seq T_cvg t) ≤ Z_seq t`. -/
theorem Z_seq_bestWindowIndex_le_Z_seq_self (Z_seq : ℕ → ℝ) (T_cvg t : ℕ) :
    Z_seq (bestWindowIndex Z_seq T_cvg t) ≤ Z_seq t :=
  Z_seq_bestWindowIndex_le Z_seq T_cvg t (Finset.mem_Icc.mpr ⟨Nat.sub_le t T_cvg, le_rfl⟩)

/-- When `1 ≤ T_cvg` and `T_cvg ≤ t`, `Z_seq (bestWindowIndex ...)` is at most the window avg. -/
theorem Z_seq_bestWindowIndex_le_windowTrailingAvg (Z_seq : ℕ → ℝ) {T_cvg t : ℕ}
    (hT : 1 ≤ T_cvg) (ht : T_cvg ≤ t) :
    Z_seq (bestWindowIndex Z_seq T_cvg t) ≤ windowTrailingAvg Z_seq T_cvg t := by
  have hT_pos : (0 : ℝ) < T_cvg := Nat.cast_pos.mpr (by omega)
  have hcard : (Finset.Ico (t - T_cvg) t).card = T_cvg := by rw [Nat.card_Ico]; omega
  rw [windowTrailingAvg_def, one_div, le_inv_mul_iff₀ hT_pos]
  calc (T_cvg : ℝ) * Z_seq (bestWindowIndex Z_seq T_cvg t)
      = ∑ _t' ∈ Finset.Ico (t - T_cvg) t, Z_seq (bestWindowIndex Z_seq T_cvg t) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ t' ∈ Finset.Ico (t - T_cvg) t, Z_seq t' :=
        Finset.sum_le_sum fun t' ht' ↦
          Z_seq_bestWindowIndex_le Z_seq T_cvg t (Finset.Ico_subset_Icc_self ht')

/-- `bestWindowShares` preserves `ValidPathShares R` when all iterates in the window are valid. -/
theorem validPathShares_bestWindowShares {H_idx K_idx : Type*} {R : K_idx → Type*}
    [∀ k, Fintype (R k)] (Z_seq : ℕ → ℝ) {p_seq : ℕ → PathIndex H_idx K_idx R → ℝ}
    (T_cvg t : ℕ) (hp : ∀ t' ∈ Finset.Icc (t - T_cvg) t, ValidPathShares R (p_seq t')) :
    ValidPathShares R (bestWindowShares Z_seq p_seq T_cvg t) :=
  hp (bestWindowIndex Z_seq T_cvg t) (bestWindowIndex_mem_Icc Z_seq T_cvg t)

section OverallAlgorithm
variable {H_idx K_idx : Type*} {R : K_idx → Type*}
  (simFOA : (H_idx × K_idx → ℝ) → (PathIndex H_idx K_idx R → ℝ) →
    ℝ × (PathIndex H_idx K_idx R → ℝ))
  (solveRC : ℝ → (PathIndex H_idx K_idx R → ℝ) → (PathIndex H_idx K_idx R → ℝ))
  (solveWD : (PathIndex H_idx K_idx R → ℝ) → (PathIndex H_idx K_idx R → ℝ) → (H_idx × K_idx → ℝ))

/-- One iteration of the overall robust optimal flow solution procedure, passing the updated
marginal-cost vector `β = zb.2` and MSA iterate `pNext` to `[WD]` (`solveWD zb.2 pNext`). -/
noncomputable def algOverallStep (t : ℕ)
    (pd : (PathIndex H_idx K_idx R → ℝ) × (H_idx × K_idx → ℝ)) :
    (PathIndex H_idx K_idx R → ℝ) × (H_idx × K_idx → ℝ) :=
  let zb := simFOA pd.2 pd.1
  let pNext := msaStep t pd.1 (solveRC zb.1 zb.2)
  (pNext, solveWD zb.2 pNext)
theorem algOverallStep_def (t : ℕ) (pd : (PathIndex H_idx K_idx R → ℝ) × (H_idx × K_idx → ℝ)) :
    algOverallStep simFOA solveRC solveWD t pd =
      let zb := simFOA pd.2 pd.1
      let pNext := msaStep t pd.1 (solveRC zb.1 zb.2)
      (pNext, solveWD zb.2 pNext) := by rfl

/-- Full coupled `(p^{(t)}, d^{(t)})` trace of the iterative robust optimal flow algorithm. -/
noncomputable def algOverallTrace (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ) :
    ℕ → (PathIndex H_idx K_idx R → ℝ) × (H_idx × K_idx → ℝ)
  | 0 => (p0, d0)
  | t + 1 => algOverallStep simFOA solveRC solveWD t (algOverallTrace p0 d0 t)
@[simp, grind =] theorem algOverallTrace_zero
    (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ) :
    algOverallTrace simFOA solveRC solveWD p0 d0 0 = (p0, d0) := by rfl
theorem algOverallTrace_succ (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ)
    (t : ℕ) : algOverallTrace simFOA solveRC solveWD p0 d0 (t + 1) =
      algOverallStep simFOA solveRC solveWD t
        (algOverallTrace simFOA solveRC solveWD p0 d0 t) := by rfl

/-- System travel time sequence `Z(f̃)^{(t)}` along `algOverallTrace`. -/
noncomputable def algOverallObjSeq (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ)
    (t : ℕ) : ℝ :=
  (simFOA (algOverallTrace simFOA solveRC solveWD p0 d0 t).2
    (algOverallTrace simFOA solveRC solveWD p0 d0 t).1).1
theorem algOverallObjSeq_def (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ)
    (t : ℕ) : algOverallObjSeq simFOA solveRC solveWD p0 d0 t =
      (simFOA (algOverallTrace simFOA solveRC solveWD p0 d0 t).2
        (algOverallTrace simFOA solveRC solveWD p0 d0 t).1).1 := by rfl

/-- Returned path-share profile `p^{(t*)}` upon termination at step `t` with window `T_cvg`. -/
noncomputable def algOverallOutput (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ)
    (T_cvg t : ℕ) : PathIndex H_idx K_idx R → ℝ :=
  bestWindowShares (algOverallObjSeq simFOA solveRC solveWD p0 d0)
    (fun s ↦ (algOverallTrace simFOA solveRC solveWD p0 d0 s).1) T_cvg t
theorem algOverallOutput_def (p0 : PathIndex H_idx K_idx R → ℝ) (d0 : H_idx × K_idx → ℝ)
    (T_cvg t : ℕ) : algOverallOutput simFOA solveRC solveWD p0 d0 T_cvg t =
      bestWindowShares (algOverallObjSeq simFOA solveRC solveWD p0 d0)
        (fun s ↦ (algOverallTrace simFOA solveRC solveWD p0 d0 s).1) T_cvg t := by rfl

variable {solveRC} in
/-- Every iterate `(algOverallTrace ... t).1` satisfies `ValidPathShares R`. -/
theorem validPathShares_algOverallTrace [∀ k, Fintype (R k)]
    {p0 : PathIndex H_idx K_idx R → ℝ} (d0 : H_idx × K_idx → ℝ)
    (hp0 : ValidPathShares R p0) (hRC : ∀ Z β, ValidPathShares R (solveRC Z β)) (t : ℕ) :
    ValidPathShares R (algOverallTrace simFOA solveRC solveWD p0 d0 t).1 := by
  induction t with
  | zero => exact hp0
  | succ t ih => exact ih.msaStep (hRC _ _) t

variable {solveRC} in
/-- The returned best-window iterate `algOverallOutput ... T_cvg t` satisfies `ValidPathShares`. -/
theorem validPathShares_algOverallOutput [∀ k, Fintype (R k)]
    {p0 : PathIndex H_idx K_idx R → ℝ} (d0 : H_idx × K_idx → ℝ)
    (hp0 : ValidPathShares R p0) (hRC : ∀ Z β, ValidPathShares R (solveRC Z β)) (T_cvg t : ℕ) :
    ValidPathShares R (algOverallOutput simFOA solveRC solveWD p0 d0 T_cvg t) :=
  validPathShares_bestWindowShares _ T_cvg t fun s _ ↦
    validPathShares_algOverallTrace simFOA solveWD d0 hp0 hRC s

/-- First-termination stopping time of the `do ... while` loop in the overall iterative solution
procedure, defined as the least iteration `t` satisfying `msaWindowConverged`. -/
noncomputable def algOverallStoppingTime (p0 : PathIndex H_idx K_idx R → ℝ)
    (d0 : H_idx × K_idx → ℝ) (T_cvg : ℕ) (eps : ℝ)
    (hex : ∃ t, msaWindowConverged (algOverallObjSeq simFOA solveRC solveWD p0 d0) T_cvg eps t) :
    ℕ := by classical exact Nat.find hex

variable {simFOA solveRC solveWD} in
/-- At `algOverallStoppingTime`, the trailing-window convergence criterion holds. -/
theorem msaWindowConverged_algOverallStoppingTime {p0 : PathIndex H_idx K_idx R → ℝ}
    {d0 : H_idx × K_idx → ℝ} {T_cvg : ℕ} {eps : ℝ}
    (hex : ∃ t, msaWindowConverged (algOverallObjSeq simFOA solveRC solveWD p0 d0) T_cvg eps t) :
    msaWindowConverged (algOverallObjSeq simFOA solveRC solveWD p0 d0) T_cvg eps
      (algOverallStoppingTime simFOA solveRC solveWD p0 d0 T_cvg eps hex) := by
  unfold algOverallStoppingTime; classical exact Nat.find_spec hex

variable {simFOA solveRC solveWD} in
/-- Minimality of `algOverallStoppingTime`: no strictly earlier iteration converges. -/
theorem not_msaWindowConverged_of_lt_algOverallStoppingTime {p0 : PathIndex H_idx K_idx R → ℝ}
    {d0 : H_idx × K_idx → ℝ} {T_cvg : ℕ} {eps : ℝ}
    (hex : ∃ t, msaWindowConverged (algOverallObjSeq simFOA solveRC solveWD p0 d0) T_cvg eps t)
    {s : ℕ} (hs : s < algOverallStoppingTime simFOA solveRC solveWD p0 d0 T_cvg eps hex) :
    ¬ msaWindowConverged (algOverallObjSeq simFOA solveRC solveWD p0 d0) T_cvg eps s := by
  unfold algOverallStoppingTime at hs; classical exact Nat.find_min hex hs

variable {simFOA solveRC solveWD} in
/-- Because `T_cvg < t` in `msaWindowConverged`, `algOverallStoppingTime` is strictly positive. -/
theorem pos_algOverallStoppingTime {p0 : PathIndex H_idx K_idx R → ℝ}
    {d0 : H_idx × K_idx → ℝ} {T_cvg : ℕ} {eps : ℝ}
    (hex : ∃ t, msaWindowConverged (algOverallObjSeq simFOA solveRC solveWD p0 d0) T_cvg eps t) :
    0 < algOverallStoppingTime simFOA solveRC solveWD p0 d0 T_cvg eps hex :=
  (Nat.zero_le T_cvg).trans_lt (msaWindowConverged_algOverallStoppingTime hex).1
end OverallAlgorithm

/-! ### 3. Randomized single-path recommendation deployment -/

section RandomizedRecommendation
open scoped ENNReal

/-- Number of passengers among `n` travelers assigned to route `r` under joint realization `ω`. -/
def realizedRouteCount {α : Type*} [DecidableEq α] {n : ℕ} (r : α) (ω : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ω i = r).card
theorem realizedRouteCount_def {α : Type*} [DecidableEq α] {n : ℕ} (r : α) (ω : Fin n → α) :
    realizedRouteCount r ω = (Finset.univ.filter fun i : Fin n ↦ ω i = r).card := by rfl

section FiniteRoutes
variable {H_idx K_idx : Type*} {R : K_idx → Type*} [∀ k, Fintype (R k)]

/-- Discrete `PMF (R k)` recommending single route `r` with probability `p ⟨(h, k), r⟩`. -/
noncomputable def recommendationPMF {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) : PMF (R k) :=
  PMF.ofFintype (fun r : R k ↦ ENNReal.ofReal (p ⟨(h, k), r⟩)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hp.nonneg ⟨(h, k), r⟩,
      hp.sum_eq_one h k, ENNReal.ofReal_one]
@[simp, grind =] theorem recommendationPMF_apply {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) (r : R k) :
    recommendationPMF hp h k r = ENNReal.ofReal (p ⟨(h, k), r⟩) := by simp [recommendationPMF]
@[grind =] theorem toReal_recommendationPMF_apply {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) (r : R k) :
    (recommendationPMF hp h k r).toReal = p ⟨(h, k), r⟩ :=
  ENNReal.toReal_ofReal (hp.nonneg ⟨(h, k), r⟩)

/-- Expected single-passenger indicator mass of route `r` under `recommendationPMF hp h k`. -/
theorem sum_recommendationPMF_indicator_eq {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) [DecidableEq (R k)] (r : R k) :
    (∑ r' : R k, (recommendationPMF hp h k r').toReal * (if r' = r then (1 : ℝ) else 0)) =
      p ⟨(h, k), r⟩ := by simp_rw [toReal_recommendationPMF_apply]; simp

/-- Bochner-integral expectation of the route-`r` indicator under `recommendationPMF`. -/
theorem integral_recommendationPMF_indicator_eq {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) [DecidableEq (R k)]
    [MeasurableSpace (R k)] [MeasurableSingletonClass (R k)] (r : R k) :
    (∫ r', (if r' = r then (1 : ℝ) else 0) ∂(recommendationPMF hp h k).toMeasure) =
      p ⟨(h, k), r⟩ := by
  rw [PMF.integral_eq_sum]; simpa [smul_eq_mul] using sum_recommendationPMF_indicator_eq hp h k r

/-- Joint `PMF (Fin n → R k)` for `n` independent compliant passengers at `(h, k)`. -/
noncomputable def iidRecommendationPMF {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) (n : ℕ) : PMF (Fin n → R k) :=
  PMF.ofFintype (fun ω : Fin n → R k ↦ ∏ i : Fin n, recommendationPMF hp h k (ω i)) <| by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun _ _ ↦
      (tsum_fintype _).symm.trans (recommendationPMF hp h k).tsum_coe
@[simp, grind =] theorem iidRecommendationPMF_apply {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) (n : ℕ) (ω : Fin n → R k) :
    iidRecommendationPMF hp h k n ω = ∏ i : Fin n, recommendationPMF hp h k (ω i) := by
  simp [iidRecommendationPMF]
@[grind =] theorem toReal_iidRecommendationPMF_apply {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) (n : ℕ) (ω : Fin n → R k) :
    (iidRecommendationPMF hp h k n ω).toReal = ∏ i : Fin n, p ⟨(h, k), ω i⟩ := by
  rw [iidRecommendationPMF_apply, ENNReal.toReal_prod]; simp_rw [toReal_recommendationPMF_apply]

/-- Expected passenger count assigned to route `r : R k` across `n` independent travelers. -/
theorem sum_iidRecommendationPMF_realizedRouteCount_eq {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) [DecidableEq (R k)] (n : ℕ) (r : R k) :
    (∑ ω : Fin n → R k,
        (iidRecommendationPMF hp h k n ω).toReal * (realizedRouteCount r ω : ℝ)) =
      flowOfShares (fun _ ↦ (n : ℝ)) p ⟨(h, k), r⟩ := by
  have hcount : ∀ ω : Fin n → R k,
      (realizedRouteCount r ω : ℝ) = ∑ i₀ : Fin n, if ω i₀ = r then (1 : ℝ) else 0 := fun ω ↦ by
    simp [realizedRouteCount]
  simp_rw [toReal_iidRecommendationPMF_apply, hcount, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ i₀ : Fin n,
      (∑ ω : Fin n → R k, (∏ i : Fin n, p ⟨(h, k), ω i⟩) * (if ω i₀ = r then 1 else 0)) =
        p ⟨(h, k), r⟩ := fun i₀ ↦ by
    let g : Fin n → R k → ℝ := fun i r' ↦
      if i = i₀ then (if r' = r then p ⟨(h, k), r'⟩ else 0) else p ⟨(h, k), r'⟩
    have hprod_eq : ∀ ω : Fin n → R k,
        (∏ i : Fin n, p ⟨(h, k), ω i⟩) * (if ω i₀ = r then 1 else 0) = ∏ i : Fin n, g i (ω i) := by
      intro ω
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ p ⟨(h, k), ω i⟩) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (ω i)) (Finset.mem_univ i₀)]
      have herase : ∏ i ∈ Finset.univ.erase i₀, p ⟨(h, k), ω i⟩ =
          ∏ i ∈ Finset.univ.erase i₀, g i (ω i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi]
      rw [herase]; by_cases hω : ω i₀ = r <;> simp [g, hω]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ r' : R k, g i r') (Finset.mem_univ i₀)]
    have hi₀ : ∑ r' : R k, g i₀ r' = p ⟨(h, k), r⟩ := by simp [g]
    have hrest : ∏ i ∈ Finset.univ.erase i₀, (∑ r' : R k, g i r') = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [g, Finset.ne_of_mem_erase hi, hp.sum_eq_one h k]
    rw [hi₀, hrest, mul_one]
  simp_rw [hinner]; simp [flowOfShares_apply]

/-- Scalar product form `(n : ℝ) * p ⟨(h, k), r⟩` of expected passenger count on route `r`. -/
theorem sum_iidRecommendationPMF_realizedRouteCount_eq_mul {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) [DecidableEq (R k)] (n : ℕ) (r : R k) :
    (∑ ω : Fin n → R k,
        (iidRecommendationPMF hp h k n ω).toReal * (realizedRouteCount r ω : ℝ)) =
      (n : ℝ) * p ⟨(h, k), r⟩ := by
  rw [sum_iidRecommendationPMF_realizedRouteCount_eq, flowOfShares_apply]

/-- Bochner-integral form of expected realized route flow over `n` independent passengers. -/
theorem integral_iidRecommendationPMF_realizedRouteCount_eq {p : PathIndex H_idx K_idx R → ℝ}
    (hp : ValidPathShares R p) (h : H_idx) (k : K_idx) [DecidableEq (R k)]
    [MeasurableSpace (R k)] [MeasurableSingletonClass (R k)] (n : ℕ) (r : R k) :
    (∫ ω, (realizedRouteCount r ω : ℝ) ∂(iidRecommendationPMF hp h k n).toMeasure) =
      flowOfShares (fun _ ↦ (n : ℝ)) p ⟨(h, k), r⟩ := by
  rw [PMF.integral_eq_sum]
  simpa [smul_eq_mul] using sum_iidRecommendationPMF_realizedRouteCount_eq hp h k n r
end FiniteRoutes
end RandomizedRecommendation
end MSAConvergence

end Papers.arxiv_2201_01437
