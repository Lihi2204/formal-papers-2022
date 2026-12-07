module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v2), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.AverageCostMdp
public import Papers.arxiv_2204_14123.ThresholdPerformance
public import Papers.arxiv_2204_14123.ThresholdOptimality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

/-!
# Optimal Threshold Synthesis, Linear Cost Example, and Theorem 1 / Lemma 4 Refinements

This module completes the formalization of `arXiv:2204.14123v2` by uniting Theorem 1
(`AverageCostMdp.lean`), Theorem 2 (`ThresholdPerformance.lean`), and unimodality
(`ThresholdOptimality.lean`):

1. **Corollary 1 (`lemma:opt_threshold`, Eq. (14))**: end-to-end optimality of
   `thresholdPolicy tauStar` over all online policies `Π`
   (`avgOptGain_eq_min_thresholdAvgCostFormula`, `cor_opt_threshold_overall_optimal`,
   `cor_opt_threshold_overall_optimal_of_one_le`, `cor_opt_threshold_canonical_realExt`).
2. **Example 1 (`example:linear`, Eq. (15)) and Section VII Benchmark**: end-to-end linear-cost
   threshold optimality (`linear_opt_threshold_overall_optimal`,
   `linear_opt_threshold_overall_optimal_of_half_le`) and the numerical benchmark `λ = 0.1`,
   `p = 100` (`section7_linear_benchmark`).
3. **Lemma 4 Full Limit & Theorem 1 Refinements**: unconditional convergence
   `(1 - α) * C_α(1) → g^*` as `α → 1⁻` (`tendsto_one_sub_alpha_mul_discountedValueFn`),
   `liminf` optimality over arbitrary `IsOnlinePolicy` without limit-existence assumptions
   (`avgOptGain_le_liminf_ereal_of_isOnlinePolicy`, `avgOptGain_le_liminf_of_isOnlinePolicy`), and
   product-measure randomized policy optimality under joint integrability
   (`thm_exi_opt_avg_mdp_randomized_prod`).
4. **Unconditional Non-Vacuity Witnesses**: concrete witness theorems
   (`nonvacuity_guidelines_and_policies`, `nonvacuity_mdp_and_threshold_optimality`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_14123

open BoundedContinuousFunction MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

/-! ### Private Lower-Bound Helpers for Arbitrary Online Policies -/

private theorem preAoi_online_geometric_congr' {π : Policy} (hπ : IsOnlinePolicy π)
    {ξ₁ ξ₂ : ℕ → ℕ} {j : ℕ} (h : ∀ i < j, ξ₁ i = ξ₂ i) :
    preAoi (π (geometricInterarrivalStream ξ₁)) ((geometricInterarrivalStream ξ₁).r j) =
      preAoi (π (geometricInterarrivalStream ξ₂)) ((geometricInterarrivalStream ξ₂).r j) := by
  have hr : (geometricInterarrivalStream ξ₁).r j = (geometricInterarrivalStream ξ₂).r j := by
    simp only [geometricInterarrivalStream_r]
    exact interarrivalTime_congr h
  rw [← hr]
  cases j with
  | zero => simp
  | succ m =>
    have hrpos : 1 ≤ (geometricInterarrivalStream ξ₁).r (m + 1) :=
      (geometricInterarrivalStream ξ₁).one_le_r (Nat.succ_pos m)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hrpos
    rw [ht]
    refine preAoi_congr (fun s hs ↦
      isOnlinePolicy_geometric_congr hπ h (by rw [← geometricInterarrivalStream_r, ht]; omega))

private theorem integral_h_preAoi_r_mem_Icc'
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {p : ℝ} {h : ℕ → ℝ}
    (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p)
    {π : Policy} (hπ_on : IsOnlinePolicy π) {j : ℕ} (hj : 1 ≤ j) :
    ∫ ξ, h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r j))
      ∂(bernoulliArrivalMeasure lam h0.le h1) ∈ Set.Icc 0 p := by
  let P := bernoulliArrivalMeasure lam h0.le h1
  let restrictJ : (ℕ → ℕ) → (Fin j → ℕ) := fun ξ i ↦ ξ i.1
  let evalJ : (Fin j → ℕ) → ℝ := fun u ↦
    let ξu : ℕ → ℕ := fun i ↦ if hi : i < j then u ⟨i, hi⟩ else 0
    h (preAoi (π (geometricInterarrivalStream ξu)) ((geometricInterarrivalStream ξu).r j))
  have heq : (fun ξ : ℕ → ℕ ↦
      h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r j))) =
      evalJ ∘ restrictJ := by
    funext ξ
    exact congrArg h (preAoi_online_geometric_congr' hπ_on (fun i hi ↦ by simp [restrictJ, hi]))
  have hm : Measurable (fun ξ : ℕ → ℕ ↦
      h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r j))) := by
    rw [heq]
    exact Measurable.of_discrete.comp (measurable_pi_iff.2 (fun i ↦ measurable_pi_apply i.1))
  have hint : Integrable (fun ξ : ℕ → ℕ ↦
      h (preAoi (π (geometricInterarrivalStream ξ)) ((geometricInterarrivalStream ξ).r j))) P := by
    refine Integrable.of_bound hm.aestronglyMeasurable p (Filter.Eventually.of_forall ?_)
    intro ξ
    have hp_nn : 0 ≤ p := (hpos 1 le_rfl).1.trans (hpos 1 le_rfl).2
    have hmem := hpos _ (one_le_preAoi_r (π (geometricInterarrivalStream ξ))
      (geometricInterarrivalStream ξ) hj)
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hmem.1, hp_nn], hmem.2⟩
  refine ⟨integral_nonneg (fun ξ ↦ (hpos _ (one_le_preAoi_r (π (geometricInterarrivalStream ξ))
      (geometricInterarrivalStream ξ) hj)).1), ?_⟩
  exact (integral_mono hint (integrable_const p) (fun ξ ↦
    (hpos _ (one_le_preAoi_r (π (geometricInterarrivalStream ξ))
      (geometricInterarrivalStream ξ) hj)).2)).trans (by simp [probReal_univ])

private theorem avgOptGain_sub_div_le_bernoulliExpectedAvgCostN_of_isOnline
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π) {N : ℕ} (hN : 1 ≤ N)
    (hint : Integrable
      (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0.le h1)) :
    avgOptGain f p lam h0 h1 hf0 hf_mono hp - p / (N : ℝ) ≤
      bernoulliExpectedAvgCostN lam h0.le h1 f p π N := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  obtain ⟨π', hπ'_on, hπ'_cap, hπ'_cost, _, _⟩ :=
    online_capped_reactive_policy_sufficient.{0} hf0 hf_mono hp hπ
  have hpos : ∀ s, 1 ≤ s → avgRelValue f p lam h0 h1 hf0 hf_mono hp s ∈ Set.Icc 0 p :=
    fun s hs ↦ avgRelValue_mem_Icc f p lam h0 h1 hf0 hf_mono hp hs
  have hge := bernoulliExpectedTotalCost_ge_of_avgBellman h0 h1 hf0 hf_mono hp hpos
    (avgBellmanEq_avgOptGain_avgRelValue f p lam h0 h1 hf0 hf_mono hp) hπ'_on hπ'_cap N
  have h1m := integral_h_preAoi_r_mem_Icc' h0 h1 hpos hπ'_on le_rfl
  have hNm := integral_h_preAoi_r_mem_Icc' h0 h1 hpos hπ'_on (by omega : 1 ≤ N + 1)
  have htot : (N : ℝ) * gStar - p ≤ bernoulliExpectedTotalCost lam h0.le h1 f p π' N := by
    linarith [h1m.1, hNm.2]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle' : gStar - p / (N : ℝ) ≤ bernoulliExpectedAvgCostN lam h0.le h1 f p π' N := by
    rw [bernoulliExpectedAvgCostN_def]
    calc
      gStar - p / (N : ℝ) = ((N : ℝ) * gStar - p) / (N : ℝ) := by
        rw [sub_div, mul_div_cancel_left₀ gStar hNpos.ne']
      _ ≤ bernoulliExpectedTotalCost lam h0.le h1 f p π' N / (N : ℝ) :=
        div_le_div_of_nonneg_right htot hNpos.le
  exact hle'.trans (bernoulliExpectedAvgCostN_le_of_pointwise lam h0.le h1 N
    (integrable_totalCost_of_isOnline_isCappedReactive lam h0.le h1 hf0 hf_nn hp hπ'_on hπ'_cap N)
    hint (fun req ↦ hπ'_cost req N))

/-! ### Section VI-B: Corollary 1 (`lemma:opt_threshold`, Eq. (14)) End-to-End -/

/-- Any positive integer threshold `tauStar ≥ 1` minimizing `thresholdAvgCostFormula f p lam`
attains the MDP optimal average cost `avgOptGain f p lam`. -/
theorem avgOptGain_eq_min_thresholdAvgCostFormula
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (h_reach : ∃ d : ℕ, p ≤ f d) {tauStar : ℕ} (htauStar : 1 ≤ tauStar)
    (hmin : ∀ tau ≥ 1,
      thresholdAvgCostFormula f p lam tauStar ≤ thresholdAvgCostFormula f p lam tau) :
    thresholdAvgCostFormula f p lam tauStar =
      avgOptGain f p lam h0 h1 hf0 hf_mono hp := by
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  obtain ⟨tau₀, g₀, htau₀, _, _, _, _, _, hcost₀, hopt₀⟩ :=
    exists_optimal_threshold_policy_of_p_le_f f p lam h0 h1 hf0 hf_mono hp h_reach
  obtain ⟨hπ_on, _, hcost_ext, hopt_ext⟩ :=
    hasBernoulliLongTermAvgCost_optimal_extendedThreshold f p lam h0 h1 hf0 hf_mono hp
  have hg₀_eq_formula : g₀ = thresholdAvgCostFormula f p lam tau₀ :=
    tendsto_nhds_unique ((hasBernoulliLongTermAvgCost_iff ..).1 hcost₀).2
      ((hasBernoulliLongTermAvgCost_iff ..).1
        (hasBernoulliLongTermAvgCost_thresholdPolicy h0 h1 hf0 htau₀)).2
  have hg₀_eq_gStar : g₀ = gStar :=
    le_antisymm (hopt₀ _ gStar hπ_on hcost_ext)
      (hopt_ext (thresholdPolicy tau₀) g₀ (isOnlinePolicy_thresholdPolicy tau₀) hcost₀)
  have hle : thresholdAvgCostFormula f p lam tauStar ≤ gStar := by
    rw [← hg₀_eq_gStar, hg₀_eq_formula]
    exact hmin tau₀ htau₀
  have hge : gStar ≤ thresholdAvgCostFormula f p lam tauStar :=
    hopt_ext (thresholdPolicy tauStar) (thresholdAvgCostFormula f p lam tauStar)
      (isOnlinePolicy_thresholdPolicy tauStar)
      (hasBernoulliLongTermAvgCost_thresholdPolicy h0 h1 hf0 htauStar)
  exact le_antisymm hle hge

/-- **Corollary 1 (`lemma:opt_threshold`, Eq. (14))**: given any unimodal real extension `g`
agreeing with `thresholdAvgCostFormula f p lam` on positive integers, `thresholdPolicy tauStar`
for `tauStar ∈ {max 1 ⌊τ'⌋₊, ⌈τ'⌉₊}` achieves its closed-form long-term average expected cost
and is optimal among all online policies `Π`. -/
theorem cor_opt_threshold_overall_optimal
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (h_reach : ∃ d : ℕ, p ≤ f d) {g : ℝ → ℝ}
    (heq : ∀ tau : ℕ, 1 ≤ tau → g tau = thresholdAvgCostFormula f p lam tau)
    {tau' : ℝ} (htau'_pos : 0 < tau')
    (hanti : AntitoneOn g (Set.Ioc 0 tau'))
    (hmono : MonotoneOn g (Set.Ici tau')) :
    ∃ tauStar ∈ ({max 1 ⌊tau'⌋₊, ⌈tau'⌉₊} : Set ℕ),
      1 ≤ tauStar ∧ IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 f p (thresholdPolicy tauStar)
        (thresholdAvgCostFormula f p lam tauStar) ∧
      ∀ (π : Policy) (c : ℝ), IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
        thresholdAvgCostFormula f p lam tauStar ≤ c := by
  obtain ⟨tauStar, hmem, htau1, hmin⟩ :=
    opt_threshold_of_unimodal_ext heq htau'_pos hanti hmono
  have hgain := avgOptGain_eq_min_thresholdAvgCostFormula h0 h1 hf0 hf_mono hp h_reach htau1 hmin
  obtain ⟨_, _, _, hopt⟩ :=
    hasBernoulliLongTermAvgCost_optimal_extendedThreshold f p lam h0 h1 hf0 hf_mono hp
  refine ⟨tauStar, hmem, htau1, isOnlinePolicy_thresholdPolicy tauStar,
    isThresholdPolicy_thresholdPolicy tauStar,
    hasBernoulliLongTermAvgCost_thresholdPolicy h0 h1 hf0 htau1, fun π c hπ hc ↦ ?_⟩
  rw [hgain]
  exact hopt π c hπ hc

/-- Unclamped Corollary 1 (`lemma:opt_threshold`, Eq. (14)) when `1 ≤ tau'`:
`tauStar ∈ {⌊tau'⌋₊, ⌈tau'⌉₊}`. -/
theorem cor_opt_threshold_overall_optimal_of_one_le
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (h_reach : ∃ d : ℕ, p ≤ f d) {g : ℝ → ℝ}
    (heq : ∀ tau : ℕ, 1 ≤ tau → g tau = thresholdAvgCostFormula f p lam tau)
    {tau' : ℝ} (htau'_ge : 1 ≤ tau')
    (hanti : AntitoneOn g (Set.Ioc 0 tau'))
    (hmono : MonotoneOn g (Set.Ici tau')) :
    ∃ tauStar ∈ ({⌊tau'⌋₊, ⌈tau'⌉₊} : Set ℕ),
      1 ≤ tauStar ∧ IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 f p (thresholdPolicy tauStar)
        (thresholdAvgCostFormula f p lam tauStar) ∧
      ∀ (π : Policy) (c : ℝ), IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
        thresholdAvgCostFormula f p lam tauStar ≤ c := by
  have hmax : max 1 ⌊tau'⌋₊ = ⌊tau'⌋₊ := max_eq_right (Nat.floor_pos.mpr htau'_ge)
  simpa [hmax] using
    cor_opt_threshold_overall_optimal h0 h1 hf0 hf_mono hp h_reach heq (by linarith) hanti hmono

/-- Canonical Corollary 1 instantiation via `thresholdAvgCostRealExt` and
`thresholdAvgCostRealExt_unimodal` (no external extension function `g` required). -/
theorem cor_opt_threshold_canonical_realExt
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ tauStar : ℕ,
      1 ≤ tauStar ∧ IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 f p (thresholdPolicy tauStar)
        (thresholdAvgCostFormula f p lam tauStar) ∧
      (∀ tau ≥ 1,
        thresholdAvgCostFormula f p lam tauStar ≤ thresholdAvgCostFormula f p lam tau) ∧
      ∀ (π : Policy) (c : ℝ), IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 f p π c →
        thresholdAvgCostFormula f p lam tauStar ≤ c := by
  obtain ⟨tau₀, htau₀, hanti₀, hmono₀⟩ := thresholdAvgCostRealExt_unimodal h0.le hf_mono h_reach
  let g : ℝ → ℝ := fun x ↦
    if x < 1 then thresholdAvgCostRealExt f p lam 1 else thresholdAvgCostRealExt f p lam x
  have heq : ∀ tau : ℕ, 1 ≤ tau → g tau = thresholdAvgCostFormula f p lam tau := fun tau htau ↦ by
    have hnot : ¬ ((tau : ℝ) < 1) := not_lt.mpr (Nat.one_le_cast.mpr htau)
    simp [g, hnot]
  have hanti : AntitoneOn g (Set.Ioc 0 (tau₀ : ℝ)) := by
    intro x hx y hy hxy
    have h1x : 1 ≤ (tau₀ : ℝ) := Nat.one_le_cast.mpr htau₀
    by_cases hx1 : x < 1
    · by_cases hy1 : y < 1
      · simp [g, hx1, hy1]
      · have hy_ge : 1 ≤ y := not_lt.mp hy1
        simpa [g, hx1, hy1] using hanti₀ ⟨le_rfl, h1x⟩ ⟨hy_ge, hy.2⟩ hy_ge
    · have hx_ge : 1 ≤ x := not_lt.mp hx1
      have hy1 : ¬ (y < 1) := not_lt.mpr (hx_ge.trans hxy)
      simpa [g, hx1, hy1] using hanti₀ ⟨hx_ge, hx.2⟩ ⟨hx_ge.trans hxy, hy.2⟩ hxy
  have hmono : MonotoneOn g (Set.Ici (tau₀ : ℝ)) := by
    intro x hx y hy hxy
    have h1x : 1 ≤ (tau₀ : ℝ) := Nat.one_le_cast.mpr htau₀
    have hx1 : ¬ (x < 1) := not_lt.mpr (h1x.trans hx)
    have hy1 : ¬ (y < 1) := not_lt.mpr (h1x.trans hy)
    simpa [g, hx1, hy1] using hmono₀ hx hy hxy
  obtain ⟨tauStar, hmem, htau1, hon, hthr, hcost, hopt⟩ :=
    cor_opt_threshold_overall_optimal h0 h1 hf0 hf_mono hp h_reach heq
      (Nat.cast_pos.mpr htau₀) hanti hmono
  have htauStar_eq : tauStar = tau₀ := by
    rw [Nat.floor_natCast, Nat.ceil_natCast, max_eq_right htau₀] at hmem
    rcases hmem with rfl | hmem'
    · rfl
    · exact Set.mem_singleton_iff.mp hmem'
  refine ⟨tauStar, htau1, hon, hthr, hcost, fun tau htau ↦ ?_, hopt⟩
  rw [htauStar_eq, ← thresholdAvgCostRealExt_nat f p lam tau₀,
    ← thresholdAvgCostRealExt_nat f p lam tau]
  rcases le_total tau tau₀ with hle | hle
  · exact hanti₀ ⟨Nat.one_le_cast.mpr htau, Nat.cast_le.mpr hle⟩
      ⟨Nat.one_le_cast.mpr htau₀, le_rfl⟩ (Nat.cast_le.mpr hle)
  · exact hmono₀ le_rfl (Nat.cast_le.mpr hle) (Nat.cast_le.mpr hle)

/-! ### Section VI-B, Example 1 (`example:linear`, Eq. (15)) and Section VII Benchmark -/

/-- End-to-end **Example 1 (`example:linear`, Eq. (15))**: for linear staleness cost
`f(Δ) = Δ`, `λ ∈ (0, 1]`, and `p ≥ 0` (with `p > 0 ∨ λ < 1`), an optimal threshold policy exists
in `{max 1 ⌊τ'⌋₊, ⌈τ'⌉₊}` achieving `HasBernoulliLongTermAvgCost` and overall optimality among
all online policies `Π`. -/
theorem linear_opt_threshold_overall_optimal
    {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 0 ≤ p) (hstrict : 0 < p ∨ lam < 1) :
    ∃ tauStar ∈ ({max 1 ⌊linearOptRealThreshold p lam⌋₊,
        ⌈linearOptRealThreshold p lam⌉₊} : Set ℕ),
      1 ≤ tauStar ∧ IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 linearStalenessCost p (thresholdPolicy tauStar)
        (thresholdAvgCostFormula linearStalenessCost p lam tauStar) ∧
      ∀ (π : Policy) (c : ℝ), IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 linearStalenessCost p π c →
        thresholdAvgCostFormula linearStalenessCost p lam tauStar ≤ c :=
  cor_opt_threshold_overall_optimal h0 h1 linearStalenessCost_zero linearStalenessCost_mono hp
    (by simpa [linearStalenessCost_apply] using exists_nat_ge p)
    (fun tau _ ↦ (thresholdAvgCostFormula_linear p lam tau).symm)
    (linearOptRealThreshold_pos h0 h1 hp hstrict) (linearRealCost_antitoneOn h0 h1 hp)
    (linearRealCost_monotoneOn h0 h1 hp hstrict)

/-- Unclamped **Example 1 (`example:linear`, Eq. (15))** for `1 / 2 ≤ p`:
`tauStar ∈ {⌊τ'⌋₊, ⌈τ'⌉₊}`. -/
theorem linear_opt_threshold_overall_optimal_of_half_le
    {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hp : 1 / 2 ≤ p) :
    ∃ tauStar ∈ ({⌊linearOptRealThreshold p lam⌋₊,
        ⌈linearOptRealThreshold p lam⌉₊} : Set ℕ),
      1 ≤ tauStar ∧ IsOnlinePolicy (thresholdPolicy tauStar) ∧
      IsThresholdPolicy tauStar (thresholdPolicy tauStar) ∧
      HasBernoulliLongTermAvgCost lam h0.le h1 linearStalenessCost p (thresholdPolicy tauStar)
        (thresholdAvgCostFormula linearStalenessCost p lam tauStar) ∧
      ∀ (π : Policy) (c : ℝ), IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost lam h0.le h1 linearStalenessCost p π c →
        thresholdAvgCostFormula linearStalenessCost p lam tauStar ≤ c :=
  cor_opt_threshold_overall_optimal_of_one_le h0 h1 linearStalenessCost_zero
    linearStalenessCost_mono (by linarith)
    (by simpa [linearStalenessCost_apply] using exists_nat_ge p)
    (fun tau _ ↦ (thresholdAvgCostFormula_linear p lam tau).symm)
    ((one_le_linearOptRealThreshold_iff h0 h1 (by linarith)).mpr hp)
    (linearRealCost_antitoneOn h0 h1 (by linarith))
    (linearRealCost_monotoneOn h0 h1 (by linarith) (Or.inl (by linarith)))

/-- Section VII numerical benchmark (`main.tex:887`): for `f(Δ) = Δ`, `λ = 0.1`, and `p = 100`,
`τ' ∈ (36, 37)`, `⌊τ'⌋₊ = 36`, `⌈τ'⌉₊ = 37`, optimal threshold `τ* = 37` with exact cost
`833 / 23 ∈ (36.21, 36.22)` strictly beating `τ = 36` (`326 / 9`), and `thresholdPolicy 37` is
optimal over all online policies `Π`. -/
theorem section7_linear_benchmark :
    36 < linearOptRealThreshold 100 (1 / 10) ∧
      linearOptRealThreshold 100 (1 / 10) < 37 ∧
      ⌊linearOptRealThreshold 100 (1 / 10)⌋₊ = 36 ∧
      ⌈linearOptRealThreshold 100 (1 / 10)⌉₊ = 37 ∧
      thresholdAvgCostFormula linearStalenessCost 100 (1 / 10) 37 = 833 / 23 ∧
      thresholdAvgCostFormula linearStalenessCost 100 (1 / 10) 36 = 326 / 9 ∧
      (3621 : ℝ) / 100 < 833 / 23 ∧ (833 : ℝ) / 23 < 3622 / 100 ∧
      thresholdAvgCostFormula linearStalenessCost 100 (1 / 10) 37 <
        thresholdAvgCostFormula linearStalenessCost 100 (1 / 10) 36 ∧
      IsOnlinePolicy (thresholdPolicy 37) ∧
      IsThresholdPolicy 37 (thresholdPolicy 37) ∧
      HasBernoulliLongTermAvgCost (1 / 10) (by norm_num) (by norm_num)
        linearStalenessCost 100 (thresholdPolicy 37) (833 / 23) ∧
      HasBernoulliLongTermAvgCost (1 / 10) (by norm_num) (by norm_num)
        linearStalenessCost 100 (thresholdPolicy 36) (326 / 9) ∧
      ∀ (π : Policy) (c : ℝ), IsOnlinePolicy π →
        HasBernoulliLongTermAvgCost (1 / 10) (by norm_num) (by norm_num)
          linearStalenessCost 100 π c →
        (833 : ℝ) / 23 ≤ c := by
  have hrad : (2 : ℝ) * 100 * (1 / 10) - 1 / 10 + 1 = 209 / 10 := by norm_num
  have hsqrt_lo : (45 : ℝ) / 10 < Real.sqrt (209 / 10) := by
    rw [show (45 : ℝ) / 10 = Real.sqrt ((45 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_hi : Real.sqrt (209 / 10) < (46 : ℝ) / 10 := by
    rw [show (46 : ℝ) / 10 = Real.sqrt ((46 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlo : 36 < linearOptRealThreshold 100 (1 / 10) := by
    rw [linearOptRealThreshold_def, hrad]; linarith
  have hhi : linearOptRealThreshold 100 (1 / 10) < 37 := by
    rw [linearOptRealThreshold_def, hrad]; linarith
  have hfl : ⌊linearOptRealThreshold 100 (1 / 10)⌋₊ = 36 :=
    Nat.floor_eq_iff (by linarith) |>.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hce : ⌈linearOptRealThreshold 100 (1 / 10)⌉₊ = 37 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hc37 : thresholdAvgCostFormula linearStalenessCost 100 (1 / 10) 37 = 833 / 23 := by
    rw [thresholdAvgCostFormula_linear, linearRealCost_def]; norm_num
  have hc36 : thresholdAvgCostFormula linearStalenessCost 100 (1 / 10) 36 = 326 / 9 := by
    rw [thresholdAvgCostFormula_linear, linearRealCost_def]; norm_num
  have hhas37 : HasBernoulliLongTermAvgCost (1 / 10) (by norm_num) (by norm_num)
      linearStalenessCost 100 (thresholdPolicy 37) (833 / 23) := by
    rw [← hc37]
    exact hasBernoulliLongTermAvgCost_thresholdPolicy (by norm_num) (by norm_num)
      linearStalenessCost_zero (by norm_num : 1 ≤ 37)
  have hhas36 : HasBernoulliLongTermAvgCost (1 / 10) (by norm_num) (by norm_num)
      linearStalenessCost 100 (thresholdPolicy 36) (326 / 9) := by
    rw [← hc36]
    exact hasBernoulliLongTermAvgCost_thresholdPolicy (by norm_num) (by norm_num)
      linearStalenessCost_zero (by norm_num : 1 ≤ 36)
  refine ⟨hlo, hhi, hfl, hce, hc37, hc36, by norm_num, by norm_num, by linarith,
    isOnlinePolicy_thresholdPolicy 37, isThresholdPolicy_thresholdPolicy 37, hhas37, hhas36,
    fun π c hπ hc ↦ ?_⟩
  obtain ⟨tauStar, hmem, _, _, _, _, hopt⟩ :=
    linear_opt_threshold_overall_optimal_of_half_le (p := 100) (lam := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
  rw [hfl, hce] at hmem
  have hle_c := hopt π c hπ hc
  rcases hmem with rfl | hmem'
  · rw [hc36] at hle_c; linarith
  · rw [Set.mem_singleton_iff.mp hmem', hc37] at hle_c; exact hle_c

/-! ### Lemma 4 Full Limit Convergence and Theorem 1 Refinements -/

/-- **Lemma 4 (`lemma:bellman_avg`) unconditional full-limit convergence**: the normalized
discounted optimal value `(1 - α) * C_α(1)` converges to `avgOptGain` along the entire left
neighborhood filter `𝓝[<] 1` without needing subsequence extraction. -/
theorem tendsto_one_sub_alpha_mul_discountedValueFn
    (f : ℕ → ℝ) (p lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    let hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
    Tendsto
      (fun α : ℝ ↦
        if h : 0 ≤ α ∧ α < 1 then
          (1 - α) * discountedValueFn f p lam α h0 h1 hf_nn hp h.1 h.2 1
        else 0)
      (𝓝[<] 1) (nhds (avgOptGain f p lam h0 h1 hf0 hf_mono hp)) := by
  intro hf_nn
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  let hStar := avgRelValue f p lam h0 h1 hf0 hf_mono hp
  have hbell := avgBellmanEq_avgOptGain_avgRelValue f p lam h0 h1 hf0 hf_mono hp
  have hbdd := abs_avgRelValue_le_p f p lam h0 h1 hf0 hf_mono hp
  have hh1 : hStar 1 = 0 := avgRelValue_one f p lam h0 h1 hf0 hf_mono hp
  let hBdd : ℕ →ᵇ ℝ := bddOfBound hStar p hbdd
  have hsum1 : ∑' k : ℕ, (1 - lam) ^ k * lam = 1 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr h1) (sub_lt_self 1 h0),
      sub_sub_cancel, inv_mul_cancel₀ h0.ne']
  have hnorm_h : ‖hBdd‖ ≤ p := (BoundedContinuousFunction.norm_le hp).2 (fun z ↦ by
    simpa [hBdd, Real.norm_eq_abs] using hbdd z)
  have hbound_alpha : ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1),
      ‖(1 - α) * discountedValueFn f p lam α h0 h1 hf_nn hp hα0 hα1 1 - gStar‖ ≤
        (1 - α) * p := by
    intro α hα0 hα1
    have h1a : 0 < 1 - α := sub_pos.mpr hα1
    let V := discountedValueFn f p lam α h0 h1 hf_nn hp hα0 hα1
    let W : ℕ →ᵇ ℝ := BoundedContinuousFunction.const ℕ (gStar / (1 - α)) + hBdd
    have hW_apply : ∀ z, W z = gStar / (1 - α) + hStar z := fun z ↦ by
      simp [W, hBdd]
    have hE_eq : ∀ s a,
        mdpStepExpect lam W s a = gStar / (1 - α) + mdpStepExpect lam hBdd s a := by
      intro s a
      rw [mdpStepExpect_def, mdpStepExpect_def]
      let gIdx : ℕ → ℕ := fun k ↦ (if a then 0 else s) + k + 1
      have hs1 : Summable (fun k : ℕ ↦ (1 - lam) ^ k * lam * (gStar / (1 - α))) :=
        summable_geomWeight_mul h0 h1 (BoundedContinuousFunction.const ℕ (gStar / (1 - α))) gIdx
      have hs2 : Summable (fun k : ℕ ↦ (1 - lam) ^ k * lam * hBdd (gIdx k)) :=
        summable_geomWeight_mul h0 h1 hBdd gIdx
      have hconst : (∑' k : ℕ, (1 - lam) ^ k * lam * (gStar / (1 - α))) = gStar / (1 - α) := by
        rw [tsum_mul_right, hsum1, one_mul]
      rw [← hconst, ← hs1.tsum_add hs2]
      refine tsum_congr (fun k ↦ ?_)
      rw [hW_apply (gIdx k)]
      simp only [hBdd, bddOfBound_apply]
      ring
    have hT_norm :
        ‖discountedBellmanOp f p lam α h0 h1 hf_nn hp hα0 W - W‖ ≤ (1 - α) * p := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg h1a.le hp)]
      intro s
      rw [sub_apply, discountedBellmanOp_apply,
        discountedBellmanStep_def, hE_eq s true, hE_eq s false, hW_apply s, Real.norm_eq_abs]
      have hα_frac : α * (gStar / (1 - α)) = gStar / (1 - α) - gStar := by
        field_simp [h1a.ne']; ring
      let Et := mdpStepExpect lam hBdd s true
      let Ef := mdpStepExpect lam hBdd s false
      have hEt_b : |(1 - α) * Et| ≤ (1 - α) * p := by
        rw [abs_mul, abs_of_nonneg h1a.le]
        exact mul_le_mul_of_nonneg_left ((abs_mdpStepExpect_le h0 h1 hBdd s true).trans hnorm_h)
          h1a.le
      have hEf_b : |(1 - α) * Ef| ≤ (1 - α) * p := by
        rw [abs_mul, abs_of_nonneg h1a.le]
        exact mul_le_mul_of_nonneg_left ((abs_mdpStepExpect_le h0 h1 hBdd s false).trans hnorm_h)
          h1a.le
      have hbell_s := (avgBellmanEq_iff f p lam gStar hStar).1 hbell s
      have hEt_eq : (∑' k : ℕ, (1 - lam) ^ k * lam * hStar (k + 1)) = Et := by
        simp [Et, mdpStepExpect_def, hBdd]
      have hEf_eq : (∑' k : ℕ, (1 - lam) ^ k * lam * hStar (s + k + 1)) = Ef := by
        simp [Ef, mdpStepExpect_def, hBdd]
      rw [hEt_eq, hEf_eq] at hbell_s
      by_cases hpf : p ≤ f s
      · simp only [hpf, ↓reduceIte] at hbell_s ⊢
        have hdiff : p + α * (gStar / (1 - α) + Et) - (gStar / (1 - α) + hStar s) =
            -((1 - α) * Et) := by
          have : p + Et = gStar + hStar s := hbell_s.symm
          linarith
        rw [hdiff, abs_neg]
        exact hEt_b
      · simp only [hpf, ↓reduceIte] at hbell_s ⊢
        have hAt : p + α * (gStar / (1 - α) + Et) =
            (gStar / (1 - α) - gStar) + (p + Et) - (1 - α) * Et := by linarith
        have hAf : f s + α * (gStar / (1 - α) + Ef) =
            (gStar / (1 - α) - gStar) + (f s + Ef) - (1 - α) * Ef := by linarith
        have hmin_lo :
            min ((gStar / (1 - α) - gStar) + (p + Et)) ((gStar / (1 - α) - gStar) + (f s + Ef)) -
                (1 - α) * p ≤
              min (p + α * (gStar / (1 - α) + Et)) (f s + α * (gStar / (1 - α) + Ef)) := by
          refine le_min ?_ ?_
          · linarith [min_le_left ((gStar / (1 - α) - gStar) + (p + Et))
              ((gStar / (1 - α) - gStar) + (f s + Ef)), (abs_le.mp hEt_b).2]
          · linarith [min_le_right ((gStar / (1 - α) - gStar) + (p + Et))
              ((gStar / (1 - α) - gStar) + (f s + Ef)), (abs_le.mp hEf_b).2]
        have hmin_hi :
            min (p + α * (gStar / (1 - α) + Et)) (f s + α * (gStar / (1 - α) + Ef)) ≤
              min ((gStar / (1 - α) - gStar) + (p + Et)) ((gStar / (1 - α) - gStar) + (f s + Ef)) +
                (1 - α) * p := by
          have h1' := min_le_min (show p + α * (gStar / (1 - α) + Et) ≤
              (gStar / (1 - α) - gStar) + (p + Et) + (1 - α) * p by
                linarith [(abs_le.mp hEt_b).1])
            (show f s + α * (gStar / (1 - α) + Ef) ≤
              (gStar / (1 - α) - gStar) + (f s + Ef) + (1 - α) * p by
                linarith [(abs_le.mp hEf_b).1])
          simpa [min_add_add_right] using h1'
        have hmin_eq :
            min ((gStar / (1 - α) - gStar) + (p + Et)) ((gStar / (1 - α) - gStar) + (f s + Ef)) =
              gStar / (1 - α) + hStar s := by
          rw [← add_min, ← hbell_s]; ring
        rw [hmin_eq] at hmin_lo hmin_hi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    let T := discountedBellmanOp f p lam α h0 h1 hf_nn hp hα0
    have hcontr := contractingWith_discountedBellmanOp f p lam α h0 h1 hf_nn hp hα0 hα1
    have hdist_tri : dist W V ≤ dist W (T W) + dist (T W) V := dist_triangle W (T W) V
    have hdist_lip : dist (T W) V ≤ α * dist W V := by
      have hVfix : T V = V := by
        ext s
        rw [discountedBellmanOp_apply]
        exact (discountedValueFn_bellman f p lam α h0 h1 hf_nn hp hα0 hα1 s).symm
      conv_lhs => rw [← hVfix]
      simpa [NNReal.coe_mk] using hcontr.2.dist_le_mul W V
    have hdist_TW : dist W (T W) ≤ (1 - α) * p := by
      rw [dist_comm, dist_eq_norm]; exact hT_norm
    have hdist_le : (1 - α) * dist W V ≤ (1 - α) * p := by linarith
    have h1_le : |V 1 - W 1| ≤ dist W V := by
      rw [abs_sub_comm, ← Real.norm_eq_abs, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist 1
    have hmul : (1 - α) * |V 1 - gStar / (1 - α)| ≤ (1 - α) * p := by
      rw [show gStar / (1 - α) = W 1 by rw [hW_apply 1, hh1, add_zero]]
      exact (mul_le_mul_of_nonneg_left h1_le h1a.le).trans hdist_le
    have hnorm_eq :
        ‖(1 - α) * V 1 - gStar‖ = (1 - α) * |V 1 - gStar / (1 - α)| := by
      rw [Real.norm_eq_abs,
        show (1 - α) * V 1 - gStar = (1 - α) * (V 1 - gStar / (1 - α)) by
          field_simp [h1a.ne'],
        abs_mul, abs_of_nonneg h1a.le]
    rw [hnorm_eq]; exact hmul
  have hzero : Tendsto (fun α : ℝ ↦ (1 - α) * p) (𝓝[<] 1) (nhds 0) := by
    have h1' : Tendsto (fun α : ℝ ↦ 1 - α) (𝓝[<] 1) (nhds (1 - 1)) :=
      ((continuous_const.sub continuous_id).tendsto' 1 (1 - 1) rfl).mono_left nhdsWithin_le_nhds
    simpa using h1'.mul_const p
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_ hzero
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with α hα
  have hα_cond : 0 ≤ α ∧ α < 1 := ⟨hα.1.le, hα.2⟩
  rw [dite_eq_left hα_cond]
  exact hbound_alpha α hα_cond.1 hα_cond.2

/-- **Theorem 1 (`thm:exi_opt_avg_mdp`) `liminf` optimality in `EReal`**: for any online policy
`π ∈ Π` with integrable `N`-request costs (without assuming the limit exists, and allowing `+∞`),
`avgOptGain ≤ liminf_{N → ∞} E[C^π(N)] / N`. -/
theorem avgOptGain_le_liminf_ereal_of_isOnlinePolicy
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π)
    (hint : ∀ N, Integrable
      (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0.le h1)) :
    (avgOptGain f p lam h0 h1 hf0 hf_mono hp : EReal) ≤
      Filter.liminf (fun N ↦ (bernoulliExpectedAvgCostN lam h0.le h1 f p π N : EReal)) atTop := by
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  have hlo : Tendsto (fun N : ℕ ↦ ((gStar - p / (N : ℝ) : ℝ) : EReal)) atTop
      (nhds (gStar : EReal)) := by
    have hreal : Tendsto (fun N : ℕ ↦ gStar - p / (N : ℝ)) atTop (nhds gStar) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  change (gStar : EReal) ≤ _
  rw [← hlo.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact EReal.coe_le_coe_iff.mpr (avgOptGain_sub_div_le_bernoulliExpectedAvgCostN_of_isOnline
    h0 h1 hf0 hf_mono hp hπ hN (hint N))

/-- **Theorem 1 (`thm:exi_opt_avg_mdp`) `liminf` optimality in `ℝ`**: for any online policy
`π ∈ Π` with integrable `N`-request costs and finite `liminf` (`IsCoboundedUnder (· ≥ ·)`),
`avgOptGain ≤ liminf_{N → ∞} E[C^π(N)] / N`. -/
theorem avgOptGain_le_liminf_of_isOnlinePolicy
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {π : Policy} (hπ : IsOnlinePolicy π)
    (hint : ∀ N, Integrable
      (fun ξ ↦ totalCost f p (π (geometricInterarrivalStream ξ)) (geometricInterarrivalStream ξ) N)
      (bernoulliArrivalMeasure lam h0.le h1))
    (hcob : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun N ↦ bernoulliExpectedAvgCostN lam h0.le h1 f p π N)) :
    avgOptGain f p lam h0 h1 hf0 hf_mono hp ≤
      Filter.liminf (fun N ↦ bernoulliExpectedAvgCostN lam h0.le h1 f p π N) atTop := by
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  have hlo : Tendsto (fun N : ℕ ↦ gStar - p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  change gStar ≤ _
  rw [← hlo.liminf_eq]
  refine Filter.liminf_le_liminf ?_ hlo.isBoundedUnder_ge hcob
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact avgOptGain_sub_div_le_bernoulliExpectedAvgCostN_of_isOnline
    h0 h1 hf0 hf_mono hp hπ hN (hint N)

/-- Product-measure randomized online policy optimality on `μ.prod (bernoulliArrivalMeasure ...)`
assuming only joint `Integrable` of the `N`-request total cost. -/
theorem thm_exi_opt_avg_mdp_randomized_prod
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {π : Ω → Policy} (hπ : ∀ ω, IsOnlinePolicy (π ω))
    (hint_prod : ∀ N, Integrable
      (fun z : Ω × (ℕ → ℕ) ↦
        totalCost f p (π z.1 (geometricInterarrivalStream z.2))
          (geometricInterarrivalStream z.2) N)
      (μ.prod (bernoulliArrivalMeasure lam h0.le h1)))
    {c : ℝ}
    (hc : Tendsto
      (fun N ↦
        (∫ z : Ω × (ℕ → ℕ),
            totalCost f p (π z.1 (geometricInterarrivalStream z.2))
              (geometricInterarrivalStream z.2) N
            ∂(μ.prod (bernoulliArrivalMeasure lam h0.le h1))) / (N : ℝ))
      atTop (nhds c)) :
    avgOptGain f p lam h0 h1 hf0 hf_mono hp ≤ c := by
  let P := bernoulliArrivalMeasure lam h0.le h1
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  have hlo : Tendsto (fun N : ℕ ↦ gStar - p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine le_of_tendsto_of_tendsto hlo hc (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
  have hfub :
      (∫ z : Ω × (ℕ → ℕ),
          totalCost f p (π z.1 (geometricInterarrivalStream z.2))
            (geometricInterarrivalStream z.2) N ∂(μ.prod P)) / (N : ℝ) =
        ∫ ω, bernoulliExpectedAvgCostN lam h0.le h1 f p (π ω) N ∂μ := by
    rw [MeasureTheory.integral_prod _ (hint_prod N), ← integral_div]
    simp only [bernoulliExpectedAvgCostN_def, bernoulliExpectedTotalCost_def]
  have hint_outer : Integrable (fun ω ↦ bernoulliExpectedAvgCostN lam h0.le h1 f p (π ω) N) μ := by
    simpa [bernoulliExpectedAvgCostN_def, bernoulliExpectedTotalCost_def] using
      ((hint_prod N).integral_prod_left).div_const (N : ℝ)
  have hae_int : ∀ᵐ ω ∂μ, Integrable
      (fun ξ ↦ totalCost f p (π ω (geometricInterarrivalStream ξ))
        (geometricInterarrivalStream ξ) N) P :=
    (hint_prod N).prod_right_ae
  have hae_le : ∀ᵐ ω ∂μ,
      gStar - p / (N : ℝ) ≤ bernoulliExpectedAvgCostN lam h0.le h1 f p (π ω) N :=
    hae_int.mono (fun ω hω ↦
      avgOptGain_sub_div_le_bernoulliExpectedAvgCostN_of_isOnline
        h0 h1 hf0 hf_mono hp (hπ ω) hN hω)
  change gStar - p / (N : ℝ) ≤
    (∫ z : Ω × (ℕ → ℕ),
        totalCost f p (π z.1 (geometricInterarrivalStream z.2))
          (geometricInterarrivalStream z.2) N ∂(μ.prod P)) / (N : ℝ)
  rw [hfub]
  simpa [integral_const, probReal_univ] using
    integral_mono_ae (integrable_const (gStar - p / (N : ℝ))) hint_outer hae_le

/-! ### Unconditional Non-Vacuity Joint Witness Theorems -/

/-- Unconditional joint non-vacuity witness for the Section III–IV system model, policy classes,
and constructive reductions (`Π`, `Π^R`, `Π^{R+}`, `Π^T`, and `fig2RequestStream`). -/
theorem nonvacuity_guidelines_and_policies :
    let πNonReact : Policy := fun _ t ↦ t == 1
    let πNonCap : Policy := thresholdPolicy 102
    let πCap : Policy := toCappedReactivePolicy linearStalenessCost 100 πNonReact
    IsOnlinePolicy πNonReact ∧ ¬ IsReactivePolicy πNonReact ∧
      IsOnlinePolicy πNonCap ∧ IsReactivePolicy πNonCap ∧ IsThresholdPolicy 102 πNonCap ∧
      ¬ IsCappedReactivePolicy linearStalenessCost 100 πNonCap ∧
      IsOnlinePolicy πCap ∧ IsCappedReactivePolicy linearStalenessCost 100 πCap ∧
      totalCost linearStalenessCost 100 (reactifySchedule fig2RequestStream fig2Schedule)
        fig2RequestStream 3 <
        totalCost linearStalenessCost 100 fig2Schedule fig2RequestStream 3 := by
  intro πNonReact πNonCap πCap
  have hon_nr : IsOnlinePolicy πNonReact := by
    rw [isOnlinePolicy_iff]
    exact ⟨fun _ ↦ by decide, fun _ _ _ _ ↦ rfl⟩
  have hnot_react : ¬ IsReactivePolicy πNonReact := by
    intro hreact
    have h1 : πNonReact fig2RequestStream 1 = true := by decide
    obtain ⟨j, hj1, hjr⟩ := (hreact.schedule fig2RequestStream).arrival le_rfl h1
    have hle : fig2RequestStream.r 1 ≤ fig2RequestStream.r j :=
      fig2RequestStream.r_le_iff.2 hj1
    have h3 : fig2RequestStream.r 1 = 3 := rfl
    omega
  have hnot_cap : ¬ IsCappedReactivePolicy linearStalenessCost 100 πNonCap := by
    intro hcap
    let req := geometricInterarrivalStream (fun _ ↦ 100)
    have hr1 : req.r 1 = 101 := by simp [req]
    have haoi : ∀ t ≤ 100, aoi (πNonCap req) t = t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hna : req.isArrivalTime (t + 1) = false := by
          rw [req.isArrivalTime_eq_false_iff]
          intro j hj1
          have hjle : 101 ≤ req.r j := hr1 ▸ req.r_le_iff.2 hj1
          omega
        have hfalse : πNonCap req (t + 1) = false := by
          dsimp only [πNonCap]
          rw [thresholdPolicy_apply, thresholdSchedule_succ, hna, Bool.false_and]
        simp only [aoi_succ, hfalse, Bool.false_eq_true, ↓reduceIte, ih (by omega)]
    have hpre : preAoi (πNonCap req) (req.r 1) = 101 := by
      rw [hr1, preAoi_succ, haoi 100 le_rfl]
    have hge : (100 : ℝ) ≤ linearStalenessCost (preAoi (πNonCap req) (req.r 1)) := by
      rw [hpre, linearStalenessCost_apply]; norm_num
    have hupd : πNonCap req (req.r 1) = true := (hcap.schedule req).update_of_le le_rfl hge
    have hfalse : πNonCap req (req.r 1) = false := by
      dsimp only [πNonCap] at hpre ⊢
      rw [thresholdPolicy_apply] at hpre ⊢
      rw [thresholdSchedule_r req le_rfl, hpre]
      decide
    rw [hupd] at hfalse
    cases hfalse
  have hfig2 := totalCost_reactifySchedule_fig2_lt (p := 100) linearStalenessCost_zero
    (by simp [linearStalenessCost_apply] : (0 : ℝ) < linearStalenessCost 2)
  exact ⟨hon_nr, hnot_react, isOnlinePolicy_thresholdPolicy 102,
    isReactivePolicy_thresholdPolicy 102, isThresholdPolicy_thresholdPolicy 102, hnot_cap,
    isOnlinePolicy_toCappedReactivePolicy linearStalenessCost 100 hon_nr,
    isCappedReactivePolicy_toCappedReactivePolicy linearStalenessCost 100 πNonReact, hfig2⟩

/-- Unconditional joint non-vacuity witness for the Section V–VII MDP, Bellman optimality
equation, and optimal threshold policy (`f = linearStalenessCost`, `p = 100`, `λ = 1 / 10`,
`τ* = 37`, optimal cost `833 / 23`). -/
theorem nonvacuity_mdp_and_threshold_optimality :
    let h0 : (0 : ℝ) < 1 / 10 := by norm_num
    let h1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
    let hp : (0 : ℝ) ≤ 100 := by norm_num
    let h_reach : ∃ d : ℕ, (100 : ℝ) ≤ linearStalenessCost d := ⟨100, by simp⟩
    let gStar := avgOptGain linearStalenessCost 100 (1 / 10) h0 h1
      linearStalenessCost_zero linearStalenessCost_mono hp
    let h := avgRelValue linearStalenessCost 100 (1 / 10) h0 h1
      linearStalenessCost_zero linearStalenessCost_mono hp
    37 ≤ deltaStar linearStalenessCost 100 h_reach ∧
      IsOnlinePolicy (thresholdPolicy 37) ∧ IsReactivePolicy (thresholdPolicy 37) ∧
      IsCappedReactivePolicy linearStalenessCost 100 (thresholdPolicy 37) ∧
      IsThresholdPolicy 37 (thresholdPolicy 37) ∧
      HasBernoulliLongTermAvgCost (1 / 10) h0.le h1 linearStalenessCost 100
        (thresholdPolicy 37) (833 / 23) ∧
      gStar = 833 / 23 ∧
      AvgBellmanEq linearStalenessCost 100 (1 / 10) (833 / 23) h := by
  have h0 : (0 : ℝ) < 1 / 10 := by norm_num
  have h1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have hp : (0 : ℝ) ≤ 100 := by norm_num
  have h_reach : ∃ d : ℕ, (100 : ℝ) ≤ linearStalenessCost d := ⟨100, by simp⟩
  have hds : 37 ≤ deltaStar linearStalenessCost 100 h_reach := by
    by_contra hlt
    have hle : deltaStar linearStalenessCost 100 h_reach ≤ 36 := by omega
    have hpf := (p_le_f_iff_deltaStar_le h_reach linearStalenessCost_mono).2 hle
    rw [linearStalenessCost_apply] at hpf
    norm_num at hpf
  obtain ⟨_, _, _, _, hc37, _, _, _, _, hon, hthr, hhas37, _, hopt⟩ := section7_linear_benchmark
  obtain ⟨hon_ext, _, hcost_ext, hopt_ext⟩ :=
    hasBernoulliLongTermAvgCost_optimal_extendedThreshold linearStalenessCost 100 (1 / 10)
      h0 h1 linearStalenessCost_zero linearStalenessCost_mono hp
  have hg_eq :
      avgOptGain linearStalenessCost 100 (1 / 10) h0 h1
        linearStalenessCost_zero linearStalenessCost_mono hp = 833 / 23 :=
    le_antisymm (hopt_ext (thresholdPolicy 37) (833 / 23) hon hhas37)
      (hopt _ _ hon_ext hcost_ext)
  have hbell := avgBellmanEq_avgOptGain_avgRelValue linearStalenessCost 100 (1 / 10)
    h0 h1 linearStalenessCost_zero linearStalenessCost_mono hp
  rw [hg_eq] at hbell
  exact ⟨hds, hon, isReactivePolicy_thresholdPolicy 37,
    isCappedReactivePolicy_thresholdPolicy_of_le_deltaStar h_reach hds, hthr, hhas37, hg_eq, hbell⟩

end Papers.arxiv_2204_14123
