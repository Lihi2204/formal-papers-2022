/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-
Source paper attribution (adapted work): Deepak Bal, Alan Frieze, and Paweł Prałat,
"Rainbow spanning trees in randomly coloured $G_{k-out}$", arXiv:2210.01327 (v1),
https://arxiv.org/abs/2210.01327. Copyright © 2022 Deepak Bal, Alan Frieze, and Paweł Prałat.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode). This Lean 4 formalization is an
AI-generated adaptation with modifications of the original preprint, provided without warranties
(CC BY 4.0 Section 5) and without endorsement by the authors.
-/

public import Papers.arxiv_2210_01327.Defs
public import PaperLib.Combinatorics.Graph.RainbowSpanningTreeExt

import Papers.arxiv_2210_01327.OutGraphProb
import Papers.arxiv_2210_01327.Monotonicity
import Papers.arxiv_2210_01327.BadColorEvents
import Papers.arxiv_2210_01327.ExpansionSmall
import Papers.arxiv_2210_01327.SmallBadColors
import Papers.arxiv_2210_01327.SmallRegime
import Papers.arxiv_2210_01327.MediumRegimeTwo
import Papers.arxiv_2210_01327.LargeRegimeTwoMain
import Papers.arxiv_2210_01327.MediumRegimeGeneral
import Papers.arxiv_2210_01327.LargeRegimeGeneral
import PaperLib.Combinatorics.Graph.Tree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Main Theorem (`Theorem 1`) and Sharpness Bounds for Rainbow Spanning Trees in $G_{k,q}(n)$

This module assembles the complete proof of Theorem 1 and its sharpness results from
Deepak Bal, Alan Frieze, and Paweł Prałat, *Rainbow spanning trees in randomly coloured $G_{k-out}$*
(`arXiv:2210.01327v1`):

- `theorem1`: for every fixed $k \ge 2$ and colour-count sequence $q(n) \ge n - 1$ (eventually),
  $G_{k, q(n)}(n)$ admits a rainbow spanning tree with high probability.
- `not_hasRainbowSpanningTree_of_le_sub_two`, `colouredOutProb_hasRST_eq_zero_of_le_sub_two`:
  sharpness in $q$ ($q \le n - 2$ deterministically precludes any rainbow spanning tree).
- `outGraph_one_connected_tendsto_zero`, `colouredOut_one_hasRST_tendsto_zero`: sharpness in
  $k$ ($G_{1\text{-out}}(n)$ is disconnected w.h.p. by the second-moment method on disjoint
  directed cycles, hence $G_{1, q(n)}(n)$ admits a rainbow spanning tree with probability tending
  to $0$).

## Source correspondence

- `Rkout.tex`: Theorem  (lines 246–249) and
  Section 3 concluding assembly (line 648).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Graph

namespace Papers.arxiv_2210_01327

open Graph
open scoped Papers.arxiv_2210_01327

/-! ### Theorem 1 -/

section MainTheorem

private lemma mZero_div_tendsto_zero_aux (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto (fun n : ℕ ↦ (mZero n k : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog) :
      Filter.Tendsto (fun n : ℕ ↦ 20004 / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hlog.eventually_ge_atTop 1, Filter.eventually_ge_atTop 3] with n hlog1 _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (Real.log (n : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hlog_pos.le] at h1; linarith
  have hm_le : (mZero n k : ℝ) ≤
      10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) := by
    rw [mZero_def]
    have hfl : (⌊10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) /
        ((k : ℝ) * Real.log (n : ℝ))⌋₊ : ℝ) ≤
        10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / ((k : ℝ) * Real.log (n : ℝ)) := by
      have hnon : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlog1
      exact Nat.floor_le (by positivity)
    refine hfl.trans ?_
    rw [show 10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / ((k : ℝ) * Real.log (n : ℝ)) =
        (10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) / (k : ℝ) by ring]
    exact div_le_self (by have := Real.log_nonneg hlog1; positivity) hk_ge1
  exact ((div_le_div_of_nonneg_right hm_le hn_pos.le).trans_eq
    (by field_simp [hn_pos.ne', hlog_pos.ne'] :
      _ = 10002 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))).trans
    ((by gcongr : _ ≤ 10002 * (2 * Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ))).trans_eq
      (by
        rw [← mul_div_assoc, div_eq_div_iff hlog_pos.ne' hsqrt_pos.ne']
        nlinarith [Real.mul_self_sqrt hlog_pos.le]))

private lemma mZero_two_pos_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ mZero n 2 ∧ n / 20 + 1 ≤ n - mZero n 2 ∧
      n - mZero n 2 < n - 1 := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hlog
  filter_upwards [Filter.eventually_ge_atTop 100, hlog.eventually_ge_atTop 4,
    hloglog.eventually_ge_atTop 1,
    (mZero_div_tendsto_zero_aux 2 (by decide)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))]
    with n hn hG hL hm0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.add_one_le_exp (Real.log (n : ℝ)), Real.exp_log hn_pos]
  have hm0_ge2 : (2 : ℝ) ≤
      10002 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / ((2 : ℝ) * Real.log (n : ℝ)) := by
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith [hlogn_le_n]
  have hm0_pos : 2 ≤ mZero n 2 := by
    rw [mZero_def]; exact Nat.le_floor (by simpa using hm0_ge2)
  have hm0_lt : 10 * mZero n 2 < n := by
    have : (mZero n 2 : ℝ) < (1 / 10 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hm0
    exact_mod_cast (by linarith : 10 * (mZero n 2 : ℝ) < n)
  omega

private lemma rst_clamped_two_whp (qn : ℕ → ℕ)
    (q2 : ℕ → ℕ) (hq2_def : ∀ n, q2 n = if n ≤ 1 then 1 else if qn n = n - 1 then n - 1 else n)
    (hq2 : ∀ n, 0 < q2 n) :
    Whp fun n ↦ (colouredOutProb n 2).real
      {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring (hq2 n) ω)} := by
  classical
  have hq2_cases : ∀ᶠ n : ℕ in Filter.atTop, q2 n = n - 1 ∨ q2 n = n := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [hq2_def n]; split_ifs <;> omega
  have hq2_lb : ∀ᶠ n : ℕ in Filter.atTop, n - 1 ≤ q2 n :=
    hq2_cases.mono fun n hn ↦ by rcases hn with h | h <;> omega
  have hpr : ∀ᶠ n : ℕ in Filter.atTop, IsProbabilityMeasure (colouredOutProb n 2) := by
    filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    exact isProbabilityMeasure_colouredOutProb (by omega)
  have h1 := Whp.and_prob (fun n ↦ colouredOutProb n 2) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    (not_mem_badColorEvent_two_three_whp q2 hq2 hq2_lb)
    (not_mem_badColorEvent_small_two_whp q2 hq2 hq2_cases)
  have h2 := Whp.and_prob (fun n ↦ colouredOutProb n 2) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    h1 (not_mem_badColorEvent_medium_two_whp q2 hq2 hq2_cases)
  have h3 := Whp.and_prob (fun n ↦ colouredOutProb n 2) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    h2 (not_mem_badColorEvent_large_two_whp q2 hq2 hq2_cases)
  have h4 := Whp.and_prob (fun n ↦ colouredOutProb n 2) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    h3 (not_mem_badColorEvent_q_whp 2 (by decide) q2 hq2)
  refine Whp.mono h4 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 40, hq2_cases, mZero_two_pos_eventually]
      with n hn40 hq_c ⟨hm1, hm2, hm3⟩
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
    rintro ω ⟨⟨⟨⟨h23, hsm⟩, hmed⟩, hlg⟩, hq_last⟩
    refine rainbowSpanningTree_of_not_mem_badColorEvent (by omega) (hq2 n) ω ?_
    intro hmem
    let S_bad : Finset ℕ := (Finset.range (q2 n + 1)).filter fun ℓ ↦
      ω ∈ badColorEvent n 2 (q2 n) ℓ (hq2 n)
    have hS_ne : S_bad.Nonempty := by
      obtain ⟨ℓ, hℓ, hbad⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hbad⟩⟩
    let ℓ₀ := S_bad.min' hS_ne
    have hℓ₀_mem := Finset.mem_filter.mp (S_bad.min'_mem hS_ne)
    have hℓ₀_lt : ℓ₀ ≤ q2 n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ₀_mem.1)
    have hℓ₀_bad : ω ∈ badColorEvent n 2 (q2 n) ℓ₀ (hq2 n) := hℓ₀_mem.2
    have hprev : 1 ≤ ℓ₀ → ω ∉ badColorEvent n 2 (q2 n) (ℓ₀ - 1) (hq2 n) := by
      intro h1 hprev_bad
      have hlt : ℓ₀ - 1 < ℓ₀ := by omega
      have hmem' : ℓ₀ - 1 ∈ S_bad := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hprev_bad⟩
      have := S_bad.min'_le (ℓ₀ - 1) hmem'
      omega
    have hq_bounds : n - 1 ≤ q2 n ∧ q2 n ≤ n := by rcases hq_c with h | h <;> omega
    by_cases h01 : ℓ₀ ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h01 with h0 | h1
      · rw [h0, badColorEvent_of_le_sub (hq2 n) hq_bounds.1 (by omega)] at hℓ₀_bad
        exact hℓ₀_bad
      · rw [h1, badColorEvent_one_eq_empty (by omega) (hq2 n) hq_bounds.1 (by omega)] at hℓ₀_bad
        exact hℓ₀_bad
    · by_cases h23_c : ℓ₀ ≤ 3
      · rcases (by omega : ℓ₀ = 2 ∨ ℓ₀ = 3) with h2 | h3
        · exact h23 (Or.inl (by rwa [h2] at hℓ₀_bad))
        · exact h23 (Or.inr (by rwa [h3] at hℓ₀_bad))
      · by_cases hsm_c : ℓ₀ ≤ n / 20
        · exact hsm (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hsm_c⟩)
            ⟨hℓ₀_bad, hprev (by omega)⟩)
        · by_cases hmed_c : ℓ₀ ≤ n - mZero n 2
          · exact hmed (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hmed_c⟩)
              ⟨hℓ₀_bad, hprev (by omega)⟩)
          · by_cases hlg_c : ℓ₀ ≤ q2 n - 1
            · exact hlg (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hlg_c⟩) hℓ₀_bad)
            · have hℓ₀_eq : ℓ₀ = q2 n := by omega
              exact hq_last (by rwa [hℓ₀_eq] at hℓ₀_bad)
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
    exact measureReal_le_one

private lemma rst_clamped_general_whp (k : ℕ) (hk : 3 ≤ k) (qn : ℕ → ℕ)
    (hqlb : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n)
    (qg : ℕ → ℕ)
    (hqg_def : ∀ n,
      qg n = if n ≤ 1 then 1 else if qn n < k * n then max 1 (qn n) else k * n - 1)
    (hqg : ∀ n, 0 < qg n) :
    Whp fun n ↦ (colouredOutProb n k).real
      {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring (hqg n) ω)} := by
  classical
  have hqg_range : ∀ᶠ n : ℕ in Filter.atTop, n - 1 ≤ qg n ∧ qg n < k * n := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2), hqlb] with n hn hq
    rw [hqg_def n]; split_ifs with hn1 h
    · omega
    · exact ⟨by omega, max_lt (by have : 1 ≤ k * n := Nat.mul_pos (by omega) (by omega); omega) h⟩
    · have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
      refine ⟨by omega, by omega⟩
  have hpr : ∀ᶠ n : ℕ in Filter.atTop, IsProbabilityMeasure (colouredOutProb n k) := by
    filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
    exact isProbabilityMeasure_colouredOutProb (by omega)
  have h1 := Whp.and_prob (fun n ↦ colouredOutProb n k) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    (not_mem_badColorEvent_small_general_whp k hk qg hqg hqg_range)
    (not_mem_badColorEvent_medium_general_whp k hk qg hqg hqg_range)
  have h2 := Whp.and_prob (fun n ↦ colouredOutProb n k) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    h1 (not_mem_badColorEvent_large_general_whp k hk qg hqg hqg_range)
  have h3 := Whp.and_prob (fun n ↦ colouredOutProb n k) hpr
    (Filter.Eventually.of_forall fun _ ↦ MeasurableSet.of_discrete)
    h2 (not_mem_badColorEvent_q_whp k (by omega) qg hqg)
  refine Whp.mono h3 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (200 * k ^ 2 + 100), hqg_range,
      (mZero_div_tendsto_zero_aux k (by omega)).eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with n hn ⟨hq_lb, hq_ub⟩ hm0
    have hsq : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    have hn_pos_nat : 1 ≤ n := by omega
    have hk_le_sub : k ≤ n - 1 := by omega
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := k) hk_le_sub
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hm0_lt : 10 * mZero n k < n := by
      have : (mZero n k : ℝ) < (1 / 10 : ℝ) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hm0
      exact_mod_cast (by linarith : 10 * (mZero n k : ℝ) < n)
    have hk200 : 200 * k ^ 2 ≤ n := by omega
    have hm_le_n : 1 ≤ mZero n k ∨ mZero n k = 0 := by omega
    have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
    have h_low : n / (200 * k ^ 2) + 1 ≤ n - mZero n k + 1 := by
      have hdiv : n / (200 * k ^ 2) ≤ n / 200 := Nat.div_le_div_left (by nlinarith) (by omega)
      omega
    refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
    rintro ω ⟨⟨⟨hsm, hmed⟩, hlg⟩, hq_last⟩
    refine rainbowSpanningTree_of_not_mem_badColorEvent hn_pos_nat (hqg n) ω ?_
    intro hmem
    let S_bad : Finset ℕ := (Finset.range (qg n + 1)).filter fun ℓ ↦
      ω ∈ badColorEvent n k (qg n) ℓ (hqg n)
    have hS_ne : S_bad.Nonempty := by
      obtain ⟨ℓ, hℓ, hbad⟩ := Set.mem_iUnion₂.mp hmem
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hbad⟩⟩
    let ℓ₀ := S_bad.min' hS_ne
    have hℓ₀_mem := Finset.mem_filter.mp (S_bad.min'_mem hS_ne)
    have hℓ₀_le : ℓ₀ ≤ qg n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ₀_mem.1)
    have hℓ₀_bad : ω ∈ badColorEvent n k (qg n) ℓ₀ (hqg n) := hℓ₀_mem.2
    have hprev : 1 ≤ ℓ₀ → ω ∉ badColorEvent n k (qg n) (ℓ₀ - 1) (hqg n) := by
      intro h1 hprev_bad
      have hlt : ℓ₀ - 1 < ℓ₀ := by omega
      have hmem' : ℓ₀ - 1 ∈ S_bad := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hprev_bad⟩
      have := S_bad.min'_le (ℓ₀ - 1) hmem'
      omega
    by_cases hbase : ℓ₀ ≤ qg n + 1 - n
    · rw [badColorEvent_of_le_sub (hqg n) hq_lb hbase] at hℓ₀_bad
      exact hℓ₀_bad
    · by_cases hlast : ℓ₀ = qg n
      · exact hq_last (by rwa [hlast] at hℓ₀_bad)
      · let ℓ' := ℓ₀ + (n - 1) - qg n
        have hℓ'_ge : 1 ≤ ℓ' := by omega
        have hℓ'_le : ℓ' ≤ n - 2 := by omega
        have hback : qg n + ℓ' - (n - 1) = ℓ₀ := by omega
        have hback1 : qg n + ℓ' - (n - 1) - 1 = ℓ₀ - 1 := by omega
        by_cases hsm_c : ℓ' ≤ n / (200 * k ^ 2)
        · exact hsm (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hℓ'_ge, hsm_c⟩)
            ⟨by simpa only [hback] using hℓ₀_bad,
              by simpa only [hback1] using hprev (by omega)⟩)
        · by_cases hmed_c : ℓ' ≤ n - mZero n k
          · exact hmed (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hmed_c⟩)
              ⟨by simpa only [hback] using hℓ₀_bad,
                by simpa only [hback1] using hprev (by omega)⟩)
          · exact hlg (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hℓ'_le⟩)
              ⟨by simpa only [hback] using hℓ₀_bad,
                by simpa only [hback1] using hprev (by omega)⟩)
  · filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
    have := isProbabilityMeasure_colouredOutProb (n := n) (k := k) (by omega)
    exact measureReal_le_one

private lemma colouredOutProb_hasRST_congr {n k q₁ q₂ : ℕ} (hq1 : 0 < q₁) (hq2 : 0 < q₂)
    (heq : q₁ = q₂) :
    (colouredOutProb n k).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq1 ω)} =
      (colouredOutProb n k).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq2 ω)} := by
  subst heq; rfl

/-- **Theorem 1**: if $k \ge 2$ and $q(n) \ge n - 1$ eventually, then
$G_{k,q(n)}(n)$ admits a rainbow spanning tree with high probability as $n \to \infty$. -/
theorem theorem1 (k : ℕ) (hk : 2 ≤ k) (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n)
    (hqlb : ∀ᶠ n in Filter.atTop, n - 1 ≤ qn n) :
    Whp fun n ↦ (colouredOutProb n k).real
      {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring (hqn n) ω)} := by
  by_cases hk2 : k = 2
  · subst hk2
    let q2 : ℕ → ℕ :=
      fun n ↦ if n ≤ 1 then 1 else if qn n = n - 1 then n - 1 else n
    have hq2 : ∀ n, 0 < q2 n := fun n ↦ by
      dsimp [q2]; split_ifs <;> omega
    have hcl := rst_clamped_two_whp qn q2 (fun _ ↦ rfl) hq2
    have hconn := outGraph_connected_whp 2 (by decide)
    let P_lb : ℕ → ℝ := fun n ↦ min ((kOutProb n 2).real {S | (outGraph S).Connected})
      ((colouredOutProb n 2).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring (hq2 n) ω)})
    have hlb_whp : Whp P_lb := by
      rw [whp_def]; simpa using hconn.min hcl
    refine Whp.mono hlb_whp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4, hqlb] with n hn hq_lb
      have hkn : 2 ≤ n - 1 := by omega
      by_cases hbig : 2 * n ≤ qn n
      · exact min_le_of_left_le (prob_rainbowSpanningTree_ge_of_le_mul (hqn n) hkn hbig)
      · refine min_le_of_right_le ?_
        by_cases hq_n1 : qn n = n - 1
        · have hq2_eq : q2 n = qn n := by simp [q2, show ¬ n ≤ 1 by omega, hq_n1]
          exact (colouredOutProb_hasRST_congr (hq2 n) (hqn n) hq2_eq).le
        · have hq2_eq : q2 n = n := by simp [q2, show ¬ n ≤ 1 by omega, hq_n1]
          have h_n_le : n ≤ qn n := by omega
          have h1 := prob_rainbowSpanningTree_two_ge_of_n_le_two_mul_n (by omega : 0 < n)
            h_n_le (by omega : qn n ≤ 2 * n)
          exact (colouredOutProb_hasRST_congr (hq2 n) (by omega : 0 < n) hq2_eq).trans_le h1
    · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
      have := isProbabilityMeasure_colouredOutProb (n := n) (k := 2) (by omega)
      exact measureReal_le_one
  · have hk3 : 3 ≤ k := by omega
    let qg : ℕ → ℕ :=
      fun n ↦ if n ≤ 1 then 1 else if qn n < k * n then max 1 (qn n) else k * n - 1
    have hqg : ∀ n, 0 < qg n := fun n ↦ by
      dsimp [qg]; split_ifs with hn1 hlt
      · omega
      · exact lt_max_of_lt_left (by omega)
      · have hkn : 2 ≤ k * n := by nlinarith
        omega
    have hcl := rst_clamped_general_whp k hk3 qn hqlb qg (fun _ ↦ rfl) hqg
    have hconn := outGraph_connected_whp k hk
    let P_lb : ℕ → ℝ := fun n ↦ min ((kOutProb n k).real {S | (outGraph S).Connected})
      ((colouredOutProb n k).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring (hqg n) ω)})
    have hlb_whp : Whp P_lb := by
      rw [whp_def]; simpa using hconn.min hcl
    refine Whp.mono hlb_whp ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
      have hkn : k ≤ n - 1 := by omega
      by_cases hbig : k * n ≤ qn n
      · exact min_le_of_left_le (prob_rainbowSpanningTree_ge_of_le_mul (hqn n) hkn hbig)
      · refine min_le_of_right_le ?_
        have hqg_eq : qg n = qn n := by
          have h1 : 1 ≤ qn n := hqn n
          simp [qg, show ¬ n ≤ 1 by omega, show qn n < k * n by omega, max_eq_right h1]
        exact (colouredOutProb_hasRST_congr (hqg n) (hqn n) hqg_eq).le
    · filter_upwards [Filter.eventually_ge_atTop (k + 2)] with n hn
      have := isProbabilityMeasure_colouredOutProb (n := n) (k := k) (by omega)
      exact measureReal_le_one

end MainTheorem

/-! ### Sharpness of Theorem 1: $q \le n - 2$ and $k = 1$ -/

section Sharpness

/-- **Sharpness in $q$**: whenever $0 < q$ and $q \le n - 2$ (which entails $n \ge 3$), no
configuration in $G_{k,q}(n)$ has a rainbow spanning tree (as a spanning tree uses $n - 1$ distinct
colours). -/
theorem not_hasRainbowSpanningTree_of_le_sub_two {n k q : ℕ} (hq : 0 < q)
    (hqn : q ≤ n - 2) (ω : ColouredOutConfig n k) :
    ¬ (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq ω) := by
  rintro ⟨T, hTrb, hST⟩
  have hV_fin : Finite V((outGraph ω.1).restrict T) := by
    rw [vertexSet_restrict]; exact finite_vertexSet_outGraph ω.1
  have hV_eq : V((outGraph ω.1).restrict T) = Set.univ := by
    rw [vertexSet_restrict, vertexSet_outGraph]
  have hT_eq := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hV_eq, Set.ncard_univ, Nat.card_fin, edgeSet_restrict,
    Set.inter_eq_right.mpr hTrb.1] at hT_eq
  have himg : colouredOutColoring hq ω '' T ⊆ Set.univ := Set.subset_univ _
  have hT_le := hTrb.ncard_le_ncard_of_image_subset (Set.toFinite Set.univ) himg
  rw [Set.ncard_univ, Nat.card_fin] at hT_le
  omega

/-- Probability version of sharpness in $q$: when $0 < q$ and $q \le n - 2$, the probability that
$G_{k,q}(n)$ has a rainbow spanning tree is identically `0`. -/
theorem colouredOutProb_hasRST_eq_zero_of_le_sub_two {n k q : ℕ} (hq : 0 < q)
    (hqn : q ≤ n - 2) :
    (colouredOutProb n k).real
      {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq ω)} = 0 := by
  have hemp : {ω : ColouredOutConfig n k |
      (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring hq ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_hasRainbowSpanningTree_of_le_sub_two hq hqn ω
  rw [hemp, measureReal_empty]

private def canonRot {s n : ℕ} (hs : 0 < s) (k : Fin s) (c : Fin s ↪ Fin n) : Fin s ↪ Fin n :=
  ⟨fun i ↦ c ⟨(i.1 + k.1) % s, Nat.mod_lt _ hs⟩, fun i₁ i₂ h ↦ by
    have hmod : (i₁.1 + k.1) % s = (i₂.1 + k.1) % s := congrArg Fin.val (c.injective h)
    ext
    have h1 : (i₁.1 + k.1 + (s - k.1)) % s = (i₂.1 + k.1 + (s - k.1)) % s := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    rwa [Nat.add_assoc, Nat.add_sub_cancel' k.2.le, Nat.add_mod_right,
      Nat.add_assoc, Nat.add_sub_cancel' k.2.le, Nat.add_mod_right,
      Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at h1⟩

private lemma canonRot_add {s n : ℕ} (hs : 0 < s) (a b : Fin s) (c : Fin s ↪ Fin n) :
    canonRot hs a (canonRot hs b c) = canonRot hs ⟨(a.1 + b.1) % s, Nat.mod_lt _ hs⟩ c := by
  ext i
  change (c ⟨((i.1 + a.1) % s + b.1) % s, _⟩).1 = (c ⟨(i.1 + (a.1 + b.1) % s) % s, _⟩).1
  congr 2; ext; dsimp; rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]

private lemma canonRot_zero {s n : ℕ} (hs : 0 < s) (c : Fin s ↪ Fin n) :
    canonRot hs ⟨0, hs⟩ c = c := by
  ext i; change (c ⟨(i.1 + 0) % s, _⟩).1 = (c i).1
  congr 2; ext; dsimp; exact Nat.mod_eq_of_lt i.2

private noncomputable def canonFinset (n s : ℕ) : Finset (Fin s ↪ Fin n) := by
  classical
  exact Finset.univ.filter fun c ↦ ∀ i : Fin s, c ⟨0, Fin.pos i⟩ ≤ c i

private lemma card_canonFinset_mul (n s : ℕ) (hs : 0 < s) :
    (canonFinset n s).card * s = n.descFactorial s := by
  classical
  have _ : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let jOf (d : Fin s ↪ Fin n) : Fin s :=
    (Finset.univ.exists_min_image d Finset.univ_nonempty).choose
  have hjOf_spec (d : Fin s ↪ Fin n) : ∀ i : Fin s, d (jOf d) ≤ d i := fun i ↦
    (Finset.univ.exists_min_image d Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)
  have hpart : (Finset.univ : Finset (Fin s ↪ Fin n)).card =
      ((canonFinset n s) ×ˢ (Finset.univ : Finset (Fin s))).card := by
    refine Finset.card_bij (fun (d : Fin s ↪ Fin n) _ ↦ (canonRot hs (jOf d) d, jOf d))
      (fun d _ ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_) (fun ⟨c, k⟩ hck ↦ ?_)
    · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
        Finset.mem_univ _⟩
      change d ⟨(0 + (jOf d).1) % s, _⟩ ≤ d ⟨(i.1 + (jOf d).1) % s, _⟩
      rw [show (⟨(0 + (jOf d).1) % s, Nat.mod_lt _ hs⟩ : Fin s) = jOf d from
        Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt (jOf d).2])]
      exact hjOf_spec d _
    · rcases Prod.mk.inj h with ⟨hc, hj⟩
      have heq := congrArg (canonRot hs ⟨(s - (jOf d₁).1) % s, Nat.mod_lt _ hs⟩) hc
      rw [canonRot_add, canonRot_add] at heq
      have h1 : ⟨((s - (jOf d₁).1) % s + (jOf d₁).1) % s, Nat.mod_lt _ hs⟩ =
          (⟨0, hs⟩ : Fin s) :=
        Fin.ext (by dsimp; rw [Nat.mod_add_mod, Nat.sub_add_cancel (jOf d₁).2.le, Nat.mod_self])
      have h2 : ⟨((s - (jOf d₁).1) % s + (jOf d₂).1) % s, Nat.mod_lt _ hs⟩ =
          (⟨0, hs⟩ : Fin s) := by
        rw [← hj]; exact h1
      rwa [h1, h2, canonRot_zero, canonRot_zero] at heq
    · have hc := (Finset.mem_filter.mp (Finset.mem_product.mp hck).1).2
      let d := canonRot hs ⟨(s - k.1) % s, Nat.mod_lt _ hs⟩ c
      have hd_k : d k = c ⟨0, hs⟩ := by
        change c ⟨(k.1 + (s - k.1) % s) % s, _⟩ = c ⟨0, hs⟩
        congr 1; ext; dsimp; rw [Nat.add_mod_mod, Nat.add_sub_cancel' k.2.le, Nat.mod_self]
      have hj_eq : jOf d = k := d.injective (le_antisymm (hjOf_spec d k) (by
        have h0 := hc ⟨((jOf d).1 + (s - k.1) % s) % s, Nat.mod_lt _ hs⟩
        exact hd_k ▸ h0))
      refine ⟨d, Finset.mem_univ _, Prod.ext ?_ hj_eq⟩
      rw [hj_eq, canonRot_add]
      have hz : ⟨(k.1 + (s - k.1) % s) % s, Nat.mod_lt _ hs⟩ = (⟨0, hs⟩ : Fin s) :=
        Fin.ext (by dsimp; rw [Nat.add_mod_mod, Nat.add_sub_cancel' k.2.le, Nat.mod_self])
      rw [hz, canonRot_zero]
  rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Finset.card_product,
    Finset.card_univ, Fintype.card_fin] at hpart
  exact hpart.symm

private def isDirCycle {n s : ℕ} (S : OutChoice n 1) (c : Fin s ↪ Fin n) : Prop :=
  ∀ i : Fin s, outNeighbor S (c i) 0 = c ⟨(i.1 + 1) % s, Nat.mod_lt _ (Fin.pos i)⟩

private lemma isDirCycle_iter {n s : ℕ} {S : OutChoice n 1} {c : Fin s ↪ Fin n}
    (hc : isDirCycle S c) (i : Fin s) (t : ℕ) :
    ((fun v ↦ outNeighbor S v 0)^[t]) (c i) =
      c ⟨(i.1 + t) % s, Nat.mod_lt _ (Fin.pos i)⟩ := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  | succ t ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, hc]
    congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc])

private lemma isDirCycle_canon_eq_of_hit {n s₁ s₂ : ℕ}
    {S : OutChoice n 1} {c₁ : Fin s₁ ↪ Fin n} {c₂ : Fin s₂ ↪ Fin n}
    (hc1_mem : c₁ ∈ canonFinset n s₁) (hc2_mem : c₂ ∈ canonFinset n s₂)
    (hc1 : isDirCycle S c₁) (hc2 : isDirCycle S c₂)
    {i₁ : Fin s₁} {i₂ : Fin s₂} (heq : c₁ i₁ = c₂ i₂) :
    s₁ = s₂ ∧ HEq c₁ c₂ := by
  have hs1 : 0 < s₁ := Fin.pos i₁
  have hs2 : 0 < s₂ := Fin.pos i₂
  have himg_eq : ∀ t : ℕ, c₁ ⟨(i₁.1 + t) % s₁, Nat.mod_lt _ hs1⟩ =
      c₂ ⟨(i₂.1 + t) % s₂, Nat.mod_lt _ hs2⟩ := fun t ↦ by
    rw [← isDirCycle_iter hc1 i₁ t, heq, isDirCycle_iter hc2 i₂ t]
  have hs_le : ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {d₁ : Fin a ↪ Fin n} {d₂ : Fin b ↪ Fin n}
      (k₁ : Fin a) (k₂ : Fin b),
      (∀ t : ℕ, d₁ ⟨(k₁.1 + t) % a, Nat.mod_lt _ ha⟩ =
        d₂ ⟨(k₂.1 + t) % b, Nat.mod_lt _ hb⟩) → a ≤ b := by
    intro a b ha hb d₁ d₂ k₁ k₂ hiter
    by_contra! hlt
    have hidx₂ : (⟨(k₂.1 + 0) % b, Nat.mod_lt _ hb⟩ : Fin b) =
        ⟨(k₂.1 + b) % b, Nat.mod_lt _ hb⟩ :=
      Fin.ext (Nat.add_mod_right k₂.1 b).symm
    have h0b' : d₁ ⟨(k₁.1 + 0) % a, Nat.mod_lt _ ha⟩ = d₁ ⟨(k₁.1 + b) % a, Nat.mod_lt _ ha⟩ := by
      rw [hiter 0, hidx₂, ← hiter b]
    have hmod := congrArg Fin.val (d₁.injective h0b')
    have hmod_le : (k₁.1 + b) % a ≠ (k₁.1 + 0) % a := by
      rw [add_zero, Nat.mod_eq_of_lt k₁.2]
      intro hEq
      have hb_lt : b < a := hlt
      have hb0 : 0 < b := hb
      by_cases hsum : k₁.1 + b < a
      · rw [Nat.mod_eq_of_lt hsum] at hEq; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hEq; omega
    exact hmod_le hmod.symm
  have hs_eq : s₁ = s₂ := le_antisymm
    (hs_le hs1 hs2 i₁ i₂ himg_eq)
    (hs_le hs2 hs1 i₂ i₁ fun t ↦ (himg_eq t).symm)
  subst hs_eq
  refine ⟨rfl, heq_of_eq ?_⟩
  have h0_mem1 : ∃ t : ℕ, (i₁.1 + t) % s₁ = 0 := by
    refine ⟨(s₁ - i₁.1) % s₁, ?_⟩
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' i₁.2.le, Nat.mod_self]
  obtain ⟨t₁, ht1⟩ := h0_mem1
  have hc0_eq1 : c₁ ⟨0, hs1⟩ = c₂ ⟨(i₂.1 + t₁) % s₁, Nat.mod_lt _ hs1⟩ := by
    have := himg_eq t₁
    have hsub : (⟨(i₁.1 + t₁) % s₁, Nat.mod_lt _ hs1⟩ : Fin s₁) = ⟨0, hs1⟩ := Fin.ext ht1
    rwa [hsub] at this
  have h0_mem2 : ∃ t : ℕ, (i₂.1 + t) % s₁ = 0 := by
    refine ⟨(s₁ - i₂.1) % s₁, ?_⟩
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' i₂.2.le, Nat.mod_self]
  obtain ⟨t₂, ht2⟩ := h0_mem2
  have hc0_eq2 : c₂ ⟨0, hs1⟩ = c₁ ⟨(i₁.1 + t₂) % s₁, Nat.mod_lt _ hs1⟩ := by
    have := (himg_eq t₂).symm
    have hsub : (⟨(i₂.1 + t₂) % s₁, Nat.mod_lt _ hs1⟩ : Fin s₁) = ⟨0, hs1⟩ := Fin.ext ht2
    rwa [hsub] at this
  have hmin1 := (Finset.mem_filter.mp hc1_mem).2 ⟨(i₁.1 + t₂) % s₁, Nat.mod_lt _ hs1⟩
  have hmin2 := (Finset.mem_filter.mp hc2_mem).2 ⟨(i₂.1 + t₁) % s₁, Nat.mod_lt _ hs1⟩
  have hc0 : c₁ ⟨0, hs1⟩ = c₂ ⟨0, hs1⟩ :=
    le_antisymm (hc0_eq2 ▸ hmin1) (hc0_eq1 ▸ hmin2)
  ext j
  have hstep := isDirCycle_iter hc1 ⟨0, hs1⟩ j.1
  have hstep2 := isDirCycle_iter hc2 ⟨0, hs1⟩ j.1
  rw [hc0] at hstep
  have hcon := hstep.symm.trans hstep2
  have hj_mod : (⟨(0 + j.1) % s₁, Nat.mod_lt _ hs1⟩ : Fin s₁) = j :=
    Fin.ext (by dsimp; rw [zero_add, Nat.mod_eq_of_lt j.2])
  rw [hj_mod] at hcon
  exact congrArg Fin.val hcon

private lemma isDirCycle_prob_req_eq {n s₁ s₂ : ℕ} (hn2 : 2 ≤ n) (hs1 : 0 < s₁)
    (c₁ : Fin s₁ ↪ Fin n) (c₂ : Fin s₂ ↪ Fin n)
    (hc2 : 2 ≤ s₂ ∨ s₂ = 0)
    (hdisj : Disjoint (Finset.univ.image c₁) (Finset.univ.image c₂))
    (hs1_2 : 2 ≤ s₁) :
    (kOutProb n 1).real {S : OutChoice n 1 |
        (∀ i : Fin s₁, outNeighbor S (c₁ i) 0 =
          c₁ ⟨(i.1 + 1) % s₁, Nat.mod_lt _ hs1⟩) ∧
        (∀ i : Fin s₂, ∃ h2 : 0 < s₂, outNeighbor S (c₂ i) 0 =
          c₂ ⟨(i.1 + 1) % s₂, Nat.mod_lt _ h2⟩)} =
      ((n - 1 : ℝ)⁻¹) ^ (s₁ + s₂) := by
  classical
  let req : Fin n → Option (Fin n) := fun v ↦
    if h1 : ∃ i₁ : Fin s₁, c₁ i₁ = v then
      some (c₁ ⟨(h1.choose.1 + 1) % s₁, Nat.mod_lt _ hs1⟩)
    else if h2 : ∃ i₂ : Fin s₂, c₂ i₂ = v then
      some (c₂ ⟨(h2.choose.1 + 1) % s₂, Nat.mod_lt _ (Fin.pos h2.choose)⟩)
    else none
  have hreq_ne : ∀ v u, req v = some u → u ≠ v := by
    intro v u hreq
    dsimp [req] at hreq
    split_ifs at hreq with h1 h2
    · obtain ⟨rfl⟩ := Option.some.inj hreq
      intro heq
      have hmod : (h1.choose.1 + 1) % s₁ = h1.choose.1 :=
        congrArg Fin.val (c₁.injective (heq.trans h1.choose_spec.symm))
      have hlt : h1.choose.1 < s₁ := h1.choose.2
      by_cases hlast : h1.choose.1 + 1 < s₁
      · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
      · have heq' : h1.choose.1 + 1 = s₁ := by omega
        rw [heq', Nat.mod_self] at hmod; omega
    · obtain ⟨rfl⟩ := Option.some.inj hreq
      intro heq
      have hs2_2 : 2 ≤ s₂ := by
        rcases hc2 with h | rfl
        · exact h
        · exact absurd h2.choose.2 (by omega)
      have hmod : (h2.choose.1 + 1) % s₂ = h2.choose.1 :=
        congrArg Fin.val (c₂.injective (heq.trans h2.choose_spec.symm))
      have hlt : h2.choose.1 < s₂ := h2.choose.2
      by_cases hlast : h2.choose.1 + 1 < s₂
      · rw [Nat.mod_eq_of_lt hlast] at hmod; omega
      · have heq' : h2.choose.1 + 1 = s₂ := by omega
        rw [heq', Nat.mod_self] at hmod; omega
  have hsingle : ∀ (S : OutChoice n 1) (v u : Fin n),
      (outNeighbor S v 0 = u ↔ (S v).1 = {u}) := by
    intro S v u
    have hcard : (S v).1.card = 1 := (Finset.mem_powersetCard.mp (S v).2).2
    rw [Finset.card_eq_one] at hcard
    constructor
    · intro hnb
      obtain ⟨w, hw⟩ := hcard
      have hm := outNeighbor_mem S v 0
      rw [hw, Finset.mem_singleton] at hm
      rw [hw, ← hm, hnb]
    · intro hs
      have hm := outNeighbor_mem S v 0
      rwa [hs, Finset.mem_singleton] at hm
  have hiff : ∀ S : OutChoice n 1,
      ((∀ i : Fin s₁, outNeighbor S (c₁ i) 0 =
          c₁ ⟨(i.1 + 1) % s₁, Nat.mod_lt _ hs1⟩) ∧
        (∀ i : Fin s₂, ∃ h2 : 0 < s₂, outNeighbor S (c₂ i) 0 =
          c₂ ⟨(i.1 + 1) % s₂, Nat.mod_lt _ h2⟩)) ↔
      (∀ v : Fin n, match req v with | none => True | some u => (S v).1 = {u}) := by
    intro S
    constructor
    · rintro ⟨h1c, h2c⟩ v
      dsimp [req]; split_ifs with h1 h2
      · change (S v).1 = {_}
        refine (hsingle S v _).mp ?_
        calc outNeighbor S v 0 = outNeighbor S (c₁ h1.choose) 0 := by rw [h1.choose_spec]
          _ = c₁ ⟨(h1.choose.1 + 1) % s₁, Nat.mod_lt _ hs1⟩ := h1c h1.choose
      · obtain ⟨_, h2eq⟩ := h2c h2.choose
        change (S v).1 = {_}
        refine (hsingle S v _).mp ?_
        calc outNeighbor S v 0 = outNeighbor S (c₂ h2.choose) 0 := by rw [h2.choose_spec]
          _ = c₂ ⟨(h2.choose.1 + 1) % s₂, Nat.mod_lt _ (Fin.pos h2.choose)⟩ := h2eq
      · trivial
    · intro hmatch
      refine ⟨fun i₁ ↦ ?_, fun i₂ ↦ ?_⟩
      · have h1 : ∃ j : Fin s₁, c₁ j = c₁ i₁ := ⟨i₁, rfl⟩
        have hm := hmatch (c₁ i₁)
        dsimp [req] at hm
        rw [dite_eq_left h1] at hm
        have hch : h1.choose = i₁ := c₁.injective h1.choose_spec
        rw [hch] at hm; exact (hsingle S _ _).mpr hm
      · have hpos : 0 < s₂ := Fin.pos i₂
        have h2 : ∃ j : Fin s₂, c₂ j = c₂ i₂ := ⟨i₂, rfl⟩
        have h1 : ¬ ∃ j : Fin s₁, c₁ j = c₂ i₂ := by
          rintro ⟨j, hj⟩
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
            (Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, rfl⟩)
        have hm := hmatch (c₂ i₂)
        dsimp [req] at hm
        rw [dite_eq_right h1, dite_eq_left h2] at hm
        have hch : h2.choose = i₂ := c₂.injective h2.choose_spec
        rw [hch] at hm; exact ⟨hpos, (hsingle S _ _).mpr hm⟩
  have hset_eq : {S : OutChoice n 1 |
      (∀ i : Fin s₁, outNeighbor S (c₁ i) 0 =
          c₁ ⟨(i.1 + 1) % s₁, Nat.mod_lt _ hs1⟩) ∧
        (∀ i : Fin s₂, ∃ h2 : 0 < s₂, outNeighbor S (c₂ i) 0 =
          c₂ ⟨(i.1 + 1) % s₂, Nat.mod_lt _ h2⟩)} =
      {S : OutChoice n 1 | ∀ v : Fin n,
        match req v with | none => True | some u => (S v).1 = {u}} :=
    Set.ext fun S ↦ hiff S
  rw [hset_eq, kOutProb_real_setOf (by omega : 1 ≤ n - 1)]
  let T : ∀ v : Fin n,
      Finset {s : Finset (Fin n) // s ∈ (Finset.univ.erase v).powersetCard 1} := fun v ↦
    ((Finset.univ.erase v).powersetCard 1).attach.filter fun s ↦
      match req v with | none => True | some u => s.1 = {u}
  have hcard_filt : (Finset.univ.filter fun S : OutChoice n 1 ↦
      ∀ v : Fin n, match req v with | none => True | some u => (S v).1 = {u}).card =
      ∏ v : Fin n, (T v).card := by
    have hbij : (Finset.univ.filter fun S : OutChoice n 1 ↦
          ∀ v : Fin n, match req v with | none => True | some u => (S v).1 = {u}).card =
        (Finset.univ.pi T).card :=
      Finset.card_bij (fun S _ v _ ↦ S v)
        (fun S hS ↦ Finset.mem_pi.mpr fun v _ ↦
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hS).2 v⟩)
        (fun _ _ _ _ h ↦ funext fun v ↦ congrFun (congrFun h v) (Finset.mem_univ v))
        (fun g hg ↦ ⟨fun v ↦ g v (Finset.mem_univ v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun v ↦ (Finset.mem_filter.mp ((Finset.mem_pi.mp hg) v (Finset.mem_univ v))).2⟩,
          rfl⟩)
    rw [hbij, Finset.card_pi]
  have hTv : ∀ v : Fin n, ((T v).card : ℝ) / (((n - 1).choose 1 : ℕ) : ℝ) =
      if (req v).isSome then ((n - 1 : ℝ)⁻¹) else 1 := fun v ↦ by
    have hch1 : ((n - 1).choose 1 : ℝ) = n - 1 := by
      rw [Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one]
    have hn_ne : (n - 1 : ℝ) ≠ 0 := by
      have hn1_cast : ((1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega : 1 ≤ n - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hn1_cast
      linarith
    cases hrv : req v with
    | none =>
      have hTcard : (T v).card = (n - 1).choose 1 := by
        dsimp [T]; rw [hrv]
        simp only [Finset.filter_true, Finset.card_attach, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      rw [hTcard, hch1, div_self hn_ne]; rfl
    | some u =>
      have huv : u ≠ v := hreq_ne v u hrv
      have hmem_pow : {u} ∈ (Finset.univ.erase v).powersetCard 1 :=
        Finset.mem_powersetCard.mpr
          ⟨Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩),
          Finset.card_singleton _⟩
      have hTcard : (T v).card = 1 := by
        have hTeq : T v = {⟨{u}, hmem_pow⟩} := by
          ext s; simp only [T, hrv, Finset.mem_filter, Finset.mem_attach, true_and,
            Finset.mem_singleton, Subtype.ext_iff]
        rw [hTeq, Finset.card_singleton]
      rw [hTcard, hch1, Nat.cast_one, one_div]; rfl
  rw [hcard_filt, card_outChoice, Nat.cast_prod, Nat.cast_pow,
    show (((n - 1).choose 1 : ℝ) ^ n) = ∏ _v : Fin n, (((n - 1).choose 1 : ℕ) : ℝ) from by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    ← Finset.prod_div_distrib]
  simp_rw [hTv]
  have hdom : (Finset.univ.filter fun v : Fin n ↦ (req v).isSome) =
      Finset.univ.image c₁ ∪ Finset.univ.image c₂ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Option.isSome_iff_exists]
    dsimp [req]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ ⟨_, rfl⟩⟩
    · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ ⟨_, rfl⟩⟩
    · exact ⟨fun ⟨_, hx⟩ ↦ False.elim (by cases hx),
        fun h ↦ by rcases h with h | h <;> contradiction⟩
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hdom, Finset.prod_const,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ c₁.injective,
    Finset.card_image_of_injective _ c₂.injective,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

private lemma isDirCycle_prob_single {n s : ℕ} (hn2 : 2 ≤ n) (hs : 2 ≤ s)
    (c : Fin s ↪ Fin n) :
    (kOutProb n 1).real {S : OutChoice n 1 | isDirCycle S c} =
      ((n - 1 : ℝ)⁻¹) ^ s := by
  have h0 := isDirCycle_prob_req_eq hn2 (by omega : 0 < s) c (Function.Embedding.ofIsEmpty)
    (Or.inr rfl) (by simp) hs
  rw [add_zero] at h0
  refine Eq.trans ?_ h0
  congr 1; ext S
  simp only [Set.mem_ofPred_eq, isDirCycle, iff_self_and]
  intro _ i; exact Fin.elim0 i

private lemma isDirCycle_prob_disjoint {n s₁ s₂ : ℕ} (hn2 : 2 ≤ n) (hs1 : 2 ≤ s₁) (hs2 : 2 ≤ s₂)
    {c₁ : Fin s₁ ↪ Fin n} {c₂ : Fin s₂ ↪ Fin n}
    (hdisj : Disjoint (Finset.univ.image c₁) (Finset.univ.image c₂)) :
    (kOutProb n 1).real {S : OutChoice n 1 | isDirCycle S c₁ ∧ isDirCycle S c₂} =
      ((n - 1 : ℝ)⁻¹) ^ (s₁ + s₂) := by
  have h0 := isDirCycle_prob_req_eq hn2 (by omega : 0 < s₁) c₁ c₂ (Or.inl hs2) hdisj hs1
  refine Eq.trans ?_ h0
  congr 1; ext S
  simp only [Set.mem_ofPred_eq, isDirCycle]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i ↦ ⟨by omega, h2 i⟩⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun i ↦ (h2 i).2⟩

private lemma isDirCycle_delete_step_reachable {n s : ℕ} (hs : 2 ≤ s) (S : OutChoice n 1)
    {c : Fin s ↪ Fin n} (hc : isDirCycle S c)
    (F : Set (Fin n × Fin 1))
    (hF : ∀ i : Fin s, i.1 ≠ 0 → (c i, 0) ∉ F) :
    ((outGraph S).deleteEdges F).Reachable (c ⟨0, by omega⟩)
      (c ⟨1 % s, Nat.mod_lt _ (by omega)⟩) := by
  have hwalk : ∀ t : ℕ, 1 ≤ t → t ≤ s →
      ((outGraph S).deleteEdges F).Reachable (c ⟨1 % s, Nat.mod_lt _ (by omega)⟩)
        (c ⟨t % s, Nat.mod_lt _ (by omega)⟩) := by
    intro t ht1 hts
    induction t, ht1 using Nat.le_induction with
    | base =>
      exact Reachable.refl (by rw [vertexSet_deleteEdges, vertexSet_outGraph]; trivial)
    | succ m hm ih =>
      have hm_ne0 : m % s ≠ 0 := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hlink : ((outGraph S).deleteEdges F).IsLink
          (c ⟨m % s, Nat.mod_lt _ (by omega)⟩, 0)
          (c ⟨m % s, Nat.mod_lt _ (by omega)⟩)
          (c ⟨(m + 1) % s, Nat.mod_lt _ (by omega)⟩) := by
        refine (deleteEdges_isLink _ _ _ _ _).mpr ⟨?_, ?_⟩
        · rw [outGraph_isLink]
          left; refine ⟨rfl, ?_⟩
          rw [hc ⟨m % s, Nat.mod_lt _ (by omega)⟩]
          congr 1; exact Fin.ext (by dsimp; rw [Nat.mod_add_mod])
        · exact hF ⟨m % s, Nat.mod_lt _ (by omega)⟩ hm_ne0
      have hstep : ((outGraph S).deleteEdges F).Reachable
          (c ⟨m % s, Nat.mod_lt _ (by omega)⟩)
          (c ⟨(m + 1) % s, Nat.mod_lt _ (by omega)⟩) :=
        Walk.reachable (.cons _ hlink .nil)
          (by rw [vertexSet_deleteEdges, vertexSet_outGraph]; trivial)
      exact (ih (by omega)).trans hstep
  have hs_reach := hwalk s (by omega) le_rfl
  have hz : (⟨s % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = ⟨0, by omega⟩ :=
    Fin.ext (by simp)
  rw [hz] at hs_reach
  exact hs_reach.symm

private noncomputable def dirCycleInd {n s : ℕ} (S : OutChoice n 1) (c : Fin s ↪ Fin n) : ℝ := by
  classical exact if isDirCycle S c then 1 else 0

private lemma dirCycleInd_eq_one_or_zero {n s : ℕ} (S : OutChoice n 1) (c : Fin s ↪ Fin n) :
    (isDirCycle S c → dirCycleInd S c = 1) ∧ (¬ isDirCycle S c → dirCycleInd S c = 0) := by
  classical
  refine ⟨fun h ↦ by simp [dirCycleInd, h], fun h ↦ by simp [dirCycleInd, h]⟩

private lemma dirCycleInd_nonneg {n s : ℕ} (S : OutChoice n 1) (c : Fin s ↪ Fin n) :
    0 ≤ dirCycleInd S c := by
  classical
  dsimp [dirCycleInd]; split_ifs <;> norm_num

private lemma dirCycleInd_mul_self {n s : ℕ} (S : OutChoice n 1) (c : Fin s ↪ Fin n) :
    dirCycleInd S c * dirCycleInd S c = dirCycleInd S c := by
  classical
  dsimp [dirCycleInd]; split_ifs <;> norm_num

private lemma integral_dirCycleInd {n s : ℕ} (hn2 : 2 ≤ n) (hs : 2 ≤ s) (c : Fin s ↪ Fin n) :
    ∫ S : OutChoice n 1, dirCycleInd S c ∂kOutProb n 1 = ((n - 1 : ℝ)⁻¹) ^ s := by
  classical
  have _ : Nonempty (OutChoice n 1) := nonempty_outChoice (by omega : 1 ≤ n - 1)
  have _ : IsProbabilityMeasure (kOutProb n 1) := isProbabilityMeasure_kOutProb (by omega)
  calc ∫ S : OutChoice n 1, dirCycleInd S c ∂kOutProb n 1
      = (Fintype.card (OutChoice n 1) : ℝ)⁻¹ * ∑ S : OutChoice n 1, dirCycleInd S c := by
        rw [kOutProb_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
    _ = (Fintype.card (OutChoice n 1) : ℝ)⁻¹ *
          ((Finset.univ.filter fun S : OutChoice n 1 ↦ isDirCycle S c).card : ℝ) := by
        congr 1
        simp only [dirCycleInd]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (kOutProb n 1).real {S : OutChoice n 1 | isDirCycle S c} := by
        rw [inv_mul_eq_div, kOutProb_real_setOf (by omega : 1 ≤ n - 1)]
    _ = ((n - 1 : ℝ)⁻¹) ^ s := isDirCycle_prob_single hn2 hs c

private noncomputable def cycleCountK (n K : ℕ) (S : OutChoice n 1) : ℝ :=
  ∑ s ∈ Finset.Icc 2 K, ∑ c ∈ canonFinset n s, dirCycleInd S c

private lemma outGraph_one_at_most_one_cycle {n K : ℕ} (hn2 : 2 ≤ n)
    (S : OutChoice n 1) (hconn : (outGraph S).Connected) :
    cycleCountK n K S ≤ 1 := by
  classical
  have hsingle : ∀ s₁ ∈ Finset.Icc 2 K, ∀ c₁ ∈ canonFinset n s₁,
      ∀ s₂ ∈ Finset.Icc 2 K, ∀ c₂ ∈ canonFinset n s₂,
      isDirCycle S c₁ → isDirCycle S c₂ →
      s₁ = s₂ ∧ HEq c₁ c₂ := by
    intro s₁ hs1 c₁ hc1_mem s₂ hs2 c₂ hc2_mem hc1 hc2
    have hs1_2 : 2 ≤ s₁ := (Finset.mem_Icc.mp hs1).1
    have hs2_2 : 2 ≤ s₂ := (Finset.mem_Icc.mp hs2).1
    by_contra hne
    have hdisj : Disjoint (Finset.univ.image c₁) (Finset.univ.image c₂) := by
      rw [Finset.disjoint_left]
      rintro v hv1 hv2
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨i₂, -, heq⟩ := Finset.mem_image.mp hv2
      exact hne (isDirCycle_canon_eq_of_hit hc1_mem hc2_mem hc1 hc2 heq.symm)
    let e₁ : Fin n × Fin 1 := (c₁ ⟨0, by omega⟩, 0)
    let e₂ : Fin n × Fin 1 := (c₂ ⟨0, by omega⟩, 0)
    have hne_e : e₁ ≠ e₂ := fun h ↦ Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, (congrArg Prod.fst h).symm⟩)
    let F : Set (Fin n × Fin 1) := {e₁, e₂}
    have hreach_e1 := isDirCycle_delete_step_reachable hs1_2 S hc1 F
      fun i hi hmem ↦ by
        rcases hmem with h1 | h2
        · exact hi (congrArg Fin.val (c₁.injective (congrArg Prod.fst h1)))
        · exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              (congrArg Prod.fst h2).symm⟩)
    have hreach_e2 := isDirCycle_delete_step_reachable hs2_2 S hc2 F
      fun i hi hmem ↦ by
        rcases hmem with h1 | h2
        · exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
              (congrArg Prod.fst h1).symm⟩)
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact hi (congrArg Fin.val (c₂.injective (congrArg Prod.fst h2)))
    have hdel_conn : ((outGraph S).deleteEdges F).Connected := by
      rw [connected_iff_forall_reachable]
      refine ⟨by rw [vertexSet_deleteEdges, vertexSet_outGraph]; exact ⟨⟨0, by omega⟩, trivial⟩,
        fun x y hx hy ↦ ?_⟩
      have hreach := (connected_iff_forall_reachable.mp hconn).2 (Set.mem_univ x) (Set.mem_univ y)
      exact hreach.elim fun p ↦ by
        induction p with
        | nil => exact Reachable.refl (by rw [vertexSet_deleteEdges, vertexSet_outGraph]; trivial)
        | @cons u v w e hlink hq ih =>
          have huv : ((outGraph S).deleteEdges F).Reachable u v := by
            by_cases heF : e ∈ F
            · rcases heF with rfl | rfl
              · rw [outGraph_isLink] at hlink
                have hnb : outNeighbor S (c₁ ⟨0, by omega⟩) 0 =
                    c₁ ⟨1 % s₁, Nat.mod_lt _ (by omega)⟩ := hc1 ⟨0, by omega⟩
                rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnb ▸ hreach_e1
                · exact (hnb ▸ hreach_e1).symm
              · rw [outGraph_isLink] at hlink
                have hnb : outNeighbor S (c₂ ⟨0, by omega⟩) 0 =
                    c₂ ⟨1 % s₂, Nat.mod_lt _ (by omega)⟩ := hc2 ⟨0, by omega⟩
                rcases hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hnb ▸ hreach_e2
                · exact (hnb ▸ hreach_e2).symm
            · have hdl : ((outGraph S).deleteEdges F).IsLink e u v :=
                (deleteEdges_isLink _ _ _ _ _).mpr ⟨hlink, heF⟩
              exact Walk.reachable (.cons _ hdl .nil)
                (by rw [vertexSet_deleteEdges, vertexSet_outGraph]; trivial)
          exact huv.trans (ih (by rw [vertexSet_deleteEdges, vertexSet_outGraph]; trivial)
            hy (Walk.reachable hq (by rw [vertexSet_outGraph]; trivial)))
    have _ : Finite V((outGraph S).deleteEdges F) := by
      rw [vertexSet_deleteEdges]; exact finite_vertexSet_outGraph S
    have _ : Finite E((outGraph S).deleteEdges F) := by
      rw [edgeSet_deleteEdges]; exact (Set.toFinite _).sdiff
    have hle := ((outGraph S).deleteEdges F).ncard_vertexSet_le_ncard_edgeSet_add_componentCount
    have hV : V((outGraph S).deleteEdges F).ncard = n := by
      rw [vertexSet_deleteEdges, ncard_vertexSet_outGraph]
    have hE : E((outGraph S).deleteEdges F).ncard = n - 2 := by
      rw [edgeSet_deleteEdges, edgeSet_outGraph]
      have hsub : (Set.univ : Set (Fin n × Fin 1)) \ F =
          (((Finset.univ : Finset (Fin n × Fin 1)) \ {e₁, e₂} : Finset _) : Set _) := by
        ext e; simp [F]
      rw [hsub, Set.ncard_coe_finset, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, mul_one, Finset.card_pair hne_e]
    have hC : ((outGraph S).deleteEdges F).componentCount = 1 :=
      componentCount_eq_one_iff.mpr hdel_conn
    omega
  change ∑ s ∈ Finset.Icc 2 K, ∑ c ∈ canonFinset n s, dirCycleInd S c ≤ 1
  by_cases hex : ∃ s ∈ Finset.Icc 2 K, ∃ c ∈ canonFinset n s, isDirCycle S c
  · obtain ⟨s₀, hs₀, c₀, hc₀_mem, hc₀⟩ := hex
    let f_ub (s : ℕ) : ℝ :=
      if s = s₀ then
        ∑ c ∈ canonFinset n s, if HEq c c₀ then (1 : ℝ) else 0
      else 0
    have hle_sum :
        (∑ s ∈ Finset.Icc 2 K, ∑ c ∈ canonFinset n s, dirCycleInd S c) ≤
          ∑ s ∈ Finset.Icc 2 K, f_ub s := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      dsimp [f_ub]
      split_ifs with hss0
      · subst hss0
        refine Finset.sum_le_sum fun c hc ↦ ?_
        by_cases h1 : isDirCycle S c
        · have h2 : HEq c c₀ := (hsingle s hs c hc s hs₀ c₀ hc₀_mem h1 hc₀).2
          rw [(dirCycleInd_eq_one_or_zero S c).1 h1, ite_eq_left h2]
        · rw [(dirCycleInd_eq_one_or_zero S c).2 h1]
          split_ifs <;> norm_num
      · refine le_of_eq (Finset.sum_eq_zero fun c hc ↦ ?_)
        have hnot : ¬ isDirCycle S c := fun h1 ↦
          hss0 (hsingle s hs c hc s₀ hs₀ c₀ hc₀_mem h1 hc₀).1
        exact (dirCycleInd_eq_one_or_zero S c).2 hnot
    refine hle_sum.trans_eq ?_
    have h_only : ∑ s ∈ Finset.Icc 2 K, f_ub s = f_ub s₀ :=
      Finset.sum_eq_single s₀ (fun s _ hne ↦ by simp [f_ub, hne]) (fun h ↦ absurd hs₀ h)
    rw [h_only]
    dsimp [f_ub]
    rw [ite_eq_left (rfl : s₀ = s₀)]
    simp_rw [heq_iff_eq]
    rw [Finset.sum_ite_eq', ite_eq_left hc₀_mem]
  · push Not at hex
    have hz :
        (∑ s ∈ Finset.Icc 2 K, ∑ c ∈ canonFinset n s, dirCycleInd S c) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun c hc ↦
        (dirCycleInd_eq_one_or_zero S c).2 (hex s hs c hc)
    rw [hz]
    exact zero_le_one

private lemma integral_cycleCountK {n K : ℕ} (hn2 : 2 ≤ n) :
    ∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1 =
      ∑ s ∈ Finset.Icc 2 K, ((canonFinset n s).card : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s := by
  classical
  have _ : Nonempty (OutChoice n 1) := nonempty_outChoice (by omega : 1 ≤ n - 1)
  have _ : IsProbabilityMeasure (kOutProb n 1) := isProbabilityMeasure_kOutProb (by omega)
  simp only [cycleCountK]
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  calc ∑ c ∈ canonFinset n s,
        ∫ S : OutChoice n 1, dirCycleInd S c ∂kOutProb n 1
      = ∑ _c ∈ canonFinset n s, ((n - 1 : ℝ)⁻¹) ^ s :=
        Finset.sum_congr rfl fun c _ ↦ integral_dirCycleInd hn2 hs2 c
    _ = ((canonFinset n s).card : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma variance_cycleCountK_le {n K : ℕ} (hn2 : 2 ≤ n) :
    ProbabilityTheory.variance (cycleCountK n K) (kOutProb n 1) ≤
      ∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1 := by
  classical
  have _ : Nonempty (OutChoice n 1) := nonempty_outChoice (by omega : 1 ≤ n - 1)
  have _ : IsProbabilityMeasure (kOutProb n 1) := isProbabilityMeasure_kOutProb (by omega)
  rw [ProbabilityTheory.variance_eq_sub MeasureTheory.MemLp.of_discrete]
  let P := (Finset.Icc 2 K).sigma fun s ↦ canonFinset n s
  let ind (p : Σ s : ℕ, Fin s ↪ Fin n) (S : OutChoice n 1) : ℝ :=
    if p.1 ∈ Finset.Icc 2 K then dirCycleInd S p.2 else 0
  have hZ : ∀ S : OutChoice n 1, cycleCountK n K S = ∑ p ∈ P, ind p S := fun S ↦ by
    dsimp [cycleCountK, P]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    exact (ite_eq_left hs).symm
  have hZ2 : ∀ S : OutChoice n 1, (cycleCountK n K ^ 2) S =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ind p₁ S * ind p₂ S := fun S ↦ by
    change (cycleCountK n K S) ^ 2 = _
    rw [hZ S, sq, Finset.sum_mul_sum]
  simp_rw [hZ2]
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have h_pair : ∑ p₁ ∈ P, ∫ S : OutChoice n 1, ∑ p₂ ∈ P, ind p₁ S * ind p₂ S ∂kOutProb n 1 =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1 :=
    Finset.sum_congr rfl fun _ _ ↦
      MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
  rw [h_pair]
  have hE_prod : (∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1) ^ 2 =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P,
        (∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1) *
        (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1) := by
    have hE_sum : ∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1 =
        ∑ p ∈ P, ∫ S : OutChoice n 1, ind p S ∂kOutProb n 1 := by
      simp_rw [hZ]
      exact MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    rw [hE_sum, sq, Finset.sum_mul_sum]
  rw [hE_prod, ← Finset.sum_sub_distrib]
  have hterm : ∀ p₁ ∈ P,
      ∑ p₂ ∈ P, (∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1 -
        (∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1) *
          (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1)) ≤
      ∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1 := by
    intro p₁ hp₁
    have hdiag : ∀ p₂ ∈ P,
        (∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1) -
        (∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1) *
        (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1) ≤
        if p₂ = p₁ then ∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1 else 0 := by
      intro p₂ hp₂
      rcases Finset.mem_sigma.mp hp₁ with ⟨hp1_s, hp1_c⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hp2_s, hp2_c⟩
      have hs1_2 : 2 ≤ p₁.1 := (Finset.mem_Icc.mp hp1_s).1
      have hs2_2 : 2 ≤ p₂.1 := (Finset.mem_Icc.mp hp2_s).1
      have hind1 : ∀ S, ind p₁ S = dirCycleInd S p₁.2 := fun S ↦ ite_eq_left hp1_s
      have hind2 : ∀ S, ind p₂ S = dirCycleInd S p₂.2 := fun S ↦ ite_eq_left hp2_s
      by_cases heq : p₂ = p₁
      · subst heq
        rw [ite_eq_left (rfl : p₂ = p₂)]
        have hsq_eq : ∀ S, ind p₂ S * ind p₂ S = ind p₂ S := fun S ↦ by
          rw [hind2 S, dirCycleInd_mul_self]
        simp_rw [hsq_eq]
        have hnonneg : 0 ≤ (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1) ^ 2 := sq_nonneg _
        linarith [show (∫ S, ind p₂ S ∂kOutProb n 1) * (∫ S, ind p₂ S ∂kOutProb n 1) =
          (∫ S, ind p₂ S ∂kOutProb n 1) ^ 2 by ring]
      · rw [ite_eq_right heq]
        by_cases hdisj : Disjoint (Finset.univ.image p₁.2) (Finset.univ.image p₂.2)
        · have hjoint : ∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1 =
              ((n - 1 : ℝ)⁻¹) ^ (p₁.1 + p₂.1) := by
            have hite : ∀ S : OutChoice n 1, ind p₁ S * ind p₂ S =
                if isDirCycle S p₁.2 ∧ isDirCycle S p₂.2 then (1 : ℝ) else 0 := fun S ↦ by
              rw [hind1 S, hind2 S]
              by_cases h1 : isDirCycle S p₁.2 <;> by_cases h2 : isDirCycle S p₂.2
              · rw [(dirCycleInd_eq_one_or_zero S p₁.2).1 h1,
                  (dirCycleInd_eq_one_or_zero S p₂.2).1 h2, ite_eq_left ⟨h1, h2⟩, mul_one]
              · rw [(dirCycleInd_eq_one_or_zero S p₂.2).2 h2, mul_zero,
                  ite_eq_right fun h ↦ h2 h.2]
              · rw [(dirCycleInd_eq_one_or_zero S p₁.2).2 h1, zero_mul,
                  ite_eq_right fun h ↦ h1 h.1]
              · rw [(dirCycleInd_eq_one_or_zero S p₁.2).2 h1, zero_mul,
                  ite_eq_right fun h ↦ h1 h.1]
            simp_rw [hite]
            calc ∫ S : OutChoice n 1,
                  (if isDirCycle S p₁.2 ∧ isDirCycle S p₂.2 then (1 : ℝ) else 0) ∂kOutProb n 1
                = (Fintype.card (OutChoice n 1) : ℝ)⁻¹ * ∑ S : OutChoice n 1,
                    (if isDirCycle S p₁.2 ∧ isDirCycle S p₂.2 then (1 : ℝ) else 0) := by
                  rw [kOutProb_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]
              _ = (Fintype.card (OutChoice n 1) : ℝ)⁻¹ *
                    ((Finset.univ.filter fun S : OutChoice n 1 ↦
                      isDirCycle S p₁.2 ∧ isDirCycle S p₂.2).card : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              _ = (kOutProb n 1).real {S : OutChoice n 1 |
                    isDirCycle S p₁.2 ∧ isDirCycle S p₂.2} := by
                  rw [inv_mul_eq_div, kOutProb_real_setOf (by omega : 1 ≤ n - 1)]
              _ = ((n - 1 : ℝ)⁻¹) ^ (p₁.1 + p₂.1) :=
                  isDirCycle_prob_disjoint hn2 hs1_2 hs2_2 hdisj
          have he1 : ∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1 =
              ((n - 1 : ℝ)⁻¹) ^ p₁.1 := by
            simp_rw [hind1]; exact integral_dirCycleInd hn2 hs1_2 p₁.2
          have he2 : ∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1 =
              ((n - 1 : ℝ)⁻¹) ^ p₂.1 := by
            simp_rw [hind2]; exact integral_dirCycleInd hn2 hs2_2 p₂.2
          rw [hjoint, he1, he2, ← pow_add, sub_self]
        · rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨v, hv1, hv2⟩ := hdisj
          obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp hv1
          obtain ⟨i₂, -, hv_eq⟩ := Finset.mem_image.mp hv2
          have hzero : ∀ S : OutChoice n 1, ind p₁ S * ind p₂ S = 0 := fun S ↦ by
            rw [hind1 S, hind2 S]
            by_cases hc1 : isDirCycle S p₁.2
            · have hc2 : ¬ isDirCycle S p₂.2 := fun hc2 ↦ by
                have hpair := isDirCycle_canon_eq_of_hit hp1_c hp2_c hc1 hc2 hv_eq.symm
                exact heq (Sigma.ext hpair.1.symm hpair.2.symm)
              rw [(dirCycleInd_eq_one_or_zero S p₂.2).2 hc2, mul_zero]
            · rw [(dirCycleInd_eq_one_or_zero S p₁.2).2 hc1, zero_mul]
          simp_rw [hzero, MeasureTheory.integral_zero, zero_sub, neg_nonpos]
          exact mul_nonneg
            (MeasureTheory.integral_nonneg fun S ↦ hind1 S ▸ dirCycleInd_nonneg S p₁.2)
            (MeasureTheory.integral_nonneg fun S ↦ hind2 S ▸ dirCycleInd_nonneg S p₂.2)
    calc ∑ p₂ ∈ P, (∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1 -
            (∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1) *
              (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1))
        ≤ ∑ p₂ ∈ P, if p₂ = p₁ then ∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1 else 0 :=
          Finset.sum_le_sum hdiag
      _ = ∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1 := by
          rw [Finset.sum_ite_eq', ite_eq_left hp₁]
  calc ∑ p₁ ∈ P, ((∑ p₂ ∈ P, ∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1) -
          (∑ p₂ ∈ P, (∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1) *
            (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1)))
      = ∑ p₁ ∈ P, ∑ p₂ ∈ P, (∫ S : OutChoice n 1, ind p₁ S * ind p₂ S ∂kOutProb n 1 -
          (∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1) *
            (∫ S : OutChoice n 1, ind p₂ S ∂kOutProb n 1)) := by
        refine Finset.sum_congr rfl fun p₁ _ ↦ (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ p₁ ∈ P, ∫ S : OutChoice n 1, ind p₁ S ∂kOutProb n 1 := Finset.sum_le_sum hterm
    _ = ∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1 := by
        simp_rw [hZ]
        exact (MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).symm

private lemma cycleCountK_expectation_tendsto (K : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1)
      Filter.atTop
      (nhds (∑ s ∈ Finset.Icc 2 K, (1 : ℝ) / (s : ℝ))) := by
  have hterm : ∀ s ∈ Finset.Icc 2 K,
      Filter.Tendsto (fun n : ℕ ↦
        ((canonFinset n s).card : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s)
        Filter.atTop (nhds ((1 : ℝ) / (s : ℝ))) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : 0 < s := by omega
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    have hratio_each : ∀ i ∈ Finset.range s,
        Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1))
          Filter.atTop (nhds (1 : ℝ)) := fun i _ ↦ by
      have ht1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (i : ℝ) / (n : ℝ))
          Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have ht2 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ))
          Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hdiv : Filter.Tendsto
          (fun n : ℕ ↦ ((1 : ℝ) - (i : ℝ) / (n : ℝ)) / ((1 : ℝ) - 1 / (n : ℝ)))
          Filter.atTop (nhds ((1 - 0) / (1 - 0))) :=
        ht1.div ht2 (by norm_num)
      rw [sub_zero, div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (max i 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := le_trans (le_max_right _ _) hn; exact_mod_cast (by omega : 0 < n)
      field_simp [hn_pos.ne']
    have hprod_tend : Filter.Tendsto
        (fun n : ℕ ↦ (1 / (s : ℝ)) * ∏ i ∈ Finset.range s,
          (((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1)))
        Filter.atTop (nhds ((1 / (s : ℝ)) * ∏ _i ∈ Finset.range s, (1 : ℝ))) :=
      tendsto_const_nhds.mul (tendsto_finsetProd (Finset.range s) hratio_each)
    rw [Finset.prod_const_one, mul_one] at hprod_tend
    refine hprod_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (max (s + 1) 2)] with n hn
    have hsn : s ≤ n := by have := le_trans (le_max_left _ _) hn; omega
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hcard_mul := card_canonFinset_mul n s hs_pos
    have hdesc : (n.descFactorial s : ℝ) = ∏ i ∈ Finset.range s, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hsn
      rw [Nat.cast_sub hin]
    have hpow_prod : ((n - 1 : ℝ)⁻¹) ^ s = ∏ _i ∈ Finset.range s, (1 / ((n : ℝ) - 1)) := by
      rw [Finset.prod_const, Finset.card_range, one_div]
    have hleft : ((canonFinset n s).card : ℝ) *
        ((n - 1 : ℝ)⁻¹) ^ s * (s : ℝ) = (n.descFactorial s : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s := by
      have hcm : ((canonFinset n s).card : ℝ) * (s : ℝ) =
          (n.descFactorial s : ℝ) := by exact_mod_cast hcard_mul
      calc ((canonFinset n s).card : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s * (s : ℝ)
          = (((canonFinset n s).card : ℝ) * (s : ℝ)) *
              ((n - 1 : ℝ)⁻¹) ^ s := by ring
        _ = (n.descFactorial s : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s := by rw [hcm]
    have hmain : (n.descFactorial s : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s =
        ∏ i ∈ Finset.range s, (((n : ℝ) - (i : ℝ)) / ((n : ℝ) - 1)) := by
      rw [hdesc, hpow_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    have hgoal : (1 / (s : ℝ)) * ((n.descFactorial s : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s) =
        ((canonFinset n s).card : ℝ) * ((n - 1 : ℝ)⁻¹) ^ s := by
      rw [← hleft]; field_simp [hs_ne]
    rw [← hmain]; exact hgoal
  have hsum := tendsto_finsetSum (Finset.Icc 2 K) hterm
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (integral_cycleCountK hn).symm

/-- **Sharpness in $k$ (graph connectivity)**: $G_{1\text{-out}}(n)$ is disconnected w.h.p., i.e.,
its connectedness probability tends to `0` as $n \to \infty$ (proved by the second-moment method on
short directed cycles). -/
theorem outGraph_one_connected_tendsto_zero :
    Filter.Tendsto (fun n ↦ (kOutProb n 1).real {S | (outGraph S).Connected})
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 ≤ K ∧ 4 / ε + 2 < ∑ s ∈ Finset.Icc 2 K, (1 : ℝ) / (s : ℝ) := by
    have hlog : Filter.Tendsto (fun m : ℕ ↦ Real.log ((m + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    obtain ⟨m, hm⟩ := (hlog.eventually_gt_atTop (4 / ε + 3)).exists
    have hm2 : 2 ≤ max m 2 := le_max_right _ _
    refine ⟨max m 2, hm2, ?_⟩
    have hlog_le := log_add_one_le_harmonic (max m 2)
    have hlog_mono : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((max m 2) + 1 : ℕ) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast Nat.succ_pos m
      · exact_mod_cast Nat.succ_le_succ (le_max_left m 2)
    have hharm : ((harmonic (max m 2) : ℚ) : ℝ) =
        1 + ∑ s ∈ Finset.Icc 2 (max m 2), (1 : ℝ) / (s : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp_rw [Rat.cast_inv, Rat.cast_natCast, one_div]
      have hsplit : Finset.Icc 1 (max m 2) = insert 1 (Finset.Icc 2 (max m 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      norm_num
    linarith [hlog_le, hlog_mono, hm]
  obtain ⟨N₀, hN₀⟩ := ((cycleCountK_expectation_tendsto K).eventually
    (Ioi_mem_nhds hK.2)).exists_forall_of_atTop
  refine ⟨max N₀ 2, fun n hn ↦ ?_⟩
  have hN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have _ : Nonempty (OutChoice n 1) := nonempty_outChoice (by omega : 1 ≤ n - 1)
  have _ : IsProbabilityMeasure (kOutProb n 1) := isProbabilityMeasure_kOutProb (by omega)
  let μ_val := ∫ S : OutChoice n 1, cycleCountK n K S ∂kOutProb n 1
  have hE_gt : 4 / ε + 2 < μ_val := hN₀ n hN
  have h4 : 0 < 4 / ε := div_pos (by norm_num) hε
  have hE_ge2 : (2 : ℝ) ≤ μ_val := by linarith
  have hc_pos : 0 < μ_val - 1 := by linarith
  have hsub : {S : OutChoice n 1 | (outGraph S).Connected} ⊆
      {S : OutChoice n 1 | μ_val - 1 ≤ |cycleCountK n K S - μ_val|} := by
    intro S hS
    have hZ_le : cycleCountK n K S ≤ 1 := outGraph_one_at_most_one_cycle hn2 S hS
    have hsub_le : μ_val - 1 ≤ μ_val - cycleCountK n K S := by linarith
    exact hsub_le.trans (by
      rw [← abs_neg (cycleCountK n K S - μ_val), neg_sub]
      exact le_abs_self _)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (μ := kOutProb n 1) (X := cycleCountK n K) MeasureTheory.MemLp.of_discrete hc_pos
  have hvar_le : ProbabilityTheory.variance (cycleCountK n K) (kOutProb n 1) ≤ μ_val :=
    variance_cycleCountK_le hn2
  have hprob_le : (kOutProb n 1).real {S | (outGraph S).Connected} ≤
      μ_val / (μ_val - 1) ^ 2 := by
    have h1 := measureReal_mono (μ := kOutProb n 1) (h₂ := measure_ne_top _ _) hsub
    have h2 : (kOutProb n 1).real {S | μ_val - 1 ≤ |cycleCountK n K S - μ_val|} ≤
        ProbabilityTheory.variance (cycleCountK n K) (kOutProb n 1) / (μ_val - 1) ^ 2 := by
      rw [measureReal_def]
      calc ((kOutProb n 1) {S | μ_val - 1 ≤ |cycleCountK n K S - μ_val|}).toReal
          ≤ (ENNReal.ofReal (ProbabilityTheory.variance (cycleCountK n K)
              (kOutProb n 1) / (μ_val - 1) ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = ProbabilityTheory.variance (cycleCountK n K) (kOutProb n 1) / (μ_val - 1) ^ 2 :=
            ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))
    have h3 : ProbabilityTheory.variance (cycleCountK n K) (kOutProb n 1) / (μ_val - 1) ^ 2 ≤
        μ_val / (μ_val - 1) ^ 2 :=
      div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    exact h1.trans (h2.trans h3)
  have hbound : μ_val / (μ_val - 1) ^ 2 < ε := by
    have h_half : μ_val ≤ 2 * (μ_val - 1) := by linarith
    have h_le2 : μ_val / (μ_val - 1) ^ 2 ≤ 2 / (μ_val - 1) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hc_pos) hc_pos]
      nlinarith
    have h_lt2 : 2 / (μ_val - 1) < ε := by
      rw [div_lt_iff₀ hc_pos]
      have : 4 / ε < μ_val - 1 := by linarith
      have hmul : 4 < ε * (μ_val - 1) := (div_lt_iff₀' hε).mp this
      linarith
    exact h_le2.trans_lt h_lt2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hprob_le.trans_lt hbound

/-- **Sharpness in $k$ (rainbow spanning trees)**: for any colour-count sequence `qn`, the
probability that $G_{1, q(n)}(n)$ admits a rainbow spanning tree tends to `0` as $n \to \infty$. -/
theorem colouredOut_one_hasRST_tendsto_zero (qn : ℕ → ℕ) (hqn : ∀ n, 0 < qn n) :
    Filter.Tendsto (fun n ↦ (colouredOutProb n 1).real
        {ω | (outGraph ω.1).HasRainbowSpanningTree (colouredOutColoring (hqn n) ω)})
      Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    outGraph_one_connected_tendsto_zero
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have h1 : 1 ≤ n - 1 := by omega
  rw [← colouredOutProb_real_fst h1 fun S ↦ (outGraph S).Connected]
  have := isProbabilityMeasure_colouredOutProb (n := n) (k := 1) h1
  refine measureReal_mono (h₂ := measure_ne_top _ _) ?_
  rintro ω ⟨T, -, hST⟩
  exact hST.connected

end Sharpness

end Papers.arxiv_2210_01327
