module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2210_09681.PolicyMarkovBridge
public import Papers.arxiv_2210_09681.ThresholdOptimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2210_09681.BellmanOptimality
import Papers.arxiv_2210_09681.DiscountedMDP
import Papers.arxiv_2210_09681.PolicySteadyState

/-!
# Regime-Wise Optimal Causal Policy Cost and Tie-Point Bellman Co-Optimality

Identifies the exact optimal average cost `C^* = min_{ψ} J(ψ)` over all `CausalPolicy N` in the
monotone regime for both `λ < λ_l` (attained by an optimal finite threshold `n^*` with a Bellman
potential witness `(V, K)`) and `λ ≥ λ_l` (attained by `neverTransmitPolicy N`) in Kriouile and
Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`).

## Main declarations

- `bellman_greedy_of_case1_cost_eq`: tie-point Bellman co-optimality for an attaining threshold `m`.
- `optimal_causalPolicy_cost_of_lt_lambdaLimit`: Theorem 5 (`λ < λ_l`) exact causal optimality and
  Bellman witness.
- `optimal_causalPolicy_cost_of_lambdaLimit_le`: Theorem 5 (`λ ≥ λ_l`) exact causal optimality of
  `neverTransmitPolicy N`.

## Source correspondence

- `age_belief.tex`:
  - Section 3.3, Theorem 5:
    `optimal_causalPolicy_cost_of_lt_lambdaLimit`, `optimal_causalPolicy_cost_of_lambdaLimit_le`.
  - Section 5, tie-point co-optimality: `bellman_greedy_of_case1_cost_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2210_09681

/-! ### Regime-Wise Causal-Policy Optimality and Tie-Point Co-Optimality -/

section RegimeCostOptimality

/-- Tie-point Bellman co-optimality: if `thresholdCausalPolicy N m` attains the Bellman average
cost `θ`, then threshold `m` is Bellman-greedy at every age index `j : ℕ`. -/
theorem bellman_greedy_of_case1_cost_eq (N : ℕ) (hN : 2 ≤ N) {p r ρ lam θ : ℝ}
    (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (V : ℕ → ℝ) (K : ℝ) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) (m : ℕ)
    (hcost : avgMaoiiCase1 N p r ρ m + lam * avgActiveCase1 ρ m = θ) :
    ∀ j : ℕ,
      (m ≤ j → lam + ρ * V 0 + (1 - ρ) * V (j + 1) ≤ V (j + 1)) ∧
      (j < m → V (j + 1) ≤ lam + ρ * V 0 + (1 - ρ) * V (j + 1)) := by
  have : NeZero N := ⟨by omega⟩
  let π := stationaryDistCase1 ρ m
  have hπ_pos : ∀ j, 0 < π j := fun j ↦ by
    dsimp only [π]; rw [stationaryDistCase1_apply]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁; split_ifs <;> positivity
  have hπ_nn : ∀ j, 0 ≤ π j := fun j ↦ (hπ_pos j).le
  have hπ_sum := summable_stationaryDistCase1 hρ₀ hρ₁.le m
  have hK : 0 ≤ K := (hVK 0).1.trans (hVK 0).2
  let gap : ℕ → ℝ := fun j ↦ maoiiSeq N p r j +
    (if m ≤ j then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1)) - (θ + V j)
  have hgap_nn : ∀ j, 0 ≤ gap j := fun j ↦ by
    dsimp only [gap]; rw [hBell j]
    split_ifs <;> [linarith [min_le_right (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))];
      linarith [min_le_left (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))]]
  have hm_bd : ∀ j, |maoiiSeq N p r j| ≤ 1 / r := fun j ↦ by
    rw [abs_of_nonneg (maoiiSeq_nonneg N hp hr.le hpr j)]
    exact (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr j).le
  have hV_bd : ∀ k, |V k| ≤ K := fun k ↦ by rw [abs_of_nonneg (hVK k).1]; exact (hVK k).2
  have hgap_bound : ∀ j, |gap j| ≤ 1 / r + |lam| + |θ| + 3 * K := fun j ↦ by
    have hbr : |if m ≤ j then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1)| ≤
        |lam| + 2 * K := by
      split_ifs
      · have h1 : |lam + ρ * V 0 + (1 - ρ) * V (j + 1)| ≤
            |lam| + |ρ * V 0| + |(1 - ρ) * V (j + 1)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rw [abs_mul, abs_mul, abs_of_pos hρ₀, abs_of_pos (sub_pos.mpr hρ₁)] at h1
        have h2 := mul_le_mul hρ₁.le (hV_bd 0) (abs_nonneg _) zero_le_one
        have h3 := mul_le_mul (by linarith : 1 - ρ ≤ 1) (hV_bd (j + 1)) (abs_nonneg _) zero_le_one
        linarith
      · exact (hV_bd (j + 1)).trans (by linarith [abs_nonneg lam])
    have hθV : |θ + V j| ≤ |θ| + K := (abs_add_le θ (V j)).trans (add_le_add le_rfl (hV_bd j))
    dsimp only [gap]
    have h1 := (abs_sub _ _).trans
      (add_le_add (abs_add_le (maoiiSeq N p r j)
        (if m ≤ j then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1))) hθV)
    linarith [hm_bd j, hbr]
  have hs_gap := summable_mul_bounded hπ_nn hπ_sum hgap_bound
  have hs_c := summable_mul_bounded hπ_nn hπ_sum (w := fun j ↦ maoiiSeq N p r j +
    if m ≤ j then lam else 0) (B := 1 / r + |lam|) fun j ↦
      (abs_add_le _ _).trans (add_le_add (hm_bd j) (by split_ifs <;> simp))
  have hs_θ := hπ_sum.mul_right θ
  have hs_V := summable_mul_bounded hπ_nn hπ_sum (w := V) (B := K) hV_bd
  have hs_V0 := (summable_mul_bounded hπ_nn hπ_sum (w := fun j ↦ if m ≤ j then ρ else 0)
    (B := ρ) fun j ↦ by split_ifs <;> simp [abs_of_pos hρ₀, hρ₀.le]).mul_right (V 0)
  have hs_V1 : Summable (fun j ↦ π (j + 1) * V (j + 1)) := hs_V.comp_injective Nat.succ_injective
  have h0_bal : (∑' j, (π j * (if m ≤ j then ρ else 0)) * V 0) = π 0 * V 0 := by
    rw [tsum_mul_right]; congr 1
    refine (tsum_congr fun j ↦ ?_).trans (stationaryDistCase1_balance hρ₀ hρ₁.le m 0)
    rw [dtmcStepProb_apply]; dsimp only [π]
    by_cases hmj : m ≤ j
    · simp [hmj]
    · simp [hmj]
  have hsucc_bal : ∀ j, π j * (if m ≤ j then 1 - ρ else 1) = π (j + 1) := fun j ↦ by
    dsimp only [π]; rw [← stationaryDistCase1_balance hρ₀ hρ₁.le m (j + 1),
      tsum_mul_dtmcStepProb_succ]; simp
  have hV_shift : (∑' j, π j * V j) = π 0 * V 0 + ∑' j, π (j + 1) * V (j + 1) := by
    calc (∑' j, π j * V j)
        = (∑ i ∈ Finset.range 1, π i * V i) + ∑' j, π (j + 1) * V (j + 1) :=
          tsum_eq_sum_add_tail hs_V 1
      _ = π 0 * V 0 + ∑' j, π (j + 1) * V (j + 1) := by rw [Finset.sum_range_one]
  have hfun : (fun j ↦ π j * gap j) = fun j ↦
      ((π j * (maoiiSeq N p r j + if m ≤ j then lam else 0)) - π j * θ) +
      (((π j * (if m ≤ j then ρ else 0)) * V 0 + π (j + 1) * V (j + 1)) - π j * V j) :=
    funext fun j ↦ by rw [← hsucc_bal j]; dsimp only [gap]; split_ifs <;> ring
  have htsum_zero : (∑' j, π j * gap j) = 0 := by
    rw [hfun, (hs_c.sub hs_θ).tsum_add ((hs_V0.add hs_V1).sub hs_V), hs_c.tsum_sub hs_θ,
      (hs_V0.add hs_V1).tsum_sub hs_V, hs_V0.tsum_add hs_V1,
      stationaryDistCase1_cost_tsum_eq hN hp hr hr1 hpr hρ₀ hρ₁.le lam m, hcost,
      tsum_mul_right, tsum_stationaryDistCase1 hρ₀ hρ₁.le m, one_mul, sub_self, zero_add,
      h0_bal, hV_shift]; ring
  intro j
  have hterm_zero : π j * gap j = 0 := by
    by_contra hne
    have hpos : 0 < π j * gap j := lt_of_le_of_ne (mul_nonneg (hπ_nn j) (hgap_nn j)) (Ne.symm hne)
    have h1 : π j * gap j ≤ ∑ i ∈ Finset.range (j + 1), π i * gap i :=
      Finset.single_le_sum (fun i _ ↦ mul_nonneg (hπ_nn i) (hgap_nn i))
        (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have h2 : 0 ≤ ∑' k, π (k + (j + 1)) * gap (k + (j + 1)) :=
      tsum_nonneg fun k ↦ mul_nonneg (hπ_nn _) (hgap_nn _)
    rw [tsum_eq_sum_add_tail hs_gap (j + 1)] at htsum_zero; linarith
  have hgj : gap j = 0 := (mul_eq_zero.mp hterm_zero).resolve_left (hπ_pos j).ne'
  have hmin : min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)) =
      if m ≤ j then lam + ρ * V 0 + (1 - ρ) * V (j + 1) else V (j + 1) := by
    have hb := hBell j; dsimp only [gap] at hgj; linarith
  refine ⟨fun hmj ↦ ?_, fun hjm ↦ ?_⟩
  · rw [ite_eq_left hmj] at hmin
    linarith [min_le_left (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))]
  · rw [ite_eq_right (Nat.not_le_of_gt hjm)] at hmin
    linarith [min_le_right (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))]

/-- Theorem 5 (`λ < λ_l`): identifies the exact causal-policy optimal average cost `C^*` and an
attaining optimal threshold `n^*` in the monotone regime, together with a Bellman potential
witness `(V, K)` at `(C^*, n^*)`. -/
theorem optimal_causalPolicy_cost_of_lt_lambdaLimit (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (lam : ℝ) (hlam : 0 ≤ lam) (hlt : lam < lambdaLimit N r ρ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
    let avg := fun ψ (T : ℕ) ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ
    ∃ nStar : ℕ,
      let cStar := avgMaoiiCase1 N p r ρ nStar + lam * avgActiveCase1 ρ nStar
      (∀ k : ℕ, cStar ≤ avgMaoiiCase1 N p r ρ k + lam * avgActiveCase1 ρ k) ∧
      (nStar = 0 → lam ≤ lambdaThreshCase1 N p r ρ 0) ∧
      (∀ m, nStar = m + 1 →
        lambdaThreshCase1 N p r ρ m < lam ∧ lam ≤ lambdaThreshCase1 N p r ρ (m + 1)) ∧
      Tendsto (avg (thresholdCausalPolicy N nStar)) atTop (𝓝 cStar) ∧
      (⨅ ψ : CausalPolicy N, Filter.limsup (avg ψ) atTop) = cStar ∧
      (⨅ ψ : CausalPolicy N, Filter.liminf (avg ψ) atTop) = cStar ∧
      (∀ ψ : CausalPolicy N,
        cStar ≤ Filter.liminf (avg ψ) atTop ∧ cStar ≤ Filter.limsup (avg ψ) atTop) ∧
      ∃ (V : ℕ → ℝ) (K : ℝ), 0 ≤ K ∧ V 0 = 0 ∧ (∀ j, 0 ≤ V j ∧ V j ≤ K) ∧
        (∀ j, cStar + V j = maoiiSeq N p r j +
          min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) ∧
        (∀ j, (nStar ≤ j → lam + ρ * V 0 + (1 - ρ) * V (j + 1) ≤ V (j + 1)) ∧
          (j < nStar → V (j + 1) ≤ lam + ρ * V 0 + (1 - ρ) * V (j + 1))) := by
  classical
  have : NeZero N := ⟨by omega⟩; intro _ μ avg
  have htend_lam := tendsto_lambdaThreshCase1 N hN hp hr hr1 hpr hρ₀ hρ₁.le
  have hex : ∃ n : ℕ, lam ≤ lambdaThreshCase1 N p r ρ n := by
    obtain ⟨n, hn⟩ := ((tendsto_order.1 htend_lam).1 lam hlt).exists; exact ⟨n, hn.le⟩
  let nStar := Nat.find hex
  let cStar := avgMaoiiCase1 N p r ρ nStar + lam * avgActiveCase1 ρ nStar
  have hn0 : nStar = 0 → lam ≤ lambdaThreshCase1 N p r ρ 0 := fun h0 ↦ h0 ▸ Nat.find_spec hex
  have hns : ∀ m, nStar = m + 1 →
      lambdaThreshCase1 N p r ρ m < lam ∧ lam ≤ lambdaThreshCase1 N p r ρ (m + 1) := fun m hm ↦
    ⟨not_le.mp (Nat.find_min hex (by dsimp only [nStar] at hm; rw [hm]; exact Nat.lt_succ_self m)),
      hm ▸ Nat.find_spec hex⟩
  have hmin_k : ∀ k : ℕ, cStar ≤ avgMaoiiCase1 N p r ρ k + lam * avgActiveCase1 ρ k := fun k ↦ by
    dsimp only [cStar]
    simp_rw [avgActiveCase1_eq hρ₀ hρ₁.le, mul_one_div]
    cases h : nStar with
    | zero => simpa using optimal_threshold_case1_zero N hN hp hr hr1 hpr habs hρ₀ hρ₁ (hn0 h) k
    | succ m =>
      obtain ⟨h1, h2⟩ := hns m h
      simpa using optimal_threshold_case1_succ N hN hp hr hr1 hpr habs hρ₀ hρ₁ m h1 h2 k
  have hcStar_le_lim : cStar ≤ (N - 1 : ℝ) / ((N : ℝ) * r) := by
    have hcost_eq : ∀ k : ℕ, avgMaoiiCase1 N p r ρ k + lam * avgActiveCase1 ρ k =
        avgMaoiiCase1 N p r ρ k + lam / ((k : ℝ) * ρ + 1) := fun k ↦ by
      rw [avgActiveCase1_eq hρ₀ hρ₁.le k]; ring
    exact ge_of_tendsto ((tendsto_case1_cost N hN hp hr hr1 hpr hρ₀ hρ₁.le lam).congr fun k ↦
      (hcost_eq k).symm) (Eventually.of_forall hmin_k)
  obtain ⟨θ, φStar, hφ_eq, hφ_tend, _, _, hlb⟩ :=
    optimal_causalPolicy_of_monotone N hN μ₀ p r hp hr hr1 hpr habs ρ hρ₀ hρ₁.le lam hlam
  have htend_s :=
    thresholdCausalPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam nStar
  have hθ_le : θ ≤ cStar := (hlb (thresholdCausalPolicy N nStar)).1.trans_eq htend_s.2.2.2
  have hc_le_θ : cStar ≤ θ := by
    rcases hφ_eq with ⟨m, rfl⟩ | rfl
    · have ht_m :=
        (thresholdCausalPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam m).2.1
      rw [← tendsto_nhds_unique ht_m hφ_tend]; exact hmin_k m
    · have ht_inf :=
        (neverTransmitPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀.le hρ₁.le lam).2.1
      rw [← tendsto_nhds_unique ht_inf hφ_tend]; exact hcStar_le_lim
  have hθ_eq : θ = cStar := le_antisymm hθ_le hc_le_θ
  have hlb' : ∀ ψ : CausalPolicy N,
      cStar ≤ Filter.liminf (avg ψ) atTop ∧ cStar ≤ Filter.limsup (avg ψ) atTop := by
    simpa only [hθ_eq] using hlb
  obtain ⟨hsup_eq, hinf_eq⟩ := ciInf_avgCost_eq_of_attain avg (thresholdCausalPolicy N nStar)
    cStar htend_s.2.2.1 htend_s.2.2.2 hlb'
  obtain ⟨θ', V, nOpt, hV0, hVK, _, hBell, hthresh⟩ :=
    average_bellman_threshold_of_monotone N hN p r hp hr hr1 hpr habs ρ hρ₀ hρ₁.le lam hlam
  have hlb_V : ∀ ψ : CausalPolicy N,
      θ' ≤ Filter.liminf (avg ψ) atTop ∧ θ' ≤ Filter.limsup (avg ψ) atTop := fun ψ ↦ by
    obtain ⟨h1, _, h3⟩ := avgCost_bellman_limsup_lower_bound μ₀ p r hp hr hr1 hpr ρ hρ₀.le hρ₁.le
      lam hlam θ' V ((1 / r + lam) / ρ) hV0 hVK hBell ψ
    exact ⟨h1, h3⟩
  have hθ'_le : θ' ≤ cStar := (hlb_V (thresholdCausalPolicy N nStar)).1.trans_eq htend_s.2.2.2
  have hc_le_θ' : cStar ≤ θ' := by
    cases nOpt with
    | top =>
      have hg := policyOfActive_avgCost_tendsto μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
        (fun _ ↦ false) lam θ' V ((1 / r + lam) / ρ) hVK hBell fun j ↦
          ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ by
            have hdiff := (hthresh j).1 (WithTop.coe_lt_top j); rw [avgActionDiff_def] at hdiff
            linarith⟩
      rw [← neverTransmitPolicy_def N] at hg
      have ht_inf :=
        (neverTransmitPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀.le hρ₁.le lam).2.1
      exact hcStar_le_lim.trans_eq (tendsto_nhds_unique ht_inf hg.2.1)
    | coe m =>
      have hg := policyOfActive_avgCost_tendsto μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
        (fun k ↦ decide (m ≤ k)) lam θ' V ((1 / r + lam) / ρ) hVK hBell fun j ↦
          ⟨fun hj ↦ by
            have hdiff := (hthresh j).2 (WithTop.coe_le_coe.mpr (of_decide_eq_true hj))
            rw [avgActionDiff_def] at hdiff; linarith,
           fun hj ↦ by
            have hdiff := (hthresh j).1
              (WithTop.coe_lt_coe.mpr (Nat.lt_of_not_ge (of_decide_eq_false hj)))
            rw [avgActionDiff_def] at hdiff; linarith⟩
      rw [← thresholdCausalPolicy_def N m] at hg
      have ht_m :=
        (thresholdCausalPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam m).2.1
      rw [← tendsto_nhds_unique ht_m hg.2.1]; exact hmin_k m
  rw [le_antisymm hθ'_le hc_le_θ'] at hBell
  exact ⟨nStar, hmin_k, hn0, hns, htend_s.2.1, hsup_eq, hinf_eq, hlb',
    V, (1 / r + lam) / ρ, by positivity, hV0, hVK, hBell,
    bellman_greedy_of_case1_cost_eq N hN hp hr hr1 hpr hρ₀ hρ₁ V ((1 / r + lam) / ρ) hVK hBell
      nStar rfl⟩

/-- Theorem 5 (`λ ≥ λ_l`): identifies the exact causal-policy optimal average cost
`C^* = (N - 1) / (N * r)` and proves attainment by `neverTransmitPolicy N`. -/
theorem optimal_causalPolicy_cost_of_lambdaLimit_le (N : ℕ) (hN : 2 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r) (hr1 : r < 1)
    (hpr : p + (N - 1 : ℝ) * r = 1) (habs : |p - r| ≤ 1 - r) (ρ : ℝ) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) (lam : ℝ) (hlam : 0 ≤ lam) (hle : lambdaLimit N r ρ ≤ lam) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀.le hρ₁.le
    let cStar := (N - 1 : ℝ) / ((N : ℝ) * r)
    let avg := fun ψ (T : ℕ) ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, ∫ ω, policyStageCost ψ lam t ω ∂μ
    (∀ k : ℕ, cStar < avgMaoiiCase1 N p r ρ k + lam * avgActiveCase1 ρ k) ∧
    Tendsto (avg (neverTransmitPolicy N)) atTop (𝓝 cStar) ∧
    (⨅ ψ : CausalPolicy N, Filter.limsup (avg ψ) atTop) = cStar ∧
    (⨅ ψ : CausalPolicy N, Filter.liminf (avg ψ) atTop) = cStar ∧
    ∀ ψ : CausalPolicy N,
      cStar ≤ Filter.liminf (avg ψ) atTop ∧ cStar ≤ Filter.limsup (avg ψ) atTop := by
  have : NeZero N := ⟨by omega⟩; intro _ μ cStar avg
  have hstrict_k : ∀ k : ℕ, cStar < avgMaoiiCase1 N p r ρ k + lam * avgActiveCase1 ρ k := fun k ↦ by
    rw [avgActiveCase1_eq hρ₀ hρ₁.le k, mul_one_div]
    exact (optimal_threshold_case1_inf N hN hp hr hr1 hpr habs hρ₀ hρ₁ hle).2.2 k
  obtain ⟨θ, φStar, hφ_eq, hφ_tend, _, _, hlb⟩ :=
    optimal_causalPolicy_of_monotone N hN μ₀ p r hp hr hr1 hpr habs ρ hρ₀ hρ₁.le lam hlam
  have ht_inf := neverTransmitPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀.le hρ₁.le lam
  have hθ_le : θ ≤ cStar := (hlb (neverTransmitPolicy N)).1.trans_eq ht_inf.2.2.2
  have hc_le_θ : cStar ≤ θ := by
    rcases hφ_eq with ⟨m, rfl⟩ | rfl
    · have ht_m :=
        (thresholdCausalPolicy_avgCost_tendsto N hN μ₀ p r hp hr hr1 hpr ρ hρ₀ hρ₁ lam m).2.1
      rw [← tendsto_nhds_unique ht_m hφ_tend]; exact (hstrict_k m).le
    · rw [← tendsto_nhds_unique ht_inf.2.1 hφ_tend]
  have hlb' : ∀ ψ : CausalPolicy N,
      cStar ≤ Filter.liminf (avg ψ) atTop ∧ cStar ≤ Filter.limsup (avg ψ) atTop := by
    simpa only [le_antisymm hθ_le hc_le_θ] using hlb
  obtain ⟨hsup_eq, hinf_eq⟩ := ciInf_avgCost_eq_of_attain avg (neverTransmitPolicy N)
    cStar ht_inf.2.2.1 ht_inf.2.2.2 hlb'
  exact ⟨hstrict_k, ht_inf.2.1, hsup_eq, hinf_eq, hlb'⟩

end RegimeCostOptimality

end Papers.arxiv_2210_09681

end
