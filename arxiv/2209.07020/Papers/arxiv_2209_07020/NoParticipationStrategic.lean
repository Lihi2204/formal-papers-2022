module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "Quantification of Market Power Mitigation via Efficient Aggregation of Distributed
   Energy Resources", arXiv:2209.07020, https://arxiv.org/abs/2209.07020. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07020.Basic
public import Papers.arxiv_2209_07020.NoParticipationUtility
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No-Participation Strategic Equilibrium (`arxiv-2209.07020`, Section IV.B)

Formalization of Section IV.B (strategic bidding without prosumer participation) from
`arXiv:2209.07020`, together with a concrete admissible counterexample market documenting
non-uniqueness of positive fixed points and failure of unconditional Nash equilibrium across
prosumer entry thresholds.

## Main declarations

- `PowerMarket.exists_isNoPartFixedPoint_pos`: existence of a positive fixed point `y^{SN}` of
  the generator supply equation under `IsAdmissible`.
- `PowerMarket.zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint`,
  `PowerMarket.priceGapNoPart_eq`, `PowerMarket.priceStrategicNoPart_gt_α`,
  `PowerMarket.priceStrategicNoPart_eq_noPartClearingPrice`,
  `PowerMarket.zStrategicNoPart_eq_noPartOptAllocation`, `PowerMarket.zStrategicNoPart_pos_iff`,
  `PowerMarket.zStrategicNoPart_eq_zero_of_notMem`,
  `PowerMarket.zStrategicNoPart_eq_formula_of_mem`, `PowerMarket.sum_zStrategicNoPart`.
- `PowerMarket.strategicNoPartBid`, `PowerMarket.strategicNoPartBid_eq_formula`,
  `PowerMarket.lem_bidsn_deriv_match`, `PowerMarket.lem_bidsn_so_assigns`: linear strategic
  generator bids and system-operator optimality.
- `PowerMarket.apparentSocialWelfareNoPart`, `PowerMarket.IsStrategicNoPartKKT`,
  `PowerMarket.noPartGenPayoff`, `PowerMarket.prop_power2n_so_optimal`,
  `PowerMarket.prop_power2n_kkt`, `PowerMarket.prop_power2n_prosumer`,
  `PowerMarket.prop_power2n_welfare_closed`,
  `PowerMarket.prop_power2n_generator_regime_optimal`,
  `PowerMarket.prop_power2n_generator_nash_iff`,
  `PowerMarket.prop_power2n_generator_nash_of_card_above_alpha_le_one`.
- `PowerMarket.erratumStrategicNoPartMarket` and
  `PowerMarket.erratum_noPartFixedPoint_multiplicity_and_not_nash`.

## Source correspondence

- `\label{eq:sopns}`, `\label{eq:genpsn}`, `\label{eq:lambsn}`, `\label{eq:yjsn}`,
  `\label{eq:bidsconn}` (`CDC22-arXiv.tex:400-496`): `apparentSocialWelfareNoPart`,
  `noPartGenPayoff`, `exists_isNoPartFixedPoint_pos`, `lem_bidsn_deriv_match`.
- `\label{lem:bidsn}`, `\label{bidsn}` (`CDC22-arXiv.tex:499-507`): `strategicNoPartBid`,
  `strategicNoPartBid_eq_formula`, `lem_bidsn_so_assigns`.
- `\label{prop:power2n}`, `\label{eq:zsysn}`, `\label{eq:zsysysn}` (`CDC22-arXiv.tex:511-530`),
  `\label{fig:sw}` (`CDC22-arXiv.tex:469-470`): `IsStrategicNoPartKKT`, `prop_power2n_prosumer`,
  `prop_power2n_so_optimal`, `prop_power2n_kkt`, `prop_power2n_welfare_closed`,
  `prop_power2n_generator_regime_optimal`, `prop_power2n_generator_nash_iff`,
  `prop_power2n_generator_nash_of_card_above_alpha_le_one`.
-/

namespace Papers.arxiv_2209_07020

public section

noncomputable section

open scoped BigOperators

namespace PowerMarket

variable {n N : ℕ} (M : PowerMarket n N)

/-! ### 1. Positive Fixed Points of `eq:yjsn` and Core Identities -/

theorem IsNoPartFixedPoint.pos {M : PowerMarket n N} {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) : 0 < ySN :=
  ((M.isNoPartFixedPoint_iff ySN).mp hy).1

theorem IsNoPartFixedPoint.eq {M : PowerMarket n N} {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) : ySN = (N : ℝ) * M.noPartFixedPointRHS ySN :=
  ((M.isNoPartFixedPoint_iff ySN).mp hy).2

private def prefixFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)

private def prefixSupply {n N : ℕ} (M : PowerMarket n N) (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ℝ :=
  ((N : ℝ) / ((N : ℝ) + 1)) * ∑ j ∈ prefixFinset n k, M.zTruthfulFull (σ j)

private lemma prefix_sum_pos {M : PowerMarket n N} (h : M.IsAdmissible) (σ : Equiv.Perm (Fin n))
    {k : ℕ} (hk : 0 < k) (hz : ∀ j : Fin n, (j : ℕ) < k → 0 < M.zTruthfulFull (σ j)) :
    0 < ∑ j' ∈ prefixFinset n k, M.zTruthfulFull (σ j') :=
  Finset.sum_pos (fun j' hj' ↦ hz j' (Finset.mem_filter.mp hj').2)
    ⟨⟨0, h.n_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩

private lemma zTruthfulFull_sum_le_supplyThreshold_of_le_alpha (h : M.IsAdmissible)
    (A : Finset (Fin n)) {i₀ : Fin n} (hi₀ : M.marginalAtCapacity i₀ ≤ M.α) :
    ∑ i ∈ A, M.zTruthfulFull i ≤ M.supplyThreshold i₀ := by
  calc ∑ i ∈ A, M.zTruthfulFull i
      ≤ ∑ i ∈ A, max ((M.marginalAtCapacity i - M.marginalAtCapacity i₀) / (-(2 * M.a i))) 0 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [M.zTruthfulFull_eq_sensitivity_mul (h.a_ne_zero i)]
        have hstep := mul_le_mul_of_nonneg_right (sub_le_sub_left hi₀ (M.marginalAtCapacity i))
          (le_of_lt (M.sensitivity_pos (h.a_neg i)))
        have hdiv : (M.marginalAtCapacity i - M.marginalAtCapacity i₀) * M.sensitivity i =
            (M.marginalAtCapacity i - M.marginalAtCapacity i₀) / (-(2 * M.a i)) := by
          rw [sensitivity_apply]; ring
        exact le_trans hstep (by rw [hdiv]; exact le_max_left _ _)
    _ ≤ ∑ i : Fin n,
          max ((M.marginalAtCapacity i - M.marginalAtCapacity i₀) / (-(2 * M.a i))) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦ le_max_right _ _
    _ = M.supplyThreshold i₀ := (M.supplyThreshold_apply i₀).symm

private lemma isNoPartFixedPoint_of_prefix (h : M.IsAdmissible) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk_pos : 0 < k)
    (hz_pos : ∀ j : Fin n, (j : ℕ) < k → 0 < M.zTruthfulFull (σ j))
    (hth_lt : ∀ j : Fin n, (j : ℕ) < k → M.supplyThreshold (σ j) < prefixSupply M σ k)
    (hth_ge : ∀ m : Fin n, k ≤ (m : ℕ) → prefixSupply M σ k ≤ M.supplyThreshold (σ m)) :
    M.IsNoPartFixedPoint (prefixSupply M σ k) := by
  have hact : M.activeProsumers (prefixSupply M σ k) = (prefixFinset n k).image σ := by
    ext i; rw [mem_activeProsumers_iff, Finset.mem_image]; constructor
    · intro hi
      refine ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply i⟩
      by_contra hnot; rw [not_lt] at hnot
      have hge := hth_ge (σ.symm i) hnot; rw [σ.apply_symm_apply i] at hge; linarith
    · rintro ⟨j, hj, rfl⟩; exact hth_lt j (Finset.mem_filter.mp hj).2
  have hsum_eq : ∑ i ∈ M.activeProsumers (prefixSupply M σ k),
        ((M.α - M.b i) / (2 * M.a i) - M.C i) =
      ∑ j' ∈ prefixFinset n k, M.zTruthfulFull (σ j') := by
    rw [hact, Finset.sum_image (fun x _ y _ hxy ↦ σ.injective hxy)]
    exact Finset.sum_congr rfl fun j' _ ↦ by rw [zTruthfulFull_apply]; ring
  rw [isNoPartFixedPoint_iff]
  refine ⟨mul_pos (div_pos (Nat.cast_pos.mpr h.N_pos) (by positivity))
    (prefix_sum_pos h σ hk_pos hz_pos), ?_⟩
  rw [noPartFixedPointRHS_def, hsum_eq, prefixSupply]; ring

private lemma exists_next_block {n N : ℕ} (M : PowerMarket n N) (σ : Equiv.Perm (Fin n))
    (hanti : Antitone (M.marginalAtCapacity ∘ σ)) (k : ℕ) (hk : k < n) :
    ∃ k' : ℕ, k < k' ∧ k' ≤ n ∧ ∀ j : Fin n, k ≤ (j : ℕ) → (j : ℕ) < k' →
      M.marginalAtCapacity (σ j) = M.marginalAtCapacity (σ ⟨k, hk⟩) := by
  set S : Finset (Fin n) := Finset.univ.filter (fun m : Fin n ↦
    k ≤ (m : ℕ) ∧ M.marginalAtCapacity (σ m) < M.marginalAtCapacity (σ ⟨k, hk⟩))
  refine ⟨if hS : S.Nonempty then (S.min' hS : ℕ) else n, ?_, ?_, fun j hjk hjk' ↦ ?_⟩
  · split_ifs with hS
    · have hm := (Finset.mem_filter.mp (S.min'_mem hS)).2
      refine lt_of_le_of_ne hm.1 fun heq ↦ ?_
      have hfin : S.min' hS = ⟨k, hk⟩ := Fin.ext heq.symm; rw [hfin] at hm; exact lt_irrefl _ hm.2
    · exact hk
  · split_ifs with hS; exacts [le_of_lt (S.min' hS).isLt, le_rfl]
  · refine le_antisymm (hanti (show (⟨k, hk⟩ : Fin n) ≤ j from hjk)) (not_lt.mp fun hlt ↦ ?_)
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, hlt⟩
    have hk'_le_j : (if hS : S.Nonempty then (S.min' hS : ℕ) else n) ≤ (j : ℕ) := by
      split_ifs with hS; exacts [S.min'_le j hj_mem, absurd ⟨j, hj_mem⟩ hS]
    omega

private lemma supplyThreshold_sigma_eq_of_marginal {n N : ℕ} (M : PowerMarket n N)
    (σ : Equiv.Perm (Fin n)) {j k0 : Fin n}
    (hv : M.marginalAtCapacity (σ j) = M.marginalAtCapacity (σ k0)) :
    M.supplyThreshold (σ j) = M.supplyThreshold (σ k0) := by
  rw [← M.totalDemandAtPrice_marginalAtCapacity (σ j),
    ← M.totalDemandAtPrice_marginalAtCapacity (σ k0), hv]

private lemma exists_fixedPoint_from_block {n N : ℕ} (M : PowerMarket n N)
    (σ : Equiv.Perm (Fin n)) (h : M.IsAdmissible) (hanti : Antitone (M.marginalAtCapacity ∘ σ))
    (k : ℕ) (hk_pos : 0 < k) (hk_le : k ≤ n)
    (hz_pos : ∀ j : Fin n, (j : ℕ) < k → 0 < M.zTruthfulFull (σ j))
    (hth_lt : ∀ j : Fin n, (j : ℕ) < k → M.supplyThreshold (σ j) < prefixSupply M σ k) :
    ∃ ySN, M.IsNoPartFixedPoint ySN := by
  by_cases hk : k < n
  · have hth_mono : Monotone (M.supplyThreshold ∘ σ) := fun j₁ j₂ hle ↦ by
      change M.supplyThreshold (σ j₁) ≤ M.supplyThreshold (σ j₂)
      rw [← M.totalDemandAtPrice_marginalAtCapacity (σ j₁),
        ← M.totalDemandAtPrice_marginalAtCapacity (σ j₂)]
      exact M.totalDemandAtPrice_antitone h.a_neg (hanti hle)
    by_cases hstop : prefixSupply M σ k ≤ M.supplyThreshold (σ ⟨k, hk⟩)
    · exact ⟨prefixSupply M σ k, isNoPartFixedPoint_of_prefix M h σ k hk_pos hz_pos hth_lt
        fun m hm ↦ le_trans hstop (hth_mono (show (⟨k, hk⟩ : Fin n) ≤ m from hm))⟩
    · rw [not_le] at hstop
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hG_lt : prefixSupply M σ k < ∑ j' ∈ prefixFinset n k, M.zTruthfulFull (σ j') := by
        have hfac : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr (by linarith)
        rw [prefixSupply]; nlinarith [prefix_sum_pos h σ hk_pos hz_pos]
      have hv_gt : M.α < M.marginalAtCapacity (σ ⟨k, hk⟩) := by
        by_contra hle; rw [not_lt] at hle
        have hbound := M.zTruthfulFull_sum_le_supplyThreshold_of_le_alpha h
          ((prefixFinset n k).image σ) hle
        rw [Finset.sum_image (fun x _ y _ hxy ↦ σ.injective hxy)] at hbound; linarith
      obtain ⟨k', hk'_gt, hk'_le, hblock_v⟩ := exists_next_block M σ hanti k hk
      have hz_pos' : ∀ j : Fin n, (j : ℕ) < k' → 0 < M.zTruthfulFull (σ j) := fun j hj ↦ by
        by_cases hjk : (j : ℕ) < k
        · exact hz_pos j hjk
        · rw [not_lt] at hjk; rw [M.zTruthfulFull_pos_iff (h.a_neg (σ j)),
            hblock_v j hjk hj]; exact hv_gt
      have hsum_lt : ∑ j' ∈ prefixFinset n k, M.zTruthfulFull (σ j') <
          ∑ j' ∈ prefixFinset n k', M.zTruthfulFull (σ j') :=
        Finset.sum_lt_sum_of_subset
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_trans (Finset.mem_filter.mp hj).2 hk'_gt⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'_gt⟩) (by simp [prefixFinset])
          (hz_pos' ⟨k, hk⟩ hk'_gt) fun j hj _ ↦ le_of_lt (hz_pos' j (Finset.mem_filter.mp hj).2)
      have hG_lt_G' : prefixSupply M σ k < prefixSupply M σ k' := by
        rw [prefixSupply, prefixSupply]
        exact mul_lt_mul_of_pos_left hsum_lt (div_pos (Nat.cast_pos.mpr h.N_pos) hN1)
      have hth_lt' :
          ∀ j : Fin n, (j : ℕ) < k' → M.supplyThreshold (σ j) < prefixSupply M σ k' := by
        intro j hj; by_cases hjk : (j : ℕ) < k
        · exact lt_trans (hth_lt j hjk) hG_lt_G'
        · rw [not_lt] at hjk
          rw [supplyThreshold_sigma_eq_of_marginal M σ (hblock_v j hjk hj)]
          exact lt_trans hstop hG_lt_G'
      have : n - k' < n - k := by omega
      exact exists_fixedPoint_from_block M σ h hanti k' (lt_trans hk_pos hk'_gt) hk'_le
        hz_pos' hth_lt'
  · exact ⟨_, isNoPartFixedPoint_of_prefix M h σ k hk_pos hz_pos hth_lt
      fun m hm ↦ absurd hm (not_le_of_gt (lt_of_lt_of_le m.isLt (by omega)))⟩
termination_by n - k

/-- Under `IsAdmissible`, there exists at least one positive fixed point `y^{SN}` satisfying
`IsNoPartFixedPoint`. -/
theorem exists_isNoPartFixedPoint_pos (h : M.IsAdmissible) :
    ∃ ySN, M.IsNoPartFixedPoint ySN := by
  obtain ⟨σ, hanti⟩ := M.exists_perm_antitone_marginalAtCapacity
  obtain ⟨i_max, hi_max⟩ := h.exists_marginalAtCapacity_gt
  have hv0 : M.α < M.marginalAtCapacity (σ ⟨0, h.n_pos⟩) := by
    have hle : M.marginalAtCapacity (σ (σ.symm i_max)) ≤ M.marginalAtCapacity (σ ⟨0, h.n_pos⟩) :=
      hanti (show (⟨0, h.n_pos⟩ : Fin n) ≤ σ.symm i_max from Nat.zero_le _)
    rw [σ.apply_symm_apply i_max] at hle; exact lt_of_lt_of_le hi_max hle
  obtain ⟨k₁, hk₁_pos, hk₁_le, hblock_v⟩ := exists_next_block M σ hanti 0 h.n_pos
  have hz_pos : ∀ j : Fin n, (j : ℕ) < k₁ → 0 < M.zTruthfulFull (σ j) := fun j hj ↦ by
    rw [M.zTruthfulFull_pos_iff (h.a_neg (σ j)), hblock_v j (Nat.zero_le _) hj]; exact hv0
  have hG₁_pos : 0 < prefixSupply M σ k₁ := by
    rw [prefixSupply]
    exact mul_pos (div_pos (Nat.cast_pos.mpr h.N_pos) (by positivity))
      (prefix_sum_pos h σ hk₁_pos hz_pos)
  have hth0 : M.supplyThreshold (σ ⟨0, h.n_pos⟩) = 0 := by
    rw [supplyThreshold_apply]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hle : M.marginalAtCapacity (σ (σ.symm i')) ≤ M.marginalAtCapacity (σ ⟨0, h.n_pos⟩) :=
      hanti (show (⟨0, h.n_pos⟩ : Fin n) ≤ σ.symm i' from Nat.zero_le _)
    rw [σ.apply_symm_apply i'] at hle
    exact max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith [h.a_neg i']))
  exact exists_fixedPoint_from_block M σ h hanti k₁ hk₁_pos hk₁_le hz_pos fun j hj ↦ by
    rw [supplyThreshold_sigma_eq_of_marginal M σ (hblock_v j (Nat.zero_le _) hj), hth0]
    exact hG₁_pos

/-- Every active prosumer at any positive fixed point `ySN` has `2 a_i C_i + b_i > α`. -/
theorem alpha_lt_marginalAtCapacity_of_mem_activeProsumers_of_isNoPartFixedPoint
    (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) {i : Fin n}
    (hi : i ∈ M.activeProsumers ySN) : M.α < M.marginalAtCapacity i := by
  by_contra hle; rw [not_lt] at hle
  have hbound := M.zTruthfulFull_sum_le_supplyThreshold_of_le_alpha h (M.activeProsumers ySN) hle
  have hsum_eq : ∑ j ∈ M.activeProsumers ySN, M.zTruthfulFull j =
      ((N : ℝ) + 1) * M.noPartFixedPointRHS ySN := by
    rw [noPartFixedPointRHS_def, mul_div_cancel₀ _ (by positivity)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [zTruthfulFull_apply]; ring
  have hy_eq : ySN = (N : ℝ) * M.noPartFixedPointRHS ySN := hy.eq
  have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h.N_pos
  have hrhs_pos : 0 < M.noPartFixedPointRHS ySN := by nlinarith [hy.pos]
  have hy_lt : ySN < ∑ j ∈ M.activeProsumers ySN, M.zTruthfulFull j := by rw [hsum_eq]; linarith
  rw [mem_activeProsumers_iff] at hi; linarith

/-- Every active prosumer at any positive fixed point `ySN` satisfies `0 < z_i^T`. -/
theorem zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint
    (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) {i : Fin n}
    (hi : i ∈ M.activeProsumers ySN) : 0 < M.zTruthfulFull i :=
  (M.zTruthfulFull_pos_iff (h.a_neg i)).mpr
    (M.alpha_lt_marginalAtCapacity_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi)

/-- Closed-form expression for the strategic price gap `δ^N = λ^{SN} - α`. -/
theorem priceGapNoPart_eq (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.priceGapNoPart ySN = (∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i) /
      (((N : ℝ) + 1) * ∑ i ∈ M.activeProsumers ySN, M.sensitivity i) := by
  have hS0 : (∑ i ∈ M.activeProsumers ySN, M.sensitivity i) ≠ 0 :=
    ne_of_gt (h.sum_active_sensitivity_pos hy.pos)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hinv : ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i) =
      -(∑ i ∈ M.activeProsumers ySN, M.sensitivity i) := by
    simp_rw [M.inv_two_mul_a_eq_neg_sensitivity, Finset.sum_neg_distrib]
  have hz_sum : ∑ i ∈ M.activeProsumers ySN, (M.C i + M.b i / (2 * M.a i)) =
      M.α * (∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) -
        ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zTruthfulFull_apply]; have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
  rw [priceGapNoPart_def, priceTruthful_def, priceStrategicNoPart_def, hz_sum, hinv]
  field_simp [hS0, hN1]; ring

theorem priceGapNoPart_pos (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    0 < M.priceGapNoPart ySN := by
  rw [M.priceGapNoPart_eq h hy]
  exact div_pos
    (Finset.sum_pos
      (fun i hi ↦ M.zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi)
      (h.activeProsumers_nonempty hy.pos))
    (mul_pos (by positivity) (h.sum_active_sensitivity_pos hy.pos))

theorem priceStrategicNoPart_gt_α (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.α < M.priceStrategicNoPart ySN := by
  have hgap := M.priceGapNoPart_pos h hy
  rw [priceGapNoPart_def, priceTruthful_def] at hgap; linarith

theorem priceStrategicNoPart_eq_noPartClearingPrice (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) : M.priceStrategicNoPart ySN = M.noPartClearingPrice ySN := by
  rw [M.noPartClearingPrice_eq_priceCurveNoPart h.n_pos h.a_neg hy.pos,
    M.priceCurveNoPart_eq_priceStrategicNoPart_of_isNoPartFixedPoint h hy]

theorem zStrategicNoPart_eq_noPartOptAllocation (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) : M.zStrategicNoPart ySN = M.noPartOptAllocation ySN := by
  ext i
  rw [zStrategicNoPart_apply, noPartOptAllocation_apply,
    M.noPartProsumerDemand_eq_formula _ (h.a_ne_zero i),
    M.priceStrategicNoPart_eq_noPartClearingPrice h hy]

theorem zStrategicNoPart_pos_iff (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) (i : Fin n) :
    0 < M.zStrategicNoPart ySN i ↔ i ∈ M.activeProsumers ySN := by
  rw [M.zStrategicNoPart_eq_noPartOptAllocation h hy]
  exact M.noPartOptAllocation_pos_iff_mem_activeProsumers h.n_pos h.a_neg (le_of_lt hy.pos) i

theorem zStrategicNoPart_eq_zero_of_notMem (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) {i : Fin n} (hi : i ∉ M.activeProsumers ySN) :
    M.zStrategicNoPart ySN i = 0 := by
  have hnot : ¬ 0 < M.zStrategicNoPart ySN i := by rwa [M.zStrategicNoPart_pos_iff h hy i]
  exact le_antisymm (not_lt.mp hnot) (M.zStrategicNoPart_nonneg ySN i)

theorem zStrategicNoPart_eq_formula_of_mem (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) {i : Fin n} (hi : i ∈ M.activeProsumers ySN) :
    M.zStrategicNoPart ySN i = -M.C i + (M.priceStrategicNoPart ySN - M.b i) / (2 * M.a i) := by
  have hpos := (M.zStrategicNoPart_pos_iff h hy i).mpr hi
  rw [zStrategicNoPart_apply, lt_max_iff] at hpos
  rw [zStrategicNoPart_apply]
  exact max_eq_left (le_of_lt (hpos.elim id fun h0 ↦ absurd h0 (lt_irrefl 0)))

theorem sum_zStrategicNoPart (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    ∑ i : Fin n, M.zStrategicNoPart ySN i = ySN := by
  rw [M.zStrategicNoPart_eq_noPartOptAllocation h hy]
  exact M.sum_noPartOptAllocation h.n_pos h.a_neg (le_of_lt hy.pos)

/-! ### 2. Optimal Generator Bids -/

/-- Linear strategic bid cost function `c̃_j(y_j) = λ^{SN}(y^{SN}) y_j` submitted by generator `j`
under no prosumer participation. -/
def strategicNoPartBid (ySN yj : ℝ) : ℝ := M.priceStrategicNoPart ySN * yj

theorem strategicNoPartBid_def (ySN : ℝ) :
    M.strategicNoPartBid ySN = fun yj ↦ M.priceStrategicNoPart ySN * yj := by rfl

@[simp]
theorem strategicNoPartBid_apply (ySN yj : ℝ) :
    M.strategicNoPartBid ySN yj = M.priceStrategicNoPart ySN * yj := by rfl

/-- Explicit two-fraction decomposition of `strategicNoPartBid` over `activeProsumers M ySN`. -/
theorem strategicNoPartBid_eq_formula (h : M.IsAdmissible) {ySN : ℝ} (hy : 0 < ySN) (yj : ℝ) :
    M.strategicNoPartBid ySN yj =
      (((N : ℝ) * M.α * ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) /
          (((N : ℝ) + 1) * ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) +
        (∑ i ∈ M.activeProsumers ySN, (M.C i + M.b i / (2 * M.a i))) /
          (((N : ℝ) + 1) * ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i))) * yj := by
  have hS0 : ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i) ≠ 0 :=
    h.sum_active_inv_ne_zero hy
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  set Sinv : ℝ := ∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)
  set Csum : ℝ := ∑ i ∈ M.activeProsumers ySN, (M.C i + M.b i / (2 * M.a i))
  rw [strategicNoPartBid_apply, priceStrategicNoPart_def]
  change ((N : ℝ) * M.α / ((N : ℝ) + 1) + Csum / (((N : ℝ) + 1) * Sinv)) * yj =
    ((N : ℝ) * M.α * Sinv / (((N : ℝ) + 1) * Sinv) + Csum / (((N : ℝ) + 1) * Sinv)) * yj
  congr 1; field_simp [hS0, hN1]

/-- Derivative-matching condition: marginal aggregate consumption utility matches marginal
strategic bid cost at `y^{SN} = N y_j^{SN}`. -/
theorem lem_bidsn_deriv_match (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    HasDerivAt M.noPartAggUtility (M.priceStrategicNoPart ySN) ySN ∧
      HasDerivAt (M.strategicNoPartBid ySN) (M.priceStrategicNoPart ySN) (ySN / (N : ℝ)) := by
  refine ⟨?_, ?_⟩
  · have hd := M.hasDerivAt_noPartAggUtility h.n_pos h.a_neg hy.pos
    rwa [← M.priceStrategicNoPart_eq_noPartClearingPrice h hy] at hd
  · rw [strategicNoPartBid_def]
    have hd := (hasDerivAt_id' (ySN / (N : ℝ))).const_mul (M.priceStrategicNoPart ySN)
    rwa [mul_one] at hd

/-- Under the linear bid `strategicNoPartBid`, `y^{SN}` maximizes the system operator's reduced
objective `u(C + y) - ∑_j c̃_j(y / N)` on `[0, ∞)`. -/
theorem lem_bidsn_so_assigns (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    IsMaxOn
      (fun y ↦ M.noPartAggUtility y - ∑ _j : Fin N, M.strategicNoPartBid ySN (y / (N : ℝ)))
      (Set.Ici 0) ySN := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.N_pos)
  have hsum_bid : ∀ y : ℝ,
      ∑ _j : Fin N, M.strategicNoPartBid ySN (y / (N : ℝ)) =
        M.priceStrategicNoPart ySN * y := fun y ↦ by
    simp_rw [strategicNoPartBid_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hN0]
  rw [isMaxOn_iff]; intro y hy0
  rw [hsum_bid y, hsum_bid ySN]
  have hsub := M.noPartAggUtility_sub_le h.n_pos h.a_neg (le_of_lt hy.pos) (Set.mem_Ici.mp hy0)
  rw [← M.priceStrategicNoPart_eq_noPartClearingPrice h hy] at hsub
  linarith

/-! ### 3. Competitive Equilibrium and Repaired Generator Optimality -/

/-- Apparent social welfare `∑_i u_i(C_i + z_i) - ∑_j bid_j(y_j)` in the no-participation
strategic economic dispatch problem. -/
def apparentSocialWelfareNoPart (bid : Fin N → ℝ → ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) : ℝ :=
  M.totalProsumerUtility z - ∑ j : Fin N, bid j (y j)

theorem apparentSocialWelfareNoPart_def (bid : Fin N → ℝ → ℝ) :
    M.apparentSocialWelfareNoPart bid =
      fun z y ↦ M.totalProsumerUtility z - ∑ j : Fin N, bid j (y j) := by rfl

@[simp]
theorem apparentSocialWelfareNoPart_apply (bid : Fin N → ℝ → ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) :
    M.apparentSocialWelfareNoPart bid z y =
      M.totalProsumerUtility z - ∑ j : Fin N, bid j (y j) := by rfl

/-- KKT optimality conditions for the strategic no-participation economic dispatch problem when
generators bid `strategicNoPartBid M ySN`. -/
def IsStrategicNoPartKKT (ySN : ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (μ : Fin n → ℝ) (ν : Fin N → ℝ) : Prop :=
  (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + μ i = 0) ∧
    (∀ j, -M.priceStrategicNoPart ySN + lam + ν j = 0) ∧
    lam * (∑ j : Fin N, y j - ∑ i : Fin n, z i) = 0 ∧
    (∀ i, μ i * z i = 0) ∧ (∀ j, ν j * y j = 0) ∧
    ∑ j : Fin N, y j - ∑ i : Fin n, z i = 0 ∧
    (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j)

theorem isStrategicNoPartKKT_def (ySN : ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (μ : Fin n → ℝ) (ν : Fin N → ℝ) :
    M.IsStrategicNoPartKKT ySN z y lam μ ν =
      ((∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + μ i = 0) ∧
        (∀ j, -M.priceStrategicNoPart ySN + lam + ν j = 0) ∧
        lam * (∑ j : Fin N, y j - ∑ i : Fin n, z i) = 0 ∧
        (∀ i, μ i * z i = 0) ∧ (∀ j, ν j * y j = 0) ∧
        ∑ j : Fin N, y j - ∑ i : Fin n, z i = 0 ∧
        (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j)) := by rfl

@[simp]
theorem isStrategicNoPartKKT_iff (ySN : ℝ) (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (μ : Fin n → ℝ) (ν : Fin N → ℝ) :
    M.IsStrategicNoPartKKT ySN z y lam μ ν ↔
      (∀ i, 2 * M.a i * (M.C i + z i) + M.b i - lam + μ i = 0) ∧
        (∀ j, -M.priceStrategicNoPart ySN + lam + ν j = 0) ∧
        lam * (∑ j : Fin N, y j - ∑ i : Fin n, z i) = 0 ∧
        (∀ i, μ i * z i = 0) ∧ (∀ j, ν j * y j = 0) ∧
        ∑ j : Fin N, y j - ∑ i : Fin n, z i = 0 ∧
        (∀ i, 0 ≤ z i) ∧ (∀ j, 0 ≤ y j) ∧ 0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧ (∀ j, 0 ≤ ν j) :=
  Iff.rfl

/-- Generator `j`'s strategic profit `λ(∑_k y_k) y_j - c_j(y_j)` under no prosumer
participation. -/
def noPartGenPayoff (j : Fin N) (y : Fin N → ℝ) : ℝ :=
  M.noPartClearingPrice (∑ k : Fin N, y k) * y j - M.generatorCost (y j)

theorem noPartGenPayoff_def (j : Fin N) :
    M.noPartGenPayoff j =
      fun y ↦ M.noPartClearingPrice (∑ k : Fin N, y k) * y j - M.generatorCost (y j) := by rfl

@[simp]
theorem noPartGenPayoff_apply (j : Fin N) (y : Fin N → ℝ) :
    M.noPartGenPayoff j y =
      M.noPartClearingPrice (∑ k : Fin N, y k) * y j - M.generatorCost (y j) := by rfl

theorem noPartGenPayoff_eq_priceCurveNoPart (hn : 0 < n) (ha : ∀ i, M.a i < 0) (j : Fin N)
    {y : Fin N → ℝ} (hy : 0 < ∑ k : Fin N, y k) :
    M.noPartGenPayoff j y =
      M.priceCurveNoPart (∑ k : Fin N, y k) * y j - M.generatorCost (y j) := by
  rw [noPartGenPayoff_apply, M.noPartClearingPrice_eq_priceCurveNoPart hn ha hy]

/-- Under `IsAdmissible`, `z_i^{SN}` solves prosumer `i`'s constrained payoff maximization
problem on `[0, ∞)` at market price `λ^{SN}`. -/
theorem prop_power2n_prosumer (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN)
    (i : Fin n) :
    0 ≤ M.zStrategicNoPart ySN i ∧
      IsMaxOn (fun z ↦ M.prosumerUtility i (M.C i + z) - M.priceStrategicNoPart ySN * z)
        (Set.Ici 0) (M.zStrategicNoPart ySN i) := by
  refine ⟨M.zStrategicNoPart_nonneg ySN i, ?_⟩
  rw [M.zStrategicNoPart_eq_noPartOptAllocation h hy, noPartOptAllocation_apply,
    ← M.priceStrategicNoPart_eq_noPartClearingPrice h hy]
  exact M.noPartProsumerDemand_isMaxOn (M.priceStrategicNoPart ySN) (h.a_neg i)

private lemma yStrategicNoPart_pos (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) (j : Fin N) : 0 < M.yStrategicNoPart ySN j := by
  rw [yStrategicNoPart_apply]; exact div_pos hy.pos (Nat.cast_pos.mpr h.N_pos)

private lemma sum_update_erase {N : ℕ} (y : Fin N → ℝ) (j : Fin N) (yj : ℝ) :
    ∑ k : Fin N, Function.update y j yj k = yj + ∑ k ∈ Finset.univ.erase j, y k := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  exact congrArg (yj + ·)
    (Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _)

/-- Under `IsAdmissible` and the strategic bids `strategicNoPartBid`, `(z^{SN}, y^{SN})` is
feasible with `y_j^{SN} > 0` and maximizes apparent social welfare. -/
theorem prop_power2n_so_optimal (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN)
    {bid : Fin N → ℝ → ℝ} (hbid : ∀ j yj, bid j yj = M.strategicNoPartBid ySN yj) :
    M.IsTruthfulNoPartFeasible (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN) ∧
      (∀ j, 0 < M.yStrategicNoPart ySN j) ∧
      IsMaxOn (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦ M.apparentSocialWelfareNoPart bid p.1 p.2)
        {p | M.IsTruthfulNoPartFeasible p.1 p.2}
        (M.zStrategicNoPart ySN, M.yStrategicNoPart ySN) := by
  have hypos := fun j ↦ M.yStrategicNoPart_pos h hy j
  have hfeas : M.IsTruthfulNoPartFeasible (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN) := by
    rw [isTruthfulNoPartFeasible_iff]
    exact ⟨M.zStrategicNoPart_nonneg ySN, fun j ↦ le_of_lt (hypos j),
      by rw [M.sum_yStrategicNoPart ySN h.N_pos, M.sum_zStrategicNoPart h hy]⟩
  refine ⟨hfeas, hypos, isMaxOn_iff.mpr fun p hp ↦ ?_⟩
  change M.IsTruthfulNoPartFeasible p.1 p.2 at hp
  rw [isTruthfulNoPartFeasible_iff] at hp
  have happ (z : Fin n → ℝ) (y : Fin N → ℝ) (hzy : ∑ j : Fin N, y j = ∑ i : Fin n, z i) :
      M.apparentSocialWelfareNoPart bid z y =
        ∑ i : Fin n, (M.prosumerUtility i (M.C i + z i) - M.priceStrategicNoPart ySN * z i) := by
    rw [apparentSocialWelfareNoPart_apply, totalProsumerUtility_apply]
    simp_rw [hbid, strategicNoPartBid_apply, ← Finset.mul_sum, hzy, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  have hbal : ∑ j : Fin N, M.yStrategicNoPart ySN j = ∑ i : Fin n, M.zStrategicNoPart ySN i := by
    rw [M.sum_yStrategicNoPart ySN h.N_pos, M.sum_zStrategicNoPart h hy]
  dsimp only
  rw [happ p.1 p.2 hp.2.2, happ (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN) hbal]
  exact Finset.sum_le_sum fun i _ ↦ (M.prop_power2n_prosumer h hy i).2 (Set.mem_Ici.mpr (hp.1 i))

/-- Existence of KKT multipliers witnessing optimality of `(z^{SN}, y^{SN}, λ^{SN})` for the
strategic no-participation economic dispatch problem. -/
theorem prop_power2n_kkt (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    ∃ (μ : Fin n → ℝ) (ν : Fin N → ℝ),
      M.IsStrategicNoPartKKT ySN (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN)
        (M.priceStrategicNoPart ySN) μ ν := by
  refine ⟨fun i ↦ max (M.priceStrategicNoPart ySN - M.marginalAtCapacity i) 0, fun _ ↦ 0, ?_⟩
  rw [isStrategicNoPartKKT_iff]
  have hbal :
      ∑ j : Fin N, M.yStrategicNoPart ySN j - ∑ i : Fin n, M.zStrategicNoPart ySN i = 0 := by
    rw [M.sum_yStrategicNoPart ySN h.N_pos, M.sum_zStrategicNoPart h hy, sub_self]
  have hact_lt : ∀ {i : Fin n}, i ∈ M.activeProsumers ySN →
      M.priceStrategicNoPart ySN < M.marginalAtCapacity i := fun {i} hi ↦ by
    rw [M.priceStrategicNoPart_eq_noPartClearingPrice h hy,
      M.noPartClearingPrice_lt_iff_supplyThreshold_lt h.n_pos h.a_neg (le_of_lt hy.pos) i]
    exact (M.mem_activeProsumers_iff ySN i).mp hi
  refine ⟨fun i ↦ ?_, fun _ ↦ by ring, by rw [hbal, mul_zero], fun i ↦ ?_,
    fun _ ↦ zero_mul _, hbal, M.zStrategicNoPart_nonneg ySN,
    fun j ↦ le_of_lt (M.yStrategicNoPart_pos h hy j),
    le_of_lt (lt_trans h.α_pos (M.priceStrategicNoPart_gt_α h hy)),
    fun _ ↦ le_max_right _ _, fun _ ↦ le_rfl⟩
  · by_cases hi : i ∈ M.activeProsumers ySN
    · rw [M.zStrategicNoPart_eq_formula_of_mem h hy hi, max_eq_right (by linarith [hact_lt hi])]
      have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
    · rw [M.zStrategicNoPart_eq_zero_of_notMem h hy hi, add_zero]
      have hlam_ge : M.marginalAtCapacity i ≤ M.priceStrategicNoPart ySN := by
        rw [M.priceStrategicNoPart_eq_noPartClearingPrice h hy]; by_contra hlt
        rw [not_le, M.noPartClearingPrice_lt_iff_supplyThreshold_lt h.n_pos h.a_neg
          (le_of_lt hy.pos) i, ← M.mem_activeProsumers_iff ySN i] at hlt
        exact hi hlt
      rw [max_eq_left (sub_nonneg.mpr hlam_ge), marginalAtCapacity_apply]; ring
  · by_cases hi : i ∈ M.activeProsumers ySN
    · rw [max_eq_right (by linarith [hact_lt hi]), zero_mul]
    · rw [M.zStrategicNoPart_eq_zero_of_notMem h hy hi, mul_zero]

/-- Closed-form expression for strategic no-participation social welfare `𝒲^{SN}`. -/
theorem prop_power2n_welfare_closed (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareStrategicNoPart ySN =
      ∑ i ∈ M.activeProsumers ySN,
        (1 / (4 * M.a i) *
          ((∑ k ∈ M.activeProsumers ySN, ((M.α * (N : ℝ) + M.b k) / (2 * M.a k) + M.C k)) /
            (((N : ℝ) + 1) * ∑ k ∈ M.activeProsumers ySN, 1 / (2 * M.a k))) ^ 2 -
          M.b i ^ 2 / (4 * M.a i)) +
      ∑ i ∈ Finset.univ \ M.activeProsumers ySN, (M.a i * M.C i ^ 2 + M.b i * M.C i) +
      M.α * (((N : ℝ) *
        ∑ i ∈ M.activeProsumers ySN, (M.C i - (M.α - M.b i) / (2 * M.a i))) / ((N : ℝ) + 1)) := by
  have hlam : M.priceStrategicNoPart ySN =
      (∑ k ∈ M.activeProsumers ySN, ((M.α * (N : ℝ) + M.b k) / (2 * M.a k) + M.C k)) /
        (((N : ℝ) + 1) * ∑ k ∈ M.activeProsumers ySN, 1 / (2 * M.a k)) := by
    have hnum : ∑ k ∈ M.activeProsumers ySN, ((M.α * (N : ℝ) + M.b k) / (2 * M.a k) + M.C k) =
        (N : ℝ) * M.α * ∑ k ∈ M.activeProsumers ySN, 1 / (2 * M.a k) +
          ∑ k ∈ M.activeProsumers ySN, (M.C k + M.b k / (2 * M.a k)) := by
      rw [Finset.sum_congr rfl fun k _ ↦ show (M.α * (N : ℝ) + M.b k) / (2 * M.a k) + M.C k =
          ((N : ℝ) * M.α) * (1 / (2 * M.a k)) + (M.C k + M.b k / (2 * M.a k)) by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    set Sinv := ∑ k ∈ M.activeProsumers ySN, 1 / (2 * M.a k)
    set Csum := ∑ k ∈ M.activeProsumers ySN, (M.C k + M.b k / (2 * M.a k))
    have hS0 : Sinv ≠ 0 := h.sum_active_inv_ne_zero hy.pos
    rw [hnum, priceStrategicNoPart_def]
    change (N : ℝ) * M.α / ((N : ℝ) + 1) + Csum / (((N : ℝ) + 1) * Sinv) =
      ((N : ℝ) * M.α * Sinv + Csum) / (((N : ℝ) + 1) * Sinv)
    field_simp [hS0, show (N : ℝ) + 1 ≠ 0 by positivity]
  have hy_eq : M.α * ySN = -(M.α * (((N : ℝ) *
      ∑ i ∈ M.activeProsumers ySN, (M.C i - (M.α - M.b i) / (2 * M.a i))) / ((N : ℝ) + 1))) := by
    have hneg : ∑ i ∈ M.activeProsumers ySN, ((M.α - M.b i) / (2 * M.a i) - M.C i) =
        -(∑ i ∈ M.activeProsumers ySN, (M.C i - (M.α - M.b i) / (2 * M.a i))) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    conv_lhs => rw [hy.eq, noPartFixedPointRHS_def, hneg]
    ring
  rw [welfareStrategicNoPart_def, socialWelfare_apply, totalProsumerUtility_apply,
    totalGeneratorCost_apply]
  simp_rw [generatorCost_apply, ← Finset.mul_sum, M.sum_yStrategicNoPart ySN h.N_pos, hy_eq]
  rw [← Finset.sum_sdiff (Finset.subset_univ (M.activeProsumers ySN)), add_comm (∑ i ∈ _, _)]
  have hact :
      ∑ i ∈ M.activeProsumers ySN, M.prosumerUtility i (M.C i + M.zStrategicNoPart ySN i) =
        ∑ i ∈ M.activeProsumers ySN,
          (1 / (4 * M.a i) * M.priceStrategicNoPart ySN ^ 2 - M.b i ^ 2 / (4 * M.a i)) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [prosumerUtility_apply, M.zStrategicNoPart_eq_formula_of_mem h hy hi]
      have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
  have hinact :
      ∑ i ∈ Finset.univ \ M.activeProsumers ySN,
          M.prosumerUtility i (M.C i + M.zStrategicNoPart ySN i) =
        ∑ i ∈ Finset.univ \ M.activeProsumers ySN, (M.a i * M.C i ^ 2 + M.b i * M.C i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [M.zStrategicNoPart_eq_zero_of_notMem h hy (Finset.mem_sdiff.mp hi).2, add_zero,
        prosumerUtility_apply]
  rw [hact, hinact, ← hlam]; ring

/-- Regime-preserving generator optimality: for every fixed point `y^{SN}` and generator `j`,
`y_j^{SN}` maximizes `noPartGenPayoff M j` over all `y_j ≥ 0` preserving the active prosumer set
`activeProsumers (y_j + ∑_{k ≠ j} y_k^{SN}) = activeProsumers y^{SN}`. -/
theorem prop_power2n_generator_regime_optimal (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) (j : Fin N) :
    IsMaxOn
      (fun yj ↦ M.noPartGenPayoff j (Function.update (M.yStrategicNoPart ySN) j yj))
      {yj : ℝ | 0 ≤ yj ∧
        M.activeProsumers (yj + ∑ k ∈ Finset.univ.erase j, M.yStrategicNoPart ySN k) =
          M.activeProsumers ySN}
      (M.yStrategicNoPart ySN j) := by
  rw [isMaxOn_iff]; intro yj ⟨_, hact_eq⟩; rw [Function.update_eq_self]
  set S := M.activeProsumers ySN
  set Sinv := ∑ i ∈ S, 1 / (2 * M.a i)
  set Csum := ∑ i ∈ S, (M.C i + M.b i / (2 * M.a i))
  set yOther := ∑ k ∈ Finset.univ.erase j, M.yStrategicNoPart ySN k
  set yTot := yj + yOther
  have hyTot_pos : 0 < yTot := by
    by_contra hle; rw [not_lt] at hle
    have hempty : M.activeProsumers yTot = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        rw [mem_activeProsumers_iff] at hi; linarith [M.supplyThreshold_nonneg i]
    rw [show yTot = yj + yOther from rfl, hact_eq] at hempty
    exact (h.activeProsumers_nonempty hy.pos).ne_empty hempty
  have hy_tot_orig : M.yStrategicNoPart ySN j + yOther = ySN :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).trans
      (M.sum_yStrategicNoPart ySN h.N_pos)
  have hSinv_neg : Sinv < 0 := h.sum_active_inv_lt_zero hy.pos
  have hSinv_ne : Sinv ≠ 0 := ne_of_lt hSinv_neg
  set P₀ := Csum / Sinv; set bS := -(1 / Sinv)
  have hprice_eq : ∀ {z : ℝ}, 0 < z → M.activeProsumers z = S →
      M.noPartClearingPrice z = P₀ - bS * z := fun {z} hz hact_z ↦ by
    rw [M.noPartClearingPrice_eq_priceCurveNoPart h.n_pos h.a_neg hz,
      priceCurveNoPart_def, hact_z]
    change (z + Csum) / Sinv = P₀ - bS * z; dsimp only [P₀, bS]; field_simp [hSinv_ne]; ring
  have hpayoff_upd : M.noPartGenPayoff j (Function.update (M.yStrategicNoPart ySN) j yj) =
      -bS * yj ^ 2 + (P₀ - bS * yOther - M.α) * yj := by
    rw [noPartGenPayoff_apply, sum_update_erase, hprice_eq hyTot_pos hact_eq,
      Function.update_self, generatorCost_apply]; dsimp only [yTot]; ring
  have hpayoff_orig : M.noPartGenPayoff j (M.yStrategicNoPart ySN) =
      -bS * (M.yStrategicNoPart ySN j) ^ 2 +
        (P₀ - bS * yOther - M.α) * (M.yStrategicNoPart ySN j) := by
    have hy_sub : P₀ - bS * ySN = P₀ - bS * (M.yStrategicNoPart ySN j + yOther) := by
      rw [hy_tot_orig]
    rw [noPartGenPayoff_apply, M.sum_yStrategicNoPart ySN h.N_pos, hprice_eq hy.pos rfl,
      hy_sub, generatorCost_apply]; ring
  have hstat : 2 * (-bS) * (M.yStrategicNoPart ySN j) + (P₀ - bS * yOther - M.α) = 0 := by
    have hsum_zT : ∑ i ∈ S, ((M.α - M.b i) / (2 * M.a i) - M.C i) = M.α * Sinv - Csum := by
      dsimp only [Sinv, Csum]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by have ha0 := h.a_ne_zero i; field_simp [ha0]; ring
    have hyj_eq : M.yStrategicNoPart ySN j = ySN / (N : ℝ) := M.yStrategicNoPart_apply ySN j
    have hyOther_eq : yOther = ySN - ySN / (N : ℝ) := by linarith [hy_tot_orig, hyj_eq]
    rw [hyj_eq, hyOther_eq, hy.eq, noPartFixedPointRHS_def, hsum_zT]
    dsimp only [P₀, bS]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt h.N_pos), show (N : ℝ) + 1 ≠ 0 by positivity,
      hSinv_ne]; ring
  rw [hpayoff_upd, hpayoff_orig]
  exact quadratic_le_peak
    (by dsimp only [bS]; rw [neg_neg]; exact div_neg_of_pos_of_neg one_pos hSinv_neg) hstat

/-- Characterization of Cournot–Nash equilibrium for `M.yStrategicNoPart ySN` on `[0, ∞)^N`:
it holds iff no generator has a profitable unilateral deviation in `[0, ∞)`. -/
theorem prop_power2n_generator_nash_iff (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ Set.Ici 0) M.noPartGenPayoff
        (M.yStrategicNoPart ySN) ↔
      ∀ (j : Fin N) (yj : ℝ), 0 ≤ yj →
        M.noPartGenPayoff j (Function.update (M.yStrategicNoPart ySN) j yj) ≤
          M.noPartGenPayoff j (M.yStrategicNoPart ySN) := by
  rw [GameTheory.isNashEquilibriumOn_iff]
  have hmem : ∀ j : Fin N, M.yStrategicNoPart ySN j ∈ Set.Ici 0 :=
    fun j ↦ Set.mem_Ici.mpr (le_of_lt (M.yStrategicNoPart_pos h hy j))
  exact ⟨fun ⟨_, hle⟩ j yj hyj ↦ hle j yj (Set.mem_Ici.mpr hyj),
    fun hle ↦ ⟨hmem, fun j yj hyj ↦ hle j yj (Set.mem_Ici.mp hyj)⟩⟩

/-- Unconditional Cournot–Nash equilibrium when at most one prosumer has `2 a_i C_i + b_i > α`:
`y^{SN}` yields a global Nash equilibrium across all deviations `y_j ≥ 0`, because activating any
prosumer with `2 a_i C_i + b_i ≤ α` drives the clearing price below `α`. -/
theorem prop_power2n_generator_nash_of_card_above_alpha_le_one (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) (hcard : (M.activeProsumersAtPrice M.α).card ≤ 1) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin N ↦ Set.Ici 0) M.noPartGenPayoff
      (M.yStrategicNoPart ySN) := by
  obtain ⟨i₀, hi₀⟩ := h.exists_marginalAtCapacity_gt
  have hi₀_mem : i₀ ∈ M.activeProsumersAtPrice M.α :=
    (M.mem_activeProsumersAtPrice_iff M.α i₀).mpr hi₀
  have huniq : ∀ i : Fin n, i ∈ M.activeProsumersAtPrice M.α ↔ i = i₀ := fun i ↦ by
    refine ⟨fun hi ↦ ?_, fun heq ↦ heq ▸ hi₀_mem⟩
    have hcard2 := le_trans (Finset.card_le_card (show {i, i₀} ⊆ M.activeProsumersAtPrice M.α from
      Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hi₀_mem⟩)) hcard
    by_contra hne; rw [Finset.card_pair hne] at hcard2; omega
  have hact_SN : M.activeProsumers ySN = {i₀} := by
    ext i; rw [Finset.mem_singleton]; refine ⟨fun hi ↦ ?_, fun heq ↦ ?_⟩
    · exact (huniq i).mp ((M.mem_activeProsumersAtPrice_iff M.α i).mpr
        (M.alpha_lt_marginalAtCapacity_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi))
    · rw [heq]; obtain ⟨i₁, hi₁⟩ := h.activeProsumers_nonempty hy.pos
      have hi₁_eq := (huniq i₁).mp ((M.mem_activeProsumersAtPrice_iff M.α i₁).mpr
        (M.alpha_lt_marginalAtCapacity_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi₁))
      rwa [hi₁_eq] at hi₁
  have hth_i₀ : M.supplyThreshold i₀ = 0 := by
    rw [supplyThreshold_apply]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hle : M.marginalAtCapacity i' ≤ M.marginalAtCapacity i₀ := by
      by_cases hi' : i' = i₀; · rw [hi']
      · have hnot : i' ∉ M.activeProsumersAtPrice M.α := by rwa [huniq]
        rw [mem_activeProsumersAtPrice_iff, not_lt] at hnot; exact le_trans hnot (le_of_lt hi₀)
    exact max_eq_right
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith [h.a_neg i']))
  rw [M.prop_power2n_generator_nash_iff h hy]; intro j yj hyj
  have horig_nonneg : 0 ≤ M.noPartGenPayoff j (M.yStrategicNoPart ySN) := by
    rw [noPartGenPayoff_apply, M.sum_yStrategicNoPart ySN h.N_pos,
      ← M.priceStrategicNoPart_eq_noPartClearingPrice h hy, generatorCost_apply]
    nlinarith [sub_pos.mpr (M.priceStrategicNoPart_gt_α h hy), M.yStrategicNoPart_pos h hy j]
  rcases eq_or_lt_of_le hyj with rfl | hyj_pos
  · rw [noPartGenPayoff_apply, Function.update_self, mul_zero, generatorCost_apply, mul_zero,
      sub_zero]; exact horig_nonneg
  · set yTot := yj + ∑ k ∈ Finset.univ.erase j, M.yStrategicNoPart ySN k
    have hyTot_pos : 0 < yTot := by
      have : 0 ≤ ∑ k ∈ Finset.univ.erase j, M.yStrategicNoPart ySN k :=
        Finset.sum_nonneg fun k _ ↦ le_of_lt (M.yStrategicNoPart_pos h hy k)
      dsimp only [yTot]; linarith
    have hi₀_act : i₀ ∈ M.activeProsumers yTot := by
      rw [mem_activeProsumers_iff, hth_i₀]; exact hyTot_pos
    by_cases hact_eq : M.activeProsumers yTot = M.activeProsumers ySN
    · have hopt := M.prop_power2n_generator_regime_optimal h hy j ⟨hyj, hact_eq⟩
      dsimp only at hopt; rwa [Function.update_eq_self] at hopt
    · have hex : ∃ i₁ ∈ M.activeProsumers yTot, i₁ ≠ i₀ := by
        by_contra hnone; push Not at hnone; apply hact_eq; rw [hact_SN]; ext i
        rw [Finset.mem_singleton]; exact ⟨fun hi ↦ hnone i hi, fun heq ↦ heq ▸ hi₀_act⟩
      obtain ⟨i₁, hi₁_act, hi₁_ne⟩ := hex
      have hi₁_le : M.marginalAtCapacity i₁ ≤ M.α := by
        have hnot : i₁ ∉ M.activeProsumersAtPrice M.α := by rwa [huniq]
        rwa [mem_activeProsumersAtPrice_iff, not_lt] at hnot
      have hlam_lt : M.noPartClearingPrice yTot < M.α := by
        rw [mem_activeProsumers_iff] at hi₁_act
        exact lt_of_lt_of_le ((M.noPartClearingPrice_lt_iff_supplyThreshold_lt h.n_pos h.a_neg
          (le_of_lt hyTot_pos) i₁).mpr hi₁_act) hi₁_le
      have hdev_neg :
          M.noPartGenPayoff j (Function.update (M.yStrategicNoPart ySN) j yj) < 0 := by
        rw [noPartGenPayoff_apply, sum_update_erase, Function.update_self, generatorCost_apply]
        nlinarith [sub_neg.mpr hlam_lt]
      exact le_of_lt (lt_of_lt_of_le hdev_neg horig_nonneg)

/-! ### 4. Counterexample Market (`erratumStrategicNoPartMarket`) -/

/-- Concrete `N = 2, n = 2` admissible market with two distinct positive fixed points
`y^{SN} = 6` and `y^{SN} = 206` of `IsNoPartFixedPoint`, where `y^{SN} = 6` fails to be a global
Nash equilibrium because generator `0` profits by deviating from `3` to `153`. -/
def erratumStrategicNoPartMarket : PowerMarket 2 2 where
  a := ![-(1 / 2 : ℝ), -(1 / 200 : ℝ)]
  b := ![1000, 1000]
  C := ![990, 99600]
  α := 1

theorem erratumStrategicNoPartMarket_def :
    erratumStrategicNoPartMarket =
      ⟨![-(1 / 2 : ℝ), -(1 / 200 : ℝ)], ![1000, 1000], ![990, 99600], 1⟩ := by rfl

private lemma erratum_threshold_zero : erratumStrategicNoPartMarket.supplyThreshold 0 = 0 := by
  rw [supplyThreshold_apply, Fin.sum_univ_two]
  norm_num [erratumStrategicNoPartMarket_def, marginalAtCapacity_apply]

private lemma erratum_threshold_one : erratumStrategicNoPartMarket.supplyThreshold 1 = 6 := by
  rw [supplyThreshold_apply, Fin.sum_univ_two]
  norm_num [erratumStrategicNoPartMarket_def, marginalAtCapacity_apply]

private lemma erratum_activeProsumers_le_six {y : ℝ} (hy0 : 0 < y) (hy6 : y ≤ 6) :
    erratumStrategicNoPartMarket.activeProsumers y = {0} := by
  rw [Finset.eq_singleton_iff_unique_mem]
  refine ⟨(erratumStrategicNoPartMarket.mem_activeProsumers_iff y 0).mpr
      (by rw [erratum_threshold_zero]; exact hy0), fun i hi ↦ ?_⟩
  by_contra h0
  have hi1 : i = 1 := by omega
  rw [hi1, erratumStrategicNoPartMarket.mem_activeProsumers_iff y 1, erratum_threshold_one] at hi
  linarith

private lemma erratum_activeProsumers_gt_six {y : ℝ} (hy6 : 6 < y) :
    erratumStrategicNoPartMarket.activeProsumers y = Finset.univ := by
  rw [Finset.eq_univ_iff_forall, Fin.forall_fin_two]
  exact ⟨(erratumStrategicNoPartMarket.mem_activeProsumers_iff y 0).mpr
      (by rw [erratum_threshold_zero]; linarith),
    (erratumStrategicNoPartMarket.mem_activeProsumers_iff y 1).mpr
      (by rw [erratum_threshold_one]; linarith)⟩

theorem erratumStrategicNoPartMarket_isNoPartFixedPoint_eq {ySN : ℝ}
    (hy : erratumStrategicNoPartMarket.IsNoPartFixedPoint ySN) : ySN = 6 ∨ ySN = 206 := by
  have hy_pos := hy.pos; have hy_fix := hy.eq
  by_cases h6 : ySN ≤ 6
  · left; rw [noPartFixedPointRHS_def, erratum_activeProsumers_le_six hy_pos h6,
      Finset.sum_singleton] at hy_fix
    norm_num [erratumStrategicNoPartMarket_def] at hy_fix; linarith
  · right; rw [not_le] at h6
    rw [noPartFixedPointRHS_def, erratum_activeProsumers_gt_six h6, Fin.sum_univ_two] at hy_fix
    norm_num [erratumStrategicNoPartMarket_def] at hy_fix; linarith

theorem erratumStrategicNoPartMarket_isAdmissible :
    erratumStrategicNoPartMarket.IsAdmissible := by
  rw [isAdmissible_def]
  refine ⟨by decide, by decide,
    fun i ↦ by fin_cases i <;> norm_num [erratumStrategicNoPartMarket_def],
    by norm_num [erratumStrategicNoPartMarket_def],
    by rw [totalSupplyTruthfulFull_def, totalCapacity_def, Fin.sum_univ_two, Fin.sum_univ_two]
       norm_num [erratumStrategicNoPartMarket_def],
    ⟨0, by norm_num [erratumStrategicNoPartMarket_def, marginalAtCapacity_apply]⟩,
    fun i ↦ by
      rw [priceStrategicFull_def, totalCapacity_def, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_two]; fin_cases i <;> norm_num [erratumStrategicNoPartMarket_def],
    fun ySN hySN i ↦ ?_⟩
  rcases erratumStrategicNoPartMarket_isNoPartFixedPoint_eq hySN with rfl | rfl
  · rw [priceStrategicNoPart_def, erratum_activeProsumers_le_six (by norm_num) le_rfl,
      Finset.sum_singleton]; fin_cases i <;> norm_num [erratumStrategicNoPartMarket_def]
  · rw [priceStrategicNoPart_def, erratum_activeProsumers_gt_six (by norm_num),
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> norm_num [erratumStrategicNoPartMarket_def]

theorem erratumStrategicNoPartMarket_isNoPartFixedPoint_six :
    erratumStrategicNoPartMarket.IsNoPartFixedPoint 6 := by
  rw [isNoPartFixedPoint_iff, noPartFixedPointRHS_def,
    erratum_activeProsumers_le_six (by norm_num) le_rfl, Finset.sum_singleton]
  exact ⟨by norm_num, by norm_num [erratumStrategicNoPartMarket_def]⟩

theorem erratumStrategicNoPartMarket_isNoPartFixedPoint_twoHundredSix :
    erratumStrategicNoPartMarket.IsNoPartFixedPoint 206 := by
  rw [isNoPartFixedPoint_iff, noPartFixedPointRHS_def,
    erratum_activeProsumers_gt_six (by norm_num), Fin.sum_univ_two]
  exact ⟨by norm_num, by norm_num [erratumStrategicNoPartMarket_def]⟩

theorem erratumStrategicNoPartMarket_not_nash_six :
    ¬ GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici 0)
        erratumStrategicNoPartMarket.noPartGenPayoff
        (erratumStrategicNoPartMarket.yStrategicNoPart 6) := by
  intro hne
  have hle := hne.le (i := (0 : Fin 2)) (y := (153 : ℝ)) (Set.mem_Ici.mpr (by norm_num))
  have hadm := erratumStrategicNoPartMarket_isAdmissible
  have hlam6 : erratumStrategicNoPartMarket.noPartClearingPrice 6 = 4 := by
    rw [← erratumStrategicNoPartMarket.priceStrategicNoPart_eq_noPartClearingPrice hadm
        erratumStrategicNoPartMarket_isNoPartFixedPoint_six,
      priceStrategicNoPart_def, erratum_activeProsumers_le_six (by norm_num) le_rfl,
      Finset.sum_singleton]; norm_num [erratumStrategicNoPartMarket_def]
  have hlam156 : erratumStrategicNoPartMarket.noPartClearingPrice 156 = 254 / 101 := by
    refine erratumStrategicNoPartMarket.noPartClearingPrice_eq_of_totalDemandAtPrice_eq
      hadm.a_neg ⟨0, by norm_num [erratumStrategicNoPartMarket_def, marginalAtCapacity_apply]⟩ ?_
    rw [totalDemandAtPrice_apply, Fin.sum_univ_two]
    norm_num [erratumStrategicNoPartMarket_def, noPartProsumerDemand_apply,
      marginalAtCapacity_apply, sensitivity_apply]
  have hsum_dev :
      ∑ k : Fin 2, Function.update (erratumStrategicNoPartMarket.yStrategicNoPart 6) 0 153 k =
        156 := by
    rw [Fin.sum_univ_two]; norm_num [Function.update_apply, yStrategicNoPart_apply]
  have hpay_orig : erratumStrategicNoPartMarket.noPartGenPayoff 0
      (erratumStrategicNoPartMarket.yStrategicNoPart 6) = 9 := by
    rw [noPartGenPayoff_apply, erratumStrategicNoPartMarket.sum_yStrategicNoPart 6 (by decide),
      hlam6, yStrategicNoPart_apply, generatorCost_apply]
    norm_num [erratumStrategicNoPartMarket_def]
  have hpay_dev : erratumStrategicNoPartMarket.noPartGenPayoff 0
      (Function.update (erratumStrategicNoPartMarket.yStrategicNoPart 6) 0 153) =
        23409 / 101 := by
    rw [noPartGenPayoff_apply, hsum_dev, hlam156, Function.update_self, generatorCost_apply]
    norm_num [erratumStrategicNoPartMarket_def]
  rw [hpay_dev, hpay_orig] at hle; norm_num at hle

/-- Summary of the counterexample on `erratumStrategicNoPartMarket`: both `6` and `206` are
positive fixed points (`6 ≠ 206`), and `y^{SN} = 6` is not a Nash equilibrium of the generators'
profit game on `[0, ∞)^2`. -/
theorem erratum_noPartFixedPoint_multiplicity_and_not_nash :
    erratumStrategicNoPartMarket.IsAdmissible ∧
      erratumStrategicNoPartMarket.IsNoPartFixedPoint 6 ∧
      erratumStrategicNoPartMarket.IsNoPartFixedPoint 206 ∧ (6 : ℝ) ≠ 206 ∧
      ¬ GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Ici 0)
          erratumStrategicNoPartMarket.noPartGenPayoff
          (erratumStrategicNoPartMarket.yStrategicNoPart 6) :=
  ⟨erratumStrategicNoPartMarket_isAdmissible, erratumStrategicNoPartMarket_isNoPartFixedPoint_six,
    erratumStrategicNoPartMarket_isNoPartFixedPoint_twoHundredSix, by norm_num,
    erratumStrategicNoPartMarket_not_nash_six⟩

end PowerMarket

end
end
end Papers.arxiv_2209_07020
