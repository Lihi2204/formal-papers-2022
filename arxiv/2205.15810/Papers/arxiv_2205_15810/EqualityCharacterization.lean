/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Ervin Győri, Zhen He, Nika Salia,
   Casey Tompkins, Xiutao Zhu, "The maximum number of copies of an even cycle in a planar
   graph", arXiv:2205.15810, https://arxiv.org/abs/2205.15810, DOI:
   https://doi.org/10.1016/j.jctb.2024.01.005. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PlanarExtremal.EdgeWeights
public import Papers.arxiv_2205_15810.EqualityHelpers
public import Papers.arxiv_2205_15810.ExtremalCycleWeight

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Equality Characterization of $\beta(k) = 1/k^k$ (Theorem 2 of `arXiv:2205.15810v1`)

Formalizes the equality case of Theorem 2 (`\ref{thm1}`) of Zequn Lv, Ervin Győri, Zhen He,
Nika Salia, Casey Tompkins, and Xiutao Zhu (`arXiv:2205.15810v1`, Sections 2–3):
for every $k \ge 3$ and every probability edge weighting $w$ on $K_V$,
$\sum_{C_k \subseteq K_V} p_w(C_k) = 1/k^k$ holds if and only if there exists a fixed $k$-cycle
$C \subseteq K_V$ with $w(e) = 1/k$ for $e \in E(C)$ and $w(e) = 0$ otherwise.
-/

@[expose] public section

namespace Papers.arxiv_2205_15810

open SimpleGraph Finset

section EqualityCharacterization

private lemma downward_cycle_weight_induction {n k : ℕ} [NeZero k] (hk : 3 ≤ k)
    {w₀ : Sym2 (Fin n) → ℝ} (hw₀_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w₀)
    (hw₀_all : ∀ e, 0 ≤ w₀ e) (hw₀_max : IsCycleWeightMaximizer n k w₀)
    (hpos : 0 < weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k))
    {v₁ v₀ : Fin n} (hv₁₀ : v₁ ≠ v₀)
    (heMax_max : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, w₀ e ≤ w₀ s(v₀, v₁))
    (hw₀_v0v1 : w₀ s(v₀, v₁) = 1 / (k : ℝ))
    (hμ_val : pathWeightBetween (⊤ : SimpleGraph (Fin n)) w₀ k v₁ v₀ = 1 / (k : ℝ) ^ (k - 1))
    {v : Fin (k - 1) → Fin n} (hv0 : v ⟨0, by omega⟩ = v₁)
    (hvinj : Function.Injective v) (hvu : ∀ i, v i ≠ v₀)
    (hgreedy : ∀ t : ℕ, 1 ≤ t → t ≤ k - 1 →
      pathWeightBetween (residualGraph v₁ v₀ v 1) w₀ k v₁ v₀ ≤
        (∏ i ∈ Finset.Ico 1 t,
          weightedDegree (residualGraph v₁ v₀ v i) w₀ (seqAt v v₀ (i - 1))) *
        pathWeightBetween (residualGraph v₁ v₀ v t) w₀ (k - t + 1) (seqAt v v₀ (t - 1)) v₀)
    (hd_all : ∀ i ∈ Finset.Ico 1 k,
      weightedDegree (residualGraph v₁ v₀ v i) w₀ (seqAt v v₀ (i - 1)) = 1 / (k : ℝ))
    (hlast_eq :
      pathWeightBetween (residualGraph v₁ v₀ v (k - 1)) w₀ (k - (k - 1) + 1)
        (seqAt v v₀ ((k - 1) - 1)) v₀ = 1 / (k : ℝ))
    (hlast_edge_eq : w₀ s(seqAt v v₀ (k - 2), seqAt v v₀ (k - 1)) = 1 / (k : ℝ))
    (hGk_zero : totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ = 0) :
    ∀ m : ℕ, m ≤ k - 2 →
      w₀ s(seqAt v v₀ (k - 1 - m - 1), seqAt v v₀ (k - 1 - m)) = 1 / (k : ℝ) ∧
      ∀ e ∈ (residualGraph v₁ v₀ v (k - 1 - m)).edgeSet,
        e ∉ (cycleSubgraphOfSeq hk v hvinj hvu).edgeSet → w₀ e = 0 := by
  classical
  have hk_pos : (0 : ℝ) < k := by positivity
  let d (i : ℕ) : ℝ := weightedDegree (residualGraph v₁ v₀ v i) w₀ (seqAt v v₀ (i - 1))
  let CFin := cycleSubgraphOfSeq hk v hvinj hvu
  have hseq_k1 : seqAt v v₀ (k - 1) = v₀ := by simp [seqAt_def]
  have hstep_in_CFin : ∀ {j : ℕ}, 1 ≤ j → j ≤ k - 1 →
      s(seqAt v v₀ (j - 1), seqAt v v₀ j) ∈ CFin.edgeSet := by
    intro j hj1 hjk
    rw [mem_edgeSet_cycleSubgraphOfSeq]
    exact ⟨⟨j, by omega⟩, (seqCycleVert_step_eq_seqAt hk v₀ hj1 hjk).symm⟩
  intro m
  induction m with
  | zero =>
    intro _
    have hk10 : k - 1 - 0 = k - 1 := Nat.sub_zero _
    rw [hk10]
    refine ⟨hlast_edge_eq, ?_⟩
    intro e he hnotC
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he
    let vk1 := v ⟨k - 2, by omega⟩
    have hseq1 : seqAt v v₀ (k - 2) = vk1 := seqAt_of_lt v v₀ (by omega)
    have hseq1' : seqAt v v₀ ((k - 1) - 1) = vk1 :=
      seqAt_of_lt v v₀ (by omega : (k - 1) - 1 < k - 1)
    have hd_k1_sum :
        (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦
            (residualGraph v₁ v₀ v (k - 1)).Adj vk1 u),
          w₀ s(vk1, u)) = 1 / (k : ℝ) := by
      have hk1_mem : k - 1 ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have h := hd_all (k - 1) hk1_mem
      rw [weightedDegree_def, hseq1'] at h
      exact h
    have hv₀_mem : v₀ ∈ Finset.univ.filter (fun u : Fin n ↦
        (residualGraph v₁ v₀ v (k - 1)).Adj vk1 u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr2 : k - (k - 1) + 1 = 2 := by omega
      have hlast_eq' := hlast_eq
      rw [hr2, hseq1', pathWeightBetween_two (huv := hvu _)] at hlast_eq'
      split_ifs at hlast_eq' with hadj
      · exact hadj
      · have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        linarith
    have hw_vk1_v₀ : w₀ s(vk1, v₀) = 1 / (k : ℝ) := by
      rwa [hseq1, hseq_k1] at hlast_edge_eq
    by_cases ha : a = vk1
    · subst ha
      have hb_ne_v₀ : b ≠ v₀ := by
        intro hb; subst hb; apply hnotC
        have h12 : (k - 1) - 1 = k - 2 := by omega
        have hmem := hstep_in_CFin (by omega : 1 ≤ k - 1) le_rfl
        rwa [h12, hseq1, hseq_k1] at hmem
      have hb_erase : b ∈ (Finset.univ.filter (fun u : Fin n ↦
          (residualGraph v₁ v₀ v (k - 1)).Adj vk1 u)).erase v₀ :=
        Finset.mem_erase.mpr ⟨hb_ne_v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ b, he⟩⟩
      rw [← Finset.add_sum_erase _ _ hv₀_mem, hw_vk1_v₀] at hd_k1_sum
      have hrem_zero : (∑ u ∈ (Finset.univ.filter (fun u : Fin n ↦
          (residualGraph v₁ v₀ v (k - 1)).Adj vk1 u)).erase v₀,
          w₀ s(vk1, u)) = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hw₀_all _).mp hrem_zero b hb_erase
    · by_cases hb : b = vk1
      · subst hb
        have ha_ne_v₀ : a ≠ v₀ := by
          intro ha'; subst ha'; apply hnotC
          rw [Sym2.eq_swap]
          have h12 : (k - 1) - 1 = k - 2 := by omega
          have hmem := hstep_in_CFin (by omega : 1 ≤ k - 1) le_rfl
          rwa [h12, hseq1, hseq_k1] at hmem
        have ha_erase : a ∈ (Finset.univ.filter (fun u : Fin n ↦
            (residualGraph v₁ v₀ v (k - 1)).Adj vk1 u)).erase v₀ :=
          Finset.mem_erase.mpr ⟨ha_ne_v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a, he.symm⟩⟩
        rw [← Finset.add_sum_erase _ _ hv₀_mem, hw_vk1_v₀] at hd_k1_sum
        have hrem_zero : (∑ u ∈ (Finset.univ.filter (fun u : Fin n ↦
            (residualGraph v₁ v₀ v (k - 1)).Adj vk1 u)).erase v₀,
            w₀ s(vk1, u)) = 0 := by linarith
        rw [Sym2.eq_swap]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hw₀_all _).mp hrem_zero a ha_erase
      · have hadj_Gk : (residualGraph v₁ v₀ v k).Adj a b := by
          have hsucc := residualGraph_succ v₁ v₀ v (by omega : 1 ≤ k - 1) le_rfl
          rw [show (k - 1) + 1 = k by omega] at hsucc
          rw [hsucc]
          exact ⟨Finset.notMem_singleton.mpr ha, Finset.notMem_singleton.mpr hb, he⟩
        rw [totalEdgeWeight_eq_sum_edgeFinset] at hGk_zero
        exact (Finset.sum_eq_zero_iff_of_nonneg fun e' _ ↦ hw₀_all e').mp hGk_zero s(a, b)
          (mem_edgeFinset.mpr hadj_Gk)
  | succ m ih =>
    intro hm1
    have ⟨_, hG_j1_zero⟩ := ih (by omega)
    set j := k - 1 - (m + 1) with hj_def
    have hj1_pos : 1 ≤ j := by omega
    have hj1_le : j ≤ k - 2 := by omega
    have hj_succ : k - 1 - m = j + 1 := by omega
    rw [hj_succ] at hG_j1_zero
    let Gj := residualGraph v₁ v₀ v j
    let Gj1 := residualGraph v₁ v₀ v (j + 1)
    have hkt2 : 2 ≤ k - j := by omega
    have hGj1_nonneg : 0 ≤ totalEdgeWeight Gj1 w₀ := by
      rw [totalEdgeWeight_def]
      exact Finset.sum_nonneg fun e _ ↦ hw₀_all e
    have hfj_le :
        pathWeightBetween Gj w₀ (k - j + 1) (seqAt v v₀ (j - 1)) v₀ ≤
          1 / (k : ℝ) ^ (k - j) := by
      have hkt_succ : k - j + 1 = (k - j) + 1 := rfl
      rw [hkt_succ, pathWeightBetween_succ Gj w₀ hkt2,
        seqAt_of_lt v v₀ (by omega : j - 1 < k - 1),
        (residualGraph_succ v₁ v₀ v hj1_pos (by omega : j ≤ k - 1)).symm]
      have hsum_le :
          (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u),
            w₀ s(v ⟨j - 1, by omega⟩, u) * pathWeightBetween Gj1 w₀ (k - j) u v₀) ≤
          w₀ s(v₀, v₁) * pathWeightFrom Gj1 w₀ (k - j) v₀ := by
        have hfrom_univ : pathWeightFrom Gj1 w₀ (k - j) v₀ =
            ∑ u ∈ Finset.univ, pathWeightBetween Gj1 w₀ (k - j) u v₀ := by
          rw [pathWeightFrom_def]
          simp_rw [pathWeightBetween_symm Gj1 w₀ (k - j) v₀]
          have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
            (fun u ↦ pathWeightBetween Gj1 w₀ (k - j) u v₀) (Finset.mem_univ v₀)
          rw [pathWeightBetween_self Gj1 w₀ (k - j) v₀, add_zero] at hadd
          convert hadd
        rw [hfrom_univ, Finset.mul_sum]
        calc
          (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u),
              w₀ s(v ⟨j - 1, by omega⟩, u) * pathWeightBetween Gj1 w₀ (k - j) u v₀)
            ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u),
                w₀ s(v₀, v₁) * pathWeightBetween Gj1 w₀ (k - j) u v₀ := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have hadj_u := (Finset.mem_filter.mp hu).2
              refine mul_le_mul_of_nonneg_right ?_
                (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
              refine heMax_max s(v ⟨j - 1, by omega⟩, u) ?_
              rw [mem_edgeFinset]
              exact hadj_u.ne
          _ ≤ ∑ u ∈ Finset.univ, w₀ s(v₀, v₁) * pathWeightBetween Gj1 w₀ (k - j) u v₀ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
                mul_nonneg (hw₀_all _) (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
      have hthm3 :
          pathWeightFrom Gj1 w₀ (k - j) v₀ ≤
            (totalEdgeWeight Gj1 w₀ / ((k - j - 1 : ℕ) : ℝ)) ^ (k - j - 1) := by
        have hsub1 : ((k - j - 1 : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k - j)]; norm_num
        rw [hsub1]
        exact pathWeightFrom_le_pow hkt2 Gj1 (fun e _ ↦ hw₀_all e) v₀
      have hbudget_j :=
        greedy_budget_le_one_full hk hw₀_prob hv₁₀ hv0 hvinj hvu hj1_pos (by omega)
      have hsum_j_eq : (∑ i ∈ Finset.Ico 1 (j + 1), d i) = (j : ℝ) / (k : ℝ) := by
        have hcongr : (∑ i ∈ Finset.Ico 1 (j + 1), d i) =
            ∑ _i ∈ Finset.Ico 1 (j + 1), (1 / (k : ℝ)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hi2 := (Finset.mem_Ico.mp hi).2
            exact hd_all i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by omega⟩)
        rw [hcongr, Finset.sum_const, Nat.card_Ico,
          show j + 1 - 1 = j by omega, nsmul_eq_mul, mul_one_div]
      have hrem_le : w₀ s(v₀, v₁) + totalEdgeWeight Gj1 w₀ ≤ ((k : ℝ) - (j : ℝ)) / (k : ℝ) := by
        have h1 : ((j : ℝ) / (k : ℝ)) + ((k : ℝ) - (j : ℝ)) / (k : ℝ) = 1 := by
          field_simp [hk_pos.ne']; ring
        change w₀ s(v₀, v₁) + (∑ i ∈ Finset.Ico 1 (j + 1), d i) +
          totalEdgeWeight Gj1 w₀ ≤ 1 at hbudget_j
        rw [hsum_j_eq] at hbudget_j
        linarith [hbudget_j, h1]
      have hamgm :
          w₀ s(v₀, v₁) * (totalEdgeWeight Gj1 w₀ / ((k - j - 1 : ℕ) : ℝ)) ^ (k - j - 1) ≤
            ((w₀ s(v₀, v₁) + totalEdgeWeight Gj1 w₀) / ((k - j : ℕ) : ℝ)) ^ (k - j) := by
        have hraw := weighted_am_gm_two_pow (m := k - j - 1) (by omega)
          (a := w₀ s(v₀, v₁)) (b := totalEdgeWeight Gj1 w₀ / ((k - j - 1 : ℕ) : ℝ))
          (hw₀_all s(v₀, v₁)) (div_nonneg hGj1_nonneg (by positivity))
        have hkj1_pos : ((k - j - 1 : ℕ) : ℝ) ≠ 0 := by
          have : (1 : ℝ) ≤ ((k - j - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 1 ≤ k - j - 1 by omega)
          linarith
        have hnum : w₀ s(v₀, v₁) +
            ((k - j - 1 : ℕ) : ℝ) * (totalEdgeWeight Gj1 w₀ / ((k - j - 1 : ℕ) : ℝ)) =
            w₀ s(v₀, v₁) + totalEdgeWeight Gj1 w₀ := by
          rw [mul_div_cancel₀ _ hkj1_pos]
        have hden : ((k - j - 1 : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by
          have h1 : ((k - j - 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k - j), Nat.cast_sub (by omega : j ≤ k)]
            push_cast; ring
          have h2 : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub (by omega : j ≤ k)
          linarith
        have hpow_eq : k - j - 1 + 1 = k - j := by omega
        rw [hnum, hden, hpow_eq] at hraw
        exact hraw
      calc
        ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u),
            w₀ s(v ⟨j - 1, by omega⟩, u) * pathWeightBetween Gj1 w₀ (k - j) u v₀
          ≤ w₀ s(v₀, v₁) * pathWeightFrom Gj1 w₀ (k - j) v₀ := hsum_le
        _ ≤ w₀ s(v₀, v₁) * (totalEdgeWeight Gj1 w₀ / ((k - j - 1 : ℕ) : ℝ)) ^ (k - j - 1) :=
              mul_le_mul_of_nonneg_left hthm3 (hw₀_all s(v₀, v₁))
        _ ≤ ((w₀ s(v₀, v₁) + totalEdgeWeight Gj1 w₀) / ((k - j : ℕ) : ℝ)) ^ (k - j) := hamgm
        _ ≤ (((k : ℝ) - (j : ℝ)) / (k : ℝ) / ((k - j : ℕ) : ℝ)) ^ (k - j) := by
              refine pow_le_pow_left₀
                (div_nonneg (add_nonneg (hw₀_all _) hGj1_nonneg) (by positivity)) ?_ _
              exact div_le_div_of_nonneg_right hrem_le (by positivity)
        _ = 1 / (k : ℝ) ^ (k - j) := by
              have hkj_cast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) :=
                Nat.cast_sub (by omega : j ≤ k)
              have hkj_ne : (k : ℝ) - (j : ℝ) ≠ 0 := by
                have : (2 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
                  have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by omega)
                  linarith
                linarith
              rw [hkj_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hkj_ne, one_div_pow]
    have hprod_pref_eq : (∏ i ∈ Finset.Ico 1 j, d i) = 1 / (k : ℝ) ^ (j - 1) := by
      have hcongr : (∏ i ∈ Finset.Ico 1 j, d i) =
          ∏ _i ∈ Finset.Ico 1 j, (1 / (k : ℝ)) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hi2 := (Finset.mem_Ico.mp hi).2
          exact hd_all i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by omega⟩)
      rw [hcongr, Finset.prod_const, Nat.card_Ico, one_div_pow]
    have hstep_j := hgreedy j hj1_pos (by omega)
    rw [residualGraph_one, pathWeightBetween_deleteEdge_endpoints' hk w₀, hμ_val,
      hprod_pref_eq] at hstep_j
    have hfj_ge : 1 / (k : ℝ) ^ (k - j) ≤
        pathWeightBetween Gj w₀ (k - j + 1) (seqAt v v₀ (j - 1)) v₀ := by
      have hpos_pref : (0 : ℝ) < 1 / (k : ℝ) ^ (j - 1) := by positivity
      have h1 : (1 / (k : ℝ) ^ (j - 1)) * (1 / (k : ℝ) ^ (k - j)) = 1 / (k : ℝ) ^ (k - 1) := by
        rw [one_div_mul_one_div, ← pow_add]; congr 2; omega
      rw [← h1] at hstep_j
      exact le_of_mul_le_mul_left hstep_j hpos_pref
    have hfj_eq : pathWeightBetween Gj w₀ (k - j + 1) (seqAt v v₀ (j - 1)) v₀ =
        1 / (k : ℝ) ^ (k - j) := le_antisymm hfj_le hfj_ge
    have hpath_zero : ∀ u : Fin n, u ≠ seqAt v v₀ j →
        pathWeightBetween Gj1 w₀ (k - j) u v₀ = 0 :=
      fun u hu_ne ↦ no_path_in_residual_of_ne_seqAt hk hv0 hvinj hvu hj1_pos
        hG_j1_zero hu_ne
    have hkt_succ : k - j + 1 = (k - j) + 1 := rfl
    have hfj_expand := hfj_eq
    rw [hkt_succ, pathWeightBetween_succ Gj w₀ hkt2,
      seqAt_of_lt v v₀ (by omega : j - 1 < k - 1),
      (residualGraph_succ v₁ v₀ v hj1_pos (by omega : j ≤ k - 1)).symm] at hfj_expand
    have hw_step_eq : w₀ s(seqAt v v₀ (j - 1), seqAt v v₀ j) = 1 / (k : ℝ) := by
      by_cases hadj_step : Gj.Adj (v ⟨j - 1, by omega⟩) (seqAt v v₀ j)
      · have hmem_step : seqAt v v₀ j ∈ Finset.univ.filter
            (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_step⟩
        have hsingle :
            (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u),
              w₀ s(v ⟨j - 1, by omega⟩, u) * pathWeightBetween Gj1 w₀ (k - j) u v₀) =
            w₀ s(v ⟨j - 1, by omega⟩, seqAt v v₀ j) *
              pathWeightBetween Gj1 w₀ (k - j) (seqAt v v₀ j) v₀ := by
          refine Finset.sum_eq_single (seqAt v v₀ j) ?_ (fun hnot ↦ absurd hmem_step hnot)
          intro u _ hu_ne
          rw [hpath_zero u hu_ne, mul_zero]
        rw [hsingle] at hfj_expand
        have hw_le : w₀ s(v ⟨j - 1, by omega⟩, seqAt v v₀ j) ≤ 1 / (k : ℝ) := by
          apply weight_le_inv_k hk hw₀_max hpos
          rw [mem_edgeFinset]
          exact (residualGraph_le_top v₁ v₀ v j) hadj_step
        have hpath_le : pathWeightBetween Gj1 w₀ (k - j) (seqAt v v₀ j) v₀ ≤
            1 / (k : ℝ) ^ (k - j - 1) := by
          have hfrom_le : pathWeightBetween Gj1 w₀ (k - j) (seqAt v v₀ j) v₀ ≤
              pathWeightFrom Gj1 w₀ (k - j) v₀ := by
            classical
            rw [pathWeightBetween_symm, pathWeightFrom_def]
            exact Finset.single_le_sum
              (f := fun u ↦ pathWeightBetween Gj1 w₀ (k - j) v₀ u)
              (fun u _ ↦ pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
              ((@Finset.mem_erase _ (Classical.decEq _) _ _).mpr ⟨by
                rw [seqAt_of_lt v v₀ (by omega : j < k - 1)]; exact hvu _, Finset.mem_univ _⟩)
          have hthm3 := pathWeightFrom_le_pow hkt2 Gj1 (fun e _ ↦ hw₀_all e) v₀
          have hsub1 : ((k - j - 1 : ℕ) : ℝ) = ((k - j : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k - j)]; norm_num
          have hGj1_le : totalEdgeWeight Gj1 w₀ ≤ ((k : ℝ) - (j : ℝ) - 1) / (k : ℝ) := by
            have hbudget_j :=
              greedy_budget_le_one_full hk hw₀_prob hv₁₀ hv0 hvinj hvu hj1_pos (by omega)
            have hsum_j_eq : (∑ i ∈ Finset.Ico 1 (j + 1), d i) = (j : ℝ) / (k : ℝ) := by
              have hcongr : (∑ i ∈ Finset.Ico 1 (j + 1), d i) =
                  ∑ _i ∈ Finset.Ico 1 (j + 1), (1 / (k : ℝ)) :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hi2 := (Finset.mem_Ico.mp hi).2
                  exact hd_all i (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by omega⟩)
              rw [hcongr, Finset.sum_const, Nat.card_Ico,
                show j + 1 - 1 = j by omega, nsmul_eq_mul, mul_one_div]
            have hsum1 :
                1 / (k : ℝ) + (j : ℝ) / (k : ℝ) + ((k : ℝ) - (j : ℝ) - 1) / (k : ℝ) = 1 := by
              field_simp [hk_pos.ne']; ring
            change w₀ s(v₀, v₁) + (∑ i ∈ Finset.Ico 1 (j + 1), d i) +
              totalEdgeWeight Gj1 w₀ ≤ 1 at hbudget_j
            rw [hw₀_v0v1, hsum_j_eq] at hbudget_j
            linarith [hbudget_j, hsum1]
          calc
            pathWeightBetween Gj1 w₀ (k - j) (seqAt v v₀ j) v₀
              ≤ pathWeightFrom Gj1 w₀ (k - j) v₀ := hfrom_le
            _ ≤ (totalEdgeWeight Gj1 w₀ / ((k - j - 1 : ℕ) : ℝ)) ^ (k - j - 1) := by
                  rw [hsub1]; exact hthm3
            _ ≤ (((k : ℝ) - (j : ℝ) - 1) / (k : ℝ) / ((k - j - 1 : ℕ) : ℝ)) ^ (k - j - 1) := by
                  refine pow_le_pow_left₀ (div_nonneg hGj1_nonneg (by positivity)) ?_ _
                  exact div_le_div_of_nonneg_right hGj1_le (by positivity)
            _ = 1 / (k : ℝ) ^ (k - j - 1) := by
                  have hkj1_cast : ((k - j - 1 : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) - 1 := by
                    rw [Nat.cast_sub (by omega : 1 ≤ k - j), Nat.cast_sub (by omega : j ≤ k)]
                    push_cast; ring
                  have hkj1_ne : (k : ℝ) - (j : ℝ) - 1 ≠ 0 := by
                    have : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) - 1 := by
                      have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by omega)
                      linarith
                    linarith
                  rw [hkj1_cast, div_div, mul_comm (k : ℝ), ← div_div,
                    div_self hkj1_ne, one_div_pow]
        have hmul_eq : (1 / (k : ℝ)) * (1 / (k : ℝ) ^ (k - j - 1)) ≤
            w₀ s(v ⟨j - 1, by omega⟩, seqAt v v₀ j) *
              pathWeightBetween Gj1 w₀ (k - j) (seqAt v v₀ j) v₀ := by
          have hexp : k - j - 1 + 1 = k - j := by omega
          rw [hfj_expand, one_div_mul_one_div, ← pow_succ', hexp]
        rw [seqAt_of_lt v v₀ (by omega : j - 1 < k - 1)]
        exact (mul_eq_mul_of_le_of_le (hw₀_all _)
          (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
          hw_le hpath_le (by positivity) (by positivity) hmul_eq).1
      · exfalso
        have hzero_sum :
            (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj (v ⟨j - 1, by omega⟩) u),
              w₀ s(v ⟨j - 1, by omega⟩, u) * pathWeightBetween Gj1 w₀ (k - j) u v₀) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hu_ne : u ≠ seqAt v v₀ j := by
            intro heq; subst heq; exact hadj_step (Finset.mem_filter.mp hu).2
          rw [hpath_zero u hu_ne, mul_zero]
        rw [hzero_sum] at hfj_expand
        have : (0 : ℝ) < 1 / (k : ℝ) ^ (k - j) := by positivity
        linarith
    refine ⟨hw_step_eq, ?_⟩
    intro e he hnotC
    induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeSet] at he
    let vj := v ⟨j - 1, by omega⟩
    have hseq1 : seqAt v v₀ (j - 1) = vj := seqAt_of_lt v v₀ (by omega)
    have hdj_sum :
        (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u), w₀ s(vj, u)) = 1 / (k : ℝ) := by
      have h := hd_all j (Finset.mem_Ico.mpr ⟨hj1_pos, by omega⟩)
      rw [weightedDegree_def, hseq1] at h
      exact h
    have hnext_mem : seqAt v v₀ j ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot_adj
      have hzero_sum :
          (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u),
            w₀ s(vj, u) * pathWeightBetween Gj1 w₀ (k - j) u v₀) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hu_ne : u ≠ seqAt v v₀ j := by
          intro heq; subst heq; exact hnot_adj (Finset.mem_filter.mp hu).2
        rw [hpath_zero u hu_ne, mul_zero]
      rw [hzero_sum] at hfj_expand
      have : (0 : ℝ) < 1 / (k : ℝ) ^ (k - j) := by positivity
      linarith
    have hw_vj_next : w₀ s(vj, seqAt v v₀ j) = 1 / (k : ℝ) := by
      rwa [hseq1] at hw_step_eq
    by_cases ha : a = vj
    · subst ha
      have hb_ne_next : b ≠ seqAt v v₀ j := by
        intro hb; subst hb; apply hnotC
        have hmem := hstep_in_CFin hj1_pos (by omega : j ≤ k - 1)
        rwa [hseq1] at hmem
      have hb_erase : b ∈ (Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u)).erase (seqAt v v₀ j) :=
        Finset.mem_erase.mpr ⟨hb_ne_next, Finset.mem_filter.mpr ⟨Finset.mem_univ b, he⟩⟩
      rw [← Finset.add_sum_erase _ _ hnext_mem, hw_vj_next] at hdj_sum
      have hrem_zero :
          (∑ u ∈ (Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u)).erase (seqAt v v₀ j),
            w₀ s(vj, u)) = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hw₀_all _).mp hrem_zero b hb_erase
    · by_cases hb : b = vj
      · subst hb
        have ha_ne_next : a ≠ seqAt v v₀ j := by
          intro ha'; subst ha'; apply hnotC
          rw [Sym2.eq_swap]
          have hmem := hstep_in_CFin hj1_pos (by omega : j ≤ k - 1)
          rwa [hseq1] at hmem
        have ha_erase :
            a ∈ (Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u)).erase (seqAt v v₀ j) :=
          Finset.mem_erase.mpr ⟨ha_ne_next, Finset.mem_filter.mpr ⟨Finset.mem_univ a, he.symm⟩⟩
        rw [← Finset.add_sum_erase _ _ hnext_mem, hw_vj_next] at hdj_sum
        have hrem_zero :
            (∑ u ∈ (Finset.univ.filter (fun u : Fin n ↦ Gj.Adj vj u)).erase (seqAt v v₀ j),
              w₀ s(vj, u)) = 0 := by linarith
        rw [Sym2.eq_swap]
        exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hw₀_all _).mp hrem_zero a ha_erase
      · have hadj_Gj1 : Gj1.Adj a b := by
          change (residualGraph v₁ v₀ v (j + 1)).Adj a b
          rw [residualGraph_succ v₁ v₀ v hj1_pos (by omega : j ≤ k - 1)]
          exact ⟨Finset.notMem_singleton.mpr ha, Finset.notMem_singleton.mpr hb, he⟩
        refine hG_j1_zero s(a, b) ?_ hnotC
        rw [mem_edgeSet]
        exact hadj_Gj1

/-- **Theorem 2 (`\ref{thm1}` in `arXiv:2205.15810v1`) — equality characterization**:
for every `k ≥ 3`, every finite vertex type `V`, and every probability edge weighting `w` on `K_V`,
equality $\sum_{C_k \subseteq K_V} p_w(C_k) = 1/k^k$ holds if and only if there exists a fixed
$k$-cycle $C \subseteq K_V$ such that $w(e) = 1/k$ for all $e \in E(C)$ and $w(e) = 0$ for all
$e \in E(K_V) \setminus E(C)$. -/
theorem weightedCopySum_cycleGraph_eq_inv_pow_iff {V : Type*} [Finite V] {k : ℕ} (hk : 3 ≤ k)
    {w : Sym2 V → ℝ} (hw : IsProbabilityEdgeWeight (⊤ : SimpleGraph V) w) :
    weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) = 1 / (k : ℝ) ^ k ↔
      ∃ C : (⊤ : SimpleGraph V).Subgraph,
        Nonempty (cycleGraph k ≃g C.coe) ∧
        (∀ e ∈ C.edgeSet, w e = 1 / (k : ℝ)) ∧
        (∀ e ∈ (⊤ : SimpleGraph V).edgeSet, e ∉ C.edgeSet → w e = 0) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  constructor
  · intro heq
    let n := Fintype.card V
    have hkn : k ≤ n := by
      by_contra hlt
      have hzero : weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) = 0 := by
        rw [weightedCopySum_def]
        refine Finset.sum_eq_zero fun H' hH' ↦ ?_
        rw [Set.Finite.mem_toFinset] at hH'
        obtain ⟨e₀⟩ := hH'
        have hcard := Fintype.card_congr e₀.toEquiv
        rw [Fintype.card_fin] at hcard
        have hle : Fintype.card H'.verts ≤ n := Fintype.card_subtype_le _
        omega
      rw [hzero] at heq
      have hpos_rhs : (0 : ℝ) < 1 / (k : ℝ) ^ k := by positivity
      linarith
    let eV : V ≃ Fin n := Fintype.equivFin V
    let wFin : Sym2 (Fin n) → ℝ := fun e ↦ w (Sym2.map eV.symm e)
    let w₀ : Sym2 (Fin n) → ℝ := fun e ↦ if e.IsDiag then 0 else wFin e
    have hw₀_all : ∀ e, 0 ≤ w₀ e := by
      intro e
      dsimp [w₀, wFin]
      split_ifs with hd
      · exact le_rfl
      · refine hw.1 _ ?_
        induction e using Sym2.ind with | _ a b =>
        simp only [edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet] at hd ⊢
        exact eV.symm.injective.ne hd
    have hw₀_edge : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, w₀ e = wFin e := by
      intro e he
      rw [mem_edgeFinset] at he
      exact ite_eq_right (by simpa [edgeSet_top] using he)
    have hw₀_prob : IsProbabilityEdgeWeight (⊤ : SimpleGraph (Fin n)) w₀ := by
      refine ⟨fun e _ ↦ hw₀_all e, ?_⟩
      rw [totalEdgeWeight_eq_sum_edgeFinset, Finset.sum_congr rfl hw₀_edge]
      have hsum : (∑ e ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset, wFin e) =
          ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, w e := by
        refine Finset.sum_bij (fun e _ ↦ Sym2.map eV.symm e)
          (fun e he ↦ by
            induction e using Sym2.ind with | _ a b =>
            rw [mem_edgeFinset] at he ⊢
            exact eV.symm.injective.ne he)
          (fun e₁ _ e₂ _ h ↦ by
            have := congrArg (Sym2.map eV) h
            simpa [Sym2.map_map] using this)
          (fun e he ↦ by
            induction e using Sym2.ind with | _ a b =>
            rw [mem_edgeFinset] at he
            refine ⟨s(eV a, eV b), ?_, by simp⟩
            rw [mem_edgeFinset]
            exact eV.injective.ne he)
          (fun _ _ ↦ rfl)
      rw [hsum, ← totalEdgeWeight_eq_sum_edgeFinset]
      exact hw.2
    let isoK : (⊤ : SimpleGraph V) ≃g (⊤ : SimpleGraph (Fin n)) :=
      { toEquiv := eV, map_rel_iff' := eV.injective.ne_iff }
    have hw₀_copy :
        weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k) = 1 / (k : ℝ) ^ k := by
      have htransfer : weightedCopySum (⊤ : SimpleGraph V) w (cycleGraph k) =
          weightedCopySum (⊤ : SimpleGraph (Fin n)) wFin (cycleGraph k) := by
        rw [weightedCopySum_def, weightedCopySum_def]
        refine Finset.sum_bij (fun H' _ ↦ Subgraph.map isoK.toHom H')
          (fun H' hH' ↦ by
            rw [Set.Finite.mem_toFinset] at hH' ⊢
            obtain ⟨e₀⟩ := hH'
            let embIso : H'.coe ≃g (Subgraph.map isoK.toHom H').coe :=
              { toFun := fun x ↦ ⟨isoK x.1, ⟨x.1, x.2, rfl⟩⟩
                invFun := fun y ↦ ⟨isoK.symm y.1, by
                  rcases y.2 with ⟨z, hz, hzy⟩
                  have : isoK.symm y.1 = z := by rw [← hzy]; exact isoK.symm_apply_apply z
                  rwa [this]⟩
                left_inv := fun x ↦ Subtype.ext (isoK.symm_apply_apply x.1)
                right_inv := fun y ↦ Subtype.ext (isoK.apply_symm_apply y.1)
                map_rel_iff' := by
                  intro a b
                  simp only [Subgraph.coe_adj, Subgraph.map_adj]
                  constructor
                  · rintro ⟨x, y, hxy, hxa, hyb⟩
                    have hxa' : x = a.1 := isoK.injective hxa
                    have hyb' : y = b.1 := isoK.injective hyb
                    rwa [← hxa', ← hyb']
                  · intro hab
                    exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
            exact ⟨e₀.trans embIso⟩)
          (fun H₁ _ H₂ _ h ↦ by
            ext a b
            · constructor
              · intro ha
                have : isoK a ∈ (Subgraph.map isoK.toHom H₁).verts := ⟨a, ha, rfl⟩
                rw [h] at this
                rcases this with ⟨x, hx, hxa⟩
                rwa [← isoK.injective hxa]
              · intro ha
                have : isoK a ∈ (Subgraph.map isoK.toHom H₂).verts := ⟨a, ha, rfl⟩
                rw [← h] at this
                rcases this with ⟨x, hx, hxa⟩
                rwa [← isoK.injective hxa]
            · constructor
              · intro hab
                have : (Subgraph.map isoK.toHom H₁).Adj (isoK a) (isoK b) := ⟨a, b, hab, rfl, rfl⟩
                rw [h] at this
                rcases this with ⟨x, y, hxy, hxa, hyb⟩
                rwa [← isoK.injective hxa, ← isoK.injective hyb]
              · intro hab
                have : (Subgraph.map isoK.toHom H₂).Adj (isoK a) (isoK b) := ⟨a, b, hab, rfl, rfl⟩
                rw [← h] at this
                rcases this with ⟨x, y, hxy, hxa, hyb⟩
                rwa [← isoK.injective hxa, ← isoK.injective hyb])
          (fun H'' hH'' ↦ by
            rw [Set.Finite.mem_toFinset] at hH''
            obtain ⟨e₀⟩ := hH''
            refine ⟨Subgraph.map isoK.symm.toHom H'', ?_, ?_⟩
            · rw [Set.Finite.mem_toFinset]
              let embIso : H''.coe ≃g (Subgraph.map isoK.symm.toHom H'').coe :=
                { toFun := fun x ↦ ⟨isoK.symm x.1, ⟨x.1, x.2, rfl⟩⟩
                  invFun := fun y ↦ ⟨isoK y.1, by
                    rcases y.2 with ⟨z, hz, hzy⟩
                    have : isoK y.1 = z := by rw [← hzy]; exact isoK.apply_symm_apply z
                    rwa [this]⟩
                  left_inv := fun x ↦ Subtype.ext (isoK.apply_symm_apply x.1)
                  right_inv := fun y ↦ Subtype.ext (isoK.symm_apply_apply y.1)
                  map_rel_iff' := by
                    intro a b
                    simp only [Subgraph.coe_adj, Subgraph.map_adj]
                    constructor
                    · rintro ⟨x, y, hxy, hxa, hyb⟩
                      have hxa' : x = a.1 := isoK.symm.injective hxa
                      have hyb' : y = b.1 := isoK.symm.injective hyb
                      rwa [← hxa', ← hyb']
                    · intro hab
                      exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
              exact ⟨e₀.trans embIso⟩
            · ext a b
              · simp only [Subgraph.map_verts, Set.mem_image]
                constructor
                · rintro ⟨x, ⟨z, hz, rfl⟩, hxa⟩
                  change isoK (isoK.symm z) = a at hxa
                  rw [isoK.apply_symm_apply] at hxa
                  rwa [← hxa]
                · intro ha
                  exact ⟨isoK.symm a, ⟨a, ha, rfl⟩, by simp⟩
              · simp only [Subgraph.map_adj]
                constructor
                · rintro ⟨x, y, ⟨u, v, huv, rfl, rfl⟩, hxa, hyb⟩
                  change isoK (isoK.symm u) = a at hxa
                  change isoK (isoK.symm v) = b at hyb
                  rw [isoK.apply_symm_apply] at hxa hyb
                  rwa [← hxa, ← hyb]
                · intro hab
                  exact ⟨isoK.symm a, isoK.symm b, ⟨a, b, hab, rfl, rfl⟩,
                    by simp, by simp⟩)
          (fun H' _ ↦ by
            rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
            refine Finset.prod_bij (fun e _ ↦ Sym2.map isoK e)
              (fun e he ↦ by
                rw [Set.Finite.mem_toFinset] at he ⊢
                rw [Subgraph.edgeSet_map]
                exact ⟨e, he, rfl⟩)
              (fun e₁ _ e₂ _ h ↦ by
                have := congrArg (Sym2.map isoK.symm) h
                simpa [Sym2.map_map] using this)
              (fun e' he' ↦ by
                rw [Set.Finite.mem_toFinset] at he'
                change e' ∈ (Subgraph.map isoK.toHom H').edgeSet at he'
                rw [Subgraph.edgeSet_map] at he'
                rcases he' with ⟨e, he, rfl⟩
                exact ⟨e, (Set.Finite.mem_toFinset _).mpr he, rfl⟩)
              (fun e _ ↦ by
                dsimp [wFin, isoK]
                simp [Sym2.map_map]))
      have hdiag_eq : weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k) =
          weightedCopySum (⊤ : SimpleGraph (Fin n)) wFin (cycleGraph k) := by
        rw [weightedCopySum_def, weightedCopySum_def]
        refine Finset.sum_congr rfl fun H' _ ↦ ?_
        rw [subgraphEdgeProd_def, subgraphEdgeProd_def]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        exact hw₀_edge e
          (mem_edgeFinset.mpr (H'.edgeSet_subset ((Set.Finite.mem_toFinset _).mp he)))
      rw [hdiag_eq, ← htransfer, heq]
    have hw₀_max : IsCycleWeightMaximizer n k w₀ :=
      ⟨hw₀_prob, fun w' hw' ↦ by rw [hw₀_copy]; exact weightedCopySum_cycleGraph_le_inv_pow hk hw'⟩
    have hpos : 0 < weightedCopySum (⊤ : SimpleGraph (Fin n)) w₀ (cycleGraph k) := by
      rw [hw₀_copy]; positivity
    have hE_nonempty : (⊤ : SimpleGraph (Fin n)).edgeFinset.Nonempty := by
      refine ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
      rw [mem_edgeFinset]
      change (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    obtain ⟨eMax, heMax_mem, heMax_max⟩ :=
      Finset.exists_max_image (⊤ : SimpleGraph (Fin n)).edgeFinset w₀ hE_nonempty
    have hw_eMax_pos : 0 < w₀ eMax := by
      by_contra hle
      have hzero : (⊤ : SimpleGraph (Fin n)).edgeFinset.sum w₀ ≤ 0 :=
        Finset.sum_nonpos fun e he ↦ le_trans (heMax_max e he) (not_lt.mp hle)
      rw [← totalEdgeWeight_eq_sum_edgeFinset, hw₀_prob.2] at hzero
      linarith
    induction eMax using Sym2.ind with | _ v₀ v₁ =>
    have hv₁₀ : v₁ ≠ v₀ := by
      rw [mem_edgeFinset] at heMax_mem
      exact Ne.symm (by simpa using heMax_mem)
    have hμ_val :
        pathWeightBetween (⊤ : SimpleGraph (Fin n)) w₀ k v₁ v₀ = 1 / (k : ℝ) ^ (k - 1) := by
      have h1 := edgePathWeight_eq_k_mul_of_pos hk hw₀_max heMax_mem hw_eMax_pos
      rw [Sym2.eq_swap, edgePathWeight_mk, hw₀_copy] at h1
      rw [h1]
      have hk1 : k = (k - 1) + 1 := by omega
      have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * (k : ℝ) := by
        rw [hk1, pow_succ', mul_comm]; simp
      rw [hpow]
      field_simp [hk_pos.ne']
    obtain ⟨v, hv0, hvinj, hvu, hgreedy⟩ :=
      exists_greedy_vertex_seq_pathWeight_le (V := Fin n) hk (by simpa using hkn)
        (fun e _ ↦ hw₀_all e) hv₁₀
    let d (i : ℕ) : ℝ := weightedDegree (residualGraph v₁ v₀ v i) w₀ (seqAt v v₀ (i - 1))
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ weightedDegree_nonneg (fun e _ ↦ hw₀_all e) _
    have hcase1 : (∑ i ∈ Finset.Ico 1 (k - 1), d i) ≤ ((k : ℝ) - 2) / (k : ℝ) := by
      by_contra hcase2
      push Not at hcase2
      let P_t (t : ℕ) : Prop :=
        1 ≤ t ∧ t ≤ k - 2 ∧ ((t : ℝ) / (k : ℝ)) < ∑ i ∈ Finset.Ico 1 (t + 1), d i
      have hex_t : ∃ t, P_t t := ⟨k - 2, by omega, le_rfl, by
        have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
        have hico : k - 2 + 1 = k - 1 := by omega
        rw [hk2_cast, hico]
        exact hcase2⟩
      let t := Nat.find hex_t
      have ⟨ht1, htk2, ht_gt⟩ := Nat.find_spec hex_t
      have ht_prev_le : (∑ i ∈ Finset.Ico 1 t, d i) ≤ ((t : ℝ) - 1) / (k : ℝ) := by
        by_cases ht_eq1 : t = 1
        · rw [ht_eq1]; simp
        · have hnot := Nat.find_min hex_t (by omega : t - 1 < t)
          simp only [P_t, not_and, not_lt] at hnot
          have hle := hnot (by omega) (by omega)
          have hico : t - 1 + 1 = t := by omega
          have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
            simp [Nat.cast_sub (by omega : 1 ≤ t)]
          rwa [hico, ht1_cast] at hle
      have hprod_t_le : (∏ i ∈ Finset.Ico 1 t, d i) ≤ 1 / (k : ℝ) ^ (t - 1) := by
        by_cases ht_eq1 : t = 1
        · rw [ht_eq1]; simp
        · have hcard : (Finset.Ico 1 t).card = t - 1 := by simp
          have hcard_pos : 0 < (Finset.Ico 1 t).card := by omega
          calc
            (∏ i ∈ Finset.Ico 1 t, d i)
              ≤ ((∑ i ∈ Finset.Ico 1 t, d i) / ((Finset.Ico 1 t).card : ℝ)) ^
                  (Finset.Ico 1 t).card :=
                uniform_am_gm_finset (Finset.Ico 1 t) (Finset.card_pos.mp hcard_pos)
                  (fun i _ ↦ hd_nonneg i)
            _ ≤ (((t : ℝ) - 1) / (k : ℝ) / ((t - 1 : ℕ) : ℝ)) ^ (t - 1) := by
                rw [hcard]
                refine pow_le_pow_left₀
                  (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd_nonneg i) (by positivity)) ?_ _
                exact div_le_div_of_nonneg_right ht_prev_le (by positivity)
            _ = 1 / (k : ℝ) ^ (t - 1) := by
                have ht1_cast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
                  simp [Nat.cast_sub (by omega : 1 ≤ t)]
                have ht1_ne : (t : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
                  linarith
                rw [ht1_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self ht1_ne, one_div_pow]
      have hbudget := greedy_budget_le_one_full hk hw₀_prob hv₁₀ hv0 hvinj hvu ht1 (by omega)
      have hrem_lt : w₀ s(v₀, v₁) + totalEdgeWeight (residualGraph v₁ v₀ v (t + 1)) w₀ <
          ((k : ℝ) - (t : ℝ)) / (k : ℝ) := by
        have h1 : ((t : ℝ) / (k : ℝ)) + ((k : ℝ) - (t : ℝ)) / (k : ℝ) = 1 := by
          field_simp [hk_pos.ne']
          ring
        linarith
      have hkt2 : 2 ≤ k - t := by omega
      let Gt := residualGraph v₁ v₀ v t
      let Gt1 := residualGraph v₁ v₀ v (t + 1)
      have hGt1_nonneg : 0 ≤ totalEdgeWeight Gt1 w₀ := by
        rw [totalEdgeWeight_def]
        exact Finset.sum_nonneg fun e _ ↦ hw₀_all e
      have hft_lt :
          pathWeightBetween Gt w₀ (k - t + 1) (seqAt v v₀ (t - 1)) v₀ <
            1 / (k : ℝ) ^ (k - t) := by
        have hkt_succ : k - t + 1 = (k - t) + 1 := rfl
        rw [hkt_succ, pathWeightBetween_succ Gt w₀ hkt2,
          seqAt_of_lt v v₀ (by omega : t - 1 < k - 1),
          (residualGraph_succ v₁ v₀ v ht1 (by omega : t ≤ k - 1)).symm]
        have hsum_le :
            (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
              w₀ s(v ⟨t - 1, by omega⟩, u) * pathWeightBetween Gt1 w₀ (k - t) u v₀) ≤
            w₀ s(v₀, v₁) * pathWeightFrom Gt1 w₀ (k - t) v₀ := by
          have hfrom_univ : pathWeightFrom Gt1 w₀ (k - t) v₀ =
              ∑ u ∈ Finset.univ, pathWeightBetween Gt1 w₀ (k - t) u v₀ := by
            rw [pathWeightFrom_def]
            simp_rw [pathWeightBetween_symm Gt1 w₀ (k - t) v₀]
            have hadd := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
              (fun u ↦ pathWeightBetween Gt1 w₀ (k - t) u v₀) (Finset.mem_univ v₀)
            rw [pathWeightBetween_self Gt1 w₀ (k - t) v₀, add_zero] at hadd
            convert hadd
          rw [hfrom_univ, Finset.mul_sum]
          calc
            (∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
                w₀ s(v ⟨t - 1, by omega⟩, u) * pathWeightBetween Gt1 w₀ (k - t) u v₀)
              ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
                  w₀ s(v₀, v₁) * pathWeightBetween Gt1 w₀ (k - t) u v₀ := by
                refine Finset.sum_le_sum fun u hu ↦ ?_
                have hadj_u : Gt.Adj (v ⟨t - 1, by omega⟩) u := (Finset.mem_filter.mp hu).2
                refine mul_le_mul_of_nonneg_right ?_
                  (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
                refine heMax_max s(v ⟨t - 1, by omega⟩, u) ?_
                rw [mem_edgeFinset]
                exact hadj_u.ne
            _ ≤ ∑ u ∈ Finset.univ, w₀ s(v₀, v₁) * pathWeightBetween Gt1 w₀ (k - t) u v₀ :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ ↦
                  mul_nonneg (hw₀_all _) (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
        have hthm3 :
            pathWeightFrom Gt1 w₀ (k - t) v₀ ≤
              (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) ^ (k - t - 1) := by
          have hsub1 : ((k - t - 1 : ℕ) : ℝ) = ((k - t : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k - t)]; norm_num
          rw [hsub1]
          exact pathWeightFrom_le_pow hkt2 Gt1 (fun e _ ↦ hw₀_all e) v₀
        have hamgm :
            w₀ s(v₀, v₁) * (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) ^ (k - t - 1) ≤
              ((w₀ s(v₀, v₁) + totalEdgeWeight Gt1 w₀) / ((k - t : ℕ) : ℝ)) ^ (k - t) := by
          have hraw := weighted_am_gm_two_pow (m := k - t - 1) (by omega)
            (a := w₀ s(v₀, v₁)) (b := totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ))
            (hw₀_all s(v₀, v₁)) (div_nonneg hGt1_nonneg (by positivity))
          have hkt1_pos : ((k - t - 1 : ℕ) : ℝ) ≠ 0 := by
            have : (1 : ℝ) ≤ ((k - t - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show 1 ≤ k - t - 1 by omega)
            linarith
          have hnum : w₀ s(v₀, v₁) +
              ((k - t - 1 : ℕ) : ℝ) * (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) =
              w₀ s(v₀, v₁) + totalEdgeWeight Gt1 w₀ := by
            rw [mul_div_cancel₀ _ hkt1_pos]
          have hden : ((k - t - 1 : ℕ) : ℝ) + 1 = ((k - t : ℕ) : ℝ) := by
            have h1 : ((k - t - 1 : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ k - t), Nat.cast_sub (by omega : t ≤ k)]
              push_cast; ring
            have h2 : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub (by omega : t ≤ k)
            linarith
          have hpow_eq : k - t - 1 + 1 = k - t := by omega
          rw [hnum, hden, hpow_eq] at hraw
          exact hraw
        calc
          ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ Gt.Adj (v ⟨t - 1, by omega⟩) u),
              w₀ s(v ⟨t - 1, by omega⟩, u) * pathWeightBetween Gt1 w₀ (k - t) u v₀
            ≤ w₀ s(v₀, v₁) * pathWeightFrom Gt1 w₀ (k - t) v₀ := hsum_le
          _ ≤ w₀ s(v₀, v₁) * (totalEdgeWeight Gt1 w₀ / ((k - t - 1 : ℕ) : ℝ)) ^ (k - t - 1) :=
                mul_le_mul_of_nonneg_left hthm3 (hw₀_all s(v₀, v₁))
          _ ≤ ((w₀ s(v₀, v₁) + totalEdgeWeight Gt1 w₀) / ((k - t : ℕ) : ℝ)) ^ (k - t) := hamgm
          _ < (((k : ℝ) - (t : ℝ)) / (k : ℝ) / ((k - t : ℕ) : ℝ)) ^ (k - t) := by
                refine pow_lt_pow_left₀
                  (div_lt_div_of_pos_right hrem_lt (by positivity))
                  (div_nonneg (add_nonneg (hw₀_all _) hGt1_nonneg) (by positivity))
                  (by omega)
          _ = 1 / (k : ℝ) ^ (k - t) := by
                have hkt_cast : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) :=
                  Nat.cast_sub (by omega : t ≤ k)
                have hkt_ne : (k : ℝ) - (t : ℝ) ≠ 0 := by
                  have : (2 : ℝ) ≤ (k : ℝ) - (t : ℝ) := by
                    have : (t : ℝ) + 2 ≤ k := by exact_mod_cast (show t + 2 ≤ k by omega)
                    linarith
                  linarith
                rw [hkt_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hkt_ne, one_div_pow]
      have hstep := hgreedy t ht1 (by omega)
      rw [residualGraph_one, pathWeightBetween_deleteEdge_endpoints' hk w₀, hμ_val] at hstep
      have hstrict : 1 / (k : ℝ) ^ (k - 1) < 1 / (k : ℝ) ^ (k - 1) := by
        calc
          1 / (k : ℝ) ^ (k - 1)
            ≤ (∏ i ∈ Finset.Ico 1 t, d i) *
                pathWeightBetween Gt w₀ (k - t + 1) (seqAt v v₀ (t - 1)) v₀ := hstep
          _ ≤ (1 / (k : ℝ) ^ (t - 1)) *
                pathWeightBetween Gt w₀ (k - t + 1) (seqAt v v₀ (t - 1)) v₀ :=
              mul_le_mul_of_nonneg_right hprod_t_le
                (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
          _ < (1 / (k : ℝ) ^ (t - 1)) * (1 / (k : ℝ) ^ (k - t)) :=
              mul_lt_mul_of_pos_left hft_lt (by positivity)
          _ = 1 / (k : ℝ) ^ (k - 1) := by
              rw [one_div_mul_one_div, ← pow_add]; congr 2; omega
      exact lt_irrefl _ hstrict
    have hcard_ico : (Finset.Ico 1 (k - 1)).card = k - 2 := by simp; omega
    have hcard_pos : 0 < (Finset.Ico 1 (k - 1)).card := by omega
    have hprod_le : (∏ i ∈ Finset.Ico 1 (k - 1), d i) ≤ 1 / (k : ℝ) ^ (k - 2) := by
      calc
        (∏ i ∈ Finset.Ico 1 (k - 1), d i)
          ≤ ((∑ i ∈ Finset.Ico 1 (k - 1), d i) / ((Finset.Ico 1 (k - 1)).card : ℝ)) ^
              (Finset.Ico 1 (k - 1)).card :=
            uniform_am_gm_finset (Finset.Ico 1 (k - 1)) (Finset.card_pos.mp hcard_pos)
              (fun i _ ↦ hd_nonneg i)
        _ ≤ (((k : ℝ) - 2) / (k : ℝ) / ((k - 2 : ℕ) : ℝ)) ^ (k - 2) := by
            rw [hcard_ico]
            refine pow_le_pow_left₀
              (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd_nonneg i) (by positivity)) ?_ _
            exact div_le_div_of_nonneg_right hcase1 (by positivity)
        _ = 1 / (k : ℝ) ^ (k - 2) := by
            have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
            have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
              have : (3 : ℝ) ≤ k := by exact_mod_cast hk
              linarith
            rw [hk2_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hk2_ne, one_div_pow]
    have hlast_le :
        pathWeightBetween (residualGraph v₁ v₀ v (k - 1)) w₀ (k - (k - 1) + 1)
          (seqAt v v₀ ((k - 1) - 1)) v₀ ≤ 1 / (k : ℝ) := by
      have hr2 : k - (k - 1) + 1 = 2 := by omega
      rw [hr2, seqAt_of_lt v v₀ (by omega : (k - 1) - 1 < k - 1),
        pathWeightBetween_two (huv := hvu _)]
      split_ifs with hadj
      · apply weight_le_inv_k hk hw₀_max hpos
        rw [mem_edgeFinset]
        exact (residualGraph_le_top v₁ v₀ v (k - 1)) hadj
      · positivity
    have hstep_full := hgreedy (k - 1) (by omega) le_rfl
    rw [residualGraph_one, pathWeightBetween_deleteEdge_endpoints' hk w₀, hμ_val] at hstep_full
    have hprod_mul_eq : (1 / (k : ℝ) ^ (k - 2)) * (1 / (k : ℝ)) ≤
        (∏ i ∈ Finset.Ico 1 (k - 1), d i) *
          pathWeightBetween (residualGraph v₁ v₀ v (k - 1)) w₀ (k - (k - 1) + 1)
            (seqAt v v₀ ((k - 1) - 1)) v₀ := by
      calc
        (1 / (k : ℝ) ^ (k - 2)) * (1 / (k : ℝ))
          = 1 / (k : ℝ) ^ (k - 1) := by
            rw [one_div_mul_one_div, ← pow_succ]; congr 2; omega
        _ ≤ _ := hstep_full
    obtain ⟨hprod_eq, hlast_eq⟩ := mul_eq_mul_of_le_of_le
      (Finset.prod_nonneg fun i _ ↦ hd_nonneg i)
      (pathWeightBetween_nonneg (fun e _ ↦ hw₀_all e) _ _ _)
      hprod_le hlast_le (by positivity) (by positivity) hprod_mul_eq
    have hseq_k1 : seqAt v v₀ (k - 1) = v₀ := by simp [seqAt_def]
    have hlast_edge_eq :
        w₀ s(seqAt v v₀ (k - 2), seqAt v v₀ (k - 1)) = 1 / (k : ℝ) := by
      have hr2 : k - (k - 1) + 1 = 2 := by omega
      have hk12 : (k - 1) - 1 = k - 2 := by omega
      rw [hr2, hk12, seqAt_of_lt v v₀ (by omega : k - 2 < k - 1),
        pathWeightBetween_two (huv := hvu _)] at hlast_eq
      rw [seqAt_of_lt v v₀ (by omega : k - 2 < k - 1), hseq_k1]
      split_ifs at hlast_eq with hadj
      · exact hlast_eq
      · have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        linarith
    have hsum_d_eq : (∑ i ∈ Finset.Ico 1 (k - 1), d i) = ((k : ℝ) - 2) / (k : ℝ) := by
      have hamgm_le := uniform_am_gm_finset (Finset.Ico 1 (k - 1)) (Finset.card_pos.mp hcard_pos)
        (fun i _ ↦ hd_nonneg i)
      rw [hprod_eq, hcard_ico] at hamgm_le
      have hpow_le : (1 / (k : ℝ)) ^ (k - 2) ≤
          ((∑ i ∈ Finset.Ico 1 (k - 1), d i) / ((k - 2 : ℕ) : ℝ)) ^ (k - 2) := by
        simpa [one_div_pow] using hamgm_le
      have hbase_le : 1 / (k : ℝ) ≤ (∑ i ∈ Finset.Ico 1 (k - 1), d i) / ((k - 2 : ℕ) : ℝ) := by
        by_contra hlt
        push Not at hlt
        have : ((∑ i ∈ Finset.Ico 1 (k - 1), d i) / ((k - 2 : ℕ) : ℝ)) ^ (k - 2) <
            (1 / (k : ℝ)) ^ (k - 2) :=
          pow_lt_pow_left₀ hlt
            (div_nonneg (Finset.sum_nonneg fun i _ ↦ hd_nonneg i) (by positivity))
            (by omega)
        linarith
      have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
      have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [hk2_cast, le_div_iff₀ hk2_pos, one_div_mul_eq_div] at hbase_le
      exact le_antisymm hcase1 hbase_le
    have hd_each : ∀ i ∈ Finset.Ico 1 (k - 1), d i = 1 / (k : ℝ) := by
      have hamgm_eq : (∏ i ∈ Finset.Ico 1 (k - 1), d i) =
          ((∑ i ∈ Finset.Ico 1 (k - 1), d i) / ((Finset.Ico 1 (k - 1)).card : ℝ)) ^
            (Finset.Ico 1 (k - 1)).card := by
        rw [hprod_eq, hcard_ico, hsum_d_eq]
        have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
        have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
          have : (3 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        rw [hk2_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hk2_ne, one_div_pow]
      intro i hi
      have hval := (uniform_am_gm_eq_iff (Finset.Ico 1 (k - 1)) (Finset.card_pos.mp hcard_pos)
        (fun j _ ↦ hd_nonneg j)).mp hamgm_eq i hi
      rw [hval, hcard_ico, hsum_d_eq]
      have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub (by omega)
      have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      rw [hk2_cast, div_div, mul_comm (k : ℝ), ← div_div, div_self hk2_ne]
    have hbudget_all :=
      greedy_budget_le_one_full hk hw₀_prob hv₁₀ hv0 hvinj hvu (by omega : 1 ≤ k - 1) le_rfl
    have hico_split : (k - 1) + 1 = k := by omega
    rw [hico_split] at hbudget_all
    have hd_k1_ge : 1 / (k : ℝ) ≤ d (k - 1) := by
      have hk12 : (k - 1) - 1 = k - 2 := by omega
      have hmem_v₀ : v₀ ∈ Finset.univ.filter (fun u : Fin n ↦
          (residualGraph v₁ v₀ v (k - 1)).Adj (v ⟨k - 2, by omega⟩) u) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hr2 : k - (k - 1) + 1 = 2 := by omega
        have hlast_eq' := hlast_eq
        rw [hr2, hk12, seqAt_of_lt v v₀ (by omega : k - 2 < k - 1),
          pathWeightBetween_two (huv := hvu _)] at hlast_eq'
        split_ifs at hlast_eq' with hadj
        · exact hadj
        · have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
          linarith
      have hle_single :
          w₀ s(v ⟨k - 2, by omega⟩, v₀) ≤ d (k - 1) := by
        dsimp only [d]
        rw [weightedDegree_def, hk12, seqAt_of_lt v v₀ (by omega : k - 2 < k - 1)]
        exact Finset.single_le_sum (fun u _ ↦ hw₀_all _) hmem_v₀
      have hlast_v : w₀ s(v ⟨k - 2, by omega⟩, v₀) = 1 / (k : ℝ) := by
        have h := hlast_edge_eq
        rwa [seqAt_of_lt v v₀ (by omega : k - 2 < k - 1), hseq_k1] at h
      linarith [hlast_v, hle_single]
    have hw_v0v1_le : w₀ s(v₀, v₁) ≤ 1 / (k : ℝ) := by
      apply weight_le_inv_k hk hw₀_max hpos
      rw [mem_edgeFinset]
      exact hv₁₀.symm
    have hGk_nonneg : 0 ≤ totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ := by
      rw [totalEdgeWeight_def]
      exact Finset.sum_nonneg fun e _ ↦ hw₀_all e
    have hsum_k_split :
        (∑ i ∈ Finset.Ico 1 k, d i) = (∑ i ∈ Finset.Ico 1 (k - 1), d i) + d (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, Finset.sum_Ico_succ_top (by omega : 1 ≤ k - 1)]
    have hrem_budget :
        w₀ s(v₀, v₁) + d (k - 1) + totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ ≤
          1 / (k : ℝ) + 1 / (k : ℝ) := by
      have h1_sub : (1 : ℝ) - ((k : ℝ) - 2) / (k : ℝ) = 1 / (k : ℝ) + 1 / (k : ℝ) := by
        field_simp [hk_pos.ne']
        ring
      change w₀ s(v₀, v₁) + (∑ i ∈ Finset.Ico 1 k, d i) +
        totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ ≤ 1 at hbudget_all
      rw [hsum_k_split, hsum_d_eq] at hbudget_all
      linarith [hbudget_all, h1_sub]
    have hw_v0v1_ge : 1 / (k : ℝ) ≤ w₀ s(v₀, v₁) := by
      have hmem_last : s(v ⟨k - 2, by omega⟩, v₀) ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
        rw [mem_edgeFinset]
        exact hvu _
      have hle_max := heMax_max _ hmem_last
      have hlast_eq_k : w₀ s(v ⟨k - 2, by omega⟩, v₀) = 1 / (k : ℝ) := by
        have h := hlast_edge_eq
        rwa [seqAt_of_lt v v₀ (by omega : k - 2 < k - 1), hseq_k1] at h
      linarith [hle_max, hlast_eq_k]
    have hw_v0v1_eq : w₀ s(v₀, v₁) = 1 / (k : ℝ) := le_antisymm hw_v0v1_le hw_v0v1_ge
    have hd_k1_eq : d (k - 1) = 1 / (k : ℝ) := by
      have hlow : 1 / (k : ℝ) + d (k - 1) + 0 ≤
          w₀ s(v₀, v₁) + d (k - 1) + totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ :=
        add_le_add (add_le_add hw_v0v1_eq.ge le_rfl) hGk_nonneg
      have hbound : 1 / (k : ℝ) + d (k - 1) + 0 ≤ 1 / (k : ℝ) + 1 / (k : ℝ) :=
        hlow.trans hrem_budget
      rw [add_zero] at hbound
      exact le_antisymm (le_of_add_le_add_left hbound) hd_k1_ge
    have hGk_zero : totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ = 0 := by
      have hbound : 1 / (k : ℝ) + 1 / (k : ℝ) + totalEdgeWeight (residualGraph v₁ v₀ v k) w₀ ≤
          1 / (k : ℝ) + 1 / (k : ℝ) + 0 := by
        simpa [hw_v0v1_eq, hd_k1_eq] using hrem_budget
      exact le_antisymm (le_of_add_le_add_left hbound) hGk_nonneg
    have hd_all : ∀ i ∈ Finset.Ico 1 k, d i = 1 / (k : ℝ) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      by_cases hik1 : i = k - 1
      · rwa [hik1]
      · exact hd_each i (Finset.mem_Ico.mpr ⟨hi.1, by omega⟩)
    let CFin := cycleSubgraphOfSeq hk v hvinj hvu
    have hv0v1_in_CFin : s(v₀, v₁) ∈ CFin.edgeSet := by
      rw [mem_edgeSet_cycleSubgraphOfSeq]
      refine ⟨⟨0, by omega⟩, ?_⟩
      rw [fin_add_one_eq_of_lt hk (by omega), seqCycleVert_zero,
        seqCycleVert_of_pos hk v₀ v (by omega) (by omega)]
      simp [hv0]
    have hdown := downward_cycle_weight_induction hk hw₀_prob hw₀_all hw₀_max hpos hv₁₀
      heMax_max hw_v0v1_eq hμ_val hv0 hvinj hvu hgreedy hd_all hlast_eq hlast_edge_eq hGk_zero
    have hw₀_char : ∀ e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet,
        w₀ e = if e ∈ CFin.edgeSet then 1 / (k : ℝ) else 0 := by
      intro e he
      by_cases he0 : e = s(v₀, v₁)
      · subst he0
        simp only [hv0v1_in_CFin, ↓reduceIte, hw_v0v1_eq]
      · have he_G1 : e ∈ (residualGraph v₁ v₀ v 1).edgeSet := by
          induction e using Sym2.ind with | _ a b =>
          rw [residualGraph_one, mem_edgeSet]
          rw [edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet] at he
          refine ⟨he, ?_⟩
          intro hswap
          rcases Sym2.eq_iff.mp hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he0 Sym2.eq_swap
          · exact he0 rfl
        by_cases heC : e ∈ CFin.edgeSet
        · simp only [heC, ↓reduceIte]
          rcases (mem_edgeSet_cycleSubgraphOfSeq hk v hvinj hvu e).mp heC with ⟨r, rfl⟩
          by_cases hr0 : r.val = 0
          · exfalso
            have hr_fin : r = ⟨0, by omega⟩ := Fin.ext hr0
            apply he0
            rw [hr_fin, fin_add_one_eq_of_lt hk (by omega), seqCycleVert_zero,
              seqCycleVert_of_pos hk v₀ v (by omega) (by omega), hv0]
          · have hr1 : 1 ≤ r.val := by omega
            have hrk : r.val ≤ k - 1 := by omega
            have hr_fin : r = ⟨r.val, r.isLt⟩ := Fin.ext rfl
            rw [hr_fin, seqCycleVert_step_eq_seqAt hk v₀ hr1 hrk]
            have hm_le : k - 1 - r.val ≤ k - 2 := by omega
            have hstep_m := (hdown (k - 1 - r.val) hm_le).1
            have hj_eq : k - 1 - (k - 1 - r.val) = r.val := by omega
            rwa [hj_eq] at hstep_m
        · simp only [heC, ↓reduceIte]
          have hG1_zero := (hdown (k - 2) le_rfl).2
          have hk12 : k - 1 - (k - 2) = 1 := by omega
          rw [hk12] at hG1_zero
          exact hG1_zero e he_G1 heC
    let COut := Subgraph.map isoK.symm.toHom CFin
    have hmem_iff : ∀ e : Sym2 V, e ∈ COut.edgeSet ↔ Sym2.map isoK e ∈ CFin.edgeSet := by
      intro e
      rw [Subgraph.edgeSet_map]
      constructor
      · rintro ⟨e', he', heq'⟩
        have hsym := congrArg (Sym2.map isoK) heq'
        have hid : ((isoK : V → Fin n) ∘ isoK.symm.toHom) = id :=
          funext fun x ↦ isoK.apply_symm_apply x
        rw [Sym2.map_map, hid, Sym2.map_id] at hsym
        rwa [← hsym]
      · intro hmem
        exact ⟨Sym2.map isoK e, hmem, by simp [Sym2.map_map]⟩
    have hw_top : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet,
        w e = if e ∈ COut.edgeSet then 1 / (k : ℝ) else 0 := by
      intro e he
      have he_map : Sym2.map isoK e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by
        induction e using Sym2.ind with | _ a b =>
        rw [edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet] at he ⊢
        exact eV.injective.ne he
      have hw_eq_w0 : w e = w₀ (Sym2.map isoK e) := by
        rw [hw₀_edge _ (mem_edgeFinset.mpr he_map)]
        dsimp [wFin, isoK]
        simp [Sym2.map_map]
      rw [hw_eq_w0, hw₀_char _ he_map]
      by_cases hmem : e ∈ COut.edgeSet
      · simp only [(hmem_iff e).mp hmem, hmem, ↓reduceIte]
      · simp only [mt (hmem_iff e).mpr hmem, hmem, ↓reduceIte]
    refine ⟨COut, ?_, ?_, ?_⟩
    · obtain ⟨isoC⟩ := iso_cycleSubgraphOfSeq hk v hvinj hvu
      let embIso : CFin.coe ≃g COut.coe :=
        { toFun := fun x ↦ ⟨isoK.symm x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨isoK y.1, by
            rcases y.2 with ⟨z, hz, hzy⟩
            have : isoK.symm z = y.1 := hzy
            rw [← this]
            simpa using hz⟩
          left_inv := fun x ↦ Subtype.ext (isoK.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (isoK.symm_apply_apply y.1)
          map_rel_iff' := by
            intro a b
            simp only [Subgraph.coe_adj]
            constructor
            · rintro ⟨x, y, hxy, hxa, hyb⟩
              have hxa' : x = a.1 := isoK.symm.injective hxa
              have hyb' : y = b.1 := isoK.symm.injective hyb
              rwa [← hxa', ← hyb']
            · intro hab
              exact ⟨a.1, b.1, hab, rfl, rfl⟩ }
      exact ⟨isoC.trans embIso⟩
    · intro e heC
      have h := hw_top e (COut.edgeSet_subset heC)
      simp only [heC, ↓reduceIte] at h
      exact h
    · intro e heTop heNotC
      have h := hw_top e heTop
      rwa [ite_eq_right heNotC] at h
  · rintro ⟨C, hC, hw_in, hw_out⟩
    rw [weightedCopySum_def]
    have hcardC := subgraph_cycle_card_edgeFinset hk C hC
    have hC_mem : C ∈ (Set.toFinite
        {H' : (⊤ : SimpleGraph V).Subgraph | Nonempty (cycleGraph k ≃g H'.coe)}).toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact hC
    rw [Finset.sum_eq_single C]
    · rw [subgraphEdgeProd_def]
      have hconst : ∏ e ∈ (Set.toFinite C.edgeSet).toFinset, w e =
          ∏ _e ∈ (Set.toFinite C.edgeSet).toFinset, (1 / (k : ℝ)) :=
        Finset.prod_congr rfl fun e he ↦ hw_in e ((Set.Finite.mem_toFinset _).mp he)
      rw [hconst, Finset.prod_const, hcardC, one_div_pow]
    · intro H' hH' hne
      rw [Set.Finite.mem_toFinset] at hH'
      have hcardH' := subgraph_cycle_card_edgeFinset hk H' hH'
      have hnot_sub : ¬(Set.toFinite H'.edgeSet).toFinset ⊆ (Set.toFinite C.edgeSet).toFinset := by
        intro hsub
        have hfin_eq : (Set.toFinite H'.edgeSet).toFinset = (Set.toFinite C.edgeSet).toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        have hedge_eq : H'.edgeSet = C.edgeSet := Set.Finite.toFinset_inj.mp hfin_eq
        apply hne
        ext a b
        · rw [mem_verts_iff_exists_mem_edgeSet_of_iso_cycleGraph hk hH',
            mem_verts_iff_exists_mem_edgeSet_of_iso_cycleGraph hk hC, hedge_eq]
        · rw [← H'.mem_edgeSet, ← C.mem_edgeSet, hedge_eq]
      obtain ⟨e₀, he₀H', he₀C⟩ := Finset.not_subset.mp hnot_sub
      rw [subgraphEdgeProd_def]
      refine Finset.prod_eq_zero he₀H' ?_
      have he₀H'_set : e₀ ∈ H'.edgeSet := (Set.Finite.mem_toFinset _).mp he₀H'
      have he₀C_set : e₀ ∉ C.edgeSet := fun h ↦ he₀C ((Set.Finite.mem_toFinset _).mpr h)
      exact hw_out e₀ (H'.edgeSet_subset he₀H'_set) he₀C_set
    · intro hnot
      exact absurd hC_mem hnot

end EqualityCharacterization

end Papers.arxiv_2205_15810
