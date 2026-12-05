module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_01411.SelbergIntegralWeights

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Variable Off-Diagonal Bound for Selberg's Twisted Second Moment

This module bounds the far and near off-diagonal two-variable sums arising from the smoothed
approximate functional equation in Lemma 3 of `arXiv:2212.01411`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

private lemma far_offdiag_two_var_le
    {α δ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hT : 200 ≤ T) (M N : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / (2 * T / (2 * π))) ^ (-3 : ℝ)) ≤
      (16 / δ ^ 2) * T ^ (1 - α + 2 * δ) := by
  set X₂ : ℝ := 2 * T / (2 * π)
  have hX₂_pos : 0 < X₂ := by dsimp only [X₂]; positivity
  have hX₂_ge : 1 ≤ X₂ := by
    dsimp only [X₂]; rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]
  have hX₂_le : X₂ ≤ T := by
    dsimp only [X₂]; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  set K₀ := ⌊X₂⌋₊
  have hK₀1 : 1 ≤ K₀ := Nat.le_floor (by exact_mod_cast hX₂_ge)
  have hK₀_le : (K₀ : ℝ) ≤ X₂ := Nat.floor_le hX₂_pos.le
  set f : ℕ → ℕ → ℝ := fun m n ↦
    ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ)
  have hm_le : ∀ m ∈ Finset.Icc 1 M, m ≤ K₀ →
      ∑ n ∈ Finset.Icc 1 N, f m n ≤ (4 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) := by
    intro m hm hmK
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    set S_m : ℝ := X₂ / (m : ℝ)
    have hS_m1 : 1 ≤ S_m := (one_le_div hm_pos).mpr ((Nat.cast_le.mpr hmK).trans hK₀_le)
    have hS_m_pos : 0 < S_m := by linarith
    set K_m := ⌊S_m⌋₊
    have hK_m1 : 1 ≤ K_m := Nat.le_floor (by exact_mod_cast hS_m1)
    have hK_m_le : (K_m : ℝ) ≤ S_m := Nat.floor_le hS_m_pos.le
    set Ia := (Finset.Icc 1 N).filter fun n : ℕ ↦ n ≤ K_m
    set Ib := (Finset.Icc 1 N).filter fun n : ℕ ↦ K_m < n
    have hsplit : ∑ n ∈ Finset.Icc 1 N, f m n = (∑ n ∈ Ia, f m n) + (∑ n ∈ Ib, f m n) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
      congr 1; ext n; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ if hn : n ≤ K_m then Or.inl ⟨h, hn⟩ else Or.inr ⟨h, by omega⟩,
        fun h ↦ by rcases h with h | h <;> exact h.1⟩
    have ha : ∑ n ∈ Ia, f m n ≤ (2 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) := by
      have hsub : Ia ⊆ Finset.Icc 1 K_m := fun n hn ↦ by
        simp only [Ia, Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_Icc.mpr ⟨hn.1.1, hn.2⟩
      have hpt : ∀ n ∈ Ia, f m n ≤ X₂ ^ (1 - α) * (1 / (m : ℝ)) * (1 / (n : ℝ)) := fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hnS : (n : ℝ) ≤ S_m := (Nat.cast_le.mpr (Finset.mem_filter.mp hn).2).trans hK_m_le
        have hdec : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [div_pos (by positivity : (0 : ℝ) < (m * n : ℕ)) hX₂_pos]) (by norm_num)
        have hpow : ((m * n : ℕ) : ℝ) ^ (-α) = (m : ℝ) ^ (-α) * (n : ℝ) ^ (-α) := by
          push_cast; exact Real.mul_rpow hm_pos.le hn_pos.le
        have hnp : (n : ℝ) ^ (-α) ≤ S_m ^ (1 - α) * (1 / (n : ℝ)) := by
          rw [show (n : ℝ) ^ (-α) = (n : ℝ) ^ (1 - α) * (1 / (n : ℝ)) by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn_pos.le hnS (by linarith))
            (by positivity)
        have hmS : (m : ℝ) ^ (-α) * S_m ^ (1 - α) = X₂ ^ (1 - α) * (1 / (m : ℝ)) := by
          dsimp only [S_m]
          rw [Real.div_rpow hX₂_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le,
            ← mul_assoc, mul_comm ((m : ℝ) ^ (-α)), mul_assoc, ← Real.rpow_add hm_pos,
            show -α + -(1 - α) = -1 by ring, Real.rpow_neg_one, one_div]
        calc f m n ≤ ((m * n : ℕ) : ℝ) ^ (-α) * 1 := mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = (m : ℝ) ^ (-α) * (n : ℝ) ^ (-α) := by rw [hpow, mul_one]
          _ ≤ (m : ℝ) ^ (-α) * (S_m ^ (1 - α) * (1 / (n : ℝ))) := by gcongr
          _ = X₂ ^ (1 - α) * (1 / (m : ℝ)) * (1 / (n : ℝ)) := by rw [← mul_assoc, hmS]
      calc ∑ n ∈ Ia, f m n ≤ ∑ n ∈ Ia, X₂ ^ (1 - α) * (1 / (m : ℝ)) * (1 / (n : ℝ)) :=
            Finset.sum_le_sum hpt
        _ ≤ ∑ n ∈ Finset.Icc 1 K_m, X₂ ^ (1 - α) * (1 / (m : ℝ)) * (1 / (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = X₂ ^ (1 - α) * (1 / (m : ℝ)) * ∑ n ∈ Finset.Icc 1 K_m, (1 : ℝ) / (n : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ X₂ ^ (1 - α) * (1 / (m : ℝ)) * (1 + Real.log X₂) := by
            gcongr
            exact (sum_Icc_one_div_le_log (K := K_m)).trans (add_le_add_right
              (Real.log_le_log (by positivity) (max_le hX₂_ge (hK_m_le.trans
                (div_le_self hX₂_pos.le (Nat.one_le_cast.mpr hm1))))) 1)
        _ ≤ X₂ ^ (1 - α) * (1 / (m : ℝ)) * ((2 / δ) * X₂ ^ δ) := by
            gcongr; exact one_add_log_le_div_rpow' hX₂_ge hδ0 (by linarith)
        _ = (2 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) := by
            rw [show X₂ ^ (1 - α) * (1 / (m : ℝ)) * (2 / δ * X₂ ^ δ) =
              (2 / δ) * (X₂ ^ (1 - α) * X₂ ^ δ) * (1 / (m : ℝ)) by ring, ← Real.rpow_add hX₂_pos]
    have hb : ∑ n ∈ Ib, f m n ≤ (2 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) := by
      have hsub : Ib ⊆ Finset.Ico (K_m + 1) (N + 1) := fun n hn ↦ by
        simp only [Ib, Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hpt : ∀ n ∈ Ib, f m n ≤ X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * S_m ^ (-α) *
          (n : ℝ) ^ (-2 : ℝ) := fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hnK : K_m < n := (Finset.mem_filter.mp hn).2
        have hnS : S_m ≤ (n : ℝ) := (Nat.lt_floor_add_one S_m).le.trans (by exact_mod_cast hnK)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hdec : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) ≤
            X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
          have h1 : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) ≤
              (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le
              (by linarith [div_pos (by positivity : (0 : ℝ) < (m * n : ℕ)) hX₂_pos])
              (by norm_num)
          have h2 : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-2 : ℝ) ≤
              (((m * n : ℕ) : ℝ) / X₂) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          refine (h1.trans h2).trans_eq ?_
          push_cast; rw [Real.div_rpow (by positivity) hX₂_pos.le, Real.rpow_neg hX₂_pos.le,
            Real.mul_rpow hm_pos.le hn_pos.le, div_eq_mul_inv, inv_inv]; ring
        have hmn_p : ((m * n : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) * S_m ^ (-α) := by
          push_cast; rw [Real.mul_rpow hm_pos.le hn_pos.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hS_m_pos hnS (neg_nonpos.mpr hα0)) (by positivity)
        have hm_pow : (m : ℝ) ^ (-α) * (m : ℝ) ^ (-2 : ℝ) = (m : ℝ) ^ (-2 - α) := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        calc f m n ≤ ((m : ℝ) ^ (-α) * S_m ^ (-α)) * (X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) *
              (n : ℝ) ^ (-2 : ℝ)) := mul_le_mul hmn_p hdec (by positivity) (by positivity)
          _ = X₂ ^ (2 : ℝ) * ((m : ℝ) ^ (-α) * (m : ℝ) ^ (-2 : ℝ)) * S_m ^ (-α) *
                (n : ℝ) ^ (-2 : ℝ) := by ring
          _ = _ := by rw [hm_pow]
      by_cases hKN : K_m + 1 ≤ N + 1
      · calc ∑ n ∈ Ib, f m n ≤ ∑ n ∈ Ib, X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * S_m ^ (-α) *
              (n : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hpt
          _ ≤ ∑ n ∈ Finset.Ico (K_m + 1) (N + 1),
                X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * S_m ^ (-α) * (n : ℝ) ^ (-2 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
          _ = X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * S_m ^ (-α) *
                ∑ n ∈ Finset.Ico (K_m + 1) (N + 1), (n : ℝ) ^ (-2 : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * S_m ^ (-α) * (1 / (K_m : ℝ)) := by
              gcongr; exact sum_Ico_rpow_neg_two_le hK_m1 hKN
          _ ≤ X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * S_m ^ (-α) * (2 / S_m) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hS_lt := Nat.lt_floor_add_one S_m
              have hKm_pos : (0 : ℝ) < K_m := Nat.cast_pos.mpr hK_m1
              have hKm1 : (1 : ℝ) ≤ K_m := Nat.one_le_cast.mpr hK_m1
              rw [div_le_div_iff₀ hKm_pos hS_m_pos]; dsimp only [K_m] at hS_lt ⊢; linarith
          _ = 2 * X₂ ^ (1 - α) * (1 / (m : ℝ)) := by
              dsimp only [S_m]
              rw [Real.div_rpow hX₂_pos.le hm_pos.le, Real.rpow_neg hX₂_pos.le,
                Real.rpow_neg hm_pos.le, div_eq_mul_inv, inv_inv, div_div_eq_mul_div]
              have hX2eq : X₂ ^ (2 : ℝ) * X₂ ^ (-α) * X₂⁻¹ = X₂ ^ (1 - α) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hX₂_pos, ← Real.rpow_add hX₂_pos]
                congr 1; ring
              have hm_eq : (m : ℝ) ^ (-2 - α) * (m : ℝ) ^ α * (m : ℝ) = (1 / (m : ℝ)) := by
                rw [← Real.rpow_add hm_pos, show (-2 - α) + α = -2 by ring]
                nth_rw 2 [← Real.rpow_one (m : ℝ)]
                rw [← Real.rpow_add hm_pos, show (-2 : ℝ) + 1 = -1 by norm_num,
                  Real.rpow_neg_one, one_div]
              calc X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 - α) * ((X₂ ^ α)⁻¹ * (m : ℝ) ^ α) *
                    (2 * (m : ℝ) / X₂)
                  = 2 * (X₂ ^ (2 : ℝ) * X₂ ^ (-α) * X₂⁻¹) *
                      ((m : ℝ) ^ (-2 - α) * (m : ℝ) ^ α * (m : ℝ)) := by
                    rw [← Real.rpow_neg hX₂_pos.le]; ring
                _ = 2 * X₂ ^ (1 - α) * (1 / (m : ℝ)) := by rw [hX2eq, hm_eq]
          _ ≤ (2 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) := by
              have h2d : (2 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
              have hXp : X₂ ^ (1 - α) ≤ X₂ ^ (1 - α + δ) :=
                Real.rpow_le_rpow_of_exponent_le hX₂_ge (by linarith)
              gcongr
      · have hIb0 : Ib = ∅ := by
          ext n; simp only [Ib, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          omega
        rw [hIb0, Finset.sum_empty]; positivity
    rw [hsplit]
    have h4eq : (4 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) =
        (2 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) +
          (2 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) := by ring
    linarith
  have hm_gt : ∀ m ∈ Finset.Icc 1 M, K₀ < m →
      ∑ n ∈ Finset.Icc 1 N, f m n ≤ 2 * X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) := by
    intro m hm hmK
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hXm : X₂ ≤ (m : ℝ) := (Nat.lt_floor_add_one X₂).le.trans (by exact_mod_cast hmK)
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        f m n ≤ X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hdec : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) ≤
          X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
        have h1 : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) ≤
            (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (by linarith [div_pos (by positivity : (0 : ℝ) < (m * n : ℕ)) hX₂_pos]) (by norm_num)
        have h2 : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-2 : ℝ) ≤
            (((m * n : ℕ) : ℝ) / X₂) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
        refine (h1.trans h2).trans_eq ?_
        push_cast; rw [Real.div_rpow (by positivity) hX₂_pos.le, Real.rpow_neg hX₂_pos.le,
          Real.mul_rpow hm_pos.le hn_pos.le, div_eq_mul_inv, inv_inv]; ring
      have hmn_p : ((m * n : ℕ) : ℝ) ^ (-α) ≤ X₂ ^ (-α) := by
        push_cast
        have hle : (m : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
          le_mul_of_one_le_right hm_pos.le (Nat.one_le_cast.mpr hn1)
        exact Real.rpow_le_rpow_of_nonpos hX₂_pos (hXm.trans hle) (neg_nonpos.mpr hα0)
      calc f m n ≤ X₂ ^ (-α) * (X₂ ^ (2 : ℝ) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) :=
            mul_le_mul hmn_p hdec (by positivity) (by positivity)
        _ = (X₂ ^ (-α) * X₂ ^ (2 : ℝ)) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by ring
        _ = X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := by
            rw [← Real.rpow_add hX₂_pos, show -α + 2 = 2 - α by ring]
    have hsum_n : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 : ℝ) ≤ 2 := by
      by_cases hN0 : N = 0
      · subst hN0; simp
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
        have hI : Finset.Icc 1 N = insert 1 (Finset.Ico 2 (N + 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hI, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
        have htail : ∑ n ∈ Finset.Ico 2 (N + 1), (n : ℝ) ^ (-2 : ℝ) ≤ 1 :=
          (sum_Ico_rpow_neg_two_le (K := 1) (N := N + 1) le_rfl (by omega)).trans_eq (by norm_num)
        linarith
    calc ∑ n ∈ Finset.Icc 1 N, f m n ≤ ∑ n ∈ Finset.Icc 1 N,
          X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hpt
      _ = X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) * 2 := by gcongr
      _ = 2 * X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) := by ring
  set Ma := (Finset.Icc 1 M).filter fun m : ℕ ↦ m ≤ K₀
  set Mb := (Finset.Icc 1 M).filter fun m : ℕ ↦ K₀ < m
  have hsplit_m : (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, f m n) =
      (∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, f m n) + (∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, f m n) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hm : m ≤ K₀ then Or.inl ⟨h, hm⟩ else Or.inr ⟨h, by omega⟩,
      fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have ha_m : (∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, f m n) ≤ (8 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) := by
    have hsub : Ma ⊆ Finset.Icc 1 K₀ := fun m hm ↦ by
      simp only [Ma, Finset.mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_Icc.mpr ⟨hm.1.1, hm.2⟩
    calc ∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, f m n
        ≤ ∑ m ∈ Ma, (4 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦
            hm_le m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
      _ ≤ ∑ m ∈ Finset.Icc 1 K₀, (4 / δ) * X₂ ^ (1 - α + δ) * (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (4 / δ) * X₂ ^ (1 - α + δ) * ∑ m ∈ Finset.Icc 1 K₀, (1 : ℝ) / (m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 / δ) * X₂ ^ (1 - α + δ) * (1 + Real.log X₂) := by
          gcongr
          exact (sum_Icc_one_div_le_log (K := K₀)).trans
            (add_le_add_right (Real.log_le_log (by positivity) (max_le hX₂_ge hK₀_le)) 1)
      _ ≤ (4 / δ) * X₂ ^ (1 - α + δ) * ((2 / δ) * X₂ ^ δ) := by
          gcongr; exact one_add_log_le_div_rpow' hX₂_ge hδ0 (by linarith)
      _ = (8 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) := by
          rw [show (4 / δ) * X₂ ^ (1 - α + δ) * ((2 / δ) * X₂ ^ δ) =
            (8 / δ ^ 2) * (X₂ ^ (1 - α + δ) * X₂ ^ δ) by ring, ← Real.rpow_add hX₂_pos,
            show 1 - α + δ + δ = 1 - α + 2 * δ by ring]
  have hb_m : (∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, f m n) ≤ (8 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) := by
    have hsub : Mb ⊆ Finset.Ico (K₀ + 1) (M + 1) := fun m hm ↦ by
      simp only [Mb, Finset.mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    by_cases hKM : K₀ + 1 ≤ M + 1
    · calc ∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, f m n
          ≤ ∑ m ∈ Mb, 2 * X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) :=
            Finset.sum_le_sum fun m hm ↦
              hm_gt m (Finset.mem_filter.mp hm).1 (Finset.mem_filter.mp hm).2
        _ ≤ ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1), 2 * X₂ ^ (2 - α) * (m : ℝ) ^ (-2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = 2 * X₂ ^ (2 - α) * ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1), (m : ℝ) ^ (-2 : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * X₂ ^ (2 - α) * (1 / (K₀ : ℝ)) := by gcongr; exact sum_Ico_rpow_neg_two_le hK₀1 hKM
        _ ≤ 2 * X₂ ^ (2 - α) * (2 / X₂) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hX_lt := Nat.lt_floor_add_one X₂
            have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀1
            have hK₀_one : (1 : ℝ) ≤ K₀ := Nat.one_le_cast.mpr hK₀1
            rw [div_le_div_iff₀ hK₀_pos hX₂_pos]; dsimp only [K₀] at hX_lt ⊢; linarith
        _ = 4 * X₂ ^ (1 - α) := by
            rw [show 2 * X₂ ^ (2 - α) * (2 / X₂) = 4 * (X₂ ^ (2 - α) * X₂ ^ (-1 : ℝ)) by
                rw [Real.rpow_neg_one]; ring,
              ← Real.rpow_add hX₂_pos, show 2 - α + -1 = 1 - α by ring]
        _ ≤ (8 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) := by
            have h1 : (4 : ℝ) ≤ 8 / δ ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hδ0)]; nlinarith [sq_nonneg δ]
            have h2 : X₂ ^ (1 - α) ≤ X₂ ^ (1 - α + 2 * δ) :=
              Real.rpow_le_rpow_of_exponent_le hX₂_ge (by linarith)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · have hMb0 : Mb = ∅ := by
        ext m; simp only [Mb, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hMb0, Finset.sum_empty]; positivity
  rw [hsplit_m]
  have hX_T : X₂ ^ (1 - α + 2 * δ) ≤ T ^ (1 - α + 2 * δ) :=
    Real.rpow_le_rpow hX₂_pos.le hX₂_le (by linarith)
  calc (∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, f m n) + (∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, f m n)
      ≤ (8 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) + (8 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) :=
        add_le_add ha_m hb_m
    _ = (16 / δ ^ 2) * X₂ ^ (1 - α + 2 * δ) := by ring
    _ ≤ (16 / δ ^ 2) * T ^ (1 - α + 2 * δ) := by gcongr

private lemma near_offdiag_inner_le {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {α δ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hT : 200 ≤ T) (hvT : (v : ℝ) ≤ T) (N m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc 1 N,
        if u * n = v * m ∨
            max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
              |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
        then (0 : ℝ)
        else ((m * n : ℕ) : ℝ) ^ (-α) *
          (1 + ((m * n : ℕ) : ℝ) / (2 * T / (2 * π))) ^ (-3 : ℝ) *
          max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
          |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) ≤
      (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
        (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * (2 * T / (2 * π)))) ^ (-3 : ℝ) *
        (T ^ δ + (m : ℝ) ^ δ) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hT_pos : 0 < T := by linarith
  set X₂ : ℝ := 2 * T / (2 * π)
  have hX₂_pos : 0 < X₂ := by dsimp only [X₂]; positivity
  set near : ℕ → ℕ → ℝ := fun m n ↦
    if u * n = v * m ∨
        max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
          |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
    then 0
    else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
      max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
      |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
  change ∑ n ∈ Finset.Icc 1 N, near m n ≤ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set J := (Finset.Icc 1 N).filter fun n : ℕ ↦
    ¬(u * n = v * m ∨ max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
      |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|)
  have hsum_J : ∑ n ∈ Finset.Icc 1 N, near m n = ∑ n ∈ J, near m n := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [near]; split_ifs <;> rfl
  have hJ_prop : ∀ n ∈ J, 1 ≤ n ∧ u * n ≠ v * m ∧
      (v : ℝ) * (m : ℝ) / 2 < (u : ℝ) * (n : ℝ) ∧
      (u : ℝ) * (n : ℝ) < 2 * (v : ℝ) * (m : ℝ) := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hc⟩
    push Not at hc
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hlt := hc.2
    refine ⟨hn1, hc.1, ?_, ?_⟩
    · by_contra hle; push Not at hle
      by_cases hle2 : (u : ℝ) * n ≤ (v : ℝ) * m
      · have h1 : |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| = (v : ℝ) * m - u * n := by
          push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have h2 : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) = (v : ℝ) * m := by
          push_cast; exact max_eq_right hle2
        rw [h1, h2] at hlt; linarith
      · push Not at hle2
        have hmax : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) = (u : ℝ) * n := by
          push_cast; exact max_eq_left hle2.le
        have habs : |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| = (u : ℝ) * n - (v : ℝ) * m := by
          push_cast; rw [abs_of_pos (by linarith)]
        rw [hmax, habs] at hlt; linarith
    · by_contra hle; push Not at hle
      by_cases hle2 : (v : ℝ) * m ≤ (u : ℝ) * n
      · have h1 : |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| = (u : ℝ) * n - (v : ℝ) * m := by
          push_cast; rw [abs_of_nonneg (by linarith)]
        have h2 : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) = (u : ℝ) * n := by
          push_cast; exact max_eq_left hle2
        rw [h1, h2] at hlt; linarith
      · push Not at hle2
        have hmax : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) = (v : ℝ) * m := by
          push_cast; exact max_eq_right hle2.le
        have habs : |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| = (v : ℝ) * m - (u : ℝ) * n := by
          push_cast; rw [abs_sub_comm, abs_of_pos (by linarith)]
        rw [hmax, habs] at hlt; linarith
  have hpt : ∀ n ∈ J, near m n ≤
      4 * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
        (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
        (1 / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := fun n hn ↦ by
    obtain ⟨hn1, hne, hlo, hhi⟩ := hJ_prop n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    dsimp only [near]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
      rcases h with h1 | h2
      · exact absurd h1 hne
      · exact absurd h2 (not_le_of_gt (by
          by_cases hle : (u : ℝ) * n ≤ (v : ℝ) * m
          · have hmax : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) = (v : ℝ) * m := by
              push_cast; exact max_eq_right hle
            have habs : |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| = (v : ℝ) * m - u * n := by
              push_cast; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            rw [hmax, habs]; linarith
          · have hmax : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) = (u : ℝ) * n := by
              push_cast; exact max_eq_left (by linarith)
            have habs : |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| = u * n - (v : ℝ) * m := by
              push_cast; rw [abs_of_nonneg (by linarith)]
            rw [hmax, habs]; linarith)))]
    have hn_ge : (v : ℝ) * m / (2 * u) ≤ n := by rw [div_le_iff₀ (by positivity)]; linarith
    have hmn_ge : (v : ℝ) * (m : ℝ) ^ 2 / (2 * u) ≤ ((m * n : ℕ) : ℝ) := by
      push_cast
      calc (v : ℝ) * (m : ℝ) ^ 2 / (2 * u) = (m : ℝ) * ((v : ℝ) * m / (2 * u)) := by ring
        _ ≤ (m : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge hm_pos.le
    have hmn_pos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by push_cast; positivity
    have hpow1 : ((m * n : ℕ) : ℝ) ^ (-α) ≤
        2 * (v : ℝ) ^ (-α) * (u : ℝ) ^ α * (m : ℝ) ^ (-2 * α) := by
      have h1 : ((m * n : ℕ) : ℝ) ^ (-α) ≤ ((v : ℝ) * (m : ℝ) ^ 2 / (2 * u)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hmn_ge (neg_nonpos.mpr hα0)
      refine h1.trans ?_
      have hrew : ((v : ℝ) * (m : ℝ) ^ 2 / (2 * u)) ^ (-α) =
          (2 : ℝ) ^ α * (v : ℝ) ^ (-α) * (u : ℝ) ^ α * (m : ℝ) ^ (-2 * α) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hv_pos.le (sq_nonneg _), Real.mul_rpow zero_le_two hu_pos.le,
          Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity), div_eq_mul_inv, mul_inv, inv_inv,
          ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]
        rw [← Real.rpow_neg hv_pos.le, ← Real.rpow_neg hm_pos.le]
        have hu_inv : ((u : ℝ) ^ (-α))⁻¹ = (u : ℝ) ^ α := by
          rw [Real.rpow_neg hu_pos.le, inv_inv]
        rw [hu_inv]
        push_cast; rw [show -(2 * α) = -2 * α by ring]; ring
      rw [hrew]
      have h2a : (2 : ℝ) ^ α ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2)
      gcongr
    have hdec : (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) ≤
        (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      have hdiv : (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂) ≤ ((m * n : ℕ) : ℝ) / X₂ := by
        rw [show (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂) =
          ((v : ℝ) * (m : ℝ) ^ 2 / (2 * u)) / X₂ by ring]
        exact div_le_div_of_nonneg_right hmn_ge hX₂_pos.le
      linarith
    have hmax_le : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) ≤ 2 * (v : ℝ) * m := by
      push_cast; exact max_le hhi.le (by linarith)
    have hpow_m : (m : ℝ) ^ (-2 * α) * (m : ℝ) = (m : ℝ) ^ (1 - 2 * α) := by
      rw [← Real.rpow_add_one hm_pos.ne', show -2 * α + 1 = 1 - 2 * α by ring]
    have hpow_v : (v : ℝ) ^ (-α) * (v : ℝ) = (v : ℝ) ^ (1 - α) := by
      rw [← Real.rpow_add_one hv_pos.ne', show -α + 1 = 1 - α by ring]
    have hden_pos : 0 < |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    calc ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
          max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
          |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
        ≤ (2 * (v : ℝ) ^ (-α) * (u : ℝ) ^ α * (m : ℝ) ^ (-2 * α)) *
            (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
            (2 * (v : ℝ) * m) * (1 / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := by
          rw [div_eq_mul_inv, ← one_div]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hpow1 hdec (by positivity) (by positivity))
              hmax_le (by positivity) (by positivity)) (by positivity)
      _ = 4 * ((v : ℝ) ^ (-α) * (v : ℝ)) * (u : ℝ) ^ α * ((m : ℝ) ^ (-2 * α) * (m : ℝ)) *
            (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
            (1 / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := by ring
      _ = 4 * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
            (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
            (1 / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := by rw [hpow_v, hpow_m]
  set J₁ := J.filter fun n : ℕ ↦ u * n < v * m
  set J₂ := J.filter fun n : ℕ ↦ v * m < u * n
  have hJ_split : ∑ n ∈ J, (1 : ℝ) / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| =
      (∑ n ∈ J₁, (1 : ℝ) / ((v * m - u * n : ℕ) : ℝ)) +
        (∑ n ∈ J₂, (1 : ℝ) / ((u * n - v * m : ℕ) : ℝ)) := by
    have hdisj : Disjoint J₁ J₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : J = J₁ ∪ J₂ := by
      ext n; simp only [J₁, J₂, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hn ↦ if hlt : u * n < v * m then Or.inl ⟨hn, hlt⟩ else Or.inr ⟨hn, by
          have := (hJ_prop n hn).2.1; omega⟩,
        fun h ↦ by rcases h with h | h <;> exact h.1⟩
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : u * n < v * m := (Finset.mem_filter.mp hn).2
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt)), ← Nat.cast_sub hlt.le]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hlt : v * m < u * n := (Finset.mem_filter.mp hn).2
      rw [abs_of_pos (sub_pos.mpr (by exact_mod_cast hlt)), ← Nat.cast_sub hlt.le]
  have hJ₁_sum : ∑ n ∈ J₁, (1 : ℝ) / ((v * m - u * n : ℕ) : ℝ) ≤
      1 + Real.log ((v : ℝ) * m) := by
    have hinj : Set.InjOn (fun n : ℕ ↦ v * m - u * n) (J₁ : Set ℕ) :=
      fun n₁ h1 n₂ h2 heq ↦ by
        have hlt1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        have heq' : u * n₁ = u * n₂ := by dsimp at heq; omega
        exact Nat.eq_of_mul_eq_mul_left hu heq'
    have himg : J₁.image (fun n : ℕ ↦ v * m - u * n) ⊆ Finset.Icc 1 (v * m) := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
      have hlt := (Finset.mem_filter.mp hn).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ n ∈ J₁, (1 : ℝ) / ((v * m - u * n : ℕ) : ℝ)
        = ∑ j ∈ J₁.image (fun n : ℕ ↦ v * m - u * n), (1 : ℝ) / (j : ℝ) :=
          (Finset.sum_image (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) hinj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 (v * m), (1 : ℝ) / (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
      _ ≤ 1 + Real.log (max 1 ((v * m : ℕ) : ℝ)) := sum_Icc_one_div_le_log
      _ = 1 + Real.log ((v : ℝ) * m) := by
          push_cast; rw [max_eq_right (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hv)
            (Nat.one_le_cast.mpr hm))]
  have hJ₂_sum : ∑ n ∈ J₂, (1 : ℝ) / ((u * n - v * m : ℕ) : ℝ) ≤
      1 + Real.log ((v : ℝ) * m) := by
    have hinj : Set.InjOn (fun n : ℕ ↦ u * n - v * m) (J₂ : Set ℕ) :=
      fun n₁ h1 n₂ h2 heq ↦ by
        have hlt1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hlt2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        have heq' : u * n₁ = u * n₂ := by dsimp at heq; omega
        exact Nat.eq_of_mul_eq_mul_left hu heq'
    have himg : J₂.image (fun n : ℕ ↦ u * n - v * m) ⊆ Finset.Icc 1 (v * m) := fun j hj ↦ by
      rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
      have hJ := hJ_prop n (Finset.mem_filter.mp hn).1
      have hlt := (Finset.mem_filter.mp hn).2
      have hle2 : (u : ℝ) * n < 2 * (v : ℝ) * m := hJ.2.2.2
      have hle2_nat : u * n < 2 * (v * m) := by
        have : ((u * n : ℕ) : ℝ) < ((2 * (v * m) : ℕ) : ℝ) := by push_cast; linarith
        exact Nat.cast_lt.mp this
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ n ∈ J₂, (1 : ℝ) / ((u * n - v * m : ℕ) : ℝ)
        = ∑ j ∈ J₂.image (fun n : ℕ ↦ u * n - v * m), (1 : ℝ) / (j : ℝ) :=
          (Finset.sum_image (f := fun j : ℕ ↦ (1 : ℝ) / (j : ℝ)) hinj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 (v * m), (1 : ℝ) / (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ by positivity
      _ ≤ 1 + Real.log (max 1 ((v * m : ℕ) : ℝ)) := sum_Icc_one_div_le_log
      _ = 1 + Real.log ((v : ℝ) * m) := by
          push_cast; rw [max_eq_right (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hv)
            (Nat.one_le_cast.mpr hm))]
  have hlog_vm : 1 + Real.log ((v : ℝ) * m) ≤ (2 / δ) * (T ^ δ + (m : ℝ) ^ δ) := by
    have h1 : 1 + Real.log ((v : ℝ) * m) = (1 + Real.log v) + Real.log m := by
      rw [Real.log_mul hv_pos.ne' hm_pos.ne']; ring
    have hv_bd : 1 + Real.log (v : ℝ) ≤ (2 / δ) * T ^ δ :=
      (one_add_log_le_div_rpow' (Nat.one_le_cast.mpr hv) hδ0 (by linarith)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv_pos.le hvT hδ0.le) (by positivity))
    have hm_bd : Real.log (m : ℝ) ≤ (2 / δ) * (m : ℝ) ^ δ := by
      have h := one_add_log_le_div_rpow' (Nat.one_le_cast.mpr hm) hδ0 (by linarith)
      linarith
    rw [h1, mul_add]; exact add_le_add hv_bd hm_bd
  have hJ_sum : ∑ n ∈ J, (1 : ℝ) / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| ≤
      (4 / δ) * (T ^ δ + (m : ℝ) ^ δ) := by
    have h4eq : (4 / δ) * (T ^ δ + (m : ℝ) ^ δ) =
        (2 / δ) * (T ^ δ + (m : ℝ) ^ δ) + (2 / δ) * (T ^ δ + (m : ℝ) ^ δ) := by ring
    rw [hJ_split, h4eq]; exact add_le_add (hJ₁_sum.trans hlog_vm) (hJ₂_sum.trans hlog_vm)
  calc ∑ n ∈ Finset.Icc 1 N, near m n = ∑ n ∈ J, near m n := hsum_J
    _ ≤ ∑ n ∈ J, 4 * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
          (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
          (1 / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := Finset.sum_le_sum hpt
    _ = 4 * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
          (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
          ∑ n ∈ J, (1 : ℝ) / |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
          (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
          ((4 / δ) * (T ^ δ + (m : ℝ) ^ δ)) := by gcongr
    _ = _ := by ring

private lemma near_offdiag_two_var_le {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u ≤ v)
    {α δ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hT : 200 ≤ T) (hvT : (v : ℝ) ≤ T) (M N : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        if u * n = v * m ∨
            max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
              |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
        then (0 : ℝ)
        else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / (2 * T / (2 * π))) ^ (-3 : ℝ) *
          max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
          |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) ≤
      (800 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have hT_pos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  set X₂ : ℝ := 2 * T / (2 * π)
  have hX₂_pos : 0 < X₂ := by dsimp only [X₂]; positivity
  have hX₂_ge : 1 ≤ X₂ := by
    dsimp only [X₂]; rw [one_le_div (by positivity)]; linarith [Real.pi_lt_four]
  have hX₂_le : X₂ ≤ T := by
    dsimp only [X₂]; rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  set near : ℕ → ℕ → ℝ := fun m n ↦
    if u * n = v * m ∨
        max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
          |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
    then 0
    else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
      max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
      |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
  have hinner : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Icc 1 N, near m n ≤
        (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
          (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) *
          (T ^ δ + (m : ℝ) ^ δ) :=
    fun m hm ↦ near_offdiag_inner_le hu hv hα0 hα1 hδ0 hδ4 hT hvT N m hm
  set S₀ : ℝ := 2 * (u : ℝ) * X₂ / (v : ℝ)
  have hS₀_pos : 0 < S₀ := by dsimp only [S₀]; positivity
  have hS₀_le : S₀ ≤ 2 * T := by
    dsimp only [S₀]
    rw [div_le_iff₀ hv_pos]
    nlinarith [show (u : ℝ) ≤ (v : ℝ) from by exact_mod_cast huv]
  set M₀ : ℝ := Real.sqrt S₀
  have hM₀_sq : M₀ ^ 2 = S₀ := Real.sq_sqrt hS₀_pos.le
  have hM₀_le : M₀ ≤ 2 * T := by
    have h1 : M₀ ^ 2 ≤ (2 * T) ^ 2 := by rw [hM₀_sq]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1
  set K₀ := ⌊M₀⌋₊
  set Ma := (Finset.Icc 1 M).filter fun m : ℕ ↦ m ≤ K₀
  set Mb := (Finset.Icc 1 M).filter fun m : ℕ ↦ K₀ < m
  have hsplit_m : (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, near m n) =
      (∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, near m n) +
        (∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ if hm : m ≤ K₀ then Or.inl ⟨h, hm⟩ else Or.inr ⟨h, by omega⟩,
      fun h ↦ by rcases h with h | h <;> exact h.1⟩
  have ha_m : (∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, near m n) ≤
      (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
    by_cases hM₀1 : M₀ < 1
    · have hK₀0 : K₀ = 0 := Nat.floor_eq_zero.mpr hM₀1
      have hMa0 : Ma = ∅ := by
        ext m; simp only [Ma, hK₀0, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
          iff_false]; omega
      rw [hMa0, Finset.sum_empty]; positivity
    · push Not at hM₀1
      have hK₀1 : 1 ≤ K₀ := Nat.le_floor (by exact_mod_cast hM₀1)
      have hK₀_le : (K₀ : ℝ) ≤ M₀ := Nat.floor_le (Real.sqrt_nonneg S₀)
      have hMa_sub : Ma ⊆ Finset.Icc 1 K₀ := fun m hm ↦ by
        simp only [Ma, Finset.mem_filter, Finset.mem_Icc] at hm
        exact Finset.mem_Icc.mpr ⟨hm.1.1, hm.2⟩
      have hpt_a : ∀ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, near m n ≤
          (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * (1 / (m : ℝ)) := fun m hm ↦ by
        have hmI : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm).1
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hmK : m ≤ K₀ := (Finset.mem_filter.mp hm).2
        have hmM₀ : (m : ℝ) ≤ M₀ := (Nat.cast_le.mpr hmK).trans hK₀_le
        have hdec : (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) ≤ 1 := by
          refine Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num)
          linarith [div_pos (by positivity : 0 < (v : ℝ) * (m : ℝ) ^ 2)
            (by positivity : 0 < 2 * (u : ℝ) * X₂)]
        have hTm : T ^ δ + (m : ℝ) ^ δ ≤ 4 * T ^ δ := by
          have hmT : (m : ℝ) ≤ 2 * T := hmM₀.trans hM₀_le
          have h1 : (m : ℝ) ^ δ ≤ (2 * T) ^ δ := Real.rpow_le_rpow hm_pos.le hmT hδ0.le
          have h2 : (2 : ℝ) ^ δ ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
          rw [Real.mul_rpow zero_le_two hT_pos.le] at h1
          nlinarith [Real.rpow_nonneg hT_pos.le δ]
        have hm_pow : (m : ℝ) ^ (1 - 2 * α) ≤ M₀ ^ (2 - 2 * α) * (1 / (m : ℝ)) := by
          rw [show (m : ℝ) ^ (1 - 2 * α) = (m : ℝ) ^ (2 - 2 * α) * (1 / (m : ℝ)) by
            rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hm_pos.le hmM₀ (by linarith)) (by positivity)
        have hM₀_pow : M₀ ^ (2 - 2 * α) = S₀ ^ (1 - α) := by
          rw [show (2 - 2 * α : ℝ) = (2 : ℕ) * (1 - α) by push_cast; ring,
            Real.rpow_mul (Real.sqrt_nonneg S₀), Real.rpow_natCast, hM₀_sq]
        have hS₀_pow : (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (1 - α) ≤
            2 * X₂ ^ (1 - α) * (u : ℝ) := by
          dsimp only [S₀]
          rw [Real.div_rpow (by positivity) hv_pos.le, Real.mul_rpow (by positivity) hX₂_pos.le,
            Real.mul_rpow zero_le_two hu_pos.le]
          have hv_c : (v : ℝ) ^ (1 - α) / (v : ℝ) ^ (1 - α) = 1 :=
            div_self (Real.rpow_pos_of_pos hv_pos _).ne'
          have hu_c : (u : ℝ) ^ α * (u : ℝ) ^ (1 - α) = u := by
            rw [← Real.rpow_add hu_pos, show α + (1 - α) = 1 by ring, Real.rpow_one]
          have h2_le : (2 : ℝ) ^ (1 - α) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
          calc (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * ((2 : ℝ) ^ (1 - α) * (u : ℝ) ^ (1 - α) *
                X₂ ^ (1 - α) / (v : ℝ) ^ (1 - α))
              = ((v : ℝ) ^ (1 - α) / (v : ℝ) ^ (1 - α)) * (2 : ℝ) ^ (1 - α) *
                  ((u : ℝ) ^ α * (u : ℝ) ^ (1 - α)) * X₂ ^ (1 - α) := by ring
            _ = (2 : ℝ) ^ (1 - α) * (u : ℝ) * X₂ ^ (1 - α) := by rw [hv_c, hu_c, one_mul]
            _ ≤ 2 * X₂ ^ (1 - α) * (u : ℝ) := by
                have h2u : (2 : ℝ) ^ (1 - α) * (u : ℝ) * X₂ ^ (1 - α) ≤
                    2 * (u : ℝ) * X₂ ^ (1 - α) := by gcongr
                linarith
        calc ∑ n ∈ Finset.Icc 1 N, near m n
            ≤ (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) * 1 *
                (4 * T ^ δ) := by
              refine (hinner m hm1).trans ?_; gcongr
          _ ≤ (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α *
                (M₀ ^ (2 - 2 * α) * (1 / (m : ℝ))) * 1 * (4 * T ^ δ) := by gcongr
          _ = (64 / δ) * ((v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (1 - α)) *
                T ^ δ * (1 / (m : ℝ)) := by rw [hM₀_pow]; ring
          _ ≤ (64 / δ) * (2 * X₂ ^ (1 - α) * (u : ℝ)) * T ^ δ * (1 / (m : ℝ)) := by gcongr
          _ ≤ (64 / δ) * (2 * T ^ (1 - α) * (u : ℝ)) * T ^ δ * (1 / (m : ℝ)) := by gcongr
          _ = (128 / δ) * (T ^ (1 - α) * T ^ δ) * (u : ℝ) * (1 / (m : ℝ)) := by ring
          _ = (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * (1 / (m : ℝ)) := by
              rw [← Real.rpow_add hT_pos]
      have hlog_K₀ : 1 + Real.log (K₀ : ℝ) ≤ (3 / δ) * T ^ δ := by
        calc 1 + Real.log (K₀ : ℝ) ≤ 1 + Real.log (2 * T) :=
              add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hK₀1) (hK₀_le.trans hM₀_le)) 1
          _ ≤ (2 / δ) * (2 * T) ^ δ := one_add_log_le_div_rpow' (by linarith) hδ0 (by linarith)
          _ ≤ (2 / δ) * ((2 : ℝ) ^ (1 / 4 : ℝ) * T ^ δ) := by
              rw [Real.mul_rpow zero_le_two hT_pos.le]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two hδ4) (by positivity)) (by positivity)
          _ ≤ (2 / δ) * ((3 / 2 : ℝ) * T ^ δ) := by
              have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
                rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity)
                  (by norm_num : (0 : ℝ) < 4), ← Real.rpow_mul zero_le_two]
                norm_num
              gcongr
          _ = (3 / δ) * T ^ δ := by ring
      calc ∑ m ∈ Ma, ∑ n ∈ Finset.Icc 1 N, near m n
          ≤ ∑ m ∈ Ma, (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * (1 / (m : ℝ)) :=
            Finset.sum_le_sum hpt_a
        _ ≤ ∑ m ∈ Finset.Icc 1 K₀, (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * (1 / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hMa_sub fun _ _ _ ↦ by positivity
        _ = (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * ∑ m ∈ Finset.Icc 1 K₀, (1 : ℝ) / (m : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * (1 + Real.log (K₀ : ℝ)) := by
            gcongr
            have hK₀1_r : (1 : ℝ) ≤ K₀ := Nat.one_le_cast.mpr hK₀1
            calc ∑ m ∈ Finset.Icc 1 K₀, (1 : ℝ) / (m : ℝ)
                ≤ 1 + Real.log (max 1 (K₀ : ℝ)) := sum_Icc_one_div_le_log
              _ = 1 + Real.log (K₀ : ℝ) := by rw [max_eq_right hK₀1_r]
        _ ≤ (128 / δ) * T ^ (1 - α + δ) * (u : ℝ) * ((3 / δ) * T ^ δ) := by gcongr
        _ = (384 / δ ^ 2) * (T ^ (1 - α + δ) * T ^ δ) * (u : ℝ) := by ring
        _ ≤ (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
            rw [← Real.rpow_add hT_pos, show 1 - α + δ + δ = 1 - α + 2 * δ by ring]
            gcongr; norm_num
  have hb_m : (∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n) ≤
      (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
    have hpt_b : ∀ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n ≤
        (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) *
          (T ^ δ * (m : ℝ) ^ (-3 - 2 * α) + (m : ℝ) ^ (-3 - 2 * α + δ)) := fun m hm ↦ by
      have hmI : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm).1
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hmK : K₀ < m := (Finset.mem_filter.mp hm).2
      have hM₀m : M₀ ≤ (m : ℝ) := (Nat.lt_floor_add_one M₀).le.trans (by exact_mod_cast hmK)
      have hS₀m : S₀ ≤ (m : ℝ) ^ 2 := by
        rw [← hM₀_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg S₀) hM₀m 2
      have hdec : (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) ≤
          S₀ ^ (2 : ℝ) * (m : ℝ) ^ (-4 : ℝ) := by
        have hbase_ge : 1 ≤ 1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂) := by
          linarith [div_pos (by positivity : 0 < (v : ℝ) * (m : ℝ) ^ 2)
            (by positivity : 0 < 2 * (u : ℝ) * X₂)]
        have h1 : (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-3 : ℝ) ≤
            (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge (by norm_num)
        have h2 : (1 + (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂)) ^ (-2 : ℝ) ≤
            ((m : ℝ) ^ 2 / S₀) ^ (-2 : ℝ) := by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
          have hrew : (v : ℝ) * (m : ℝ) ^ 2 / (2 * (u : ℝ) * X₂) = (m : ℝ) ^ 2 / S₀ := by
            dsimp only [S₀]; field_simp [hu_pos.ne', hv_pos.ne', hX₂_pos.ne']
          linarith
        refine (h1.trans h2).trans_eq ?_
        rw [Real.div_rpow (sq_nonneg _) hS₀_pos.le, Real.rpow_neg hS₀_pos.le,
          ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le, div_eq_mul_inv, inv_inv]
        ring_nf
      have hpow1 : (m : ℝ) ^ (1 - 2 * α) * (m : ℝ) ^ (-4 : ℝ) * (T ^ δ + (m : ℝ) ^ δ) =
          T ^ δ * (m : ℝ) ^ (-3 - 2 * α) + (m : ℝ) ^ (-3 - 2 * α + δ) := by
        have h1 : (m : ℝ) ^ (1 - 2 * α) * (m : ℝ) ^ (-4 : ℝ) = (m : ℝ) ^ (-3 - 2 * α) := by
          rw [← Real.rpow_add hm_pos]; congr 1; ring
        have h2 : (m : ℝ) ^ (-3 - 2 * α) * (m : ℝ) ^ δ = (m : ℝ) ^ (-3 - 2 * α + δ) := by
          rw [← Real.rpow_add hm_pos]
        rw [h1, mul_add, mul_comm ((m : ℝ) ^ (-3 - 2 * α)) (T ^ δ), h2]
      calc ∑ n ∈ Finset.Icc 1 N, near m n
          ≤ (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (m : ℝ) ^ (1 - 2 * α) *
              (S₀ ^ (2 : ℝ) * (m : ℝ) ^ (-4 : ℝ)) * (T ^ δ + (m : ℝ) ^ δ) := by
            refine (hinner m hm1).trans ?_; gcongr
        _ = (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) *
              ((m : ℝ) ^ (1 - 2 * α) * (m : ℝ) ^ (-4 : ℝ) * (T ^ δ + (m : ℝ) ^ δ)) := by ring
        _ = _ := by rw [hpow1]
    have hMb_sub : Mb ⊆ Finset.Ico (K₀ + 1) (M + 1) := fun m hm ↦ by
      simp only [Mb, Finset.mem_filter, Finset.mem_Icc] at hm
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    by_cases hKM : K₀ + 1 ≤ M + 1
    · by_cases hM₀1 : M₀ < 1
      · have hK₀0 : K₀ = 0 := Nat.floor_eq_zero.mpr hM₀1
        have hS₀1 : S₀ < 1 := by
          have : M₀ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hM₀1 (Real.sqrt_nonneg S₀) two_ne_zero
          linarith [hM₀_sq]
        have hsum_m2 : ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1), (m : ℝ) ^ (-2 : ℝ) ≤ 2 := by
          rw [hK₀0, zero_add]
          by_cases h1M : 1 ≤ M
          · have hI : Finset.Ico 1 (M + 1) = insert 1 (Finset.Ico 2 (M + 1)) := by
              ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
            linarith [sum_Ico_rpow_neg_two_le (K := 1) (N := M + 1) le_rfl (by omega)]
          · have hM0 : M = 0 := by omega
            subst hM0; simp
        have hpt_b1 : ∀ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n ≤
            (32 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) * T ^ δ *
              (m : ℝ) ^ (-2 : ℝ) := fun m hm ↦ by
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          have h1 : (m : ℝ) ^ (-3 - 2 * α) ≤ (m : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
          have h2 : (m : ℝ) ^ (-3 - 2 * α + δ) ≤ (m : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
          have hT_ge1 : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ0.le
          calc ∑ n ∈ Finset.Icc 1 N, near m n
              ≤ (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) *
                  (T ^ δ * (m : ℝ) ^ (-2 : ℝ) + T ^ δ * (m : ℝ) ^ (-2 : ℝ)) := by
                refine (hpt_b m hm).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
                  (by positivity))
                · exact mul_le_mul_of_nonneg_left h1 (by positivity)
                · exact h2.trans (le_mul_of_one_le_left (by positivity) hT_ge1)
            _ = _ := by ring
        have hS₀_pow1 : S₀ ^ (2 : ℝ) ≤ S₀ ^ (1 - α) :=
          Real.rpow_le_rpow_of_exponent_ge hS₀_pos hS₀1.le (by linarith)
        have hS₀_prod : (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (1 - α) ≤
            2 * T ^ (1 - α) * (u : ℝ) := by
          dsimp only [S₀]
          rw [Real.div_rpow (by positivity) hv_pos.le, Real.mul_rpow (by positivity) hX₂_pos.le,
            Real.mul_rpow zero_le_two hu_pos.le]
          have hv_c : (v : ℝ) ^ (1 - α) / (v : ℝ) ^ (1 - α) = 1 :=
            div_self (Real.rpow_pos_of_pos hv_pos _).ne'
          have hu_c : (u : ℝ) ^ α * (u : ℝ) ^ (1 - α) = u := by
            rw [← Real.rpow_add hu_pos, show α + (1 - α) = 1 by ring, Real.rpow_one]
          have h2_le : (2 : ℝ) ^ (1 - α) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
          have hXT : X₂ ^ (1 - α) ≤ T ^ (1 - α) :=
            Real.rpow_le_rpow hX₂_pos.le hX₂_le (by linarith)
          calc (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * ((2 : ℝ) ^ (1 - α) * (u : ℝ) ^ (1 - α) *
                X₂ ^ (1 - α) / (v : ℝ) ^ (1 - α))
              = ((v : ℝ) ^ (1 - α) / (v : ℝ) ^ (1 - α)) * (2 : ℝ) ^ (1 - α) *
                  ((u : ℝ) ^ α * (u : ℝ) ^ (1 - α)) * X₂ ^ (1 - α) := by ring
            _ = (2 : ℝ) ^ (1 - α) * (u : ℝ) * X₂ ^ (1 - α) := by rw [hv_c, hu_c, one_mul]
            _ ≤ 2 * (u : ℝ) * T ^ (1 - α) := by gcongr
            _ = 2 * T ^ (1 - α) * (u : ℝ) := by ring
        calc ∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n
            ≤ ∑ m ∈ Mb, (32 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) * T ^ δ *
                (m : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hpt_b1
          _ ≤ ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1),
                (32 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) * T ^ δ *
                  (m : ℝ) ^ (-2 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hMb_sub fun _ _ _ ↦ by positivity
          _ = (32 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) * T ^ δ *
                ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1), (m : ℝ) ^ (-2 : ℝ) := by
              rw [← Finset.mul_sum]
          _ ≤ (32 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) * T ^ δ * 2 := by gcongr
          _ ≤ (64 / δ) * ((v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (1 - α)) * T ^ δ := by
              rw [show (32 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) * T ^ δ * 2 =
                (64 / δ) * ((v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ)) * T ^ δ by ring]
              gcongr
          _ ≤ (64 / δ) * (2 * T ^ (1 - α) * (u : ℝ)) * T ^ δ := by gcongr
          _ = (128 / δ) * (T ^ (1 - α) * T ^ δ) * (u : ℝ) := by ring
          _ ≤ (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
              rw [← Real.rpow_add hT_pos]
              have h1 : 128 / δ ≤ 400 / δ ^ 2 := by
                rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith [sq_nonneg δ]
              have h2 : T ^ (1 - α + δ) ≤ T ^ (1 - α + 2 * δ) :=
                Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
              gcongr
      · push Not at hM₀1
        have hK₀1 : 1 ≤ K₀ := Nat.le_floor (by exact_mod_cast hM₀1)
        have hK₀_lt : M₀ < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one M₀
        have hpt_b2 : ∀ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n ≤
            (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) *
              (T ^ δ * M₀ ^ (-1 - 2 * α) + M₀ ^ (-1 - 2 * α + δ)) * (m : ℝ) ^ (-2 : ℝ) :=
          fun m hm ↦ by
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
            have hmK : K₀ < m := (Finset.mem_filter.mp hm).2
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
            have hM₀m : M₀ ≤ (m : ℝ) := hK₀_lt.le.trans (by exact_mod_cast hmK)
            have h1 : (m : ℝ) ^ (-3 - 2 * α) ≤ M₀ ^ (-1 - 2 * α) * (m : ℝ) ^ (-2 : ℝ) := by
              rw [show (m : ℝ) ^ (-3 - 2 * α) = (m : ℝ) ^ (-1 - 2 * α) * (m : ℝ) ^ (-2 : ℝ) by
                rw [← Real.rpow_add hm_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos (by positivity) hM₀m (by linarith)) (by positivity)
            have h2 : (m : ℝ) ^ (-3 - 2 * α + δ) ≤
                M₀ ^ (-1 - 2 * α + δ) * (m : ℝ) ^ (-2 : ℝ) := by
              rw [show (m : ℝ) ^ (-3 - 2 * α + δ) =
                  (m : ℝ) ^ (-1 - 2 * α + δ) * (m : ℝ) ^ (-2 : ℝ) by
                rw [← Real.rpow_add hm_pos]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos (by positivity) hM₀m (by linarith)) (by positivity)
            calc ∑ n ∈ Finset.Icc 1 N, near m n
                ≤ (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ) *
                    (T ^ δ * (M₀ ^ (-1 - 2 * α) * (m : ℝ) ^ (-2 : ℝ)) +
                      M₀ ^ (-1 - 2 * α + δ) * (m : ℝ) ^ (-2 : ℝ)) := by
                  refine (hpt_b m hm).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ h2)
                    (by positivity))
                  exact mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = _ := by ring
        have hK₀_half : 1 / (K₀ : ℝ) ≤ 2 / M₀ := by
          have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀1
          have hK₀_one : (1 : ℝ) ≤ K₀ := Nat.one_le_cast.mpr hK₀1
          rw [div_le_div_iff₀ hK₀_pos (by positivity)]; dsimp only [K₀] at hK₀_lt ⊢; linarith
        have hM₀_red : M₀ ^ (-1 - 2 * α) * (2 / M₀) = 2 * S₀ ^ (-1 - α) := by
          have h1 : M₀ ^ (-1 - 2 * α) * M₀⁻¹ = M₀ ^ (-2 - 2 * α) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
          have h2 : M₀ ^ (-2 - 2 * α) = S₀ ^ (-1 - α) := by
            rw [show (-2 - 2 * α : ℝ) = (2 : ℕ) * (-1 - α) by push_cast; ring,
              Real.rpow_mul (Real.sqrt_nonneg S₀), Real.rpow_natCast, hM₀_sq]
          rw [div_eq_mul_inv, show M₀ ^ (-1 - 2 * α) * (2 * M₀⁻¹) =
            2 * (M₀ ^ (-1 - 2 * α) * M₀⁻¹) by ring, h1, h2]
        have hM₀_red2 : M₀ ^ (-1 - 2 * α + δ) * (2 / M₀) ≤ 2 * S₀ ^ (-1 - α) * (2 * T) ^ δ := by
          have hsplit : M₀ ^ (-1 - 2 * α + δ) = M₀ ^ (-1 - 2 * α) * M₀ ^ δ :=
            Real.rpow_add (by positivity) _ _
          have hMδ : M₀ ^ δ ≤ (2 * T) ^ δ := Real.rpow_le_rpow (by positivity) hM₀_le hδ0.le
          calc M₀ ^ (-1 - 2 * α + δ) * (2 / M₀)
              = (M₀ ^ (-1 - 2 * α) * (2 / M₀)) * M₀ ^ δ := by rw [hsplit]; ring
            _ ≤ (2 * S₀ ^ (-1 - α)) * (2 * T) ^ δ := by rw [hM₀_red]; gcongr
            _ = _ := by ring
        have hS₀_simp : (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (S₀ ^ (2 : ℝ) * S₀ ^ (-1 - α)) ≤
            2 * T ^ (1 - α) * (u : ℝ) := by
          rw [← Real.rpow_add hS₀_pos, show (2 : ℝ) + (-1 - α) = 1 - α by ring]
          dsimp only [S₀]
          rw [Real.div_rpow (by positivity) hv_pos.le, Real.mul_rpow (by positivity) hX₂_pos.le,
            Real.mul_rpow zero_le_two hu_pos.le]
          have hv_c : (v : ℝ) ^ (1 - α) / (v : ℝ) ^ (1 - α) = 1 :=
            div_self (Real.rpow_pos_of_pos hv_pos _).ne'
          have hu_c : (u : ℝ) ^ α * (u : ℝ) ^ (1 - α) = u := by
            rw [← Real.rpow_add hu_pos, show α + (1 - α) = 1 by ring, Real.rpow_one]
          have h2_le : (2 : ℝ) ^ (1 - α) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
          have hXT : X₂ ^ (1 - α) ≤ T ^ (1 - α) :=
            Real.rpow_le_rpow hX₂_pos.le hX₂_le (by linarith)
          calc (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * ((2 : ℝ) ^ (1 - α) * (u : ℝ) ^ (1 - α) *
                X₂ ^ (1 - α) / (v : ℝ) ^ (1 - α))
              = ((v : ℝ) ^ (1 - α) / (v : ℝ) ^ (1 - α)) * (2 : ℝ) ^ (1 - α) *
                  ((u : ℝ) ^ α * (u : ℝ) ^ (1 - α)) * X₂ ^ (1 - α) := by ring
            _ = (2 : ℝ) ^ (1 - α) * (u : ℝ) * X₂ ^ (1 - α) := by rw [hv_c, hu_c, one_mul]
            _ ≤ 2 * (u : ℝ) * T ^ (1 - α) := by gcongr
            _ = 2 * T ^ (1 - α) * (u : ℝ) := by ring
        set A_b : ℝ := (16 / δ) * (v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * S₀ ^ (2 : ℝ)
        set B_b : ℝ := T ^ δ * M₀ ^ (-1 - 2 * α) + M₀ ^ (-1 - 2 * α + δ)
        have hstep1 : ∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n ≤ A_b * B_b * (2 / M₀) := by
          have hpt_b2' : ∀ m ∈ Mb,
              ∑ n ∈ Finset.Icc 1 N, near m n ≤ A_b * B_b * (m : ℝ) ^ (-2 : ℝ) :=
            fun m hm ↦ hpt_b2 m hm
          calc ∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n
              ≤ ∑ m ∈ Mb, A_b * B_b * (m : ℝ) ^ (-2 : ℝ) := Finset.sum_le_sum hpt_b2'
            _ ≤ ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1), A_b * B_b * (m : ℝ) ^ (-2 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hMb_sub fun _ _ _ ↦ by positivity
            _ = A_b * B_b * ∑ m ∈ Finset.Ico (K₀ + 1) (M + 1), (m : ℝ) ^ (-2 : ℝ) := by
                rw [← Finset.mul_sum]
            _ ≤ A_b * B_b * (1 / (K₀ : ℝ)) := by
                gcongr; exact sum_Ico_rpow_neg_two_le hK₀1 hKM
            _ ≤ A_b * B_b * (2 / M₀) := by gcongr
        have h2T : (2 * T) ^ δ ≤ 2 * T ^ δ := by
          rw [Real.mul_rpow zero_le_two hT_pos.le]
          have h2d : (2 : ℝ) ^ δ ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans_eq (Real.rpow_one 2)
          gcongr
        have hstep2 : B_b * (2 / M₀) ≤ 6 * S₀ ^ (-1 - α) * T ^ δ := by
          dsimp only [B_b]
          rw [add_mul, mul_assoc (T ^ δ), hM₀_red]
          have h2 : M₀ ^ (-1 - 2 * α + δ) * (2 / M₀) ≤ 4 * S₀ ^ (-1 - α) * T ^ δ :=
            hM₀_red2.trans (by
              rw [show 2 * S₀ ^ (-1 - α) * (2 * T) ^ δ = (2 * S₀ ^ (-1 - α)) * (2 * T) ^ δ by ring,
                show 4 * S₀ ^ (-1 - α) * T ^ δ = (2 * S₀ ^ (-1 - α)) * (2 * T ^ δ) by ring]
              gcongr)
          linarith [show T ^ δ * (2 * S₀ ^ (-1 - α)) + 4 * S₀ ^ (-1 - α) * T ^ δ =
            6 * S₀ ^ (-1 - α) * T ^ δ by ring]
        calc ∑ m ∈ Mb, ∑ n ∈ Finset.Icc 1 N, near m n
            ≤ A_b * (B_b * (2 / M₀)) := hstep1.trans_eq (mul_assoc _ _ _)
          _ ≤ A_b * (6 * S₀ ^ (-1 - α) * T ^ δ) := by gcongr
          _ = (96 / δ) * ((v : ℝ) ^ (1 - α) * (u : ℝ) ^ α * (S₀ ^ (2 : ℝ) * S₀ ^ (-1 - α))) *
                T ^ δ := by dsimp only [A_b]; ring
          _ ≤ (96 / δ) * (2 * T ^ (1 - α) * (u : ℝ)) * T ^ δ := by gcongr
          _ = (192 / δ) * (T ^ (1 - α) * T ^ δ) * (u : ℝ) := by ring
          _ ≤ (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
              rw [← Real.rpow_add hT_pos]
              have h1 : 192 / δ ≤ 400 / δ ^ 2 := by
                rw [div_le_div_iff₀ hδ0 (sq_pos_of_pos hδ0)]; nlinarith [sq_nonneg δ]
              have h2 : T ^ (1 - α + δ) ≤ T ^ (1 - α + 2 * δ) :=
                Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
              gcongr
    · have hMb0 : Mb = ∅ := by
        ext m; simp only [Mb, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        omega
      rw [hMb0, Finset.sum_empty]; positivity
  rw [hsplit_m]
  have h800 : (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) +
      (400 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) =
      (800 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by ring
  linarith

/-- Two-variable off-diagonal sum bound for the smoothed Selberg integral. -/
theorem sum_offdiag_two_var_le {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u ≤ v)
    {α δ T : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hT : 200 ≤ T) (hvT : (v : ℝ) ≤ T) (P : Finset (ℕ × ℕ)) :
    (∑ p ∈ P, if p.1 = 0 ∨ p.2 = 0 ∨ u * p.2 = v * p.1 then (0 : ℝ)
      else ((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α) *
        (1 + ((p.1 * p.2 : ℕ) : ℝ) / (2 * T / (2 * π))) ^ (-3 : ℝ) *
        max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
        |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)|) ≤
      (832 / δ ^ 2) * ((u * v : ℕ) : ℝ) ^ (-α) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
  have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  have h1u : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu
  set X₂ : ℝ := 2 * T / (2 * π)
  have hX₂_pos : 0 < X₂ := by dsimp only [X₂]; positivity
  let term : ℕ → ℕ → ℝ := fun m n ↦
    if m = 0 ∨ n = 0 ∨ u * n = v * m then 0
    else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
      max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
      |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
  have hterm_nn : ∀ m n, 0 ≤ term m n := fun m n ↦ by
    dsimp only [term]; split_ifs with hc
    · exact le_rfl
    · push Not at hc
      have hne : ((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hc.2.2)
      exact div_nonneg (by positivity) (abs_pos.mpr hne).le
  have hrew : ∑ p ∈ P, (if p.1 = 0 ∨ p.2 = 0 ∨ u * p.2 = v * p.1 then (0 : ℝ)
        else ((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α) *
          (1 + ((p.1 * p.2 : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
          max ((u * p.2 : ℕ) : ℝ) ((v * p.1 : ℕ) : ℝ) /
          |((u * p.2 : ℕ) : ℝ) - ((v * p.1 : ℕ) : ℝ)|) =
      ((u * v : ℕ) : ℝ) ^ (-α) * ∑ p ∈ P, term p.1 p.2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [term]; split_ifs with hc
    · ring
    · push Not at hc
      have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc.1)
      have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc.2.1)
      have hpow : ((v * p.1 : ℕ) : ℝ) ^ (-α) * ((u * p.2 : ℕ) : ℝ) ^ (-α) =
          ((u * v : ℕ) : ℝ) ^ (-α) * ((p.1 * p.2 : ℕ) : ℝ) ^ (-α) := by
        push_cast
        rw [Real.mul_rpow hv_pos.le hm_pos.le, Real.mul_rpow hu_pos.le hn_pos.le,
          Real.mul_rpow hu_pos.le hv_pos.le, Real.mul_rpow hm_pos.le hn_pos.le]; ring
      rw [hpow]; ring
  set M := P.sup Prod.fst
  set N := P.sup Prod.snd
  have hP_le_box : ∑ p ∈ P, term p.1 p.2 ≤
      ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, term m n := by
    have h1 : ∑ p ∈ P, term p.1 p.2 =
        ∑ p ∈ P.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2), term p.1 p.2 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hp : 1 ≤ p.1 ∧ 1 ≤ p.2
      · simp [hp]
      · have hterm0 : term p.1 p.2 = 0 := by
          have h0 : p.1 = 0 ∨ p.2 = 0 := by omega
          dsimp only [term]; rcases h0 with h | h <;> simp [h]
        simp [hp, hterm0]
    have hsub : P.filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) ⊆ Finset.Icc 1 M ×ˢ Finset.Icc 1 N :=
      fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpP, hm1, hn1⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, Finset.le_sup (f := Prod.fst) hpP⟩,
          Finset.mem_Icc.mpr ⟨hn1, Finset.le_sup (f := Prod.snd) hpP⟩⟩
    rw [h1, ← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hterm_nn _ _
  have hterm_split : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N,
      term m n ≤ 2 * (((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ)) +
        (if u * n = v * m ∨
            max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
              |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
         then (0 : ℝ)
         else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
           max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
           |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := fun m hm n hn ↦ by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    dsimp only [term]
    by_cases heq : u * n = v * m
    · simp only [heq, or_true, ↓reduceIte]; positivity
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (by push Not; exact ⟨by omega, by omega, heq⟩)]
      by_cases hfar : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
          |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
      · simp only [hfar, or_true, ↓reduceIte, add_zero]
        have hden : 0 < |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| :=
          abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast heq))
        have hrat : max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
            |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| ≤ 2 := by
          rw [div_le_iff₀ hden]; linarith
        calc ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
              max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
              |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
            = ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
                (max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
                  |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := by ring
          _ ≤ ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
          _ = _ := by ring
      · have hnot : ¬(u * n = v * m ∨
            max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
              |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) := fun h ↦ by
          rcases h with h | h
          · exact heq h
          · exact hfar h
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
        linarith [show (0 : ℝ) ≤ 2 * (((m * n : ℕ) : ℝ) ^ (-α) *
          (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ)) by positivity]
  have hfar := far_offdiag_two_var_le hα0 hα1 hδ0 hδ4 hT M N
  have hnear := near_offdiag_two_var_le hu hv huv hα0 hα1 hδ0 hδ4 hT hvT M N
  have hbox : ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, term m n ≤
      (832 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
    calc ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, term m n
        ≤ ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            (2 * (((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ)) +
              if u * n = v * m ∨
                  max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
                    |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
              then 0
              else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
                max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
                |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|) :=
          Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ hterm_split m hm n hn
      _ = 2 * (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
              ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ)) +
            ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
              if u * n = v * m ∨
                  max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) / 2 ≤
                    |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)|
              then 0
              else ((m * n : ℕ) : ℝ) ^ (-α) * (1 + ((m * n : ℕ) : ℝ) / X₂) ^ (-3 : ℝ) *
                max ((u * n : ℕ) : ℝ) ((v * m : ℕ) : ℝ) /
                |((u * n : ℕ) : ℝ) - ((v * m : ℕ) : ℝ)| := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 2 * ((16 / δ ^ 2) * T ^ (1 - α + 2 * δ)) * 1 +
            (800 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by
          rw [mul_one]; exact add_le_add (mul_le_mul_of_nonneg_left hfar zero_le_two) hnear
      _ ≤ 2 * ((16 / δ ^ 2) * T ^ (1 - α + 2 * δ)) * (u : ℝ) +
            (800 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by gcongr
      _ = (832 / δ ^ 2) * T ^ (1 - α + 2 * δ) * (u : ℝ) := by ring
  rw [hrew]
  exact (mul_le_mul_of_nonneg_left (hP_le_box.trans hbox) (by positivity)).trans_eq (by ring)

end RiemannZeta

end Papers.arxiv_2212_01411
