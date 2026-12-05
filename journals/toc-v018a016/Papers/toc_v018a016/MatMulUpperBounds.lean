module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v018a016.MatMulCore
public import Papers.toc_v018a016.MatMulSpecDefs
public import Papers.toc_v018a016.MatMulSpecTree

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Rectangular and Power-Dimension Matrix Multiplication (§5.2: Lemmas 5.3–5.5)

This module collects the Section 5.2 upper bounds for matrix multiplication via tensor networks:

* **Lemma 5.3 (`lemma_5_3_rectMatMul`)** (re-exported from `MatMulCore`)
* **Lemma 5.4 (`lemma_5_4_rectMatMul_ge`, `lemma_5_4_rectMatMul_le`)**
* **Lemma 5.5 (`lemma_5_5_powMatMul`)**
-/

public section

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Lemma 5.4: Rectangular matrix multiplication via square fast matrix multiplication -/

private lemma exists_square_mm_base (F : Type*) [Field F] {ε : ℝ} (hε : 0 < ε) :
    ∃ (c d : ℕ), 2 ≤ c ∧ 1 ≤ c ∧ (0 : ℝ) < c ∧ 0 < Real.log (c : ℝ) ∧
      0 < d ∧ (0 : ℝ) < d ∧ max (c * c) (max (c * c) (c * c)) ≤ d ∧
      (d : ℝ) ≤ (c : ℝ) ^ (omegaRank F + ε / 2) ∧ 2 ≤ omegaRank F ∧
      Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _) := by
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨c, d, hc2, hd_ge, hd_hi, hrank0⟩ :=
    exists_base_mm_rank_of_gt_omegaTriple_nat F (a := 1) (b := 1) (e := 1) hδ
  simp only [pow_one] at hd_ge hd_hi
  have hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _) :=
    rank_mm_of_le_triple (by simp) (by simp) (by simp) hrank0
  have hω_eq : omegaTriple F (1 : ℕ) (1 : ℕ) (1 : ℕ) = omegaRank F := by
    have ⟨hlo, hhi⟩ := omega_clique_bounds F (v := 3) (le_refl 3)
    norm_num at hlo hhi ⊢; linarith
  rw [hω_eq] at hd_hi
  have hc1 : 1 ≤ c := by omega
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.mul_pos hc1 hc1) ((le_max_left _ _).trans hd_ge)
  exact ⟨c, d, hc2, hc1, by exact_mod_cast hc1, Real.log_pos (by exact_mod_cast hc2),
    hd_pos, by exact_mod_cast hd_pos, hd_ge, hd_hi, (omegaRank_bounds F).1, hrank⟩

private lemma exists_square_spec_padded (F : Type*) [CommSemiring F]
    {c d k ta tb tc n₁ n₂ n₃ : ℕ} (hc1 : 1 ≤ c) (hd_pos : 0 < d) (hk1 : 1 ≤ k)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn₃ : 0 < n₃)
    (hrank : Cslib.Tensor.Rank d (Cslib.Tensor.mm c c c : Cslib.Tensor F _ _ _))
    (hd_ge : max (c * c) (max (c * c) (c * c)) ≤ d)
    (h1 : n₁ ≤ c ^ k * c ^ ta) (h2 : n₂ ≤ c ^ k * c ^ tb) (h3 : n₃ ≤ c ^ k * c ^ tc) :
    ∃ (P : PaddedRealization (matMulMap F n₁ n₂ n₃ hn₁ hn₂ hn₃))
      (tspec : BinTree (P.real.attach 0).V),
      (P.real.attach 0).IsLoopless ∧ (P.real.attach 0).IsExecTree tspec ∧
      (P.real.attach 0).execTreeCost tspec ≤
        max (c * (c ^ k * c ^ k * c ^ (ta + tb)))
          (max (c * (c ^ k * c ^ k * c ^ (tb + tc)))
            (c ^ (ta + tb + tc) * ((3 * k + 1) * (d ^ k * (c * c))))) ∧
      (P.real.attach 0).execTreeArithOpCount tspec ≤
        c ^ (ta + tb + tc) * ((3 * k + 1) * (d ^ k * (c * c))) := by
  obtain ⟨hll_att, _, tk, htk, htk_cost, htk_op⟩ :=
    exists_mm_kronPow_execTree F c c c d hc1 hc1 hc1 hd_pos hrank hd_ge k hk1
  let Rk := (mmStarRealization F c c c d hc1 hc1 hc1 hd_pos hrank).kronPow k hk1
  have hll_k : Rk.core.IsLoopless := Realization.core_isLoopless_of_attach hll_att
  obtain ⟨hll_s, tspec, htspec, hcost_s, harith_s⟩ :=
    exists_matMulSpec_execTree hc1 hc1 hc1 hc1 hk1 (ta := ta) (tb := tb) (tc := tc)
      Rk hll_k tk htk
  let Rspec := matMulSpecRealization hc1 hc1 hc1 hc1 hk1 (ta := ta) (tb := tb) (tc := tc) Rk
  let P := paddedMatMulOfSpec hc1 hc1 hc1 hc1 hk1 hn₁ hn₂ hn₃ h1 h2 h3 Rspec
  have hM_cc : max (c * c) (max (c * c) (c * c)) = c * c := by rw [max_self, max_self]
  rw [hM_cc] at htk_cost htk_op
  have hcost_le : c ^ (ta + tb + tc) * (Rk.attach 0).execTreeCost tk ≤
      c ^ (ta + tb + tc) * ((3 * k + 1) * (d ^ k * (c * c))) :=
    Nat.mul_le_mul_left _ (htk_cost.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (3 * k))))
  exact ⟨P, tspec, hll_s, htspec,
    hcost_s.trans (max_le (le_max_left _ _)
      (max_le ((le_max_left _ _).trans (le_max_right _ _))
        (hcost_le.trans ((le_max_right _ _).trans (le_max_right _ _))))),
    harith_s.trans (Nat.mul_le_mul_left _ htk_op)⟩

/-- **Lemma 5.4 (Part 1, `r ≥ n`)**: For every `ε > 0`, multiplying an `n × r` matrix by an
`r × n` matrix with `1 ≤ n ≤ r` can be performed by a (zero-padded) tensor network execution in
`O(n^{ω + ε - 1} r)` arithmetic operations (and `O(n^{ω + ε - 1} r)` cost). -/
theorem lemma_5_4_rectMatMul_ge (F : Type*) [Field F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, (hn : 1 ≤ n) → (hnr : n ≤ r) →
      ∃ (P : PaddedRealization (matMulMap F n r n (by omega) (by omega) (by omega)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤ C * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤
          C * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨c, d, hc2, hc1, hc0, hlogc, hd_pos, hd_rpos, hd_ge, hd_hi, hω_ge2, hrank⟩ :=
    exists_square_mm_base F hε
  let α_log : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := (3 * α_log + 7) * (1 / (ε / 2) + 1)
  let C_const : ℝ := max ((c : ℝ) ^ 3) (C_log * (d : ℝ) * (c : ℝ) ^ 3)
  have hC_pos : 0 < C_const := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_const, hC_pos, fun n r hn hnr => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hr1 : 1 ≤ r := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  obtain ⟨k, hk1, hn_le_ck, hck1_le_n, hk_log⟩ := exists_pow_bracket hc2 hn
  obtain ⟨t_r, ht1, hr_le_ct, hct1_le_r, _⟩ := exists_pow_bracket hc2 hr1
  -- Ensure `k ≤ t_r` (replace `t_r` by `max k t_r`; if `t_r < k`, then `c^{k-1} ≤ n ≤ r ≤ c^{t_r}`
  -- implies `t_r ≥ k - 1`, so `c^{max k t_r - 1} ≤ c * r`!).
  let t' : ℕ := max k t_r
  have hkt : k ≤ t' := le_max_left _ _
  have hr_le_ct' : r ≤ c ^ t' := hr_le_ct.trans (Nat.pow_le_pow_right hc1 (le_max_right _ _))
  have hct'_le : c ^ t' ≤ c * r := by
    by_cases hle : k ≤ t_r
    · have ht'_eq : t' = t_r := max_eq_right hle
      rw [ht'_eq]
      have h1 : t_r = (t_r - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c hct1_le_r
    · have ht'_eq : t' = k := max_eq_left (by omega)
      rw [ht'_eq]
      have h1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c (hck1_le_n.trans hnr)
  let tb : ℕ := t' - k
  have hktb : k + tb = t' := by omega
  have hr_le_prod : r ≤ c ^ k * c ^ tb := by rw [← pow_add, hktb]; exact hr_le_ct'
  have hn_le_prod : n ≤ c ^ k * c ^ 0 := by simpa using hn_le_ck
  -- Build `P` and `tspec` via `exists_square_spec_padded` with `ta = 0, tb = t' - k, tc = 0`.
  obtain ⟨P, tspec, hll_s, htspec, hcost_nat0, harith_nat0⟩ :=
    exists_square_spec_padded F hc1 hd_pos hk1 (by omega) (by omega) (by omega)
      hrank hd_ge (ta := 0) (tb := tb) (tc := 0) hn_le_prod hr_le_prod hn_le_prod
  -- Analytic bounds!
  have hck_ge_n : (n : ℝ) ≤ (c : ℝ) ^ k := by exact_mod_cast hn_le_ck
  have hct'_le_r : ((c ^ t' : ℕ) : ℝ) ≤ (c : ℝ) * (r : ℝ) := by exact_mod_cast hct'_le
  have hctb_le : ((c ^ tb : ℕ) : ℝ) ≤ (c : ℝ) * (r : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn0]
    calc ((c ^ tb : ℕ) : ℝ) * (n : ℝ)
        ≤ ((c ^ tb : ℕ) : ℝ) * ((c ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hn_le_ck) (Nat.cast_nonneg _)
      _ = ((c ^ (k + tb) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
      _ = ((c ^ t' : ℕ) : ℝ) := by rw [hktb]
      _ ≤ (c : ℝ) * (r : ℝ) := hct'_le_r
  have hdk_le : ((d ^ k : ℕ) : ℝ) ≤ (d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2) := by
    have hpow : (d : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (omegaRank F + ε / 2) := by
      have hck1_r : (c : ℝ) ^ (k - 1) ≤ (n : ℝ) := by exact_mod_cast hck1_le_n
      calc (d : ℝ) ^ (k - 1)
          = (d : ℝ) ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (omegaRank F + ε / 2)) ^ ((k - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = ((c : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ (omegaRank F + ε / 2) := by
            rw [← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le, mul_comm]
        _ = ((c : ℝ) ^ (k - 1)) ^ (omegaRank F + ε / 2) := by rw [Real.rpow_natCast]
        _ ≤ (n : ℝ) ^ (omegaRank F + ε / 2) :=
            Real.rpow_le_rpow (by positivity) hck1_r (by linarith)
    have hk_eq : k = (k - 1) + 1 := by omega
    push_cast
    calc (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) := by conv_lhs => rw [hk_eq, pow_succ]
      _ ≤ (n : ℝ) ^ (omegaRank F + ε / 2) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hpow hd_rpos.le
      _ = (d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2) := mul_comm _ _
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ (ε / 2) := by
    have hlog := log_add_one_le_rpow hδ hn
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤ (3 * α_log + 7) * (Real.log (n : ℝ) + 1) := by
      have h1 : (k : ℝ) ≤ α_log * Real.log (n : ℝ) + 1 := by
        simpa only [α_log, one_div_mul_eq_div] using hk_log
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hα_nn : 0 ≤ α_log := by dsimp only [α_log]; positivity
      push_cast; nlinarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * α_log + 7) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ (3 * α_log + 7) * ((1 / (ε / 2) + 1) * (n : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ (ε / 2) := by dsimp only [C_log]; ring
  have hmain_bound : ((c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) ≤
      C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
    have hcomb_rpow : (n : ℝ) ^ (omegaRank F + ε / 2) * (n : ℝ) ^ (ε / 2) / (n : ℝ) =
        (n : ℝ) ^ (omegaRank F + ε - 1) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_sub_one hn0.ne']
      congr 1; ring
    have h1 : ((c ^ tb : ℕ) : ℝ) *
          (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * ((c * c : ℕ) : ℝ))) ≤
        ((c : ℝ) * (r : ℝ) / (n : ℝ)) *
          ((C_log * (n : ℝ) ^ (ε / 2)) *
            (((d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2)) * ((c : ℝ) ^ 2))) := by
      have hc2_eq : ((c * c : ℕ) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
      rw [hc2_eq]
      refine mul_le_mul hctb_le
        (mul_le_mul h3k_le (mul_le_mul_of_nonneg_right hdk_le (by positivity))
          (by positivity) (by positivity))
        (by positivity) (by positivity)
    have h2 : ((c : ℝ) * (r : ℝ) / (n : ℝ)) *
          ((C_log * (n : ℝ) ^ (ε / 2)) *
            (((d : ℝ) * (n : ℝ) ^ (omegaRank F + ε / 2)) * ((c : ℝ) ^ 2))) =
        (C_log * (d : ℝ) * (c : ℝ) ^ 3) * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
      rw [← hcomb_rpow]; ring
    have hC_ge : C_log * (d : ℝ) * (c : ℝ) ^ 3 ≤ C_const := le_max_right _ _
    have hcast : ((c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) =
        ((c ^ tb : ℕ) : ℝ) * (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * ((c * c : ℕ) : ℝ))) := by
      push_cast; ring
    rw [hcast]
    calc _ ≤ (C_log * (d : ℝ) * (c : ℝ) ^ 3) * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
            linarith [h1, h2]
      _ ≤ C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg hn0.le _)) hr0.le
  have hfold_bound : ((c * (c ^ k * c ^ k * c ^ tb) : ℕ) : ℝ) ≤
      C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
    have hck_le_cn : (c ^ k : ℕ) ≤ c * n := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c hck1_le_n
    have hprod_le : c * (c ^ k * c ^ k * c ^ tb) ≤ c ^ 3 * n * r := by
      have h1 : c ^ k * c ^ tb = c ^ t' := by rw [← pow_add, hktb]
      calc c * (c ^ k * c ^ k * c ^ tb)
          = c * (c ^ k * (c ^ k * c ^ tb)) := by ring
        _ = c * (c ^ k * c ^ t') := by rw [h1]
        _ ≤ c * ((c * n) * (c * r)) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul hck_le_cn hct'_le)
        _ = c ^ 3 * n * r := by ring
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ (omegaRank F + ε - 1) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc ((c * (c ^ k * c ^ k * c ^ tb) : ℕ) : ℝ)
        ≤ ((c ^ 3 * n * r : ℕ) : ℝ) := by exact_mod_cast hprod_le
      _ = (c : ℝ) ^ 3 * (n : ℝ) * (r : ℝ) := by push_cast; ring
      _ ≤ C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _) hn_le_rpow hn0.le (by positivity)) hr0.le
  have harith_nat : (P.real.attach 0).execTreeArithOpCount tspec ≤
      c ^ tb * ((3 * k + 1) * (d ^ k * (c * c))) := by
    simpa only [Nat.zero_add, Nat.add_zero] using harith_nat0
  have hcost_nat : (P.real.attach 0).execTreeCost tspec ≤
      max (c * (c ^ k * c ^ k * c ^ tb)) (c ^ tb * ((3 * k + 1) * (d ^ k * (c * c)))) := by
    simp only [Nat.zero_add, Nat.add_zero] at hcost_nat0
    exact hcost_nat0.trans (max_le (le_max_left _ _) (max_le (le_max_left _ _) (le_max_right _ _)))
  have harith_real : ((P.real.attach 0).execTreeArithOpCount tspec : ℝ) ≤
      C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) :=
    (by exact_mod_cast harith_nat : ((P.real.attach 0).execTreeArithOpCount tspec : ℝ) ≤ _).trans
      hmain_bound
  have hcost_real : ((P.real.attach 0).execTreeCost tspec : ℝ) ≤
      C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
    have hmax : ((max (c * (c ^ k * c ^ k * c ^ tb))
        (c ^ tb * ((3 * k + 1) * (d ^ k * (c * c)))) : ℕ) : ℝ) ≤
        C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) := by
      rw [Nat.cast_max]; exact max_le hfold_bound hmain_bound
    exact (by exact_mod_cast hcost_nat : ((P.real.attach 0).execTreeCost tspec : ℝ) ≤ _).trans hmax
  have hreal_cost : (P.real.cost : ℝ) ≤ C_const * (n : ℝ) ^ (omegaRank F + ε - 1) * (r : ℝ) :=
    (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll_s htspec :
      (P.real.cost : ℝ) ≤ _).trans hcost_real
  exact ⟨P, tspec, hll_s, htspec, hreal_cost, hcost_real, harith_real⟩

/-- **Lemma 5.4 (Part 2, `r ≤ n`)**: For every `ε > 0`, multiplying an `n × r` matrix by an
`r × n` matrix with `1 ≤ r ≤ n` can be performed by a (zero-padded) tensor network execution in
`O(n^2 r^{ω + ε - 2})` arithmetic operations (and `O(n^2 r^{ω + ε - 2})` cost). -/
theorem lemma_5_4_rectMatMul_le (F : Type*) [Field F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n r : ℕ, (hr : 1 ≤ r) → (hrn : r ≤ n) →
      ∃ (P : PaddedRealization (matMulMap F n r n (by omega) (by omega) (by omega)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤ C * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤
          C * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨c, d, hc2, hc1, hc0, hlogc, hd_pos, hd_rpos, hd_ge, hd_hi, hω_ge2, hrank⟩ :=
    exists_square_mm_base F hε
  let α_log : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := (3 * α_log + 7) * (1 / (ε / 2) + 1)
  let C_const : ℝ := max ((c : ℝ) ^ 3) (C_log * (d : ℝ) * (c : ℝ) ^ 4)
  have hC_pos : 0 < C_const := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_const, hC_pos, fun n r hr hrn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  obtain ⟨k, hk1, hr_le_ck, hck1_le_r, hk_log⟩ := exists_pow_bracket hc2 hr
  obtain ⟨t_n, ht1, hn_le_ct, hct1_le_n, _⟩ := exists_pow_bracket hc2 hn1
  let t' : ℕ := max k t_n
  have hkt : k ≤ t' := le_max_left _ _
  have hn_le_ct' : n ≤ c ^ t' := hn_le_ct.trans (Nat.pow_le_pow_right hc1 (le_max_right _ _))
  have hct'_le : c ^ t' ≤ c * n := by
    by_cases hle : k ≤ t_n
    · have ht'_eq : t' = t_n := max_eq_right hle
      rw [ht'_eq]
      have h1 : t_n = (t_n - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c hct1_le_n
    · have ht'_eq : t' = k := max_eq_left (by omega)
      rw [ht'_eq]
      have h1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c (hck1_le_r.trans hrn)
  let ta : ℕ := t' - k
  have hkta : k + ta = t' := by omega
  have hn_le_prod : n ≤ c ^ k * c ^ ta := by rw [← pow_add, hkta]; exact hn_le_ct'
  have hr_le_prod : r ≤ c ^ k * c ^ 0 := by simpa using hr_le_ck
  obtain ⟨P, tspec, hll_s, htspec, hcost_nat0, harith_nat0⟩ :=
    exists_square_spec_padded F hc1 hd_pos hk1 (by omega) (by omega) (by omega)
      hrank hd_ge (ta := ta) (tb := 0) (tc := ta) hn_le_prod hr_le_prod hn_le_prod
  have hcta_le : ((c ^ ta : ℕ) : ℝ) ≤ (c : ℝ) * (n : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr0]
    calc ((c ^ ta : ℕ) : ℝ) * (r : ℝ)
        ≤ ((c ^ ta : ℕ) : ℝ) * ((c ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hr_le_ck) (Nat.cast_nonneg _)
      _ = ((c ^ (k + ta) : ℕ) : ℝ) := by push_cast; rw [pow_add]; ring
      _ = ((c ^ t' : ℕ) : ℝ) := by rw [hkta]
      _ ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hct'_le
  have hcta2_le : ((c ^ (ta + 0 + ta) : ℕ) : ℝ) ≤ (c : ℝ) ^ 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
    have hsq : (((c ^ ta : ℕ) : ℝ)) ^ 2 ≤ ((c : ℝ) * (n : ℝ) / (r : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcta_le 2
    have hlhs : ((c ^ (ta + 0 + ta) : ℕ) : ℝ) = (((c ^ ta : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.add_zero, pow_add]; push_cast; ring
    have hrhs : ((c : ℝ) * (n : ℝ) / (r : ℝ)) ^ 2 = (c : ℝ) ^ 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2 := by
      ring
    linarith
  have hdk_le : ((d ^ k : ℕ) : ℝ) ≤ (d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2) := by
    have hpow : (d : ℝ) ^ (k - 1) ≤ (r : ℝ) ^ (omegaRank F + ε / 2) := by
      have hck1_r : (c : ℝ) ^ (k - 1) ≤ (r : ℝ) := by exact_mod_cast hck1_le_r
      calc (d : ℝ) ^ (k - 1)
          = (d : ℝ) ^ ((k - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (omegaRank F + ε / 2)) ^ ((k - 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = ((c : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ (omegaRank F + ε / 2) := by
            rw [← Real.rpow_mul hc0.le, ← Real.rpow_mul hc0.le, mul_comm]
        _ = ((c : ℝ) ^ (k - 1)) ^ (omegaRank F + ε / 2) := by rw [Real.rpow_natCast]
        _ ≤ (r : ℝ) ^ (omegaRank F + ε / 2) :=
            Real.rpow_le_rpow (by positivity) hck1_r (by linarith)
    have hk_eq : k = (k - 1) + 1 := by omega
    push_cast
    calc (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) := by conv_lhs => rw [hk_eq, pow_succ]
      _ ≤ (r : ℝ) ^ (omegaRank F + ε / 2) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hpow hd_rpos.le
      _ = (d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2) := mul_comm _ _
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (r : ℝ) ^ (ε / 2) := by
    have hlog := log_add_one_le_rpow hδ hr
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤ (3 * α_log + 7) * (Real.log (r : ℝ) + 1) := by
      have h1 : (k : ℝ) ≤ α_log * Real.log (r : ℝ) + 1 := by
        simpa only [α_log, one_div_mul_eq_div] using hk_log
      have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hr1
      have hα_nn : 0 ≤ α_log := by dsimp only [α_log]; positivity
      push_cast; nlinarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * α_log + 7) * (Real.log (r : ℝ) + 1) := hlin
      _ ≤ (3 * α_log + 7) * ((1 / (ε / 2) + 1) * (r : ℝ) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (r : ℝ) ^ (ε / 2) := by dsimp only [C_log]; ring
  have hmain_bound : ((c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) ≤
      C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
    have hcomb : (r : ℝ) ^ (omegaRank F + ε / 2) * (r : ℝ) ^ (ε / 2) / (r : ℝ) ^ 2 =
        (r : ℝ) ^ (omegaRank F + ε - 2) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_sub hr0]
      congr 1; push_cast; ring
    have h1 : ((c ^ (ta + 0 + ta) : ℕ) : ℝ) *
          (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * ((c * c : ℕ) : ℝ))) ≤
        ((c : ℝ) ^ 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2) *
          ((C_log * (r : ℝ) ^ (ε / 2)) *
            (((d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2)) * ((c : ℝ) ^ 2))) := by
      have hc2_eq : ((c * c : ℕ) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
      rw [hc2_eq]
      exact mul_le_mul hcta2_le
        (mul_le_mul h3k_le (mul_le_mul_of_nonneg_right hdk_le (by positivity))
          (by positivity) (by positivity))
        (by positivity) (by positivity)
    have h2 : ((c : ℝ) ^ 2 * (n : ℝ) ^ 2 / (r : ℝ) ^ 2) *
          ((C_log * (r : ℝ) ^ (ε / 2)) *
            (((d : ℝ) * (r : ℝ) ^ (omegaRank F + ε / 2)) * ((c : ℝ) ^ 2))) =
        (C_log * (d : ℝ) * (c : ℝ) ^ 4) * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
      rw [← hcomb]; ring
    have hcast : ((c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) =
        ((c ^ (ta + 0 + ta) : ℕ) : ℝ) *
          (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * ((c * c : ℕ) : ℝ))) := by
      push_cast; ring
    rw [hcast]
    calc _ ≤ (C_log * (d : ℝ) * (c : ℝ) ^ 4) * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
            linarith [h1, h2]
      _ ≤ C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
              (Real.rpow_nonneg hr0.le _)
  have hfold_bound : ((c * (c ^ k * c ^ k * c ^ ta) : ℕ) : ℝ) ≤
      C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
    have hck_le_cr : (c ^ k : ℕ) ≤ c * r := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ, mul_comm]
      exact Nat.mul_le_mul_left c hck1_le_r
    have hprod_le : c * (c ^ k * c ^ k * c ^ ta) ≤ c ^ 3 * n * n := by
      have h1 : c ^ k * c ^ ta = c ^ t' := by rw [← pow_add, hkta]
      calc c * (c ^ k * c ^ k * c ^ ta)
          = c * (c ^ k * (c ^ k * c ^ ta)) := by ring
        _ = c * (c ^ k * c ^ t') := by rw [h1]
        _ ≤ c * ((c * r) * (c * n)) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul hck_le_cr hct'_le)
        _ ≤ c * ((c * n) * (c * n)) :=
              Nat.mul_le_mul_left c (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c hrn))
        _ = c ^ 3 * n * n := by ring
    have hr_pow_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ (omegaRank F + ε - 2) :=
      Real.one_le_rpow hr1 (by linarith)
    calc ((c * (c ^ k * c ^ k * c ^ ta) : ℕ) : ℝ)
        ≤ ((c ^ 3 * n * n : ℕ) : ℝ) := by exact_mod_cast hprod_le
      _ = (c : ℝ) ^ 3 * (n : ℝ) ^ 2 * 1 := by push_cast; ring
      _ ≤ C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
              hr_pow_ge1 (by positivity) (by positivity)
  have harith_nat : (P.real.attach 0).execTreeArithOpCount tspec ≤
      c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c))) := harith_nat0
  have hcost_nat : (P.real.attach 0).execTreeCost tspec ≤
      max (c * (c ^ k * c ^ k * c ^ ta))
        (c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c)))) := by
    simp only [Nat.add_zero, Nat.zero_add] at hcost_nat0 ⊢
    exact hcost_nat0.trans (max_le (le_max_left _ _) (max_le (le_max_left _ _) (le_max_right _ _)))
  have harith_real : ((P.real.attach 0).execTreeArithOpCount tspec : ℝ) ≤
      C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) :=
    (by exact_mod_cast harith_nat : ((P.real.attach 0).execTreeArithOpCount tspec : ℝ) ≤ _).trans
      hmain_bound
  have hcost_real : ((P.real.attach 0).execTreeCost tspec : ℝ) ≤
      C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
    have hmax : ((max (c * (c ^ k * c ^ k * c ^ ta))
        (c ^ (ta + 0 + ta) * ((3 * k + 1) * (d ^ k * (c * c)))) : ℕ) : ℝ) ≤
        C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) := by
      rw [Nat.cast_max]; exact max_le hfold_bound hmain_bound
    exact (by exact_mod_cast hcost_nat : ((P.real.attach 0).execTreeCost tspec : ℝ) ≤ _).trans hmax
  have hreal_cost : (P.real.cost : ℝ) ≤
      C_const * (n : ℝ) ^ 2 * (r : ℝ) ^ (omegaRank F + ε - 2) :=
    (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll_s htspec :
      (P.real.cost : ℝ) ≤ _).trans hcost_real
  exact ⟨P, tspec, hll_s, htspec, hreal_cost, hcost_real, harith_real⟩

/-! ### Lemma 5.5: Rectangular power-shaped matrix multiplication `⟨n^a, n^b, n^e⟩` -/

private noncomputable def lemma_5_5_const (c d s sa sb se M_exp : ℕ) (ε : ℝ) : ℝ :=
  let α_q : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := (3 * ((s : ℝ) * α_q + (s : ℝ) + 1) + 4) * (1 / ((M_exp : ℝ) * ε / 4) + 1)
  let C_fold1 : ℝ := (c : ℝ) ^ (1 + 2 * s + sa + sb + 2)
  let C_fold2 : ℝ := (c : ℝ) ^ (1 + 2 * s + sb + se + 2)
  let C_main : ℝ := C_log * (c : ℝ) ^ (sa + sb + se + 2) * (d : ℝ) ^ (s + 1)
  max C_fold1 (max C_fold2 C_main)

private theorem lemma_5_5_real_bounds {c d s sa sb se M_exp q k n : ℕ} {ω ε : ℝ}
    (hc2 : 2 ≤ c) (hd_pos : 0 < d) (hM_pos : 1 ≤ M_exp) (hε : 0 < ε) (hn : 1 ≤ n)
    (hq1 : 1 ≤ q) (hω_ge2 : 2 ≤ ω) (hd_hi : (d : ℝ) ≤ (c : ℝ) ^ (ω + ε / 2))
    (hcq1_le_n : c ^ (q - 1) ≤ n) (hq_log : (q : ℝ) ≤ Real.log (n : ℝ) / Real.log (c : ℝ) + 1)
    (hk_le_sq1 : k ≤ s * q + 1)
    (hfold_exp1 : (2 * s + sa + sb : ℝ) ≤ (M_exp : ℝ) * (ω + ε) / 2)
    (hfold_exp2 : (2 * s + sb + se : ℝ) ≤ (M_exp : ℝ) * (ω + ε) / 2)
    (hcore_exp : ((sa + sb + se : ℕ) : ℝ) + (s : ℝ) * (ω + ε / 2) ≤
      (M_exp : ℝ) * (ω + ε / 2) / 2) :
    let ta := sa * q; let tb := sb * q; let tc := se * q
    let exp : ℝ := (M_exp : ℝ) * (ω + ε) / 2
    let C := lemma_5_5_const c d s sa sb se M_exp ε
    ((c ^ (ta + tb + tc) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ exp ∧
    ((c * (c ^ k * c ^ k * c ^ (ta + tb)) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ exp ∧
    ((c * (c ^ k * c ^ k * c ^ (tb + tc)) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ exp := by
  intro ta tb tc exp C
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast hc2)
  have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ_slack : 0 < (M_exp : ℝ) * ε / 4 := by
    have : (0 : ℝ) < M_exp := by exact_mod_cast hM_pos
    positivity
  let α_q : ℝ := 1 / Real.log (c : ℝ)
  let C_log : ℝ := (3 * ((s : ℝ) * α_q + (s : ℝ) + 1) + 4) * (1 / ((M_exp : ℝ) * ε / 4) + 1)
  let C_fold1 : ℝ := (c : ℝ) ^ (1 + 2 * s + sa + sb + 2)
  let C_fold2 : ℝ := (c : ℝ) ^ (1 + 2 * s + sb + se + 2)
  let C_main : ℝ := C_log * (c : ℝ) ^ (sa + sb + se + 2) * (d : ℝ) ^ (s + 1)
  have hcq_le_cn : c ^ q ≤ c * n := by
    have hq_eq : q = (q - 1) + 1 := by omega
    conv_lhs => rw [hq_eq, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left c hcq1_le_n
  have hcq_r : (c : ℝ) ^ q ≤ (c : ℝ) * (n : ℝ) := by exact_mod_cast hcq_le_cn
  have hck_r : (c : ℝ) ^ k ≤ (c : ℝ) ^ (s + 1) * (n : ℝ) ^ s := by
    calc (c : ℝ) ^ k ≤ (c : ℝ) ^ (s * q + 1) :=
          pow_le_pow_right₀ (by exact_mod_cast hc1) hk_le_sq1
      _ = (c : ℝ) * ((c : ℝ) ^ q) ^ s := by rw [pow_succ, pow_mul]; ring
      _ ≤ (c : ℝ) * ((c : ℝ) * (n : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcq_r s) hc0.le
      _ = (c : ℝ) ^ (s + 1) * (n : ℝ) ^ s := by rw [mul_pow, pow_succ]; ring
  have hdk_r : ((d ^ k : ℕ) : ℝ) ≤ (d : ℝ) ^ (s + 1) * (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2)) := by
    have hk_sub : k ≤ s * (q - 1) + (s + 1) := by
      have : s * q = s * (q - 1) + s := by
        conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
      omega
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd_pos
    have hpow_core : (d : ℝ) ^ (s * (q - 1)) ≤ (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2)) := by
      have hcq1_r : (c : ℝ) ^ (q - 1) ≤ (n : ℝ) := by exact_mod_cast hcq1_le_n
      calc (d : ℝ) ^ (s * (q - 1))
          = (d : ℝ) ^ ((s * (q - 1) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ ((c : ℝ) ^ (ω + ε / 2)) ^ ((s * (q - 1) : ℕ) : ℝ) :=
            Real.rpow_le_rpow hd_rpos.le hd_hi (Nat.cast_nonneg _)
        _ = (((c : ℝ) ^ (q - 1)) ^ s) ^ (ω + ε / 2) := by
            rw [← Real.rpow_mul hc0.le, Nat.cast_mul, ← pow_mul, ← Real.rpow_natCast (c : ℝ),
              ← Real.rpow_mul hc0.le]
            congr 1; push_cast; ring
        _ ≤ ((n : ℝ) ^ s) ^ (ω + ε / 2) :=
            Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) hcq1_r s)
              (by linarith)
        _ = (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2)) := by
            rw [← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_mul hn0.le]
    push_cast
    calc (d : ℝ) ^ k ≤ (d : ℝ) ^ (s * (q - 1) + (s + 1)) := pow_le_pow_right₀ hd_ge1 hk_sub
      _ = (d : ℝ) ^ (s + 1) * (d : ℝ) ^ (s * (q - 1)) := by rw [pow_add, mul_comm]
      _ ≤ (d : ℝ) ^ (s + 1) * (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2)) :=
          mul_le_mul_of_nonneg_left hpow_core (by positivity)
  have hspec_pow : ∀ m' : ℕ, ((c ^ (m' * q) : ℕ) : ℝ) ≤ (c : ℝ) ^ m' * (n : ℝ) ^ m' := fun m' => by
    push_cast; rw [mul_comm m' q, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcq_r m'
  have h3k_le : ((3 * k + 1 : ℕ) : ℝ) ≤ C_log * (n : ℝ) ^ ((M_exp : ℝ) * ε / 4) := by
    have hlog := log_add_one_le_rpow hδ_slack hn
    have hq_r : (q : ℝ) ≤ α_q * Real.log (n : ℝ) + 1 := by
      simpa only [α_q, one_div_mul_eq_div] using hq_log
    have hlin : ((3 * k + 1 : ℕ) : ℝ) ≤
        (3 * ((s : ℝ) * α_q + (s : ℝ) + 1) + 4) * (Real.log (n : ℝ) + 1) := by
      have hk_r : (k : ℝ) ≤ (s : ℝ) * (q : ℝ) + 1 := by exact_mod_cast hk_le_sq1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      have hα_nn : 0 ≤ α_q := by dsimp only [α_q]; positivity
      have hsq : (s : ℝ) * (q : ℝ) ≤ (s : ℝ) * (α_q * Real.log (n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hq_r hs_nn
      have hnn1 : 0 ≤ (s : ℝ) * α_q := mul_nonneg hs_nn hα_nn
      have hnn2 : 0 ≤ (s : ℝ) * Real.log (n : ℝ) := mul_nonneg hs_nn hlog_nn
      have hcast_k : ((3 * k + 1 : ℕ) : ℝ) = 3 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast_k]; linarith
    calc ((3 * k + 1 : ℕ) : ℝ)
        ≤ (3 * ((s : ℝ) * α_q + (s : ℝ) + 1) + 4) * (Real.log (n : ℝ) + 1) := hlin
      _ ≤ (3 * ((s : ℝ) * α_q + (s : ℝ) + 1) + 4) *
            ((1 / ((M_exp : ℝ) * ε / 4) + 1) * (n : ℝ) ^ ((M_exp : ℝ) * ε / 4)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = C_log * (n : ℝ) ^ ((M_exp : ℝ) * ε / 4) := by dsimp only [C_log]; ring
  have hmain_real : ((c ^ (ta + tb + tc) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ) ≤
      C * (n : ℝ) ^ exp := by
    have hsum_t : ta + tb + tc = (sa + sb + se) * q := by dsimp only [ta, tb, tc]; ring
    rw [hsum_t]
    have hsp := hspec_pow (sa + sb + se)
    have hc2_eq : ((c * c : ℕ) : ℝ) = (c : ℝ) ^ 2 := by push_cast; ring
    have hcast : (((c ^ ((sa + sb + se) * q) * ((3 * k + 1) * (d ^ k * (c * c))) : ℕ) : ℝ)) =
        ((c ^ ((sa + sb + se) * q) : ℕ) : ℝ) *
          (((3 * k + 1 : ℕ) : ℝ) * (((d ^ k : ℕ) : ℝ) * ((c * c : ℕ) : ℝ))) := by
      push_cast; ring
    rw [hcast, hc2_eq]
    have hstep1 := mul_le_mul hsp
      (mul_le_mul h3k_le (mul_le_mul_of_nonneg_right hdk_r (by positivity : (0 : ℝ) ≤ (c : ℝ) ^ 2))
        (by positivity) (by positivity))
      (by positivity) (by positivity)
    have hpow_comb : (n : ℝ) ^ (sa + sb + se) *
        ((n : ℝ) ^ ((M_exp : ℝ) * ε / 4) * (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2))) ≤ (n : ℝ) ^ exp := by
      rw [← Real.rpow_natCast (n : ℝ) (sa + sb + se), ← Real.rpow_add hn0, ← Real.rpow_add hn0]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by dsimp only [exp]; linarith only [hcore_exp])
    have hstep2 : ((c : ℝ) ^ (sa + sb + se) * (n : ℝ) ^ (sa + sb + se)) *
        ((C_log * (n : ℝ) ^ ((M_exp : ℝ) * ε / 4)) *
          (((d : ℝ) ^ (s + 1) * (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2))) * (c : ℝ) ^ 2)) =
        C_main * ((n : ℝ) ^ (sa + sb + se) *
          ((n : ℝ) ^ ((M_exp : ℝ) * ε / 4) * (n : ℝ) ^ ((s : ℝ) * (ω + ε / 2)))) := by
      dsimp only [C_main]; rw [pow_add (c : ℝ) (sa + sb + se) 2]; ring
    have hCmain_nn : 0 ≤ C_main := by dsimp only [C_main, C_log, α_q]; positivity
    have h3 := mul_le_mul_of_nonneg_left hpow_comb hCmain_nn
    have h4 : C_main * (n : ℝ) ^ exp ≤ C * (n : ℝ) ^ exp :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg hn0.le _)
    linarith only [hstep1, hstep2, h3, h4]
  have hfold1_real : ((c * (c ^ k * c ^ k * c ^ (ta + tb)) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ exp := by
    have hsum : ta + tb = (sa + sb) * q := by dsimp only [ta, tb]; ring
    rw [hsum]
    have hcast : ((c * (c ^ k * c ^ k * c ^ ((sa + sb) * q)) : ℕ) : ℝ) =
        (c : ℝ) * ((c : ℝ) ^ k * (c : ℝ) ^ k * ((c ^ ((sa + sb) * q) : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hck_r hck_r (by positivity) (by positivity))
        (hspec_pow (sa + sb)) (by positivity) (by positivity)) hc0.le
    have h2 : (c : ℝ) * (((c : ℝ) ^ (s + 1) * (n : ℝ) ^ s) * ((c : ℝ) ^ (s + 1) * (n : ℝ) ^ s) *
        ((c : ℝ) ^ (sa + sb) * (n : ℝ) ^ (sa + sb))) =
        C_fold1 * (n : ℝ) ^ (2 * s + sa + sb) := by
      dsimp only [C_fold1]
      have hc_exp : (c : ℝ) ^ (1 + 2 * s + sa + sb + 2) =
          (c : ℝ) * (c : ℝ) ^ (s + 1) * (c : ℝ) ^ (s + 1) * (c : ℝ) ^ (sa + sb) := by
        rw [show (1 + 2 * s + sa + sb + 2) = 1 + (s + 1) + (s + 1) + (sa + sb) by omega,
          pow_add, pow_add, pow_add, pow_one]
      have hn_exp : (n : ℝ) ^ (2 * s + sa + sb) =
          (n : ℝ) ^ s * (n : ℝ) ^ s * (n : ℝ) ^ (sa + sb) := by
        rw [show 2 * s + sa + sb = s + s + (sa + sb) by omega, pow_add, pow_add]
      rw [hc_exp, hn_exp]; ring
    have hpow_le : (n : ℝ) ^ (2 * s + sa + sb) ≤ (n : ℝ) ^ exp := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hfold_exp1)
    have h3 := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ C_fold1)
    have h4 : C_fold1 * (n : ℝ) ^ exp ≤ C * (n : ℝ) ^ exp :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn0.le _)
    linarith only [h1, h2, h3, h4]
  have hfold2_real : ((c * (c ^ k * c ^ k * c ^ (tb + tc)) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ exp := by
    have hsum : tb + tc = (sb + se) * q := by dsimp only [tb, tc]; ring
    rw [hsum]
    have hcast : ((c * (c ^ k * c ^ k * c ^ ((sb + se) * q)) : ℕ) : ℝ) =
        (c : ℝ) * ((c : ℝ) ^ k * (c : ℝ) ^ k * ((c ^ ((sb + se) * q) : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hcast]
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul hck_r hck_r (by positivity) (by positivity))
        (hspec_pow (sb + se)) (by positivity) (by positivity)) hc0.le
    have h2 : (c : ℝ) * (((c : ℝ) ^ (s + 1) * (n : ℝ) ^ s) * ((c : ℝ) ^ (s + 1) * (n : ℝ) ^ s) *
        ((c : ℝ) ^ (sb + se) * (n : ℝ) ^ (sb + se))) =
        C_fold2 * (n : ℝ) ^ (2 * s + sb + se) := by
      dsimp only [C_fold2]
      have hc_exp : (c : ℝ) ^ (1 + 2 * s + sb + se + 2) =
          (c : ℝ) * (c : ℝ) ^ (s + 1) * (c : ℝ) ^ (s + 1) * (c : ℝ) ^ (sb + se) := by
        rw [show (1 + 2 * s + sb + se + 2) = 1 + (s + 1) + (s + 1) + (sb + se) by omega,
          pow_add, pow_add, pow_add, pow_one]
      have hn_exp : (n : ℝ) ^ (2 * s + sb + se) =
          (n : ℝ) ^ s * (n : ℝ) ^ s * (n : ℝ) ^ (sb + se) := by
        rw [show 2 * s + sb + se = s + s + (sb + se) by omega, pow_add, pow_add]
      rw [hc_exp, hn_exp]; ring
    have hpow_le : (n : ℝ) ^ (2 * s + sb + se) ≤ (n : ℝ) ^ exp := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hfold_exp2)
    have h3 := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ C_fold2)
    have h4 : C_fold2 * (n : ℝ) ^ exp ≤ C * (n : ℝ) ^ exp :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg hn0.le _)
    linarith only [h1, h2, h3, h4]
  exact ⟨hmain_real, hfold1_real, hfold2_real⟩

/-- **Lemma 5.5**: For all non-negative integers `a, b, e` and every `ε > 0`, multiplying an
`n^a × n^b` matrix by an `n^b × n^e` matrix can be performed by a (zero-padded) tensor network
execution in `O(n^{max(a + b, b + e, a + e) * (ω + ε) / 2})` operations (and cost). -/
theorem lemma_5_5_powMatMul (F : Type*) [Field F] (a b e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (hn : 1 ≤ n) →
      let exp : ℝ := (max (a + b) (max (b + e) (a + e)) : ℕ) * (omegaRank F + ε) / 2
      ∃ (P : PaddedRealization (matMulMap F (n ^ a) (n ^ b) (n ^ e)
          (pow_pos (by omega) a) (pow_pos (by omega) b) (pow_pos (by omega) e)))
        (t : BinTree (P.real.attach 0).V),
        (P.real.attach 0).IsLoopless ∧
        (P.real.attach 0).IsExecTree t ∧
        (P.real.cost : ℝ) ≤ C * (n : ℝ) ^ exp ∧
        ((P.real.attach 0).execTreeCost t : ℝ) ≤ C * (n : ℝ) ^ exp ∧
        ((P.real.attach 0).execTreeArithOpCount t : ℝ) ≤ C * (n : ℝ) ^ exp := by
  obtain ⟨c, d, hc2, hc1, hc0, hlogc, hd_pos, hd_rpos, hd_ge, hd_hi, hω_ge2, hrank⟩ :=
    exists_square_mm_base F hε
  -- Uniform choice of core exponent `s = min b (max a e)` with spectators
  -- `sa = a - s`, `sb = b - s`, `se = e - s` handles all 6 orderings of `(a, b, e)` simultaneously:
  -- `a ≤ s + sa`, `b ≤ s + sb`, `e ≤ s + se`, and `sa + sb + se + s(ω+ε) ≤ M_exp(ω+ε)/2`.
  let s : ℕ := min b (max a e)
  let sa : ℕ := a - s
  let sb : ℕ := b - s
  let se : ℕ := e - s
  let M_exp : ℕ := max (a + b) (max (b + e) (a + e))
  have ha_le : a ≤ s + sa := by omega
  have hb_le : b ≤ s + sb := by omega
  have he_le : e ≤ s + se := by omega
  have hfold_exp1 : (2 * s + sa + sb : ℝ) ≤ (M_exp : ℝ) * (omegaRank F + ε) / 2 := by
    have h2 : 2 * s + sa + sb ≤ M_exp := by
      dsimp only [s, sa, sb, M_exp]; omega
    have h2r : (2 * s + sa + sb : ℝ) ≤ M_exp := by exact_mod_cast h2
    have hM_nn : (0 : ℝ) ≤ M_exp := Nat.cast_nonneg _
    nlinarith
  have hfold_exp2 : (2 * s + sb + se : ℝ) ≤ (M_exp : ℝ) * (omegaRank F + ε) / 2 := by
    have h2 : 2 * s + sb + se ≤ M_exp := by
      dsimp only [s, sb, se, M_exp]; omega
    have h2r : (2 * s + sb + se : ℝ) ≤ M_exp := by exact_mod_cast h2
    have hM_nn : (0 : ℝ) ≤ M_exp := Nat.cast_nonneg _
    nlinarith
  have hcore_exp : ((sa + sb + se : ℕ) : ℝ) + (s : ℝ) * (omegaRank F + ε / 2) ≤
      (M_exp : ℝ) * (omegaRank F + ε / 2) / 2 := by
    have hω2 : 2 ≤ omegaRank F + ε / 2 := by linarith
    have hcomb_nat : 2 * (sa + sb + se) + 2 * s ≤ 2 * M_exp := by
      dsimp only [s, sa, sb, se, M_exp]; omega
    have h2s_le : 2 * s ≤ M_exp := by
      dsimp only [s, M_exp]; omega
    have hcase : 2 * (sa + sb + se) + 2 * s ≤ M_exp + (M_exp - 2 * s) := by omega
    -- Direct algebraic check across the 2 regimes of `s`:
    by_cases hba : b ≤ a ∧ b ≤ e
    · have hs : s = b := by dsimp only [s]; omega
      have h1 : (sa + sb + se : ℕ) + 2 * s = a + e := by dsimp only [sa, sb, se]; omega
      have h2 : a + e ≤ M_exp := by dsimp only [M_exp]; omega
      have h3 : 2 * s ≤ a + e := by omega
      have h1r : ((sa + sb + se : ℕ) : ℝ) + 2 * (s : ℝ) = (a + e : ℕ) := by exact_mod_cast h1
      have h2r : ((a + e : ℕ) : ℝ) ≤ M_exp := by exact_mod_cast h2
      have h3r : 2 * (s : ℝ) ≤ (a + e : ℕ) := by exact_mod_cast h3
      nlinarith
    · have h1 : (sa + sb + se : ℕ) + 2 * s ≤ M_exp := by
        dsimp only [s, sa, sb, se, M_exp]; omega
      have h1r : ((sa + sb + se : ℕ) : ℝ) + 2 * (s : ℝ) ≤ M_exp := by exact_mod_cast h1
      have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      have hM_nn : (0 : ℝ) ≤ M_exp := Nat.cast_nonneg _
      have hsub_nn : (0 : ℝ) ≤ (M_exp : ℝ) - 2 * (s : ℝ) := by linarith
      nlinarith
  -- Choose `δ_log` so `(n : ℝ) ^ δ_log` fits inside the remaining `(M_exp * ε / 4)` slack
  -- when `M_exp ≥ 1` (and handle `M_exp = 0`, i.e., `a = b = e = 0`, directly!).
  by_cases hM0 : M_exp = 0
  · have ha0 : a = 0 := by dsimp only [M_exp] at hM0; omega
    have hb0 : b = 0 := by dsimp only [M_exp] at hM0; omega
    have he0 : e = 0 := by dsimp only [M_exp] at hM0; omega
    subst ha0; subst hb0; subst he0
    obtain ⟨hll, _, tk, htk, htk_cost, htk_op⟩ :=
      exists_mm_kronPow_execTree F c c c d hc1 hc1 hc1 hd_pos hrank hd_ge 1 Nat.one_pos
    let R1 := (mmStarRealization F c c c d hc1 hc1 hc1 hd_pos hrank).kronPow 1 Nat.one_pos
    let C0 : ℝ := max 1 ((4 * (d * (c * c)) : ℕ) : ℝ)
    refine ⟨C0, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n hn => ?_⟩
    let P := paddedMatMulOfKronPow hc1 hc1 hc1 Nat.one_pos Nat.one_pos Nat.one_pos Nat.one_pos
      (by simpa using hc1) (by simpa using hc1) (by simpa using hc1) R1
    have hM_cc : max (c * c) (max (c * c) (c * c)) = c * c := by omega
    rw [hM_cc, pow_one] at htk_cost htk_op
    have hexp0 : ((max (0 + 0) (max (0 + 0) (0 + 0)) : ℕ) : ℝ) * (omegaRank F + ε) / 2 = 0 := by
      simp
    have hC0_ge : ((4 * (d * (c * c)) : ℕ) : ℝ) ≤ C0 := le_max_right _ _
    have hop_le : ((P.real.attach 0).execTreeOpCount tk : ℝ) ≤ C0 * (n : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]
      exact (by exact_mod_cast htk_op : ((P.real.attach 0).execTreeOpCount tk : ℝ) ≤ _).trans hC0_ge
    have hcost_le : ((P.real.attach 0).execTreeCost tk : ℝ) ≤ C0 * (n : ℝ) ^ (0 : ℝ) := by
      rw [Real.rpow_zero, mul_one]
      have h1 : (P.real.attach 0).execTreeCost tk ≤ 4 * (d * (c * c)) :=
        htk_cost.trans (Nat.le_mul_of_pos_left _ (by omega))
      exact (by exact_mod_cast h1 : ((P.real.attach 0).execTreeCost tk : ℝ) ≤ _).trans hC0_ge
    have harith_le : ((P.real.attach 0).execTreeArithOpCount tk : ℝ) ≤ C0 * (n : ℝ) ^ (0 : ℝ) :=
      (by exact_mod_cast (P.real.attach 0).execTreeArithOpCount_le_execTreeOpCount tk :
        ((P.real.attach 0).execTreeArithOpCount tk : ℝ) ≤ _).trans hop_le
    have hreal_le : (P.real.cost : ℝ) ≤ C0 * (n : ℝ) ^ (0 : ℝ) :=
      (by exact_mod_cast HyperTensorNetwork.netCost_le_execTreeCost hll htk :
        (P.real.cost : ℝ) ≤ _).trans hcost_le
    dsimp only
    rw [hexp0]
    exact ⟨P, tk, hll, htk, hreal_le, hcost_le, harith_le⟩
  · have hM_pos : 1 ≤ M_exp := by omega
    let C_const : ℝ := lemma_5_5_const c d s sa sb se M_exp ε
    have hC_pos : 0 < C_const := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    refine ⟨C_const, hC_pos, fun n hn => ?_⟩
    obtain ⟨q, hq1, hn_le_cq, hcq1_le_n, hq_log⟩ := exists_pow_bracket hc2 hn
    let k : ℕ := max 1 (s * q)
    have hk1 : 1 ≤ k := le_max_left 1 _
    let ta : ℕ := sa * q
    let tb : ℕ := sb * q
    let tc : ℕ := se * q
    have h1_pad : n ^ a ≤ c ^ k * c ^ ta := by
      have hsq : s * q ≤ k := le_max_right 1 _
      calc n ^ a ≤ (c ^ q) ^ a := Nat.pow_le_pow_left hn_le_cq a
        _ = c ^ (q * a) := (pow_mul c q a).symm
        _ ≤ c ^ (k + ta) := Nat.pow_le_pow_right hc1 (by
              have : q * a ≤ s * q + sa * q := by nlinarith
              omega)
        _ = c ^ k * c ^ ta := pow_add c k ta
    have h2_pad : n ^ b ≤ c ^ k * c ^ tb := by
      have hsq : s * q ≤ k := le_max_right 1 _
      calc n ^ b ≤ (c ^ q) ^ b := Nat.pow_le_pow_left hn_le_cq b
        _ = c ^ (q * b) := (pow_mul c q b).symm
        _ ≤ c ^ (k + tb) := Nat.pow_le_pow_right hc1 (by
              have : q * b ≤ s * q + sb * q := by nlinarith
              omega)
        _ = c ^ k * c ^ tb := pow_add c k tb
    have h3_pad : n ^ e ≤ c ^ k * c ^ tc := by
      have hsq : s * q ≤ k := le_max_right 1 _
      calc n ^ e ≤ (c ^ q) ^ e := Nat.pow_le_pow_left hn_le_cq e
        _ = c ^ (q * e) := (pow_mul c q e).symm
        _ ≤ c ^ (k + tc) := Nat.pow_le_pow_right hc1 (by
              have : q * e ≤ s * q + se * q := by nlinarith
              omega)
        _ = c ^ k * c ^ tc := pow_add c k tc
    obtain ⟨P, tspec, hll_s, htspec, hcost_nat, harith_nat⟩ :=
      exists_square_spec_padded F hc1 hd_pos hk1 (pow_pos (by omega) a)
        (pow_pos (by omega) b) (pow_pos (by omega) e) hrank hd_ge
        (ta := ta) (tb := tb) (tc := tc) h1_pad h2_pad h3_pad
    have hk_le_sq1 : k ≤ s * q + 1 := max_le (Nat.le_add_left 1 _) (Nat.le_succ _)
    obtain ⟨hmain_real, hfold1_real, hfold2_real⟩ :=
      lemma_5_5_real_bounds hc2 hd_pos hM_pos hε hn hq1 hω_ge2 hd_hi hcq1_le_n hq_log
        hk_le_sq1 hfold_exp1 hfold_exp2 hcore_exp
    set exp : ℝ := (M_exp : ℝ) * (omegaRank F + ε) / 2
    have harith_real : ((P.real.attach 0).execTreeArithOpCount tspec : ℝ) ≤
        C_const * (n : ℝ) ^ exp :=
      (Nat.cast_le.mpr harith_nat).trans hmain_real
    have hcost_real : ((P.real.attach 0).execTreeCost tspec : ℝ) ≤
        C_const * (n : ℝ) ^ exp := by
      have hmax : ((max (c * (c ^ k * c ^ k * c ^ (ta + tb)))
          (max (c * (c ^ k * c ^ k * c ^ (tb + tc)))
            (c ^ (ta + tb + tc) * ((3 * k + 1) * (d ^ k * (c * c))))) : ℕ) : ℝ) ≤
          C_const * (n : ℝ) ^ exp := by
        rw [Nat.cast_max, Nat.cast_max]; exact max_le hfold1_real (max_le hfold2_real hmain_real)
      exact (Nat.cast_le.mpr hcost_nat).trans hmax
    have hreal_cost : (P.real.cost : ℝ) ≤ C_const * (n : ℝ) ^ exp :=
      (Nat.cast_le.mpr (HyperTensorNetwork.netCost_le_execTreeCost hll_s htspec)).trans hcost_real
    exact ⟨P, tspec, hll_s, htspec, hreal_cost, hcost_real, harith_real⟩

end Papers.toc_v018a016
