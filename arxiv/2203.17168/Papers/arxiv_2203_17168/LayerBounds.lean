module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Leonardos, "Lower bounds for uniform
   read-once threshold formulae in the randomized decision tree model", arXiv:2203.17168,
   https://arxiv.org/abs/2203.17168. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17168.LayerMonotonicity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative lower bounds and exact values for `P(k, n)`

This module formalizes Lemma `lemma:p1n`, Lemma `lemma:bound` (including equality for `n = k + 1`
and the unexpected equality counterexample at `(k, n) = (8, 10)`), and the quantitative lower bound
`(n - k) / (2 * k) ≤ P(k, n)` with strictness for `1 < k < n - 1` (`arxiv.tex:746-778`).

## Main results

* `Papers.arxiv_2203_17168.layerThreshold_one`: Lemma `lemma:p1n` (`P(1, n) = (n - 1) / 2`).
* `Papers.arxiv_2203_17168.layerThreshold_step_le`, `layerThreshold_succ_eq`,
  `lemma_bound_strictness_counterexample`: Lemma `lemma:bound` and the `(8, 10)` equality witness.
* `Papers.arxiv_2203_17168.layerThreshold_ge_half_ratio`, `layerThreshold_gt_half_ratio`:
  Theorem and strictness remark at `arxiv.tex:762-778`.
-/

public section

namespace Papers.arxiv_2203_17168

open Cslib Finset
open scoped BigOperators

/-! ### Lemma `lemma:p1n` (`P(1, n) = (n - 1) / 2`) -/

/-- Exact closed form for `V_η(1, n)`: `min(0, (n - 1) / 2 - η)` for all `n ≥ 1` and `η ≥ 0`. -/
theorem bellmanV_one {η : ℝ} (hη : 0 ≤ η) :
    ∀ {n : ℕ}, 1 ≤ n → bellmanV η 1 n = min 0 (((n : ℝ) - 1) / 2 - η)
  | 0, hn => by omega
  | 1, _ => by
    rw [bellmanV_self hη 1]
    simp [min_eq_right (neg_nonpos.mpr hη)]
  | n + 2, _ => by
    have ih := bellmanV_one hη (n := n + 1) (by omega)
    rw [bellmanV_interior le_rfl (by omega : 1 ≤ n + 1), Nat.sub_self,
      bellmanV_zero_left, ih]
    rcases le_or_gt (((n + 1 : ℕ) : ℝ) - 1) (2 * η) with hle | hgt
    · have hmin : min 0 ((((n + 1 : ℕ) : ℝ) - 1) / 2 - η) = (((n + 1 : ℕ) : ℝ) - 1) / 2 - η :=
        min_eq_right (by linarith)
      rw [hmin]
      have heq :
          ((n + 2 - 1 : ℝ) / (n + 2 : ℝ)) * (1 + ((((n + 1 : ℕ) : ℝ) - 1) / 2 - η)) +
            ((1 : ℝ) / (n + 2 : ℝ)) * (-η + 0) =
          (((n + 2 : ℕ) : ℝ) - 1) / 2 - η := by
        have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hn2]
        ring
      push_cast at heq ⊢
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, heq]
    · have hmin : min 0 ((((n + 1 : ℕ) : ℝ) - 1) / 2 - η) = 0 := min_eq_left (by linarith)
      rw [hmin]
      have hpos1 : 0 < ((n + 2 - 1 : ℝ) / (n + 2 : ℝ)) * (1 + 0) +
          ((1 : ℝ) / (n + 2 : ℝ)) * (-η + 0) := by
        have hn2 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
        push_cast at hgt ⊢
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_pos (by linarith) hn2
      have hpos2 : 0 < (((n + 2 : ℕ) : ℝ) - 1) / 2 - η := by push_cast at hgt ⊢; linarith
      push_cast at hpos1 hpos2 ⊢
      rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
        min_eq_left hpos1.le, min_eq_left hpos2.le]

/-- **Lemma `lemma:p1n` (`arxiv.tex:746-760`)**: `P(1, n) = (n - 1) / 2` for every `n ≥ 1`. -/
theorem layerThreshold_one {n : ℕ} (hn : 1 ≤ n) :
    layerThreshold 1 n = ((n : ℝ) - 1) / 2 := by
  let η : ℝ := ((n : ℝ) - 1) / 2
  have hη : 0 ≤ η := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [η]; linarith
  have hzero : bellmanP η 1 n = 0 := by
    cases n with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        rw [bellmanP_self hη 1]; dsimp [η]; norm_num
      | succ m' =>
        rw [bellmanP_interior le_rfl (by omega : 1 ≤ m' + 1), Nat.sub_self, bellmanV_zero_left,
          bellmanV_one hη (by omega)]
        have hmin : min 0 ((((m' + 1 : ℕ) : ℝ) - 1) / 2 - η) =
            ((((m' + 1 : ℕ) : ℝ) - 1) / 2 - η) := by
          refine min_eq_right ?_
          dsimp [η]; push_cast; linarith
        rw [hmin]
        have hm2 : (m' + 2 : ℝ) ≠ 0 := by positivity
        dsimp [η]; push_cast; field_simp [hm2]; ring
  apply layerThreshold_eq_of_minLayerCost_eq_zero le_rfl hn
  rw [minLayerCost_eq_bellmanP η hn (by omega)]
  exact hzero

/-! ### Lemma `lemma:bound`, `(8, 10)` equality counterexample, and `arxiv.tex:762-778` -/

/-- **Lemma `lemma:bound` (`arxiv.tex:714-742`, inequality)**: for `1 < k < n`,
`((k - 1) / k) * P(k - 1, n - 1) ≤ P(k, n)`. -/
theorem layerThreshold_step_le {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    ((k - 1 : ℝ) / (k : ℝ)) * layerThreshold (k - 1) (n - 1) ≤ layerThreshold k n := by
  let η : ℝ := layerThreshold k n
  let η' : ℝ := ((k : ℝ) / (k - 1 : ℝ)) * η
  have hη_pos : 0 < η := layerThreshold_pos (by omega) hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < (k - 1 : ℝ) := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  suffices hle : layerThreshold (k - 1) (n - 1) ≤ η' by
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hkm1_pos.le hk_pos.le)
    have hcancel : ((k - 1 : ℝ) / (k : ℝ)) * η' = η := by
      dsimp [η']; field_simp [hk_pos.ne', hkm1_pos.ne']
    linarith
  -- Show `P_{η'}(k - 1, n - 1) ≤ 0` by coupling an optimal tree for `P_η(k, n - 1)`
  -- with `X_{k - 1, n - 2}`
  rw [← minLayerCost_le_zero_iff (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ n - 1),
    minLayerCost_eq_bellmanP _ (by omega) (by omega)]
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      -- Here `n = m' + 2`, `n - 1 = m' + 1`, `2 ≤ k ≤ m' + 1`
      have hP0 : bellmanP η k (m' + 2) = 0 := by
        have h := (minLayerCost_layerThreshold (k := k) (n := m' + 2) (by omega) (by omega)).1
        rwa [minLayerCost_eq_bellmanP η (by omega) (by omega)] at h
      -- Since `P(k, m'+2) < P(k-1, m'+1)`, `bellmanV η (k-1) (m'+1) = 0`
      have hV1_zero : bellmanV η (k - 1) (m' + 1) = 0 := by
        have hlt := layerThreshold_lt_pred hk2 hkn
        have hpos : 0 < bellmanP η (k - 1) (m' + 1) := by
          have := (zero_lt_minLayerCost_iff (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ m' + 1)
            η).mpr (by simpa [η] using hlt)
          rwa [minLayerCost_eq_bellmanP η (by omega) (by omega)] at this
        exact min_eq_left hpos.le
      -- From the Bellman equation at `(k, m'+2)`, `1 + bellmanV η k (m'+1) = k / (m'+2-k) * η`
      have hB := bellmanP_interior (η := η) (k := k) (n := m' + 1) (by omega) (by omega)
      rw [hP0, hV1_zero, add_zero] at hB
      -- Notice `bellmanP η k (m' + 1) ≤ 0` (otherwise `1 + 0` gives positive cost? Wait: `V ≤ P`!)
      -- Actually `1 + bellmanV η k (m' + 1) = k / (m'+2-k) * η` directly!
      have hsub_val :
          1 + bellmanV η k (m' + 1) = ((k : ℝ) / ((m' + 2 : ℝ) - k)) * η := by
        have hm2 : (m' + 2 : ℝ) ≠ 0 := by positivity
        have hnk : ((m' + 2 : ℝ) - k) ≠ 0 := by
          have : (k : ℝ) < (m' + 2 : ℝ) := by exact_mod_cast hkn
          linarith
        push_cast at hB
        field_simp [hm2, hnk] at hB ⊢
        linarith
      -- Now let `Q` achieve `bellmanV η k (m' + 1)` over `X_{k, m'+1}`.
      -- Coupling: insert a dummy `true` bit at a uniform position `j` into `x ∈ X_{k-1, m'}`!
      have hexQ : ∃ Q : DecisionTree (Fin (m' + 1)) Bool,
          layerTreeCost k (m' + 1) (by omega) η Q = bellmanV η k (m' + 1) := by
        by_cases hle0 : 0 ≤ bellmanP η k (m' + 1)
        · refine ⟨.leaf false, ?_⟩
          rw [layerTreeCost_eq_sum]
          simp [min_eq_left hle0]
        · obtain ⟨Q, _, hQ⟩ := exists_layerTreeCost_eq_bellmanP η (by omega : k ≤ m' + 1) (by omega)
          exact ⟨Q, hQ.trans (min_eq_right (not_le.mp hle0).le).symm⟩
      obtain ⟨Q, hQcost⟩ := hexQ
      -- Average `layerTreeCost (k - 1) m' _ η' (dropCoord j true Q)` over `j : Fin (m' + 1)`
      -- equals `layerTreeCost k (m' + 1) _ η Q`!
      have hcouple :
          (((m' + 1 : ℝ))⁻¹ *
            ∑ j : Fin (m' + 1),
              layerTreeCost (k - 1) m' (by omega) η' (dropCoord j true Q)) =
          layerTreeCost k (m' + 1) (by omega) η Q := by
        have hcm1_pos : (0 : ℝ) < ((m' + 1).choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k ≤ m' + 1)
        have hcm_pos : (0 : ℝ) < (m'.choose (k - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ m')
        have hid : k * (m' + 1).choose k = (m' + 1) * m'.choose (k - 1) := by
          have h2 := Nat.add_one_mul_choose_eq m' (k - 1)
          have hksub : k - 1 + 1 = k := by omega
          rw [hksub] at h2
          rw [Nat.mul_comm]
          exact h2.symm
        have hidR : (k : ℝ) * ((m' + 1).choose k : ℝ) =
            ((m' + 1 : ℝ)) * (m'.choose (k - 1) : ℝ) := by exact_mod_cast hid
        -- Rewrite each term in the sum over `j` using `detGenCost_dropCoord`
        have hsum_j :
            ∑ j : Fin (m' + 1),
              ∑ x ∈ BitString.weightLayer m' (k - 1),
                detGenCost (dropCoord j true Q) (layerCostFn η' m') x =
            ∑ y ∈ BitString.weightLayer (m' + 1) k,
              (k : ℝ) * detGenCost Q (layerCostFn η (m' + 1)) y := by
          have hstep (j : Fin (m' + 1)) :
              ∑ x ∈ BitString.weightLayer m' (k - 1),
                detGenCost (dropCoord j true Q) (layerCostFn η' m') x =
              ∑ y ∈ (BitString.weightLayer (m' + 1) k).filter (fun y ↦ y j = true),
                ∑ i ∈ (Q.queries y).erase j, layerCostFn η' (m' + 1) y i := by
            refine Finset.sum_bij (fun x _ ↦ j.insertNth true x) ?_ ?_ ?_ ?_
            · intro x hx
              rw [BitString.mem_weightLayer] at hx
              rw [Finset.mem_filter, BitString.mem_weightLayer]
              refine ⟨?_, Fin.insertNth_apply_same (α := fun _ ↦ Bool) j true x⟩
              rw [weight_insertNth, hx]; simp only [Bool.toNat_true]; omega
            · intro x₁ _ x₂ _ heq
              have := congrArg j.removeNth heq
              simpa [Fin.removeNth_insertNth] using this
            · intro y hy
              rw [Finset.mem_filter, BitString.mem_weightLayer] at hy
              refine ⟨j.removeNth y, ?_, ?_⟩
              · rw [BitString.mem_weightLayer]
                have hw := weight_insertNth j true (j.removeNth y)
                have hins : j.insertNth true (j.removeNth y) = y := by
                  ext i
                  by_cases hi : i = j
                  · subst hi; simp [hy.2]
                  · rw [← succAbove_dropIdx j i hi, Fin.insertNth_apply_succAbove,
                      Fin.removeNth_apply]
                rw [hins, hy.1] at hw
                simp only [Bool.toNat_true] at hw
                omega
              · ext i
                by_cases hi : i = j
                · subst hi; simp [hy.2]
                · rw [← succAbove_dropIdx j i hi, Fin.insertNth_apply_succAbove,
                    Fin.removeNth_apply]
            · intro x _
              exact detGenCost_dropCoord j true η' Q x
          simp_rw [hstep, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          rw [BitString.mem_weightLayer] at hy
          rw [← Finset.sum_filter]
          -- For fixed `y` of weight `k`, sum over the `k` coordinates `j` with `y j = true`
          -- of `∑ i ∈ (Q.queries y).erase j, layerCostFn η' y i`
          have hswap :
              ∑ j ∈ Finset.univ.filter (fun j : Fin (m' + 1) ↦ y j = true),
                ∑ i ∈ (Q.queries y).erase j, layerCostFn η' (m' + 1) y i =
              ∑ i ∈ Q.queries y,
                (if y i = true then (k - 1 : ℝ) * (-η') else (k : ℝ) * 1) := by
            have hrewrite :
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m' + 1) ↦ y j = true),
                  ∑ i ∈ (Q.queries y).erase j, layerCostFn η' (m' + 1) y i =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (m' + 1) ↦ y j = true),
                  ∑ i ∈ Q.queries y, if i = j then 0 else layerCostFn η' (m' + 1) y i := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext i; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
            rw [hrewrite, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            let T : Finset (Fin (m' + 1)) := Finset.univ.filter fun j ↦ y j = true
            have hTcard : T.card = k := hy
            cases hyi : y i with
            | false =>
              have hnot : i ∉ T := by simp [T, hyi]
              have hall :
                  ∀ j ∈ T, (if i = j then (0 : ℝ) else layerCostFn η' (m' + 1) y i) = 1 := by
                intro j hj
                have hne : i ≠ j := fun heq ↦ hnot (heq ▸ hj)
                simp [hne, hyi]
              rw [Finset.sum_congr rfl hall, Finset.sum_const, hTcard, nsmul_eq_mul]
              simp
            | true =>
              have hmem : i ∈ T := by simp [T, hyi]
              rw [← Finset.add_sum_erase _ _ hmem]
              simp only [↓reduceIte, zero_add]
              have hall : ∀ j ∈ T.erase i,
                  (if i = j then (0 : ℝ) else layerCostFn η' (m' + 1) y i) = -η' := by
                intro j hj
                have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
                simp [hne, hyi]
              rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_erase_of_mem hmem,
                hTcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          rw [hswap, detGenCost_eq_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          cases hyi : y i with
          | false => simp [hyi]
          | true =>
            simp only [layerCostFn_apply_true _ hyi, ↓reduceIte]
            dsimp [η']
            field_simp [hkm1_pos.ne']
        simp_rw [layerTreeCost_eq_sum]
        rw [← Finset.mul_sum, hsum_j, ← Finset.mul_sum]
        have hfac : ((m' + 1 : ℝ))⁻¹ * ((m'.choose (k - 1) : ℝ))⁻¹ * (k : ℝ) =
            (((m' + 1).choose k : ℝ))⁻¹ := by
          have hm1 : (m' + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hcm_pos.ne', hcm1_pos.ne']
          linarith
        rw [← mul_assoc, ← mul_assoc, hfac]
      -- Each `dropCoord j true Q` has cost `≥ bellmanV η' (k - 1) m'`
      have hV_le : bellmanV η' (k - 1) m' ≤ bellmanV η k (m' + 1) := by
        rw [← hQcost, ← hcouple]
        have havg_ge :
            ∑ _j : Fin (m' + 1), bellmanV η' (k - 1) m' ≤
              ∑ j : Fin (m' + 1),
                layerTreeCost (k - 1) m' (by omega) η' (dropCoord j true Q) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h := min_zero_minLayerCost_le_layerTreeCost η' (by omega : k - 1 ≤ m')
            (dropCoord j true Q)
          by_cases hm'0 : m' = 0
          · subst hm'0; omega
          · rwa [minLayerCost_eq_bellmanP η' (by omega) (by omega)] at h
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at havg_ge
        have hm1 : (0 : ℝ) < (m' + 1 : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left havg_ge (inv_nonneg.mpr hm1.le)
        push_cast at hmul
        rwa [← mul_assoc, inv_mul_cancel₀ hm1.ne', one_mul] at hmul
      -- Plug into Bellman equation for `bellmanP η' (k - 1) (m' + 1)`
      rw [Nat.add_sub_cancel, bellmanP_interior (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ m')]
      have hV_nonpos : bellmanV η' (k - 1 - 1) m' ≤ 0 := min_le_left _ _
      have hc0 : 0 ≤ (m' + 1 - (k - 1 : ℕ) : ℝ) / (m' + 1 : ℝ) := by
        have : ((k - 1 : ℕ) : ℝ) ≤ (m' + 1 : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ m' + 1)
        exact div_nonneg (by linarith) (by positivity)
      have hc1 : 0 ≤ ((k - 1 : ℕ) : ℝ) / (m' + 1 : ℝ) := by positivity
      have hstep :
          ((m' + 1 - (k - 1 : ℕ) : ℝ) / (m' + 1 : ℝ)) * (1 + bellmanV η' (k - 1) m') +
            (((k - 1 : ℕ) : ℝ) / (m' + 1 : ℝ)) * (-η' + bellmanV η' (k - 1 - 1) m') ≤
          ((m' + 1 - (k - 1 : ℕ) : ℝ) / (m' + 1 : ℝ)) * (1 + bellmanV η k (m' + 1)) +
            (((k - 1 : ℕ) : ℝ) / (m' + 1 : ℝ)) * (-η' + 0) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) hc0)
          (mul_le_mul_of_nonneg_left (by linarith) hc1)
      refine hstep.trans_eq ?_
      rw [hsub_val]
      have hcast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast1]
      have hm1 : (m' + 1 : ℝ) ≠ 0 := by positivity
      have hnk : ((m' + 2 : ℝ) - k) ≠ 0 := by
        have : (k : ℝ) < (m' + 2 : ℝ) := by exact_mod_cast hkn
        linarith
      dsimp [η']
      field_simp [hm1, hnk, hkm1_pos.ne']
      ring

/-- **Lemma `lemma:bound` (equality for `n = k + 1`)**: for every `k ≥ 1`,
`P(k, k + 1) = 1 / (2 * k)`. -/
theorem layerThreshold_succ_eq {k : ℕ} (hk1 : 1 ≤ k) :
    layerThreshold k (k + 1) = 1 / (2 * (k : ℝ)) := by
  let η : ℝ := 1 / (2 * (k : ℝ))
  have hη : 0 ≤ η := by positivity
  apply layerThreshold_eq_of_minLayerCost_eq_zero hk1 (by omega)
  rw [minLayerCost_eq_bellmanP η (by omega) (by omega), bellmanP_interior hk1 le_rfl]
  have h0 : bellmanV η k k = -(k : ℝ) * η := bellmanV_self hη k
  have h1 : bellmanV η (k - 1) k = 0 := by
    by_cases hk1' : k = 1
    · subst hk1'; simp
    · have hle : η ≤ layerThreshold (k - 1) k := by
        have hih := layerThreshold_succ_eq (k := k - 1) (by omega)
        have hkeq : k - 1 + 1 = k := by omega
        rw [hkeq] at hih
        rw [hih]
        have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < k - 1)
        have hkle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
        dsimp [η]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hge := (zero_le_minLayerCost_iff (by omega : 1 ≤ k - 1) (by omega : k - 1 ≤ k) η).mpr hle
      rw [minLayerCost_eq_bellmanP η (by omega) (by omega)] at hge
      exact min_eq_left hge
  rw [h0, h1]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
  dsimp [η]
  field_simp [hk_ne, hk1_ne]
  ring

/-- Equality in `lemma:bound` when `n = k + 1` (for `k ≥ 2`). -/
theorem layerThreshold_step_eq_of_succ {k : ℕ} (hk2 : 2 ≤ k) :
    ((k - 1 : ℝ) / (k : ℝ)) * layerThreshold (k - 1) k = layerThreshold k (k + 1) := by
  have h1 := layerThreshold_succ_eq (k := k - 1) (by omega)
  have hkeq : k - 1 + 1 = k := by omega
  rw [hkeq] at h1
  rw [h1, layerThreshold_succ_eq (by omega)]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [hcast]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    linarith
  field_simp [hk_ne, hkm1_ne]

/-- **Theorem (`arxiv.tex:762-777`)**: for `1 ≤ k < n`, `(n - k) / (2 * k) ≤ P(k, n)`. -/
theorem layerThreshold_ge_half_ratio :
    ∀ {k n : ℕ}, 1 ≤ k → k < n → ((n : ℝ) - k) / (2 * (k : ℝ)) ≤ layerThreshold k n
  | 0, _, hk1, _ => by omega
  | 1, n, _, hkn => by
    rw [layerThreshold_one (by omega)]
    push_cast
    ring_nf
    exact le_rfl
  | k + 2, n, _, hkn => by
    have ih := layerThreshold_ge_half_ratio (k := k + 1) (n := n - 1) (by omega) (by omega)
    have hstep := layerThreshold_step_le (k := k + 2) (n := n) (by omega) hkn
    have hmul : (((k + 2 : ℕ) - 1 : ℝ) / ((k + 2 : ℕ) : ℝ)) *
        ((((n - 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ))) ≤
        (((k + 2 : ℕ) - 1 : ℝ) / ((k + 2 : ℕ) : ℝ)) * layerThreshold (k + 1) (n - 1) :=
      mul_le_mul_of_nonneg_left ih (div_nonneg (by push_cast; linarith) (by positivity))
    refine le_trans ?_ (hmul.trans hstep)
    have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast_n]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hk1, hk2]
    ring_nf
    exact le_rfl

/-- **Counterexample for the strictness clause of Lemma `lemma:bound` (`arxiv.tex:716`)**:
at `(k, n) = (8, 10)` (where `n = k + 2 ≠ k + 1`), we have `P(7, 9) = 1 / 6` and
`P(8, 10) = 7 / 48`, so `((8 - 1) / 8) * P(7, 9) = P(8, 10)` holds with equality. -/
theorem lemma_bound_strictness_counterexample :
    layerThreshold 7 9 = 1 / 6 ∧
      layerThreshold 8 10 = 7 / 48 ∧
      ((8 - 1 : ℝ) / 8) * layerThreshold 7 9 = layerThreshold 8 10 := by
  have hV_zero {η : ℝ} {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (h : η ≤ layerThreshold k n) :
      bellmanV η k n = 0 := by
    have hge := (zero_le_minLayerCost_iff hk1 hkn η).mpr h
    rw [minLayerCost_eq_bellmanP η hkn (by omega)] at hge
    exact bellmanV_eq_zero_of_nonneg hge
  have hstep_succ (η : ℝ) (hη : 0 ≤ η) (k : ℕ) (hk1 : 1 ≤ k) :
      bellmanV η k (k + 1) =
        min 0 ((1 / ((k : ℝ) + 1)) * (1 - (k : ℝ) * η) +
          ((k : ℝ) / ((k : ℝ) + 1)) * (-η + bellmanV η (k - 1) k)) := by
    rw [bellmanV_interior hk1 le_rfl, bellmanV_self hη k]
    ring_nf
  have hP34 : layerThreshold 3 4 = 1 / 6 := by
    rw [layerThreshold_succ_eq (by omega)]; norm_num
  have h79 : layerThreshold 7 9 = 1 / 6 := by
    apply layerThreshold_eq_of_minLayerCost_eq_zero (by omega) (by omega)
    rw [minLayerCost_eq_bellmanP (1 / 6) (by omega) (by omega),
      bellmanP_interior (by omega : 1 ≤ 7) (by omega : 7 ≤ 8)]
    have hV68 : bellmanV (1 / 6) 6 8 = 0 := by
      refine hV_zero (by omega) (by omega) ?_
      have h := layerThreshold_ge_half_ratio (k := 6) (n := 8) (by omega) (by omega)
      linarith
    have hV34 : bellmanV (1 / 6) 3 4 = 0 := hV_zero (by omega) (by omega) (by rw [hP34])
    have hV45 : bellmanV (1 / 6) 4 5 = -(1 / 15) := by
      rw [hstep_succ (1 / 6) (by norm_num) 4 (by omega), show 4 - 1 = 3 from rfl, hV34]; norm_num
    have hV56 : bellmanV (1 / 6) 5 6 = -(1 / 6) := by
      rw [hstep_succ (1 / 6) (by norm_num) 5 (by omega), show 5 - 1 = 4 from rfl, hV45]; norm_num
    have hV67 : bellmanV (1 / 6) 6 7 = -(2 / 7) := by
      rw [hstep_succ (1 / 6) (by norm_num) 6 (by omega), show 6 - 1 = 5 from rfl, hV56]; norm_num
    have hV78 : bellmanV (1 / 6) 7 8 = -(5 / 12) := by
      rw [hstep_succ (1 / 6) (by norm_num) 7 (by omega), show 7 - 1 = 6 from rfl, hV67]; norm_num
    rw [show 7 - 1 = 6 from rfl, hV78, hV68]
    norm_num
  have h810 : layerThreshold 8 10 = 7 / 48 := by
    apply layerThreshold_eq_of_minLayerCost_eq_zero (by omega) (by omega)
    rw [minLayerCost_eq_bellmanP (7 / 48) (by omega) (by omega),
      bellmanP_interior (by omega : 1 ≤ 8) (by omega : 8 ≤ 9)]
    have hV79 : bellmanV (7 / 48) 7 9 = 0 := hV_zero (by omega) (by omega) (by rw [h79]; norm_num)
    have hV34 : bellmanV (7 / 48) 3 4 = 0 := hV_zero (by omega) (by omega) (by rw [hP34]; norm_num)
    have hV45 : bellmanV (7 / 48) 4 5 = -(1 / 30) := by
      rw [hstep_succ (7 / 48) (by norm_num) 4 (by omega), show 4 - 1 = 3 from rfl, hV34]; norm_num
    have hV56 : bellmanV (7 / 48) 5 6 = -(5 / 48) := by
      rw [hstep_succ (7 / 48) (by norm_num) 5 (by omega), show 5 - 1 = 4 from rfl, hV45]; norm_num
    have hV67 : bellmanV (7 / 48) 6 7 = -(11 / 56) := by
      rw [hstep_succ (7 / 48) (by norm_num) 6 (by omega), show 6 - 1 = 5 from rfl, hV56]; norm_num
    have hV78 : bellmanV (7 / 48) 7 8 = -(29 / 96) := by
      rw [hstep_succ (7 / 48) (by norm_num) 7 (by omega), show 7 - 1 = 6 from rfl, hV67]; norm_num
    have hV89 : bellmanV (7 / 48) 8 9 = -(5 / 12) := by
      rw [hstep_succ (7 / 48) (by norm_num) 8 (by omega), show 8 - 1 = 7 from rfl, hV78]; norm_num
    rw [show 8 - 1 = 7 from rfl, hV89, hV79]
    norm_num
  refine ⟨h79, h810, ?_⟩
  rw [h79, h810]
  norm_num

/-- Strictness at `k = 2, m ≥ 4`: `(m - 2) / 4 < P(2, m)`. -/
theorem layerThreshold_two_gt {m : ℕ} (hm : 4 ≤ m) :
    ((m : ℝ) - 2) / 4 < layerThreshold 2 m := by
  let η : ℝ := ((m : ℝ) - 2) / 4
  have hη : 0 < η := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [η]; linarith
  rw [← zero_lt_minLayerCost_iff (by omega : 1 ≤ 2) (by omega : 2 ≤ m),
    minLayerCost_eq_bellmanP η (by omega) (by omega)]
  let F (r : ℕ) : ℝ := ((r : ℝ) * ((r : ℝ) - 1) / 2) * bellmanP η 2 r
  let g (r : ℕ) : ℝ := ((r : ℝ) - 2) / 2 - η + min 0 (((r : ℝ) - 2) / 2 - η)
  let step (r : ℕ) : ℝ := ((r : ℝ) - 1) * g r
  have hF2 : F 2 = -2 * η := by
    dsimp [F]
    rw [bellmanP_self hη.le 2]
    norm_num
  have hF_rec : ∀ r : ℕ, 2 ≤ r → F (r + 1) = min 0 (F r) + step (r + 1) := by
    intro r hr
    dsimp [F, step, g]
    rw [bellmanP_interior (by omega : 1 ≤ 2) hr]
    have h1 := bellmanV_one hη.le (n := r) (by omega)
    rw [show 2 - 1 = 1 by rfl, h1]
    have hfac_pos : 0 < (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hmin_mul : ((r : ℝ) * ((r : ℝ) - 1) / 2) * bellmanV η 2 r =
        min 0 (((r : ℝ) * ((r : ℝ) - 1) / 2) * bellmanP η 2 r) :=
      mul_bellmanV_of_nonneg hfac_pos.le η 2 r
    have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    rw [← hmin_mul, show (r : ℝ) + 1 - 2 = (r : ℝ) - 1 by ring]
    field_simp [hr1]
    ring
  let a : ℕ := (m + 2) / 2
  have ha_ge : 3 ≤ a := by dsimp [a]; omega
  have ha_lt : a < m := by dsimp [a]; omega
  -- For `2 ≤ r ≤ a`, `F r = r * (r - 1) * (r - 2) / 3 - r * (r - 1) * η < 0`
  have hF_le_a : ∀ r : ℕ, 2 ≤ r → r ≤ a →
      F r = (r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) / 3 - (r : ℝ) * ((r : ℝ) - 1) * η ∧
        F r < 0 := by
    intro r hr hra
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr2 : r = 1
      · subst hr2
        refine ⟨by rw [hF2]; norm_num, by linarith⟩
      · have hr_ge : 2 ≤ r := by omega
        obtain ⟨hFeq, hFneg⟩ := ih hr_ge (by omega)
        have hstep_eq : step (r + 1) =
            (r : ℝ) * ((r : ℝ) - 1) - 2 * (r : ℝ) * η := by
          have hle : (((r + 1 : ℕ) : ℝ) - 2) / 2 - η ≤ 0 := by
            have h2a : 2 * (r + 1) ≤ m + 2 := by dsimp [a] at hra; omega
            have h2aR : 2 * ((r : ℝ) + 1) ≤ (m : ℝ) + 2 := by exact_mod_cast h2a
            dsimp [η]; push_cast; linarith
          dsimp [step, g]
          rw [min_eq_right hle]
          push_cast; ring
        have hstep_nonpos : step (r + 1) ≤ 0 := by
          rw [hstep_eq]
          have h2a : 2 * (r + 1) ≤ m + 2 := by dsimp [a] at hra; omega
          have h2aR : 2 * ((r : ℝ) + 1) ≤ (m : ℝ) + 2 := by exact_mod_cast h2a
          have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := by positivity
          dsimp [η]; nlinarith
        rw [hF_rec r hr_ge, min_eq_right hFneg.le, hFeq, hstep_eq]
        refine ⟨by push_cast; ring, by linarith⟩
  -- For `a < r ≤ m`, `step r = (r - 1) * ((r - 2) / 2 - η) > 0`
  have hstep_gt_a : ∀ r : ℕ, a < r →
      step r = ((r : ℝ) - 1) * (((r : ℝ) - 2) / 2 - η) ∧ 0 < step r := by
    intro r hr
    have hgt : 0 < ((r : ℝ) - 2) / 2 - η := by
      have h2r : m + 2 < 2 * r := by dsimp [a] at hr; omega
      have h2rR : (m : ℝ) + 2 < 2 * (r : ℝ) := by exact_mod_cast h2r
      dsimp [η]; linarith
    have hr1 : 0 < (r : ℝ) - 1 := by
      have : (3 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 3 < r)
      linarith
    dsimp [step, g]
    rw [min_eq_left hgt.le, add_zero]
    exact ⟨rfl, mul_pos hr1 hgt⟩
  -- For every `r ≥ a`, either `F r > 0` or `F r ≥ closed form`
  let G (r : ℕ) : ℝ :=
    ((r : ℝ) * ((r : ℝ) - 1) * ((r : ℝ) - 2) + (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2)) / 6 -
      ((r : ℝ) * ((r : ℝ) - 1) + (a : ℝ) * ((a : ℝ) - 1)) / 2 * η
  have hF_ge_G : ∀ r : ℕ, a ≤ r → 0 < F r ∨ G r ≤ F r := by
    intro r hra
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hreq : r + 1 = a
      · rw [hreq]
        right
        rw [(hF_le_a a (by omega) le_rfl).1]
        dsimp [G]
        ring_nf
        exact le_rfl
      · have hra' : a ≤ r := by omega
        obtain ⟨hstepeq, hsteppos⟩ := hstep_gt_a (r + 1) (by omega)
        rw [hF_rec r (by omega)]
        rcases ih hra' with hpos | hle
        · left
          rw [min_eq_left hpos.le, zero_add]
          exact hsteppos
        · rcases le_or_gt 0 (F r) with hge0 | hlt0
          · left
            rw [min_eq_left hge0, zero_add]
            exact hsteppos
          · right
            rw [min_eq_right hlt0.le, hstepeq]
            have hGstep : G (r + 1) = G r + (((r + 1 : ℕ) : ℝ) - 1) *
                ((((r + 1 : ℕ) : ℝ) - 2) / 2 - η) := by
              dsimp [G]; push_cast; ring
            rw [hGstep]
            linarith
  have hGm_pos : 0 < G m := by
    have h24 : 24 * G m =
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) +
          (a : ℝ) * ((a : ℝ) - 1) * (4 * (a : ℝ) - 3 * (m : ℝ) - 2) := by
      dsimp [G, η]; ring
    have hpos24 : 0 < 24 * G m := by
      rw [h24]
      rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hmt : m = 2 * t := by omega
        have hat : a = t + 1 := by dsimp [a]; omega
        have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
        rw [hmt, hat]
        push_cast
        have hfac : (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) * (2 * (t : ℝ) - 2) +
            ((t : ℝ) + 1) * ((t : ℝ) + 1 - 1) * (4 * ((t : ℝ) + 1) - 3 * (2 * (t : ℝ)) - 2) =
            6 * (t : ℝ) * ((t : ℝ) - 1) ^ 2 := by ring
        rw [hfac]
        nlinarith
      · have hat : a = t + 1 := by dsimp [a]; omega
        have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 2 ≤ t)
        rw [ht, hat]
        push_cast
        have hfac : (2 * (t : ℝ) + 1) * (2 * (t : ℝ) + 1 - 1) * (2 * (t : ℝ) + 1 - 2) +
            ((t : ℝ) + 1) * ((t : ℝ) + 1 - 1) *
              (4 * ((t : ℝ) + 1) - 3 * (2 * (t : ℝ) + 1) - 2) =
            3 * (t : ℝ) * (2 * (t : ℝ) + 1) * ((t : ℝ) - 1) := by ring
        rw [hfac]
        exact mul_pos (by positivity : 0 < 3 * (t : ℝ) * (2 * (t : ℝ) + 1)) (by linarith)
    linarith
  have hFm_pos : 0 < F m := by
    rcases hF_ge_G m ha_lt.le with hpos | hge
    · exact hpos
    · exact hGm_pos.trans_le hge
  have hfac_pos : 0 < (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  dsimp [F] at hFm_pos
  nlinarith

/-- **Remark at `arxiv.tex:778`**: for `1 < k < n - 1`, `(n - k) / (2 * k) < P(k, n)` strictly. -/
theorem layerThreshold_gt_half_ratio {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 < n) :
    ((n : ℝ) - k) / (2 * (k : ℝ)) < layerThreshold k n := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero =>
        have h := layerThreshold_two_gt (m := n) (by omega)
        norm_num at h ⊢
        exact h
      | succ k'' =>
        have hih := ih (n := n - 1) (by omega) (by omega)
        have hstep := layerThreshold_step_le (k := k'' + 3) (n := n) (by omega) (by omega)
        have hc : 0 < (((k'' + 3 : ℕ) - 1 : ℝ) / ((k'' + 3 : ℕ) : ℝ)) :=
          div_pos (by push_cast; linarith) (by positivity)
        have hmul := mul_lt_mul_of_pos_left hih hc
        refine lt_of_eq_of_lt ?_ (hmul.trans_le hstep)
        have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast_n]
        have hk1 : ((k'' : ℝ) + 2) ≠ 0 := by positivity
        have hk2' : ((k'' : ℝ) + 3) ≠ 0 := by positivity
        push_cast
        field_simp [hk1, hk2']
        ring

end Papers.arxiv_2203_17168
