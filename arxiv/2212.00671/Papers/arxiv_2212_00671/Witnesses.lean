module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Biswas, "Prasatul Matrix: A Direct
   Comparison Approach for Analyzing Evolutionary Optimization Algorithms", arXiv:2212.00671
   (v1), https://arxiv.org/abs/2212.00671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00671.Bounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Tightness and Mixed Non-Vacuity Witnesses

Sharpness witnesses and non-vacuity checks complementing `Papers.arxiv_2212_00671.Bounds` for
Theorem 1 (`bare_jrnl_main.tex:384-389`) in Anupam Biswas (`arXiv:2212.00671v1`):

1. **Open-endpoint asymptotic tightness** on finite search spaces with monotone trial lists:
   - $\inf DO = -1$ (`exists_directOptimality_lt_neg_one_add`),
   - $\sup DO = 1.5$ (`exists_directOptimality_gt_sub`),
   - $\sup DC = 1.5$ (`exists_directComparability_gt_sub`).
2. **Nontrivial mixed witness**: concrete `Fin 3` instance populating all three optimality
   levels (`Best`, `Average`, `Worst`) and attaining intermediate rational scores
   (`exists_mixed_three_trial_witness`).

## Main declarations

- `Papers.arxiv_2212_00671.exists_directOptimality_lt_neg_one_add`,
  `Papers.arxiv_2212_00671.exists_directOptimality_gt_sub`,
  `Papers.arxiv_2212_00671.exists_directComparability_gt_sub`,
  `Papers.arxiv_2212_00671.exists_mixed_three_trial_witness`.

## Source correspondence

From `bare_jrnl_main.tex` (`arXiv:2212.00671v1`):
- Section 2.4 Theorem (lines 384–389): tightness of the open endpoints of $(-1, 1.5)$ for $DO$
  and $[0, 1.5)$ for $DC$, and finite-domain non-vacuity across all three abstraction levels.

## Formalization Notes

None (see `README.md#formalization-notes` for `arXiv:2212.00671v1` notes on $DC \ge 0$).
-/

public section

namespace Papers.arxiv_2212_00671

open scoped BigOperators

section TightnessWitnesses

/-- Helper lemma: cardinality of `{i : Fin (k + k) | i.val < k}` is `k`. -/
private lemma card_filter_lt_add_self (k : ℕ) :
    (Finset.univ.filter fun i : Fin (k + k) ↦ i.val < k).card = k := by
  classical
  have heq :
      (Finset.univ.filter fun i : Fin (k + k) ↦ i.val < k) =
        (Finset.univ : Finset (Fin k)).map ⟨Fin.castAdd k, Fin.castAdd_injective k k⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Helper lemma: cardinality of `{i : Fin (k + k) | k ≤ i.val}` is `k`. -/
private lemma card_filter_ge_add_self (k : ℕ) :
    (Finset.univ.filter fun i : Fin (k + k) ↦ k ≤ i.val).card = k := by
  classical
  have heq :
      (Finset.univ.filter fun i : Fin (k + k) ↦ k ≤ i.val) =
        (Finset.univ : Finset (Fin k)).map ⟨Fin.natAdd k, Fin.natAdd_injective k k⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hi
      refine ⟨⟨i.val - k, ?_⟩, Fin.ext ?_⟩
      · omega
      · dsimp; omega
    · rintro ⟨j, rfl⟩
      simp
  rw [heq, Finset.card_map, Finset.card_fin]

/-- Helper membership characterization of `comparabilityLevel` by matching on `r : Fin 3`. -/
private lemma mem_comparabilityLevel_fin3 {n : ℕ} (p q : Fin n → ℝ) (i : Fin n) (r : Fin 3) :
    i ∈ comparabilityLevel p q r ↔
      (r = 0 ∧ p i < q i) ∨ (r = 1 ∧ p i = q i) ∨ (r = 2 ∧ q i < p i) := by
  fin_cases r <;> simp

/-- Helper membership characterization of `optimalityLevel` by matching on `s : Fin 3`. -/
private lemma mem_optimalityLevel_fin3 {n : ℕ} [NeZero n] (O : ℝ) (p q : Fin n → ℝ)
    (i : Fin n) (s : Fin 3) :
    i ∈ optimalityLevel O p q s ↔
      (s = 0 ∧ O ≤ p i ∧ p i ≤ universeBest p q) ∨
        (s = 1 ∧ universeBest p q < p i ∧ p i ≤ universeMean p q) ∨
        (s = 2 ∧ universeMean p q < p i ∧ p i ≤ universeWorst p q) := by
  fin_cases s <;> simp

/-- Tightness of the lower bound `-1` for Direct Optimality: for every `ε > 0`, there is a
finite search-space instance with monotone trial vectors such that `DO < -1 + ε`. -/
theorem exists_directOptimality_lt_neg_one_add {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n) (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (f : S → ℝ) (xp xq : Fin n → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        directOptimality (optima f) (f ∘ xp) (f ∘ xq) < -1 + ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  let m : ℕ := k + 1
  let big : ℝ := -1000 * ((m : ℝ) + 1)
  let f : Fin 4 → ℝ := ![big, 0, 1, 100]
  let xp : Fin (m + 1) → Fin 4 := fun i ↦ if i.val = 0 then 1 else 2
  let xq : Fin (m + 1) → Fin 4 := fun i ↦ if i.val = 0 then 0 else 3
  have hbig_neg : big < 0 := by
    dsimp [big]
    nlinarith [show (0 : ℝ) ≤ m by positivity]
  have hp_val : ∀ i : Fin (m + 1), (f ∘ xp) i = if i.val = 0 then 0 else 1 := fun i ↦ by
    dsimp [xp, f]
    split_ifs <;> rfl
  have hq_val : ∀ i : Fin (m + 1), (f ∘ xq) i = if i.val = 0 then big else 100 := fun i ↦ by
    dsimp [xq, f]
    split_ifs <;> rfl
  refine ⟨m + 1, inferInstance, Fin 4, inferInstance, inferInstance, f, xp, xq, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hp_val i, hp_val j]
    have hij' : i.val ≤ j.val := hij
    split_ifs <;> first | (norm_num; done) | omega
  · intro i j hij
    rw [hq_val i, hq_val j]
    have hij' : i.val ≤ j.val := hij
    split_ifs
    · exact le_rfl
    · linarith
    · omega
    · exact le_rfl
  · have hopt : optima f = big := by
      apply le_antisymm (optima_le f 0)
      rw [le_optima_iff]
      intro x
      fin_cases x <;> dsimp [f] <;> linarith
    have hub : universeBest (f ∘ xp) (f ∘ xq) = big := by
      apply le_antisymm
      · have h0 : (f ∘ xq) 0 = big := by rw [hq_val]; simp
        linarith [universeBest_le_right (f ∘ xp) (f ∘ xq) 0, h0]
      · rw [le_universeBest_iff]
        constructor
        · intro i; rw [hp_val i]; split_ifs <;> linarith
        · intro i; rw [hq_val i]; split_ifs <;> linarith
    have huw : universeWorst (f ∘ xp) (f ∘ xq) = 100 := by
      apply le_antisymm
      · rw [universeWorst_le_iff]
        constructor
        · intro i; rw [hp_val i]; split_ifs <;> norm_num
        · intro i; rw [hq_val i]; split_ifs <;> linarith
      · have h1 : (f ∘ xq) ⟨1, by omega⟩ = 100 := by rw [hq_val]; simp
        linarith [right_le_universeWorst (f ∘ xp) (f ∘ xq) ⟨1, by omega⟩, h1]
    have hsump : ∑ i : Fin (m + 1), (f ∘ xp) i = (m : ℝ) := by
      simp_rw [hp_val]
      rw [Fin.sum_univ_succ]
      simp
    have hsumq : ∑ i : Fin (m + 1), (f ∘ xq) i = big + 100 * (m : ℝ) := by
      simp_rw [hq_val]
      rw [Fin.sum_univ_succ]
      simp
      ring
    have hum : universeMean (f ∘ xp) (f ∘ xq) < 0 := by
      rw [universeMean_eq_div, hsump, hsumq]
      have hnum : (m : ℝ) + (big + 100 * (m : ℝ)) < 0 := by
        dsimp [big]
        nlinarith [show (0 : ℝ) ≤ m by positivity]
      have hden : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      exact div_neg_of_neg_of_pos hnum hden
    have hl02 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 2 = m := by
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 0 ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 2 = Finset.univ.erase (0 : Fin (m + 1)) := by
        ext i
        simp only [comparabilityLevel_zero, mem_comparabilityLevel1, optimalityLevel_two,
          mem_optimalityLevel3, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true,
          hp_val i, hq_val i, huw]
        by_cases hi : i.val = 0
        · have hi0 : i = 0 := Fin.ext hi
          rw [hi0]
          simp only [Fin.val_zero, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
          intro h; linarith
        · have hi0 : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
          simp only [hi, ↓reduceIte, hi0, ne_eq, not_false_eq_true, iff_true]
          refine ⟨by norm_num, by linarith, by norm_num⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel]
    have hl22 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 2 2 = 1 := by
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 2 ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 2 = {(0 : Fin (m + 1))} := by
        ext i
        simp only [comparabilityLevel_two, mem_comparabilityLevel3, optimalityLevel_two,
          mem_optimalityLevel3, Finset.mem_inter, Finset.mem_singleton, hp_val i, hq_val i, huw]
        by_cases hi : i.val = 0
        · have hi0 : i = 0 := Fin.ext hi
          simp [hi0, hbig_neg, hum]
        · have hi0 : i ≠ 0 := fun h ↦ hi (congrArg Fin.val h)
          simp [hi, hi0]
      rw [hset, Finset.card_singleton]
    have hl_zero : ∀ r s : Fin 3, ¬ (r = 0 ∧ s = 2) → ¬ (r = 2 ∧ s = 2) →
        prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) r s = 0 := by
      intro r s hrs1 hrs2
      rw [prasatulMatrix_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_inter, mem_comparabilityLevel_fin3, mem_optimalityLevel_fin3,
        hopt, hub, huw, hp_val i, hq_val i] at hi
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte] at hi
        fin_cases r <;> fin_cases s <;> simp at hrs1 hrs2 <;> simp_all <;> linarith
      · simp only [h0, ↓reduceIte] at hi
        fin_cases r <;> fin_cases s <;> simp at hrs1 hrs2 <;> simp_all <;> linarith
    have hL12 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 2 = 0 :=
      hl_zero 1 2 (by decide) (by decide)
    have hL00 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 0 = 0 :=
      hl_zero 0 0 (by decide) (by decide)
    have hL01 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 1 = 0 :=
      hl_zero 0 1 (by decide) (by decide)
    rw [directOptimality_apply, directOptimalityOfMatrix_apply, dOptimalityLevel_apply,
      dOptimalityLevel_apply, dOptimalityLevel_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, hL00, hL01, hl02, hL12, hl22]
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, mul_zero, add_zero, zero_sub]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiv : -((m : ℝ) / (1 + ((m : ℝ) + 1))) = -1 + 2 / ((m : ℝ) + 2) := by
      field_simp
      ring
    rw [hdiv]
    have h2 : 2 / ((m : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ hm_pos]
      have hk' : (2 / ε) * ε < (k : ℝ) * ε := mul_lt_mul_of_pos_right hk hε
      rw [div_mul_cancel₀ _ hε.ne'] at hk'
      nlinarith [show (m : ℝ) = (k : ℝ) + 1 by simp [m]]
    linarith

/-- Tightness of the upper bound `3/2` for Direct Optimality: for every `ε > 0`, there is a
finite search-space instance with monotone trial vectors such that `3 / 2 - ε < DO`. -/
theorem exists_directOptimality_gt_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n) (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (f : S → ℝ) (xp xq : Fin n → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        3 / 2 - ε < directOptimality (optima f) (f ∘ xp) (f ∘ xq) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (2 * ε))
  let m : ℕ := k + 1
  have hm_ne : NeZero (m + m) := ⟨by omega⟩
  let f : Fin 4 → ℝ := ![0, 1, 2, 10]
  let xp : Fin (m + m) → Fin 4 := fun i ↦ if i.val < m then 0 else 2
  let xq : Fin (m + m) → Fin 4 := fun i ↦ if i.val < m then 1 else 3
  have hp_val : ∀ i : Fin (m + m), (f ∘ xp) i = if i.val < m then 0 else 2 := fun i ↦ by
    dsimp [xp, f]
    split_ifs <;> rfl
  have hq_val : ∀ i : Fin (m + m), (f ∘ xq) i = if i.val < m then 1 else 10 := fun i ↦ by
    dsimp [xq, f]
    split_ifs <;> rfl
  refine ⟨m + m, hm_ne, Fin 4, inferInstance, inferInstance, f, xp, xq, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hp_val i, hp_val j]
    have hij' : i.val ≤ j.val := hij
    split_ifs <;> first | (norm_num; done) | omega
  · intro i j hij
    rw [hq_val i, hq_val j]
    have hij' : i.val ≤ j.val := hij
    split_ifs <;> first | (norm_num; done) | omega
  · have hopt : optima f = 0 := by
      apply le_antisymm (optima_le f 0)
      rw [le_optima_iff]
      intro x
      fin_cases x <;> norm_num [f]
    have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
      let i0 : Fin (m + m) := ⟨0, by omega⟩
      have h0 : (f ∘ xp) i0 = 0 := by rw [hp_val]; simp [i0, m]
      apply le_antisymm
      · linarith [universeBest_le_left (f ∘ xp) (f ∘ xq) i0, h0]
      · rw [le_universeBest_iff]
        constructor
        · intro i; rw [hp_val i]; split_ifs <;> norm_num
        · intro i; rw [hq_val i]; split_ifs <;> norm_num
    have huw : universeWorst (f ∘ xp) (f ∘ xq) = 10 := by
      let il : Fin (m + m) := ⟨m, by omega⟩
      have hl : (f ∘ xq) il = 10 := by rw [hq_val]; simp [il]
      apply le_antisymm
      · rw [universeWorst_le_iff]
        constructor
        · intro i; rw [hp_val i]; split_ifs <;> norm_num
        · intro i; rw [hq_val i]; split_ifs <;> norm_num
      · linarith [right_le_universeWorst (f ∘ xp) (f ∘ xq) il, hl]
    have hsump : ∑ i : Fin (m + m), (f ∘ xp) i = 2 * (m : ℝ) := by
      simp_rw [hp_val]
      rw [Fin.sum_univ_add]
      simp
      ring
    have hsumq : ∑ i : Fin (m + m), (f ∘ xq) i = 11 * (m : ℝ) := by
      simp_rw [hq_val]
      rw [Fin.sum_univ_add]
      simp
      ring
    have hum : universeMean (f ∘ xp) (f ∘ xq) = 13 / 4 := by
      rw [universeMean_eq_div, hsump, hsumq]
      push_cast
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hl00 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 0 = m := by
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 0 ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 0 =
          Finset.univ.filter fun i : Fin (m + m) ↦ i.val < m := by
        ext i
        simp only [comparabilityLevel_zero, mem_comparabilityLevel1, optimalityLevel_zero,
          mem_optimalityLevel1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          hopt, hub, hp_val i, hq_val i]
        by_cases hi : i.val < m <;> simp [hi]
      rw [hset, card_filter_lt_add_self]
    have hl01 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 1 = m := by
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 0 ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 1 =
          Finset.univ.filter fun i : Fin (m + m) ↦ m ≤ i.val := by
        ext i
        simp only [comparabilityLevel_zero, mem_comparabilityLevel1, optimalityLevel_one,
          mem_optimalityLevel2, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          hub, hum, hp_val i, hq_val i]
        by_cases hi : i.val < m
        · have hnot : ¬ (m ≤ i.val) := by omega
          simp [hi, hnot]
        · have hge : m ≤ i.val := by omega
          simp [hi, hge]
          norm_num
      rw [hset, card_filter_ge_add_self]
    have hl_zero : ∀ r s : Fin 3, ¬ (r = 0 ∧ s = 0) → ¬ (r = 0 ∧ s = 1) →
        prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) r s = 0 := by
      intro r s hrs1 hrs2
      rw [prasatulMatrix_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_inter, mem_comparabilityLevel_fin3, mem_optimalityLevel_fin3,
        hopt, hub, hum, huw, hp_val i, hq_val i] at hi
      by_cases hi0 : i.val < m
      · simp only [hi0, ↓reduceIte] at hi
        fin_cases r <;> fin_cases s <;> simp at hrs1 hrs2 <;> simp_all <;> norm_num at *
      · simp only [hi0, ↓reduceIte] at hi
        fin_cases r <;> fin_cases s <;> simp at hrs1 hrs2 <;> simp_all <;> norm_num at *
    have hL10 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 0 = 0 :=
      hl_zero 1 0 (by decide) (by decide)
    have hL20 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 2 0 = 0 :=
      hl_zero 2 0 (by decide) (by decide)
    have hL11 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 1 = 0 :=
      hl_zero 1 1 (by decide) (by decide)
    have hL21 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 2 1 = 0 :=
      hl_zero 2 1 (by decide) (by decide)
    have hL02 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 2 = 0 :=
      hl_zero 0 2 (by decide) (by decide)
    rw [directOptimality_apply, directOptimalityOfMatrix_apply, dOptimalityLevel_apply,
      dOptimalityLevel_apply, dOptimalityLevel_apply, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, hl00, hl01, hL02, hL10, hL20, hL11, hL21]
    simp only [Nat.cast_zero, zero_div, add_zero, sub_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcomb : (m : ℝ) / (1 + (m : ℝ)) + (1 / 2 : ℝ) * ((m : ℝ) / (1 + (m : ℝ))) =
        3 / 2 - 3 / (2 * ((m : ℝ) + 1)) := by
      field_simp
      ring
    rw [hcomb]
    have h3 : 3 / (2 * ((m : ℝ) + 1)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' : (3 / (2 * ε)) * (2 * ε) < (k : ℝ) * (2 * ε) :=
        mul_lt_mul_of_pos_right hk (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hk'
      nlinarith [show (m : ℝ) = (k : ℝ) + 1 by simp [m]]
    linarith

/-- Tightness of the upper bound `3/2` for Direct Comparability: for every `ε > 0`, there is a
finite search-space instance with monotone trial vectors such that `3 / 2 - ε < DC`. -/
theorem exists_directComparability_gt_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : NeZero n) (S : Type) (_ : Fintype S) (_ : Nonempty S)
      (f : S → ℝ) (xp xq : Fin n → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        3 / 2 - ε < directComparability (optima f) (f ∘ xp) (f ∘ xq) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / (2 * ε))
  let m : ℕ := k + 1
  have hm_ne : NeZero (m + m) := ⟨by omega⟩
  let f : Fin 2 → ℝ := ![0, 1]
  let xp : Fin (m + m) → Fin 2 := fun _ ↦ 0
  let xq : Fin (m + m) → Fin 2 := fun i ↦ if i.val < m then 0 else 1
  have hp_val : ∀ i : Fin (m + m), (f ∘ xp) i = 0 := fun _ ↦ rfl
  have hq_val : ∀ i : Fin (m + m), (f ∘ xq) i = if i.val < m then 0 else 1 := fun i ↦ by
    dsimp [xq, f]
    split_ifs <;> rfl
  refine ⟨m + m, hm_ne, Fin 2, inferInstance, inferInstance, f, xp, xq, monotone_const, ?_, ?_⟩
  · intro i j hij
    rw [hq_val i, hq_val j]
    have hij' : i.val ≤ j.val := hij
    split_ifs <;> first | (norm_num; done) | omega
  · have hopt : optima f = 0 := by
      apply le_antisymm (optima_le f 0)
      rw [le_optima_iff]
      intro x
      fin_cases x <;> norm_num [f]
    have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
      let i0 : Fin (m + m) := ⟨0, by omega⟩
      apply le_antisymm
      · linarith [universeBest_le_left (f ∘ xp) (f ∘ xq) i0, hp_val i0]
      · rw [le_universeBest_iff]
        constructor
        · intro i; rw [hp_val i]
        · intro i; rw [hq_val i]; split_ifs <;> norm_num
    have huw : universeWorst (f ∘ xp) (f ∘ xq) = 1 := by
      let il : Fin (m + m) := ⟨m, by omega⟩
      have hl : (f ∘ xq) il = 1 := by rw [hq_val]; simp [il]
      apply le_antisymm
      · rw [universeWorst_le_iff]
        constructor
        · intro i; rw [hp_val i]; norm_num
        · intro i; rw [hq_val i]; split_ifs <;> norm_num
      · linarith [right_le_universeWorst (f ∘ xp) (f ∘ xq) il, hl]
    have hsump : ∑ i : Fin (m + m), (f ∘ xp) i = 0 := by
      simp_rw [hp_val]
      simp
    have hsumq : ∑ i : Fin (m + m), (f ∘ xq) i = (m : ℝ) := by
      simp_rw [hq_val]
      rw [Fin.sum_univ_add]
      simp
    have hum : universeMean (f ∘ xp) (f ∘ xq) = 1 / 4 := by
      rw [universeMean_eq_div, hsump, hsumq]
      push_cast
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hl00 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 0 = m := by
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 0 ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 0 =
          Finset.univ.filter fun i : Fin (m + m) ↦ m ≤ i.val := by
        ext i
        simp only [comparabilityLevel_zero, mem_comparabilityLevel1, optimalityLevel_zero,
          mem_optimalityLevel1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          hopt, hub, hp_val i, hq_val i]
        by_cases hi : i.val < m
        · have hnot : ¬ (m ≤ i.val) := by omega
          simp [hi, hnot]
        · have hge : m ≤ i.val := by omega
          simp [hi, hge]
      rw [hset, card_filter_ge_add_self]
    have hl10 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 0 = m := by
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) 1 ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) 0 =
          Finset.univ.filter fun i : Fin (m + m) ↦ i.val < m := by
        ext i
        simp only [comparabilityLevel_one, mem_comparabilityLevel2, optimalityLevel_zero,
          mem_optimalityLevel1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          hopt, hub, hp_val i, hq_val i]
        by_cases hi : i.val < m <;> simp [hi]
      rw [hset, card_filter_lt_add_self]
    have hl_zero : ∀ r s : Fin 3, ¬ (r = 0 ∧ s = 0) → ¬ (r = 1 ∧ s = 0) →
        prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) r s = 0 := by
      intro r s hrs1 hrs2
      rw [prasatulMatrix_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Finset.mem_inter, mem_comparabilityLevel_fin3, mem_optimalityLevel_fin3,
        hopt, hub, hum, huw, hp_val i, hq_val i] at hi
      by_cases hi0 : i.val < m
      · simp only [hi0, ↓reduceIte] at hi
        fin_cases r <;> fin_cases s <;> simp at hrs1 hrs2 <;> simp_all; norm_num at *
      · simp only [hi0, ↓reduceIte] at hi
        fin_cases r <;> fin_cases s <;> simp at hrs1 hrs2 <;> simp_all <;> norm_num at *
    have hL01 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 1 = 0 :=
      hl_zero 0 1 (by decide) (by decide)
    have hL02 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 0 2 = 0 :=
      hl_zero 0 2 (by decide) (by decide)
    have hL11 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 1 = 0 :=
      hl_zero 1 1 (by decide) (by decide)
    have hL12 : prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) 1 2 = 0 :=
      hl_zero 1 2 (by decide) (by decide)
    rw [directComparability_eq_add, dComparabilityLevel_apply, dComparabilityLevel_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, hl00, hL01, hL02, hl10, hL11, hL12]
    simp only [Nat.cast_zero, add_zero]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcomb : (m : ℝ) / (1 + (m : ℝ)) + (1 / 2 : ℝ) * ((m : ℝ) / (1 + (m : ℝ))) =
        3 / 2 - 3 / (2 * ((m : ℝ) + 1)) := by
      field_simp
      ring
    rw [hcomb]
    have h3 : 3 / (2 * ((m : ℝ) + 1)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hk' : (3 / (2 * ε)) * (2 * ε) < (k : ℝ) * (2 * ε) :=
        mul_lt_mul_of_pos_right hk (by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at hk'
      nlinarith [show (m : ℝ) = (k : ℝ) + 1 by simp [m]]
    linarith

/-- Concrete `Fin 3` mixed non-vacuity witness with monotone trial solutions populating all
three optimality levels (`Best`, `Average`, `Worst`) and yielding nontrivial non-endpoint scores.
-/
theorem exists_mixed_three_trial_witness :
    ∃ (S : Type) (_ : Fintype S) (_ : Nonempty S) (f : S → ℝ) (xp xq : Fin 3 → S),
      Monotone (f ∘ xp) ∧ Monotone (f ∘ xq) ∧
        (prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq)) 0 0 = 1 ∧
        (prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq)) 1 1 = 1 ∧
        (prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq)) 2 2 = 1 ∧
        overallOptimality (optima f) (f ∘ xp) (f ∘ xq) = 1 / 6 ∧
        overallComparability (optima f) (f ∘ xp) (f ∘ xq) = 1 / 6 ∧
        overallTogether (optima f) (f ∘ xp) (f ∘ xq) = 2 / 3 := by
  let f : Fin 4 → ℝ := ![0, 2, 4, 6]
  let xp : Fin 3 → Fin 4 := ![0, 1, 3]
  let xq : Fin 3 → Fin 4 := ![1, 1, 2]
  refine ⟨Fin 4, inferInstance, inferInstance, f, xp, xq, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [f, xp]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [f, xq]
  · have hopt : optima f = 0 := by
      apply le_antisymm (optima_le f 0)
      rw [le_optima_iff]
      intro x; fin_cases x <;> norm_num [f]
    have hub : universeBest (f ∘ xp) (f ∘ xq) = 0 := by
      apply le_antisymm
      · linarith [universeBest_le_left (f ∘ xp) (f ∘ xq) 0, show (f ∘ xp) 0 = 0 from rfl]
      · rw [le_universeBest_iff]
        exact ⟨fun i ↦ by fin_cases i <;> norm_num [f, xp],
          fun i ↦ by fin_cases i <;> norm_num [f, xq]⟩
    have huw : universeWorst (f ∘ xp) (f ∘ xq) = 6 := by
      apply le_antisymm
      · rw [universeWorst_le_iff]
        exact ⟨fun i ↦ by fin_cases i <;> norm_num [f, xp],
          fun i ↦ by fin_cases i <;> norm_num [f, xq]⟩
      · linarith [left_le_universeWorst (f ∘ xp) (f ∘ xq) 2, show (f ∘ xp) 2 = 6 from rfl]
    have hum : universeMean (f ∘ xp) (f ∘ xq) = 8 / 3 := by
      rw [universeMean_eq_div, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [f, xp, xq]
    have hmat : ∀ i j : Fin 3,
        prasatulMatrix (optima f) (f ∘ xp) (f ∘ xq) i j = if i = j then 1 else 0 := by
      intro i j
      rw [prasatulMatrix_apply]
      have hset : comparabilityLevel (f ∘ xp) (f ∘ xq) i ∩
          optimalityLevel (optima f) (f ∘ xp) (f ∘ xq) j =
          Finset.univ.filter fun k : Fin 3 ↦ (i = j ∧ k = i) := by
        ext k
        rw [Finset.mem_inter, mem_comparabilityLevel_fin3, mem_optimalityLevel_fin3,
          hopt, hub, hum, huw, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [f, xp, xq] <;> norm_num
      rw [hset]
      fin_cases i <;> fin_cases j <;> decide
    simp only [hmat, ↓reduceIte, true_and, overallOptimality_apply, overallOptimalityOfMatrix_apply,
      kOptimalityLevel_apply, overallComparability_apply, overallComparabilityOfMatrix_apply,
      kComparabilityLevel_apply, overallTogether_apply, overallTogetherOfMatrix_apply,
      matrixTotal_apply, Fin.sum_univ_three]
    norm_num

end TightnessWitnesses

end Papers.arxiv_2212_00671
