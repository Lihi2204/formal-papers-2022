module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00083.FullGreedy

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3a: Effective Parameter Ranges for the Robust Construction (`arXiv:2212.00083`)

Formalizes the effective parameter intervals and re-proved propositions from Section 3.3
(`greedy.tex:628-751`):
* `IsRobustRange`: predicate asserting that `P : FullParams n` lies in the Section 3.3 post-
  perturbation intervals (`r(i) ∈ [2^{7(i-1)+4}, 2^{7(i-1)+6}]`,
  `c(i) ∈ [2^{7(i-1)+1}, 2^{7(i-1)+3}]`, `ε ∈ [2^{-100n}, 2^{-100n+2}]`,
  `δ_j ∈ [2j/(4n^2), (2j+1)/(4n^2)]`, `p_j ∈ [n^{-(4j+3)}, n^{-(4j+1)}]`,
  `α ∈ [n^{-1000n-2}, n^{-1000n}]`).
* `robustRange_good`: every `P` satisfying `IsRobustRange P` for `n ≥ 17` satisfies
  `FullGoodParams P` (`customprop:rewcost`, `customprop:cost`, `customprop:action1`).
* Compiling Case-1 witnesses:
  - `robust_literal_perturbation_exceeds_q`: literal radius `1 / (8 * n ^ 2)` in
    `thm:robustconstruction` (`greedy.tex:759`) exceeds the `1 / (1000 * n ^ 2)` margin of
    `q_ℓ = 1 / n + 1 / (1000 * n ^ 2)` (`greedy.tex:621`).
  - `robust_literal_action1_typo`: literal `4 / n^2` typo in `eq:appealaj1` (`greedy.tex:729`)
    vs. the true `δ_{j_1} - δ_j ≥ 1 / (4 * n^2)` (making `n ≥ 17` sharp).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Exact geometric-sum upper bound for Section 3.3 rewards:
`∑_{j < k} 2^{7j + 6} ≤ 2^{7k} - 1`. -/
theorem robust_sum_r_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ (7 * j + 6) ≤ (2 : ℝ) ^ (7 * k) - 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (2 : ℝ) ^ (7 * m + 6) = 64 * (2 : ℝ) ^ (7 * m) := by
      rw [pow_add]; norm_num; ring
    have h2 : (2 : ℝ) ^ (7 * (m + 1)) = 128 * (2 : ℝ) ^ (7 * m) := by
      rw [show 7 * (m + 1) = 7 * m + 7 by omega, pow_add]; norm_num; ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (7 * m) := by positivity
    rw [h1, h2]; linarith

/-- Case-1 witness (`greedy.tex:759` vs `greedy.tex:621`): literal perturbation radius
`1 / (8 * n^2)` in `thm:robustconstruction` exceeds the `1 / (1000 * n^2)` margin of
`q_ℓ = 1 / n + 1 / (1000 * n^2)`, pushing `q_ℓ - σ` strictly below `1 / n` for every `n ≥ 1`. -/
theorem robust_literal_perturbation_exceeds_q {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2)) - 1 / (8 * (n : ℝ) ^ 2) < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : (1 : ℝ) / (1000 * (n : ℝ) ^ 2) < 1 / (8 * (n : ℝ) ^ 2) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
  linarith

/-- Case-1 witness (`greedy.tex:729`): in `eq:appealaj1`, `δ_{j_1} - δ_j ≥ 1 / (4 * n^2)` (not
`4 / n^2`), so for `n = 16` the upper bound `4 / n^{4 j_1 + 6}` equals the lower bound
`1 / (4 * n^{4 j_1 + 5})`; `n ≥ 17` gives strict separation. -/
theorem robust_literal_action1_typo (j1 : ℕ) :
    (4 : ℝ) / (16 : ℝ) ^ (4 * j1 + 6) = 1 / (4 * (16 : ℝ) ^ (4 * j1 + 5)) := by
  rw [show 4 * j1 + 6 = (4 * j1 + 5) + 1 by omega, pow_succ]
  field_simp; ring

/-- Predicate asserting that `P : FullParams n` lies in the Section 3.3 effective parameter
intervals (`greedy.tex:628-643`). -/
@[expose] def IsRobustRange {n : ℕ} (P : FullParams n) : Prop :=
  (∀ i : Fin n, (2 : ℝ) ^ (7 * i.val + 4) ≤ P.r i ∧ P.r i ≤ (2 : ℝ) ^ (7 * i.val + 6)) ∧
  (∀ hn : 0 < n, P.c ⟨0, hn⟩ = 0) ∧
  (∀ i : Fin n, 0 < i.val →
    (2 : ℝ) ^ (7 * i.val + 1) ≤ P.c i ∧ P.c i ≤ (2 : ℝ) ^ (7 * i.val + 3)) ∧
  P.εMax = (2 : ℝ) ^ (-(100 * (n : ℤ)) + 2) ∧
  (∀ i : Fin n, (2 : ℝ) ^ (-(100 * (n : ℤ))) ≤ P.εc i ∧ P.εc i ≤ P.εMax) ∧
  (∀ i : Fin n, (2 : ℝ) ^ (-(100 * (n : ℤ))) ≤ P.εd i ∧ P.εd i ≤ P.εMax) ∧
  ((2 : ℝ) ^ (-(100 * (n : ℤ))) ≤ P.εcTop ∧ P.εcTop ≤ P.εMax) ∧
  ((2 : ℝ) ^ (-(100 * (n : ℤ))) ≤ P.εdTop ∧ P.εdTop ≤ P.εMax) ∧
  P.δMax = 4 / (n : ℝ) ∧
  (∀ i : Fin n, P.δ i 0 = 0) ∧
  (∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val →
    (2 * (j.val : ℝ)) / (4 * (n : ℝ) ^ 2) ≤ P.δ i j ∧
    P.δ i j ≤ (2 * (j.val : ℝ) + 1) / (4 * (n : ℝ) ^ 2)) ∧
  (∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val →
    ((n : ℝ) ^ (4 * j.val + 3))⁻¹ ≤ P.p i j ∧ P.p i j ≤ ((n : ℝ) ^ (4 * j.val + 1))⁻¹) ∧
  (∀ i : Fin n, ((n : ℝ) ^ (1000 * n + 2))⁻¹ ≤ P.α i ∧ P.α i ≤ ((n : ℝ) ^ (1000 * n))⁻¹)

/-- **Section 3.3 (`customprop:rewcost`, `customprop:cost`, `customprop:action1`)**:
every `P` satisfying `IsRobustRange P` for `n ≥ 17` satisfies `FullGoodParams P`. -/
theorem robustRange_good {n : ℕ} (hn : 17 ≤ n) {P : FullParams n} (hR : IsRobustRange P) :
    FullGoodParams P := by
  obtain ⟨hr, hc0, hc, hεM, hεc, hεd, hεcT, hεdT, hδM, hδ0, hδ, hp, hα⟩ := hR
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum_r : ∀ i : Fin n, ∑ j ∈ Finset.univ.filter (· < i), P.r j ≤
    (2 : ℝ) ^ (7 * i.val) - 1 := by
    intro i
    calc ∑ j ∈ Finset.univ.filter (· < i), P.r j
        ≤ ∑ j ∈ Finset.univ.filter (· < i), (2 : ℝ) ^ (7 * j.val + 6) :=
          Finset.sum_le_sum fun j _ ↦ (hr j).2
      _ = ∑ j ∈ Finset.range i.val, (2 : ℝ) ^ (7 * j + 6) := by
          refine Finset.sum_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_range.mpr (by simpa using hj))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            (fun _ _ ↦ rfl)
      _ ≤ (2 : ℝ) ^ (7 * i.val) - 1 := robust_sum_r_le i.val
  have hεMax_lt : 2 * (n : ℝ) * P.εMax < 1 / 2 := by
    rw [hεM]
    have h1 : (2 : ℝ) ^ (-(100 * (n : ℤ)) + 2) = 4 * (2 : ℝ)⁻¹ ^ (100 * n) := by
      rw [zpow_add₀ (by norm_num), zpow_neg, show (100 * (n : ℤ)) = ((100 * n : ℕ) : ℤ) by
        push_cast; rfl, zpow_natCast, inv_pow]
      norm_num; ring
    rw [h1]
    have h2 : (16 * (n : ℝ)) < (2 : ℝ) ^ (100 * n) := by
      have hnat : 16 * n < 2 ^ (100 * n) := by
        have := Nat.lt_two_pow_self (n := 100 * n); omega
      exact_mod_cast hnat
    have h3 : (0 : ℝ) < (2 : ℝ) ^ (100 * n) := by positivity
    rw [inv_pow, ← div_eq_mul_inv]
    have hmul : 2 * (n : ℝ) * (4 / (2 : ℝ) ^ (100 * n)) = (8 * (n : ℝ)) / (2 : ℝ) ^ (100 * n) := by
      ring
    rw [hmul, div_lt_iff₀ h3]; linarith
  have hsmall : P.δMax + 2 * (n : ℝ) * P.εMax < 1 := by
    rw [hδM]
    have h1 : (4 : ℝ) / (n : ℝ) < 1 / 2 := by rw [div_lt_iff₀ hn_pos]; linarith
    linarith
  have hrc_ge : ∀ i : Fin n, 8 * (2 : ℝ) ^ (7 * i.val) ≤ P.r i - P.c i := by
    intro i
    have hr_lo := (hr i).1
    have h4 : (2 : ℝ) ^ (7 * i.val + 4) = 16 * (2 : ℝ) ^ (7 * i.val) := by
      rw [pow_add]; norm_num; ring
    have h3 : (2 : ℝ) ^ (7 * i.val + 3) = 8 * (2 : ℝ) ^ (7 * i.val) := by
      rw [pow_add]; norm_num; ring
    rw [h4] at hr_lo
    by_cases hi0 : 0 < i.val
    · have hc_hi := (hc i hi0).2; rw [h3] at hc_hi; linarith
    · have hn0 : 0 < n := by omega
      have hi_eq : i = ⟨0, hn0⟩ := Fin.ext (by simp; omega)
      rw [hi_eq] at hr_lo ⊢
      rw [hc0 hn0]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (7 * (⟨0, hn0⟩ : Fin n).val) := by positivity
      linarith
  have hsum_all_lt : ∀ i : Fin n,
      P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k < (2 : ℝ) ^ (7 * n) := by
    intro i
    have hsub : insert i (Finset.univ.filter (i < ·)) ⊆ Finset.univ := Finset.subset_univ _
    have hinm : i ∉ Finset.univ.filter (i < ·) := by simp
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      le_trans (by positivity) (hr k).1
    rw [Finset.sum_insert hinm] at h1
    have h2 : ∑ k : Fin n, P.r k ≤ (2 : ℝ) ^ (7 * n) - 1 := by
      calc ∑ k : Fin n, P.r k
          ≤ ∑ k : Fin n, (2 : ℝ) ^ (7 * k.val + 6) := Finset.sum_le_sum fun k _ ↦ (hr k).2
        _ = ∑ k ∈ Finset.range n, (2 : ℝ) ^ (7 * k + 6) := by
            refine Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        _ ≤ (2 : ℝ) ^ (7 * n) - 1 := robust_sum_r_le n
    linarith
  have hα_prod_lt : ∀ i : Fin n,
      P.α i * (P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k) < ((n : ℝ) ^ (993 * n))⁻¹ := by
    intro i
    have h2n : (2 : ℝ) ^ (7 * n) < (n : ℝ) ^ (7 * n) :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by omega)
    have hsum_pos : 0 < P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k :=
      lt_of_lt_of_le (by positivity) (le_add_of_le_of_nonneg (hr i).1
        (Finset.sum_nonneg fun k _ ↦ le_trans (by positivity) (hr k).1))
    calc P.α i * (P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k)
        < ((n : ℝ) ^ (1000 * n))⁻¹ * (n : ℝ) ^ (7 * n) := by
          have h1 := mul_le_mul_of_nonneg_right (hα i).2 hsum_pos.le
          have h2 := mul_lt_mul_of_pos_left (lt_trans (hsum_all_lt i) h2n)
            (by positivity : (0 : ℝ) < ((n : ℝ) ^ (1000 * n))⁻¹)
          exact lt_of_le_of_lt h1 h2
      _ = ((n : ℝ) ^ (993 * n))⁻¹ := by
          have hsplit : 1000 * n = 993 * n + 7 * n := by omega
          rw [hsplit, pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  have hδ_diff : ∀ (i : Fin n) (j j1 : Fin (fullGadgetCount i.val + 1)),
      j < j1 → 1 / (4 * (n : ℝ) ^ 2) ≤ P.δ i j1 - P.δ i j := by
    intro i j j1 hlt
    have hj1pos : 0 < j1.val := by have : j.val < j1.val := hlt; omega
    have h1 := (hδ i j1 hj1pos).1
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0, hδ0 i, sub_zero]
      have hj1r : (1 : ℝ) ≤ (j1.val : ℝ) := by exact_mod_cast hj1pos
      have hle : (1 : ℝ) / (4 * (n : ℝ) ^ 2) ≤ (2 * (j1.val : ℝ)) / (4 * (n : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    · have h2 := (hδ i j (Nat.pos_of_ne_zero hj0)).2
      have hlt_r : (j.val : ℝ) + 1 ≤ (j1.val : ℝ) := by
        exact_mod_cast (show j.val + 1 ≤ j1.val from hlt)
      have hsub : (1 : ℝ) / (4 * (n : ℝ) ^ 2) ≤
          (2 * (j1.val : ℝ)) / (4 * (n : ℝ) ^ 2) - (2 * (j.val : ℝ) + 1) / (4 * (n : ℝ) ^ 2) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
  have hδ_le_aux : ∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), P.δ i j ≤ 4 / (n : ℝ) := by
    intro i j
    by_cases hj : j.val = 0
    · rw [show j = 0 from Fin.ext hj, hδ0 i]; positivity
    · have h1 := (hδ i j (Nat.pos_of_ne_zero hj)).2
      have hj_ub : (j.val : ℝ) ≤ 6 * (n : ℝ) + 3 := by
        exact_mod_cast (show j.val ≤ 6 * n + 3 by
          have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega)
      have h2 : (2 * (j.val : ℝ) + 1) / (4 * (n : ℝ) ^ 2) ≤ 4 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      exact le_trans h1 h2
  refine
    { hr_pos := fun i ↦ lt_of_lt_of_le (by positivity) (hr i).1
      hc_zero := hc0
      hc_pos := fun i hi ↦ lt_of_lt_of_le (by positivity) (hc i hi).1
      hεMax_pos := by rw [hεM]; exact zpow_pos (by norm_num) _
      hεc_pos := fun i ↦ lt_of_lt_of_le (zpow_pos (by norm_num) _) (hεc i).1
      hεc_le := fun i ↦ (hεc i).2
      hεd_pos := fun i ↦ lt_of_lt_of_le (zpow_pos (by norm_num) _) (hεd i).1
      hεd_le := fun i ↦ (hεd i).2
      hεcTop_pos := lt_of_lt_of_le (zpow_pos (by norm_num) _) hεcT.1
      hεcTop_le := hεcT.2
      hεdTop_pos := lt_of_lt_of_le (zpow_pos (by norm_num) _) hεdT.1
      hεdTop_le := hεdT.2
      hδMax_pos := by rw [hδM]; positivity
      hδ_zero := hδ0
      hδ_mono := fun i _ j1 j2 hlt ↦ by
        have := hδ_diff i j1 j2 hlt
        have hpos : (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) := by positivity
        linarith
      hδ_le := fun i j ↦ by rw [hδM]; exact hδ_le_aux i j
      hp_pos := fun i j hj ↦ lt_of_lt_of_le (by positivity) (hp i j hj).1
      hp_lt := fun i j hj ↦ by
        refine lt_of_le_of_lt (hp i j hj).2 ?_
        rw [inv_lt_one_iff₀]; right
        have : (n : ℝ) ^ 1 < (n : ℝ) ^ (4 * j.val + 1) :=
          pow_lt_pow_right₀ (by linarith) (by omega)
        linarith
      hα_pos := fun i ↦ lt_of_lt_of_le (by positivity) (hα i).1
      hα_lt := fun i ↦ by
        refine lt_of_le_of_lt (hα i).2 ?_
        rw [inv_lt_one_iff₀]; right
        have : (n : ℝ) ^ 1 < (n : ℝ) ^ (1000 * n) :=
          pow_lt_pow_right₀ (by linarith) (by omega)
        linarith
      hrewcost := fun i ↦ by
        have h1 := hrc_ge i; have h2 := hsum_r i
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * i.val) := one_le_pow₀ (by norm_num)
        linarith
      h4eps := fun i ↦ by
        have h1 := hrc_ge i
        have h2 : 4 * P.εMax < 1 := by
          have : 4 * P.εMax ≤ 2 * (n : ℝ) * P.εMax := by
            have hεp : 0 ≤ P.εMax := by rw [hεM]; exact (zpow_pos (by norm_num) _).le
            nlinarith
          linarith
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * i.val) := one_le_pow₀ (by norm_num)
        linarith
      hcost := fun i hi ↦ by
        have hc_lo := (hc i hi).1
        have h1 : (2 : ℝ) ^ (7 * i.val + 1) = 2 * (2 : ℝ) ^ (7 * i.val) := by
          rw [pow_succ]; ring
        rw [h1] at hc_lo
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * i.val) := one_le_pow₀ (by norm_num)
        linarith [hsum_r i]
      haction1_step := fun i _ j j1 j2 hlt1 hlt2 ↦ by
        have hj1pos : 0 < j1.val := by have : j.val < j1.val := hlt1; omega
        have hj2pos : 0 < j2.val := by have : j1.val < j2.val := hlt2; omega
        have hδ_pos : 0 ≤ P.δ i j := by
          by_cases hj0 : j.val = 0
          · rw [show j = 0 from Fin.ext hj0, hδ0 i]
          · exact le_trans (by positivity) (hδ i j (Nat.pos_of_ne_zero hj0)).1
        have hδ_ub : P.δ i j2 - P.δ i j ≤ 4 / (n : ℝ) := by linarith [hδ_le_aux i j2]
        have hLHS_le : P.p i j2 * (P.δ i j2 - P.δ i j) ≤ 4 / (n : ℝ) ^ (4 * j1.val + 6) := by
          calc P.p i j2 * (P.δ i j2 - P.δ i j)
              ≤ ((n : ℝ) ^ (4 * j2.val + 1))⁻¹ * (4 / (n : ℝ)) :=
                mul_le_mul (hp i j2 hj2pos).2 hδ_ub
                  (by
                    have h0 : (0 : ℝ) < 1 / (4 * (n : ℝ) ^ 2) := by positivity
                    linarith [hδ_diff i j j2 (lt_trans hlt1 hlt2)]) (by positivity)
            _ = 4 / (n : ℝ) ^ (4 * j2.val + 2) := by
                rw [inv_mul_eq_div, div_div, mul_comm (n : ℝ), ← pow_succ]
            _ ≤ 4 / (n : ℝ) ^ (4 * j1.val + 6) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (pow_le_pow_right₀ (by linarith) (by have : j1.val < j2.val := hlt2; omega))
        have hRHS_ge : 1 / (4 * (n : ℝ) ^ (4 * j1.val + 5)) ≤ P.p i j1 * (P.δ i j1 - P.δ i j) := by
          calc 1 / (4 * (n : ℝ) ^ (4 * j1.val + 5))
              = ((n : ℝ) ^ (4 * j1.val + 3))⁻¹ * (1 / (4 * (n : ℝ) ^ 2)) := by
                rw [show 4 * j1.val + 5 = (4 * j1.val + 3) + 2 by omega, pow_add]; field_simp
            _ ≤ P.p i j1 * (P.δ i j1 - P.δ i j) :=
                mul_le_mul (hp i j1 hj1pos).1 (hδ_diff i j j1 hlt1) (by positivity)
                  (le_trans (by positivity) (hp i j1 hj1pos).1)
        have hstrict : (4 : ℝ) / (n : ℝ) ^ (4 * j1.val + 6) <
            1 / (4 * (n : ℝ) ^ (4 * j1.val + 5)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          rw [show (n : ℝ) ^ (4 * j1.val + 6) = (n : ℝ) ^ (4 * j1.val + 5) * (n : ℝ) by
            rw [show 4 * j1.val + 6 = (4 * j1.val + 5) + 1 by omega, pow_succ]]
          have hp_pos : (0 : ℝ) < (n : ℝ) ^ (4 * j1.val + 5) := by positivity
          nlinarith
        linarith
      hα_vs_gadget := fun i _ j j1 hlt ↦ by
        have hj1pos : 0 < j1.val := by have : j.val < j1.val := hlt; omega
        have hj1_ub : j1.val ≤ 6 * n + 3 := by
          have := j1.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega
        have hRHS_ge : ((n : ℝ) ^ (24 * n + 18))⁻¹ ≤ P.p i j1 * (P.δ i j1 - P.δ i j) := by
          calc ((n : ℝ) ^ (24 * n + 18))⁻¹
              ≤ 1 / (4 * (n : ℝ) ^ (4 * j1.val + 5)) := by
                rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
                calc 4 * (n : ℝ) ^ (4 * j1.val + 5)
                    ≤ (n : ℝ) * (n : ℝ) ^ (24 * n + 17) :=
                      mul_le_mul (by linarith) (pow_le_pow_right₀ (by linarith) (by omega))
                        (by positivity) (by positivity)
                  _ = (n : ℝ) ^ (24 * n + 18) := by
                      rw [show 24 * n + 18 = (24 * n + 17) + 1 by omega, pow_succ]; ring
            _ = ((n : ℝ) ^ (4 * j1.val + 3))⁻¹ * (1 / (4 * (n : ℝ) ^ 2)) := by
                rw [show 4 * j1.val + 5 = (4 * j1.val + 3) + 2 by omega, pow_add]; field_simp
            _ ≤ P.p i j1 * (P.δ i j1 - P.δ i j) :=
                mul_le_mul (hp i j1 hj1pos).1 (hδ_diff i j j1 hlt) (by positivity)
                  (le_trans (by positivity) (hp i j1 hj1pos).1)
        have hstrict : ((n : ℝ) ^ (993 * n))⁻¹ < ((n : ℝ) ^ (24 * n + 18))⁻¹ := by
          rw [inv_lt_inv₀ (by positivity) (by positivity)]
          exact pow_lt_pow_right₀ (by linarith) (by omega)
        linarith [hα_prod_lt i]
      hα_vs_reset := fun i i' _ ↦ by
        have h1 : ((n : ℝ) ^ (993 * n))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; exact one_le_pow₀ (by linarith)
        have hpos : (1 : ℝ) ≤ (2 : ℝ) ^ (7 * i.val) := one_le_pow₀ (by norm_num)
        linarith [hα_prod_lt i', hrc_ge i, hsum_r i] }

end Papers.arxiv_2212_00083
