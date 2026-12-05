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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Parameter Ranges for the Reachability Construction (`arXiv:2212.00083`)

Formalizes Section 4.1 (`reachability.tex:10-90`):
* `IsReachRange`: predicate asserting that `P : FullParams n` lies in the Section 4.1 ranges
  (`r(i) ∈ [2^{4i+2-5n}, 2^{4i+3-5n}]`, `c(i) ∈ [2^{4i-5n}, 2^{4i+1-5n}]`,
  `ε ∈ [2^{-100n-1}, 2^{-100n}]`, `δ_j ∈ [2^{-200n+2j}, 2^{-200n+2j+1}]`,
  `p_j = 2^{-400j^2}`, `α = 2^{-400n - 400(6n+3)^2}`).
* `reachRange_good`: every `P` satisfying `IsReachRange P` for `n ≥ 1` satisfies `FullGoodParams P`
  (`customprop2:rewcost`, `customprop2:cost`, `customprop2:action1`).
* `reach_eq_sumrew_tight`: compiling Case-1 witness documenting the `+2`/`+3` exponent typo in
  `eq:reachsumrew` (`reachability.tex:25`), where the true geometric sum bound is
  `(8/15) * 2^{4i-5n} < 2^{4i-5n}`.
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- Exact geometric-sum upper bound for Section 4 rewards:
`∑_{j < k} 2^{4(j+1) + 3 - 5n} ≤ (8 / 15) * 2^{4(k+1) - 5n}`. -/
theorem reach_sum_r_le (n k : ℕ) :
    ∑ j ∈ Finset.range k, (2 : ℝ) ^ ((4 * (j + 1) + 3 : ℤ) - 5 * (n : ℤ)) ≤
      (8 / 15 : ℝ) * (2 : ℝ) ^ ((4 * (k + 1) : ℤ) - 5 * (n : ℤ)) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (zpow_pos (by norm_num) _).le
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 : (2 : ℝ) ^ ((4 * (m + 1) + 3 : ℤ) - 5 * (n : ℤ)) =
        8 * (2 : ℝ) ^ ((4 * (m + 1) : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (m + 1) + 3 : ℤ) - 5 * (n : ℤ) =
        ((4 * (m + 1) : ℤ) - 5 * (n : ℤ)) + 3 by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num; ring
    have h2 : (2 : ℝ) ^ ((4 * (m + 1 + 1) : ℤ) - 5 * (n : ℤ)) =
        16 * (2 : ℝ) ^ ((4 * (m + 1) : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (m + 1 + 1) : ℤ) - 5 * (n : ℤ) =
        ((4 * (m + 1) : ℤ) - 5 * (n : ℤ)) + 4 by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num; ring
    push_cast; rw [h1, h2]
    linarith

/-- Case-1 witness (`reachability.tex:25`): literal `eq:reachsumrew` has exponent `+2` instead of
`+3`; for `n = 1, i = 3` (1-based), `∑_{j < 3} 2^{4j+3-5n} = 2176/32 > 2048/32 = 2^{4*3-1-5n}`. -/
theorem reach_eq_sumrew_tight :
    (2 : ℝ) ^ ((4 * 3 - 1 : ℤ) - 5 * (1 : ℤ)) <
      ∑ j ∈ Finset.range 2, (2 : ℝ) ^ ((4 * (j + 1) + 3 : ℤ) - 5 * (1 : ℤ)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Predicate asserting that `P : FullParams n` lies in the Section 4.1 ranges
(`reachability.tex:12-18`). -/
@[expose] def IsReachRange {n : ℕ} (P : FullParams n) : Prop :=
  (∀ i : Fin n,
    (2 : ℝ) ^ ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) ≤ P.r i ∧
    P.r i ≤ (2 : ℝ) ^ ((4 * (i.val + 1) + 3 : ℤ) - 5 * (n : ℤ))) ∧
  (∀ hn : 0 < n, P.c ⟨0, hn⟩ = 0) ∧
  (∀ i : Fin n, 0 < i.val →
    (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) ≤ P.c i ∧
    P.c i ≤ (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ))) ∧
  P.εMax = (2 : ℝ)⁻¹ ^ (100 * n) ∧
  (∀ i : Fin n, (2 : ℝ)⁻¹ ^ (100 * n + 1) ≤ P.εc i ∧ P.εc i ≤ P.εMax) ∧
  (∀ i : Fin n, (2 : ℝ)⁻¹ ^ (100 * n + 1) ≤ P.εd i ∧ P.εd i ≤ P.εMax) ∧
  ((2 : ℝ)⁻¹ ^ (100 * n + 1) ≤ P.εcTop ∧ P.εcTop ≤ P.εMax) ∧
  ((2 : ℝ)⁻¹ ^ (100 * n + 1) ≤ P.εdTop ∧ P.εdTop ≤ P.εMax) ∧
  P.δMax = (2 : ℝ)⁻¹ ^ (100 * n) ∧
  (∀ i : Fin n, P.δ i 0 = 0) ∧
  (∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val →
    (2 : ℝ) ^ ((2 * j.val : ℤ) - 200 * (n : ℤ)) ≤ P.δ i j ∧
    P.δ i j ≤ (2 : ℝ) ^ ((2 * j.val + 1 : ℤ) - 200 * (n : ℤ))) ∧
  (∀ (i : Fin n) (j : Fin (fullGadgetCount i.val + 1)), 0 < j.val →
    P.p i j = (2 : ℝ)⁻¹ ^ (400 * j.val ^ 2)) ∧
  (∀ i : Fin n, P.α i = (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2))

/-- **Section 4.1 (`customprop2:rewcost`, `customprop2:cost`, `customprop2:action1`)**:
every `P` satisfying `IsReachRange P` for `n ≥ 1` satisfies `FullGoodParams P`. -/
theorem reachRange_good {n : ℕ} (hn : 1 ≤ n) {P : FullParams n} (hR : IsReachRange P) :
    FullGoodParams P := by
  obtain ⟨hr, hc0, hc, hεM, hεc, hεd, hεcT, hεdT, hδM, hδ0, hδ, hp, hα⟩ := hR
  have hsum_r : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (· < i), P.r j ≤
        (8 / 15 : ℝ) * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
    intro i
    calc ∑ j ∈ Finset.univ.filter (· < i), P.r j
        ≤ ∑ j ∈ Finset.univ.filter (· < i),
            (2 : ℝ) ^ ((4 * (j.val + 1) + 3 : ℤ) - 5 * (n : ℤ)) :=
          Finset.sum_le_sum fun j _ ↦ (hr j).2
      _ = ∑ j ∈ Finset.range i.val, (2 : ℝ) ^ ((4 * (j + 1) + 3 : ℤ) - 5 * (n : ℤ)) := by
          refine Finset.sum_bij (fun j _ ↦ j.val)
            (fun j hj ↦ Finset.mem_range.mpr (by simpa using hj))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
            (fun _ _ ↦ rfl)
      _ ≤ (8 / 15 : ℝ) * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) :=
          reach_sum_r_le n i.val
  have hsmall_all : P.δMax + 2 * (n : ℝ) * P.εMax < (2 : ℝ)⁻¹ ^ (97 * n) := by
    rw [hδM, hεM]
    have h2n : (2 * (n : ℝ) + 1) < (2 : ℝ) ^ (3 * n) := by
      have h1 : 2 * n + 1 < 2 ^ (3 * n) := by
        have := Nat.lt_two_pow_self (n := 3 * n)
        omega
      exact_mod_cast h1
    have hcomb : (2 : ℝ)⁻¹ ^ (100 * n) + 2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (100 * n) =
        (2 * (n : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (100 * n) := by ring
    rw [hcomb]
    have hsplit : (2 : ℝ)⁻¹ ^ (97 * n) = (2 : ℝ) ^ (3 * n) * (2 : ℝ)⁻¹ ^ (100 * n) := by
      rw [show 100 * n = 3 * n + 97 * n by omega, pow_add, inv_pow, inv_pow,
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hsplit]
    exact mul_lt_mul_of_pos_right h2n (by positivity)
  have h97_lt : ∀ i : Fin n,
      (2 : ℝ)⁻¹ ^ (97 * n) < (1 / 4 : ℝ) * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
    intro i
    have h1 : (2 : ℝ)⁻¹ ^ (97 * n) = (2 : ℝ) ^ (-(97 * (n : ℤ))) := by
      rw [inv_pow, zpow_neg, show (97 * (n : ℤ)) = ((97 * n : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast]
    have h2 : (1 / 4 : ℝ) * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) =
        (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ) - 2) := by
      rw [show (4 * (i.val + 1) : ℤ) - 5 * (n : ℤ) - 2 =
        ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + (-2) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num; ring
    rw [h1, h2]
    exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hbase_pos : ∀ i : Fin n, (0 : ℝ) < (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) :=
    fun _ ↦ zpow_pos (by norm_num) _
  have hrc_ge : ∀ i : Fin n,
      (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ)) ≤ P.r i - P.c i := by
    intro i
    have hr_lo := (hr i).1
    have h2 : (2 : ℝ) ^ ((4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ)) =
        4 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (i.val + 1) + 2 : ℤ) - 5 * (n : ℤ) =
        ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 2 by omega, zpow_add₀ (by norm_num)]
      norm_num; ring
    have h1 : (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ)) =
        2 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
      rw [show (4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ) =
        ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 1 by omega, zpow_add₀ (by norm_num)]
      norm_num; ring
    rw [h2] at hr_lo; rw [h1]
    by_cases hi0 : 0 < i.val
    · have hc_hi := (hc i hi0).2; rw [h1] at hc_hi; linarith
    · have hi_eq : i = ⟨0, hn⟩ := Fin.ext (by simp; omega)
      subst hi_eq; rw [hc0 hn]; linarith [hbase_pos ⟨0, hn⟩]
  have hsum_all_le : ∀ i : Fin n, P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k ≤ (16 : ℝ) := by
    intro i
    have hsub : insert i (Finset.univ.filter (i < ·)) ⊆ Finset.univ := Finset.subset_univ _
    have hinm : i ∉ Finset.univ.filter (i < ·) := by simp
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      le_trans (zpow_pos (by norm_num) _).le (hr k).1
    rw [Finset.sum_insert hinm] at h1
    have h2 : ∑ k : Fin n, P.r k ≤
        (8 / 15 : ℝ) * (2 : ℝ) ^ ((4 * (n + 1) : ℤ) - 5 * (n : ℤ)) := by
      calc ∑ k : Fin n, P.r k
          ≤ ∑ k : Fin n, (2 : ℝ) ^ ((4 * (k.val + 1) + 3 : ℤ) - 5 * (n : ℤ)) :=
            Finset.sum_le_sum fun k _ ↦ (hr k).2
        _ = ∑ k ∈ Finset.range n, (2 : ℝ) ^ ((4 * (k + 1) + 3 : ℤ) - 5 * (n : ℤ)) := by
            refine Finset.sum_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, Finset.mem_range.mp hm⟩,
                Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
        _ ≤ (8 / 15 : ℝ) * (2 : ℝ) ^ ((4 * (n + 1) : ℤ) - 5 * (n : ℤ)) :=
            reach_sum_r_le n n
    have h3 : (2 : ℝ) ^ ((4 * (n + 1) : ℤ) - 5 * (n : ℤ)) ≤ 16 := by
      have : (4 * (n + 1) : ℤ) - 5 * (n : ℤ) ≤ 4 := by omega
      calc (2 : ℝ) ^ ((4 * (n + 1) : ℤ) - 5 * (n : ℤ))
          ≤ (2 : ℝ) ^ (4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) this
        _ = 16 := by norm_num
    linarith
  have hδ_diff : ∀ (i : Fin n) (j j1 : Fin (fullGadgetCount i.val + 1)),
      j < j1 → (2 : ℝ) ^ (-(200 * (n : ℤ))) ≤ P.δ i j1 - P.δ i j := by
    intro i j j1 hlt
    have hj1pos : 0 < j1.val := by have : j.val < j1.val := hlt; omega
    have h1 := (hδ i j1 hj1pos).1
    have hlo_ge : (2 : ℝ) ^ ((2 * j1.val : ℤ) - 200 * (n : ℤ)) ≥
        2 * (2 : ℝ) ^ (-(200 * (n : ℤ))) := by
      have : (2 : ℝ) ^ ((2 * j1.val : ℤ) - 200 * (n : ℤ)) ≥
          (2 : ℝ) ^ ((2 : ℤ) - 200 * (n : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ ((2 : ℤ) - 200 * (n : ℤ)) = 4 * (2 : ℝ) ^ (-(200 * (n : ℤ))) := by
        rw [show (2 : ℤ) - 200 * (n : ℤ) = -(200 * (n : ℤ)) + 2 by omega,
          zpow_add₀ (by norm_num)]; norm_num; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(200 * (n : ℤ))) := zpow_pos (by norm_num) _
      linarith
    by_cases hj0 : j.val = 0
    · rw [show j = 0 from Fin.ext hj0, hδ0 i, sub_zero]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(200 * (n : ℤ))) := zpow_pos (by norm_num) _
      linarith
    · have h2 := (hδ i j (Nat.pos_of_ne_zero hj0)).2
      have hhalf : (2 : ℝ) ^ ((2 * j.val + 1 : ℤ) - 200 * (n : ℤ)) ≤
          (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 * j1.val : ℤ) - 200 * (n : ℤ)) := by
        have hle : (2 * j.val + 1 : ℤ) - 200 * (n : ℤ) ≤
            ((2 * j1.val : ℤ) - 200 * (n : ℤ)) - 1 := by
          have : j.val < j1.val := hlt; omega
        calc (2 : ℝ) ^ ((2 * j.val + 1 : ℤ) - 200 * (n : ℤ))
            ≤ (2 : ℝ) ^ (((2 * j1.val : ℤ) - 200 * (n : ℤ)) - 1) :=
              zpow_le_zpow_right₀ (by norm_num) hle
          _ = (1 / 2 : ℝ) * (2 : ℝ) ^ ((2 * j1.val : ℤ) - 200 * (n : ℤ)) := by
              rw [show ((2 * j1.val : ℤ) - 200 * (n : ℤ)) - 1 =
                ((2 * j1.val : ℤ) - 200 * (n : ℤ)) + (-1) by omega,
                zpow_add₀ (by norm_num)]; norm_num; ring
      linarith
  refine
    { hr_pos := fun i ↦ lt_of_lt_of_le (zpow_pos (by norm_num) _) (hr i).1
      hc_zero := hc0
      hc_pos := fun i hi ↦ lt_of_lt_of_le (zpow_pos (by norm_num) _) (hc i hi).1
      hεMax_pos := by rw [hεM]; positivity
      hεc_pos := fun i ↦ lt_of_lt_of_le (by positivity) (hεc i).1
      hεc_le := fun i ↦ (hεc i).2
      hεd_pos := fun i ↦ lt_of_lt_of_le (by positivity) (hεd i).1
      hεd_le := fun i ↦ (hεd i).2
      hεcTop_pos := lt_of_lt_of_le (by positivity) hεcT.1
      hεcTop_le := hεcT.2
      hεdTop_pos := lt_of_lt_of_le (by positivity) hεdT.1
      hεdTop_le := hεdT.2
      hδMax_pos := by rw [hδM]; positivity
      hδ_zero := hδ0
      hδ_mono := fun i _ j1 j2 hlt ↦ by
        by_cases hj1 : j1.val = 0
        · rw [show j1 = 0 from Fin.ext hj1, hδ0 i]
          have hj2 : 0 < j2.val := by have : j1.val < j2.val := hlt; omega
          exact lt_of_lt_of_le (zpow_pos (by norm_num) _) (hδ i j2 hj2).1
        · have h1 := (hδ i j1 (Nat.pos_of_ne_zero hj1)).2
          have h2 := (hδ i j2 (by have : j1.val < j2.val := hlt; omega)).1
          have hlt_z : (2 : ℝ) ^ ((2 * j1.val + 1 : ℤ) - 200 * (n : ℤ)) <
              (2 : ℝ) ^ ((2 * j2.val : ℤ) - 200 * (n : ℤ)) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
              (by have : j1.val < j2.val := hlt; omega)
          linarith
      hδ_le := fun i j ↦ by
        by_cases hj : j.val = 0
        · rw [show j = 0 from Fin.ext hj, hδ0 i, hδM]; positivity
        · have h1 := (hδ i j (Nat.pos_of_ne_zero hj)).2
          rw [hδM, inv_pow, ← zpow_natCast, ← zpow_neg]
          have hj_ub : j.val ≤ 6 * n + 3 := by
            have := j.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega
          exact le_trans h1 (zpow_le_zpow_right₀ (by norm_num) (by omega))
      hp_pos := fun i j hj ↦ by rw [hp i j hj]; positivity
      hp_lt := fun i j hj ↦ by
        rw [hp i j hj, inv_pow, inv_lt_one_iff₀]; right
        exact one_lt_pow₀ (by norm_num) (by positivity)
      hα_pos := fun i ↦ by rw [hα i]; positivity
      hα_lt := fun i ↦ by
        rw [hα i, inv_pow, inv_lt_one_iff₀]; right
        exact one_lt_pow₀ (by norm_num) (by omega)
      hrewcost := fun i ↦ by
        have hrc := hrc_ge i
        have h1 : (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ)) =
            2 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
          rw [show (4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ) =
            ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 1 by omega, zpow_add₀ (by norm_num)]
          norm_num; ring
        rw [h1] at hrc
        have hs := hsum_r i; have _hsm := hsmall_all; have h97 := h97_lt i
        linarith [hbase_pos i]
      h4eps := fun i ↦ by
        have hrc := hrc_ge i; rw [hεM]
        have hlt1 : 4 * (2 : ℝ)⁻¹ ^ (100 * n) < (2 : ℝ)⁻¹ ^ (97 * n) := by
          have : (4 : ℝ) < (2 : ℝ) ^ (3 * n) := by
            have : (2 : ℝ) ^ 2 < (2 : ℝ) ^ (3 * n) :=
              pow_lt_pow_right₀ (by norm_num) (by omega)
            norm_num at this; exact this
          have hsp : (2 : ℝ)⁻¹ ^ (97 * n) = (2 : ℝ) ^ (3 * n) * (2 : ℝ)⁻¹ ^ (100 * n) := by
            rw [show 100 * n = 3 * n + 97 * n by omega, pow_add, inv_pow, inv_pow,
              ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          rw [hsp]; exact mul_lt_mul_of_pos_right this (by positivity)
        have h97 := h97_lt i
        have h1 : (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ)) =
            2 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
          rw [show (4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ) =
            ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 1 by omega, zpow_add₀ (by norm_num)]
          norm_num; ring
        rw [h1] at hrc; linarith [hbase_pos i]
      hcost := fun i hi ↦ by
        have hc_lo := (hc i hi).1; have hs := hsum_r i; have _hsm := hsmall_all
        have h97 := h97_lt i
        linarith [hbase_pos i]
      haction1_step := fun i _ j j1 j2 hlt1 hlt2 ↦ by
        have hj1pos : 0 < j1.val := by have : j.val < j1.val := hlt1; omega
        have hj2pos : 0 < j2.val := by have : j1.val < j2.val := hlt2; omega
        rw [hp i j1 hj1pos, hp i j2 hj2pos]
        have hδ_ub : P.δ i j2 - P.δ i j ≤ (2 : ℝ) ^ ((2 * j2.val + 1 : ℤ) - 200 * (n : ℤ)) := by
          have h2 := (hδ i j2 hj2pos).2
          have h0 : 0 ≤ P.δ i j := by
            by_cases hj0 : j.val = 0
            · rw [show j = 0 from Fin.ext hj0, hδ0 i]
            · exact le_trans (zpow_pos (by norm_num) _).le (hδ i j (Nat.pos_of_ne_zero hj0)).1
          linarith
        have hLHS_le : (2 : ℝ)⁻¹ ^ (400 * j2.val ^ 2) * (P.δ i j2 - P.δ i j) ≤
            (2 : ℝ) ^ ((2 * j2.val + 1 : ℤ) - 200 * (n : ℤ) - 400 * (j2.val ^ 2 : ℤ)) := by
          calc (2 : ℝ)⁻¹ ^ (400 * j2.val ^ 2) * (P.δ i j2 - P.δ i j)
              ≤ (2 : ℝ)⁻¹ ^ (400 * j2.val ^ 2) *
                  (2 : ℝ) ^ ((2 * j2.val + 1 : ℤ) - 200 * (n : ℤ)) :=
                mul_le_mul_of_nonneg_left hδ_ub (by positivity)
            _ = (2 : ℝ) ^ ((2 * j2.val + 1 : ℤ) - 200 * (n : ℤ) - 400 * (j2.val ^ 2 : ℤ)) := by
                rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
                congr 1; push_cast; ring
        have hRHS_ge : (2 : ℝ) ^ (-(200 * (n : ℤ)) - 400 * (j1.val ^ 2 : ℤ)) ≤
            (2 : ℝ)⁻¹ ^ (400 * j1.val ^ 2) * (P.δ i j1 - P.δ i j) := by
          calc (2 : ℝ) ^ (-(200 * (n : ℤ)) - 400 * (j1.val ^ 2 : ℤ))
              = (2 : ℝ)⁻¹ ^ (400 * j1.val ^ 2) * (2 : ℝ) ^ (-(200 * (n : ℤ))) := by
                rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
                congr 1; push_cast; ring
            _ ≤ (2 : ℝ)⁻¹ ^ (400 * j1.val ^ 2) * (P.δ i j1 - P.δ i j) :=
                mul_le_mul_of_nonneg_left (hδ_diff i j j1 hlt1) (by positivity)
        have hexp : (2 * (j2.val : ℤ) + 1) - 200 * (n : ℤ) - 400 * (j2.val ^ 2 : ℤ) <
            -(200 * (n : ℤ)) - 400 * (j1.val ^ 2 : ℤ) := by
          have hlt_nat : j1.val + 1 ≤ j2.val := hlt2
          have _hlt_z : (j1.val : ℤ) + 1 ≤ (j2.val : ℤ) := by exact_mod_cast hlt_nat
          have _hj1_z : (1 : ℤ) ≤ (j1.val : ℤ) := by exact_mod_cast hj1pos
          nlinarith
        exact lt_of_le_of_lt hLHS_le
          (lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hexp) hRHS_ge)
      hα_vs_gadget := fun i _ j j1 hlt ↦ by
        have hj1pos : 0 < j1.val := by have : j.val < j1.val := hlt; omega
        rw [hα i, hp i j1 hj1pos]
        have hj1_le : j1.val ≤ 6 * n + 3 := by
          have := j1.isLt; have := fullGadgetCount_eq i.val; have := i.isLt; omega
        have hLHS_le : (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2) *
            (P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k) ≤
            (2 : ℝ) ^ ((4 : ℤ) - 400 * (n : ℤ) - 400 * ((6 * n + 3) ^ 2 : ℤ)) := by
          calc (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2) *
                (P.r i + ∑ k ∈ Finset.univ.filter (i < ·), P.r k)
              ≤ (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2) * 16 :=
                mul_le_mul_of_nonneg_left (hsum_all_le i) (by positivity)
            _ = (2 : ℝ) ^ ((4 : ℤ) - 400 * (n : ℤ) - 400 * ((6 * n + 3) ^ 2 : ℤ)) := by
                rw [inv_pow, ← zpow_natCast, ← zpow_neg,
                  show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
                congr 1; push_cast; ring
        have hRHS_ge : (2 : ℝ) ^ (-(200 * (n : ℤ)) - 400 * (j1.val ^ 2 : ℤ)) ≤
            (2 : ℝ)⁻¹ ^ (400 * j1.val ^ 2) * (P.δ i j1 - P.δ i j) := by
          calc (2 : ℝ) ^ (-(200 * (n : ℤ)) - 400 * (j1.val ^ 2 : ℤ))
              = (2 : ℝ)⁻¹ ^ (400 * j1.val ^ 2) * (2 : ℝ) ^ (-(200 * (n : ℤ))) := by
                rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by norm_num)]
                congr 1; push_cast; ring
            _ ≤ (2 : ℝ)⁻¹ ^ (400 * j1.val ^ 2) * (P.δ i j1 - P.δ i j) :=
                mul_le_mul_of_nonneg_left (hδ_diff i j j1 hlt) (by positivity)
        have hexp : (4 : ℤ) - 400 * (n : ℤ) - 400 * ((6 * n + 3) ^ 2 : ℤ) <
            -(200 * (n : ℤ)) - 400 * (j1.val ^ 2 : ℤ) := by
          have hsq : (j1.val ^ 2 : ℤ) ≤ ((6 * n + 3) ^ 2 : ℤ) := by
            exact_mod_cast Nat.pow_le_pow_left hj1_le 2
          omega
        exact lt_of_le_of_lt hLHS_le
          (lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hexp) hRHS_ge)
      hα_vs_reset := fun i i' _ ↦ by
        rw [hα i']
        have hLHS_lt : (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2) *
            (P.r i' + ∑ k ∈ Finset.univ.filter (i' < ·), P.r k) <
            (1 / 4 : ℝ) * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
          have h1 : (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2) * 16 ≤
              (2 : ℝ)⁻¹ ^ (97 * n) := by
            rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
              show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; nlinarith)
          have h2 := mul_le_mul_of_nonneg_left (hsum_all_le i') (by positivity :
            (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2))
          exact lt_of_le_of_lt (le_trans h2 h1) (h97_lt i)
        have hrc := hrc_ge i
        have h1 : (2 : ℝ) ^ ((4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ)) =
            2 * (2 : ℝ) ^ ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) := by
          rw [show (4 * (i.val + 1) + 1 : ℤ) - 5 * (n : ℤ) =
            ((4 * (i.val + 1) : ℤ) - 5 * (n : ℤ)) + 1 by omega, zpow_add₀ (by norm_num)]
          norm_num; ring
        rw [h1] at hrc
        have hs := hsum_r i; have _hsm := hsmall_all; have h97 := h97_lt i
        generalize (2 : ℝ)⁻¹ ^ (400 * n + 400 * (6 * n + 3) ^ 2) = a at hLHS_lt ⊢
        linarith [hbase_pos i] }

end Papers.arxiv_2212_00083
