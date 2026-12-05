/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Lecomte, Prasanna Ramakrishnan, and
   Li-Yang Tan, "The Composition Complexity of Majority", lipics-ccc-2022-19, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.19. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_19.Defs
import Papers.lipics_ccc_2022_19.KeyLemma
import Papers.lipics_ccc_2022_19.LocalityAndRegularization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition Complexity of Hamming Weight (Section 3, Theorem 24)

This module proves Theorem 24 of Lecomte, Ramakrishnan, and Tan (CCC 2022), establishing the tight
`Θ((n / k) log k)` characterization of the `k`-composition complexity of Hamming weight `HW_n`:

* `theorem_24_hammingWeight_lower_bound`: Explicit-constant lower bound
  `(1 / 54) * (n / k) * log₂ k ≤ CC_k(HW_n)` for all `n ≥ 2` and `k ≥ 1`, obtained by combining
  self-containment regularization (`lemma_11_bounded_queryCount`) with the information-theoretic
  query-count lower bound (`corollary_23_hammingWeight_bounded_queryCount`).
* `theorem_24_hammingWeight_asymptotic`: Existential-constant asymptotic formulation of Theorem 24.
* `theorem_hammingWeight_tight`: Combined lower and upper bounds
  `(1 / 54) * (n / k) * log₂ k ≤ CC_k(HW_n) ≤ 4 * (n / k) * log₂ k` for `2 ≤ k ≤ n`.
* `nonvacuity_hammingWeight_composition`: Concrete unconditional witness on `n = 4`, `k = 2`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.lipics_ccc_2022_19

/-! ### Auxiliary arithmetic bounds -/

private theorem logb_two_le_linear_of_inv_pow_le {n' k q : ℕ} (hn' : 1 ≤ n') (hk : 1 ≤ k)
    (hq : 1 ≤ q)
    (hbound : (n' : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ ≤ 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ)) :
    Real.logb 2 (k : ℝ) ≤ 18 * (q : ℝ) := by
  have hn'_pos : (0 : ℝ) < (n' : ℝ) := Nat.cast_pos.mpr hn'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (16 * q) := by positivity
  have hcancel : ((2 : ℝ) ^ (16 * q))⁻¹ ≤ 2 * (q : ℝ) / (k : ℝ) := by
    have hmul : (n' : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ ≤ (n' : ℝ) * (2 * (q : ℝ) / (k : ℝ)) := by
      have heq : 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ) = (n' : ℝ) * (2 * (q : ℝ) / (k : ℝ)) := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hn'_pos
  have hk_le_mul : (k : ℝ) ≤ 2 * (q : ℝ) * (2 : ℝ) ^ (16 * q) := by
    have h1 : (k : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ ≤ 2 * (q : ℝ) := by
      have h' := (le_div_iff₀ hk_pos).mp hcancel
      simpa [mul_comm] using h'
    have h2 := mul_le_mul_of_nonneg_right h1 hpow_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hpow_pos.ne', mul_one] at h2
    exact h2
  have hq_le_pow : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    exact_mod_cast (Nat.lt_two_pow_self (n := q)).le
  have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ (17 * q + 1) := by
    calc
      (k : ℝ) ≤ 2 * (q : ℝ) * (2 : ℝ) ^ (16 * q) := hk_le_mul
      _ ≤ 2 * (2 : ℝ) ^ q * (2 : ℝ) ^ (16 * q) := by
        have h0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (16 * q) := by positivity
        have := mul_le_mul_of_nonneg_left hq_le_pow h0
        linarith
      _ = (2 : ℝ) ^ (17 * q + 1) := by
        have hexp : 17 * q + 1 = 1 + q + 16 * q := by omega
        rw [hexp, pow_add, pow_add, pow_one]
  have hlog : Real.logb 2 (k : ℝ) ≤ ((17 * q + 1 : ℕ) : ℝ) := by
    calc
      Real.logb 2 (k : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (17 * q + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) hk_pos hk_le_pow
      _ = ((17 * q + 1 : ℕ) : ℝ) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  push_cast at hlog
  linarith

private theorem ceil_div_mul_log_le_four {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (((n + k - 1) / k * (Nat.log 2 k + 1) : ℕ) : ℝ) ≤
      4 * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hceil_nat : (n + k - 1) / k * k ≤ 2 * n := by
    have hdiv : (n + k - 1) / k * k ≤ n + k - 1 := Nat.div_mul_le_self (n + k - 1) k
    omega
  have hceil : (((n + k - 1) / k : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hk_pos]
    exact_mod_cast hceil_nat
  have hpow_le : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hlog_le : (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 k) := by positivity
    calc
      (Nat.log 2 k : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 k)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ Real.logb 2 (k : ℝ) := Real.logb_le_logb_of_le (by norm_num) hpow_pos hpow_le
  have hone_le_log : (1 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    calc
      (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm
      _ ≤ Real.logb 2 (k : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk)
  have hlog_succ : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (k : ℝ) := by
    push_cast
    linarith
  have hmul := mul_le_mul hceil hlog_succ (by positivity) (by positivity)
  calc
    (((n + k - 1) / k * (Nat.log 2 k + 1) : ℕ) : ℝ) =
        (((n + k - 1) / k : ℕ) : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (2 * ((n : ℝ) / (k : ℝ))) * (2 * Real.logb 2 (k : ℝ)) := hmul
    _ = 4 * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) := by ring

/-! ### Section 3: Theorem 24 and tight characterization for Hamming weight -/

/-- **Theorem 24** (explicit-constant form): For all `n ≥ 2` and `k ≥ 1`,
`CC_k(HW_n) ≥ (1 / 54) * (n / k) * log₂ k`. -/
theorem theorem_24_hammingWeight_lower_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (1 / 54 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
      (compositionComplexity k (hammingWeight (n := n)) : ℝ) := by
  let n' : ℕ := n / 2
  have hn' : 1 ≤ n' := by omega
  have h2n' : 2 * n' ≤ n := by omega
  have hn_le : n ≤ 3 * n' := by omega
  let m₀ : ℕ := compositionComplexity k (hammingWeight (n := 2 * n'))
  have hm₀_le : m₀ ≤ compositionComplexity k (hammingWeight (n := n)) :=
    compositionComplexity_mono_of_selfContaining isSelfContaining_hammingWeight h2n' hk
  have hc : HasComposition k (hammingWeight (n := 2 * n')) m₀ :=
    hasComposition_compositionComplexity hk (hammingWeight (n := 2 * n'))
  obtain ⟨g, h, hcomp, hloc, hq_bound⟩ :=
    lemma_11_bounded_queryCount isSelfContaining_hammingWeight hn' hc
  let q : ℕ := m₀ * k / n'
  have hn'_le_mk : n' ≤ m₀ * k :=
    le_mul_of_hasComposition_of_forall_dependsOn dependsOn_hammingWeight
      ((hasComposition_iff _ _ _).mpr ⟨g, h, hcomp, hloc⟩)
  have hq_pos : 1 ≤ q := Nat.div_pos hn'_le_mk hn'
  have hnq_le : n' * q ≤ m₀ * k := by
    have := Nat.div_mul_le_self (m₀ * k) n'
    simpa [q, mul_comm] using this
  have hmk_le : m₀ * k ≤ 2 * n' * q := by
    have hdiv := Nat.div_add_mod (m₀ * k) n'
    have hmod : m₀ * k % n' < n' := Nat.mod_lt _ hn'
    have hlt : m₀ * k < n' * (q + 1) := by
      dsimp only [q]
      nlinarith
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm₀_ge_real : (n' : ℝ) * (q : ℝ) / (k : ℝ) ≤ (m₀ : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    exact_mod_cast hnq_le
  have hm₀_le_real : (m₀ : ℝ) ≤ 2 * (n' : ℝ) * (q : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hmk_le
  have hcor : (n' : ℝ) * ((2 : ℝ) ^ (16 * q))⁻¹ ≤ (m₀ : ℝ) :=
    corollary_23_hammingWeight_bounded_queryCount g h hcomp hq_bound
  have hlog : Real.logb 2 (k : ℝ) ≤ 18 * (q : ℝ) :=
    logb_two_le_linear_of_inv_pow_le hn' hk hq_pos (hcor.trans hm₀_le_real)
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  have hn_le_real : (n : ℝ) ≤ 3 * (n' : ℝ) := by exact_mod_cast hn_le
  have hdiv_le : (n : ℝ) / (k : ℝ) ≤ 3 * (n' : ℝ) / (k : ℝ) :=
    div_le_div_of_nonneg_right hn_le_real hk_pos.le
  have hstep1 :
      (1 / 54 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
        (1 / 54 : ℝ) * (3 * (n' : ℝ) / (k : ℝ)) * (18 * (q : ℝ)) := by
    have hmul := mul_le_mul hdiv_le hlog hlog_nonneg (by positivity)
    linarith
  have hstep2 :
      (1 / 54 : ℝ) * (3 * (n' : ℝ) / (k : ℝ)) * (18 * (q : ℝ)) =
        (n' : ℝ) * (q : ℝ) / (k : ℝ) := by
    ring
  calc
    (1 / 54 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ)
      ≤ (n' : ℝ) * (q : ℝ) / (k : ℝ) := by linarith
    _ ≤ (m₀ : ℝ) := hm₀_ge_real
    _ ≤ (compositionComplexity k (hammingWeight (n := n)) : ℝ) := by exact_mod_cast hm₀_le

/-- **Theorem 24** (asymptotic form): There exists a universal constant `c > 0` such that
`CC_k(HW_n) ≥ c * (n / k) * log₂ k` for all `n ≥ 2` and `k ≥ 1`. -/
theorem theorem_24_hammingWeight_asymptotic :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 2 ≤ n → 1 ≤ k →
      c * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
        (compositionComplexity k (hammingWeight (n := n)) : ℝ) :=
  ⟨1 / 54, by norm_num, fun _ _ hn hk => theorem_24_hammingWeight_lower_bound hn hk⟩

/-- Tight `Θ((n / k) log k)` characterization of the `k`-composition complexity of Hamming weight:
for all `2 ≤ k ≤ n`,
`(1 / 54) * (n / k) * log₂ k ≤ CC_k(HW_n) ≤ 4 * (n / k) * log₂ k`. -/
theorem theorem_hammingWeight_tight {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    (1 / 54 : ℝ) * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) ≤
      (compositionComplexity k (hammingWeight (n := n)) : ℝ) ∧
    (compositionComplexity k (hammingWeight (n := n)) : ℝ) ≤
      4 * ((n : ℝ) / (k : ℝ)) * Real.logb 2 (k : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  have hn2 : 2 ≤ n := by omega
  refine ⟨theorem_24_hammingWeight_lower_bound hn2 hk1, ?_⟩
  have hup_nat :
      compositionComplexity k (hammingWeight (n := n)) ≤
        ((n + k - 1) / k) * (Nat.log 2 k + 1) :=
    compositionComplexity_hammingWeight_le hk1
  exact le_trans (by exact_mod_cast hup_nat) (ceil_div_mul_log_le_four hk hkn)

/-! ### Non-vacuity witness -/

/-- Unconditional concrete non-vacuity witness for `HW_4` with `k = 2`: `HW_4` admits a `2`-local
composition of size `4`, and its `2`-composition complexity lies in `[2, 4]`. -/
theorem nonvacuity_hammingWeight_composition :
    HasComposition 2 (hammingWeight (n := 4)) 4 ∧
    2 ≤ compositionComplexity 2 (hammingWeight (n := 4)) ∧
    compositionComplexity 2 (hammingWeight (n := 4)) ≤ 4 := by
  have hcomp : HasComposition 2 (hammingWeight (n := 4)) 4 :=
    hasComposition_self (by norm_num : 1 ≤ 2) (hammingWeight (n := 4))
  have hmul : 4 ≤ compositionComplexity 2 (hammingWeight (n := 4)) * 2 :=
    le_mul_compositionComplexity_of_forall_dependsOn (by norm_num : 1 ≤ 2)
      (dependsOn_hammingWeight (n := 4))
  exact ⟨hcomp, by omega, compositionComplexity_le hcomp⟩

end Papers.lipics_ccc_2022_19
