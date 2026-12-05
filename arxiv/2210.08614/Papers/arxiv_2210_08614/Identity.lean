module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyash Garg, "Prime Counting Function
   identity", arXiv:2210.08614 (2022-10-16), https://arxiv.org/abs/2210.08614. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08614.SemiprimeCounting

/-!
# Prime Counting Function Identity

Formalizes the prime-counting-function identity obtained by equating the classical semiprime
counting formula with the additive semiprime counting formula, together with rational algebraic
simplification steps, a formal witness for the intermediate sign discrepancy in the source
derivation, and explicit numerical verifications at `N = 25` and `N = 10` over `ℕ`, `ℤ`, `ℚ`,
and `ℝ`.

## Main declarations

- **Prime-counting identity over `ℕ`, `ℤ`, `ℝ`**:
  - `sum_Icc_primeCounting_div_eq_add_sq`: additive split identity equating
    `∑ k ∈ Icc 1 (π(⌊√N⌋)), π(N / p_{k-1})` to the tail sum plus `π(⌊√N⌋) ^ 2`.
  - `sum_Icc_primeCounting_div_sub_eq_sq`, `sum_Icc_primeCounting_div_sub_eq_sq_int`,
    `sum_range_primeCounting_div_sub_eq_sq_int`, `sum_Icc_primeCounting_div_sub_eq_sq_real`:
    `ℕ`-subtraction, `ℤ`-valued, zero-indexed `Finset.range`/`Finset.Ico`, and `ℝ`-cast forms of
    the identity.
  - `real_sum_Icc_primeCounting_div_sub_eq_sq`, `real_sum_Icc_primeCounting_div_sub_eq_sq_nat`:
    real-cutoff forms over `ℝ` and `ℕ`.
- **Repaired derivation step and counterexample**:
  - `repaired_proof_step_eq`: repaired rational intermediate expressions for
    `(semiprimeCounting N : ℚ)`.
  - `erratum2_proof_step_eq_sub`, `erratum2_proof_step_ne_of_pos`,
    `erratum2_proof_step_25_eq`, `erratum2_proof_step_counterexample`,
    `erratum2_proof_step_not_forall`: exact mismatch formula (differing by `π(⌊√N⌋)` whenever
    `0 < π(⌊√N⌋)`), explicit `N = 25` counterexample (`6 ≠ 9`), and universal refutation for the
    mis-signed intermediate expression.
- **Numerical witnesses**:
  - `example2_lhs_first_25`, `example2_lhs_second_25`, `example2_rhs_25`,
    `example2_identity_25`, `real_example2_identity_25`: verification at `N = 25`.
  - `identity_witness_ten`: nontrivial verification at `N = 10` (`5 - 1 = 4 = 2 ^ 2`).

## Source correspondence

- `conference_101719.tex`, `arXiv:2210.08614`:
  - Identity, Theorem 2 (lines 111–135): `sum_Icc_primeCounting_div_eq_add_sq`,
    `sum_Icc_primeCounting_div_sub_eq_sq`, `sum_Icc_primeCounting_div_sub_eq_sq_int`,
    `sum_range_primeCounting_div_sub_eq_sq_int`, `sum_Icc_primeCounting_div_sub_eq_sq_real`,
    `real_sum_Icc_primeCounting_div_sub_eq_sq`, `real_sum_Icc_primeCounting_div_sub_eq_sq_nat`,
    `repaired_proof_step_eq`.
  - Identity, Example 2 (lines 136–145): `example2_lhs_first_25`,
    `example2_lhs_second_25`, `example2_rhs_25`, `example2_identity_25`,
    `real_example2_identity_25`.
-/

public section

namespace Papers.arxiv_2210_08614

open Finset

section Helpers

private lemma sum_Icc_add_one_eq_sum_Ico {α : Type*} [AddCommMonoid α] (a b : ℕ)
    (f : ℕ → α) :
    ∑ k ∈ Icc (a + 1) b, f (k - 1) = ∑ k ∈ Ico a b, f k := by
  refine sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_Ico]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [mem_Ico] at hj
    exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma sum_Icc_split_of_le {α : Type*} [AddCommMonoid α] {M K : ℕ} (hMK : M ≤ K)
    (f : ℕ → α) :
    ∑ k ∈ Icc 1 K, f k = (∑ k ∈ Icc 1 M, f k) + ∑ k ∈ Icc (M + 1) K, f k := by
  have hunion : Icc 1 K = Icc 1 M ∪ Icc (M + 1) K := by
    ext k
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc 1 M) (Icc (M + 1) K) := by
    rw [disjoint_left]
    intro k hk1 hk2
    rw [mem_Icc] at hk1 hk2
    omega
  rw [hunion, sum_union hdisj]

private lemma two_mul_sum_Icc_sub_one_int (M : ℕ) :
    2 * ∑ k ∈ Icc 1 M, ((k : ℤ) - 1) = (M : ℤ) ^ 2 - M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast
    linarith

private lemma two_mul_semiprimeCounting_cast_eq_int (N : ℕ) :
    2 * (semiprimeCounting N : ℤ) =
      2 * (∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) -
        (Nat.primeCounting (Nat.sqrt N) : ℤ) ^ 2 + Nat.primeCounting (Nat.sqrt N) := by
  have h1 :
      (semiprimeCounting N : ℤ) =
        ∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
          ((Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ) - ((k : ℤ) - 1)) := by
    rw [semiprimeCounting_cast_eq_sum_Icc_int]
    refine sum_congr rfl fun k _ ↦ ?_
    ring
  rw [sum_sub_distrib] at h1
  have hlin := two_mul_sum_Icc_sub_one_int (Nat.primeCounting (Nat.sqrt N))
  linarith

private lemma nth_prime_eq_of_primeCounting {k n : ℕ} (hn : 1 ≤ n)
    (h1 : Nat.primeCounting (n - 1) ≤ k) (h2 : k < Nat.primeCounting n) :
    Nat.nth Nat.Prime k = n := by
  have hle : Nat.nth Nat.Prime k ≤ n := lt_primeCounting_iff_nth_le.mp h2
  have hlt : n - 1 < Nat.nth Nat.Prime k := primeCounting_le_iff_lt_nth.mp h1
  omega

private lemma primeCounting_small_values :
    Nat.primeCounting 1 = 0 ∧ Nat.primeCounting 2 = 1 ∧ Nat.primeCounting 3 = 2 ∧
    Nat.primeCounting 4 = 2 ∧ Nat.primeCounting 5 = 3 ∧ Nat.primeCounting 6 = 3 ∧
    Nat.primeCounting 7 = 4 ∧ Nat.primeCounting 8 = 4 ∧ Nat.primeCounting 10 = 4 ∧
    Nat.primeCounting 11 = 5 ∧ Nat.primeCounting 12 = 5 := by
  simp only [← Nat.primesLE_card_eq_primeCounting]
  decide

private lemma nat_sqrt_eq {n m : ℕ} (h1 : m * m ≤ n) (h2 : n < (m + 1) ^ 2) :
    Nat.sqrt n = m :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2)) (Nat.le_sqrt.mpr h1)

private lemma nth_prime_small_values :
    Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
    Nat.nth Nat.Prime 3 = 7 ∧ Nat.nth Nat.Prime 4 = 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h10, h11, _⟩ := primeCounting_small_values
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact nth_prime_eq_of_primeCounting (by decide) (by simp [h1]) (by omega)
  · exact nth_prime_eq_of_primeCounting (by decide) (by simpa using h2.le) (by omega)
  · exact nth_prime_eq_of_primeCounting (by decide) (by simpa using h4.le) (by omega)
  · exact nth_prime_eq_of_primeCounting (by decide) (by simpa using h6.le) (by omega)
  · exact nth_prime_eq_of_primeCounting (by decide) (by simpa using h10.le) (by omega)

end Helpers

section IdentityTheorem

/-- The sum `∑ k ∈ Icc 1 (π(⌊√N⌋)), π(N / p_{k-1})` equals
`(∑ k ∈ Icc (π(⌊√N⌋) + 1) (π(N / 2)), π(N / p_{k-1})) + π(⌊√N⌋) ^ 2`. -/
theorem sum_Icc_primeCounting_div_eq_add_sq (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) =
      (∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt N) + 1) (Nat.primeCounting (N / 2)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1))) +
        (Nat.primeCounting (Nat.sqrt N)) ^ 2 := by
  have h1 := two_mul_semiprimeCounting_cast_eq_int N
  have h2 :
      2 * (semiprimeCounting N : ℤ) =
        (∑ k ∈ Icc 1 (Nat.primeCounting (N / 2)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) +
          Nat.primeCounting (Nat.sqrt N) := by
    exact_mod_cast two_mul_semiprimeCounting_eq_sum_Icc N
  have hsplit := sum_Icc_split_of_le (primeCounting_sqrt_le_primeCounting_div_two N)
    fun k ↦ (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)
  have hint :
      (∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) =
        (∑ k ∈ Icc (Nat.primeCounting (Nat.sqrt N) + 1) (Nat.primeCounting (N / 2)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) +
          (Nat.primeCounting (Nat.sqrt N) : ℤ) ^ 2 := by
    linarith
  exact_mod_cast hint

/-- Prime-counting identity over `ℕ`: the difference between the sum over `k ∈ [1, π(⌊√N⌋)]` and
the sum over `k ∈ [π(⌊√N⌋) + 1, π(N / 2)]` of `π(N / p_{k-1})` equals `π(⌊√N⌋) ^ 2`. -/
theorem sum_Icc_primeCounting_div_sub_eq_sq (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) -
      ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt N) + 1) (Nat.primeCounting (N / 2)),
        Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) =
      (Nat.primeCounting (Nat.sqrt N)) ^ 2 := by
  rw [sum_Icc_primeCounting_div_eq_add_sq, Nat.add_sub_cancel_left]

/-- Integer-valued prime-counting identity over `Finset.Icc`. -/
theorem sum_Icc_primeCounting_div_sub_eq_sq_int (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) -
      ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt N) + 1) (Nat.primeCounting (N / 2)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ) =
      (Nat.primeCounting (Nat.sqrt N) : ℤ) ^ 2 := by
  have h :
      (∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) =
        (∑ k ∈ Icc (Nat.primeCounting (Nat.sqrt N) + 1) (Nat.primeCounting (N / 2)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℤ)) +
          (Nat.primeCounting (Nat.sqrt N) : ℤ) ^ 2 := by
    exact_mod_cast sum_Icc_primeCounting_div_eq_add_sq N
  linarith

/-- Zero-indexed `Finset.range`/`Finset.Ico` form of the integer-valued prime-counting
identity. -/
theorem sum_range_primeCounting_div_sub_eq_sq_int (N : ℕ) :
    (∑ k ∈ Finset.range (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime k) : ℤ)) -
      ∑ k ∈ Finset.Ico (Nat.primeCounting (Nat.sqrt N)) (Nat.primeCounting (N / 2)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime k) : ℤ) =
      (Nat.primeCounting (Nat.sqrt N) : ℤ) ^ 2 := by
  rw [← Nat.Ico_zero_eq_range,
    ← sum_Icc_add_one_eq_sum_Ico 0 (Nat.primeCounting (Nat.sqrt N))
      fun k ↦ (Nat.primeCounting (N / Nat.nth Nat.Prime k) : ℤ),
    Nat.zero_add,
    ← sum_Icc_add_one_eq_sum_Ico (Nat.primeCounting (Nat.sqrt N)) (Nat.primeCounting (N / 2))
      fun k ↦ (Nat.primeCounting (N / Nat.nth Nat.Prime k) : ℤ)]
  exact sum_Icc_primeCounting_div_sub_eq_sq_int N

/-- Real-cast prime-counting identity over `Finset.Icc`. -/
theorem sum_Icc_primeCounting_div_sub_eq_sq_real (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℝ)) -
      ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt N) + 1) (Nat.primeCounting (N / 2)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℝ) =
      (Nat.primeCounting (Nat.sqrt N) : ℝ) ^ 2 := by
  have hint := sum_Icc_primeCounting_div_sub_eq_sq_int N
  have hreal := congrArg (Int.cast (R := ℝ)) hint
  simpa using hreal

end IdentityTheorem

section RepairedStepAndErratum

/-- Repaired rational intermediate simplification steps for `(semiprimeCounting N : ℚ)`, matching
the algebraic expansion of `∑ k ∈ Icc 1 (π(⌊√N⌋)), (π(N / p_{k-1}) - k + 1)`. -/
theorem repaired_proof_step_eq (N : ℕ) :
    (semiprimeCounting N : ℚ) =
        (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
          ((Nat.primeCounting (Nat.sqrt N) : ℚ) ^ 2 + Nat.primeCounting (Nat.sqrt N) -
            2 * Nat.primeCounting (Nat.sqrt N)) / 2 ∧
      (semiprimeCounting N : ℚ) =
        (2 * (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
            (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
          (Nat.primeCounting (Nat.sqrt N) : ℚ) ^ 2 + Nat.primeCounting (Nat.sqrt N)) / 2 := by
  have hq :
      (2 : ℚ) * (semiprimeCounting N : ℚ) =
        2 * (∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt N)),
            (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
          (Nat.primeCounting (Nat.sqrt N) : ℚ) ^ 2 + Nat.primeCounting (Nat.sqrt N) := by
    exact_mod_cast two_mul_semiprimeCounting_cast_eq_int N
  constructor <;> linarith

/-- The mis-signed intermediate expression
`∑ k ∈ Icc 1 (π(⌊√N⌋)), π(N / p_{k-1}) - (π(⌊√N⌋)^2 - π(⌊√N⌋) + 2π(⌊√N⌋))/2` evaluates to
`(semiprimeCounting N : ℚ) - π(⌊√N⌋)`. -/
theorem erratum2_proof_step_eq_sub (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
        ((Nat.primeCounting (Nat.sqrt N) : ℚ) ^ 2 - Nat.primeCounting (Nat.sqrt N) +
          2 * Nat.primeCounting (Nat.sqrt N)) / 2 =
      (semiprimeCounting N : ℚ) - Nat.primeCounting (Nat.sqrt N) := by
  have hrep := (repaired_proof_step_eq N).1
  linarith

/-- Whenever `0 < Nat.primeCounting (Nat.sqrt N)`, the mis-signed intermediate expression differs
from `(semiprimeCounting N : ℚ)`. -/
theorem erratum2_proof_step_ne_of_pos {N : ℕ} (hN : 0 < Nat.primeCounting (Nat.sqrt N)) :
    (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
        (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
        ((Nat.primeCounting (Nat.sqrt N) : ℚ) ^ 2 - Nat.primeCounting (Nat.sqrt N) +
          2 * Nat.primeCounting (Nat.sqrt N)) / 2 ≠
      (semiprimeCounting N : ℚ) := by
  rw [erratum2_proof_step_eq_sub]
  have hpos : (0 : ℚ) < Nat.primeCounting (Nat.sqrt N) := Nat.cast_pos.mpr hN
  linarith

/-- At `N = 25`, the mis-signed intermediate expression evaluates to `6`. -/
theorem erratum2_proof_step_25_eq :
    (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 25)),
        (Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
        ((Nat.primeCounting (Nat.sqrt 25) : ℚ) ^ 2 - Nat.primeCounting (Nat.sqrt 25) +
          2 * Nat.primeCounting (Nat.sqrt 25)) / 2 = 6 := by
  rw [erratum2_proof_step_eq_sub, semiprimeCounting_25]
  have hp := primeCounting_small_values
  have hsqrt : Nat.sqrt 25 = 5 := nat_sqrt_eq (by decide) (by decide)
  rw [hsqrt, hp.2.2.2.2.1]
  norm_num

/-- Counterexample at `N = 25` showing that the mis-signed intermediate expression differs from
`(semiprimeCounting 25 : ℚ)`. -/
theorem erratum2_proof_step_counterexample :
    (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 25)),
        (Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
        ((Nat.primeCounting (Nat.sqrt 25) : ℚ) ^ 2 - Nat.primeCounting (Nat.sqrt 25) +
          2 * Nat.primeCounting (Nat.sqrt 25)) / 2 ≠
      (semiprimeCounting 25 : ℚ) := by
  rw [erratum2_proof_step_25_eq, semiprimeCounting_25]
  norm_num

/-- Refutation of the mis-signed intermediate identity across all `N : ℕ`. -/
theorem erratum2_proof_step_not_forall :
    ¬ ∀ N : ℕ,
      (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt N)),
          (Nat.primeCounting (N / Nat.nth Nat.Prime (k - 1)) : ℚ)) -
        ((Nat.primeCounting (Nat.sqrt N) : ℚ) ^ 2 - Nat.primeCounting (Nat.sqrt N) +
          2 * Nat.primeCounting (Nat.sqrt N)) / 2 =
      (semiprimeCounting N : ℚ) := by
  intro hall
  exact erratum2_proof_step_counterexample (hall 25)

end RepairedStepAndErratum

section Witnesses

/-- At `N = 25`, the first sum `∑ k ∈ Icc 1 (π(⌊√25⌋)), π(25 / p_{k-1})` equals `12`. -/
theorem example2_lhs_first_25 :
    ∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 25)),
      Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) = 12 := by
  have hp := primeCounting_small_values
  have hnth := nth_prime_small_values
  have hsqrt : Nat.sqrt 25 = 5 := nat_sqrt_eq (by decide) (by decide)
  have hIcc : (Icc 1 3 : Finset ℕ) = {1, 2, 3} := by decide
  rw [hsqrt, hp.2.2.2.2.1, hIcc, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [Nat.sub_self, Nat.reduceSub, hnth.1, hnth.2.1, hnth.2.2.1]
  have h25_2 : 25 / 2 = 12 := by decide
  have h25_3 : 25 / 3 = 8 := by decide
  have h25_5 : 25 / 5 = 5 := by decide
  rw [h25_2, h25_3, h25_5, hp.2.2.2.2.2.2.2.2.2.2, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.1]
  decide

/-- At `N = 25`, the second sum `∑ k ∈ Icc (π(⌊√25⌋) + 1) (π(25 / 2)), π(25 / p_{k-1})`
equals `3`. -/
theorem example2_lhs_second_25 :
    ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt 25) + 1) (Nat.primeCounting (25 / 2)),
      Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) = 3 := by
  have hp := primeCounting_small_values
  have hnth := nth_prime_small_values
  have hsqrt : Nat.sqrt 25 = 5 := nat_sqrt_eq (by decide) (by decide)
  have h25_2 : 25 / 2 = 12 := by decide
  have hIcc : (Icc 4 5 : Finset ℕ) = {4, 5} := by decide
  rw [hsqrt, hp.2.2.2.2.1, h25_2, hp.2.2.2.2.2.2.2.2.2.2, hIcc,
    sum_insert (by decide), sum_singleton]
  simp only [Nat.reduceSub, hnth.2.2.2.1, hnth.2.2.2.2]
  have h25_7 : 25 / 7 = 3 := by decide
  have h25_11 : 25 / 11 = 2 := by decide
  rw [h25_7, h25_11, hp.2.2.1, hp.2.1]

/-- At `N = 25`, `(π(⌊√25⌋)) ^ 2 = 9`. -/
theorem example2_rhs_25 : (Nat.primeCounting (Nat.sqrt 25)) ^ 2 = 9 := by
  have hp := primeCounting_small_values
  have hsqrt : Nat.sqrt 25 = 5 := nat_sqrt_eq (by decide) (by decide)
  rw [hsqrt, hp.2.2.2.2.1]
  decide

/-- Numerical verification of the prime-counting identity at `N = 25` (`12 - 3 = 9`). -/
theorem example2_identity_25 :
    ∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 25)),
        Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) -
      ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt 25) + 1) (Nat.primeCounting (25 / 2)),
        Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) = 9 ∧
      (Nat.primeCounting (Nat.sqrt 25)) ^ 2 = 9 := by
  rw [example2_lhs_first_25, example2_lhs_second_25, example2_rhs_25]
  exact ⟨rfl, rfl⟩

/-- Nontrivial numerical verification of the prime-counting identity at `N = 10`:
the first sum equals `5`, the second sum equals `1`, their difference equals `4`, and
`π(⌊√10⌋) ^ 2 = 4`. -/
theorem identity_witness_ten :
    ∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 10)),
        Nat.primeCounting (10 / Nat.nth Nat.Prime (k - 1)) = 5 ∧
      ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt 10) + 1) (Nat.primeCounting (10 / 2)),
        Nat.primeCounting (10 / Nat.nth Nat.Prime (k - 1)) = 1 ∧
      ∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 10)),
          Nat.primeCounting (10 / Nat.nth Nat.Prime (k - 1)) -
        ∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt 10) + 1) (Nat.primeCounting (10 / 2)),
          Nat.primeCounting (10 / Nat.nth Nat.Prime (k - 1)) = 4 ∧
      (Nat.primeCounting (Nat.sqrt 10)) ^ 2 = 4 := by
  have hp := primeCounting_small_values
  have hnth := nth_prime_small_values
  have hsqrt : Nat.sqrt 10 = 3 := nat_sqrt_eq (by decide) (by decide)
  have h10_2 : 10 / 2 = 5 := by decide
  have h10_3 : 10 / 3 = 3 := by decide
  have h10_5 : 10 / 5 = 2 := by decide
  have hIcc1 : (Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hIcc2 : (Icc 3 3 : Finset ℕ) = {3} := by decide
  have hf1 :
      ∑ k ∈ Icc 1 (Nat.primeCounting (Nat.sqrt 10)),
        Nat.primeCounting (10 / Nat.nth Nat.Prime (k - 1)) = 5 := by
    rw [hsqrt, hp.2.2.1, hIcc1, sum_insert (by decide), sum_singleton]
    simp only [Nat.sub_self, Nat.reduceSub, hnth.1, hnth.2.1]
    rw [h10_2, h10_3, hp.2.2.2.2.1, hp.2.2.1]
  have hf2 :
      ∑ k ∈ Icc (Nat.primeCounting (Nat.sqrt 10) + 1) (Nat.primeCounting (10 / 2)),
        Nat.primeCounting (10 / Nat.nth Nat.Prime (k - 1)) = 1 := by
    rw [hsqrt, hp.2.2.1, h10_2, hp.2.2.2.2.1, hIcc2, sum_singleton]
    simp only [Nat.reduceSub, hnth.2.2.1]
    rw [h10_5, hp.2.1]
  have hrhs : (Nat.primeCounting (Nat.sqrt 10)) ^ 2 = 4 := by
    rw [hsqrt, hp.2.2.1]
    decide
  rw [hf1, hf2, hrhs]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Witnesses

section RealCutoffs

/-- Real-cutoff prime-counting identity (`ℝ`-valued). -/
theorem real_sum_Icc_primeCounting_div_sub_eq_sq (x : ℝ) :
    (∑ k ∈ Finset.Icc 1 (realPrimeCounting (Real.sqrt x)),
        (realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) : ℝ)) -
      ∑ k ∈ Finset.Icc (realPrimeCounting (Real.sqrt x) + 1) (realPrimeCounting (x / 2)),
        (realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) : ℝ) =
      (realPrimeCounting (Real.sqrt x) : ℝ) ^ 2 := by
  have hdiv2 : realPrimeCounting (x / 2) = Nat.primeCounting (⌊x⌋₊ / 2) := by
    simpa using realPrimeCounting_div_natCast x 2
  rw [realPrimeCounting_sqrt, hdiv2]
  simp_rw [realPrimeCounting_div_natCast]
  exact sum_Icc_primeCounting_div_sub_eq_sq_real ⌊x⌋₊

/-- Real-cutoff prime-counting identity (`ℕ`-valued). -/
theorem real_sum_Icc_primeCounting_div_sub_eq_sq_nat (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 (realPrimeCounting (Real.sqrt x)),
        realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) -
      ∑ k ∈ Finset.Icc (realPrimeCounting (Real.sqrt x) + 1) (realPrimeCounting (x / 2)),
        realPrimeCounting (x / Nat.nth Nat.Prime (k - 1)) =
      (realPrimeCounting (Real.sqrt x)) ^ 2 := by
  have hdiv2 : realPrimeCounting (x / 2) = Nat.primeCounting (⌊x⌋₊ / 2) := by
    simpa using realPrimeCounting_div_natCast x 2
  rw [realPrimeCounting_sqrt, hdiv2]
  simp_rw [realPrimeCounting_div_natCast]
  exact sum_Icc_primeCounting_div_sub_eq_sq ⌊x⌋₊

/-- Real-cutoff numerical verification of the prime-counting identity at `x = 25`. -/
theorem real_example2_identity_25 :
    (∑ k ∈ Finset.Icc 1 (realPrimeCounting (Real.sqrt 25)),
        (realPrimeCounting ((25 : ℝ) / Nat.nth Nat.Prime (k - 1)) : ℝ)) = 12 ∧
      (∑ k ∈ Finset.Icc (realPrimeCounting (Real.sqrt 25) + 1)
          (realPrimeCounting ((25 : ℝ) / 2)),
        (realPrimeCounting ((25 : ℝ) / Nat.nth Nat.Prime (k - 1)) : ℝ)) = 3 ∧
      (∑ k ∈ Finset.Icc 1 (realPrimeCounting (Real.sqrt 25)),
          (realPrimeCounting ((25 : ℝ) / Nat.nth Nat.Prime (k - 1)) : ℝ)) -
        ∑ k ∈ Finset.Icc (realPrimeCounting (Real.sqrt 25) + 1)
            (realPrimeCounting ((25 : ℝ) / 2)),
          (realPrimeCounting ((25 : ℝ) / Nat.nth Nat.Prime (k - 1)) : ℝ) = 9 ∧
      (realPrimeCounting (Real.sqrt 25) : ℝ) ^ 2 = 9 := by
  have h25 : (25 : ℝ) = ((25 : ℕ) : ℝ) := by norm_num
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h25, realPrimeCounting_sqrt_natCast 25, h2, realPrimeCounting_nat_div 25 2]
  simp_rw [realPrimeCounting_nat_div 25]
  have h1 :
      (∑ k ∈ Finset.Icc 1 (Nat.primeCounting (Nat.sqrt 25)),
          (Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) : ℝ)) = 12 := by
    exact_mod_cast example2_lhs_first_25
  have h2s :
      (∑ k ∈ Finset.Icc (Nat.primeCounting (Nat.sqrt 25) + 1) (Nat.primeCounting (25 / 2)),
          (Nat.primeCounting (25 / Nat.nth Nat.Prime (k - 1)) : ℝ)) = 3 := by
    exact_mod_cast example2_lhs_second_25
  have h3 : (Nat.primeCounting (Nat.sqrt 25) : ℝ) ^ 2 = 9 := by
    exact_mod_cast example2_rhs_25
  rw [h1, h2s, h3]
  norm_num

end RealCutoffs

end Papers.arxiv_2210_08614
