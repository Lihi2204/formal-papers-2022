module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.GeneratingFunctions
public import Papers.arxiv_2203_11416.Statistics
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Rat.Init

/-!
# Counterexamples and Repaired Identities (`arXiv:2203.11416`)

Explicit counterexample disproofs under standard Lean axioms for literal index, boundary,
exponent, or numerical discrepancies in `main.tex`, together with repaired positive identities
used alongside the main formalization.

## Main declarations

- **Equation (1) (Fibonacci identity)**: `erratum_eq1_sum_fibSeq_Icc_one`.
- **Theorem 2.7, Proof 1**: `erratum_thm2_7_no_k_eq_n` and repaired `sum_Icc_two_sub_one_fibSeq`.
- **Definition 3.6 inline examples**: `erratum_fibStat_132_ne_two`, `erratum_fibStat_231_ne_one`.
- **Theorem 3.7**: `erratum_thm3_7_avA1`, `erratum_thm3_7_avA2`, `erratum_thm3_7_avB1`,
  `erratum_thm3_7_avB2`.
- **Theorem 3.8**: `erratum_thm3_8_avA1_lt`, `erratum_thm3_8_avA2_lt`, `erratum_thm3_8_avB1_lt`,
  `erratum_thm3_8_avB2_lt`, `erratum_thm3_8_avB2_formula`.
- **Theorem 4.1**: `erratum_thm4_1_gfB1`, `erratum_thm4_1_gfB2_laurent`.
- **Theorem 4.3**: `erratum_thm4_3_gfA1`, `erratum_thm4_3_gfA2`, `erratum_thm4_3_gfB1`,
  `erratum_thm4_3_gfB2`, `erratum_thm4_3_proof_b2_fibStat`.
- **Section 4 Fibonacci addition identity**: `erratum_fibSeq_add_printed`, `fibSeq_add`.
- **Theorem 4.4**: `erratum_thm4_4_gfA1`, `erratum_thm4_4_gfA2`, `erratum_thm4_4_gfB1`,
  `erratum_thm4_4_gfB2_const`, `erratum_thm4_4_gfB2_mul`.

## Source correspondence

Corresponds to statements, proofs, and inline examples in `main.tex` (`arXiv:2203.11416v1`):
- `main.tex:241-244` (Equation (1)): `erratum_eq1_sum_fibSeq_Icc_one`.
- `main.tex:368-369` (Theorem 2.7 Proof 1): `erratum_thm2_7_no_k_eq_n`,
  `sum_Icc_two_sub_one_fibSeq`.
- `main.tex:466` (Definition 3.6 inline examples): `erratum_fibStat_132_ne_two`,
  `erratum_fibStat_231_ne_one`.
- `main.tex:468-470` (Theorem 3.7): `erratum_thm3_7_av*`.
- `main.tex:478-483` (Theorem 3.8): `erratum_thm3_8_av*_lt`, `erratum_thm3_8_avB2_formula`.
- `main.tex:505, 507, 513` (Theorem 4.1): `erratum_thm4_1_gfB1`, `erratum_thm4_1_gfB2_laurent`.
- `main.tex:536-549` (Theorem 4.3): `erratum_thm4_3_gf*`, `erratum_thm4_3_proof_b2_fibStat`.
- `main.tex:553` (Fibonacci addition identity): `erratum_fibSeq_add_printed`, `fibSeq_add`.
- `main.tex:555-570` (Theorem 4.4): `erratum_thm4_4_gf*`.
-/

public section

namespace Papers.arxiv_2203_11416

open Finset

/-! ### 1. Enumeration and Fibonacci identity counterexamples -/

section EnumerationErrata

/-- Under `F_0 = F_1 = 1`, summing `F_k` over `1 ≤ k ≤ n` does not equal `F_{n+2} - 1` (at
`n = 1`, the LHS is `1` while the RHS is `2`). -/
theorem erratum_eq1_sum_fibSeq_Icc_one :
    ¬ (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, fibSeq k = fibSeq (n + 2) - 1) := by
  intro h
  have h1 := h 1 le_rfl
  simp only [Finset.Icc_self, Finset.sum_singleton, fibSeq_one] at h1
  have h2 : fibSeq 2 = 2 := by
    rw [show (2 : ℕ) = 0 + 2 by rfl, fibSeq_add_two, fibSeq_zero, fibSeq_one]
  have h3 : fibSeq (1 + 2) = 3 := by rw [fibSeq_add_two, fibSeq_one, h2]
  omega

/-- The top summation index `k = n` cannot realize a prefix `π` in `(π ⊖ 1) ⊕ σ` of total length
`n`. -/
theorem erratum_thm2_7_no_k_eq_n (n : ℕ) : ¬ ∃ t : ℕ, n + 1 + t = n := by omega

/-- Repaired upper-limit identity: for `2 ≤ n`, `∑ k ∈ Icc 2 (n - 1), F_{n-k-1} = F_{n-1} - 1`. -/
theorem sum_Icc_two_sub_one_fibSeq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 (n - 1), fibSeq (n - k - 1) = fibSeq (n - 1) - 1 := by
  have hbij : ∑ k ∈ Finset.Icc 2 (n - 1), fibSeq (n - k - 1) =
      ∑ j ∈ Finset.range (n - 2), fibSeq j := by
    refine Finset.sum_bij (fun k _ ↦ n - k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨n - j - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hbij, sum_fibSeq_range, show n - 2 + 1 = n - 1 by omega]

end EnumerationErrata

/-! ### 2. Statistic and joint-distribution counterexamples -/

section StatisticErrata

/-- Refutation of the printed value `Fib(132) = 2`: in fact `fibStat 132 = 3 ≠ 2`. -/
theorem erratum_fibStat_132_ne_two :
    fibStat (permOfList [1, 3, 2] (by decide) (by decide) (by decide)) ≠ 2 := by
  rw [fibStat_example_132]; decide

/-- Refutation of the printed value `Fib(231) = 1`: in fact `fibStat 231 = 0 ≠ 1`. -/
theorem erratum_fibStat_231_ne_one :
    fibStat (permOfList [2, 3, 1] (by decide) (by decide) (by decide)) ≠ 1 := by
  rw [fibStat_example_231]; decide

/-- Refutation of the unrestricted `F_k` count for `fibStat` on `Av_n(A₁)` (fails at `n = 3,
k = 1`). -/
theorem erratum_thm3_7_avA1 :
    ¬ (∀ n k : ℕ, 1 ≤ k → k ≤ n → #{ω ∈ avA1 n | fibStat ω = k} = fibSeq k) := by
  intro h
  have h1 := h 3 1 le_rfl (by omega)
  rw [card_avA1_fibStat_eq_zero (by omega) (by omega), fibSeq_one] at h1
  omega

/-- Refutation of the unrestricted `F_k` count for `fibStat` on `Av_n(A₂)` (fails at `n = 3,
k = 1`). -/
theorem erratum_thm3_7_avA2 :
    ¬ (∀ n k : ℕ, 1 ≤ k → k ≤ n → #{ω ∈ avA2 n | fibStat ω = k} = fibSeq k) := by
  intro h
  have h1 := h 3 1 le_rfl (by omega)
  rw [card_avA2_fibStat_eq_zero (by omega) (by omega), fibSeq_one] at h1
  omega

/-- Refutation of the unrestricted `F_k` count for `fibStat` on `Av_n(B₁)` (fails at `n = 3,
k = 1`). -/
theorem erratum_thm3_7_avB1 :
    ¬ (∀ n k : ℕ, 1 ≤ k → k ≤ n → #{ω ∈ avB1 n | fibStat ω = k} = fibSeq k) := by
  intro h
  have h1 := h 3 1 le_rfl (by omega)
  rw [card_avB1_fibStat_eq_zero (by omega) (by omega), fibSeq_one] at h1
  omega

/-- Refutation of the unrestricted `F_k` count for `fibStat` on `Av_n(B₂)` (fails at `n = 3,
k = 1`). -/
theorem erratum_thm3_7_avB2 :
    ¬ (∀ n k : ℕ, 1 ≤ k → k ≤ n → #{ω ∈ avB2 n | fibStat ω = k} = fibSeq k) := by
  intro h
  have h1 := h 3 1 le_rfl (by omega)
  rw [card_avB2_fibStat_eq_zero (by omega) (by omega), fibSeq_one] at h1
  omega

/-- Refutation of the `k < n` joint-distribution formula for `Av_n(A₁)` even with well-defined
binomials (at `n = 3, k = 1, j = 3`, `1.choose 0 = 1 ≠ 0`). -/
theorem erratum_thm3_8_avA1_lt :
    ¬ (∀ n k j : ℕ, 1 ≤ k → k < n →
      (0 : ℤ) ≤ (j : ℤ) - 3 → (j : ℤ) - 3 ≤ (k : ℤ) - j + 3 →
      #{ω ∈ avA1 n | invCount ω = j ∧ fibStat ω = k} =
        ((k : ℤ) - j + 3).toNat.choose ((j : ℤ) - 3).toNat) := by
  intro h
  have h1 := h 3 1 3 le_rfl (by omega) (by omega) (by omega)
  rw [card_avA1_invCount_fibStat_eq_zero (by omega) (by omega)] at h1
  norm_num at h1

/-- Refutation of the `k < n` joint-distribution formula for `Av_n(A₂)` even with well-defined
binomials (at `n = 3, k = 1, j = 2`, `1.choose 0 = 1 ≠ 0`). -/
theorem erratum_thm3_8_avA2_lt :
    ¬ (∀ n k j : ℕ, 1 ≤ k → k < n →
      (0 : ℤ) ≤ (j : ℤ) - 2 → (j : ℤ) - 2 ≤ (k : ℤ) - j + 2 →
      #{ω ∈ avA2 n | invCount ω = j ∧ fibStat ω = k} =
        ((k : ℤ) - j + 2).toNat.choose ((j : ℤ) - 2).toNat) := by
  intro h
  have h1 := h 3 1 2 le_rfl (by omega) (by omega) (by omega)
  rw [card_avA2_invCount_fibStat_eq_zero (by omega) (by omega)] at h1
  norm_num at h1

/-- Refutation of the `k < n` joint-distribution formula for `Av_n(B₁)` even with well-defined
binomials (at `n = 3, k = 1, j = 1`, `1.choose 0 = 1 ≠ 0`). -/
theorem erratum_thm3_8_avB1_lt :
    ¬ (∀ n k j : ℕ, 1 ≤ k → k < n →
      (0 : ℤ) ≤ (j : ℤ) - ((n - k).choose 2 : ℕ) →
      (j : ℤ) - ((n - k).choose 2 : ℕ) ≤ (k : ℤ) - j + ((n - k).choose 2 : ℕ) →
      #{ω ∈ avB1 n | invCount ω = j ∧ fibStat ω = k} =
        ((k : ℤ) - j + ((n - k).choose 2 : ℕ)).toNat.choose
          ((j : ℤ) - ((n - k).choose 2 : ℕ)).toNat) := by
  intro h
  have h1 := h 3 1 1 le_rfl (by omega) (by decide) (by decide)
  rw [card_avB1_invCount_fibStat_eq_zero (by omega) (by omega)] at h1
  revert h1; decide

/-- Refutation of the `k < n` joint-distribution formula for `Av_n(B₂)` even with well-defined
binomials (at `n = 3, k = 1, j = 1`, `1.choose 0 = 1 ≠ 0`). -/
theorem erratum_thm3_8_avB2_lt :
    ¬ (∀ n k j : ℕ, 1 ≤ k → k < n →
      (0 : ℤ) ≤ (j : ℤ) + k + 1 - n → (j : ℤ) + k + 1 - n ≤ 2 * (k : ℤ) + j + 1 - n →
      #{ω ∈ avB2 n | invCount ω = j ∧ fibStat ω = k} =
        (2 * (k : ℤ) + j + 1 - n).toNat.choose ((j : ℤ) + k + 1 - n).toNat) := by
  intro h
  have h1 := h 3 1 1 le_rfl (by omega) (by omega) (by omega)
  rw [card_avB2_invCount_fibStat_eq_zero (by omega) (by omega)] at h1
  norm_num at h1

/-- Refutation of the printed `Av_n(B₂)` joint-distribution numerator `2k + j + 1 - n` even under
`k + 3 ≤ n` and well-defined binomials (at `n = 5, k = 2, j = 4`, `0 ≠ 6`). -/
theorem erratum_thm3_8_avB2_formula :
    ¬ (∀ n k j : ℕ, 1 ≤ k → k + 3 ≤ n →
      (0 : ℤ) ≤ (j : ℤ) + k + 1 - n → (j : ℤ) + k + 1 - n ≤ 2 * (k : ℤ) + j + 1 - n →
      #{ω ∈ avB2 n | invCount ω = j ∧ fibStat ω = k} =
        (2 * (k : ℤ) + j + 1 - n).toNat.choose ((j : ℤ) + k + 1 - n).toNat) := by
  intro h
  have h1 := h 5 2 4 (by omega) (by omega) (by omega) (by omega)
  rw [card_avB2_invCount_fibStat (by omega)] at h1
  norm_num [combChoose_def] at h1
  revert h1; decide

end StatisticErrata

/-! ### 3. Generating-function and Fibonacci addition counterexamples -/

section GeneratingFunctionErrata

private lemma eval_vVar_int (v₀ q₀ : ℤ) : MvPolynomial.eval ![v₀, q₀] vVar = v₀ := by
  rw [vVar_def, MvPolynomial.eval_X]; rfl

private lemma eval_qVar_int (v₀ q₀ : ℤ) : MvPolynomial.eval ![v₀, q₀] qVar = q₀ := by
  rw [qVar_def, MvPolynomial.eval_X]; rfl

private lemma eval₂_qVar_rat (v₀ q₀ : ℚ) :
    MvPolynomial.eval₂ (Int.castRingHom ℚ) ![v₀, q₀] qVar = q₀ := by
  rw [qVar_def, MvPolynomial.eval₂_X]; rfl

private lemma eval₂_vVar_rat (v₀ q₀ : ℚ) :
    MvPolynomial.eval₂ (Int.castRingHom ℚ) ![v₀, q₀] vVar = v₀ := by
  rw [vVar_def, MvPolynomial.eval₂_X]; rfl

private lemma eval₂_rat_fibPolyVQ (n : ℕ) (v₀ q₀ : ℚ) :
    MvPolynomial.eval₂ (Int.castRingHom ℚ) ![v₀, q₀] (fibPolyVQ n) =
      Polynomial.eval₂ (Int.castRingHom ℚ) q₀ (fibPoly n) := by
  rw [fibPolyVQ_def, fibPoly_def]
  change (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![v₀, q₀]) _ =
    (Polynomial.eval₂RingHom (Int.castRingHom ℚ) q₀) _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [map_pow, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    MvPolynomial.coe_eval₂Hom, eval₂_qVar_rat]

/-- Refutation of the printed `q^(j.choose 2)` exponent in the closed form for `gfB1 n` (at `n = 3`
and `(v, q) = (0, 2)`, `8 ≠ 1`). -/
theorem erratum_thm4_1_gfB1 :
    ¬ (∀ n : ℕ, 3 ≤ n →
      gfB1 n = fibPolyVQ n * vVar ^ n +
        ∑ j ∈ Finset.Icc 0 (n - 3), qVar ^ j.choose 2 * vVar ^ j * fibPolyVQ j) := by
  intro h
  have h3 := congrArg (MvPolynomial.eval ![0, 2]) (h 3 le_rfl)
  rw [gfB1_eq_Icc le_rfl] at h3
  simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton, pow_zero, map_add, map_mul,
    map_pow, eval_vVar_int, eval_qVar_int, fibPolyVQ_zero] at h3
  norm_num at h3

/-- Refutation of the printed `q^(j - 1)` exponent in `gfB2 n` even over Laurent-style rational
evaluation at nonzero `(v₀, q₀)` (at `n = 3, v₀ = 1, q₀ = 2`, `9 ≠ 11/2`). -/
theorem erratum_thm4_1_gfB2_laurent :
    ¬ (∀ (n : ℕ) (v₀ q₀ : ℚ), 3 ≤ n → v₀ ≠ 0 → q₀ ≠ 0 →
      MvPolynomial.eval₂ (Int.castRingHom ℚ) ![v₀, q₀] (gfB2 n) =
        Polynomial.eval₂ (Int.castRingHom ℚ) q₀ (fibPoly n) * v₀ ^ n +
          ∑ j ∈ Finset.Icc 0 (n - 3),
            q₀ ^ ((j : ℤ) - 1) * v₀ ^ j *
              Polynomial.eval₂ (Int.castRingHom ℚ) q₀ (fibPoly j)) := by
  intro h
  have h3 := h 3 1 2 le_rfl one_ne_zero (by norm_num)
  have hf3 : Polynomial.eval₂ (Int.castRingHom ℚ) (2 : ℚ) (fibPoly 3) = 5 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, fibPoly_add_two 1, fibPoly_two, fibPoly_one]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one, Polynomial.eval₂_X]
    norm_num
  rw [gfB2_eq_Icc le_rfl] at h3
  change (MvPolynomial.eval₂Hom (Int.castRingHom ℚ) ![1, 2]) _ = _ at h3
  simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton, pow_zero, map_add, map_mul,
    map_pow, MvPolynomial.coe_eval₂Hom, eval₂_vVar_rat, eval₂_qVar_rat, eval₂_rat_fibPolyVQ,
    fibPoly_zero, Polynomial.eval₂_one, fibPolyVQ_zero, map_one, hf3] at h3
  norm_num [zpow_neg_one] at h3

/-- Refutation of the `2 ≤ n` recurrence bound for `gfA1 n` (at `n = 2, (v, q) = (0, 1)`,
`0 ≠ 1`). -/
theorem erratum_thm4_3_gfA1 :
    ¬ (∀ n : ℕ, 2 ≤ n →
      gfA1 n = qVar ^ 3 + vVar * gfA1 (n - 1) + qVar * vVar ^ 2 * gfA1 (n - 2)) := by
  intro h
  have h2 := congrArg (MvPolynomial.eval ![0, 1]) (h 2 le_rfl)
  rw [gfA1_two] at h2
  simp only [map_add, map_mul, map_pow, eval_vVar_int, eval_qVar_int] at h2
  norm_num at h2

/-- Refutation of the `2 ≤ n` recurrence bound for `gfA2 n` (at `n = 2, (v, q) = (0, 1)`,
`0 ≠ 1`). -/
theorem erratum_thm4_3_gfA2 :
    ¬ (∀ n : ℕ, 2 ≤ n →
      gfA2 n = qVar ^ 2 + vVar * gfA2 (n - 1) + qVar * vVar ^ 2 * gfA2 (n - 2)) := by
  intro h
  have h2 := congrArg (MvPolynomial.eval ![0, 1]) (h 2 le_rfl)
  rw [gfA2_two] at h2
  simp only [map_add, map_mul, map_pow, eval_vVar_int, eval_qVar_int] at h2
  norm_num at h2

/-- Refutation of the `2 ≤ n` recurrence bound for `gfB1 n` (at `n = 2, (v, q) = (0, 1)`,
`0 ≠ 1`). -/
theorem erratum_thm4_3_gfB1 :
    ¬ (∀ n : ℕ, 2 ≤ n →
      gfB1 n = qVar ^ n.choose 2 + vVar * gfB1 (n - 1) + qVar * vVar ^ 2 * gfB1 (n - 2)) := by
  intro h
  have h2 := congrArg (MvPolynomial.eval ![0, 1]) (h 2 le_rfl)
  rw [gfB1_two] at h2
  simp only [map_add, map_mul, map_pow, eval_vVar_int, eval_qVar_int] at h2
  norm_num at h2

/-- Refutation of the `2 ≤ n` recurrence bound for `gfB2 n` (at `n = 2, (v, q) = (0, 1)`,
`0 ≠ 1`). -/
theorem erratum_thm4_3_gfB2 :
    ¬ (∀ n : ℕ, 2 ≤ n →
      gfB2 n = qVar ^ (n - 1) + vVar * gfB2 (n - 1) + qVar * vVar ^ 2 * gfB2 (n - 2)) := by
  intro h
  have h2 := congrArg (MvPolynomial.eval ![0, 1]) (h 2 le_rfl)
  rw [gfB2_two] at h2
  simp only [map_add, map_mul, map_pow, eval_vVar_int, eval_qVar_int] at h2
  norm_num at h2

/-- Refutation of the Theorem 4.3 proof claim (`main.tex:549`) that `π = 2, 3, ..., n, 1` in
`Av_n(B₂)` satisfies `Fib(π) = n - 1` (`n = m + 1`): in fact `fibStat (1_m ⊖ 1) = 0 ≠ m` for
all `2 ≤ m` (`3 ≤ n`). -/
theorem erratum_thm4_3_proof_b2_fibStat :
    ¬ (∀ m : ℕ, 2 ≤ m →
      fibStat (permSkewSum (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin 1))) = m) := by
  intro h
  have h2 := h 2 le_rfl
  rw [fibStat_permSkewSum_one_one le_rfl] at h2
  omega

/-- Under `F_0 = F_1 = 1`, the printed addition formula `F_{n+m} = F_{n-1} F_m + F_n F_{m-1}` fails
(at `m = n = 2`, `5 ≠ 4`). -/
theorem erratum_fibSeq_add_printed :
    ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      fibSeq (n + m) = fibSeq (n - 1) * fibSeq m + fibSeq n * fibSeq (m - 1)) := by
  intro h
  have h22 := h 2 2 le_rfl le_rfl
  simp [fibSeq_add_two, fibSeq_zero, fibSeq_one] at h22

private lemma fibSeq_succ_add (a b : ℕ) :
    fibSeq ((a + 1) + (b + 1)) =
      fibSeq (a + 1) * fibSeq (b + 1) + fibSeq a * fibSeq b := by
  induction a using Nat.twoStepInduction with
  | zero =>
    simp only [zero_add, fibSeq_one, fibSeq_zero, one_mul]
    rw [show 1 + (b + 1) = b + 2 by omega, fibSeq_add_two, add_comm]
  | one =>
    have h2 : fibSeq 2 = 2 := by simp [fibSeq_add_two, fibSeq_zero, fibSeq_one]
    simp only [Nat.reduceAdd, h2, fibSeq_one, one_mul]
    rw [show 2 + (b + 1) = (b + 1) + 2 by omega, fibSeq_add_two, fibSeq_add_two]
    ring
  | more k ih0 ih1 =>
    rw [show k + 2 + 1 + (b + 1) = (k + 1 + (b + 1)) + 2 by omega, fibSeq_add_two,
      show k + 1 + (b + 1) + 1 = (k + 1 + 1) + (b + 1) by omega, ih1, ih0,
      show k + 2 + 1 = (k + 1) + 2 by omega, fibSeq_add_two (k + 1),
      show k + 1 + 1 = k + 2 by omega, fibSeq_add_two k]
    ring

/-- Repaired Fibonacci addition formula under `F_0 = F_1 = 1`: `F_{m+n} = F_m F_n + F_{m-1} F_{n-1}`
for all `1 ≤ m, n`. -/
theorem fibSeq_add {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    fibSeq (m + n) = fibSeq m * fibSeq n + fibSeq (m - 1) * fibSeq (n - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using fibSeq_succ_add a b

/-- Refutation of the printed addition formula for `G_{m+n}^{A₁}(v, q)` (at `m = n = 2` and
`(v, q) = (2, 1)`, `83 ≠ 99`). -/
theorem erratum_thm4_4_gfA1 :
    ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      gfA1 (m + n) =
        vVar ^ n * gfA1 m * fibPolyVQ n +
          vVar ^ (n + 2) * qVar * gfA1 (m - 1) * fibPolyVQ (n - 1) +
          vVar ^ (n - 1) * qVar ^ 3 * fibPolyVQ (n - 1) +
          vVar ^ (n - 2) * qVar ^ 3 * fibPolyVQ (n - 2) +
          gfA1 n - vVar ^ n * fibPolyVQ n) := by
  intro h
  have h22 := congrArg (MvPolynomial.eval ![2, 1]) (h 2 2 le_rfl le_rfl)
  rw [gfA1_add le_rfl le_rfl, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
    gfA1_one, gfA1_two, fibPolyVQ_zero, fibPolyVQ_one, fibPolyVQ_two] at h22
  simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_vVar_int, eval_qVar_int] at h22
  norm_num at h22

/-- Refutation of the printed addition formula for `G_{m+n}^{A₂}(v, q)` (at `m = n = 2` and
`(v, q) = (2, 1)`, `83 ≠ 99`). -/
theorem erratum_thm4_4_gfA2 :
    ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      gfA2 (m + n) =
        vVar ^ n * gfA2 m * fibPolyVQ n +
          vVar ^ (n + 2) * qVar * gfA2 (m - 1) * fibPolyVQ (n - 1) +
          vVar ^ (n - 1) * qVar ^ 2 * fibPolyVQ (n - 1) +
          vVar ^ (n - 2) * qVar ^ 2 * fibPolyVQ (n - 2) +
          gfA2 n - vVar ^ n * fibPolyVQ n) := by
  intro h
  have h22 := congrArg (MvPolynomial.eval ![2, 1]) (h 2 2 le_rfl le_rfl)
  rw [gfA2_add le_rfl le_rfl, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
    gfA2_one, gfA2_two, fibPolyVQ_zero, fibPolyVQ_one, fibPolyVQ_two] at h22
  simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_vVar_int, eval_qVar_int] at h22
  norm_num at h22

/-- Refutation of the printed addition formula for `G_{m+n}^{B₁}(v, q)` (at `m = n = 2` and
`(v, q) = (1, 1)`, `7 ≠ 9`). -/
theorem erratum_thm4_4_gfB1 :
    ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      gfB1 (m + n) =
        vVar ^ n * gfB1 m * fibPolyVQ n +
          vVar ^ (n + 2) * qVar * gfB1 (m - 1) * fibPolyVQ (n - 1) +
          vVar ^ m.choose 2 *
            ∑ i ∈ Finset.Icc 0 n,
              vVar ^ i * fibPolyVQ i * qVar ^ (i.choose 2 + i * m)) := by
  intro h
  have h22 := congrArg (MvPolynomial.eval ![1, 1]) (h 2 2 le_rfl le_rfl)
  rw [gfB1_add le_rfl le_rfl, show (2 - 1 : ℕ) = 1 by rfl,
    show Finset.Icc 0 2 = Finset.range 3 by decide] at h22
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gfB1_one, gfB1_two, fibPolyVQ_zero,
    fibPolyVQ_one, fibPolyVQ_two, map_add, map_mul, map_pow, map_one,
    eval_vVar_int, eval_qVar_int] at h22
  norm_num at h22

/-- Refutation of the printed addition formula for `G_{m+n}^{B₂}(v, q)` interpreting the factor
`F_{n-1}(v, q)` as `F_{n-1}(q)` (at `m = n = 2` and `(v, q) = (1, 1)`, `7 ≠ 6`). -/
theorem erratum_thm4_4_gfB2_const :
    ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      gfB2 (m + n) =
        vVar ^ n * gfB2 m * fibPolyVQ n +
          qVar * vVar ^ (n + 2) * gfB2 (m - 1) * fibPolyVQ (n - 1) +
          qVar ^ m * vVar ^ (n - 1) * fibPolyVQ (n - 1) +
          qVar ^ m * (gfB2 n - vVar ^ n * fibPolyVQ n)) := by
  intro h
  have h22 := congrArg (MvPolynomial.eval ![1, 1]) (h 2 2 le_rfl le_rfl)
  rw [gfB2_add le_rfl le_rfl, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
    gfB2_one, gfB2_two, fibPolyVQ_zero, fibPolyVQ_one, fibPolyVQ_two] at h22
  simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_vVar_int, eval_qVar_int] at h22
  norm_num at h22

/-- Refutation of the printed addition formula for `G_{m+n}^{B₂}(v, q)` interpreting the factor
`F_{n-1}(v, q)` as `v^{n-1} F_{n-1}(q)` (at `m = n = 2` and `(v, q) = (1, 1)`, `7 ≠ 6`). -/
theorem erratum_thm4_4_gfB2_mul :
    ¬ (∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
      gfB2 (m + n) =
        vVar ^ n * gfB2 m * fibPolyVQ n +
          qVar * vVar ^ (n + 2) * gfB2 (m - 1) * (vVar ^ (n - 1) * fibPolyVQ (n - 1)) +
          qVar ^ m * vVar ^ (n - 1) * fibPolyVQ (n - 1) +
          qVar ^ m * (gfB2 n - vVar ^ n * fibPolyVQ n)) := by
  intro h
  have h22 := congrArg (MvPolynomial.eval ![1, 1]) (h 2 2 le_rfl le_rfl)
  rw [gfB2_add le_rfl le_rfl, show (2 - 1 : ℕ) = 1 by rfl, show (2 - 2 : ℕ) = 0 by rfl,
    gfB2_one, gfB2_two, fibPolyVQ_zero, fibPolyVQ_one, fibPolyVQ_two] at h22
  simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_vVar_int, eval_qVar_int] at h22
  norm_num at h22

end GeneratingFunctionErrata

end Papers.arxiv_2203_11416
