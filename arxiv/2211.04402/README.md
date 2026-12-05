# Summation Problem Revisited -- More Robust Computation (`arXiv:2211.04402`)

Lean 4 (`v4.36.0`) formalization of Vaclav Skala, *Summation Problem Revisited -- More Robust
Computation* (`arXiv:2211.04402`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Summation Problem Revisited -- More Robust Computation*
- **Author(s)**: Vaclav Skala
- **Copyright**: Copyright © 2022 Vaclav Skala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04402 (`arXiv:2211.04402`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, algebraic identities, bit-level IEEE 754
floating-point operations, summation algorithms, exactness proofs, and complexity bounds in
`arXiv:2211.04402`:

- **Interval arithmetic, Rump's example, and benchmark identities**
  ([`IntervalAndExamples.lean`](Papers/arxiv_2211_04402/IntervalAndExamples.lean)):
  Closed real intervals `[lo, hi]` with sound and tight addition, subtraction, multiplication,
  and zero-avoiding division (Section 3.1), exact evaluation of Rump's polynomial at
  `(77617, 33096)` to `-54767 / 66192` inside its 40-digit enclosure (Section 2, Eqs. (6)–(7)),
  reversal invariance of exact harmonic sums (Eqs. (4)–(5)), and all Section 6 benchmark
  identities and limits (Eqs. (13)–(21)).
- **IEEE 754 binary formats and bit-level exponent operations**
  ([`IEEE754BitOps.lean`](Papers/arxiv_2211_04402/IEEE754BitOps.lean)):
  Formalization of the Table 2 IEEE 754-2008 binary interchange formats (`Half`, `Single`,
  `Double`, `Extended`, `Quad`) and the Table 3 `UInt16` union bit-mask operations
  (Sections 3.2–3.4), proving exact exponent extraction, redundancy of the trailing unsigned
  `MASK_1` mask, sign- and mantissa-preserving exponent rewriting, and exact scaling by `2`
  and `1 / 2` via exponent increment/decrement on normal numbers.
- **Sterbenz's lemma, Dekker's FastTwoSum, and Kahan compensated summation**
  ([`CompensatedSum.lean`](Papers/arxiv_2211_04402/CompensatedSum.lean)):
  Precision-`p` binary floating-point representability (`IsBinaryFloat`), proof that every finite
  IEEE 754 encoding lies in `IsBinaryFloat fmt.precision`, Sterbenz's exact-subtraction lemma,
  Dekker's exact error-free FastTwoSum transformation for any nearest-rounding map (repaired
  Eq. (9)), exactness and first-order error cancellation of Algorithm 1 (`Compensated_Sum`),
  and the standard sequential forward and condition-number error bounds illustrating Eq. (10).
- **Exact Sign of Sum Algorithm (ESSA)** ([`ESSA.lean`](Papers/arxiv_2211_04402/ESSA.lean)):
  Exact positive/negative split (Section 4, Eq. (12)) and the full Exact Sign of Sum Algorithm
  (Section 4.1, Algorithm 2), proving unconditional termination, signed-sum preservation,
  list-length bound `|A'| + |B'| ≤ |A| + |B|`, zero-rounding-error exactness in precision-`p`
  binary floating point whenever `|A|, |B| ≤ 2^(p - 1)`, and total sign correctness lifted to
  arbitrary finite lists of binary floating-point numbers.
- **Hash-based exponent-bucketed summation and amortized `O(N)` analysis**
  ([`HashSummation.lean`](Papers/arxiv_2211_04402/HashSummation.lean)):
  The Same-Exponent Dichotomy for binary magnitudes (showing same-exponent normal additions
  always change exponent and opposite-sign same-exponent additions are exact by Sterbenz's
  lemma), repaired recursive and non-recursive `Hash_Summation` (Section 5, Algorithms 2–4),
  exact sum preservation, bucket-address invariance, exact agreement between `doubleBucket`
  and Section 3.2's `UInt16` `extractExp` on normal IEEE 754 doubles, and a deterministic
  worst-case `O(N)` amortized complexity proof (`≤ 2 N` total `ADD` invocations across all
  `N` inputs via the occupied-bucket potential `supportCard`).

Empirical floating-point runtime measurements and hardware benchmark tables (Section 1 Table 1,
Section 2 single/double/extended floating-point printouts, and Section 6 experimental timing
tables) are hardware/compiler observations rather than mathematical theorems and are outside the
scope of formal proof.

## Source-to-Lean Correspondence

| Paper Reference | Topic | Lean Declaration(s) (`Papers.arxiv_2211_04402`) |
| :--- | :--- | :--- |
| §1, Table 2 | IEEE 754-2008 binary formats | `IEEE754Format`, `ieeeHalf`, `ieeeSingle`, `ieeeDouble`, `ieeeExtended`, `ieeeQuad`, `table2_formats_spec` |
| §2, Eqs. (2)–(5) | Exact `10^{-k}` sums & harmonic reversal | `sum_Icc_const_inv`, `sum_eq2_exact`, `sum_eq3_exact`, `harmonic_sum_reverse` |
| §2, Eqs. (6)–(7) | Rump's polynomial evaluation & 40-digit interval | `rumpPoly`, `rumpPoly_eval`, `rumpPoly_mem_forty_digit_interval` |
| §2.1, Eqs. (9)–(10) | FastTwoSum, Sterbenz, condition-number bound | `IsBinaryFloat`, `sterbenz_lemma`, `literal_eq9_counterexample`, `compensatedStep_exact`, `fastTwoSum_exact`, `naiveSum_error_bound`, `naiveSum_rel_error_bound` |
| §2.2, Algorithm 1 | Compensated Sum (`Compensated_Sum`) | `compensatedSumStep`, `compensatedSum`, `compensatedSum_exact`, `kahan_step_error_identity` |
| §3.1 | Interval arithmetic (`+`, `-`, `×`, `/`) | `RealInterval`, `RealInterval.add_mem_add`, `RealInterval.sub_mem_sub`, `RealInterval.mul_mem_mul`, `RealInterval.div_mem_div`, `interval_div_zero_in_denom_counterexample` |
| §3.2–3.4, Table 3 | `UInt16` exponent extraction, rewrite, `×2`, `/2` | `single_table3_constants`, `double_table3_constants`, `extractExp_topWord`, `extractExp_unsigned_mask1_redundant`, `rewriteExpWord_topWord`, `mulTwo_toReal`, `divTwo_toReal` |
| §4, Eq. (12) | Positive/negative split `S = A - B` | `posPart`, `negPart`, `sum_eq_posPart_sub_negPart`, `splitPosNeg_length_le` |
| §4.1, Algorithm 2 | Exact Sign of Sum Algorithm (ESSA) | `essaStep`, `essaCore`, `essa_basis_14`, `essaStep_invariants`, `essaStep_isBinaryFloat`, `essaCore_correct`, `essa_exact_sign_real` |
| §5, Algorithm 2 | Recursive `Hash_Summation` (`ADD`) & `O(N)` bound | `same_exp_add_dichotomy`, `same_exp_opposite_sign_exact`, `hashAdd`, `hashSummationRec`, `hashAdd_sum`, `hashAdd_bucketInv`, `hashAdd_calls_potential`, `hashSummationRec_sum`, `hashSummationRec_bucketInv`, `hashSummationRec_totalCalls_le`, `doubleBucket_eq_extractExp`, `algo2_normal_literal_agrees`, `algo2_literal_subnormal_counterexample` |
| §5, Algorithms 3–4 | Non-recursive `Hash_Summation` & re-bucketing | `hashSummationNonRec`, `hashSummationNonRec_sum`, `algo3_literal_overwrite_counterexample`, `rebucketStep`, `rebucketStep_sum`, `algo4_literal_overwrite_counterexample`, `final_sum_parity_obstruction` |
| §6, Eqs. (13)–(21) | Benchmark summation identities & limits | `sum_Icc_id_real`, `sum_Icc_cube_real`, `hasSum_inv_factorial_one`, `sum_Icc_log_telescope`, `sum_Icc_inv_mul_succ`, `sum_Icc_riemann_sq`, `tendsto_sum_Icc_riemann_sq`, `extendedRosenbrock`, `extendedRosenbrock_eq_zero_iff`, `sum_Icc_inv_odd_prod`, `tendsto_sum_Icc_inv_odd_prod` |

## Formalization Notes

Several minor typographic or pseudocode discrepancies in the source preprint (`arXiv:2211.04402`)
were identified during formalization; in every case, both a concrete counterexample (where
applicable) and the natural repaired statement/algorithm are formalized under standard Lean axioms:

1. **Section 2.1, Eq. (9) (`paper.md:150-156`)**: The source writes
   `s̃ := a + b`, `t̃ := s̃ - b`, `e := b - t̃` (and in prose `e = b - ((a + b) - 1)`), and states
   that `e = 0` and `a + b = s̃ + e` in exact arithmetic. With `t̃ := s̃ - b = a`, one obtains
   `e = b - a`, which fails whenever `a ≠ b` (verified in `literal_eq9_counterexample` on
   `a = 2, b = 1`). Under the standard FastTwoSum step `t̃ := s̃ - a`, `e := b - t̃`, exact
   arithmetic gives `e = 0` and `s̃ + e = a + b` (`compensatedStep_exact`), and binary
   floating-point nearest rounding satisfies Dekker's exact identity `s + e = a + b`
   (`fastTwoSum_exact`).
2. **Section 3.1, interval division (`paper.md:210-213`)**: The source states the four-corner
   enclosure for `x / y` under the pointwise condition `y ≠ 0` rather than `0 ∉ [c, d]`. When
   `0 ∈ [c, d]`, the quotient can lie outside the four-corner interval even for `y ≠ 0`
   (verified in `interval_div_zero_in_denom_counterexample` with `x = 1 ∈ [1, 1]` and
   `y = 1/2 ∈ [-1, 1]`). Under the clarified hypothesis `0 ∉ [c, d]`, the four-corner enclosure
   is both sound (`RealInterval.div_mem_div`) and tight (`RealInterval.exists_div_eq_lo`,
   `RealInterval.exists_div_eq_hi`).
3. **Section 4.1, Algorithm 2 Case `E₁ < F₁` (`paper.md:306-312`)**: The source defines
   `v ← 2^(E₁ + 1)` on line 308 and then writes `b' ← b₁ - u`, `b'' ← u - a₁` on line 311, where
   `u` was local to the previous branch `E₁ > F₁`. Using `v` in `essaStep` restores symmetry and
   yields full exactness and correctness (`essaStep_invariants`, `essaStep_isBinaryFloat`,
   `essaCore_correct`).
4. **Section 5, Algorithm 2 (`paper.md:393-397`)**: When `exp_q = exp_val`, line 394 writes
   `TAB[exp_q] := val` rather than `TAB[exp_q] := q`. By the Same-Exponent Dichotomy
   (`algo2_normal_literal_agrees`), for normal non-overflowing double-precision inputs under the
   bucket invariant, `exp_q = exp_val` occurs only when `val_old = 0`, in which case `q = val`.
   However, for subnormal/bucket-`0` inputs (`val_old ≠ 0` with `val + val_old` remaining in
   bucket `0`), storing `val` drops `val_old` (`algo2_literal_subnormal_counterexample`).
   Storing `q` in `hashAdd` preserves the exact sum unconditionally (`hashAdd_sum`,
   `hashSummationRec_sum`) while guaranteeing at most `2 N` total `ADD` calls
   (`hashSummationRec_totalCalls_le`).
5. **Section 5, Algorithm 3 (`paper.md:444-447`)**: Line 444 zeros `TAB[addr] := 0` before line
   445 computes `q_new := q.d + TAB[addr]` (rather than `q.d + q_old`), causing the bucket to
   overwrite rather than accumulate (`algo3_literal_overwrite_counterexample`). Accumulating
   `TAB[addr] := TAB[addr] + a[i]` in `hashSummationNonRec` preserves the exact sum
   (`hashSummationNonRec_sum`).
6. **Section 5, Algorithm 4 (`paper.md:479-485`)**: The range guard `addr_new >= 0 or addr_new <= Exp_Val`
   is tautological (intended as a conjunction excluding the boundary indices `0` and `Exp_Val`),
   and line 483 assigns `TAB[addr_new] := q.d` rather than adding to `TAB[addr_new]`, which
   overwrites any existing entry (`algo4_literal_overwrite_counterexample`). The repaired
   relocation `rebucketStep` adds `v` into the destination bucket and preserves the total sum
   (`rebucketStep_sum`).
7. **Section 5, final summation loop and bias constant (`paper.md:362, 414-418, 454-459`)**:
   The double-precision exponent bias is `1023` (`ieeeDouble_bias`), whereas line 362 writes
   `Exp_Zero = 1028`, and the symmetric loop `TAB[Exp_Zero] + ∑_{i=1}^{Exp_No} (TAB[Exp_Zero+i] + TAB[Exp_Zero-i])`
   uses an undeclared bound `Exp_No` and visits an odd number `2 * Exp_No + 1` of entries, which
   cannot cover all `2048` entries of `Fin 2048` exactly once (`final_sum_parity_obstruction`).
   Summing over all indices `i : Fin B` visits every bucket once and recovers `xs.sum`
   (`hashSummationRec_sum`, `hashSummationNonRec_sum`).
