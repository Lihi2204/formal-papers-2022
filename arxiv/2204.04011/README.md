# Solutions of Certain Meta-Fibonacci Recurrences (`arXiv:2204.04011`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Bartosz Sobolewski and Maciej Ulas, *Solutions of certain meta-Fibonacci recurrences*, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2204_04011`.

## Source & Attribution

- **Title**: *Solutions of certain meta-Fibonacci recurrences*
- **Author(s)**: Bartosz Sobolewski, Maciej Ulas
- **Copyright**: Copyright © 2023 Bartosz Sobolewski, Maciej Ulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.04011 (`arXiv:2204.04011v1`); DOI: https://doi.org/10.4064/aa220613-19-1; Acta Arithmetica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, theorems, and corollaries in the compiled text of `main.tex` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or conjectures assumed unconditionally.
- The open questions from Section 1 and Section 7 (, Questions 7.2–7.5) are formalized as explicit `Prop` predicates (`MainQuestionProp`, `LinearCombinationQuestionProp`, `BinSubseqMetaQuestionProp`, `BinSubseqMultiMetaQuestionProp`, `H11ModAutomaticQuestionProp`, `RFiberRegularQuestionProp`), with affirmative resolution proved for `MainQuestionProp` (`mainQuestionProp_holds`), `H11ModAutomaticQuestionProp 2` (`h11ModAutomaticQuestionProp_two`), and the implication theorems relating Questions 7.1–7.3 (`linearCombinationQuestionProp_imp_binSubseqMetaQuestionProp`, `binSubseqMetaQuestionProp_imp_binSubseqMultiMetaQuestionProp`).
- The numerical-prefix observation in Section 7 for `u = 1, v = 3, k = 2, a₀ = b = 1` is formalized over bounded prefixes `[120, N)` (`u1v3_three_mul_recurrence`, repaired `u1v3_three_mul_sum`, and non-vacuity witness `u1v3_prefix_holds_9584`), alongside the unconditional disproofs `u1v3_sum_orig_counterexample` and `u1v3_no_global_three_mul_add_two` (the companion empirical observation `f(3n + 1) = n + 29871990902013037527` for `n ≥ 9673` is not formalized globally).
- Four compiled statement/diagram/formula discrepancies identified during formalization (the `2u - 1 ≤ n₀` lower threshold in Section 1, the output/edge labels of Figure 2, the `a = 2, b = 2` formula in Section 7, and the `u = 1, v = 3` sum index shift / global prefix assumption in Section 7) are documented with explicit counterexamples and proved repairs in [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open questions from Section 1 (`MainQuestionProp`, resolved affirmatively by `mainQuestionProp_holds`) and Section 7 (`LinearCombinationQuestionProp`, `BinSubseqMetaQuestionProp`, `BinSubseqMultiMetaQuestionProp`, `H11ModAutomaticQuestionProp`, `RFiberRegularQuestionProp`) are formalized as explicit `Prop` definitions rather than axioms.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2204_04011/Defs.lean) | Sec 1, 3, 7 definitions | `metaH`, `metaG`, `metaUV`, `metaUVLeZero`, `ptmF`, `rSeq`, `rMod2` |
| [`H11Sequence.lean`](Papers/arxiv_2204_04011/H11Sequence.lean) | Sec 2 Fig 1; Sec 3 Thms 3.1, 3.3, 3.5, 3.7, Cors 3.2, 3.4 | `ptmDFAO`, `h11_two_mul_add_one`, `h11_two_mul_add_two`, `ptm_h11_identity`, `h11Series_functional_eq_laurent_rat`, `binaryPartition_le_h11_two_mul`, `not_isKRegular_h11`, `not_exists_poly_infinite_h11_two_mul` |
| [`H11Automata.lean`](Papers/arxiv_2204_04011/H11Automata.lean) | Sec 2 Thms 2.1, 2.2; Sec 3 Thms 3.8, 3.9, Fig 2 | `isAutomatic_iff_isAlgebraic_ratFunc`, `isKRegular_complex_exists_isBigO_pow`, `isAutomatic_rSeq`, `rSeq_eight_mul_add_four`, `fig2RawDFAO_counterexample_seven`, `rEvenDFAO_eval_digits`, `rFullDFAO_eval_digits` |
| [`H1BSequence.lean`](Papers/arxiv_2204_04011/H1BSequence.lean) | Sec 4 Thms 4.1, 4.2, 4.4 (`h_{1,b}`, `b ≥ 2`) | `h1b_two_mul`, `h1b_two_mul_add_one_eq_sum`, `h1bSeries_rat_laurent_eq`, `h12_eq_h11_add_one`, `h1b_two_mul_add_one_eq_bin_add_h11`, `not_isKRegular_h1b` |
| [`HGeneral.lean`](Papers/arxiv_2204_04011/HGeneral.lean) | Sec 5 Thms 5.1, 5.2, 5.3 (`h_{a,b}`, `a ≥ 2`) | `h_even_of_two_le`, `h_odd_of_two_le`, `h_a_ge_three_one`, `h_two_one_even`, `h_two_one_odd` |
| [`GSequence.lean`](Papers/arxiv_2204_04011/GSequence.lean) | Sec 6 Lem 6.1, Thms 6.2–6.6, Cor 6.4 (`g_{a,b}`) | `g_even_monotone`, `g_two_mul_add_one_eq_of_gt`, `g_two_mul_eq_of_lt`, `g_shift_even`, `g_shift_odd`, `g_even_one_two_mul`, `g_one_ge_three_two_mul`, `g11_two_mul_add_six`, `g21_two_mul_add_eight` |
| [`GeneralRecurrence.lean`](Papers/arxiv_2204_04011/GeneralRecurrence.lean) | Sec 1 (`v = 1`) & Sec 7 open questions / `u = 2, v = 1` / `u = 1, v = 3` | `metaUV_one_eventually_ap`, `metaUV_one_ap_of_gt_counterexample`, `MainQuestionProp`, `metaMultiUV`, `u2v1_2_2_counterexample`, `u2v1_2_2_eq`, `u1v3_three_mul_recurrence` |
| [`Transcendence.lean`](Papers/arxiv_2204_04011/Transcendence.lean) | Sec 3 Cor 3.6; Sec 4 Cor 4.3; Sec 1 & 7 implications | `irreducible_h11Mod2Poly`, `transcendental_h11Series_ratFunc`, `transcendental_h1bSeries_complex_ratFunc`, `not_isCFinite_h1b`, `isAutomatic_h1bMod2`, `mainQuestionProp_holds`, `linearCombinationQuestionProp_imp_binSubseqMetaQuestionProp` |

## Formalization Notes

This document records discrepancies encountered in the compiled LaTeX source (`main.tex`, `arXiv:2204.04011`) relative to the formal statements verified in Lean 4, together with explicit counterexamples and proved repairs.

### 1. Threshold on `n₀` in Section 1 (`v = 1`) Criterion

- **Source location**: `arXiv:2204.04011`, Section 1 (`main.tex:113`).
- **Compiled statement**: For fixed `u ≥ 1`, `c ≥ 1`, and positive initial terms `f(0), ..., f(u - 1) ∈ ℕ_+`, if `f(n₀ - u) > n₀` for some `n₀ ∈ ℕ`, then `f(n) = f(n - 1) + c` for all `n ≥ n₀`.
- **Discrepancy**: Strict monotonicity `f(n - 1) < f(n)` only begins at `n = u` (`metaUV_one_strictMono_tail`), because arbitrary positive initial values on `{0, ..., u - 1}` need not increase. When `u ≤ n₀ < 2u - 1`, the index `n₀ - u` lies strictly below `u - 1`, so `f(n₀ - u) > n₀` does not force `f(n₁ - u) > n₁` at subsequent indices `n₁ > n₀`.
- **Counterexample**: `Papers.arxiv_2204_04011.metaUV_one_ap_of_gt_counterexample` (`GeneralRecurrence.lean`), with `u = 3`, `v = 1`, `c = 2`, initial values `init = [1, 6, 1]` on `{0, 1, 2}`, and `n₀ = 4` (`u ≤ 4 < 2u - 1 = 5`): we have `f(4 - 3) = f(1) = 6 > 4`, yet `f(4) = 4` and `f(5) = f(5 - f(2)) + f(4) = 4 + 4 = 8 ≠ 4 + 2`.
- **Repair**: Adding `2 * u - 1 ≤ n₀` guarantees `n₀ - u ≥ u - 1`, from which `f(n - u) > n` propagates inductively for all `n ≥ n₀` and yields `f(n) = f(n - 1) + c` (`Papers.arxiv_2204_04011.metaUV_one_ap_of_gt_tail`). The overall eventual arithmetic-progression conclusion (`metaUV_one_eventually_ap`) holds unconditionally.

### 2. Node Labels and Transitions in Figure 2

- **Source location**: `arXiv:2204.04011`, Section 3, Figure 2 (, `main.tex:444-490`).
- **Compiled statement**: A `14`-state TikZ DFAO stated to generate the subsequence `(r(2n))_{n ∈ ℕ}` (where `r(n) = h_{1,1}(n) mod 2`), reading base-2 digits starting from the least significant digit.
- **Discrepancies**:
  1. The printed outputs on states `(16n_4)`, `(16n_12)`, `(32n_4)`, `(32n_12)` are `1`, `0`, `1`, `0`, whereas Theorem 3.9 (`(r(8n + 4)) = \overline{0, 1, 1, 0}`) implies `r(16n + 4) = n mod 2`, `r(16n + 12) = 1 - (n mod 2)`, `r(32n + 4) = 0`, and `r(32n + 12) = 1`, whose constant terms (`n = 0`) are `0`, `1`, `0`, `1`.
  2. The printed `0, 1` transitions out of `(16n_8)` and `(16n_10)` are swapped: the diagram sends `(16n_8) → (16n_12)` and `(16n_10) → (16n_4)`, whereas Theorem 3.9 gives `r(16(2m + d) + 8) = m mod 2 = r(16m + 4)` for `d ∈ {0, 1}` and `r(16(2m + d) + 10) = 1 - (m mod 2) = r(16m + 12)`.
- **Counterexample**: `Papers.arxiv_2204_04011.fig2RawDFAO_counterexample_seven` and `fig2RawDFAO_counterexample_six` (`H11Automata.lean`): the verbatim transcription `fig2RawDFAO` evaluated at the palindrome `n = 7` (base-2 digits `[1, 1, 1]`) outputs `0` under both LSD-first and MSB-first digit orderings, while `h_{1,1}(14) = 23` and `r(2 · 7) = 1` (likewise at `n = 6`, LSD-first outputs `0` vs `r(12) = 1`).
- **Repair**: Restoring the outputs `(0, 1, 0, 1)` on `s16n4, s16n12, s32n4, s32n12` and directing `s16n8 → s16n4` and `s16n10 → s16n12` produces `Papers.arxiv_2204_04011.rEvenDFAO`, proved exact on all `n : ℕ` (`rEvenDFAO_eval_digits`), alongside the `18`-state automaton `rFullDFAO` generating `(r(n))_{n ∈ ℕ}` (`rFullDFAO_eval_digits`).

### 3. Section 7 Formula for `u = 2, v = 1, k = 2` with `a = 2, b = 2`

- **Source location**: `arXiv:2204.04011`, Section 7, item 3 (`main.tex:912`).
- **Compiled statement**: For `u = 2, v = 1, k = 2`, item 3 states `f(n) = 2n - b` for `a = 2`, `b ∈ {1, 2}`, and `n ≥ 4`.
- **Discrepancy**: While `f(n) = 2n - 1` holds for `a = 2, b = 1` (`u2v1_two_one_eq`), for `a = 2, b = 2` the recurrence gives `f(n) = 2n` rather than `2n - 2` (matching item 4's formula `an + b - a`).
- **Counterexample**: `Papers.arxiv_2204_04011.u2v1_2_2_counterexample` (`GeneralRecurrence.lean`), showing `metaUVLeZero 2 1 2 (fun _ ↦ 2) 2 4 ≠ 2 * 4 - 2` (since `f(4) = 8 ≠ 6`).
- **Repair**: `Papers.arxiv_2204_04011.u2v1_2_2_eq`, proving `metaUVLeZero 2 1 2 (fun _ ↦ 2) 2 (n : ℤ) = 2 * n` for all `n ≥ 2` (and in fact `n ≥ 1`).

### 4. Section 7 Sum Formula and Global Prefix Assumption for `u = 1, v = 3, k = 2`

- **Source location**: `arXiv:2204.04011`, Section 7 (`main.tex:920-927`).
- **Compiled statement**: For `u = 1, v = 3, k = 2` with `a₀ = f(1) = 1`, the text notes that numerical computations suggest `f(3n + 1) = n + 29871990902013037527` for `n ≥ 9673` and `f(3n + 2) = n + 19162` for `n ≥ 120`, and states that assuming these observations yields `f(3n) = f(2n - 19161) + f(3(n - 1))`, "or equivalently `f(3n) = 211 + ∑_{i=1}^n f(2i - 19162)` for `n ≥ 30`."
- **Discrepancies**:
  1. The sum formula (`main.tex:926`) shifts the inner index from `2i - 19161` to `2i - 19162`. For `1 ≤ i ≤ 9582` both `f(2i - 19161)` and `f(2i - 19162)` coincide (`1` for `i ≤ 9580`, `1` at `i = 9581`, and `2` at `i = 9582`), whereas at `i = 9583` we have `f(5) = 4 ≠ 3 = f(4)`.
  2. The global hypothesis `f(3n + 2) = n + 19162` for all `n ≥ 120` cannot hold globally: once `n ≥ 9583`, `f(2n - 19161) ≥ 4` drives `f(3n)` past `3n + 1`, slowing `f(3n + 1)` to `+1` per step and eventually breaking `f(3n + 2) = n + 19162`.
- **Counterexamples**:
  - `Papers.arxiv_2204_04011.u1v3_sum_orig_counterexample` (`GeneralRecurrence.lean`): proves unconditionally that `f(3 · 9583) = 9798 ≠ 9797 = 211 + ∑_{i=1}^{9583} f(2i - 19162)`.
  - `Papers.arxiv_2204_04011.u1v3_no_global_three_mul_add_two` (`GeneralRecurrence.lean`): proves unconditionally `¬ ∀ n : ℕ, 120 ≤ n → metaUVLeZero 1 3 1 (fun _ ↦ 1) 2 (3 * n + 2 : ℤ) = n + 19162`.
- **Repair**: `Papers.arxiv_2204_04011.u1v3_three_mul_recurrence_le_120` proves `f(3n) = f(2n - 19161) + f(3(n - 1))` unconditionally on `30 ≤ n ≤ 120`. Over any bounded prefix `[120, N)` satisfying `f(3k + 2) = k + 19162`, `u1v3_three_mul_recurrence`, `u1v3_three_mul_recurrence_iff_sum`, and `u1v3_three_mul_sum` prove the recurrence, its equivalence with the repaired sum using `2i - 19161`, and the repaired sum formula on `30 ≤ n ≤ N`, instantiated non-vacuously up to `N = 9584` by `u1v3_prefix_holds_9584`.

### Proof Exposition Note

- In Section 4 (`main.tex:578`, proof of Theorem ), the prose remarks `W(0) = U(0) = 1`; both series are odd (`W(0) = U(0) = 0`, as reflected in `coeff_h1bDiffSeries_two_mul` and `coeff_oddBinaryPartitionSeries_two_mul` at `n = 0`), while their `X¹` coefficient is `bin(1) = 1`. Uniqueness of the power-series solution to `(1 - X^2) S(X) = X S(X^2) + X` in `ℤ⟦X⟧` holds unconditionally without an auxiliary constant-term normalization (`h1bDiffSeries_eq_oddBinaryPartitionSeries`).
