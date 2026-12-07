# Longest and Shortest Factorizations in Embedding Dimension Three (`arXiv:2209.12113`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Longest and Shortest Factorizations in Embedding Dimension Three*
- **Author(s)**: Baian Liu, JiaYan Yap
- **Copyright**: Copyright © 2022 Baian Liu, JiaYan Yap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12113 (`arXiv:2209.12113v1`); DOI: https://doi.org/10.2140/involve.2023.16.673; *Involve* 16 (2023) 673–688
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the compiled text of Baian Liu and JiaYan Yap, *Longest and Shortest Factorizations in Embedding Dimension Three* (`arXiv:2209.12113`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

Every definition, proposition, lemma, theorem, remark, and concrete numerical semigroup example in Sections 1–3 is formalized directly on the canonical `AddSubmonoid ℕ` numerical semigroup carrier (`IsNumericalSemigroup`, `minimalGenerators`, `embeddingDimension`, `orderedMinGen`, `orderedFactorizations`, `maxFactLength`, `minimalLength`, `factBettiElements`, `minRelMult`, `minRelCoeff`) from `TauCeti` and `PaperLib`. Four minor discrepancies in the compiled preprint—each accompanied by a compiling counterexample on a genuine numerical semigroup and a proved sharp repaired theorem—are documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section & Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §1, Theorem 1.2 (Barron–O'Neill–Pelayo) & Proposition 1.3 (Chapman–O'Neill) | [`Basic.lean`](Papers/arxiv_2209_12113/Basic.lean) | `barron_oneill_pelayo_maxLength`, `barron_oneill_pelayo_minimalLength`, `chapman_oneill_embeddingDimension_two` |
| §2, Proposition 2.2, Theorem 2.3, Remark 2.4, & pairwise-coprime remark | [`Basic.lean`](Papers/arxiv_2209_12113/Basic.lean) | `formOfBettiElts`, `twoBettiForm`, `oneBettiForm_of_pairwise_coprime`, `card_bettiElements_eq_three_of_pairwise_coprime` |
| §2, Lemma 2.5, Lemma 2.7, & Lemma 2.8 | [`Basic.lean`](Papers/arxiv_2209_12113/Basic.lean) | `minRelCoeff_pos_of_card_bettiElements_eq_three`, `columnAdd`, `zeroMatrixGen`, `bettiRelMatrix3`, `recoverGeneratorsFromBetti3` |
| §2, Theorem 2.6, Definition 2.9, & Theorem 2.10 | [`ZeroMatrix.lean`](Papers/arxiv_2209_12113/ZeroMatrix.lean) | `zeroMatrix_eq_of_zeroMatrixGen_eq`, `minimalGenerators_closure_zeroMatrixGen`, `coprimeBijection`, `bijection`, `associatedZeroMatrix`, `six_seven_ten_three_betti_not_pairwise_coprime` |
| §3, Lemma 3.1, Definition 3.2 (`α(M)`, `β(M)`), Theorem 3.3, & Proposition 3.4 | [`Reduction.lean`](Papers/arxiv_2209_12113/Reduction.lean) | `maxLength_add_minGen_zero_eq_of_pos`, `alpha`, `beta`, `exists_maxLength_ne_iff_alpha`, `exists_minimalLength_ne_iff_beta`, `alpha_fact_mid_eq_zero`, `maxLength_alpha_ne_iff`, `beta_fact_mid_eq_zero`, `minimalLength_beta_ne_iff` |
| §3, Theorem 3.6 | [`Reduction.lean`](Papers/arxiv_2209_12113/Reduction.lean) | `alpha_eq_minRelMult_one`, `beta_eq_minRelMult_one`, `forall_maxLength_eq_iff_zeroMatrix`, `forall_minimalLength_eq_iff_zeroMatrix` |
| §3, Theorem 3.8 & Proposition 3.15 | [`TwoBetti.lean`](Papers/arxiv_2209_12113/TwoBetti.lean) | `IsTwoBettiParam`, `twoBetti_maxLength_case1`–`case4_general`, `twoBetti_minimalLength_case1_general`–`case4_general`, `forall_maxLength_or_forall_minimalLength_of_embeddingDimension_eq_three` |
| §3, Remark 3.5, Example 3.7, Examples 3.9–3.14, & errata counterexamples | [`ExamplesAndErrata.lean`](Papers/arxiv_2209_12113/ExamplesAndErrata.lean) | `remark35_six_twentythree_thirtyfour`, `example37_large_zeroMatrix`, `section3_example1`–`section3_example6`, `erratum1_columnAdd_counterexample`, `erratum2_zeroMatrix_unordered_noninjective`, `erratum3_propLongestFacts_beta2_typo`, `erratum4_twoBetti_L3_b0`–`l4_c0` |

## Reusable Library Modules

The following general, paper-independent numerical semigroup modules in `PaperLib/NumberTheory/NumericalSemigroup/` support this formalization:

- `PaperLib.NumberTheory.NumericalSemigroup.ExtremalFactorization`: Hilbert-basis and ordered minimal generator API (`orderedMinGen`), factorizations, length-set bridges, `maxFactLength`, `minimalLength` coordinate lemmas, factorization graph, Betti elements, and the Barron–O'Neill–Pelayo and embedding-dimension-2 length identities.
- `PaperLib.NumberTheory.NumericalSemigroup.Betti`: minimal relation multiplicities `minRelMult`, minimal relation factorizations `minRelFactorization`, minimal relation coefficients `minRelCoeff`, and the embedding-dimension-3 Betti-element classification (`|Betti(S)| ≤ 2` Herzog parameterization and pairwise-coprime `|Betti(S)| = 3`).

## Formalization Notes

All locations below refer to the compiled source `Numerical_Monoids_Factorization.tex` of Baian Liu and JiaYan Yap, *Longest and Shortest Factorizations in Embedding Dimension Three* (`arXiv:2209.12113`). Each discrepancy is verified by a compiling Lean 4 counterexample on genuine numerical semigroups in [`ExamplesAndErrata.lean`](Papers/arxiv_2209_12113/ExamplesAndErrata.lean) alongside the proved repaired statement.

### 1. Missing `|Betti(M)| = 3` Hypothesis in Lemma 2.5

- **Source location**: Section 2, Lemma 2.5 (lines 213–218 of `Numerical_Monoids_Factorization.tex`, `arXiv:2209.12113`).
- **Discrepancy**: Lemma 2.5 cites Rosales–García-Sánchez (2004, Lemma 3) without proof and states that for a numerical monoid `M = ⟨n₁, n₂, n₃⟩` of embedding dimension 3 with `cᵢ nᵢ = rᵢⱼ nⱼ + rᵢₖ nₖ`, one has `cᵢ = rⱼᵢ + rₖᵢ`, without repeating the standing pairwise-coprimality hypothesis of Rosales–García-Sánchez (or the weaker hypothesis `|Betti(M)| = 3` used later in Lemma 2.7 to guarantee `rᵢⱼ > 0` for all `i ≠ j`).
- **Counterexample**: Consider `M = ⟨4, 6, 7⟩`, which is a numerical semigroup of embedding dimension 3 with `|Betti(M)| = 2`. Its minimal relations are `3 · 4 = 2 · 6` (`c₁ = 3`), `2 · 6 = 3 · 4` (`c₂ = 2`, `r₂₁ = 3`, `r₂₃ = 0`), and `2 · 7 = 2 · 4 + 1 · 6` (`c₃ = 2`, `r₃₁ = 2`, `r₃₂ = 1`). Thus `r₂₁ + r₃₁ = 3 + 2 = 5 ≠ 3 = c₁` (and `r₁₃ + r₂₃ = 0 ≠ 2 = c₃`), independently of any choice of minimal factorization since each minimal relation factorization is unique. Formalized in `Papers.arxiv_2209_12113.erratum1_columnAdd_counterexample`.
- **Repaired statement**: Adding `|Betti(M)| = 3` makes the statement hold unconditionally; proved in `Papers.arxiv_2209_12113.columnAdd` (`Basic.lean`).

### 2. Missing Generator-Ordering Condition in Definition 2.9 and Theorem 2.10

- **Source location**: Section 2, Definition 2.9 (lines 312–327) and Theorem 2.10 (lines 329–370 of `Numerical_Monoids_Factorization.tex`, `arXiv:2209.12113`).
- **Discrepancy**: Whereas Theorem 2.6 (lines 239–271) explicitly includes the ascending generator-ordering condition `A₁ < A₂ < A₃` on line 248, Definition 2.9 and Theorem 2.10 omit `A₁ < A₂ < A₃` when extending the bijection to all `0`-matrices with `|Betti(⟨A₁, A₂, A₃⟩)| = 3`. Because a numerical monoid `M` determines its minimal generators as an unordered set `{n₁, n₂, n₃}`, simultaneously permuting the rows and columns of a `0`-matrix `A` permutes `(A₁, A₂, A₃)` and yields a different `0`-matrix generating the same numerical monoid `M`. Hence the map `A ↦ ⟨A₁, A₂, A₃⟩` in Theorem 2.10 is 6-to-1 rather than injective unless an ordering convention (such as `A₁ < A₂ < A₃`, matching Theorem 2.6 and the ascending minimal generators `n₁ < n₂ < n₃` used in Section 3) is imposed.
- **Counterexample**: The distinct zero-diagonal positive off-diagonal matrices
  `A = mkZeroMatrix3 2 1 3 1 1 2` (rows `(0, 2, 1)`, `(3, 0, 1)`, `(1, 2, 0)`, generating `(6, 7, 10)`) and
  `B = mkZeroMatrix3 3 1 2 1 2 1` (rows `(0, 3, 1)`, `(2, 0, 1)`, `(2, 1, 0)`, generating `(7, 6, 10)`)
  both satisfy all stated conditions of Definition 2.9 (generating the same numerical semigroup `⟨6, 7, 10⟩` of embedding dimension 3 with `|Betti| = 3`). Formalized in `Papers.arxiv_2209_12113.erratum2_zeroMatrix_unordered_noninjective`.
- **Repaired statement**: Imposing the canonical ascending generator order `A₁ < A₂ < A₃` yields the exact equivalence `bijection` in `ZeroMatrix.lean` (alongside the unmodified `coprimeBijection` for Theorem 2.6).

### 3. Generator Index Typo in Proposition 3.4, Shortest-Factorization Part, Item 2

- **Source location**: Section 3, Proposition 3.4 (second list, item 2, line 485 of `Numerical_Monoids_Factorization.tex`, `arXiv:2209.12113`).
- **Discrepancy**: Item 2 of the shortest-factorization list reads: *"If `ℓ(β(M) n₂) ≠ ℓ(β(M) n₂ - n₁) + 1`, then `ℓ(β(M) n₂) = β(M)`"*, subtracting `n₁` instead of `n₃` (compare item 3 immediately following on line 486, which correctly uses `ℓ(β(M) n₂) ≠ ℓ(β(M) n₂ - n₃) + 1`).
- **Counterexample**: For `M = ⟨4, 6, 9⟩`, we have `β(M) = 3` (since `2 · 6 - 9 = 3 ∉ M` and `3 · 6 - 9 = 9 ∈ M`), `ℓ(3 · 6) = ℓ(18) = 2` (from `2 · 9 = 18`), and `ℓ(3 · 6 - 4) + 1 = ℓ(14) + 1 = 3 + 1 = 4 ≠ 2`. Thus the literal hypothesis `ℓ(β(M) n₂) ≠ ℓ(β(M) n₂ - n₁) + 1` holds, while the conclusion `ℓ(β(M) n₂) = β(M)` fails (`2 ≠ 3`). Formalized in `Papers.arxiv_2209_12113.erratum3_propLongestFacts_beta2_typo`.
- **Repaired statement**: Replacing `- n₁` with `- n₃` makes the implication true; proved in `Papers.arxiv_2209_12113.minimalLength_beta_eq_of_ne` (`Reduction.lean`).

### 4. Boundary-Case Multi-Step Factorizations (`b = 0` or `c = 0`) in Theorem 3.8, Cases L3, L4, l1, and l4

- **Source location**: Section 3, Theorem 3.8 (longest-factorization items 3 and 4 on lines 626–627 and shortest-factorization items 1 and 4 on lines 631 and 637, with proofs on lines 681, 696–703, 726, and 736 of `Numerical_Monoids_Factorization.tex`, `arXiv:2209.12113`).
- **Discrepancy**:
  - In longest-factorization Case 3 (`b m₁ + c m₂ < a m₁ < a m₂`), the proof writes `α(M) = k b + g' m₂` with `k = a₁ / a ≥ 1` and `g' ≥ ⌈c / m₁⌉`, and asserts on line 681 that `k ≥ 2` implies `α(M) > b + ⌈c / m₁⌉ m₂`. That strict inequality requires `b > 0`. When `b = 0`, we have `α(M) = g m₂` (where `g = ⌈c / m₁⌉`), `c < a` (since `c m₂ < a m₂`), and every integer `k` with `1 ≤ k ≤ ⌊g m₁ / c⌋` yields a valid factorization `(k a, 0, g m₁ - k c) ∈ Z(α(M) · a m₁)` of length `g m₁ + k (a - c)`, which increases with `k`. The longest factorization without `a m₁` therefore occurs at `k_max = ⌊g m₁ / c⌋`, not at `k = 1`.
  - Case 4 (`a m₁ < c m₂ < a m₂`, `b = 0`) reduces by parameter swap `(a', b', c', m₁', m₂') = (m₂, 0, m₁, c, a)` directly into Case 3 with `b' = 0`, inheriting the same `k_max = ⌊⌈m₁ / c⌉ c / m₁⌋` factor.
  - Symmetrically, in shortest-factorization Case 1 (`a m₁ < a m₂ < b m₁ + c m₂`), the proof on line 726 asserts that `k ≥ 2` implies `β(M) = k c + g' m₁ > c + ⌈b / m₂⌉ m₁`, which requires `c > 0`. When `c = 0`, `a < b` and the shortest factorization without `a m₂` occurs at `k_max = ⌊g m₂ / b⌋` (with `g = ⌈b / m₂⌉`), giving length `g m₂ - k_max (b - a)`. Case 4 (`a m₁ < b m₁ < a m₂`, `c = 0`) reduces to Case 1 with `c' = 0` and inherits `k_max = ⌊⌈m₂ / b⌉ b / m₂⌋`.
  - Note also that the closing dichotomy proposition (Proposition 3.15, lines 794–810) remains true without modification, as its proof in `TwoBetti.lean` uses the repaired Case 4 inequalities.
- **Counterexamples** (all satisfying every hypothesis of Theorem 3.8, formalized in `ExamplesAndErrata.lean`):
  - **Case L3 (`b = 0`)**: `M = ⟨18, 20, 45⟩` with `(a, b, c, m₁, m₂) = (5, 0, 2, 4, 9)` (`g = 1`, `k_max = 2`). Here `L(x + 18) = L(x) + 1` holds for all `x ∈ M`, whereas the stated `k = 1` inequality `0 + 1 · 9 ≤ 5 + 1 · 4 - 2` (`9 ≤ 7`) fails (`erratum4_twoBetti_L3_b0`).
  - **Case L4 (`b = 0`)**: `M = ⟨14, 15, 21⟩` with `(a, b, c, m₁, m₂) = (7, 0, 5, 2, 3)` (`g = 1`, `k_max = 2`). Here `L(x + 14) = L(x) + 1` holds for all `x ∈ M`, whereas the stated `k = 1` inequality `1 · 7 ≤ 1 · 5 + 3 - 2` (`7 ≤ 6`) fails (`erratum4_twoBetti_L4_b0`).
  - **Case l1 (`c = 0`)**: `M = ⟨10, 14, 15⟩` with `(a, b, c, m₁, m₂) = (2, 3, 0, 5, 7)` (`g = 1`, `k_max = 2`). Here `ℓ(x + 15) = ℓ(x) + 1` holds for all `x ∈ M`, whereas the stated `k = 1` inequality `0 + 1 · 5 ≥ 1 · 7 - 3 + 2` (`5 ≥ 6`) fails (`erratum4_twoBetti_l1_c0`).
  - **Case l4 (`c = 0`)**: `M = ⟨10, 14, 15⟩` with `(a, b, c, m₁, m₂) = (5, 7, 0, 2, 3)` (`g = 1`, `k_max = 2`). Here `ℓ(x + 15) = ℓ(x) + 1` holds for all `x ∈ M`, whereas the stated `k = 1` inequality `1 · 5 ≥ 1 · 7 - 3 + 2` (`5 ≥ 6`) fails (`erratum4_twoBetti_l4_c0`).
- **Repaired statements**: Proved in `TwoBetti.lean`:
  - `twoBetti_maxLength_case3_general` (with exact criterion `g m₂ ≤ g m₁ + ⌊g m₁ / c⌋ (a - c)` when `b = 0`) and `twoBetti_maxLength_case3_of_ne_zero` (the paper's verbatim criterion when `b ≠ 0`);
  - `twoBetti_maxLength_case4_general` (exact criterion `g a ≤ g c + ⌊g c / m₁⌋ (m₂ - m₁)`) and `twoBetti_maxLength_case4_of_kmax_eq_one` (the paper's verbatim criterion when `k_max = 1`);
  - `twoBetti_minimalLength_case1_general` (exact criterion `g m₂ - ⌊g m₂ / b⌋ (b - a) ≤ g m₁` when `c = 0`) and `twoBetti_minimalLength_case1_of_ne_zero` (the paper's verbatim criterion when `c ≠ 0`);
  - `twoBetti_minimalLength_case4_general` (exact criterion `g b - ⌊g b / m₂⌋ (m₂ - m₁) ≤ g a`) and `twoBetti_minimalLength_case4_of_kmax_eq_one` (the paper's verbatim criterion when `k_max = 1`).
