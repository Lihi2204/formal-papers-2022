# New Orders Among Hilbert Space Operators (`arXiv:2212.06382v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mohammad Sababheh and Hamid Reza Moradi, *"New Orders Among Hilbert Space Operators"* ([`arXiv:2212.06382`](https://arxiv.org/abs/2212.06382), v2, `main.tex`).

> **Scope notice:** All definitions, lemmas, propositions, theorems, corollaries, remarks, and Example 2.1 of `arXiv:2212.06382v2` (`main.tex`) are faithfully formalized inside `namespace Papers.arxiv_2212_06382` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero `megatheorem` or conjecture axioms. For three localized source notes on `arXiv:2212.06382v2` (the invertibility conclusion `A, B > O` in Lemma 1.2 at `main.tex:118-126`, Remark 2.4 citing `[10]` at `main.tex:688-691`, and an intermediate norm-monotonicity proof step in Theorem 3.1 / Eq. (3.6) at `main.tex:773-774`) together with our counterexamples, direct proofs, and valid counterparts, see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *New Orders Among Hilbert Space Operators*
- **Author(s)**: Mohammad Sababheh, Hamid Reza Moradi
- **Copyright**: Copyright © 2023 Mohammad Sababheh, Hamid Reza Moradi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06382 (`arXiv:2212.06382v2`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### `Papers/arxiv_2212_06382/` Modules

| File | Scope & Source Correspondence |
| :--- | :--- |
| [`Papers/arxiv_2212_06382.lean`](Papers/arxiv_2212_06382/) | Public umbrella exporting all twelve modules below |
| [`Defs.lean`](Papers/arxiv_2212_06382/Defs.lean) | Section 1 (`main.tex:56-205`): canonical `realPart` (`ℜ`) / `imaginaryPart` (`ℑ`), Cartesian & Pythagorean identities, `SemiHyponormal`, and `AlphaBetaNormal` (`0 < α ≤ 1 ≤ β`, Eq. (1.5)) |
| [`SectionOneLemmas.lean`](Papers/arxiv_2212_06382/SectionOneLemmas.lean) | Section 1 Hilbert-space block-operator and operator-mean wrappers (Lemmas 1.1–1.5 and Remark 1.1 / Eq. (1.4), `main.tex:102-172`) |
| [`SectionOneMatrix.lean`](Papers/arxiv_2212_06382/SectionOneMatrix.lean) | Section 1 matrix singular-value wrappers (Lemmas 1.6–1.7, `main.tex:175-195`) |
| [`MixedSchwarz.lean`](Papers/arxiv_2212_06382/MixedSchwarz.lean) | Non-unital and unital polar-factor CFC conjugation (`U cfc(h, |T|) U^* ≤ cfc(h, |T^*|)`), Kittaneh's generalized mixed Schwarz inequality (`[3]`, `main.tex:493-498`), Kato's mixed Schwarz inequality (`[7]`, `main.tex:235-236`), and the introductory AM–GM norm inequality Eq. (1.1) (`main.tex:60-62`) |
| [`OneOperator.lean`](Papers/arxiv_2212_06382/OneOperator.lean) | Section 2.1 operator-order inequalities (`main.tex:221-461`): semi-hyponormal and normal inequalities (Proposition 2.1, Eq. (2.1), Theorem 2.1, Eqs. (2.2)–(2.3)), `(α, β)`-normal block characterization (Theorem 2.2 / Eq. (2.4), `main.tex:319-361`) and operator-mean inequalities (Theorem 2.3, Eqs. (2.8)–(2.9), Theorem 2.4, weighted geometric/arithmetic mean extensions, and modulus comparison Theorem 2.5) |
| [`OneOperatorMatrix.lean`](Papers/arxiv_2212_06382/OneOperatorMatrix.lean) | Section 2.1 singular-value, unitarily invariant seminorm, and `2 × 2` example (`main.tex:291-300`, `412-419`, `463-480`): semi-hyponormal singular-value Corollary 2.1, `(α, β)`-normal singular-value and unitarily invariant seminorm Corollary 2.2, and explicit `2 × 2` strictness Example 2.1 |
| [`TwoOperator.lean`](Papers/arxiv_2212_06382/TwoOperator.lean) | Section 2.2 order inequalities (`main.tex:483-611`): two-operator block positivity Lemma 2.1, Theorem 2.6 (Eq. (2.11)), Remark 2.1, Corollaries 2.3–2.4 (Eqs. (2.15)–(2.16)), Corollary 2.5, and Remark 2.2 Cartesian specializations |
| [`TwoOperatorSingularValues.lean`](Papers/arxiv_2212_06382/TwoOperatorSingularValues.lean) | Section 2.2 singular-value and unitarily invariant seminorm inequalities (`main.tex:614-686`): Remark 2.3 (Tao/Audeh–Kittaneh/Chen–Zhang bounds) and Corollary 2.6 (Eq. (2.17)) |
| [`TwoOperatorComplexSum.lean`](Papers/arxiv_2212_06382/TwoOperatorComplexSum.lean) | Section 2.2 positive semidefinite complex-sum counterparts to Remark 2.4 (`main.tex:688-691`): valid operator and matrix Ky Fan, unitarily invariant seminorm, spectral-norm, and commuting singular-value bounds for `S ± i T` (`S, T ≥ 0`) |
| [`NumericalRadius.lean`](Papers/arxiv_2212_06382/NumericalRadius.lean) | Section 3 (`main.tex:693-801`): Yamazaki's numerical radius formula, Corollary 3.1 (Eq. (3.1)), Remark 3.1, Remark 3.2 (Kittaneh's Eqs. (3.2)–(3.5) and refinement via Eq. (3.1)), `(α, β)`-normal lower bound Theorem 3.1 (Eq. (3.6), proved directly via quadratic forms bypassing the invalid norm-monotonicity step at `main.tex:773-774`), general Eq. (3.7) (`half_norm_le_numericalRadius`), `(α, β)`-normal consequence (`one_le_max_sqrt_one_add_inv_sq_sqrt_one_add_sq`, `cor_alphaBetaNormal_half_norm_le_numericalRadius`), hyponormal `1/√2 ‖T‖ ≤ ω(T)`, and Remark 3.3 (corrected Dragomir–Moslehian inequality) |
| [`Errata.lean`](Papers/arxiv_2212_06382/Errata.lean) | Introductory counterexamples (Eq. (1.2), Eq. (1.3), `ℜ(T) ≤ |T|`, `main.tex:64-87`), Section 1 Lemma 1.2 invertibility counterexample (`main.tex:118-126`), Section 2.1 general singular-value counterexample (`main.tex:288-290`), and Section 3 Theorem 3.1 proof-step counterexamples (`main.tex:773-774`) |
| [`ErrataComplexSum.lean`](Papers/arxiv_2212_06382/ErrataComplexSum.lean) | Section 2.2 `2 × 2` positive semidefinite and strictly positive definite complex-sum counterexamples to Remark 2.4 (`main.tex:688-691`) |

### Supporting Reusable `PaperLib` Leaves

* `PaperLib/Analysis/InnerProductSpace/OperatorMean/VigierParallelSum.lean`: Vigier monotone/antitone SOT limits, block-positivity swap (Lemma 1.1), non-strict Schur complement (Lemma 1.4), `±X ≤ A ↔ [[A, X], [X, A]] ≥ 0`, and Anderson–Duffin parallel sum.
* `PaperLib/Analysis/InnerProductSpace/OperatorMean/WeightedGeometricMean.lean`: Invertible & Vigier-extended weighted geometric mean `A ♯_t B`, Ando's block characterization (Lemma 1.2), weighted block preservation (Lemma 1.5), and two-sided sandwich `±X ≤ A, B → ±X ≤ A ♯_t B`.
* `PaperLib/Analysis/InnerProductSpace/OperatorMean/BlockCharacterization.lean`: Block-positivity characterizations (Lemma 1.3 quadratic form, Lemma 1.2, Lemma 1.5) on bounded Hilbert-space operators.
* `PaperLib/Analysis/Matrix/BlockSingularValue/AudehKittanehTao.lean`: Audeh–Kittaneh (Lemma 1.6) and Tao (Lemma 1.7) block-matrix singular-value inequalities and unitarily invariant seminorm corollaries.
* `PaperLib/Analysis/Matrix/BlockSingularValue/ComplexSum.lean`: Singular-value and Ky Fan inequalities for `S + i T` (`S, T ≥ 0`) alongside `2 × 2` counterexamples to `s_j(S + i T) ≤ s_j(S + T)`.

## Formalization Notes

Source: Mohammad Sababheh and Hamid Reza Moradi, *"New Orders Among Hilbert Space Operators"*, `arXiv:2212.06382v2` (`main.tex`).

This section documents three localized mathematical notes on `arXiv:2212.06382v2`, together with our formal Lean 4 counterexamples, independent sound proofs, and valid counterparts under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 1 Lemma 1.2 Invertibility Conclusion (`main.tex:118-126`, `arXiv:2212.06382v2`)

- **Statement in source (`main.tex:118-126`)**: Citing `[1, Theorem 3.4]`, Lemma 1.2 states that if `C` is self-adjoint and `[[A, C], [C, B]] ≥ O`, then `A, B > O` and `± C ≤ A ♯ B`, where `main.tex:57` defines `A > O` as `A ≥ O` being invertible.
- **Mathematical status**: Block positivity `[[A, C], [C, B]] ≥ O` implies `A, B ≥ O`, not invertibility (`A, B > O`), which fails even for nonzero projections such as `A = B = C = diag(1, 0)` on `ℂ²`. Using the Vigier-extended geometric mean `opGeometricMean` (`A ♯ B`), the sound conclusion `0 ≤ A ∧ 0 ≤ B ∧ ± C ≤ A ♯ B` holds unconditionally without invertibility and supports all downstream applications (such as Theorem 2.1).
- **Formal declarations**:
  - Invertibility counterexample: `Papers.arxiv_2212_06382.not_lemma4_invertible_of_blockOp_nonneg` ([`Errata.lean`](Papers/arxiv_2212_06382/Errata.lean))
  - Valid general statement: `Papers.arxiv_2212_06382.lemma2_neg_opGeometricMean_le` ([`SectionOneLemmas.lean`](Papers/arxiv_2212_06382/SectionOneLemmas.lean))

---

### 2. Section 2.2 Remark 2.4 on `s_j(S + i T) ≤ s_j(S + T)` (`main.tex:688-691`, `arXiv:2212.06382v2`)

- **Statement in source (`main.tex:688-691`)**: Quotes `[10]` (Ando 1978) as stating that for positive semidefinite matrices `S` and `T`, `s_j(S + i T) ≤ s_j(S + T)` holds for all singular values `j`.
- **Mathematical status**: The bound holds for the operator norm (`j = 0`), all Ky Fan `k`-sums (`k ≥ 1`), all unitarily invariant seminorms, and when `S` and `T` commute, but can fail at individual singular values `j ≥ 1` even for strictly positive definite `2 × 2` matrices.
- **Formal declarations**:
  - Counterexamples: `Papers.arxiv_2212_06382.not_forall_posSemidef_complexSum_singularValues_le`, `Papers.arxiv_2212_06382.exists_posDef_complexSum_singularValues_one_lt` ([`ErrataComplexSum.lean`](Papers/arxiv_2212_06382/ErrataComplexSum.lean))
  - Valid operator and matrix bounds: `Papers.arxiv_2212_06382.rem_posSemidef_complexSum_valid`, `Papers.arxiv_2212_06382.rem_posSemidef_matrix_complexSum_valid` ([`TwoOperatorComplexSum.lean`](Papers/arxiv_2212_06382/TwoOperatorComplexSum.lean))

---

### 3. Invalid Intermediate Step in Section 3 Theorem 3.1 (Eq. (3.6)) (`main.tex:773-774`, `arXiv:2212.06382v2`)

- **Issue (`main.tex:773-774`)**: In the proof of Theorem 3.1 / Eq. (3.6) (`main.tex:763-767`), lines 773–774 assert
  `‖(1 + α²)|T|² + T² + (T^*)²‖ + ‖(1 + α²)|T|² - (T² + (T^*)²)‖ ≤ ‖|T|² + |T^*|² + T² + (T^*)²‖ + ‖|T|² + |T^*|² - (T² + (T^*)²)‖`
  by combining `(1 + α²)|T|² ≤ |T|² + |T^*|²` with operator-norm monotonicity. Because `T² + (T^*)²` is self-adjoint but not positive/negative semidefinite in general, `0 ≤ B ≤ A` does not imply `‖B + C‖ + ‖B - C‖ ≤ ‖A + C‖ + ‖A - C‖` for self-adjoint `C`:
  - Termwise failure: `T = i I`, `α = 1/2` gives `‖|T|² + |T^*|² + T² + (T^*)²‖ = 0 < 3/4 = ‖(1 + α²)|T|² + T² + (T^*)²‖`.
  - Full-sum failure on a genuine `(α, β)`-normal operator (`0 < α ≤ 1 ≤ β`): `T = [[0, 1], [2, 0]]`, `α = 1/2`, `β = 2` has `(1 + α²)|T|² = diag(5, 5/4) ≤ diag(5, 5) = |T|² + |T^*|²` and `T² + (T^*)² = diag(4, 4)`, yielding `11.75 = 47/4 > 10`.
- **Sound proof of Theorem 3.1 (Eq. (3.6))**: Theorem 3.1 (Eq. (3.6)) itself is true and is proved directly without invoking the norm-monotonicity step at `main.tex:773-774` by expanding quadratic forms on `ℜ(T)` and `ℑ(T)`.
- **Formal declarations**:
  - Proof-step counterexamples: `Papers.arxiv_2212_06382.not_termwise_norm_add_pos_le`, `Papers.arxiv_2212_06382.not_sum_norm_add_sub_le_of_pos_le`, `Papers.arxiv_2212_06382.not_step_line774_norm_sum_le` ([`Errata.lean`](Papers/arxiv_2212_06382/Errata.lean))
  - Sound proof of Theorem 3.1 (Eq. (3.6)) bypassing `main.tex:773-774`: `Papers.arxiv_2212_06382.thm_alphaBetaNormal_numericalRadius_lower` ([`NumericalRadius.lean`](Papers/arxiv_2212_06382/NumericalRadius.lean))
- **Note on Kittaneh specialization (`main.tex:731, 735`)**: In Remark 3.2 (`main.tex:731, 735`), Eq. (3.2) is specialized with `T_5 = O` while leaving both `T_4` and `T_6` unconstrained (producing `T_4 |0|^0 T_4^*` at `t = 1` and `T_6^* |0|^0 T_6` at `t = 0`); `kittaneh_numericalRadius_comp_rpow_le` and `kittaneh_numericalRadius_comp_sq_le` ([`NumericalRadius.lean`](Papers/arxiv_2212_06382/NumericalRadius.lean)) set `T_4 = T_5 = T_6 = 0` so the second triple vanishes at all `t ∈ [0, 1]`.
