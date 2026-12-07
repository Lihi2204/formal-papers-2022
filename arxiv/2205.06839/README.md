# On Weighted Greedy-type Bases (`arXiv:2205.06839v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, construction, lemma, proposition, theorem, corollary, and remark in Hung Viet Chu, *"On Weighted Greedy-type Bases"* (`arXiv:2205.06839v3`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and all declarations wrapped inside `namespace Papers.arxiv_2205_06839`.

## Source & Attribution

- **Title**: *On Weighted Greedy-type Bases*
- **Author(s)**: Hung Viet Chu
- **Copyright**: Copyright © 2022 Hung Viet Chu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.06839 (`arXiv:2205.06839v3`, 2022-05-05); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target axioms**: **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Carriers**: Canonical `SchauderBasis 𝕜 X` (`Mathlib`), `SchauderBasis.subsequence` (`TauCeti`), `GeneralSchauderBasis.IsEquivalent` and `ZeroAtInftyContinuousMap.unconditionalBasis` (`PaperLib`), and `GreedyBasis.MarkushevichBasis` / `GreedyBasis.NullSolidSeq` (`PaperLib`).
- **Source discrepancy note**: Proposition 2.5 (`main.tex:249`) contains a minor subscript typo (`a_0 = 0` for `a_n = 0`). Both the counterexample to the literal text (`prop_2_5_literal_a0_counterexample`) and the sharp repaired statement (`norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero`) are proved under standard Lean axioms and documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2205_06839/Basic.lean](Papers/arxiv_2205_06839/Basic.lean) | Standing Schauder basis constants (Eq. (1.1), Eq. (1.2), and `K_b`), `toMarkushevich` bridge, finite projections, indicator vectors, support, greedy sets, `c0Basis`, `IsEquivalentToC0`, `HasSubseqEquivalentToC0` |
| [Papers/arxiv_2205_06839/Unweighted.lean](Papers/arxiv_2205_06839/Unweighted.lean) | Classical unweighted approximation errors and greedy, almost greedy, partially greedy, unconditional, lattice-unconditional, (super)democratic, and (super)conservative predicates + bridges |
| [Papers/arxiv_2205_06839/Defs.lean](Papers/arxiv_2205_06839/Defs.lean) | Sequential weights (Definition 1.1, Eq. (1.4)–(1.5)), set weights (Definition 1.2), weighted predicates and least constants (Definitions 1.3–1.4, 2.2, 2.6, 4.1, 5.1–5.2, 5.4), Remark 1.5, structured weights (Definition 3.3), Chebyshev greedy sum existence |
| [Papers/arxiv_2205_06839/Foundations.lean](Papers/arxiv_2205_06839/Foundations.lean) | Truncation operator `T_α`, Theorem 7.1, Lemma 7.2 (Eq. (7.1)), Abel summation bounds, `c₀`-equivalence criterion & greedy transfer |
| [Papers/arxiv_2205_06839/Characterizations.lean](Papers/arxiv_2205_06839/Characterizations.lean) | Section 2: Theorem 2.3, Lemma 2.4 (Eq. (2.1)), Proposition 2.5 (repair + counterexample), Theorem 2.8, Theorem 2.9, Theorem 2.10, Corollary 2.11 |
| [Papers/arxiv_2205_06839/C0Criteria.lean](Papers/arxiv_2205_06839/C0Criteria.lean) | `c₀` basis transfers, `cardSetWeight` equivalences with classical Konyagin–Temlyakov and `[DKKT]` theorems, extreme-point convexity bounds, sequence-weight trichotomy lemmas |
| [Papers/arxiv_2205_06839/SemiGreedy.lean](Papers/arxiv_2205_06839/SemiGreedy.lean) | Sections 4 & 6: Theorem 4.2, Proposition 4.3, Remark 4.4, Theorem 4.5, Theorem 4.6, Proposition 6.1 |
| [Papers/arxiv_2205_06839/PartiallyGreedy.lean](Papers/arxiv_2205_06839/PartiallyGreedy.lean) | Section 5: Theorem 5.3, Theorem 5.5, Theorem 5.6, Remark 5.8 sharpness (`halfSeqWeight`) |
| [Papers/arxiv_2205_06839/Separation.lean](Papers/arxiv_2205_06839/Separation.lean) | Section 3: Theorem 3.1, Chu sequence space `ChuSpace`, canonical basis `chuBasis`, dyadic estimates, structured weight `chuStructuredWeight`, Theorem 3.4, joint witness |
| [Papers/arxiv_2205_06839/PartialSeparation.lean](Papers/arxiv_2205_06839/PartialSeparation.lean) | Theorem 5.7 separation for `ω`-partially greedy bases and extended joint witness including Remark 5.8 |

## Theorem Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2205_06839`) |
| :--- | :--- |
| Definition 1.1 (Eq. (1.4)–(1.5)) | `IsSeqWeight`, `IsSeqGreedyWith`, `IsSeqAlmostGreedyWith` |
| Definitions 1.2–1.4, Remark 1.5 | `IsSetWeight`, `IsOmegaGreedyWith`, `IsOmegaAlmostGreedyWith`, `isSeqGreedyWith_iff_isOmegaGreedyWith_ofSeqWeight`, `isSeqAlmostGreedyWith_iff_isOmegaAlmostGreedyWith_ofSeqWeight` |
| Definitions 2.1–2.2 | `IsSuppressionUnconditionalWith`, `IsLatticeUnconditionalWith`, `HasOmegaPropertyAWith` |
| Theorem 2.3 | `IsOmegaGreedyWith.isSuppressionUnconditionalWith_and_hasOmegaPropertyAWith`, `IsOmegaGreedyWith.of_suppressionUnconditional_and_omegaPropertyA` |
| Lemma 2.4 (Eq. (2.1)) | `hasOmegaPropertyAWith_iff_sub_proj` |
| Proposition 2.5 | `norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero` (repaired), `prop_2_5_literal_a0_counterexample` (literal-statement counterexample) |
| Definition 2.6, Remark 2.7 | `IsOmegaDisjointDemocraticWith`, `IsOmegaDisjointSuperDemocraticWith`, `IsOmegaDemocraticWith`, `IsOmegaSuperDemocraticWith` |
| Theorem 2.8 | `hasOmegaPropertyA_of_unconditional_and_disjointDemocratic`, `isOmegaGreedy_tfae` |
| Theorem 2.9 | `IsOmegaAlmostGreedyWith.isSuppressionQuasiGreedyWith_and_hasOmegaPropertyAWith`, `IsOmegaAlmostGreedyWith.of_suppressionQuasiGreedy_and_omegaPropertyA` |
| Theorem 2.10 | `isOmegaAlmostGreedy_tfae` |
| Corollary 2.11 | `isUnconditional_iff_exists_isOmegaGreedy`, `isQuasiGreedy_iff_exists_isOmegaAlmostGreedy` |
| Theorem 3.1 | `isGreedy_or_hasSubseqEquivalentToC0_of_isSeqGreedy`, `isAlmostGreedy_or_hasSubseqEquivalentToC0_of_isSeqAlmostGreedy` |
| Definitions 3.2–3.3 | `HasSeqPropertyAWith`, `HasPropertyA`, `IsStructuredWeight` |
| Theorem 3.4 | `exists_isOmegaGreedy_structured_not_isSeqAlmostGreedy`, `chuBasis_joint_witness` |
| Definition 4.1 | `IsChebyshevGreedySum`, `exists_isChebyshevGreedySum`, `IsOmegaSemiGreedyWith` |
| Theorem 4.2 | `isOmegaSemiGreedy_iff_isOmegaAlmostGreedy` |
| Proposition 4.3 | `omegaSemiGreedy_bound_of_le_limsup`, `isEquivalentToC0_of_omegaSemiGreedy_iSup_or_tsum`, `hasSubseqEquivalentToC0_of_omegaSemiGreedy_iInf_zero` |
| Remark 4.4 | `disjointSuperDemocratic_bound_of_le_limsup`, `isEquivalentToC0_of_omegaDisjointSuperDemocratic_iSup_or_tsum`, `hasSubseqEquivalentToC0_of_omegaDisjointSuperDemocratic_iInf_zero` |
| Theorem 4.5 | `IsOmegaSemiGreedy.isQuasiGreedy_and_isOmegaSuperDemocratic` |
| Theorem 4.6 | `IsOmegaSemiGreedyWith.of_suppressionQuasiGreedy_and_omegaDisjointSuperDemocratic`, `isOmegaSemiGreedy_of_isQuasiGreedy_and_isOmegaDisjointSuperDemocratic` |
| Definitions 5.1–5.2, 5.4 | `IsOmegaPartiallyGreedyWith`, `IsOmegaPSLCWith`, `IsOmegaConservativeWith`, `IsOmegaSuperConservativeWith` |
| Theorem 5.3 | `IsOmegaPartiallyGreedyWith.isSuppressionQuasiGreedyWith_and_isOmegaPSLCWith`, `IsOmegaPartiallyGreedyWith.of_suppressionQuasiGreedy_and_omegaPSLC` |
| Theorem 5.5 | `isOmegaPartiallyGreedy_tfae` |
| Theorem 5.6 | `isPartiallyGreedy_of_isSeqPartiallyGreedy_pos_iInf` |
| Theorem 5.7 | `not_isSeqPartiallyGreedy_pos_iInf_chuBasis`, `exists_isOmegaPartiallyGreedy_structured_not_isSeqPartiallyGreedy`, `chuBasis_partial_joint_witness` |
| Remark 5.8 | `halfSeqWeight`, `isSeqWeight_halfSeqWeight`, `iInf_halfSeqWeight_eq_zero`, `isSeqPartiallyGreedy_halfSeqWeight_of_isQuasiGreedy` |
| Proposition 6.1 | `isOmegaSuperDemocratic_iff_isOmegaDisjointSuperDemocratic` |
| Theorem 7.1, Lemma 7.2 (Eq. (7.1)) | `norm_truncOp_le`, `min_coord_mul_signedIndicator_le` |

## Formalization Notes

This section records statement discrepancies encountered when formalizing Hung Viet Chu, *"On Weighted Greedy-type Bases"* (`arXiv:2205.06839v3`, 2022-05-05, `CC BY 4.0`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Subscript Typo in Proposition 2.5 (`main.tex:249`)

- **Source statement (`main.tex`, line 249, `arXiv:2205.06839v3`)**:
  For a $\mathbf{K}_s$-suppression unconditional basis $(e_n)_{n=1}^\infty$ and fixed $N \in \mathbb{N}$, Proposition 2.5 states:
  > *"For any scalars $a_1, \ldots, a_N, b_1, \ldots, b_N$ so that either $a_0 = 0$ or $\mathrm{sgn}(a_n) = \mathrm{sgn}(b_n)$ and $|a_n| \leqslant |b_n|$ for all $1 \le n \le N$, we have $\|\sum_{n=1}^N a_n e_n\| \le \mathbf{K}_s \|\sum_{n=1}^N b_n e_n\|$."*
- **Discrepancy**: In the paper's 1-indexed notation ($1 \le n \le N$), `$a_0 = 0$` is a subscript typographical error for the coordinate-wise alternative `$a_n = 0$` (for each index $n$, either $a_n = 0$ or $\mathrm{sgn}(a_n) = \mathrm{sgn}(b_n)$ and $|a_n| \le |b_n|$), as used in the cited `[AW, Proposition 2.1]`. Taking literally a single vanishing scalar (`a 0 = 0` in 0-indexed coordinates) while leaving remaining coordinates unconstrained violates the inequality.
- **Counterexample (standard Lean axioms only)**: Formalized in [`Papers.arxiv_2205_06839.prop_2_5_literal_a0_counterexample`](Papers/arxiv_2205_06839/Characterizations.lean) on the canonical normalized `1`-suppression unconditional Schauder basis `c0Basis ℝ` of `C₀(ℕ, ℝ)` with `N = 2`, `a 0 = 0`, `a 1 = 2`, `d 0 = 0`, `d 1 = 1` (`‖a₁ e₁‖ = 2 > 1 = 1 * ‖d₁ e₁‖`).
- **Sharp repair and downstream restoration**: Formalized in [`Papers.arxiv_2205_06839.norm_sum_le_suppressionUnconditionalConst_of_sign_or_zero`](Papers/arxiv_2205_06839/Characterizations.lean) under the sharp coordinate-wise hypothesis `∀ n < N, a n = 0 ∨ (scalarSign (a n) = scalarSign (d n) ∧ ‖a n‖ ≤ ‖d n‖)`. All downstream results using Proposition 2.5 (including Theorem 2.3, Theorems 2.8, 2.9, and 2.10, and Corollary 2.11) are proved in full under this repaired hypothesis.
