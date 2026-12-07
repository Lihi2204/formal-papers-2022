# Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems (`arXiv:2211.10667`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Xiaowei Huang, Shihao Zhang, and
Lvzhou Li, *Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid
Problems* (`arXiv:2211.10667`, DOI: `10.1016/j.tcs.2023.114255`). Every definition, algorithm,
lemma, theorem, classical lower bound, and 2-bases matroid application in the compiled source
(`main.tex`) is proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantum Algorithms for Identifying Hidden Strings with Applications to Matroid Problems*
- **Author(s)**: Xiaowei Huang, Shihao Zhang, Lvzhou Li
- **Copyright**: Copyright © 2022 Xiaowei Huang, Shihao Zhang, Lvzhou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.10667 (`arXiv:2211.10667v1`); DOI: https://doi.org/10.1016/j.tcs.2023.114255
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: AI-generated Lean 4 formalization adapted from the source preprint; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_10667` and are re-exported by
`Papers/arxiv_2211_10667.lean`:

| Module | Paper Section | Key Contents |
| --- | --- | --- |
| `Defs.lean` | §1.1 | Bit-string primitives, `maxInnerProdOracle` (`O_max`), `subSetOracle` (`O_sub`), `IsHSPPair`, `hspPairs`, `deltaStrings`, Eq. (1)–(3), (6), (11), and the `main.tex:617` counterexample |
| `MaxInnerProduct.lean` | §2 | Algorithm 1 (`alg1U`), Lemma 1 (`lemma1_maxInnerProd_extraction`), Algorithm 2 (`alg2U`, `decodeHSP`), exact success probability `(1 - 1 / 2^(ω-1))^2`, `ω = 7` (`3969/4096 > 0.95`), and Theorem 1 (`theorem1_maxInnerProd`) |
| `SubSetExtraction.lean` | §3.1 | `ballCount` (`M_k`), Householder state prep `weightBallPrep` (`U_k`, Eq. (16)), `thresholdPhaseOp` (`A_k`, Eq. (12)), Algorithm 3 (`alg3U`), exact probability `M_k / 2^n` (Eq. (17)), Gaussian `Q`-bound (Eq. (19)), Hoeffding tail bound, and Lemma 2 (`lemma2_subset_extraction`) |
| `SubSetGrover.lean` | §3.2 | Two-marked Grover bound (`grover_two_marked_success`), embedding-lifted Grover (`liftedGrover`), exact scan (`exactScanU`), and two-stage Grover (`twoStageGroverU`) |
| `SubSetHSP.lean` | §3.2 | Algorithm 4 (`alg4Init`, `alg4U`, `alg4Readout`) and Theorem 2 (`theorem2_subset_hsp`, `n/2 + O(√n)` queries to `O_sub`) |
| `ClassicalLowerBounds.lean` | §4 | HSP instance count `N = C(n, 2) * 2^(n - 2)` and Theorem 3 (`theorem3_classical_lower_bounds`) plus randomized Yao-principle lower bounds |
| `MatroidApplication.lean` | §5 | Definitions 3–5 on Mathlib `Matroid`, indicator-vector oracle equivalences, 2-bases matroid ↔ HSP bijection, and applications of Theorems 1, 2, and 3 |

## Source-to-Lean Statement Map

| Paper Item | Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2211_10667.*`) |
| --- | --- | --- |
| Definition 1 (`def:rank-oracle`) | `main.tex:120-127` | `maxInnerProdOracle`, `maxInnerProdOracleInt`, `hspRankOracle` |
| Definition 2 (`def:ind-oracle`) | `main.tex:129-139` | `subSetOracle`, `subSetOracle_singleBit_eq_bitOrSet` |
| Problem HSP (`IsHSPPair`) | `main.tex:146-153` | `IsHSPPair`, `hspPairs`, `exists_isHSPPair` |
| Theorem 1 (`th:rank`) | `main.tex:188-193` | `theorem1_maxInnerProd`, `theorem1_maxInnerProd_seven_queries`, `alg2_success_prob_eq` |
| Theorem 2 (`th:independence`) | `main.tex:409-413` | `theorem2_subset_hsp`, `alg4_success_prob_ge` |
| Theorem 3 (`th:lowerbounds`) | `main.tex:202-207`, `642-676` | `theorem3_classical_lower_bounds`, `classical_maxInnerProd_lower_bound`, `randomized_maxInnerProd_lower_bound`, `classical_subSet_decisionTree_lower_bound`, `randomized_subSet_lower_bound` |
| Algorithm 1 | `main.tex:217-225` | `alg1Init`, `alg1U`, `run_alg1_apply` |
| Lemma 1 (`le:rank`) | `main.tex:227-232` | `lemma1_maxInnerProd_extraction`, `hspAmplitude_eq` |
| Algorithm 2 | `main.tex:303-330` | `alg2Init`, `alg2U`, `decodeHSP`, `decodeHSP_eq_some_iff` |
| Lemma 2 (`le:independence`) | `main.tex:415-422` | `lemma2_subset_extraction`, `alg3_success_prob_eq`, `gaussianQ_le_half_exp`, `ballCount_tail_le_exp` |
| Algorithm 3 (`al:independence`) | `main.tex:505-517` | `alg3Init`, `alg3U`, `weightBallPrep`, `thresholdPhaseOp`, `run_alg3_apply` |
| Algorithm 4 (`al:hidden-with-independence`) | `main.tex:603-613` | `alg4Init`, `alg4U`, `alg4Readout`, `phase2U`, `twoStageGroverU`, `exactScanU` |
| Definition 3 (`def:matroid`) | `main.tex:708-719` | `Mathlib.Combinatorics.Matroid`, `matroid_satisfies_def3`, `matroidOfDef3`, `IsKBaseMatroid`, `IsTwoBaseMatroid` |
| Definition 4 (`def:rank`) | `main.tex:726-733` | `matroidRank`, `matroidRank_eq_sup_indep`, `matroidRank_eq_max_inter` |
| Definition 5 (`def:matroid-oracle`) | `main.tex:736-742` | `matroidIndepOracle`, `matroidRankOracle`, `matroidRankOracle_eq_maxInnerProdOracle`, `matroidIndepOracle_eq_subSetOracle` |
| 2-bases Matroid Reduction & Applications | `main.tex:744-798` | `indicatorVec`, `twoBaseMatroid_bases_isHSPPair`, `matroidOfHSPPair`, `exists_isTwoBaseMatroid`, `twoBaseMatroid_quantum_rank_oracle`, `twoBaseMatroid_quantum_rank_oracle_seven`, `twoBaseMatroid_quantum_indep_oracle`, `twoBaseMatroid_classical_lower_bounds` |

## Upstream Libraries Reused

- **Mathlib**: `Matroid`, `Matroid.ofIsBaseOfFinite`, `IndepMatroid.ofFinite`, `Matroid.IsBase.exchange`, `Matroid.eRk`, `EuclideanSpace`, `Submodule.reflection`, `ZMod`, `integral_gaussian_Ioi`.
- **Cslib / CslibFrontier**: `Cslib.BitString`, `Cslib.BitString.weight`, `Cslib.BitString.signVal`, `Cslib.Quantum.ValueState`, `Cslib.Quantum.runValue`, `Cslib.Quantum.addStep`, `Cslib.Quantum.State`, `Cslib.Quantum.run`, `Cslib.Quantum.grover`, `Cslib.Quantum.run_grover_of_weight`, `Cslib.Quantum.grover_success`, `Cslib.Quantum.controlled`, `Cslib.Quantum.slice_run`, `Cslib.Quantum.hadamardTransform`, `Cslib.Quantum.measureOut`, `Cslib.OracleComp`, `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`, and `Cslib.Probability.PMF.pi_sum_ge_mean_add` (Hoeffding inequality).

## Formalization Notes

- **Cardinality of `Δ_t` in the proof of Theorem 2 (`main.tex:617`, `arXiv:2211.10667`)**:
  In Section 3.2, after defining `Δ_t` as the set of `n`-bit strings obtained by replacing
  exactly one `1` in `t = s ∨ s'` by `0`, the text writes `|Δ_t| = |t| - 1`. In fact, every
  string in `Δ_t` has Hamming weight `|t| - 1`, whereas the number of such strings is `|Δ_t| = |t|`
  (one per `1`-bit of `t`). We formalize the exact identity in
  `Papers.arxiv_2211_10667.card_deltaStrings_eq_weight`, prove the universal inequality
  `|Δ_{s ∨ s'}| ≠ |s ∨ s'| - 1` for every HSP pair in
  `Papers.arxiv_2211_10667.card_deltaStrings_ne_weight_sub_one`, and include the concrete
  `n = 3` witness `s = 100`, `s' = 010`, `t = 110` (`|Δ_t| = 2 ≠ 1`) in
  `Papers.arxiv_2211_10667.deltaStrings_counterexample_three`. This minor counting slip does not
  affect Theorem 2 (`th:independence`): `|Δ_t| = |t| ≤ n`, so two-stage Grover search on `Δ_t`
  still uses `O(√n)` queries and yields the full `n / 2 + O(√n)` query complexity bound proved in
  `Papers.arxiv_2211_10667.theorem2_subset_hsp`.
- **Non-asymptotic concentration for Lemma 2**:
  In Section 3.1 (`main.tex:570-596`), the source paper invokes the De Moivre–Laplace theorem and
  Eq. (19) `Q(x) ≤ (1 / 2) exp(-x^2 / 2)` to bound `1 - M_k / 2^n` for large `n`. We formalize
  Eq. (19) verbatim in `Papers.arxiv_2211_10667.gaussianQ_le_half_exp`, and additionally prove
  the non-asymptotic Hoeffding bound `1 - M_k / 2^n ≤ exp(-2 λ^2)` for all `n ≥ 1` in
  `Papers.arxiv_2211_10667.ballCount_tail_le_exp`, yielding Lemma 2 (`lemma2_subset_extraction`)
  and Theorem 2 (`theorem2_subset_hsp`) uniformly for all `n ≥ 1` and `n ≥ 2` respectively.
