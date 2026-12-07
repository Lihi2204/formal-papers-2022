# Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm (`arXiv:2205.03728v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, algorithms, lemmas, theorems, examples, and proofs in:

> Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski,  
> *Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm*,  
> `arXiv:2205.03728v1` (Advances in Neural Information Processing Systems 35, NeurIPS 2022).

## Formalization Notes

Source file: `nips22.tex` (`arXiv:2205.03728v1`, *"Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm"* by Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski).

### 1. Floor-Rounding Omission in Appendix G (Theorem 6, line 1675)

- **Location**: `arXiv:2205.03728v1`, Section 3 Theorem 6 (Equation (13), line 1050) and Appendix G (Proof of Theorem 6, lines 1669–1675).
- **Statement in source**: In line 1671, the proof evaluates the binomial term at the real-valued maximizer $k = \frac{1}{e} T^{s / (s + 1)}$ without rounding $k$ to an integer, writing on line 1675:
  $$r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s \cdot e} T^{s / (s + 1)} = \Omega\bigl(T^{s / (s + 1)}\bigr).$$
- **Counterexample for small $T$**: Take $T = 1$ and $s = 1$. Then $\mathcal{D}_1 = [0, 1]$, and for both $y_1 = 0$ and $y_1 = 1$, $\sup_{p \in [0, 1]} P_p(y_1) = 1$, so the Shtarkov sum is $S_1(\mathcal{D}_1) = 2$ and the exact fixed-design minimax regret is
  $$r_1^*(\mathcal{D}_1) = \log 2 \approx 0.693147 < \frac{2}{e} \approx 0.735759 = \frac{1 + 1}{1 \cdot e} \cdot 1^{1 / (1 + 1)}.$$
  This is formally verified in `Papers/arxiv-2205.03728/ErrataCounterexamples.lean` (`Papers.arxiv_2205_03728.erratum_th7_nonasymptotic_counterexample`).
- **Sharp non-asymptotic repair**: Setting $k = \bigl\lfloor \frac{1}{e} T^{s / (s + 1)} \bigr\rfloor \in \{0, \dots, T\}$ yields $k > \frac{1}{e} T^{s / (s + 1)} - 1$ and hence the non-asymptotic lower bound valid for all $T \in \mathbb{N}$ and $s > 0$:
  $$r_T^a(\mathcal{D}_s) \ge r_T^*(\mathcal{D}_s) \ge \frac{s + 1}{s \cdot e} T^{s / (s + 1)} - \frac{s + 1}{s},$$
  which recovers $\Omega(T^{s / (s + 1)})$ for all sufficiently large $T$. Formalized in `Papers.arxiv_2205_03728.th7_l_sSimplex_seqRegret_ge` and `Papers.arxiv_2205_03728.erratum_th7_sharp_repair`.

## Source & Attribution

- **Title**: *Precise Regret Bounds for Log-loss via a Truncated Bayesian Algorithm*
- **Author(s)**: Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski
- **Copyright**: Copyright © 2022 Changlong Wu, Mohsen Heidari, Ananth Grama, and Wojciech Szpankowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03728 (`arXiv:2205.03728v1`); Advances in Neural Information Processing Systems 35 (NeurIPS 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Status

All 12 modules in `Papers/arxiv-2205.03728/` and the root umbrella `Papers/arxiv-2205.03728.lean` compile cleanly with zero `sorry`s. Every definition, algorithm, lemma, theorem, example, remark, and proof from Section 2, Section 3, and Appendices A–G of `nips22.tex` (`arXiv:2205.03728v1`) is formalized inside `namespace Papers.arxiv_2205_03728`, including a formal small-horizon counterexample and sharp non-asymptotic repair for Appendix G line 1675 (documented in `## Formalization Notes`).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2205.03728/SequentialGames.lean`](Papers/arxiv_2205_03728/SequentialGames.lean) | Section 2 (Lemma 1) | `FixedDesignStrategy`, `OnlineStrategy`, `seqGameGiven`, `seqGame`, `generalSeqRegretGiven_eq_generalFixedDesignRegretGiven`, `generalFixedDesignRegret_le_generalSeqRegret` |
| [`Papers/arxiv-2205.03728/Preliminaries.lean`](Papers/arxiv_2205_03728/Preliminaries.lean) | Section 2 (Equation (5)) | `binaryLogLoss`, `bernProb`, `seqProb`, `shtarkovSum`, `fixedDesignRegret`, `seqRegret`, `seqRegret_eq_seqGame_pointwiseRegret`, `fixedDesignRegret_eq_iSup_log_shtarkovSum`, `seqRegret_le_of_strategy` |
| [`Papers/arxiv-2205.03728/BayesianPredictor.lean`](Papers/arxiv_2205_03728/BayesianPredictor.lean) | Section 2 & Appendix A (Algorithm 1, Lemma 2, Lemma 3) | `bayesStrategy`, `sum_binaryLogLoss_bayesStrategy_le`, `finBayesStrategy`, `seqClassRegret_le_log_card`, `seqRegret_le_log_card` |
| [`Papers/arxiv-2205.03728/SmoothTruncation.lean`](Papers/arxiv_2205_03728/SmoothTruncation.lean) | Section 3 & Appendix B (Definition 1, Algorithm 2, Lemma 4, Theorem 1) | `IsGlobalSeqCover`, `smoothTruncate`, `smoothTruncate_injective`, `smoothTruncBayesStrategy`, `finSmoothTruncBayesStrategy`, `lem3_smoothTrunc_likelihood_ratio`, `th1_fixed_alpha`, `th1_seqRegret_le_iInf`, `th1_constant_two_sharp`, `th1_universal_constants_ge` |
| [`Papers/arxiv-2205.03728/LipschitzUpperBound.lean`](Papers/arxiv_2205_03728/LipschitzUpperBound.lean) | Section 3 (Theorem 2, Example 1) | `parametricClass`, `lpBall_covering_bound`, `th2_lipschitz_seqRegret_le`, `logisticFun`, `logisticFun_seqRegret_le`, `logisticFun_seqRegret_le_one` |
| [`Papers/arxiv-2205.03728/LipschitzLowerBound.lean`](Papers/arxiv_2205_03728/LipschitzLowerBound.lean) | Section 3 & Appendix C (Lemma 6, Lemma 7, Theorem 3) | `lem4_shtarkov_identification_lower`, `lem5_exists_hamming_separated_code`, `th3_lipschitz_seqRegret_ge` |
| [`Papers/arxiv-2205.03728/BoundedHessianUpperBound.lean`](Papers/arxiv_2205_03728/BoundedHessianUpperBound.lean) | Section 3 & Appendix D (Theorem 4) | `HasUniformlyBoundedLogHessian`, `ray_logLikelihood_taylor_lower`, `halfClosedBall_volume_ge`, `th4_boundedHessian_compact_seqRegret_le`, `th4_boundedHessian_ball_seqRegret_le` |
| [`Papers/arxiv-2205.03728/GeneralizedLinearLowerBound.lean`](Papers/arxiv_2205_03728/GeneralizedLinearLowerBound.lean) | Section 3 & Appendix E (Lemma 8, Theorem 5) | `lem6_bernoulli_shtarkov_interval_lower`, `th5_generalizedLinear_seqRegret_ge`, `th5_l1_ball`, `th5_l2_ball`, `th5_linf_ball`, `th5_of_deriv_ne_zero`, `th5_logistic_l2_ball` |
| [`Papers/arxiv-2205.03728/FatShattering.lean`](Papers/arxiv_2205_03728/FatShattering.lean) | Section 3 & Appendix F (Definition 2, Definition 3, Algorithm 3, Lemmas 9–11, Lemma 5) | `seqFatShatteringNumber`, `discShatteringNumber`, `lem7_discShattering_le_fatShattering`, `msoaPredict`, `lem8_discCover_card_le`, `lem9_globalCover_of_discCover`, `th6_globalCover_of_fatShattering` |
| [`Papers/arxiv-2205.03728/FatShatteringApplications.lean`](Papers/arxiv_2205_03728/FatShatteringApplications.lean) | Section 3 (Example 2, Remark) | `fatShattering_poly_seqRegret_le`, `fatShattering_polylog_seqRegret_le`, `absLinearClass`, `seqFatShatteringNumber_linear_le`, `card_globalCover_ge_two_pow_of_isFatShattered`, `seqFatShatteringNumber_absLinear_le`, `ex2_absLinear_seqRegret_le` |
| [`Papers/arxiv-2205.03728/LargeDimLowerBound.lean`](Papers/arxiv_2205_03728/LargeDimLowerBound.lean) | Section 3 & Appendix G (Theorem 6) | `l_sSimplex`, `shtarkov_l_sSimplex_iSup_eq`, `th7_l_sSimplex_seqRegret_ge`, `absLinear_highDim_seqRegret_ge` |
| [`Papers/arxiv-2205.03728/ErrataCounterexamples.lean`](Papers/arxiv_2205_03728/ErrataCounterexamples.lean) | Appendix G line 1675 | `shtarkovSum_l_sSimplex_one_one`, `fixedDesignRegret_l_sSimplex_one_one`, `erratum_th7_nonasymptotic_counterexample`, `erratum_th7_sharp_repair` |

## Statement Fidelity Table

| Source Item (`arXiv:2205.03728v1`) | Lean Declaration | Status |
| --- | --- | --- |
| Equation (4) (line 321) | `seqRegret`, `seqRegret_eq_seqGame_pointwiseRegret` | Exact |
| Lemma 1 (lines 554–565) | `generalSeqRegretGiven_eq_generalFixedDesignRegretGiven`, `generalFixedDesignRegret_le_generalSeqRegret`, `fixedDesignRegret_le_seqRegret`, `exists_generalFixedDesignRegret_lt_generalSeqRegret` | Exact |
| Equation (5) (line 589) | `fixedDesignRegretGiven_eq_log_shtarkovSum`, `fixedDesignRegret_eq_iSup_log_shtarkovSum` | Exact |
| Algorithm 1 (lines 599–635) | `bayesStrategy`, `finBayesStrategy` | Exact |
| Lemma 2 (lines 637–646 & Appendix A) | `sum_binaryLogLoss_bayesStrategy_le`, `sum_binaryLogLoss_finBayesStrategy_le` | Exact |
| Lemma 3 (lines 651–655 & Appendix A) | `seqClassRegret_le_log_card`, `seqRegret_le_log_card` | Exact |
| Definition 1 (lines 668–676) | `IsGlobalSeqCover`, `ValidSeqCover` | Exact |
| Theorem 1, Equation (6) (lines 690–700) | `th1_fixed_alpha`, `th1_seqRegret_le_iInf`, `th1_constant_two_sharp`, `th1_universal_constants_ge` | Exact |
| Algorithm 2 (lines 706–742) | `smoothTruncate`, `smoothTruncBayesStrategy`, `finSmoothTruncBayesStrategy` | Exact |
| Lemma 4, Equation (7) (lines 745–764 & Appendix B) | `smoothTruncate_injective`, `card_image_smoothTruncate`, `lem3_smoothTrunc_likelihood_ratio`, `lem3_smoothTrunc_likelihood_ratio_div` | Exact |
| Theorem 2, Equation (8) (lines 833–858) | `lpBall_covering_bound`, `th2_lipschitz_seqRegret_le` | Exact |
| Example 1 (lines 860–868) | `logisticFun`, `logisticFun_seqRegret_le`, `logisticFun_seqRegret_le_one` | Exact |
| Lemma 6 (Appendix C lines 1217–1234) | `lem4_shtarkov_identification_lower`, `lem4_shtarkov_ge_of_identifiable` | Exact |
| Lemma 7 (Appendix C lines 1237–1251) | `lem5_exists_hamming_separated_code`, `lem5_exists_hamming_separated_code_of_log` | Exact |
| Theorem 3, Equation (9) (lines 880–888 & Appendix C) | `th3_lipschitz_seqRegret_ge` | Exact |
| Theorem 4, Equation (10) (lines 908–923 & Appendix D) | `HasUniformlyBoundedLogHessian`, `th4_boundedHessian_compact_seqRegret_le`, `th4_boundedHessian_ball_seqRegret_le` | Exact |
| Lemma 8 (Appendix E lines 1396–1427) | `lem6_bernoulli_shtarkov_interval_lower` | Exact |
| Theorem 5, Equation (11) (lines 944–969 & Appendix E) | `th5_generalizedLinear_seqRegret_ge`, `th5_l1_ball`, `th5_l2_ball`, `th5_linf_ball`, `th5_of_deriv_ne_zero`, `th5_logistic_l2_ball` | Exact |
| Definition 2 (lines 988–993) | `BinTree`, `IsFatShattered`, `seqFatShatteringNumber` | Exact |
| Definition 3 (Appendix F lines 1496–1501) | `IsDiscShattered`, `discShatteringNumber` | Exact |
| Lemma 9 (Appendix F lines 1505–1522) | `lem7_discShattering_le_fatShattering` | Exact |
| Algorithm 3 (Appendix F lines 1532–1570) | `msoaChoice`, `msoaState`, `msoaPredict` | Exact |
| Lemma 10 (Appendix F lines 1573–1621) | `lem8_discCover_card_le` | Exact |
| Lemma 11 (Appendix F lines 1626–1640) | `lem9_globalCover_of_discCover` | Exact |
| Lemma 5, Equation (12) (lines 1000–1012 & Appendix F) | `th6_globalCover_of_fatShattering` | Exact |
| Example 2 (lines 1019–1034) & Remark (lines 1036–1038) | `fatShattering_poly_seqRegret_le`, `fatShattering_polylog_seqRegret_le`, `absLinearClass`, `seqFatShatteringNumber_linear_le`, `card_globalCover_ge_two_pow_of_isFatShattered`, `seqFatShatteringNumber_absLinear_le`, `ex2_absLinear_seqRegret_le` | Exact |
| Theorem 6, Equation (13) (lines 1042–1065 & Appendix G) | `l_sSimplex`, `shtarkov_l_sSimplex_iSup_eq`, `th7_l_sSimplex_seqRegret_ge`, `absLinear_highDim_seqRegret_ge`, `erratum_th7_nonasymptotic_counterexample`, `erratum_th7_sharp_repair` | Repaired (see `## Formalization Notes`) |
