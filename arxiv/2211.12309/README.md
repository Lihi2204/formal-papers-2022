# Formalization of *Some invariants related to threshold and chain graphs* (`arXiv:2211.12309v1`)

Lean 4 (`v4.36.0`) formalization of Rameez Raja & Samir Ahmad Wagay, *Some invariants related to threshold and chain graphs* (`arXiv:2211.12309v1`, 2022-11-22), inside `namespace Papers.arxiv_2211_12309` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

**Scope summary**: Every sound definition, construction, theorem, lemma, proposition, algorithm, and worked example in `§1`–`§4` of `arXiv:2211.12309v1` is formally proved, including sharp repairs for local statement/arithmetic discrepancies documented in [Formalization Notes](#formalization-notes). Four compiled key claims (Theorem 3.4, Theorem 3.5, Remark 3.3, and the literal signed upper bound of Theorem 4.3) are false under the paper's standing hypotheses and are formally refuted under standard Lean axioms (with non-vacuity witnesses and repaired counterparts where applicable); the strictly dependent downstream Remark 3.1 is omitted.

## Source & Attribution

- **Title**: *Some invariants related to threshold and chain graphs*
- **Author(s)**: Rameez Raja, Samir Ahmad Wagay
- **Copyright**: Copyright © 2022 Rameez Raja, Samir Ahmad Wagay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.12309 (`arXiv:2211.12309v1`); arXiv math.CO (2022-11-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3.4** (`arXiv:2211.12309v1`): Disproved by `Papers.arxiv_2211_12309.thm_24_refuted` on `0^1 1^3 0^1 1^1 0^1 1^1` (`τ(G) = 4`, whereas `(i)` and `(ii)` give `3` and `(iii)`/`(iv)` do not trigger under both universal-`k` and minimal-`k` readings); standing-hypothesis non-vacuity witness `Papers.arxiv_2211_12309.thm_24_nonvacuity` (see [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted Theorem 3.4): Remark 3.1.
- **Theorem 3.5** (`arXiv:2211.12309v1`): Disproved by `Papers.arxiv_2211_12309.thm_439_refuted` on `0^5 1^2 0^5 1^2` (`τ_r(G) = 7 < 8 = ∑ ((s_i + 1)/2 + t_i - 1)`); standing-hypothesis non-vacuity witness `Papers.arxiv_2211_12309.thm_439_nonvacuity` (see [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted Theorem 3.5): none.
- **Remark 3.3** (`arXiv:2211.12309v1`): All three closed-form restricted threshold dimension formulas disproved by `Papers.arxiv_2211_12309.rem_rs_refuted` on `0^3 1^2 0^3 1^2` (`τ_r = 5 < 6 = β`), `0^4 1 0^5 1` / `0^4 1 0^5 1 0^5 1` (`τ_r = 5 < 6` and `8 < 9, 10`), and `0^2 1 0^2 1` (`3 ≤ τ_r` vs `2`); standing-hypothesis non-vacuity witnesses `Papers.arxiv_2211_12309.rem_rs_nonvacuity` (see [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted Remark 3.3): none (Example 3.6 is formalized independently in `exm_452_part1` and `exm_452_part2`).
- **Theorem 4.3 (signed upper bound)** (`arXiv:2211.12309v1`): The literal signed upper bound $\lambda(G) \le \sum_{i=1}^l m_i + n_1 + \sum_{i=1}^{l-1}(n_{i+1} - m_{l+1-i})$ is disproved by `Papers.arxiv_2211_12309.thm_25_literal_upper_bound_refuted` (concrete witnesses `Papers.arxiv_2211_12309.thm_25_literal_counterexample_two` and `Papers.arxiv_2211_12309.thm_25_literal_counterexample_four`, standing-hypothesis non-vacuity witness `Papers.arxiv_2211_12309.thm_25_nonvacuity`, and repaired truncated upper bound `Papers.arxiv_2211_12309.thm_25_truncated_upper_bound`; see [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted Theorem 4.3 signed upper bound): none (lower bound, attainments, repaired upper bound, and Example 4.4 are all formalized).

## Module Map & Coverage

Shared reusable graph definitions and properties live in `PaperLib.Combinatorics.SimpleGraph.ThresholdDimension` (`SimpleGraph.thresholdDim`, `SimpleGraph.restrictedThresholdDim`, attainment, monotonicity, isomorphism invariance, `IsThresholdGraph.ediam_le_two`, `two_le_metricDim_of_isThresholdGraph`, `two_le_restrictedThresholdDim_of_connected`, and separation witnesses on `pathGraph 4` and `starGraph (0 : Fin 5)`), alongside `ThresholdGraph`, `ThresholdCreation`, `ChainGraph`, `MetricDimension`, `MetricDimensionExtremal`, `TreeMetricDimension`, `FaultTolerantMetric`, `DistanceLabeling`, and `Kneser`.

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2211_12309.lean](Papers/arxiv_2211_12309/) | Umbrella | Re-exports all paper modules in `namespace Papers.arxiv_2211_12309` |
| [Papers/arxiv_2211_12309/Defs.lean](Papers/arxiv_2211_12309/Defs.lean) | `§2`–`§4` | `creationChainGraph`, `blockThresholdGraph`, `creationThresholdGraphBlockIso`, `creationChainGraphBlockIso`, `algAThresh`, `hasPrefixDiff`, `betaChain`, `minThresholdCover`, `sharpTauTwo`, `lambdaThreshFormula`, `lambdaChainFormula` |
| [Papers/arxiv_2211_12309/MetricDimGeneral.lean](Papers/arxiv_2211_12309/MetricDimGeneral.lean) | `§2` (Theorems 2.1–2.2, Lemma 2.3, Proposition 2.1) | `leastPosMetricBound`, `metricDim_bounds_of_diam`, `metricDim_eq_one_iff_iso_pathGraph`, `metricDim_eq_card_sub_one_iff_eq_top`, `metricDim_creationThresholdGraph_one_block`, `prop_x_i_literal_counterexample`, `prop_x_ii_literal_counterexample`, `prop_x_repaired` |
| [Papers/arxiv_2211_12309/MetricDimCodes.lean](Papers/arxiv_2211_12309/MetricDimCodes.lean) | `§2` (Theorems 2.4–2.5, Algorithm-(a), Lemma 2.6, Remark 2.2, Example 2.7) | `metricDim_creationThresholdGraph_blockBinaryString`, `metricDim_creationThresholdGraph_gt_one`, `metricDim_creationThresholdGraph_bounds`, `metricDim_creationThresholdGraph_eq_upper_iff`, `alg_a_step2_typo_counterexample`, `alg_a_step3_typo_counterexample`, `metricDim_creationChainGraph_blockBinaryString`, `chain_metricDim_eq_threshold_or_sub_one`, `lem_b_clauses`, `lem_b_iii_counterexample`, `lem_b_iii_repaired`, `exm_367_part1`, `exm_367_part2` |
| [Papers/arxiv_2211_12309/ThresholdDimension.lean](Papers/arxiv_2211_12309/ThresholdDimension.lean) | `§3` (Lemma 3.1, Example 3.2, Theorems 3.3–3.4) | `thresholdDim_eq_metricDim_of_card_le_four`, `thresholdDim_creationThresholdGraph_one_block`, `exm_385_literal_counterexample`, `exm_385_repaired`, `thresholdDim_creationThresholdGraph_two_blocks`, `thm_23_i_literal_counterexample`, `thm_23_iii_literal_counterexample`, `thm_24_refuted`, `thm_24_nonvacuity` |
| [Papers/arxiv_2211_12309/RestrictedThresholdDim.lean](Papers/arxiv_2211_12309/RestrictedThresholdDim.lean) | `§3.1` (Proposition 3.2, Theorem 3.5, Remark 3.3, Example 3.6) | `half_card_le_metricDim_of_isThresholdGraph`, `half_card_le_restrictedThresholdDim`, `restrictedThresholdDim_creationThresholdGraph_one_block`, `thm_439_refuted`, `thm_439_nonvacuity`, `rem_rs_refuted`, `rem_rs_nonvacuity`, `exm_452_part1`, `exm_452_part2` |
| [Papers/arxiv_2211_12309/LambdaChromatic.lean](Papers/arxiv_2211_12309/LambdaChromatic.lean) | `§4` (Lemma 4.1, Theorem 4.2, Algorithm-(b), Theorem 4.3, Example 4.4) | `card_holes_optimal_l21`, `lambdaNumber_join_bot_top`, `thm_482_literal_counterexample`, `lambdaNumber_creationThresholdGraph_blockBinaryString`, `lambdaNumber_doubleNestedGraph`, `thm_25_lower_bound`, `thm_25_attains_min`, `thm_25_attains_max`, `thm_25_truncated_upper_bound`, `thm_25_literal_upper_bound_refuted`, `thm_25_nonvacuity`, `exm_565_lambdaNumber` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2211_12309
lake exe axioms --module Papers.arxiv_2211_12309
```

## Formalization Notes

Statement discrepancies and formal refutations discovered while formalizing Rameez Raja & Samir Ahmad Wagay, *Some invariants related to threshold and chain graphs* (`arXiv:2211.12309v1`, 2022-11-22), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2211_12309`.

### Refuted Key Results

1. **Theorem 3.4 — 3-block threshold dimension**:
   - *Literal statement*: Claims that for every connected 3-block threshold graph `0^{s₁} 1^{t₁} 0^{s₂} 1^{t₂} 0^{s₃} 1^{t₃}` and any positive integers `k₁, k₂, k₃`, one of four branch conditions determines `τ(G)` via `(i)`–`(iv)` (note also the `1`-based index `t_{3-i}` in `(i)`).
   - *Counterexample*: For `s = ![1, 1, 1]` and `t = ![3, 1, 1]` (`0^1 1^3 0^1 1^1 0^1 1^1`, 8 vertices), the true threshold dimension is `τ(G) = 4`, whereas `(i)` predicts `(t₃ - 1) + 3 = 3` at `k₁ = 3` (under both literal `t_{3-i}` and corrected `t_i`), `(ii)` triggers (`t₂ = 1 ≥ 2^{s₃} - 1`) and predicts `3` at minimal `k₂ = 2`, and the antecedents of `(iii)` and `(iv)` are false. Both the universal-`k` conjunctive reading and the minimal-`k` disjunctive reading fail.
   - *Formal proofs*: `Papers.arxiv_2211_12309.thm_24_refuted` and standing-hypothesis non-vacuity witness `Papers.arxiv_2211_12309.thm_24_nonvacuity` (`Papers/arxiv_2211_12309/ThresholdDimension.lean`).
   - *Omitted downstream claim*: Remark 3.1 extends Theorem 3.4 to `k` blocks using the same conditions and is omitted as strictly dependent on refuted Theorem 3.4.

2. **Theorem 3.5 — multi-block restricted threshold dimension**:
   - *Literal statement*: Claims $\tau_r(G) = \sum_{i=1}^k \bigl(\lceil s_i/2 \rceil + (t_i - 1)\bigr)$ whenever $s_i \ge 4$ and $t_i \ge 2$ for all $1 \le i \le k$.
   - *Discrepancy*: Adding cross-block edges allows multiple independent blocks to share a single compressed tail. For $k = 2$, $s = ![5, 5]$, $t = ![2, 2]$ (`0^5 1^2 0^5 1^2`, 14 vertices), embedding `G` into the threshold graph `01 01 01 01 01 0^2 1^2` gives $\tau_r(G) = 7 < 8 = \sum_{i=1}^2 (\lceil s_i/2 \rceil + t_i - 1)$.
   - *Formal proofs*: `Papers.arxiv_2211_12309.thm_439_refuted` and `Papers.arxiv_2211_12309.thm_439_nonvacuity` (`Papers/arxiv_2211_12309/RestrictedThresholdDim.lean`).

3. **Remark 3.3 — closed-form cases for restricted threshold dimension**:
   - *Literal statements*: States three closed-form formulas: (1) $\beta(G) = \tau_r(G)$ when $s_i \le 3, t_i \ge 2$; (2) alternating $\lceil s_1/2 \rceil + (\lceil s_2/2 \rceil + 1) + \cdots$ when $s_i \ge 4, t_i = 1$; and (3) $\sum_{i=1}^k \lceil s_i/2 \rceil$ when $s_i \le 3, t_i = 1$.
   - *Counterexamples*: (1) `0^3 1^2 0^3 1^2` embeds into `01 01 01 0^2 1^2`, giving $\tau_r(G) = 5 < 6 = \beta(G)$; (2) `0^4 1 0^5 1` embeds into `(01)^4 0^2 1` (`τ_r = 5 < 6`) and `0^4 1 0^5 1 0^5 1` embeds into `(01)^7 0^2 1` (`τ_r = 8 < 9, 10`, refuting both endpoint conventions); (3) `0^2 1 0^2 1` (6 vertices) satisfies $3 = 6/2 \le \tau_r(G)$ by the general connected-threshold half-order bound (`half_card_le_restrictedThresholdDim`), whereas the formula evaluates to `1 + 1 = 2`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.rem_rs_refuted` and `Papers.arxiv_2211_12309.rem_rs_nonvacuity` (`Papers/arxiv_2211_12309/RestrictedThresholdDim.lean`).

4. **Theorem 4.3 (signed upper bound) — $\lambda$-chromatic number of chain graphs**:
   - *Literal statement*: Claims $\lambda(G) \le \sum_{i=1}^l m_i + n_1 + \sum_{i=1}^{l-1}(n_{i+1} - m_{l+1-i})$.
   - *Discrepancy*: Negative differences $n_{i+1} - m_{l+1-i} < 0$ reduce the right-hand side below $\lambda(G)$: for $l = 2, m = ![1, 2], n = ![1, 1]$, $\lambda(G) = 4 > 3$, and for $l = 4, m = ![1, 2, 2, 1], n = ![1, 1, 3, 1]$, $\lambda(G) = 8 > 7$. Replacing signed subtraction by truncated subtraction $\max(n_{i+1} - m_{l+1-i}, 0)$ yields a valid upper bound; the lower bound and both attainment clauses hold as stated.
   - *Formal proofs*: `Papers.arxiv_2211_12309.thm_25_literal_upper_bound_refuted`, `Papers.arxiv_2211_12309.thm_25_literal_counterexample_two`, `Papers.arxiv_2211_12309.thm_25_literal_counterexample_four`, `Papers.arxiv_2211_12309.thm_25_nonvacuity`, and `Papers.arxiv_2211_12309.thm_25_truncated_upper_bound` (`Papers/arxiv_2211_12309/LambdaChromatic.lean`).

### Repairable Statement & Arithmetic Discrepancies

1. **Proposition 2.1 — two-block threshold metric dimension**:
   - *Discrepancy*: Clauses `(i)` and `(ii)` split on `"G₁ is not a star graph"` versus `"otherwise"`. When `(s₁, t₁) = (1, 1)`, `G₁ = K₂` is a star graph (`β(G₁) = 1`), yet `0^1 1^1 0^2 1^2` has `β = 3 ≠ 1 + (2 + 2 - 1)` and `0^1 1^1 0^2 1^1` has `β = 2 ≠ 1 + 2`. The exact condition triggering the `1`-unit adjustment is `1 < s₁ ∧ t₁ = 1`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.prop_x_i_literal_counterexample`, `Papers.arxiv_2211_12309.prop_x_ii_literal_counterexample`, and sharp repair `Papers.arxiv_2211_12309.prop_x_repaired` (`Papers/arxiv_2211_12309/MetricDimGeneral.lean`).

2. **Algorithm-(a) Step-2 & Step-3 — threshold metric-dimension recurrence**:
   - *Discrepancies*: Step-2 requires `s₂ > 1` in both disjuncts and omits `(s₁ > 1, t₁ = 1, s₂ = 1, t₂ = 1)`, returning `4` instead of `5` on `0^2 1 0 1 0^2 1^2`; Step-3 prints `α₂ + (s₃ + t₃ - 1)` instead of `α₂ + (s₄ + t₄ - 1)`, returning `6` instead of `9` on `0^2 1 0 1 0^2 1 0^3 1^3`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.alg_a_step2_typo_counterexample`, `Papers.arxiv_2211_12309.alg_a_step3_typo_counterexample`, and repaired recurrence `Papers.arxiv_2211_12309.metricDim_creationThresholdGraph_blockBinaryString` via `algAThresh` (`Papers/arxiv_2211_12309/MetricDimCodes.lean`).

3. **Lemma 2.6(iii) — two-block chain metric dimension**:
   - *Discrepancy*: Claims `β(H₂) = α' + t₂` for `s₂ = 1, t₂ > 1` without accounting for `s₁ = t₁ = 1`; on `0 1 0 1^2`, `β(H₁) = 1` and `β(H₂) = 2 ≠ 1 + 2`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.lem_b_iii_counterexample` and sharp repair `Papers.arxiv_2211_12309.lem_b_iii_repaired` (`Papers/arxiv_2211_12309/MetricDimCodes.lean`).

4. **Example 3.2 — 1-block threshold dimension numerical example**:
   - *Discrepancy*: Claims `2359 - 11 ≤ 2^{11} - 1` (`2348 ≤ 2047`, false) and `τ(0^{2359} 1^{15}) = 25` at `k = 11`. The minimal `k ≥ 2` satisfying `2359 - k ≤ 2^k - 1` is `k = 12`, giving `τ(0^{2359} 1^{15}) = 26`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.exm_385_literal_counterexample` and `Papers.arxiv_2211_12309.exm_385_repaired` (`Papers/arxiv_2211_12309/ThresholdDimension.lean`).

5. **Theorem 3.3 — two-block threshold dimension**:
   - *Discrepancies*: Clauses `(i)`–`(iii)` lack mutual regime separation (`s₁ + t₁ ≤ 2^{s₂} - 1`) and minimality of `k₁, k₂`: `(i)` holds at `(1, 3, 1, 1), k₁ = 2` predicting `2` when `τ = 4`, and `(iii)` holds at `(2, 1, 2, 1), k₂ = 1` predicting `3` when `τ = 2`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.thm_23_i_literal_counterexample`, `Papers.arxiv_2211_12309.thm_23_iii_literal_counterexample`, and sharp characterization `Papers.arxiv_2211_12309.thresholdDim_creationThresholdGraph_two_blocks` via `sharpTauTwo` (`Papers/arxiv_2211_12309/ThresholdDimension.lean`).

6. **Example 3.6 (Part 1) — restricted threshold dimension example**:
   - *Discrepancy*: For `G₁ = 0^3 1^2 0^8 1^2 0^5 1 0^6 1^4 0^7 1^2` (40 vertices), the true metric dimension is `β(G₁) = 31` rather than the printed `29`, and while the paper's supergraph `H_paper` satisfies `G₁ ≤ H_paper` and `β(H_paper) = 22`, the true restricted threshold dimension is `τ_r(G₁) = 20 < 22`.
   - *Formal proof*: `Papers.arxiv_2211_12309.exm_452_part1` (`Papers/arxiv_2211_12309/RestrictedThresholdDim.lean`).

7. **Theorem 4.2 — $\lambda$-chromatic number of threshold graphs**:
   - *Discrepancy*: The paper's local hole count $h_i = t_i + \max(t_{i-1} - s_i, 0)$ only carries holes one block forward. On `01^2 01 01 0^2 1`, two unused holes from block 0 propagate across blocks 1 and 2 to cover `0^2` in block 3, giving true $\lambda(G) = 10$ rather than `11`.
   - *Formal proofs*: `Papers.arxiv_2211_12309.thm_482_literal_counterexample` and cumulative-hole repair `Papers.arxiv_2211_12309.lambdaNumber_creationThresholdGraph_blockBinaryString` via `lambdaThreshFormula` (`Papers/arxiv_2211_12309/LambdaChromatic.lean`).
