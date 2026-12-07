# Locally Repairable Codes with Minimum Distance $7$ and Locality $2$ (`arXiv:2207.02994v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Yuan Gao and Siman Yang, *Some results on locally repairable codes with minimum distance $7$ and locality $2$* (`arXiv:2207.02994v1`).

## Formalization Notes

Source paper: Yuan Gao and Siman Yang, *Some results on locally repairable codes with minimum distance $7$ and locality $2$* (`arXiv:2207.02994v1`).

- **Numbering alignment**: In Section 3.1 of the source paper, the dimension upper bound appears as an unnumbered `Lemma*` environment (referred to here as **Lemma\* (unnumbered, Section 3.1)**), so the subsequent numbered lemmas compile as **Lemma 3** (Section 3.2 length upper bound), **Lemma 4** (Section 3.3 parity-check block characterization), and **Lemma 5** (Bu's $t$-spread existence theorem). All statement and equation numbers below follow the compiled numbering of `arXiv:2207.02994v1`.

## Source & Attribution

- **Title**: *Some results on locally repairable codes with minimum distance $7$ and locality $2$*
- **Author(s)**: Yuan Gao, Siman Yang
- **Copyright**: Copyright © 2022 Yuan Gao, Siman Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02994 (`arXiv:2207.02994v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, parameter bounds, parity-check characterizations, spread-trimming constructions, and explicit finite-field code examples from `arXiv:2207.02994v1` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Formalized Results

### Section 2: Preliminaries and Cited Bounds
- **Definition 1**: `Papers.arxiv_2207_02994.IsLRCWithParameters` and `Papers.arxiv_2207_02994.IsLRCWithDisjointRepairGroups` define $(n, k, d, r)_q$ linear locally repairable codes and LRCs partitioned into disjoint local repair groups of size $r + 1$, along with `IsSingletonOptimalLRC` and `IsAlmostOptimalLRC`.
- **Singleton-Like Bound (Equation (1))**: `Papers.arxiv_2207_02994.singleton_like_bound` proves $d \le n - k - \lceil k / r \rceil + 2$.
- **Lemma 1 (Equation (2))**: `Papers.arxiv_2207_02994.guruswami_xing_yuan_parameter_eq` proves the Guruswami–Xing–Yuan equivalence between attaining the Singleton-like bound and $n - k - \frac{n}{r + 1} = d - 2 - \lfloor \frac{d - 2}{r + 1} \rfloor$ when $(r + 1) \mid n$ and $d - 2 \not\equiv r \pmod{r + 1}$.
- **Lemma 2**: `Papers.arxiv_2207_02994.xing_yuan_no_optimal_lrc` proves the Xing–Yuan non-existence of Singleton-optimal LRCs when $(r + 1) \mid n$ and $d - 2 \equiv r \pmod{r + 1}$.
- **Theorem 1**: `Papers.arxiv_2207_02994.cai_schwartz_field_size_bound` proves the Cai–Schwartz minimal prime-power field-size bounds for even and odd locality $r$.
- **Corollary 1**: `Papers.arxiv_2207_02994.cor_min_dist_le_seven` proves $d \le 7$ for every $(3L, 2(L - 2), d, 2)_q$ LRC with $n = 3L > q + 4$.

### Sections 3.1 & 3.2: Dimension and Length Upper Bounds
- **Lemma\* (unnumbered, Section 3.1; Claim 1; Equations (3)–(4))**: `Papers.arxiv_2207_02994.claim1_diffVec_linearIndependent`, `Papers.arxiv_2207_02994.claim1_two_dim_subspaces`, `Papers.arxiv_2207_02994.subspace_packing_inequality`, and `Papers.arxiv_2207_02994.dimension_upper_bound_min_dist_ge_seven` establish the subspace-packing bound $k \le \frac{rn}{r + 1} - \lceil \log_q(q + (q - 1)q(\frac{r}{2}n - r)) \rceil$ for LRCs with disjoint local repair groups and $d \ge 7$.
- **Remark 2**: `Papers.arxiv_2207_02994.wang_zhang_lin_comparison` and `Papers.arxiv_2207_02994.wang_zhang_lin_comparison_of_lrc` prove that the bound improves strictly on Wang–Zhang–Lin for $r \in \{2, 3\}$, $q \ge 2$, and $L \ge 2$.
- **Lemma 3 (Equation (5))**: `Papers.arxiv_2207_02994.length_upper_bound_almost_optimal_d7_r2` and `Papers.arxiv_2207_02994.length_upper_bound_of_disjoint_d7_r2` prove $n \le 3 + q(q + 1)$ for almost optimal $(3L, 2L - 4, 7, 2)_q$ LRCs with disjoint local repair groups.
- **Remark 3**: `Papers.arxiv_2207_02994.guruswami_chen_length_comparison` proves $3 + q(q + 1) < \frac{q^4 - 1}{q - 1}$ and $3 + q(q + 1) < \frac{3q^4}{2(q - 1)}$ for all $q \ge 2$.

### Section 3.3: Parity-Check Characterization, $2$-Spread Algorithm, and Examples
- **Lemma 4**: `Papers.arxiv_2207_02994.exists_lrc_d7_or_8_r2_iff` proves the equivalence between the existence of a $(3L, 2L - 4, d \in \{7, 8\}, 2)_q$ LRC ($L \ge 3$) with disjoint local repair groups and the existence of block vectors $\boldsymbol{u}_1^{(i)}, \boldsymbol{u}_2^{(i)} \in \mathbb{F}_q^4$ satisfying **C.1**–**C.3** (`Papers.arxiv_2207_02994.SatisfiesParityBlockConditions`).
- **Definition 2, Lemma 5, & Corollary 2**: `Papers.arxiv_2207_02994.bu_spread_exists` and `Papers.arxiv_2207_02994.two_spread_fin_four` establish the existence of $t$-spreads of size $(q^m - 1)/(q^t - 1)$ in $\mathbb{F}_q^m$ ($t \mid m$) and $2$-spreads of size $q^2 + 1$ in $\mathbb{F}_q^4$.
- **Algorithm 1 & Proposition 1**: `Papers.arxiv_2207_02994.exists_spreadTrimExecution`, `Papers.arxiv_2207_02994.spreadTrimExecution_satisfies_C1_C2_C3`, and `Papers.arxiv_2207_02994.spreadTrimExecution_lrc_params` formalize the greedy $2$-spread trimming algorithm, prove the existence of terminating executions, and verify that every terminating execution with $L \ge 3$ satisfies conditions **C.1**–**C.3** of Lemma 4.
- **Theorem 2 (Equations (6)–(7))**: `Papers.arxiv_2207_02994.spread_trim_eq6`, `Papers.arxiv_2207_02994.spread_trim_eq7`, `Papers.arxiv_2207_02994.spreadTrimExecution_length_lower_bound`, `Papers.arxiv_2207_02994.spreadTrimExecution_code_properties`, and `Papers.arxiv_2207_02994.exists_almost_optimal_lrc_d7_r2_of_spread` establish $L \ge \max\{\lceil \frac{\sqrt{2}}{3} q \rceil, 3\}$ for $q \ge 4$, prove attainment of the dimension upper bound (Equation (3)), and deduce $d = 7$ (almost optimality and best possible minimum distance) whenever $n = 3L > q + 4$.
- **Example 1**: `Papers.arxiv_2207_02994.example1_params`, `Papers.arxiv_2207_02994.example1_almost_optimal`, `Papers.arxiv_2207_02994.example1_best_min_dist`, and `Papers.arxiv_2207_02994.example1_attains_dimension_bound` verify the explicit $(9, 2, 7, 2)_4$ almost optimal LRC over $\mathbb{F}_4 = \mathbb{F}_2[X]/(X^2 + X + 1)$, its attainment of Equation (3), and its optimal minimum distance $d = 7$.
- **Example 2**: `Papers.arxiv_2207_02994.example2_params`, `Papers.arxiv_2207_02994.example2_almost_optimal`, and `Papers.arxiv_2207_02994.example2_best_min_dist` verify the explicit $(18, 8, 7, 2)_7$ almost optimal LRC over $\mathbb{F}_7$ and its optimal minimum distance $d = 7$.

## Module Map

- [`Papers/arxiv_2207_02994.lean`](Papers/arxiv_2207_02994/): Umbrella export module for `Papers.arxiv_2207_02994`.
- [`Papers/arxiv_2207_02994/Preliminaries.lean`](Papers/arxiv_2207_02994/Preliminaries.lean): LRC definitions (Definition 1), Singleton-like bound (Equation (1)), cited bounds (Lemmas 1–2, Theorem 1), and Corollary 1.
- [`Papers/arxiv_2207_02994/DimensionAndLengthBounds.lean`](Papers/arxiv_2207_02994/DimensionAndLengthBounds.lean): Dimension upper bound (Lemma\* in Section 3.1, Claim 1, Equations (3)–(4)), length upper bound (Lemma 3, Equation (5)), and literature comparisons (Remarks 2–3).
- [`Papers/arxiv_2207_02994/SpreadConstruction.lean`](Papers/arxiv_2207_02994/SpreadConstruction.lean): Parity-check block characterization (Lemma 4) and spread existence (Definition 2, Lemma 5, Corollary 2).
- [`Papers/arxiv_2207_02994/SpreadTrimAlgorithm.lean`](Papers/arxiv_2207_02994/SpreadTrimAlgorithm.lean): Greedy $2$-spread trimming algorithm (Algorithm 1), Proposition 1, and Theorem 2 (Equations (6)–(7)).
- [`Papers/arxiv_2207_02994/Examples.lean`](Papers/arxiv_2207_02994/Examples.lean): Explicit code constructions over $\mathbb{F}_4$ and $\mathbb{F}_7$ (Examples 1–2).
- Supporting library modules:
  - `PaperLib.InformationTheory.LocallyRepairableCode.DisjointPartition`
  - `PaperLib.InformationTheory.LocallyRepairableCode.DisjointRepairMatrix`
  - `PaperLib.InformationTheory.LocallyRepairableCode.FieldSizeBound`
