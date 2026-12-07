# Coding Schemes for Locally Balanced Constraints (`arXiv:2201.12238v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian Ge, and Yiwei Zhang**,
*"Coding schemes for locally balanced constraints"*, `arXiv:2201.12238v1` (2022), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms,
megatheorems, or external conjecture hypotheses.

## Formalization Notes

The notes below record mathematical boundary clarifications in the compiled preprint
Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian Ge, and Yiwei Zhang,
*"Coding schemes for locally balanced constraints"*, `arXiv:2201.12238v1`
(`Coding-for-locally-balanced-ISIT.tex`), together with the
corresponding machine-checked counterexamples and amended statements proved under standard Lean
axioms in `namespace Papers.arxiv_2201_12238`.

### 1. Terminal Running Digital Sum Range in Construction 2 (Section III)

- **Source location**: `Coding-for-locally-balanced-ISIT.tex`, lines 224–226 (Construction 2).
- **Source statement**: After encoding $2k$ message bits into $3k$ codeword bits via the six-state
  transducer over $\{-1, 0^+, 0^-, 1^+, 1^-, 2\}$, appending `1` when ending in $\{-1, 0^+, 1^+\}$
  and `0` when ending in $\{0^-, 1^-, 2\}$ is stated to guarantee $s_{3k+1} \in [-2, 1]$.
- **Observation & counterexample**: Throughout the $3k$-bit transducer trajectory, the running
  digital sum stays in $[-1, 2]$. When the transducer ends in state $1^+$ (where $s_{3k} = 1$),
  appending `1` produces $s_{3k+1} = 2 \notin [-2, 1]$. Concretely, for $k = 1$ and message
  $\boldsymbol{x} = (0, 0)$ under the paper's Table 3 mapping, `modifiedDyckEncode 1 ![0, 0]`
  outputs $(1, 0, 1, 1)$, which ends in $1^+$ after $3$ bits and satisfies $s_4 = 2$
  (`rdsSeq_modifiedDyckEncode_last_eq_two_witness` in `ModifiedDyckTransducer.lean`).
- **Formalized statement**: Appending the parity bit preserves the same invariant interval
  $s_i \in [-1, 2]$ for all $0 \le i \le 3k + 1$ (`rdsSeq_modifiedDyckEncode_mem_Icc`), which still
  ensures $\mathrm{dis}(\boldsymbol{y}) \le 2 - (-1) = 3$
  (`rdsDiscrepancy_modifiedDyckEncode_le`) and membership in $\Sigma^{3k+1}(\ge 4, 1)$
  (`modifiedDyckEncode_mem_stronglyLocallyBalancedWords`), leaving Theorem 1 unaffected.

### 2. Search Horizon in Construction 3 and Table 4 (Section IV)

- **Source location**: `Coding-for-locally-balanced-ISIT.tex`, lines 282–302 (Construction 3 and
  Table 4).
- **Source statement**: Construction 3 evaluates the out-core exponent $s(m)$ of Algorithm 1 for
  every $m \ge \ell - 1$ and selects a block length $m'$ maximizing the rate $s(m) / m$ without
  specifying a finite upper search cutoff $M$. Table 4 then reports maximizing rates for
  $4 \le \ell \le 14$ ($\ell$ even) and $\delta \in \{1, 2\}$, including $12 / 14$ for
  $(\ell, \delta) \in \{(12, 2), (14, 2)\}$ alongside $m' = 15$ entries such as $11 / 15$ and
  $14 / 15$.
- **Observation & counterexamples**:
  1. Over unbounded $m \ge 3$ for $(\ell, \delta) = (4, 1)$, the out-core rate $s(m) / m$ converges
     to $\log_2 \lambda$ where $\lambda \in (1, 2)$ is the unique real root of
     $X^3 - X^2 - X - 1 = 0$ (`tendsto_graphSearchRate_four_one`), while $s(m) / m < \log_2 \lambda$
     strictly for every $m \ge 3$ because $2^s \ne \lambda^m$; consequently no global maximizer
     $m' \ge 3$ exists (`not_exists_max_rate_four_one` in `GraphSearchRateLimit.lean`).
  2. In Table 4, ten of the twelve entries maximize $s(m) / m$ over $\ell - 1 \le m \le 15$,
     whereas for $(\ell, \delta) = (12, 2)$ and $(\ell, \delta) = (14, 2)$ the reported $12 / 14$
     maximizes $s(m) / m$ over $m \le 14$, while at $m = 15$ Algorithm 1 already achieves
     $s(15) = 13$ with strictly higher rate $13 / 15 > 12 / 14$
     (`algorithm1OutDegExp_twelve_two_fifteen`, `graphSearchRate_twelve_two_fourteen_lt_fifteen`,
     `algorithm1OutDegExp_fourteen_two_fifteen`, and
     `graphSearchRate_fourteen_two_fourteen_lt_fifteen` in `GraphSearchTable.lean`).
- **Amended statements**: Over any finite cutoff $\ell - 1 \le m \le M$, a rate-maximizing block
  length $m'$ exists (`exists_max_rate_le_cutoff` in `GraphSearchRateLimit.lean`), and the walk
  coding scheme (`graphSearchEncode`, `graphSearchDecode`) is valid for every $m \ge \ell - 1$ and
  every $k \in \mathbb{N}$ (`graphSearchEncode_mem_locallyBalancedWords`).
  `GraphSearchTable.lean` proves exact out-core values and bounded-horizon optimality on
  $\ell - 1 \le m \le 15$ (and on $\ell - 1 \le m \le 14$ plus the $m = 15$ value for $(12, 2)$ and
  $(14, 2)$).

### 3. Small-Length Thresholds in Section V (Theorem 2 and Lemmas 2–5)

- **Source location**: `Coding-for-locally-balanced-ISIT.tex`, lines 314–367 (Theorem 2 and
  Lemmas 2–5).
- **Source statement**: Theorem 2 states the order-$12$ linear recurrence
  $f_{n+12} = f_{n+11} + f_{n+10} + f_{n+9} - f_{n+6} - f_{n+4} - f_{n+3} + f_n$ for
  $f_n = \lvert \Sigma^n(6, 1) \rvert$, proved via Lemmas 2–5 without stating lower bounds on $n$.
- **Observation & counterexamples**: By Definition 1 (`Coding-for-locally-balanced-ISIT.tex`,
  lines 86–89), the $(6, 1)$-locally balanced condition quantifies over windows
  $1 \le i \le n - 5$, which is vacuous when $n \le 5$ so $\Sigma^n(6, 1) = \{0, 1\}^n$ for all
  $n \le 5$. At short lengths $n \le 5$, words such as `00000` and `11111` belong to
  $\Sigma^5(6, 1)$ yet violate the prefix-extension bijections used in Lemmas 2–5:
  - **Lemma 2** fails at $n \in \{0, 1, 2, 5\}$ (e.g., at $n = 5$,
    $f_5 = 32 \ne 30 = f_8(000) + f_8(111)$ because $111 \cdot 00000 \notin \Sigma^8(6, 1)$;
    `sixOneCount_ne_prefix_three_zero`, `sixOneCount_ne_prefix_three_one`,
    `sixOneCount_ne_prefix_three_two`, `sixOneCount_ne_prefix_three_five`, and
    `allZeros5_lemma1_counterexample_witness` in `SixOnePrefixLemmas.lean`).
  - **Lemma 3** fails at $n = 5$ ($f_7(110) = 13 \ne 14 = f_5(0) - f_5(0111)$;
    `prefixBalancedCount_one_one_zero_ne_five`, `prefixBalancedCount_zero_zero_one_ne_five`, and
    `allZeros5_lemma2_counterexample_witness`).
  - **Lemma 4** fails at $n \in \{0, 1, 5\}$ (e.g., at $n = 5$,
    $f_9(0000) = 7 \ne 8 = f_5(11)$ because $0000 \cdot 11111 \notin \Sigma^9(6, 1)$;
    `prefixBalancedCount_zero_four_ne_zero`, `prefixBalancedCount_zero_four_ne_one`,
    `prefixBalancedCount_zero_four_ne_five`, and `allOnes5_lemma3_counterexample_witness`).
  - **Lemma 5** fails at $n \in \{0, 1, 2, 3\}$
    (`sixOneCount_recurrence_diff_ne_zero`, `sixOneCount_recurrence_diff_ne_one`,
    `sixOneCount_recurrence_diff_ne_two`, and `sixOneCount_recurrence_diff_ne_three`).
  - **Theorem 2** fails at $n = 0$ ($1662 \ne 1661$), $n = 1$
    ($2974 \ne 2970$), $n = 2$ ($5326 \ne 5322$), and $n = 5$ ($30604 \ne 30606$)
    (`sixOneCount_recurrence_ne_zero`, `sixOneCount_recurrence_ne_one`,
    `sixOneCount_recurrence_ne_two`, and `sixOneCount_recurrence_ne_five` in
    `SixOneRecurrence.lean`).
- **Amended statements**: Lemmas 2–4 hold for all $n \ge 6$ (`sixOneCount_eq_prefix_three`,
  `sixOneCount_eq_prefix_four`, `prefixBalancedCount_one_one_zero`,
  `prefixBalancedCount_zero_zero_one`, `prefixBalancedCount_zero_four`,
  `prefixBalancedCount_one_four`), Lemma 5 holds for all $n \ge 4$ (`sixOneCount_recurrence_diff`),
  and Theorem 2 holds for all $n \ge 6$ (`sixOneCount_recurrence`, `sixOneCount_recurrence_nat`).
  Across all $n \in \mathbb{N}$, exact necessary-and-sufficient characterizations are proved for
  each identity: Lemma 2 holds iff $n \ge 6 \lor n = 3 \lor n = 4$
  (`sixOneCount_eq_prefix_three_iff`, `sixOneCount_eq_prefix_four_iff`), Lemma 3 holds iff
  $n \ne 5$ (`prefixBalancedCount_one_one_zero_iff`, `prefixBalancedCount_zero_zero_one_iff`),
  Lemma 4 holds iff $n \ge 6 \lor n = 2 \lor n = 3 \lor n = 4$
  (`prefixBalancedCount_zero_four_iff`, `prefixBalancedCount_one_four_iff`), Lemma 5 holds iff
  $n \ge 4$ (`sixOneCount_recurrence_diff_iff`), and Theorem 2 holds iff
  $n \ge 6 \lor n = 3 \lor n = 4$ (`sixOneCount_recurrence_iff`).

## Source & Attribution

- **Title**: *Coding schemes for locally balanced constraints*
- **Author(s)**: Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian Ge, Yiwei Zhang
- **Copyright**: Copyright © 2022 Chen Wang, Ziyang Lu, Zhaojun Lan, Gennian Ge, Yiwei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12238 (`arXiv:2201.12238v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, algorithms, examples, tables, lemmas, and theorems in
`Coding-for-locally-balanced-ISIT.tex` (`arXiv:2201.12238v1`) are
formalized inside `namespace Papers.arxiv_2201_12238` on shared canonical carriers
(`Fin n → ZMod 2`, `hammingNorm` from `TauCeti.InformationTheory.Hamming`, `DeBruijnVertex` and
`Digraph` from `PaperLib.Combinatorics.Words.DeBruijn`, and the reusable locally balanced and
running-digital-sum definitions in `PaperLib.InformationTheory.Coding.LocallyBalanced`), proved
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section II (Table 1), the background decimal approximations quoted from
Gabrys et al. (2020) for $\mathbb{C}(\ell, \delta)$ are represented via exact capacity definitions
(`Coding.locallyBalancedCapacity`), the exact entry $\mathbb{C}(4, 2) = 1$
(`locallyBalancedCapacity_four_two`), the exact strongly locally balanced capacity identity
$\mathbb{C}(\ge \ell, \delta) = \mathbb{C}_{\mathrm{RDS}}(2\delta + 1)$
(`stronglyLocallyBalancedCapacity_eq_rdsCapacity`), and the exact golden-ratio specialization
$\mathbb{C}(\ge \ell, 1) = \mathbb{C}_{\mathrm{RDS}}(3) = \log_2 \varphi$
(`stronglyLocallyBalancedCapacity_one`, `rdsCapacity_three`). Source boundary clarifications and
counterexamples are documented in `## Formalization Notes`.

## Module Map

- [`Preliminaries.lean`](Papers/arxiv_2201_12238/Preliminaries.lean) — **Section II (Preliminaries)**:
  binary de Bruijn subgraph $G_{\ell, \delta}$ vertex and shift-edge characterizations
  (`locallyBalancedDeBruijnDigraph_vertex_iff`, `locallyBalancedDeBruijnDigraph_adj_iff_coord`),
  worked running-digital-sum example $(1, 0, 0, 0, 0, 1)$ (`rdsSeq_exampleRDSWord`,
  `rdsDiscrepancy_exampleRDSWord`), exact capacity $\mathbb{C}(4, 2) = 1$
  (`locallyBalancedCapacity_four_two`), and capacity equality
  $\mathbb{C}(\ge \ell, \delta) = \mathbb{C}_{\mathrm{RDS}}(2\delta + 1)$
  (`stronglyLocallyBalancedCapacity_eq_rdsCapacity`).
- [`StronglyLocallyBalanced.lean`](Papers/arxiv_2201_12238/StronglyLocallyBalanced.lean) — **Section III, Part 1
  (Example 1, Construction 1, Lemma 1, and Table 2)**:
  rate-$0.5$ trivial encoder/decoder (`trivialSLBEncode`, `trivialSLBDecode`), bounded Dyck words
  and layer complement symmetry, Fibonacci path-count identities $p(m) = F_{m+1}$ and
  $q(m) = F_{m+2}$ (`dyckCountP_eq_fib`, `dyckCountQ_eq_fib`), the explicit rate-$0.6$
  ($3k \to 5k$) scheme matching all $8$ paths in `3-5.png` (`dyckThreeFiveEncode`,
  `dyckThreeFiveDecode`), general sequential bounded-Dyck coding (`dyckPathEncode`,
  `dyckPathDecode`), minimal block lengths for $2 \le s \le 15$ (`dyckMinBlockLen_table_two`),
  exact capacity $\mathbb{C}(\ge \ell, 1) = \mathbb{C}_{\mathrm{RDS}}(3) = \log_2 \varphi$
  (`rdsCapacity_three`, `stronglyLocallyBalancedCapacity_one`), and asymptotic optimality
  $s / m \to \mathbb{C}(\ge 4, 1)$ (`dyckMinBlockLen_rate_tendsto`,
  `dyckMinBlockLen_rate_tendsto_capacity`).
- [`ModifiedDyckTransducer.lean`](Papers/arxiv_2201_12238/ModifiedDyckTransducer.lean) — **Section III, Part 2
  (Construction 2, Table 3, and Theorem 1)**:
  the six-state RDS transducer (`TransducerState`, `transducerStep`), out-degree $4$ and incoming
  label injectivity (`transducerStep_outDegree_four`, `transducerStep_incoming_injective`),
  encoder $\Sigma^{2k} \to \Sigma^{3k+1}(\ge 4, 1)$ and backward decoder (`modifiedDyckEncode`,
  `modifiedDyckDecode`, `modifiedDyckDecode_modifiedDyckEncode`,
  `modifiedDyckEncode_mem_stronglyLocallyBalancedWords`), asymptotic rate
  $2k / (3k + 1) \to 2 / 3$ (`modifiedDyckRate_tendsto`), and the worked $8$-bit example
  (`modifiedDyckEncode_example`, `modifiedDyckDecode_example`).
- [`OutCorePeeling.lean`](Papers/arxiv_2201_12238/OutCorePeeling.lean) — **Section IV (Algorithm 1 and Construction 3)**:
  compatibility of $\Sigma^n(\ge 4, 1)$ with $\Sigma^n(\ell, 1)$ for all even $\ell$
  (`stronglyLocallyBalancedWords_subset_locallyBalancedWords_of_even`), iterative out-degree
  peeling (`peelStep`, `outCore`), universality and maximality of `algorithm1OutDegExp`
  (`algorithm1OutDegExp_isMax`), and walk-based sequential encoding/decoding
  (`graphSearchEncode`, `graphSearchDecode`, `graphSearchDecode_graphSearchEncode`,
  `graphSearchEncode_mem_locallyBalancedWords`).
- [`SuffixCoreReduction.lean`](Papers/arxiv_2201_12238/SuffixCoreReduction.lean),
  [`SuffixCoreDP.lean`](Papers/arxiv_2201_12238/SuffixCoreDP.lean), and [`FastOctDP.lean`](Papers/arxiv_2201_12238/FastOctDP.lean) —
  **Section IV Suffix-Class Reduction & Verified Dynamic Programming**:
  closed-form $(4, 2)$ optimality (`algorithm1OutDegExp_four_two`,
  `graphSearchRate_four_two_optimal`), exact $(\ell - 1)$-bit suffix-equivalence-class reduction
  (`outCore_nonempty_iff_abstractSuffixCore_nonempty`), and verified binary and $8$-lane unrolled
  suffix-tree dynamic programs (`algorithm1OutDegExp_eq_suffixCoreExp`,
  `le_algorithm1OutDegExp_of_octFix`, `algorithm1OutDegExp_le_of_octPeelEmpty`).
- [`GraphSearchTable.lean`](Papers/arxiv_2201_12238/GraphSearchTable.lean) — **Section IV, Table 4**:
  kernel-checked out-core exponents `algorithm1OutDegExp ℓ δ m' = s'` and bounded-horizon rate
  optimality for all $12$ parameter pairs $4 \le \ell \le 14$ ($\ell$ even), $\delta \in \{1, 2\}$.
- [`GraphSearchRateLimit.lean`](Papers/arxiv_2201_12238/GraphSearchRateLimit.lean) — **Section IV Horizon Analysis**:
  finite-horizon rate attainment (`exists_max_rate_le_cutoff`), exact $(4, 1)$ shifted-Tribonacci
  word count (`tribonacci_add_four`), convergence $s(m) / m \to \log_2 \lambda$
  (`tendsto_graphSearchRate_four_one`), and proof that no block length $m' \ge 3$ attains the
  supremum rate over unbounded $m \ge 3$ (`not_exists_max_rate_four_one`).
- [`SixOnePrefixLemmas.lean`](Papers/arxiv_2201_12238/SixOnePrefixLemmas.lean) and
  [`SixOneRecurrence.lean`](Papers/arxiv_2201_12238/SixOneRecurrence.lean) — **Section V (Theorem 2 and Lemmas 2–5)**:
  prefix-constrained and prefix-weight-constrained counts for $\Sigma^n(6, 1)$, Lemmas 2–5
  (`sixOneCount_eq_prefix_three`, `sixOneCount_eq_prefix_four`, `prefixBalancedCount_one_one_zero`,
  `prefixBalancedCount_zero_zero_one`, `prefixBalancedCount_zero_four`,
  `prefixBalancedCount_one_four`, `sixOneCount_recurrence_diff`), the order-$12$ linear recurrence
  for $n \ge 6$ (`sixOneCount_recurrence`, `sixOneCount_recurrence_nat`), $5$-bit sliding-window DP
  (`sixOneCount_add_five`), and the exact length-domain characterizations for Theorem 2 and
  Lemmas 2–5 (`sixOneCount_recurrence_iff`, `sixOneCount_eq_prefix_three_iff`,
  `sixOneCount_eq_prefix_four_iff`, `prefixBalancedCount_one_one_zero_iff`,
  `prefixBalancedCount_zero_zero_one_iff`, `prefixBalancedCount_zero_four_iff`,
  `prefixBalancedCount_one_four_iff`, `sixOneCount_recurrence_diff_iff`).
