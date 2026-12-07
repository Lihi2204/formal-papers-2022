# Rainbow Powers of a Hamilton Cycle in $G_{n,p}$ (`arXiv:2210.08534`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Rainbow powers of a Hamilton cycle in $G_{n,p}$** by Tolson Bell and Alan Frieze (`arXiv:2210.08534v2`, published in *Journal of Graph Theory*, 2023, DOI `10.1002/jgt.23054`), proved under standard Lean axioms inside `namespace Papers.arxiv_2210_08534`.

## Source & Attribution

- **Title**: *Rainbow powers of a Hamilton cycle in G n,p*
- **Author(s)**: Tolson Bell, Alan Frieze
- **Copyright**: Copyright © 2023 Tolson Bell, Alan Frieze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08534v2 (`arXiv:2210.08534v2`); DOI: https://doi.org/10.1002/jgt.23054; *Journal of Graph Theory*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Every declaration in this directory and in the companion general graph-counting module `PaperLib/Combinatorics/SimpleGraph/SubgraphCountingExt.lean` is proved without `sorry` and depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

### Mathematical Scope & Proof Architecture

1. **Main Rainbow Threshold Theorem (Theorem 3)**:
   `Papers.arxiv_2210_08534.theorem_power` (`StageThreeMain.lean`) formalizes Theorem 3 of `arXiv:2210.08534v2` universe-polymorphically over any finite ground type `X : Type u`: for any $\varepsilon, \varepsilon_1, \alpha > 0$ and $K_0 \in \mathbb{R}$, there exist $C > 0$, $r_0 \in \mathbb{N}$, and $\kappa_0 \ge 1$ such that every $r$-uniform, $\kappa$-spread (`Finset.IsRSpread κ`), edge-transitive (`IsEdgeTransitive`) hypergraph $\mathcal{H}$ on $X$ satisfying the small-overlap condition `ConditionP1 ℋ r κ α K₀` ($f_{t, A} \le (K_0 / \kappa)^t |\mathcal{H}|$ for $1 \le t \le \alpha r$), with $r \ge r_0$, $\kappa \ge \kappa_0$, $q \ge (1 + \varepsilon_1) r$, and $C |X| / \kappa \le m \le |X|$, admits a rainbow hyperedge inside a uniform random $m$-subset under an independent uniform random $q$-coloring (`jointSampleMeasure X q m`) with probability at least $1 - \varepsilon$.
   - `exists_theorem_power_witness` (`StageThreeMain.lean`) instantiates all hypotheses of `theorem_power` jointly on the complete $r$-uniform hypergraph `(Finset.univ : Finset (Fin N)).powersetCard r`.
2. **Stage 1 — Rainbow Concentration & Overlap Filtering (Section 2.1)**:
   `StageOneChebyshev.lean` proves the $\kappa$-spread overlap inequality (`overlapCount_le_two_pow_div_pow_of_isRSpread`), falling-factorial exponential bounds (`descFactorial_div_pow_ge_exp_neg`, `descFactorial_sub_div_pow_le_exp_mul`), second-moment Chebyshev concentration of $|\mathcal{H}^*(c)|$ (`stageOne_chebyshev_concentration`), and Markov filtering to the overlap-controlled rainbow sub-hypergraph $\mathcal{H}^{**}(c)$ (`wellBehavedRainbowEdges`, `coloringMeasure_real_card_wellBehaved_ge`).
3. **Stage 2 — Minimal Remainders & Sample Success (Lemma 4, Section 2.2)**:
   `StageTwoLemma.lean` proves the deterministic double-counting bound (12) (`card_badPairs_le_sum`), the unified geometric overlap bound on $\mathcal{H}^{**}(c)$ (`overlapCount_wellBehaved_le_geometric`), and `lemma_clt2020a` / `lemma_clt2020a_wellBehaved` showing that a uniform random subset $W_0$ has at most $|\mathcal{H}^*(c)| / 2$ (and $|\mathcal{H}^{**}(c)| / 2$) bad pairs $|T^*(A, W_0)| \ge \omega$ with probability at least $1 - c_0^\omega$.
4. **Stage 3 — Remainder Completion & Coupling (Section 2.3)**:
   `StageThreeCoupling.lean`, `StageThreeChebyshev.lean`, and `StageThreeMain.lean` formalize the two-stage $(W_0, W_1) \leftrightarrow X_m$ coupling (`integral_subsetCardMeasure_setBernoulli_le`, using upward-closed monotonicity of `subsetCardMeasure` and binomial variance tail control on `ProbabilityTheory.setBernoulli`) together with the Stage 3 second-moment completion bound (`stageThree_setBernoulli_ge`). In Stage 3, each non-bad edge $A \in \mathcal{H}^{**}(c)$ with $1 \le |T^*(A, W_0)| < \omega$ is weighted by an independent Bernoulli coin of bias $p_1^{\omega - |T^*(A, W_0)|}$ so that every term has uniform expectation $p_1^\omega$ directly on minimal remainders without passing to disjoint remainder sub-collections.
5. **Section 3 — Powers of Hamilton Cycles & Errata (`Proposition 1`, `Proposition 2`)**:
   `CyclePowerProps.lean` formalizes edge-transitivity, uniformity, and exact cardinality $(n - 1)! / 2$ ($n \ge 4k + 2$) of `cyclePowerHypergraph n k`, `proposition_prop1` (`Proposition 1`), the repaired component count `proposition_prop2_repaired` (`Proposition 2` with $\binom{n}{c}$), and the resulting normalized overlap bound `cyclePowerHypergraph_overlap_bound_repaired`. As documented in [Formalization Notes](#formalization-notes) and proved in `Errata.lean`, Proposition 2's stated factor $\binom{2t}{c}$ fails at $n = 25, k = 1, t = 1, c = 1$ (`erratum_prop2_counterexample`), and on `cyclePowerHypergraph n 1` a constant fraction $f_{1, S} \ge \frac{1}{15} |\mathcal{H}|$ of Hamilton cycles share a single edge with $S$ for all $n \ge 25$ (`erratum_cyclePower_t1_overlap_lower_bound`), refuting `ConditionP1` when $15 K_0 < \kappa$ (`erratum_cyclePower_conditionP1_counterexample`).

## Module Map

| File | Description |
| :--- | :--- |
| `Papers/arxiv-2210.08534.lean` | Top-level public umbrella re-exporting all paper modules |
| `Papers/arxiv-2210.08534/Defs.lean` | Core hypergraph, rainbow-coloring, remainder, uniform-measure, and cycle-power definitions |
| `Papers/arxiv-2210.08534/StageOneChebyshev.lean` | Stage 1 expectation, variance, Chebyshev concentration, and `wellBehavedRainbowEdges` |
| `Papers/arxiv-2210.08534/StageTwoLemma.lean` | Stage 2 bad-pair counting (12) and `lemma_clt2020a` (Lemma 4) |
| `Papers/arxiv-2210.08534/StageThreeCoupling.lean` | `subsetCardMeasure` monotonicity, `setBernoulli` supersets, and two-stage coupling |
| `Papers/arxiv-2210.08534/StageThreeChebyshev.lean` | Stage 3 Chebyshev remainder completion (`stageThree_setBernoulli_ge`) |
| `Papers/arxiv-2210.08534/StageThreeMain.lean` | `theorem_power` (Theorem 3) and joint non-vacuity witness `exists_theorem_power_witness` |
| `Papers/arxiv-2210.08534/CyclePowerProps.lean` | `cyclePowerHypergraph` properties, `proposition_prop1`, and `proposition_prop2_repaired` |
| `Papers/arxiv-2210.08534/Errata.lean` | Counterexamples and sharp repairs for Section 3 (`Proposition 2` and `ConditionP1` on $C_n^k$) |
| `README.md#formalization-notes` | Mathematical documentation of Section 3 discrepancies, counterexamples, and repairs |
| `PaperLib/Combinatorics/SimpleGraph/SubgraphCountingExt.lean` | General bounded-degree active-component subgraph counting lemma |

## Formalization Notes

Source paper: Tolson Bell and Alan Frieze, *"Rainbow powers of a Hamilton cycle in $G_{n,p}$"*, `arXiv:2210.08534v2` (published in *Journal of Graph Theory*, 2023, DOI `10.1002/jgt.23054`).

All counterexamples and repaired bounds referenced below are proved under standard Lean axioms in `Papers/arxiv-2210.08534/Errata.lean` and `Papers/arxiv-2210.08534/CyclePowerProps.lean` on the canonical cycle-power hypergraph carrier `Papers.arxiv_2210_08534.cyclePowerHypergraph`.

---

### 1. Section 3, Proposition 2 (line 437 of `main.tex`)

- **Compiled claim (`arXiv:2210.08534v2`, Section 3, Proposition 2, line 437, proof lines 439–442)**: For $S \in \mathcal{H}$ (a copy of $C_n^k$, which has maximum degree $\Delta = 2k$) and $t \le n / (3k)$, the number of $t$-edge subgraphs $T \subseteq S$ with $c$ non-isolated connected components is at most
  $$(4 k e)^t \binom{2t}{c}.$$
- **Mathematical discrepancy**: A $t$-edge subgraph $T \subseteq S$ spans at most $2t$ vertices *once $T$ is chosen*, whereas choosing the $c$ component root vertices in $S$ beforehand ranges over all $n$ vertices of $C_n^k$ rather than a fixed $2t$-vertex set. At $n = 25$, $k = 1$, $t = 1$, $c = 1$ (which satisfies $t = 1 \le 25 / (3 \cdot 1) = 8$), every single-edge subset $T \subseteq E(C_{25})$ has $1$ active connected component, giving $\binom{25}{1} = 25$ such subgraphs, while $(4 \cdot 1 \cdot e)^1 \binom{2 \cdot 1}{1} = 8 e < 24 < 25$.
- **Formalized counterexample**: `Papers.arxiv_2210_08534.erratum_prop2_counterexample` (`Papers/arxiv-2210.08534/Errata.lean`).
- **Sharp repair**: Replacing $\binom{2t}{c}$ by $\binom{n}{c}$ yields the valid upper bound $(4 k e)^t \binom{n}{c}$ for all $k \ge 1$, $n \ge 2 k + 1$, $S \in \mathcal{H}$, and $t, c \in \mathbb{N}$:
  - `Papers.arxiv_2210_08534.proposition_prop2_repaired` (`Papers/arxiv-2210.08534/CyclePowerProps.lean`)
  - `Papers.arxiv_2210_08534.erratum_prop2_sharp_repair` (`Papers/arxiv-2210.08534/Errata.lean`), derived from the general bounded-degree graph lemma `SimpleGraph.card_subgraph_components_le_real` (`PaperLib/Combinatorics/SimpleGraph/SubgraphCounting.lean`).

---

### 2. Section 3, Verification of Condition (4) (`ConditionP1`, lines 443–450 of `main.tex`)

- **Compiled claim (`arXiv:2210.08534v2`, Section 3, lines 443–450)**: Combining Proposition 1 and Proposition 2 in the normalized overlap sum
  $$\frac{f_{t, S}}{|\mathcal{H}|} \le \frac{2}{(n - 1)!} \sum_{c = 1}^{t} (2k)^{2t} \left(n - \left\lceil \frac{t + (2k - 1)c}{k} \right\rceil + c - 1\right)! (4 k e)^t \binom{\cdot}{c}$$
  establishes Condition (4) ($f_{t, S} \le (K_0 / \kappa)^t |\mathcal{H}|$ for $1 \le t \le \alpha r$, formalized as `ConditionP1`, with $\kappa = \Omega(n^{1/k})$ and constant $K_0$) for the cycle-power hypergraph $\mathcal{H} = \{E(C_n^k)\}$, thereby applying Theorem 3 to all $k$-th powers of Hamilton cycles (generalizing Kahn–Narayanan–Park for $k = 2$; cf. lines 287, 422, and 450 of `main.tex`).
- **Mathematical discrepancy**: When the factor $\binom{2t}{c}$ in Proposition 2 is corrected to $\binom{n}{c}$, the $c$-th summand has order $n^c \cdot n^{c - \lceil (t + (2k - 1)c)/k \rceil} = n^{2c - \lceil 2c + (t - c)/k \rceil}$, which at $c = t$ equals $n^0 = 1$ rather than decaying as $O(n^{-t/k})$. This reflects a genuine property of $\mathcal{H}$ rather than an artifact of Proposition 2:
  1. For every $k \ge 1$, $n \ge 2 k + 1$, and $S \in \mathcal{H}$, double counting edges gives the exact first-moment identity
     $$\sum_{t = 1}^{k n} t \, f_{t, S} = \frac{2 k^2 n}{n - 1} |\mathcal{H}| \asymp 2 k^2 |\mathcal{H}|.$$
  2. For $k = 1$ (Hamilton cycles $C_n$, where $r = n$ and $\kappa = \Theta(n)$) and every $n \ge 25$, a 2-opt arc-reversal switching and second-moment calculation shows that at least $1 / 15$ of all Hamilton cycles share **exactly one edge** with $S$:
     $$f_{1, S} \ge \frac{1}{15} |\mathcal{H}|.$$
     Consequently, Condition (4) ($f_{1, S} \le (K_0 / \kappa) |\mathcal{H}|$) fails for all $n \ge 25$ whenever $\kappa > 15 K_0$ (in particular, for $\kappa = \Theta(n)$ and any constant $K_0$ as $n \to \infty$). Note that Theorem 3 itself holds without modification under its stated hypothesis `ConditionP1`.
- **Formalized counterexamples and repaired overlap bound**:
  - `Papers.arxiv_2210_08534.erratum_cyclePower_total_overlap_eq` (`Papers/arxiv-2210.08534/Errata.lean`): exact first-moment overlap identity $\sum_{t=1}^{kn} t \, f_{t,S} = \frac{2 k^2 n}{n - 1} |\mathcal{H}|$.
  - `Papers.arxiv_2210_08534.erratum_cyclePower_t1_overlap_lower_bound` (`Papers/arxiv-2210.08534/Errata.lean`): $f_{1, S} \ge \frac{1}{15} |\mathcal{H}|$ for $k = 1$ and all $n \ge 25$.
  - `Papers.arxiv_2210_08534.erratum_cyclePower_conditionP1_counterexample` (`Papers/arxiv-2210.08534/Errata.lean`): refutation of `ConditionP1 (cyclePowerHypergraph n 1) n κ (1 / 3) K₀` for all $n \ge 25$, $\kappa > 0$, and $15 K_0 < \kappa$.
  - `Papers.arxiv_2210_08534.cyclePowerHypergraph_overlap_bound_repaired` (`Papers/arxiv-2210.08534/CyclePowerProps.lean`): the exact component-stratified overlap inequality on `cyclePowerHypergraph n k` with $\binom{n}{c}$.
