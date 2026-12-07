# Finding a Hidden Edge (`arXiv:2207.02344`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ron Kupfer and Noam Nisan, *"Finding a Hidden Edge"* (`arXiv:2207.02344`). Every compiled definition, proposition, lemma, theorem, and corollary in `main.tex` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Finding a Hidden Edge*
- **Author(s)**: Ron Kupfer, Noam Nisan
- **Copyright**: Copyright © 2022 Ron Kupfer, Noam Nisan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.02344 (`arXiv:2207.02344v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the independent-set (IS) query complexity of finding a single hidden edge in an unknown undirected graph $G = (V, E)$ on $n = |V|$ vertices, where each query $Q(S)$ for $S \subseteq V$ asks whether $S$ contains at least one edge of $G$:

1. **General Graphs (Section 4, Theorem 1):** Deterministic non-adaptive edge finding requires exactly $\binom{n}{2}$ queries (Katona's OR-query lower bound, proved unconditionally via the fooling-set method), while randomized non-adaptive edge finding has query complexity $\tilde{\Theta}(n)$: an upper bound of $c \cdot 500 \cdot n \cdot (\log_2 n)^3$ queries with zero false positives and failure probability $\le n^{-c}$ for all $n \ge 2$ and $c \ge 1 / \ln n$, and a matching lower bound of $\Omega(n / \log_2^2 n)$ queries for every constant error bound $\varepsilon < 1$ (already on Star graphs).
2. **Special Graph Families (Section 5, Theorem 2):** Complete deterministic and randomized non-adaptive query complexity bounds for Overlapping-Product graphs, Stars, Cliques, and Matchings—including an unconditional Shannon-entropy proof of the $\Omega(\log_2^2 n)$ randomized lower bound on Matchings (Kawachi et al., 2012) and a sharpened randomized Matching upper bound reconciling the exponent in `main.tex:649` vs. `main.tex:652` (see [Formalization Notes](#formalization-notes)).
3. **$r$-Round Adaptive Algorithms (Section 6, Theorem 3):** Deterministic $r$-round upper bound $\le 15 r n^{2/r}$, unconditional Gerbner–Vizer (2016) deterministic $r$-round lower bound $r \cdot (\binom{n}{2}^{1/r} - 1)$ (yielding $\frac{1}{4} r n^{2/r}$ for $n \ge 4$ and $1 \le r \le \log_2 n$), and randomized $r$-round upper bound $\le 30000 c r n^{1/r} (\log_2 n)^3$ with failure probability $\le n^{-c}$ for all $r \ge 1$, $n \ge 2$, and $c \ge 1 / \ln n$.
4. **Appendices A & B:** 2-unit-demand OXS valuation maximization via $n \lceil \log_2 n \rceil + 1$ non-adaptive value queries (Appendix A); explicit $\lceil 4 \log_2 n \rceil$-query Singleton recovery and $\lceil 2 \log_2 n \rceil$-query known-center Star recovery (Appendix B.1); linear-query deterministic Clique recovery (Appendix B.3); and $\lceil \log_2 n \rceil$-round binary search using at most $6$ queries per round (Appendix B.4).

## Modules

All declarations live inside `namespace Papers.arxiv_2207_02344` and are exported through the entrypoint [`Papers/arxiv_2207_02344.lean`](Papers/arxiv_2207_02344/).

| Module | Purpose |
| :--- | :--- |
| `Papers/arxiv_2207_02344.lean` | Package entrypoint exporting all 13 submodules. |
| `Papers/arxiv_2207_02344/Defs.lean` | IS query model (`isQuery`, `FindsEdge`, `SingleEdgeMsg`, `SolvesSingleEdge`), non-adaptive and $r$-round adaptive algorithms (`DetNonAdaptiveAlg`, `RandNonAdaptiveAlg`, `DetAdaptiveAlg`, `RandAdaptiveAlg`), `Cslib.RandomizedCost` bridges, graph families (Singleton, Star, Clique, Matching, Overlapping-Product, Partition graph), and Bernoulli subset sampling (`subsetPMF`). |
| `Papers/arxiv_2207_02344/ExplicitSingleton.lean` | Appendix B.1 Lemma 1: explicit $\le \lceil 4 \log_2 n \rceil$-query deterministic non-adaptive Singleton recovery (`lemma_explicit_singleton`, `lemma_explicit_singleton_with_empty`). |
| `Papers/arxiv_2207_02344/Singleton.lean` | Proposition 1 (`prop_single_edge`, edge-separating families via probabilistic method) and Appendix B.1 Lemma 2 (`lemma_known_center_star`, Sperner constant-weight codes), plus subset-lifted verified operators (`singleEdgeAlgOn`, `singleEdgeKnownCenterOn`). |
| `Papers/arxiv_2207_02344/Combinators.lean` | Deterministic $\binom{n}{2}$ upper bound and Katona OR-query lower bound (`lemma_det_general_lower`), deterministic/randomized algorithm combinators (`combineDetAlgs`, `combineRandAlgsFin`, `combineRandAlgs`, `repeatRandAlg`), and zero-query lower-bound helper (`zero_query_rand_max_error_ge`). |
| `Papers/arxiv_2207_02344/GeneralUpper.lean` | Section 4.2 randomized general upper bound (`lemma_rand_general_upper`, $\le c \cdot 500 \cdot n (\log_2 n)^3$, error $\le n^{-c}$) and small-$c$ counterexample (`counterexample_rand_general_small_c`). |
| `Papers/arxiv_2207_02344/GeneralGraphs.lean` | Section 4.3 Yao-minimax $\Omega(n / \log_2^2 n)$ lower bound on Stars and general graphs (`lemma_rand_general_lower`, `lemma_rand_general_lower_univ`) and **Theorem 1** (`theorem_general`). |
| `Papers/arxiv_2207_02344/MatchingLowerBound.lean` | Unconditional Shannon-entropy proof of the $\Omega(\log_2^2 n)$ randomized Matching lower bound (`sum_or_entropy_le_36`, `lemma_rand_matching_lower`, Kawachi et al., 2012). |
| `Papers/arxiv_2207_02344/SpecialFamiliesDet.lean` | Section 5 deterministic bounds: Overlapping-Product and Star upper ($n \lceil \log_2 n \rceil$), Star lower ($n - 1$), Clique upper ($\le 40 n$) and lower ($\lfloor n/2 \rfloor$), and Matching upper ($\le 8 n (\log_2 n)^2$) and lower ($\lfloor n/2 \rfloor$). |
| `Papers/arxiv_2207_02344/SpecialFamilies.lean` | Section 5 randomized Clique and Matching upper bounds (`lemma_rand_clique_upper`, `lemma_rand_matching_upper`, `lemma_rand_matching_upper_const`), combined Matching lower bound (`lemma_matching_lower`), counterexamples (`counterexample_rand_clique_small_c`, `counterexample_rand_matching_literal`), and **Theorem 2** (`theorem_special`). |
| `Papers/arxiv_2207_02344/OXS.lean` | Appendix A: 2-unit-demand OXS valuations built on `Cslib.GameTheory.CombinatorialAuction.unitDemandValuation`, 2-capping (`oxsValuation_two_capped`), Overlapping-Product max-pair structure (`prop_oxs_overlapping_product`), and $n \lceil \log_2 n \rceil + 1$ value-query algorithm (`cor_oxs_value_queries`). |
| `Papers/arxiv_2207_02344/RoundsLowerBound.lean` | Appendix B.4 binary search (`lemma_binary_search`), unconditional Gerbner–Vizer (2016) $r$-round adversary (`gerbner_vizer_adversary`, `lemma_det_rounds_lower_exact`, `lemma_det_rounds_lower`), and large-$r$ counterexample (`counterexample_det_rounds_large_r`). |
| `Papers/arxiv_2207_02344/Rounds.lean` | Section 6 $r$-round partition-graph algorithms (`detRoundsAlg`, `lemma_det_rounds_upper`, `randRoundsAlg`, `lemma_rand_rounds_upper`) and **Theorem 3** (`theorem_rounds`). |
| `Papers/arxiv_2207_02344/Witnesses.lean` | Unconditional non-degenerate intended-domain joint-hypothesis witnesses on `Fin 6`, `Fin 8`, and `Fin 16` (`witness_graph_families`, `witness_oxs_nontrivial`, `witness_main_theorems_joint`). |

## Formalized Results

Every declaration below is in `namespace Papers.arxiv_2207_02344`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| **Theorem 1** (`\label{thm:General}`, `main.tex:170-172`) | `theorem_general`, `detGeneralUpperBound`, `lemma_det_general_lower` | Faithful (with sharp $c \ge 1/\ln n$ in upper bound; see Note 2) |
| **Theorem 2** (`\label{thm:special}`, `main.tex:181-191`) | `theorem_special` | Faithful (with sharpened Matching exponent & $c \ge 1/\ln n$; see Notes 1–2) |
| **Theorem 3** (`\label{thm:rounds}`, `main.tex:194-196`) | `theorem_rounds`, `lemma_det_rounds_lower_exact` | Faithful (with sharp $1 \le r \le \log_2 n$ regime & $c \ge 1/\ln n$; see Notes 2–3) |
| **Definition 1** (IS model & graph families, `main.tex:387-413`) | `isQuery`, `FindsEdge`, `DetNonAdaptiveAlg`, `RandNonAdaptiveAlg`, `IsStarGraph`, `IsCliqueGraph`, `IsMatchingGraph`, `IsOverlappingProductGraph` | Faithful |
| **Proposition 1** (`\label{pro:single_edge}`, `main.tex:421-425`) | `prop_single_edge`, `singleEdgeQueryCount_le_19_logb` | Faithful |
| **Definition 2** ($\mathcal{U}_p(U)$, `main.tex:442-446`) | `subsetPMF`, `subsetPMF_include_exclude`, `subsetPMF_include_exclude_no_bad_edges` | Faithful |
| **Lemma** (`\label{thm:LDgeneral}`, `main.tex:451-453`, App. B.2 `797-809`) | `lemma_det_general_lower`, `katona_or_query_lower_bound` | Faithful |
| **Lemma** (`\label{thm:URgeneral}`, `main.tex:469-471`) | `lemma_rand_general_upper`, `counterexample_rand_general_small_c` | Repaired with sharp $c \ge 1/\ln n$ (see Note 2) |
| **Lemma** (`\label{thm:LRgeneral}`, `main.tex:502-504`) | `lemma_rand_general_lower`, `lemma_rand_general_lower_univ` | Faithful |
| **Lemma** (`\label{thm:UDstar}`, `main.tex:530-532`) | `lemma_det_overlapping_product_upper`, `lemma_det_star_upper` | Faithful |
| **Lemma** (Deterministic Star lower bound, `main.tex:555-557`) | `lemma_det_star_lower` | Faithful |
| **Lemma** (`\label{thm:UDclique}`, `main.tex:571-573`, App. B.3 `811-849`) | `lemma_det_clique_upper` | Faithful ($\le 40 n$) |
| **Lemma** (Deterministic Clique lower bound, `main.tex:576-578`) | `lemma_det_clique_lower` | Faithful ($\lfloor n/2 \rfloor$) |
| **Lemma** (Randomized Clique upper bound, `main.tex:596-598`) | `lemma_rand_clique_upper`, `counterexample_rand_clique_small_c` | Repaired with sharp $c \ge 1/\ln n$ (see Note 2) |
| **Lemma** (Deterministic Matching upper bound, `main.tex:608-610`) | `lemma_det_matching_upper` | Faithful ($\le 8 n (\log_2 n)^2$) |
| **Lemma** (`\label{lem:Lmatching}`, `main.tex:629-631`) | `lemma_matching_lower`, `lemma_det_matching_lower`, `lemma_rand_matching_lower` | Faithful (unconditional proof of Kawachi et al. $\Omega(\log_2^2 n)$) |
| **Lemma** (Randomized Matching upper bound, `main.tex:651-653` & `660`) | `lemma_rand_matching_upper`, `lemma_rand_matching_upper_const`, `counterexample_rand_matching_literal` | Repaired to $c \cdot 500 \cdot (\log_2 n)^3$ matching `main.tex:649` (see Note 1) |
| **Lemma** (`\label{thm:LDrounds}`, `main.tex:669-671`, Gerbner–Vizer 2016) | `lemma_det_rounds_lower_exact`, `lemma_det_rounds_lower`, `counterexample_det_rounds_large_r` | Faithful (unconditional exact bound & uniform $1 \le r \le \log_2 n$ bound; see Note 3) |
| **Definition** (Partition graph $H$, `main.tex:673-675`) | `partitionGraph`, `isQuery_partitionGraph`, `partitionGraph_nonempty_of_cover` | Faithful |
| **Section 6** Deterministic & Randomized $r$-round upper bounds (`main.tex:679-705`) | `lemma_det_rounds_upper`, `lemma_rand_rounds_upper` | Faithful ($\le 15 r n^{2/r}$ and $\le 30000 c r n^{1/r} (\log_2 n)^3$, error $\le n^{-c}$) |
| **Appendix A** OXS Definition, Proposition & Corollary (`main.tex:742-760`) | `oxsValuation`, `oxsValuation_two_capped`, `prop_oxs_overlapping_product`, `cor_oxs_value_queries` | Faithful ($\le n \lceil \log_2 n \rceil + 1$ value queries) |
| **Appendix B.1** Explicit Singleton Lemma (`main.tex:765-767`, `782`) | `lemma_explicit_singleton`, `lemma_explicit_singleton_with_empty` | Faithful ($\le \lceil 4 \log_2 n \rceil$ and $+1$ queries) |
| **Appendix B.1** Known-Center Star Lemma (`main.tex:786-789`) | `lemma_known_center_star` | Faithful ($\lceil 2 \log_2 n \rceil$ queries) |
| **Appendix B.4** Binary Search Lemma (`main.tex:852-854`) | `lemma_binary_search` | Faithful ($\lceil \log_2 n \rceil$ rounds, $\le 6$ queries/round) |

## Upstream Reuse

The formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier` without duplicating upstream abstractions:

- **`Cslib.RandomizedCost` (`CslibFrontier.Complexity.RandomizedCost`):** `isRandomizedCost` and `adaptiveRandomizedCost` instantiate `Cslib.RandomizedCost`, so `RandFindsEdge` and `RandAdaptiveFindsEdge` are defined via `Cslib.RandomizedCost.Solves` and `errorProb`.
- **`Cslib.Probability.PMF` (`CslibFrontier.Probability.PMF.Event`, `Product`, `Entropy`, `Uniform`):** Used for uniform distributions (`uniformOfFintype`), product distributions (`pi`, `piFin`, `iid`, `bernoulli`), outer-measure event bounds (`toOuterMeasure_toReal_biUnion_finset_le`, `toOuterMeasure_ne_top`, `toOuterMeasure_le_one`), and Shannon entropy / mutual information (`entropy`, `mutualInfo`, `entropy_le_log_card`) in the randomized Matching lower bound.
- **`Cslib.GameTheory.CombinatorialAuction.unitDemandValuation` (`CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.GrossSubstitutes`):** Used directly to define `oxsValuation` as the convolution of $r$ unit-demand valuations in `OXS.lean`.

## Formalization Notes

Three minor statement-level precisions arose when formalizing the preprint `arXiv:2207.02344`. Each is documented below with a compiling counterexample theorem under standard Lean axioms and a sharp repaired theorem.

1. **Exponent in the Randomized Matching Upper Bound (`main.tex:651-653`, `arXiv:2207.02344`):**
   Line `main.tex:649` correctly calculates the total query count of the randomized Matching algorithm as $|\mathcal{F}| \le c \alpha \log^3 n$ (for $\alpha = 500$): $\lfloor \log_2 n \rfloor$ guesses for $d$, $\lceil c \cdot 2e \ln n \rceil$ samples per guess, and $O(\log n)$ queries per $\mathcal{L}(S)$ call. The immediately following lemma statement at `main.tex:651-653` inadvertently writes $c \alpha \log^2 n$ instead of $c \alpha \log^3 n$. Taken literally, the $\log^2 n$ bound cannot hold for all $c > 0$: setting $c = 1 / \ln n$ would yield $O(\log n)$ queries with constant failure probability $e^{-1}$, contradicting the $\Omega(\log_2^2 n)$ lower bound of Lemma `\label{lem:Lmatching}` (`main.tex:629-631`).
   - *Counterexample:* `Papers.arxiv_2207_02344.counterexample_rand_matching_literal` (in `SpecialFamilies.lean`) proves that for every $\alpha > 0$ there exist $n \ge 2$ and $c > 0$ such that no randomized algorithm on `Fin n` making $\le c \alpha (\log_2 n)^2$ queries finds an edge in every Matching graph with error $\le n^{-c}$.
   - *Repair:* `Papers.arxiv_2207_02344.lemma_rand_matching_upper` proves the exact $c \cdot 500 \cdot (\log_2 n)^3$ bound (matching `main.tex:649`) for all $n \ge 2$ and $c \ge 1 / \ln n$. Specializing to $c = 1 / \ln n$ gives `Papers.arxiv_2207_02344.lemma_rand_matching_upper_const`: $\le 722 (\log_2 n)^2$ queries with constant error $\le e^{-1}$, recovering the exact remark at `main.tex:660`.

2. **Lower Threshold $c \ge 1 / \ln n$ on the Error Parameter (`main.tex:469-471`, `596-598`, `651-653`, `arXiv:2207.02344`):**
   In the three randomized upper-bound lemmas (`main.tex:469-471`, `596-598`, and `651-653`), the query budgets are stated without ceiling brackets as $c \alpha n \log^3 n$ or $c \alpha \log^3 n$ "for every $c > 0$". When $c > 0$ is arbitrarily small (so that the upper bound falls below $1$, forcing $0$ queries), any algorithm makes $0$ queries and therefore suffers worst-case error at least $1 / (1 + 1/\binom{n}{2})$ on general graphs (and at least $1/2$ on cliques/matchings), which exceeds $n^{-c}$ for sufficiently large $n$ (indeed, the proofs use $\lceil c \cdot K \ln n \rceil$ repetitions, which is absorbed into $O(c \ln n)$ precisely once $c \ln n \ge 1$).
   - *Counterexamples:* `Papers.arxiv_2207_02344.counterexample_rand_general_small_c` (`GeneralUpper.lean`, on `Fin (2^23)`) and `Papers.arxiv_2207_02344.counterexample_rand_clique_small_c` (`SpecialFamilies.lean`, on `Fin (2^14)`) refute the literal unguarded $\forall c > 0$ formulation.
   - *Repairs:* `Papers.arxiv_2207_02344.lemma_rand_general_upper`, `Papers.arxiv_2207_02344.lemma_rand_clique_upper`, and `Papers.arxiv_2207_02344.lemma_rand_matching_upper` establish the exact stated constants ($\alpha = 500$) under the sharp threshold $c \ge 1 / \ln n$ (equivalently $n^{-c} \le e^{-1}$).

3. **Range of $r$ in the $r$-Round Deterministic Lower Bound (`main.tex:194-196`, `669-671`, `arXiv:2207.02344`):**
   Lemma `\label{thm:LDrounds}` (`main.tex:669-671`, citing Gerbner–Vizer 2016) states a lower bound of $\Omega(r \cdot n^{2/r})$ queries for $r$-round deterministic adaptive algorithms. This holds asymptotically for every fixed $r \ge 1$ as $n \to \infty$, and uniformly across the entire regime $1 \le r \le \log_2 n$. However, it cannot hold uniformly for $r \gg \log_2 n$: padding the $\lceil \log_2 n \rceil$-round binary search algorithm of Appendix B.4 (`main.tex:852-854`) with empty rounds gives an $r$-round algorithm using at most $6 \lceil \log_2 n \rceil$ queries, which is strictly smaller than $c \cdot r \cdot n^{2/r}$ once $r > 6 \lceil \log_2 n \rceil / c$.
   - *Counterexample:* `Papers.arxiv_2207_02344.counterexample_det_rounds_large_r` (`RoundsLowerBound.lean`) proves that for every $c > 0$ and $n \ge 2$, there exist $r \ge 1$ and an $r$-round deterministic algorithm on `Fin n` making strictly fewer than $c \cdot r \cdot n^{2/r}$ queries.
   - *Repairs:* `Papers.arxiv_2207_02344.lemma_det_rounds_lower_exact` proves the exact unconditional Gerbner–Vizer lower bound $r \cdot (\binom{n}{2}^{1/r} - 1)$ for all $r \ge 1$ and all finite vertex sets $V$, and `Papers.arxiv_2207_02344.lemma_det_rounds_lower` deduces the uniform bound $\frac{1}{4} r \cdot n^{2/r}$ for all $n \ge 4$ and $1 \le r \le \log_2 n$.
