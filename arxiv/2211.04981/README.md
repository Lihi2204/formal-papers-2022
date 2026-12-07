# Sampling an Edge in Sublinear Time Exactly and Optimally

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Talya Eden, Shyam Narayanan, and Jakub Tětek, *"Sampling an Edge in Sublinear Time Exactly and Optimally"* (`arXiv:2211.04981v2`).

All results — including a full self-contained proof of the Nacu–Peres (2005) real-analytic Bernoulli factory theorem (Theorem 3.1), the `1 / (2p)` simulator on `[2/3, 1]` (Corollary 3.1), the $\Theta(1)$-approximate sampler (Algorithm 1 and Lemma 3.1), and the exact uniform edge sampler with matching $\Theta(n / \sqrt{m})$ expected query complexity (Algorithm 2 and Theorem 3.2, generalized to any upper bound $\tilde{m} \ge m$ with complexity $\Theta(n \sqrt{\tilde{m}} / m)$) — are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Sampling an Edge in Sublinear Time Exactly and Optimally*
- **Author(s)**: Talya Eden, Shyam Narayanan, Jakub Tětek
- **Copyright**: Copyright © 2022 Talya Eden, Shyam Narayanan, Jakub Tětek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.04981 (`arXiv:2211.04981v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2211_04981` and are exported via `Papers/arxiv_2211_04981.lean`. Theorem, corollary, and lemma numbers below follow the compiled conference-mode counters in `main.tex` (Theorem 3.1, Corollary 3.1, Lemma 3.1, Theorem 3.2; corresponding to Theorem 1, Corollary 2, Lemma 3, Theorem 4 under sequential numbering).

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| **Theorem 3.1** (`main.tex:680–682`) | `AnalyticFactory.coin_simulator` | Real-analytic Bernoulli factory (Nacu–Peres 2005) with exponential trial-count tail and $O(1)$ expected trials (see Formalization Notes below on constant dependence). |
| **Theorem 3.1** constant-dependence witness (`main.tex:682`) | `AnalyticFactory.coin_simulator_constants_depend_on_f` | Proves that $(C, \rho)$ cannot depend solely on the interval $I$; witnessed on $[1/4, 3/4]$ by $f_M(p) = \frac{1}{2} + \frac{2}{5}\sin(M(p - \frac{1}{2}))$. |
| **Corollary 3.1** (`main.tex:685–692`) | `AnalyticFactory.invTwoMulFactory`, `AnalyticFactory.invTwoMulFactory_generates`, `AnalyticFactory.invTwoMulFactory_hasExpTail`, `AnalyticFactory.invTwoMulFactory_expectedTrials_le`, `AnalyticFactory.simulate_inv_two_mul` | Exact simulator from $\mathrm{Bern}(p)$ to $\mathrm{Bern}(1 / (2p))$ for all $p \in [2/3, 1]$ with exponential tail and $O(1)$ expected trials. |
| **Algorithm 1** (`main.tex:699–713`) | `trySampleEdge`, `trySampleEdge_expectedQueries_bounds` | Single-attempt $\Theta(1)$-approximate edge sampler using between $2$ and $5$ expected graph queries. |
| **Lemma 3.1** (`main.tex:715–730`) | `trySampleEdge_light_prob`, `trySampleEdge_heavy_prob`, `trySampleEdge_nonedge_prob` | Exact single-attempt probabilities: $\frac{1}{3 n \theta}$ for light directed edges, $\frac{2}{3} \frac{d_\ell(v)}{d(v)} \frac{1}{n\theta}$ for heavy directed edges, and $0$ for non-edges. |
| **Algorithm 2** (`main.tex:734–749`) | `sampleEdgeOnce`, `sampleEdge`, `sampleUndirectedEdge` | Rejection-sampling repeat loop invoking Algorithm 1 and Corollary 3.1 on random-neighbor lightness trials. |
| **Algorithm 2** literal `Y = 0` witness (`main.tex:743`) | `twoHubGraph`, `sampleEdgeLiteralY0`, `sampleEdge_literal_y0_nonuniform` | Concrete 28-vertex counterexample ($m = 27$, $\theta = 13$) showing that accepting on $Y = 0$ instead of $Y = 1$ breaks exact uniformity. |
| **Theorem 3.2** (`main.tex:755–783`, and upper-bound remark `main.tex:510, 697`) | `sampleEdge_generates_directed`, `sampleUndirectedEdge_generates`, `sampleEdge_expectedQueries_le`, `sampleEdge_expectedQueries_ge`, `main_edge_sampling` | Exact uniformity on directed (`dirEdgeFinset G`) and undirected (`G.edgeFinset`) edges for every $\tilde{m} \ge m$, with matching $\Theta(n \sqrt{\tilde{m}} / m)$ expected query complexity ($\Theta(n / \sqrt{m})$ for $\tilde{m} = m$). |
| Joint non-vacuity witness | `edge_sampling_nonvacuous` | Witnesses that `twoHubGraph` on `Fin 28` jointly satisfies all standing hypotheses with both heavy and light vertices and edges, and achieves exact directed and undirected uniformity. |

## Module Structure

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2211_04981.lean` | Package entrypoint re-exporting all 12 submodules. |
| `Papers/arxiv_2211_04981/CoinAlgorithm.lean` | Discrete-time adaptive coin-flipping algorithms (`CoinAlgorithm`), output PMF, `Generates`, `expectedTrials`, and `HasExpTail`. |
| `Papers/arxiv_2211_04981/CoinCompose.lean` | Sequential composition of coin factories with exact output distribution and exponential tail preservation. |
| `Papers/arxiv_2211_04981/Hypergeom.lean` | Hypergeometric–Bernstein identities and exponential binomial concentration bounds. |
| `Papers/arxiv_2211_04981/BernsteinEnvelope.lean` | Fast Bernstein envelopes and the Nacu–Peres reverse-martingale coin-tossing factory. |
| `Papers/arxiv_2211_04981/DoubleFactory.lean` | Exact Bernoulli factory for $p \mapsto 2p$ on $[0, (1 - \eta)/2]$. |
| `Papers/arxiv_2211_04981/LinearFactory.lean` | Exact linear ($p \mapsto cp$) and affine ($p \mapsto ap + b$) Bernoulli factories with exponential tails. |
| `Papers/arxiv_2211_04981/ComplexCauchy.lean` | Complex-analytic extension on a compact real interval and rectangular Cauchy integral representation. |
| `Papers/arxiv_2211_04981/CauchyFactory.lean` | Exact Bernoulli factory for finite Cauchy-kernel combinations on a closed subinterval of $(0, 1)$. |
| `Papers/arxiv_2211_04981/AnalyticFactory.lean` | Theorem 3.1 (`coin_simulator`), Corollary 3.1 (`invTwoMulFactory`, `simulate_inv_two_mul`), and `coin_simulator_constants_depend_on_f`. |
| `Papers/arxiv_2211_04981/GraphQuery.lean` | Indexed adjacency-list oracle (`IndexedGraph`), adaptive graph query algorithms (`GraphQueryAlg`), and exact Wald's identity for `LoopBody.repeatLoop`. |
| `Papers/arxiv_2211_04981/GraphLightHeavy.lean` | Threshold $\theta = \lceil\sqrt{6\tilde{m}}\rceil$, heavy/light degree bounds ($d_\ell(v)/d(v) \in [2/3, 1]$), and 2-query lifting of coin factories to neighbor-lightness trials. |
| `Papers/arxiv_2211_04981/EdgeSampling.lean` | Algorithm 1, Lemma 3.1, Algorithm 2, Theorem 3.2, `twoHubGraph`, `sampleEdge_literal_y0_nonuniform`, and `edge_sampling_nonvacuous`. |

## Formalization Notes

During formalization of `arXiv:2211.04981v2`, two literal statements in the source manuscript required minor clarifications, each paired with a formal counterexample theorem under standard Lean axioms and a repaired formalization used by all downstream proofs:

1. **Dependence of exponential-tail constants in Theorem 3.1 (`main.tex:680–682`, `arXiv:2211.04981v2`)**: Theorem 3.1 states that the tail bound $\mathbb{P}(T > k) \le C \rho^k$ holds *"for some constants $C \ge 1, 0 < \rho < 1$ that only depend on $I$"* (omitting dependence on the target function $f$). Because any coin algorithm running for at most $k$ steps has output probability $k$-Lipschitz in $p$, constants uniform across all real-analytic $f : I \to (0, 1)$ cannot exist. The theorem `Papers.arxiv_2211_04981.AnalyticFactory.coin_simulator_constants_depend_on_f` formally disproves the $f$-independent quantifier order on $I = [1/4, 3/4]$ using the real-analytic family $f_M(p) = \frac{1}{2} + \frac{2}{5}\sin(M(p - \frac{1}{2}))$. The repaired Theorem 3.1 (`Papers.arxiv_2211_04981.AnalyticFactory.coin_simulator`) allows $C \ge 1$ and $0 < \rho < 1$ to depend on both $f$ and $I$ (while remaining independent of $p \in I$), which is sufficient for Corollary 3.1 and Theorem 3.2.
2. **Acceptance branch in Algorithm 2 (`main.tex:743`, `arXiv:2211.04981v2`)**: Line 743 of Algorithm 2 writes `If Y = 0: Return vw`, whereas the proof at `main.tex:771` multiplies the heavy-edge sampling probability by $\mathbb{P}(Y = 1) = 1 / (2p)$ rather than $\mathbb{P}(Y = 0) = 1 - 1 / (2p)$. The theorem `Papers.arxiv_2211_04981.sampleEdge_literal_y0_nonuniform` formally verifies on the concrete 28-vertex graph `Papers.arxiv_2211_04981.twoHubGraph` ($m = 27$, $\theta = 13$, two adjacent hubs of degree $14$ each with $13$ leaf neighbors) that the literal `Y = 0` branch (`Papers.arxiv_2211_04981.sampleEdgeLiteralY0`) returns the heavy edge `(0, 1)` strictly less often than the light edge `(2, 0)` (ratio $6 / 7 \ne 1$). The repaired Algorithm 2 (`Papers.arxiv_2211_04981.sampleEdgeOnce`, `sampleEdge`, `sampleUndirectedEdge`) accepts on `Y = true` (`Y = 1`), yielding exact directed and undirected uniformity in Theorem 3.2.

## Modeling & Conventions

- **Real analyticity**: Theorem 3.1 uses Mathlib's canonical `AnalyticOnNhd ℝ f (Set.Icc u v)` (locally given by a convergent power series on a neighborhood of every point of `[u, v]`), matching Nacu–Peres (2005).
- **Corollary 3.1 proof interval**: In `main.tex:691`, the informal proof of Corollary 3.1 evaluates $1 / (4x)$ on $[1/2, 2/3]$; since $p \in [2/3, 1]$ implies $p / 2 \in [1/3, 1/2]$, our formal proof applies Theorem 3.1 to $x \mapsto (4x)^{-1}$ on $[1/3, 1/2]$ (where $(4x)^{-1} \in [1/2, 3/4] \subset (0, 1)$), proving Corollary 3.1 exactly as stated.
- **Indexing and threshold**: Vertex indices live in `Fin n`, neighbor indices for `u` live in `Fin (G.degree u)` (0-indexed), and Algorithm 1 checks `G.degree u ≤ θ ∧ j.1 < G.degree u` (resolving the unbound-variable/index typo `d(v) > θ or d(v) ≤ j` in `main.tex:702` in agreement with `main.tex:721–723`). Algorithm 2 uses the degree threshold $\theta = \lceil\sqrt{6\tilde{m}}\rceil$ consistently across Algorithm 1 and the neighbor-lightness indicator (matching `main.tex:765`).
- **Directed and undirected edges**: `sampleEdge` outputs a directed edge `(u, v) ∈ dirEdgeFinset G` (cardinality $2m$), and `sampleUndirectedEdge` projects via `(u, v) ↦ s(u, v)` to an undirected edge in `G.edgeFinset` (cardinality $m$). Both exact uniformities are proved.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.edgeFinset`, `SimpleGraph.neighborFinset`, `SimpleGraph.degree`, `SimpleGraph.sum_degrees_eq_twice_card_edges`, `Sym2`, `PMF`, `AnalyticOnNhd`, `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.
- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFinset` (`Cslib.Probability.PMF`).
- **`CslibFrontier`**: `Cslib.Probability.PMF.coin` (`CslibFrontier.Probability.PMF.Coin`), `Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const` (`CslibFrontier.Probability.PMF.UniformSubset`), `Cslib.Probability.tsum_option_eq` (`CslibFrontier.Probability.Option`), `ENNReal.tsum_iSup_of_monotone` (`CslibFrontier.Foundations.Analysis.ENNRealTsum`), `Cslib.choose_mul_pow_le_mode` and `Cslib.sum_filter_le_abs_sub_choose_mul_pow_le` (`CslibFrontier.Foundations.Combinatorics.BinomialTail`), and `CslibFrontier.Probability.PMF.Bind`.
