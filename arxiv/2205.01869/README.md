# Formalization of *The College Application Problem* (`arXiv:2205.01869`)

Lean 4 formalization of Max Kapur and Sung-Pil Hong, *The College Application Problem* (`arXiv:2205.01869`, submitted 2022-05-03; English `\entrue` branch of `paper.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero extra axioms.

## Source & Attribution

- **Title**: *The College Application Problem*
- **Author(s)**: Max Kapur, Sung-Pil Hong
- **Copyright**: Copyright © 2022 Max Kapur, Sung-Pil Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01869 (`arXiv:2205.01869`, submitted 2022-05-03; arXiv math.OC (2022))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All mathematical definitions, propositions, lemmas, theorems, algorithms, complexity bounds, concrete examples, and model extensions in the compiled English branch of `paper.tex` (Sections 1–4, the Section 5.1 binary integer-scaling note, Sections 6.1–6.2, and Appendix A.1) are formalized inside `namespace Papers.arxiv_2205_01869` and re-exported by `Papers/arxiv_2205_01869.lean` under standard Lean axioms.

The empirical Julia runtime and accuracy benchmarks in Sections 5.2–5.3 (Tables 2–3 and Figures 2–3) are experimental measurements rather than mathematical theorems and are out of scope. Seven statement and calculation discrepancies identified in the source text are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

Supporting reusable polynomial-time binary natural-number arithmetic and unconditional $\mathrm{NP}$-completeness of 0-1 Binary Knapsack are provided in the library modules `PaperLib.Computability.Complexity.BinaryNat` and `PaperLib.Computability.Complexity.Knapsack` (all proved under standard Lean axioms).

## Section-to-Module Mapping

| Paper section / items | Lean module(s) | Key formalized results |
| :--- | :--- | :--- |
| Umbrella export | `Papers/arxiv_2205_01869.lean` | Re-exports all 15 modules in `Papers.arxiv_2205_01869` |
| Sections 1, 2.1–2.3, 6.1 | `Papers/arxiv_2205_01869/PortfolioValuation.lean` | Product Bernoulli random-utility model (`portfolioValRV`), closed-form valuation (`portfolioVal`, `portfolioValClosed`), shift lemma, variable elimination (`elimUtility`), monotonicity, submodularity (`TauCeti.IsSubmodular`), optimal portfolio existence, and risk-aversion variance identities + order-inversion counterexamples |
| Section 3.1 | `Papers/arxiv_2205_01869/HomogeneousCosts.lean` | Alma's cardinality-constrained problem, naïve top-$h$ algorithm, $(1/h)$-approximation (`almaNaive_approx_ratio`, `almaNaive_approx_ratio_rv`), concrete 3-school example, tight family, Eq. (11) discrepancy witness, and asymptotic limit $v(\mathcal{T}_h)/v(\mathcal{X}_h) \to 1/h$ |
| Sections 3.2–3.5 & Appendix A.1 (, Algorithm 1 , , , , ) | `Papers/arxiv_2205_01869/AlmaGreedy.lean` | Exchange lemma, nestedness of optimal portfolios (`exists_nested_optimal_card_portfolios`), $O(hm)$ exact variable-elimination greedy algorithm (`almaGreedyPortfolio_isCardOptimal`, `almaGreedyOps_bound`), discrete concavity in $h$ (both submodular and Appendix A.1 elementary proofs), and the 8-school Planets benchmark |
| Section 4.1 (, NP-completeness) | `Papers/arxiv_2205_01869/EllisEncoding.lean`, `EllisDecision.lean`, `RankSort.lean`, `NPCompleteness.lean` | Section 4.1 non-nestedness market, rational decision carrier and prefix-free binary encoding (`encodeEllis`), unconditional `InNP` membership, deterministic polynomial-time rank sorting (`rankSortItems`), singleton counterexample to the printed $V = U - 1$ reduction, repaired Karp reduction (`knapsackToEllis`) from `Computability.posKnapsackLanguage`, and unconditional `IsNPComplete` and $\mathrm{P} = \mathrm{NP}$ collapse theorems |
| Section 4.1 heuristics | `Papers/arxiv_2205_01869/EllisHeuristics.lean` | Marginal-ratio greedy $0$-opt inapproximability (`ellisMarginalGreedy_zero_opt`, `greedyZeroEllis_example`) and linear knapsack surrogate $(1/(m-1))$-approximation with tight family (`knapsackSurrogate_approx_ratio`, `knapsackHeuristicEllis_tight`) |
| Section 4.2 (, , , , Algorithm 2 ) | `Papers/arxiv_2205_01869/LPRelaxation.lean`, `BranchAndBound.lean` | Binary NLP equivalence, continuous knapsack LP relaxation and Dantzig greedy optimality, order-independent iterated elimination (`elimUtility_comm`, `elimSetUtility`), branch-and-bound nodes/bounds, Algorithm 2 termination, no-revisit, and exact optimality (`ellisBnB_isOptimalPortfolio`, `ellisBnB_isOptimalPortfolioRV`), plus Section 4.2 example repair |
| Section 4.3 (Eq. (22), Algorithm 3 ) | `Papers/arxiv_2205_01869/CostsDP.lean` | Bellman equation for integral application costs, bottom-up lookup table and backtracking (`ellisCostsDP`), exact optimality (`ellisCostsDP_isOptimalPortfolio`, `ellisCostsDP_isOptimalPortfolioRV`), and $O(Hm + m \log m)$ operation bound (`ellisCostsDPOps_bound`) |
| Sections 4.4 & 5.1 (Eq. (25)–(26), Algorithm 4 ) | `Papers/arxiv_2205_01869/FPTASGrid.lean`, `FPTAS.lean` | Decimal ($10^{-P}$) and binary ($2^{-P_2}$) fixed-point downward rounding, complementary cost-minimization DP `G[j, v]`, bottom-up table and backtracking (`ellisFPTAS`, `ellisFPTASBinary`), $(1 - \varepsilon)$-optimality (`ellisFPTAS_approx`, `ellisFPTAS_approxRV`), $O(m^3 / \varepsilon)$ time/space bounds, and sharpness benchmarks |
| Section 4.5 (Algorithm 5 ) | `Papers/arxiv_2205_01869/SimAnnealAndExtensions.lean` | Ratio-greedy initialization (`0`-opt witness), neighbor-repair feasibility witness and repair, genuine `PMF` Metropolis Markov chain (`simAnnealChainPMF`), $O(Nm)$ loop and $O(m \log m + Nm)$ total runtime bounds |
| Section 6.2 (signaling strategies) | `Papers/arxiv_2205_01869/SignalingStrategies.lean` | Signaling-strategy non-matroid disproof for $m, h \ge 2$ (`not_exists_matroid_signalingCard`), boundary sharpness ($m \le 1 \lor h \le 1$), and matroid-intersection characterization (`isSignalingCardFeasible_iff_inter_matroids`) |

## Formalization Notes

### Source Statement and Calculation Discrepancies (`arXiv:2205.01869`)

All references below are to the compiled English (`\entrue`) branch of `paper.tex` (`arXiv:2205.01869`, submitted 2022-05-03, Max Kapur and Sung-Pil Hong, *The College Application Problem*). Every item is paired with a compiling Lean counterexample on genuine mathematical carriers satisfying all standing assumptions of the paper, together with a verified repaired statement in `namespace Papers.arxiv_2205_01869`.

### 1. Closed-Form Valuation in the Tight Example for the Naïve Algorithm (Section 3.1, Example , lines 589–591)

- **Source statement**: For $m = 2h$, $\varepsilon \in (0, 1)$, $f = (1, \dots, 1, \varepsilon^1, \dots, \varepsilon^h)$, $t = (1, \dots, 1, \varepsilon^{-1}, \dots, \varepsilon^{-h})$, and $\mathcal{X}_h = \{h + 1, \dots, 2h\}$, Eq. (11) writes
  $$v(\mathcal{X}_h) = \sum_{j = h + 1}^m \Bigl( f_j t_j \prod_{j' = j + 1}^m (1 - f_{j'}) \Bigr) = \sum_{j = 1}^h (1 - \varepsilon)^j.$$
- **Discrepancy**: Substituting $f_{h + r} = \varepsilon^r$ and $f_{h + r} t_{h + r} = 1$ gives $\prod_{j' = j + 1}^m (1 - f_{j'}) = \prod_{k' = k + 1}^{h - 1} (1 - \varepsilon^{k' + 1})$ (with $k = j - (h + 1) \in \{0, \dots, h - 1\}$), whose $k = h - 1$ term is the empty product $1$ rather than $1 - \varepsilon$, and whose factors are $1 - \varepsilon^{k' + 1} > 1 - \varepsilon$ for $k' \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2205_01869.tightExample_eq11_counterexample` (`HomogeneousCosts.lean`) verifies that at $\varepsilon = 1/2$, $v(\mathcal{X}_1) = 1 \neq 1/2$ for $h = 1$ and $v(\mathcal{X}_2) = 7/4 \neq 3/4$ for $h = 2$.
- **Repaired statement**: `tightExample_opt_val_eq` proves the exact identity $v(\mathcal{X}_h) = \sum_{k=0}^{h-1} \prod_{k'=k+1}^{h-1} (1 - \varepsilon^{k'+1})$, `tightExample_lower_bound` proves $v(\mathcal{X}_h) \ge \sum_{j=0}^{h-1} (1 - \varepsilon)^j$, and `tightExample_ratio_tendsto` confirms the intended conclusion $v(\mathcal{T}_h) / v(\mathcal{X}_h) \to 1/h$ as $\varepsilon \to 0^+$.

### 2. Karp Reduction Threshold in the NP-Completeness Proof (Section 4.1, lines 1006–1026)

- **Source statement**: Given a positive capacity-bounded knapsack instance with $U_{\max} = \sum_{j \in \mathcal{B}} u_j$, the proof sets $\delta = 1 / (m U_{\max})$, $f_j = \delta$, $t_j = u_j / \delta$, $g_j = w_j$, $H = W$, and $V = U - 1$, asserting $\sum_{j \in \mathcal{X}} u_j > v(\mathcal{X}) \ge \sum_{j \in \mathcal{X}} u_j - 1$ for every nonempty $\mathcal{X}$ and concluding $\sum_{j \in \mathcal{X}} u_j \ge U \iff v(\mathcal{X}) \ge U - 1$.
- **Discrepancy**: For any singleton portfolio $\mathcal{X} = \{k\}$, the product over $j' \in \mathcal{X}$ with $j' > k$ is empty, so $v(\{k\}) = f_k t_k = u_k = \sum_{j \in \{k\}} u_j$ (equality rather than strict inequality). Consequently, a knapsack no-instance admitting a single item with $u_k = U - 1$ and $w_k \le W$ maps to a yes-instance of Ellis's decision problem.
- **Lean counterexample**: `Papers.arxiv_2205_01869.paperKnapsackToEllis_singleton_counterexample` (`NPCompleteness.lean`) verifies that the valid positive, utility-sorted, capacity-bounded knapsack no-instance `items = [(1, 1), (2, 1)]`, $U = 3$, $W = 1$ maps under `paperKnapsackToEllis` to a strict Ellis market in which the singleton $\{1\}$ achieves $v(\{1\}) = 2 \ge 3 - 1 = V$.
- **Repaired statement**: Setting $\delta = 1 / (2 m U_{\max})$ and $V = U - 1/2$ (together with strictly positive rescaled costs $g'_j = (m + 1) w_j + 1$, $H' = (m + 1) W + m$ to satisfy all standing positivity assumptions when $w_j = 0$ is possible) yields $\sum_{j \in \mathcal{X}} u_j - 1/2 \le v(\mathcal{X}) \le \sum_{j \in \mathcal{X}} u_j$ for every $\mathcal{X}$, giving a sound polynomial-time many-one reduction `knapsackToEllis` (`knapsackToEllis_mem_iff`, `knapsackToEllis_mem_strict_iff`) and unconditional $\mathrm{NP}$-completeness (`ellisDecisionLanguage_isNPComplete`, `ellisStrictDecisionLanguage_isNPComplete`).

### 3. Variable Elimination in the Branch-and-Bound Node Example (Section 4.2, Example, lines 1156–1170)

- **Source statement**: For $t = (20, 40, 60, 80, 100)$, $f = (0.5, \dots, 0.5)$, $g = (3, 2, 3, 2, 3)$, $H = 8$, and node $n = (\{2, 5\}, \{1\}, \{3, 4\})$, the example writes that eliminating $c_2$ yields $\{\bar{\bar t}_3, \bar{\bar t}_4, \bar{\bar t}_5\} = \{(1 - f_2) t_3, (1 - f_2) t_4, (1 - f_2) t_5\} = \{30, 40, 50\}$ and $\bar{\bar \gamma} = 20$, and eliminating $c_5$ then yields $\{\bar t_3, \bar t_4\} = \{5, 15\}$ and $\gamma = 35$.
- **Discrepancy**: The two branches of Eq. (8) are inverted in both steps: since $t_3, t_4, t_5 > t_2$, eliminating $c_2$ subtracts $f_2 t_2 = 20$ to give $(\bar{\bar t}_3, \bar{\bar t}_4, \bar{\bar t}_5) = (40, 60, 80)$; then since $\bar{\bar t}_3, \bar{\bar t}_4 < \bar{\bar t}_5$, eliminating $c_5$ multiplies by $1 - f_5 = 0.5$ to give $(\bar t_3, \bar t_4) = (20, 30)$ and $\gamma = 20 + 0.5 \cdot 80 = 60 = v(\{2, 5\})$. (Note that even from the intermediate $(30, 40, 50)$, $20 + 0.5 \cdot 50 = 45 \neq 35$.)
- **Lean counterexample**: `Papers.arxiv_2205_01869.section42Example_erratum_witness` (`BranchAndBound.lean`) verifies $v(\{2, 5\} \cup \{3\}) = 70$, whereas the printed parameters give $35 + 0.5 \cdot 5 = 37.5 \neq 70$.
- **Repaired statement**: `section42Example_subproblem` and `section42Example_children` verify $\gamma = 60$, $\bar t_3 = 20$, $\bar t_4 = 30$, $\bar H = 3$, and confirm that the greedy pivot remains $c_4$ ($15/2 > 10/3$) with children $n_1 = (\{2, 4, 5\}, \{1\}, \{3\})$ and $n_2 = (\{2, 5\}, \{1, 4\}, \{3\})$.

### 4. Neighbor Feasibility Restoration in Simulated Annealing (Section 4.5, Algorithm 5, lines 1581 & 1595–1596)

- **Source statement**: Given a feasible portfolio $\mathcal{X}$, Algorithm 5 copies $\mathcal{X}$ to $\mathcal{X}_n$, adds random schools from $\mathcal{C} \setminus \mathcal{X}$ until $\mathcal{X}_n$ is infeasible, and then removes random schools *in $\mathcal{X}$* from $\mathcal{X}_n$ until feasibility is restored.
- **Discrepancy**: Because multiple schools from $\mathcal{C} \setminus \mathcal{X}$ can be added before $\mathcal{X}_n$ exceeds budget $H$, the added schools alone can have total cost strictly exceeding $H$, so removing every element of $\mathcal{X}$ from $\mathcal{X}_n$ may still leave an infeasible portfolio.
- **Lean counterexample**: `Papers.arxiv_2205_01869.simAnneal_paperRemoval_infeasible_witness` (`SimAnnealAndExtensions.lean`) exhibits the valid market $m = 3$, $g = (1, 3, 4)$, $H = 5$ (satisfying $0 < g_j \le H$ and $\sum g_j = 8 > 5$) with feasible $\mathcal{X} = \{0\}$: adding $1$ and $2$ yields $\mathcal{X}_n = \{0, 1, 2\}$ of cost $8 > 5$, and removing all of $\mathcal{X} = \{0\}$ leaves $\{1, 2\}$ of cost $7 > 5$.
- **Repaired statement**: Allowing feasibility restoration (`restoreFeasible`) to remove schools from $\mathcal{X}_n$ (rather than only from $\mathcal{X}$) guarantees a feasible neighbor for every $H \ge 0$ (`restoreFeasible_isFeasiblePortfolio`, `proposeNeighbor_isFeasiblePortfolio`, `simAnnealChainPMF_support_isFeasiblePortfolio`).

### 5. Runtime Bound for Simulated Annealing (Section 4.5, Proposition, line 1624)

- **Source statement**: The proposition states that the computation time of Algorithm 5 is $O(Nm)$.
- **Discrepancy**: While each of the $N$ annealing iterations requires $O(m)$ operations, line 1592 initializes $\mathcal{X}$ by scanning schools in descending order of $f_j t_j / g_j$, which requires sorting $m$ ratios in $O(m \log m)$ time (even when utilities $t_j$ are pre-sorted). Thus the total runtime is $O(m \log m + Nm)$, which is not $O(Nm)$ when $N = O(1)$ and $m \to \infty$.
- **Lean counterexample**: `Papers.arxiv_2205_01869.simAnnealOps_one_not_linear_witness` (`SimAnnealAndExtensions.lean`) proves that for every constant $C \in \mathbb{N}$ there exists $m > 0$ with $C \cdot (1 \cdot m) < \mathrm{simAnnealOps}(m, 1)$.
- **Repaired statement**: `simAnnealLoopOps_bound` proves the $O(Nm)$ loop bound, `simAnnealOps_bound` proves the total $O(m \log m + Nm)$ bound, and `simAnnealOps_le_of_log_le` recovers $O(Nm)$ whenever $\lfloor \log_2(m + 1) \rfloor + 1 \le N$.

### 6. Risk-Aversion Variance Decomposition as a Portfolio Valuation (Section 6.1, lines 1853–1864)

- **Source statement**: Expanding $v_\beta(\mathcal{X}) = \operatorname{E}[X] - \beta \operatorname{Var}(X)$ for $\beta \ge 0$ yields
  $$v_\beta(\mathcal{X}) = \sum_{j \in \{0\} \cup \mathcal{X}} f_j (t_j - \beta t_j^2) \prod_{i \in \mathcal{X},\, i > j} (1 - f_i) + \beta v(\mathcal{X}; t)^2 = v(\mathcal{X}; \tau) + \beta v(\mathcal{X}; t)^2,$$
  where $\tau_j = t_j - \beta t_j^2$, and the text notes that the first term is itself a portfolio valuation function.
- **Discrepancy**: The algebraic expansion into the first sum (using the $t$-ordered attendance probabilities $p_j(\mathcal{X})$) plus $\beta v(\mathcal{X}; t)^2$ holds unconditionally, but identifying that sum with the portfolio valuation function $v(\mathcal{X}; \tau) = \operatorname{E}[\max\{\tau_0, \max_{j \in \mathcal{X}} \tau_j Z_j\}]$ requires $\tau_j = t_j - \beta t_j^2$ to remain nondecreasing in $j$ and nonnegative. When $\beta > 0$ is large enough that $\tau_j$ reverses order or becomes negative, the fixed-order closed sum strictly disagrees with the re-sorted portfolio valuation and with $\operatorname{E}[\max\{0, \max_{j \in \mathcal{X}} \tau_j Z_j\}]$.
- **Lean counterexamples**: In `PortfolioValuation.lean`, `riskAversion_closed_ne_resorted_witness` ($m = 2$, $t = (1, 2)$, $f = (1/2, 1/2)$, $\beta = 1$, $\mathcal{X} = \{0, 1\}$) separates the fixed-order sum ($-1$) from re-sorted `portfolioVal` ($-1/2$) and `portfolioValRV` ($0$), while `riskAversion_pos_tau_order_counterexample` ($t = (2, 5)$, $f = (1/2, 1/2)$, $\beta = 1/6$, where $\tau = (4/3, 5/6) > 0$ strictly) still separates fixed-order `portfolioValClosed` ($3/4$) from re-sorted `portfolioVal` ($7/8$).
- **Repaired statement**: `portfolioValRV_sub_beta_variance_signed` and `portfolioValRV_sub_beta_variance_closed` prove the unrestricted algebraic identity; `portfolioValRV_sub_beta_variance` and `portfolioValRV_sub_beta_variance_rv` prove the identification with `portfolioVal` and `portfolioValRV` under explicit monotonicity and nonnegativity hypotheses on $\tau$.

### 7. Matroid Structure of Signaling Constraints (Section 6.2, lines 1892–1896)

- **Source statement**: Splitting each school $c_j$ into $c_{j+}$ and $c_{j-}$ with logical constraints $x_{j+} + x_{j-} \le 1$ ($j = 1, \dots, m$) and $\sum_{j=1}^m x_{j+} \le 1$, the text states that under a cardinality constraint $|S| \le h$ adding these constraints yields a matroidal solution set.
- **Discrepancy**: For any $m \ge 2$ and $h \ge 2$, the family of feasible subsets fails the matroid augmentation axiom: $I = \{(0, +)\}$ and $J = \{(0, -), (1, +)\}$ are both feasible with $|I| = 1 < 2 = |J|$, yet adding $(0, -)$ to $I$ violates $x_{0+} + x_{0-} \le 1$ and adding $(1, +)$ to $I$ violates $\sum_j x_{j+} \le 1$.
- **Lean counterexample**: `Papers.arxiv_2205_01869.not_exists_matroid_signalingCard` (`SignalingStrategies.lean`) proves that for all $m \ge 2$ and $h \ge 2$, no `Matroid (Fin m × Bool)` has independent finite subsets equal to `IsSignalingCardFeasible h`.
- **Repaired statement**: `exists_matroid_signalingCard_of_le_one` proves the family is a matroid precisely when $m \le 1$ or $h \le 1$, and `isSignalingCardFeasible_iff_inter_matroids` proves that for all $m, h \in \mathbb{N}$ it equals the common independent sets of two matroids: the rank-$h$ truncated partition matroid `signalingPartitionTruncMatroid m h` and the early-decision constraint matroid `signalingEarlyMatroid m`.

### Minor Typographical Notes

The following harmless typographical items in `paper.tex` do not affect mathematical soundness and are handled transparently in the formalization:

- **FPTAS grid cardinality (Section 4.4, line 1384)**: $|\mathcal{V}|$ is printed as $\bar U \cdot 10^P + 1$; when $\bar U \cdot 10^P \notin \mathbb{N}$, the exact count is $\lfloor \bar U \cdot 10^P \rfloor + 1 \le \bar U \cdot 10^P + 1$ (`fptasGridSize_lt`).
- **Scalar budget typography (Algorithms 4 and 5, lines 1448 & 1590)**: The budget parameter is printed as $H \in (0, \infty)^m$ rather than scalar $H \in (0, \infty)$.
- **Algorithm 2 child-push bound (Section 4.2, line 1204)**: The pseudocode checks $v_{\mathrm{LP}}^*[n] > L$ (parent bound) rather than $v_{\mathrm{LP}}^*[n'] > L$ (child bound). Since $v_{\mathrm{LP}}^*[n'] \le v_{\mathrm{LP}}^*[n]$ (`nodeLPRelaxBound_child_le`), Algorithm 2 remains exact as printed (`ellisBnB_isOptimalPortfolio`).
- **Metropolis prose typography (Section 4.5, line 1581)**: The prose prints $\exp(v(\mathcal{X}_n) - v(\mathcal{X}) / T)$ without parentheses, whereas Algorithm 5 (line 1599) correctly writes $\exp(\Delta / T)$ with $\Delta = v(\mathcal{X}_n) - v(\mathcal{X})$.
