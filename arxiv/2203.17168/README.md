# Lower bounds for uniform read-once threshold formulae in the randomized decision tree model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nikos Leonardos, *"Lower bounds for uniform read-once
threshold formulae in the randomized decision tree model"* (`arXiv:2203.17168`), built on
the canonical `Cslib.DecisionTree`, `Cslib.RandomizedDecisionTree`,
`Cslib.QueryComplexity.zeroErrorComplexity`, `Cslib.threshold`, and `Cslib.BitString.weightLayer`
carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lower bounds for uniform read-once threshold formulae in the randomized decision tree model*
- **Author(s)**: Nikos Leonardos
- **Copyright**: Copyright © 2022 Nikos Leonardos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.17168 (`arXiv:2203.17168`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2203_17168.lean`](Papers/arxiv_2203_17168/): public umbrella re-exporting all modules.
- [`Papers/arxiv_2203_17168/Defs.lean`](Papers/arxiv_2203_17168/Defs.lean): generalized and local cost functions, Fact 1 (`obs`), read-once threshold trees `F^d_{k,n}` and alternating `n`-ary AND-OR trees `F^d_{∧,n}` / `F^d_{∨,n}`, recursive top-down reluctant distributions, and Definition 1 (`problem`: `P_η(k, n)` and `P(k, n)`).
- [`Papers/arxiv_2203_17168/LayerBellman.lean`](Papers/arxiv_2203_17168/LayerBellman.lean): exact dynamic-programming characterization of `P_η(k, n)` and `P(k, n)`, continuity and strict antitone monotonicity in `η`, and Proposition `prop:condition`.
- [`Papers/arxiv_2203_17168/LayerMonotonicity.lean`](Papers/arxiv_2203_17168/LayerMonotonicity.lean): Theorem `thm:monotone`, sharp repaired Corollary `cor:monotone` (plus its `(1, 3, 1/4)` counterexample), Lemma `lemma:leaf`, Theorem `thm:monotone2`, and Corollary `cor:monotone2`.
- [`Papers/arxiv_2203_17168/LayerBounds.lean`](Papers/arxiv_2203_17168/LayerBounds.lean): Lemma `lemma:p1n`, Lemma `lemma:bound` (plus the `(8, 10)` equality witness), and the quantitative lower bound `(n - k) / (2 k) ≤ P(k, n)` with strictness for `1 < k < n - 1`.
- [`Papers/arxiv_2203_17168/Directional.lean`](Papers/arxiv_2203_17168/Directional.lean): randomized directional algorithm and exact worst-case expected-cost upper bounds for `F^d_{k,n}`, `F^d_{∧,n}`, and `F^d_{∨,n}`.
- [`Papers/arxiv_2203_17168/Shrinking.lean`](Papers/arxiv_2203_17168/Shrinking.lean): single-gate tree shrinking, Fact 2 (`obs.randq`), Proposition 1 (`prop:costdiff`), and Proposition (`arxiv.tex:578`).
- [`Papers/arxiv_2203_17168/ShrinkingIter.lean`](Papers/arxiv_2203_17168/ShrinkingIter.lean): flat-uniform reluctant-distribution counterexample at `n = 2, k = 2, d = 1`, whole-level tree shrinking, and iterated generalized-cost lower bounds.
- [`Papers/arxiv_2203_17168/MainResults.lean`](Papers/arxiv_2203_17168/MainResults.lean): Theorems 1, 2, and 3 (`thm:andor`, `thm:directional`, and repaired `thm:main`), the literal `- n` counterexample at `(2, 3)`, and joint non-vacuity witnesses.

## Main Results Mapped to Source

| Source item (`arxiv.tex`) | Lean declaration(s) in `Papers.arxiv_2203_17168` |
| :--- | :--- |
| Theorem 1 (`thm:andor`, L226–236) | `thm_andor_exact`, `thm_andor_bounds`, `thm_andor` |
| Theorem 2 (`thm:directional`, L237–246) | `thm_directional_bounds`, `thm_directional` |
| Theorem 3 (`thm:main`, L247–254, L1061–1081) | `thm_main_bounds`, `thm_main`, `thm_main_literal_counterexample` |
| Fact 1 (`obs`, L415–424) | `detGenCost_linear`, `detGenCost_mono`, `expGenCost_linear`, `expGenCost_mono` |
| Fact 2 (`obs.randq`, L476–479) | `shrinkRandTree_computes` |
| Proposition 1 (`prop:costdiff`, L507–518) | `expGenCost_shrinkRandTree`, `flatReluctantDist_shrinking_counterexample` |
| Definition 1 (`problem`, L540–554) | `minLayerCost`, `layerThreshold`, `layerThresholdExt` |
| Proposition (L578–587) | `expGenCost_shrink_le`, `gammaIter_le_zeroErrorComplexity_uniformTree`, `andOrPair_le_zeroErrorComplexity_andOrTree` |
| Proposition (`prop:condition`, L618–625) | `prop_condition` |
| Theorem (`thm:monotone`, L627–638) | `minLayerCost_lt_succ` |
| Corollary (`cor:monotone`, L640–657) | `cor_monotone`, `cor_monotone_counterexample` |
| Lemma (`lemma:leaf`, L659–668) | `lemma_leaf_queries`, `lemma_leaf` |
| Theorem (`thm:monotone2`, L670–700) | `layerThresholdExt_lt_pred`, `layerThreshold_lt_pred` |
| Corollary (`cor:monotone2`, L702–710) | `cor_monotone2`, `cor_monotone2_queries` |
| Lemma (`lemma:bound`, L714–742) | `layerThreshold_step_le`, `layerThreshold_succ_eq`, `layerThreshold_step_eq_of_succ`, `lemma_bound_strictness_counterexample` |
| Lemma (`lemma:p1n`, L746–760) | `layerThreshold_one` |
| Theorem & strictness remark (L762–778) | `layerThreshold_ge_half_ratio`, `layerThreshold_gt_half_ratio` |

## Upstream Reuse

The formalization directly reuses the following canonical upstream declarations from `Cslib` / `CslibFrontier` and `Mathlib`:

- `Cslib.DecisionTree`, `Cslib.DecisionTree.eval`, `Cslib.DecisionTree.queries`, `Cslib.DecisionTree.cost`, `Cslib.DecisionTree.bind`, `Cslib.DecisionTree.mapQueries`
- `Cslib.RandomizedDecisionTree`, `Cslib.RandomizedDecisionTree.Computes`, `Cslib.RandomizedDecisionTree.expectedCost`, `Cslib.RandomizedDecisionTree.uniformMixture`
- `Cslib.QueryComplexity.zeroErrorComplexity`
- `Cslib.threshold`, `Cslib.BitString.weight`, `Cslib.BitString.weightLayer`
- `Convexity.StdSimplex` and `Asymptotics.IsBigO` / `Asymptotics.IsTheta`

## Formalization Notes

During formalization of `arXiv:2203.17168`, four localized discrepancies were observed between the compiled text of `arxiv.tex` and the sharp mathematical statements required by the proofs. Each is paired with a compiling counterexample theorem under standard Lean axioms and a sharp repair that preserves every downstream result:

1. **Sign in the radicand of Theorem 3 (`thm:main`, `arxiv.tex:252, 1073`)**: For the transfer matrix $\Gamma_{k,n}$ with trace $T = n + 1$ and determinant $D = k(n - k + 1) - (k - 1)(n - k)/4$, we have $4D = 3k(n - k + 1) + n$, so $\sqrt{T^2/4 - D} = \frac{n+1}{2}\sqrt{1 - (3k(n - k + 1) + n)/(n + 1)^2}$. The compiled lines `arxiv.tex:252` and `1073` print `- n` in place of `+ n`. At $k = 2, n = 3$ (ternary majority $F^d_{2,3}$), the literal `- n` base evaluates to $2 + \sqrt{7}/2 > 3$, whereas the directional algorithm achieves $R_0(F^d_{2,3}) \le (8/3)^d$; this is proved in `Papers.arxiv_2203_17168.thm_main_literal_counterexample`. The repaired statement with `+ n` (`mainLowerBase`) is proved in `Papers.arxiv_2203_17168.thm_main_bounds` and `Papers.arxiv_2203_17168.thm_main`.

2. **Top-down vs. flat-uniform reluctant distribution (`arxiv.tex:349-350, 507-518, 578-587`)**: Section 2.2 describes the reluctant distribution as uniform over all reluctant inputs (`flatReluctantDist`), whereas the proof of Proposition 1 (`prop:costdiff`, `arxiv.tex:511`) requires that expanding a gate output bit $b \in \{0, 1\}$ selects uniformly from the corresponding weight layer $\binom{[n]}{k}$ or $\binom{[n]}{k - 1}$ independently of the ratio $\binom{n}{k} / \binom{n}{k - 1}$. Whenever $\binom{n}{k} \neq \binom{n}{k - 1}$, both `prop:costdiff` and the shrinking inequality at `arxiv.tex:578` fail under the flat uniform distribution: at $n = 2, k = 2, d = 1$ (a single 2-input AND gate with unit cost $c = (1, 1)$ and $c' = (3/2, 2)$), `Papers.arxiv_2203_17168.flatReluctantDist_shrinking_counterexample` proves $\mathrm{cost}_{\mu_{\mathrm{flat}}}(Q; c) = 5/3 < 7/4 = \mathrm{cost}_{\mu'_{\mathrm{flat}}}(Q'; c')$. Formalizing the recursive top-down Saks–Wigderson reluctant distribution (`ThresholdTree.reluctantDist` with any root output law `p : StdSimplex ℝ Bool`, coinciding with flat uniform when $n = 2k - 1$ and $p = (1/2, 1/2)$) restores `expGenCost_shrinkRandTree`, `expGenCost_shrink_le`, and exact optimality `thm_andor_exact` in Theorem 1.

3. **Length-1 root-pruning edge case in Corollary `cor:monotone` (`arxiv.tex:640-657`)**: Removing the parent of a length-1 leaf cylinder ending in `0` produces the empty decision tree, which is excluded from the minimization defining $P_\eta(k, n)$. When $P_\eta(k, n) > 0$, an optimal non-empty tree can therefore have a reachable length-1 leaf cylinder ending in `0`: `Papers.arxiv_2203_17168.cor_monotone_counterexample` proves at $k = 1, n = 3, \eta = 1/4$ that `.node 0 (.leaf false) (.leaf true)` achieves $P_{1/4}(1, 3) = 7/12$ while admitting the reachable leaf cylinder `[(0, false)]`. The sharp repaired result `Papers.arxiv_2203_17168.cor_monotone` holds whenever `2 ≤ z.length ∨ minLayerCost η k n ≤ 0`, covering every downstream application (including $\eta = P(k, n)$).

4. **Strictness condition in Lemma `lemma:bound` (`arxiv.tex:714-717`)**: While the inequality $\frac{k - 1}{k} P(k - 1, n - 1) \le P(k, n)$ holds for all $1 < k < n$ (`layerThreshold_step_le`) and equality holds for $n = k + 1$ (`layerThreshold_succ_eq`, `layerThreshold_step_eq_of_succ`), equality also occurs at $(k, n) = (8, 10)$ where $n = k + 2 \neq k + 1$: `Papers.arxiv_2203_17168.lemma_bound_strictness_counterexample` proves $P(7, 9) = 1/6$ and $P(8, 10) = 7/48 = (7/8) P(7, 9)$. Nevertheless, the downstream strict inequality $(n - k)/(2k) < P(k, n)$ for all $1 < k < n - 1$ (`arxiv.tex:778`) remains unconditionally true and is proved directly via the $k = 2$ base strictness `layerThreshold_two_gt` in `Papers.arxiv_2203_17168.layerThreshold_gt_half_ratio`.
