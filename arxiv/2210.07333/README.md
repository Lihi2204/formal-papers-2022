# Online Algorithms for the Santa Claus Problem (`arXiv:2210.07333`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of MohammadTaghi Hajiaghayi, MohammadReza Khani, Debmalya Panigrahi, and Max Springer, *"Online Algorithms for the Santa Claus Problem"* (`arXiv:2210.07333`).

All definitions, algorithms, lemmas, theorems, and corollaries in the compiled paper (`main.tex`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Online Algorithms for the Santa Claus Problem*
- **Author(s)**: MohammadTaghi Hajiaghayi, MohammadReza Khani, Debmalya Panigrahi, Max Springer
- **Copyright**: Copyright © 2022 MohammadTaghi Hajiaghayi, MohammadReza Khani, Debmalya Panigrahi, Max Springer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.07333 (`arXiv:2210.07333`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2210_07333` and are exported via `Papers/arxiv_2210_07333.lean`:

- **`Papers/arxiv_2210_07333/Defs.lean`**: `SantaClausInstance`, fractional and integral allocations (`IsFracAlloc`, `IsSimplexAlloc`, `intAllocToFrac`), offline optima (`optFrac`, `optInt`, compactness attainment `exists_optFrac_attained`, permutation invariance), causal online models (`OnlineFracAlg`, `OnlineRandFracAlg`, behavioral `OnlineRandIntAlg`), and concavity dominance (`expectedVal_le_expectedAlloc`, `expectedValRandomOrder_le_expectedAlloc`).
- **`Papers/arxiv_2210_07333/SmoothMin.lean`**: Smooth minimum `smoothMin` ($\phi_\varepsilon$), softmax gradient `smoothMinGrad` ($\nabla \phi_\varepsilon$), exact differentiability (`hasDerivAt_smoothMin_update`), Lemma 2.3 (`lem:props`), and Lemma 2.4 (`lem:grad_bound`).
- **`Papers/arxiv_2210_07333/WithoutReplacement.lean`**: Hoeffding (1963) Theorem 4 (`avg_powersetCard_le_avg_pi_of_convexOn`), uniform prefix/suffix permutation-to-subset bridges, Lemma 2.5 (`lem:hoeff`, `withoutReplacement_inner_ge`), and Devanur–Hayes Lemma 3.2 (`lem:dh`, `devanur_hayes_concentration`, `devanur_hayes_concentration_perm`).
- **`Papers/arxiv_2210_07333/RandomOrderAlg.lean`**: Algorithm 1 (`smoothGreedyStep`, `smoothGreedyWithRestart`), Theorem 2.1 (`thm:ROM`), Corollary 2.2 & Theorem 1.4 (`thm:main_ROM`), shared independent-product MGF bound (`expected_min_pi_ge`), Theorem 2.6 (`thm:rounding`, `randomizedRounding`, `thm_rounding_fixed`, `thm_rounding_randomOrder`, `smoothGreedyRounded_competitive`), and Theorem A.1 (`thm:ad-algo`, `uniformRandomAlg`, `uniformRandomAlg_additive_regret`, `thm_adversarial_alg`).
- **`Papers/arxiv_2210_07333/AdversarialLower.lean`**: Private/public hard instance family (`instOfAgentPerm`, `privatePublicInstance`), exact optima (`optInt = optFrac = k`), and Theorem 1.3 (`thm:ad-upper`).
- **`Papers/arxiv_2210_07333/RandomOrderLowerLemmas.lean`**: Chebyshev correlation inequalities on `Finset.powersetCard` (`powersetCard_all_blocks_hit_le`, `powersetCard_no_block_full_le`), hypergeometric marginal formulas, Lemma 3.3 (`lem:public`, `lem_public_items`), Lemma 3.4 (`lem:private`, `lem_private_items`), and sharpness witness `lem_private_counterexample_small_n`.
- **`Papers/arxiv_2210_07333/MultiBlockLower.lean`**: Multi-block hard instance family (`multiBlockInstance`), exact optima (`optInt_multiBlockInstance`, `optFrac_multiBlockInstance`), multi-way swap Yao bound, and the large-gap regime (`γ ∈ (1 / 100, 1)`) of Theorems 3.1 and 1.5 (`thm_lower_large_gamma`).
- **`Papers/arxiv_2210_07333/RandomOrderLower.lean`**: Single-block Yao bound, unified impossibility theorems across fractional and integral online models (`thm_random_order_lower_frac`, `thm_random_order_lower_randFrac`, `thm_random_order_lower_randInt`), Theorem 3.1 (`thm_lower`, `thm_lower_randFrac`), Theorem 1.5 (`thm_main_lower`, `thm_main_lower_frac`), and non-degenerate witnesses (`witness_nondegenerate_instances`).

### Upstream Library Reuse

- `Mathlib`: convex analysis, derivatives / mean-value theorem, compactness, `Finset.powersetCard`, `Equiv.Perm`, `PMF`.
- `TauCeti`: `TauCeti.Analysis.SpecialFunctions.Log.SumExp` (LogSumExp approximation bounds).
- `Cslib` & `CslibFrontier`: `Cslib.Probability.PMF` (`uniformOfFintype`), `CslibFrontier.Probability.Product` (`pi`), `CslibFrontier.Probability.Chernoff` (`mgf_pi_sum_le`), `CslibFrontier.Probability.PMF.{Expect,Map,ToReal,Uniform}`, and `CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds`.

## Correspondence to Paper Statements

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2210_07333.*`) | Module |
| :--- | :--- | :--- |
| Def. 1.1: Adversarial Input (`main.tex:176-178`) | `SantaClausInstance`, `OnlineFracAlg`, `OnlineRandFracAlg`, `OnlineRandIntAlg` | `Defs.lean` |
| Def. 1.2: Random-Order Input (`main.tex:180-182`) | `SantaClausInstance.permute`, `OnlineFracAlg.expectedValRandomOrder`, `OnlineRandFracAlg.expectedValRandomOrder`, `OnlineRandIntAlg.expectedValRandomOrder` | `Defs.lean` |
| Thm. 1.3 (`thm:ad-upper`, `main.tex:194-196`) | `thm_adversarial_lower_frac`, `thm_adversarial_lower_randFrac`, `thm_adversarial_lower_randInt`, `thm_adversarial_no_better_than_inv_n` | `AdversarialLower.lean` |
| Thm. 1.4 (`thm:main_ROM`, `main.tex:201-203`) | `thm_main_random_order` | `RandomOrderAlg.lean` |
| Thm. 1.5 (`thm:main_lower`, `main.tex:212-214`) | `thm_main_lower`, `thm_main_lower_frac` | `RandomOrderLower.lean` |
| Alg. 1 (`alg:smooth_greedy`, `main.tex:300-315`) | `smoothGreedyStep`, `smoothGreedyWithRestart` | `RandomOrderAlg.lean` |
| Thm. 2.1 (`thm:ROM`, `main.tex:322-325`) | `smoothGreedyWithRestart_expectedVal_ge`, `thm_random_order_algo` | `RandomOrderAlg.lean` |
| Cor. 2.2 (`main.tex:327-329`) | `thm_main_random_order` | `RandomOrderAlg.lean` |
| Lem. 2.3 (`lem:props`, `main.tex:334-344`) | `smoothMin_bounds`, `smoothMin_lt_min`, `smoothMin_eq_min_of_one`, `smoothMinGrad_stability`, `smoothMin_sub_le`, `smoothMin_add_ge` | `SmoothMin.lean` |
| Lem. 2.4 (`lem:grad_bound`, `main.tex:349-351`) | `smoothMin_increment_bounds`, `grad_inner_ge_of_smoothMin_ge` | `SmoothMin.lean` |
| Lem. 2.5 (`lem:hoeff`, `main.tex:393-396`) | `withoutReplacement_inner_ge`, `avg_powersetCard_le_avg_pi_of_convexOn` | `WithoutReplacement.lean` |
| Thm. 2.6 (`thm:rounding`, `main.tex:416-418`) | `randomizedRounding`, `randomizedRounding_expectedVal_ge`, `thm_rounding_fixed`, `thm_rounding_randomOrder`, `smoothGreedyRounded_competitive` | `RandomOrderAlg.lean` |
| Thm. 3.1 (`thm:lower`, `main.tex:445-451`) | `thm_random_order_lower_frac`, `thm_random_order_lower_randFrac`, `thm_random_order_lower_randInt`, `thm_lower`, `thm_lower_randFrac` | `RandomOrderLower.lean`, `MultiBlockLower.lean` |
| Lem. 3.2 (`lem:dh`, `main.tex:461-467`) | `devanur_hayes_concentration`, `devanur_hayes_concentration_perm`, `devanur_hayes_zero_sharpness` | `WithoutReplacement.lean` |
| Lem. 3.3 (`lem:public`, `main.tex:469-471`) | `lem_public_items` | `RandomOrderLowerLemmas.lean` |
| Lem. 3.4 (`lem:private`, `main.tex:482-484`) | `lem_private_items`, `lem_private_counterexample_small_n` | `RandomOrderLowerLemmas.lean` |
| Thm. A.1 (`thm:ad-algo`, `main.tex:639-641`) | `uniformRandomAlg`, `uniformRandomAlg_additive_regret`, `thm_adversarial_alg` | `RandomOrderAlg.lean` |

## Formalization Notes

During formalization of `arXiv:2210.07333` (`main.tex`), several minor edge-case conditions and proof details were made explicit or sharpened while preserving every headline theorem:

1. **Lemma 2.3(a) strict inequality at $n = 1$ (`main.tex:337`)**: The statement writes $\phi_\varepsilon(u) < \min_i u_i$ without restricting $n$. For $n \ge 2$, the strict inequality holds (`smoothMin_lt_min`), whereas for $n = 1$ equality holds identically (`smoothMin_eq_min_of_one`); the non-strict inequality holds for all $n \ge 1$ (`smoothMin_bounds`).
2. **Lemma 2.5 proof structure (`lem:hoeff`, `main.tex:393-396, 718`)**: The statement of Lemma 2.5 is true as stated and proved in full in `withoutReplacement_inner_ge`. The formal proof avoids applying Jensen's inequality in the reverse direction to the concave function $\phi_\varepsilon$, instead applying Jensen's inequality to the convex map $t \mapsto -(1/\varepsilon) \ln t$ combined with Hoeffding's (1963) Theorem 4 (`avg_powersetCard_le_avg_pi_of_convexOn`) and $1 - e^{-\varepsilon} \ge \varepsilon e^{-\varepsilon}$.
3. **Lemma 3.2 zero-vector edge case (`lem:dh`, `main.tex:461-467`)**: When $Y = 0$ identically, both the deviation $|Y_S - \mathbb{E}[Y_S]|$ and the concentration threshold vanish, so the non-strict event $|0 - 0| \ge 0$ has probability $1 > \delta$ (`devanur_hayes_zero_sharpness`). Adding the mild non-degeneracy hypothesis `∃ j, Y j ≠ 0` restores the exact inequality for all real vectors $Y$ (`devanur_hayes_concentration`, `devanur_hayes_concentration_perm`).
4. **Lemma 3.4 lower bound on $n$ (`lem:private`, `main.tex:482-497`)**: The proof at `main.tex:489` explicitly assumes $n \ge \frac{2}{1 - \varepsilon}$ in order to bound $(1 - \frac{1}{(1-\varepsilon)n})^{\varepsilon n k} \ge 4^{-\frac{\varepsilon k}{1-\varepsilon}}$. Without this hypothesis, e.g. at $n = 2, k = 5, s = 9$ ($\varepsilon = 9/10$, where $n = 2 < 20$), every $9$-element prefix intersects the unique private block of size $5$, so the event probability equals $1$ and strictly exceeds the upper bound (`lem_private_counterexample_small_n`). Making `2 / (1 - ε) ≤ n` explicit yields `lem_private_items`.
5. **Theorem 2.6 and Theorem A.1 uniform MGF proofs (`main.tex:416-433, 639-645`)**: Rather than relying on a Chernoff + union-bound argument requiring asymptotically large $n$ (in Theorem 2.6) or an extra $\ln(1/\varepsilon)$ factor (in Theorem A.1), both theorems are proved uniformly for all $n \ge 1$ and $\varepsilon > 0$ via a shared independent-product MGF/LogSumExp lower bound (`expected_min_pi_ge` using `Cslib.Probability.PMF.mgf_pi_sum_le`), with explicit thresholds `2 * Real.log n / ε ^ 2` (Theorem 2.6) and `2 * n * Real.log n / ε ^ 2` (Theorem A.1).
6. **Theorem 3.1 and Theorem 1.5 across all $\gamma \in (0, 1)$ (`main.tex:212-214, 445-451, 517-535`)**: The single-block analysis at `main.tex:533` uses $\frac{5}{24\gamma} - 1 > 0$, which covers small $\gamma$ (and lines 520 and 523 simplify constants mildly). In this formalization, the small-gap regime $\gamma \in (0, 1/100]$ follows the single-block private/public instance (`thm_lower_small_gamma`), while the large-gap regime $\gamma \in (1/100, 1)$ is closed using the multi-block extension `multiBlockInstance` (`thm_lower_large_gamma`), proving Theorems 3.1 and 1.5 unconditionally across the full interval $\gamma \in (0, 1)$ with explicit absolute constants ($C = 1/20000$ in `thm_lower` and $C = 1/5000$ in `thm_main_lower`).
