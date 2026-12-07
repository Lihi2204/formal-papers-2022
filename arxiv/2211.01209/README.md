# Upper Bounds for Covering Arrays of Higher Index (`arXiv:2211.01209v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mason R. Calbert and Ryan E. Dougherty, *Upper Bounds for Covering Arrays of Higher Index* (`arXiv:2211.01209v2`), inside `namespace Papers.arxiv_2211_01209`.

## Formalization Notes

The notes below record two mathematical statement discrepancies and the standing $v \ge 2$ alphabet domain condition encountered while formalizing Mason R. Calbert and Ryan E. Dougherty, *Upper Bounds for Covering Arrays of Higher Index* (`arXiv:2211.01209v2`, compiled from `ex_article.tex`), together with their Lean 4 witnesses, counterexamples, and amended statements in `namespace Papers.arxiv_2211_01209`.

---

### 1. Boundary Case $k = t$ in the $\lambda = 2$ Two-Stage $W_{-1}$ Bound

- **Source location**: `ex_article.tex` (`arXiv:2211.01209v2`), Section 6, Theorem 6.1 and Equation (6.1) (lines 514–524) and its proof (line 536).
- **Note**: Theorem 6.1 assumes $k \ge t \ge 2$ (and $v \ge 2$, as in Lemma 3.1 and Theorem 4.1) and defines the stationary row parameter $m$ via
  $$W_{-1}\!\left(\frac{-e (1 - p)^{v^t}}{2 \binom{k}{t}}\right), \qquad p = \frac{1}{v^t},$$
  noting in line 536 that the argument to $W_{-1}$ is always strictly between $-1/e$ and $0$. When $k = t$, $\binom{k}{t} = 1$, and because $v^t \ge 4$ for all $t, v \ge 2$, the sequence $n \mapsto (1 - 1/n)^n$ is increasing with
  $$(1 - p)^{v^t} \ge \left(\frac{3}{4}\right)^4 = \frac{81}{256} > \frac{2}{e^2}.$$
  Consequently, at $k = t$ the argument satisfies
  $$\frac{-e (1 - p)^{v^t}}{2 \binom{t}{t}} = -\frac{e}{2}(1 - p)^{v^t} < -\frac{1}{e},$$
  lying strictly below the branch point $-e^{-1}$ outside the real domain $[-e^{-1}, 0)$ of $W_{-1}$ (no real $w$ satisfies $w e^w = x$).
- **Verified counterexamples (`Papers/arxiv_2211_01209/TwoStage.lean`)**:
  - `twoStageLambdaTwoArg_self_lt_neg_exp_neg_one`: for every $t \ge 2$ and $v \ge 2$, `twoStageLambdaTwoArg t t v < -Real.exp (-1)`.
  - `not_exists_mul_exp_eq_twoStageLambdaTwoArg_self`: for every $t \ge 2$ and $v \ge 2$, `¬ ∃ w : ℝ, w * Real.exp w = twoStageLambdaTwoArg t t v`.
  - `twoStageLambdaTwoArg_two_two_two_counterexample`: concrete specialization at $(t, k, v) = (2, 2, 2)$.
- **Adjusted formulation (`Papers/arxiv_2211_01209/TwoStage.lean`)**:
  - `neg_exp_neg_one_lt_twoStageLambdaTwoArg_iff`: under $2 \le t \le k$ and $v \ge 2$, `-Real.exp (-1) < twoStageLambdaTwoArg t k v ↔ t < k` (since $t < k$ gives $\binom{k}{t} \ge t + 1 \ge 3$ and $(1 - p)^{v^t} < e^{-1}$, so the argument exceeds $-1/6 > -e^{-1}$).
  - `coveringArrayNumber_two_le_twoStage_lambertWNeg` (and `coveringArrayNumber_two_le_twoStage_lambertWNeg_expanded`): proves the $W_{-1}$ two-stage bound of Theorem 6.1 for all $2 \le t < k$ and $v \ge 2$.
  - `coveringArrayNumber_two_le_twoStage_log`: proves the $W_{-1}$-free logarithmic bound of Corollary 6.2 (lines 571–581) for all $2 \le t \le k$ and $v \ge 2$, including the boundary case $k = t$.

---

### 2. Expected Edge Count Formula $r$ in Second-Stage Graph Coloring

- **Source location**: `ex_article.tex` (`arXiv:2211.01209v2`), Section 6.2 (lines 746–762).
- **Note**: For an $N \times k$ random array $A$ over a $v$-ary alphabet, the second-stage incompatibility graph $G = (V, E)$ has vertex set $V = \{(I, r) : d(I) + 1 \le r \le \lambda\}$ over interactions $I$ covered $d(I) < \lambda$ times, with edges between distinct copies $(I, r_1), (I, r_2)$ of the same interaction and between copies $(I_1, r_1), (I_2, r_2)$ of incompatible interactions. Lines 754–761 state that the expected number of edges of $G$ equals
  $$r = \frac{1}{2}\binom{k}{t} v^t \sum_{i=1}^t \binom{t}{i}\binom{k-t}{t-i}(v^t - v^{t-i}) f(v^t) f(v^t - v^{t-i}), \qquad f(x) = \sum_{j=0}^{\lambda-1} \binom{N}{j}\frac{1}{x^j}\left(1 - \frac{1}{x}\right)^{N-j},$$
  and line 762 applies $\chi(G) \le \frac{1}{2} + \sqrt{2 r + \frac{1}{4}}$ to bound $\mathsf{CAN}_\lambda(t, k, v)$ by $N + \frac{1}{2} + \sqrt{2 r + \frac{1}{4}}$. This expression $r$ differs from $\mathbb{E}[|E(G)|]$: for $\lambda \ge 2$ it omits the $\binom{\lambda - d(I)}{2}$ clique edges among copies of each uncovered interaction $I$ as well as the copy-multiplicity weights $(\lambda - d(I_1))(\lambda - d(I_2))$ between incompatible interactions, and uses $f(v^t) f(v^t - v^{t-i})$ in place of the true joint failure probability $\Pr(d(I_1) < \lambda \text{ and } d(I_2) < \lambda)$ (which already differs for $\lambda = 1, 1 \le i < t$ when $k > t$, where $v^t - v^{t-i} < v^t - 1$).

  Specifically, at $(N, t, k, v, \lambda) = (2, 2, 2, 2, 2)$, every $2 \times 2$ binary array $A$ has $\sum_I (2 - d(I)) = 8 - 2 = 6$ vertices, and any two distinct vertices either represent the same interaction on $\{1, 2\}$ or assign distinct binary pairs to $\{1, 2\}$ (hence are incompatible), so $G \cong K_6$ has $|E(G)| = \binom{6}{2} = 15$ edges deterministically ($\mathbb{E}[|E(G)|] = 15$). By contrast, the printed formula evaluates to $r = 5$, and substituting $r = 5$ gives
  $$N + \frac{1}{2} + \sqrt{2 r + \frac{1}{4}} = \frac{5}{2} + \frac{\sqrt{41}}{2} < 6 < 8 = 2 \cdot 2^2 = \mathsf{CAN}_2(2, 2, 2).$$
- **Verified counterexamples (`Papers/arxiv_2211_01209/GraphColoring.lean`)**:
  - `card_edgeFinset_incompatibilityGraph_two_two_two` and `expected_edges_incompatibilityGraph_two_two_two`: at $(N, t, k, v, \lambda) = (2, 2, 2, 2, 2)$, every array has $15$ edges and $\mathbb{E}[|E(G)|] = 15$.
  - `proseColoringEdgeFormula_two_two_two` and `expected_edges_ne_proseColoringEdgeFormula`: `proseColoringEdgeFormula 2 2 2 2 2 = 5` and $\mathbb{E}[|E(G)|] \ne r$.
  - `proseColoringBound_lt_coveringArrayNumber_two_two_two`: `(2 : ℝ) + 1 / 2 + Real.sqrt (2 * proseColoringEdgeFormula 2 2 2 2 2 + 1 / 4) < (coveringArrayNumber 2 2 2 2 : ℝ)`.
- **Adjusted formulation (`Papers/arxiv_2211_01209/GraphColoring.lean`)**:
  - `chromaticNumber_incompatibilityGraph_eq_minExtension` and `coveringArrayNumber_le_add_chromaticNumber`: prove that $\chi(G)$ is the exact minimum number of extension rows completing $A$ to a $\mathsf{CA}_\lambda(N + M; t, k, v)$, so $\mathsf{CAN}_\lambda(t, k, v) \le N + \chi(G)$.
  - `chromaticNumber_toNat_le_half_add_sqrt_edges`: proves Diestel's chromatic edge inequality $\chi(G) \le \frac{1}{2} + \sqrt{2|E(G)| + \frac{1}{4}}$ for every finite simple graph $G$.
  - `coveringArrayNumber_le_add_half_add_sqrt_expected_edges`: proves the valid probabilistic two-stage graph-coloring upper bound
    $$\mathsf{CAN}_\lambda(t, k, v) \le N + \frac{1}{2} + \sqrt{2\,\mathbb{E}[|E(G)|] + \frac{1}{4}}$$
    using the actual expected edge count of `incompatibilityGraph lam t A` under `uniformArrayMeasure N k v`.

---

### 3. Standing Alphabet Hypothesis $v \ge 2$ in Theorems 4.1–7.2

- **Source location**: `ex_article.tex` (`arXiv:2211.01209v2`), Section 3 (Lemma 3.1, lines 162–166), Section 4 (Theorem 4.1, lines 241–248; Corollary 4.2, lines 313–319; Corollary 4.3, line 366), Section 5 (Theorem 5.2, lines 413–419; Corollary 5.3, lines 442–448), Section 6 (Theorem 6.1, lines 514–524; Corollary 6.2, lines 571–581; Theorem 6.3, lines 653–663), and Section 7 (Theorem 7.1, lines 829–840; Corollary 7.2, lines 863–870; Local Lemma bounds, lines 877–881).
- **Note**: Lemma 3.1 (line 163) explicitly assumes $v \ge 2$ and $p = 1/v^t \le 1/4$ (and Corollary 4.3, line 366, states $v, t \ge 2$), whereas Theorem 4.1 (line 242) omits repeating $v \ge 2$ and the subsequent theorems and corollaries in Sections 4–7 inherit their hypotheses "as in Theorem 4.1". At $v = 1$, $p = 1$, making $\log(1 - p) = \log 0$ and $\log(1/(1 - p))$ undefined in $\mathbb{R}$, and in Section 7 making $1 - 2p = -1 < 0$ so $\sqrt{1/(1 - 2p)} = \sqrt{-1}$ is undefined in $\mathbb{R}$. Under Lean's real totalizations ($\log 0 = 0$, $x/0 = 0$, $\sqrt{-1} = 0$), the SLJ bounds collapse to $1 < \lambda \le \mathsf{CAN}_\lambda(t, k, 1)$ for $\lambda \ge 2$ and $t \le k$, the LLL bounds collapse to $0 < \lambda \le \mathsf{CAN}_\lambda(t, k, 1)$ for $\lambda \ge 1$ and $t \le k$, and `fixedRowParam` / `fixedRowLLLParam` vanish identically.
- **Verified $v = 1$ boundary witnesses (`SteinLovaszJohnson.lean`, `LovaszFixedRows.lean`)**:
  - `slj_bound_eq_one_at_alphabet_one` and `slj_bounds_lt_coveringArrayNumber_at_alphabet_one`: show `1 - interactionProb t 1 = 0`, `Real.log (1 - interactionProb t 1) = 0`, and `sljLambertBound t k 1 lam = sljLogBound t k 1 lam = 1 < coveringArrayNumber lam t k 1` for $t \le k$, $\lambda \ge 2$.
  - `lll_bounds_lt_coveringArrayNumber_at_alphabet_one`: shows both LLL bounds evaluate to $0 < \mathsf{CAN}_\lambda(t, k, 1)$ at $v = 1$ for $t \le k$, $\lambda \ge 1$.
  - `fixedRowParam_at_alphabet_one`: shows `1 - 2 * interactionProb t 1 = -1 < 0`, `fixedRowParam N t k 1 = 0`, and `fixedRowLLLParam N t k 1 = 0`.
- **Adjusted formulation**: All closed-form SLJ, LLL, two-stage, and fixed-row theorems in `SteinLovaszJohnson.lean`, `LovaszFixedRows.lean`, `TwoStage.lean`, and `TwoStageGeneral.lean` explicitly retain the standing hypothesis `(hv : 2 ≤ v)`.

## Source & Attribution

- **Title**: *Upper Bounds for Covering Arrays of Higher Index*
- **Author(s)**: Mason R. Calbert, Ryan E. Dougherty
- **Copyright**: Copyright © 2022 Mason R. Calbert, Ryan E. Dougherty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01209 (`arXiv:2211.01209v2`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, lemmas, theorems, and corollaries of `arXiv:2211.01209v2` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conditional hypotheses. Empirical SciPy comparison plots and numerical CSV tables in Section 6 (Table 1 and Figures 2–7) are illustrative numerical evaluations of the proved analytical formulas rather than separate mathematical theorems; concrete intended-domain instantiations and benchmark witnesses are proved directly in Lean. The standing $v \ge 2$ domain hypothesis (stated in Lemma 3.1 and Corollary 4.3) and two statement discrepancies in Section 6 of `arXiv:2211.01209v2` are documented with compiling Lean witnesses and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`ex_article.tex`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 1 (Introduction) & Section 2 | `Papers/arxiv_2211_01209/Basic.lean` | $t$-way interactions (`Interaction`, `card_interaction`, `interactionEquivFinsetPairs`), covering & orthogonal arrays (`IsCoveringArray`, `IsOrthogonalArray`), covering array number $\mathsf{CAN}_\lambda(t, k, v)$ (`coveringArrayNumber`), row-optimality (`IsRowOptimal`), all six Section 2 inequalities, column-injectivity lower bounds (`log_cols_div_log_alphabet_le_coveringArrayNumber`), deterministic alteration (`coveringArrayNumber_le_add_mul_uncovered`, `coveringArrayNumber_le_add_sum_deficit`), and the uniform random array measure (`uniformArrayMeasure`) with independent columns (`iIndepFun_col_uniformArrayMeasure`) and binomial coverage laws |
| Section 3 | `Papers/arxiv_2211_01209/LambertWBounds.lean` | Branch enclosure $-e^{-1} < x < 0$ (`sljLambertArg_mem_Ioo`), principal-branch exclusion (`div_log_mul_lambertW_sljLambertArg_lt_pow`), real root classification and monotonicity for $a b^n n^c = d$ (`eq_lambertW_or_lambertWNeg_of_mul_rpow_eq`, `mul_rpow_lt_of_lambertWNeg_lt`), Alzahrani–Salem $W_{-1}$ lower bound (`neg_div_exp_sub_one_mul_le_lambertWNeg`), and Cauchy–Schwarz / binomial tail inequalities (`binomialFailureSum_le_sljFactor_mul_sqrt`, `sum_choose_le_pow_div`) |
| Section 4 | `Papers/arxiv_2211_01209/SteinLovaszJohnson.lean` | Stein–Lovász–Johnson $W_{-1}$ and logarithmic upper bounds (`coveringArrayNumber_le_slj_lambertWNeg`, `coveringArrayNumber_le_slj_log`), uniform two-parameter optimality $\mathsf{CAN}_\lambda(t, k, v) = \Theta_{v, t}(\log k + \lambda)$ (`coveringArrayNumber_theta_log_add_index`, `isTheta_coveringArrayNumber_atTop`), explicit $O(v^t \log \binom{k}{t} + \lambda v^t \log v^t)$ bound (`coveringArrayNumber_le_nine_mul_pow_log_choose_add`), and deterministic density derandomization (`exists_greedy_isCoveringArray_slj`) |
| Section 5 & Section 7 | `Papers/arxiv_2211_01209/LovaszFixedRows.lean` | Symmetric Lovász local lemma (`measureReal_iInter_compl_pos_of_symmetric_lll`), $t$-subset overlap dependency digraph of degree $\binom{k}{t} - \binom{k - t}{t} - 1$ (`card_overlapping_tSubsets_eq`, `isEventDependencyDigraph_subsetUncoveredEvent`), LLL $W_{-1}$ and logarithmic bounds without $+ 1$ (`coveringArrayNumber_le_lll_lambertWNeg`, `coveringArrayNumber_le_lll_log`), LLL vs. SLJ comparison (`lll_bound_lt_slj_bound_of_exp_mul_sub_le`), and fixed-row coverage-index bounds (`exists_isCoveringArray_fixedRows_lambertWNeg`, `exists_isCoveringArray_fixedRows_exp_log`, `exists_isCoveringArray_fixedRows_lll_lambertWNeg`, `exists_isCoveringArray_fixedRows_lll_exp_log`) |
| Section 6 (Alteration/Two-Stage Bounds, $\lambda = 2$) | `Papers/arxiv_2211_01209/TwoStage.lean` | Exact derivative and global minimization of the $\lambda = 2$ two-stage objective (`hasDerivAt_twoStageLambdaTwoRows`, `deriv_twoStageLambdaTwoRows_eq_zero`, `twoStageLambdaTwoRows_min_le`), sharp $t < k$ $W_{-1}$ domain characterization (`neg_exp_neg_one_lt_twoStageLambdaTwoArg_iff`) and $k = t$ counterexample, repaired $W_{-1}$ bound (`coveringArrayNumber_two_le_twoStage_lambertWNeg`), and $W_{-1}$-free bound for all $2 \le t \le k$ (`coveringArrayNumber_two_le_twoStage_log`) |
| Section 6.1 (Arbitrary $\lambda$) | `Papers/arxiv_2211_01209/TwoStageGeneral.lean` | Harmonic-number derivative identities for `Ring.choose` and the continuous general two-stage objective (`hasDerivAt_ringChoose_nat`, `hasDerivAt_twoStageGeneralObjective_nat`) and the arbitrary-$\lambda$ two-stage alteration bound (`coveringArrayNumber_le_twoStage_general`) |
| Section 6.2 (Graph Coloring) | `Papers/arxiv_2211_01209/GraphColoring.lean` | Interaction compatibility (`AreCompatible`), deficit-copy incompatibility graph (`incompatibilityGraph`), exact chromatic extension identity (`chromaticNumber_incompatibilityGraph_eq_minExtension`), Diestel's chromatic edge bound (`chromaticNumber_toNat_le_half_add_sqrt_edges`), probabilistic expected-edge coloring bound (`coveringArrayNumber_le_add_half_add_sqrt_expected_edges`), and counterexample to the printed edge-expectation formula $r$ |
