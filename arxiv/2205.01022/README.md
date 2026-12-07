# Formalization of `arXiv:2205.01022v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jialin Zhang and Jingyi Shi, *Asymptotic Normality for Plug-in Estimators
of Generalized Shannon's Entropy*, `arXiv:2205.01022v1` (DOI: `10.3390/e24050683`), compiled from
`asymptoticGSE.tex`.

## Scope

All compiled definitions, examples, lemmas, theorems, corollaries, repairs, formal counterexamples,
and non-vacuity witnesses are formalized in `namespace Papers.arxiv_2205_01022` and exported via
`Papers/arxiv-2205.01022.lean`. Every declaration is proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Three compiled discrepancies in `arXiv:2205.01022v1` (a bracket-placement typo in the asymptotic
and plug-in variance formulas $\sigma_m^2$ and $\hat{\sigma}_m^2$, the universal tail-truncation
condition in Lemma 2 part (b), and the support non-uniformity condition for studentization in
Corollaries 1–2) are formally refuted and repaired; see `## Formalization Notes`.
Section 3 empirical Monte Carlo coverage plots (`figOrder2.png`, `figOrder3.png`) and Section 4
prose discussion are non-theorem material; the underlying `Zeta(s)` family (including $s = 3/2$) is
formalized in `Examples.lean`.

## Paper-to-Lean Correspondence

| Paper item (`asymptoticGSE.tex`) | Lean declaration(s) in `Papers.arxiv_2205_01022` | Module |
| --- | --- | --- |
| Eq. (1), Shannon's entropy `H` (`L151`) | `shannonEntropy`, `shannonVar` | `Defs.lean` |
| Definition 1 (`def-CDOTC`, `L155-162`) | `cdotcProb`, `cdotc`, `collisionSum` | `Defs.lean` |
| Definition 2 (`def-GSE`, `L164-171`) | `gse`, `gse_eq_shannonEntropy_cdotc` | `Defs.lean` |
| Example 1 (`example-CDOTC`, `L175-186`) | `zetaTwoPMF`, `example_cdotc_order2`, `example_cdotc_order2_closed` | `Examples.lean` |
| Example 2 (`example-GSE`, `L188-195`) | `example_gse_order2`, `example_gse_order2_pos` | `Examples.lean` |
| Definition 3 (`def-pluginGSE`, `L199-206`) | `sampleCount`, `empProb`, `empCdotcProb`, `pluginGse` | `Empirical.lean` |
| Theorem 1 (`thm-GSEplug-in`, `L210-219`) | `thm_gse_plugin_general`, `thm_gse_plugin_repaired`, `thm_gse_plugin_paper_formula_false` | `AsymptoticNormality.lean`, `CounterexamplesAndWitnesses.lean` |
| Corollary 1 (`cor-GSEplug-in`, `L221-230`) | `cor_gse_plugin_general`, `cor_gse_plugin_repaired`, `cor_gse_plugin_paper_formula_false` | `VarianceConsistency.lean`, `CounterexamplesAndWitnesses.lean` |
| Corollary 2 (`cor-GSEplug-in-finite`, `L232-242`) | `cor_gse_plugin_finite_repaired`, `cor_gse_plugin_finite_paper_formula_false`, `cor_gse_plugin_finite_uniform_on_support_counterexample` | `VarianceConsistency.lean`, `CounterexamplesAndWitnesses.lean` |
| Section 3 `Zeta(s)` model (`L255-263`) | `zetaPMF`, `zetaPMF_strictAnti`, `zetaPMF_support_infinite`, `gseVar_pos_zetaPMF_three_halves` | `Examples.lean` |
| Lemma 1 (`lemma-hhat`, `L283-305`) | `lemma_hhat_clt`, `pluginShannonVar_tendsto_inProb`, `lemma_hhat_studentized` | `ShannonPlugInCLT.lean` |
| Lemma 2 (`lemma-conditions`, `L310-320`) | `lemma_conditions_sq_log_summable`, `lemma_conditions_tail_false`, `lemma_conditions_tail_false_strictAnti_order2`, `lemma_conditions_tail_of_antitone` | `ConditionsAndErrata.lean` |
| Lemma 3 (`lemma-sigma`, `L321-327, 338-367`) | `hasDerivAt_simplexGse_coord`, `multinomialCov`, `lemma_sigma_finite_repaired`, `lemma_sigma_infinite_limit`, `lemma_sigma_paper_formula_counterexample` | `FiniteDelta.lean` |
| Lemma 4 (`lemma-sigmahat`, `L328-334, 368-370`) | `lemma_sigmahat_repaired`, `paperPluginGseVar_tendsto_inProb` | `VarianceConsistency.lean` |
| Joint non-vacuity witnesses | `nonvacuity_witness_infinite`, `nonvacuity_witness_finite` | `CounterexamplesAndWitnesses.lean` |

## Module Overview

- `Papers/arxiv-2205.01022.lean` — Top-level export module.
- `Papers/arxiv-2205.01022/Defs.lean` — Population-level entropy, CDOTC, GSE, repaired and literal
  variance formulas (`gseVar`, `paperGseVar`), boundedness of the influence function, and exact
  positivity characterization (`gseVar_pos_iff`, `gseVar_pos_of_infinite_support`).
- `Papers/arxiv-2205.01022/Empirical.lean` — Sample counts, empirical proportions, plug-in Shannon
  and GSE estimators, measurability, and `L²` concentration bounds.
- `Papers/arxiv-2205.01022/Examples.lean` — Examples 1–2 (`6 / (π² k²)`) and the Section 3
  `Zeta(s)` family.
- `Papers/arxiv-2205.01022/ShannonPlugInCLT.lean` — Self-contained proof of Lemma 1 (`lemma-hhat`,
  Zhang & Zhang 2012 / Grabchak & Zhang 2018) for the plug-in Shannon entropy estimator.
- `Papers/arxiv-2205.01022/ConditionsAndErrata.lean` — Lemma 2 (`lemma-conditions`): proof of the
  second-moment log-squared condition, counterexamples to the universal tail condition, and sharp
  repair for antitone distributions at `m ≥ 3`.
- `Papers/arxiv-2205.01022/FiniteDelta.lean` — Lemma 3 (`lemma-sigma`): exact simplex partial
  derivatives, multinomial covariance quadratic form (repaired), infinite-`K` limit, and explicit
  two-point counterexample to the literal formula.
- `Papers/arxiv-2205.01022/LinearizationBounds.lean` — Analytic Taylor remainder bounds and `L²`
  probability convergence lemmas for direct linearization of plug-in GSE.
- `Papers/arxiv-2205.01022/AsymptoticNormality.lean` — Unconditional proof of Theorem 1 (repaired
  variance) on general countable alphabets and `ℕ`.
- `Papers/arxiv-2205.01022/VarianceConsistency.lean` — Proof of Lemma 4 (weak consistency of
  `pluginGseVar` and `paperPluginGseVar`) and studentized Corollaries 1–2 (repaired).
- `Papers/arxiv-2205.01022/CounterexamplesAndWitnesses.lean` — Formal counterexamples to the literal
  statements of Theorem 1 and Corollaries 1–2, plus joint non-vacuity witnesses on
  `Measure.infinitePi`.

## Formalization Notes

Source: Jialin Zhang and Jingyi Shi, *Asymptotic Normality for Plug-in Estimators of Generalized
Shannon's Entropy*, `arXiv:2205.01022v1` (DOI: `10.3390/e24050683`), compiled from
`asymptoticGSE.tex`.

All items below are differences from the source statements in compiled statements of
`arXiv:2205.01022v1`, each accompanied by a formal counterexample and an adjusted formulation proved under
standard Lean axioms.

### 1. Bracket placement in the asymptotic variance $\sigma_m^2$ and plug-in variance $\hat{\sigma}_m^2$

- **Locations**: Theorem 1 (`thm-GSEplug-in`, `asymptoticGSE.tex:216`), Corollary 1
  (`cor-GSEplug-in`, `asymptoticGSE.tex:227`), Corollary 2 (`cor-GSEplug-in-finite`,
  `asymptoticGSE.tex:239`), Lemma 3 (`lemma-sigma`, `asymptoticGSE.tex:324, 361, 365`), and
  Lemma 4 (`lemma-sigmahat`, `asymptoticGSE.tex:331`).
- **Compiled statement**: The paper writes
  $$\sigma_m^2 = \sum_{k=1}^{\infty} \left[\frac{m^2}{p_k}\left(p_{m,k} \ln p_{m,k} + p_{m,k} H_m(Z)\right)\right]^2, \qquad \hat{\sigma}_m^2 = \sum_{k=1}^{\infty} \left[\frac{m^2}{\hat{p}_k}\left(\hat{p}_{m,k} \ln \hat{p}_{m,k} + \hat{p}_{m,k} \hat{H}_m(Z)\right)\right]^2,$$
  placing the outer square brackets around $\frac{m^2}{p_k}$ (producing $\frac{m^4}{p_k^2}$ inside
  the sum instead of $\frac{m^2}{p_k}$).
- **Counterexamples**:
  - `Papers.arxiv_2205_01022.four_mul_gseVar_lt_paperGseVar`: for every discrete distribution
    `p` and order `m ≥ 2` with `0 < gseVar p m`, the literal formula strictly exceeds `4 * gseVar p m`.
  - `Papers.arxiv_2205_01022.paperGseVar_twoPointPMF_eq_ten_mul` and
    `Papers.arxiv_2205_01022.lemma_sigma_paper_formula_counterexample`: for the two-point
    distribution `(2/3, 1/3)` at `m = 2`, the multinomial Delta-method quadratic form
    $\nabla H_2^\top \Sigma \nabla H_2$ equals $\frac{288}{625} (\ln 4)^2$, whereas the literal
    formula yields $\frac{2880}{625} (\ln 4)^2$ (exactly ten times larger).
  - `Papers.arxiv_2205_01022.thm_gse_plugin_paper_formula_false`,
    `Papers.arxiv_2205_01022.cor_gse_plugin_paper_formula_false`, and
    `Papers.arxiv_2205_01022.cor_gse_plugin_finite_paper_formula_false`: distributional
    refutations on the canonical i.i.d. product space `Measure.infinitePi` showing that Theorem 1,
    Corollary 1, and Corollary 2 fail with the literal bracketed formulas.
- **Formalization**: Keeping $\frac{m^2}{p_k}$ (and $\frac{m^2}{\hat{p}_k}$) outside the square gives the
  true Delta-method variance and consistent plug-in estimator:
  $$\sigma_m^2 = \sum_{k=1}^{\infty} \frac{m^2}{p_k}\left(p_{m,k} \ln p_{m,k} + p_{m,k} H_m(Z)\right)^2, \qquad \hat{\sigma}_m^2 = \sum_{k=1}^{\infty} \frac{m^2}{\hat{p}_k}\left(\hat{p}_{m,k} \ln \hat{p}_{m,k} + \hat{p}_{m,k} \hat{H}_m(Z)\right)^2.$$
  Proved in `lemma_sigma_finite_repaired`, `lemma_sigma_infinite_limit`, `lemma_sigmahat_repaired`,
  `thm_gse_plugin_general`, `thm_gse_plugin_repaired`, `cor_gse_plugin_general`,
  `cor_gse_plugin_repaired`, and `cor_gse_plugin_finite_repaired`.

### 2. Universal tail-truncation condition in Lemma 2 (`lemma-conditions`)

- **Location**: Lemma 2 (`lemma-conditions`, `asymptoticGSE.tex:310-320`, proof at
  `asymptoticGSE.tex:335-337`).
- **Compiled statement**: Lemma 2 asserts two properties of the $m$-th order CDOTC $\mathbf{p}_m$
  for every valid distribution $\mathbf{p}$ and every $m \ge 2$:
  1. $\sum_{k=1}^{\infty} p_{m,k} |\log p_{m,k}|^2 < \infty$;
  2. there exists a deterministic sequence $K(n) \to \infty$ with $K(n)/\sqrt{n} \to 0$ and
     $\sqrt{n} \sum_{k=K(n)}^{\infty} p_{m,k} \log p_{m,k} \to 0$.
  The proof asserts that any valid distribution decays faster than $1/(k \ln k)$, whence
  $p_{m,k}$ decays faster than $1/(k^2 \ln^2 k)$.
- **Status and counterexamples**:
  - Part (1) is true unconditionally for all `p` and `m ≥ 2`
    (`Papers.arxiv_2205_01022.lemma_conditions_sq_log_summable`).
  - Part (2) is false in general and even for strictly decreasing distributions when $m = 2$:
    - `Papers.arxiv_2205_01022.lemma_conditions_tail_false`: for every $m \ge 2$, placing sparse
      probability spikes at rapidly growing indices yields an everywhere-positive `p : PMF ℕ` for
      which no deterministic sequence $K(n)$ satisfies the tail condition.
    - `Papers.arxiv_2205_01022.lemma_conditions_tail_false_strictAnti_order2`: at order $m = 2$,
      a strictly decreasing, everywhere-positive staircase distribution on $\mathbb{N}$ also
      violates the tail condition for every $K(n)$ with $K(n)/\sqrt{n} \to 0$.
- **Adjusted formulation and downstream impact**:
  - `Papers.arxiv_2205_01022.lemma_conditions_tail_of_antitone`: for every antitone distribution
    `p : PMF ℕ` and every order $m \ge 3$, the tail condition holds explicitly with
    $K(n) = \lfloor n^{2/5} \rfloor$.
  - Theorem 1 and Corollaries 1–2 hold unconditionally for every discrete distribution `p` and
    every $m \ge 2$ without needing Lemma 2 part (2): our proofs establish Theorem 1 directly via
    second-order linearization of $\hat{H}_m$ (`LinearizationBounds.lean` and
    `AsymptoticNormality.lean`), avoiding the faulty reduction through Lemma 2 part (2).

### 3. Non-uniformity on the support in Corollaries 1 and 2

- **Locations**: Corollary 1 (`cor-GSEplug-in`, `asymptoticGSE.tex:221-230`) and Corollary 2
  (`cor-GSEplug-in-finite`, `asymptoticGSE.tex:232-242`).
- **Compiled statement**: Corollary 2 requires only that $\mathbf{p} = \{p_k; k = 1, \dots, K\}$ be
  a non-uniform probability distribution on a finite alphabet of size $K$, and Corollary 1 states
  studentized asymptotic normality on a countably infinite alphabet without explicitly requiring
  positive asymptotic variance (or infinite support).
- **Counterexample**:
  - `Papers.arxiv_2205_01022.cor_gse_plugin_finite_uniform_on_support_counterexample`: on
    `Fin 3`, the distribution $\mathbf{p} = (1/2, 1/2, 0)$ is non-uniform on `Fin 3`
    ($p_0 \ne p_2$), yet uniform on its support $\{0, 1\}$. Consequently $\sigma_2^2 = 0$,
    $\hat{H}_2 \le \ln 2 = H_2$ almost surely for all $n \ge 1$, and the studentized statistic
    cannot converge in distribution to $N(0, 1)$.
- **Formalization**: As characterized by `Papers.arxiv_2205_01022.gseVar_pos_iff`, $\sigma_m^2 > 0$
  holds if and only if $\mathbf{p}$ is non-uniform on its support
  (`∃ j k, 0 < prob p j ∧ 0 < prob p k ∧ prob p j ≠ prob p k`), which holds automatically whenever
  `p.support.Infinite` (`gseVar_pos_of_infinite_support`). The repaired studentized results are
  proved in `cor_gse_plugin_general`, `cor_gse_plugin_repaired` (with `p.support.Infinite`), and
  `cor_gse_plugin_finite_repaired` (with non-uniformity on the support).

## Source & Attribution

- **Title**: *Asymptotic Normality for Plug-in Estimators of Generalized Shannon's Entropy*
- **Author(s)**: Jialin Zhang, Jingyi Shi
- **Copyright**: Copyright © 2022 Jialin Zhang, Jingyi Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01022 (`arXiv:2205.01022v1`); DOI: https://doi.org/10.3390/e24050683; arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
