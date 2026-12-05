# Inhomogeneous random graphs with infinite-mean fitness variables (`arXiv:2212.08462v3`)

## Source & Attribution

- **Title**: *Inhomogeneous random graphs with infinite-mean fitness variables*
- **Author(s)**: Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Margherita Lalli
- **Copyright**: Copyright © 2026 Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Margherita Lalli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.08462 (`arXiv:2212.08462v3`); DOI: https://doi.org/10.1017/jpr.2025.10037; J. Appl. Probab. 63 (2026) 375-400
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization verifies the mathematical definitions and results from the compiled portion of `RevisedversionOct2024.tex` (lines 1–1284, ending at `\end{document}`, `arXiv:2212.08462v3`) strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Proved as stated**:
  - Model definition (`inhomogeneousGraphMeasure`, `edgeConnProb`, degree/wedge/triangle/isolated-vertex observables).
  - Background theorems and Section 6 lemmas: Karamata's Tauberian equivalence (`Theorem 5`), Pareto product tail (`Lemma 6`), upper incomplete Gamma Jensen bounds (`lemma_incompleteGamma_bounds`), $1 - e^{-x} \le x^\alpha$ (`lemma_one_sub_exp_le_rpow`), and conditional edge probability bounds and asymptotics (`lemma_cond_edge_prob_bounds`, `lemma_cond_edge_prob_equiv`).
  - Degree asymptotics: `Theorem 1(i)`, `Theorem 1(ii)` (convergence in distribution to the mixed Poisson law `mixedPoissonDegreeMeasure` and `x⁻¹` tail), and `Theorem 1(iii)` (limiting joint PGF `bivariateMixedPoissonDegreeMeasure`, non-independence for fixed `t, s ∈ (0, 1)`, quantitative eq. (2.7) PGF bound `theorem1_iii_joint_pgf_bound`, and asymptotic PGF factorization as `t, s → 1⁻`).
  - Average wedges, triangles, clustering, and total-triangle concentration: `Theorem 2(i)` (both `v3` $\asymp$-order statements `theorem2_i_fixed_n`, `theorem2_i_seq`, `theorem2_i_critical` and the exact asymptotic constant `wedgeAsympConst`), `Theorem 2(iii)` (both `v3` $\asymp$-order and exact constant statements), `Remark 3`, and `Theorem 2(iv)` Part 1 (`theorem2_iv_totalTriangles_div_expect` $\Delta_n / \mathbf{E}[\Delta_n] \to^{\mathbb{P}} 1$ and scaled `theorem2_iv_totalTriangles`).
  - Isolated vertices (`Proposition 4`, `[No dust regime.]`): no-dust regime (`proposition3_no_dust`: $\mathbf{P}(N_0 = 0) \to 1$ when $\varepsilon_n \downarrow 0$ and $\varepsilon_n^\alpha n / \log n \to \infty$) and critical isolated-vertex fraction (`proposition3_critical_isolated_fraction`: $\mathbf{E}[N_0]/n \to \mathbf{E}[e^{-\Gamma(1-\alpha) W_1^\alpha}] > 0$ at $\varepsilon_n = n^{-1/\alpha}$).
- **Repaired statement discrepancies** (counterexamples and sharp repairs proved under standard Lean axioms; detailed in [Formalization Notes](#formalization-notes)):
  - `Theorem 2(ii)` (asymptotic wedge distribution $\mathbb{W}_n(i)$ and its $x^{-1/2}$ tail).
  - `Proposition 4`, first claim (expected isolated vertices $\mathbf{E}[N_0] \sim n \mathbf{E}[e^{-(n-1)\Gamma(1-\alpha)\varepsilon_n^\alpha W_1^\alpha}]$ under the sharp rate condition $n \varepsilon_n \to 0$ and $n \varepsilon_n^{2\alpha} \to 0$).
- **Irreparably refuted claim** (disproved under standard Lean axioms; detailed in [Formalization Notes](#formalization-notes) and listed under [Refuted Key Results](#refuted-key-results) below):
  - `Theorem 2(iv)` second claim (single-vertex triangle convergence $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \overset{\mathbf{P}}{\longrightarrow} 1$).
- **Open prose conjecture (not a claimed theorem)**: Equation (2.8) (`RevisedversionOct2024.tex:350–359`, asymptotic tail independence $\lvert \mathbb{P}(D_\infty(i) > x, D_\infty(j) > x) - \mathbb{P}(D_\infty(i) > x)\mathbb{P}(D_\infty(j) > x)\rvert = o(\mathbb{P}(D_\infty(i) > x)\mathbb{P}(D_\infty(j) > x))$) is explicitly stated in the paper as an unproved conjecture supported by the numerical scatter plot in Figure 1 (`tail_independence.png`).
- **Cited literature remark**: `Remark 7` (`RevisedversionOct2024.tex:640–642`) is a prose remark noting that `Lemma 6` generalizes from exact Pareto weights to asymptotically Pareto-tailed weights (`[AndersHedegaardJessen2006, Lemma 4.1]`), and is not used in the paper's proofs.

## Refuted Key Results

The following compiled claim from `arXiv:2212.08462v3` is false under all standing and local hypotheses of the paper and is formally refuted under standard Lean axioms (see [Formalization Notes](#formalization-notes) for the mathematical explanation):

- **Theorem 2(iv) — single-vertex triangles** (`RevisedversionOct2024.tex:391–393, 1160`, `arXiv:2212.08462v3`): claimed $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \overset{\mathbf{P}}{\longrightarrow} 1$ at $\varepsilon_n = n^{-1/\alpha}$, refuted under standard Lean axioms by `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_false` (alongside `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_div_expect_tendsto_zero`, `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_tendsto_zero`, `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_not_tendsto`, and standing non-vacuity `Papers.arxiv_2212_08462.triangles_wedges_standing_nonvacuous`); see [Formalization Notes](#formalization-notes). Downstream impact: None (no other results in the paper depend on this claim, and all remaining theorems are formalized).

## Module Architecture

| Module | Main Contents | Key Public Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2212_08462.lean` | Root export module | Re-exports all 12 leaf modules |
| `Model.lean` | Pareto weight & inhomogeneous random graph model | `paretoWeightMeasure`, `edgeConnProb`, `condGraphMeasure`, `inhomogeneousGraphMeasure`, `vertexDegree`, `vertexWedges`, `vertexTriangles`, `totalWedges`, `totalTriangles`, `isolatedVertexCount`, `hasDust` |
| `ModelIdentities.lean` | Quenched conditional expectations & PGFs | `integral_condGraphMeasure_edgeInd`, `integral_condGraphMeasure_wedge_prod`, `integral_condGraphMeasure_triangle_prod`, `integral_condGraphMeasure_degree_pgf`, `integral_condGraphMeasure_joint_degree_pgf`, `integral_condGraphMeasure_isolated`, `integral_condGraphMeasure_two_isolated` |
| `AnnealedIdentities.lean` | Annealed expectations over `paretoWeightMeasure` | `integral_inhomogeneousGraphMeasure_edgeInd`, `integral_inhomogeneousGraphMeasure_vertexDegree`, `integral_inhomogeneousGraphMeasure_degree_pgf`, `integral_inhomogeneousGraphMeasure_joint_degree_pgf`, `integral_inhomogeneousGraphMeasure_vertexWedges`, `integral_inhomogeneousGraphMeasure_vertexTriangles`, `integral_inhomogeneousGraphMeasure_totalTriangles`, `integral_inhomogeneousGraphMeasure_isolatedVertexCount` |
| `DegreeDistribution.lean` | `Theorem 5`, `Lemma 6`, `Theorem 1(i)–(ii)` | `karamata_tauberian_laplace_iff`, `pareto_product_tail_ge_isEquivalent`, `theorem1_i_fixed_n`, `theorem1_i_seq`, `theorem1_i_critical`, `theorem1_ii_tendstoInDistribution`, `theorem1_ii_tail` |
| `JointDegrees.lean` | `Theorem 1(iii)` joint degree behavior | `bivariateMixedPoissonDegreeMeasure`, `theorem1_iii_joint_pgf_tendsto`, `theorem1_iii_non_independent`, `theorem1_iii_joint_pgf_bound`, `theorem1_iii_asymptotic_tail_independence` |
| `IncompleteGammaBounds.lean` | Section 6 incomplete Gamma & conditional edge lemmas | `lemma_incompleteGamma_bounds`, `lemma_one_sub_exp_le_rpow`, `integral_pareto_edgeConnProb_eq`, `lemma_cond_edge_prob_bounds`, `lemma_cond_edge_prob_equiv` |
| `Connectedness.lean` | `Proposition 4` (`[No dust regime.]`) & non-vacuity | `proposition3_expected_isolated_counterexample_nodust`, `proposition3_expected_isolated_false`, `proposition3_expected_isolated_repaired`, `proposition3_expected_isolated_repaired_log_window`, `proposition3_no_dust`, `proposition3_critical_isolated_fraction`, `standing_hypotheses_nonvacuous` |
| `TrianglesAndWedges.lean` | Incomplete Gamma tail, 3D Jacobian, `Theorem 2(i)` | `halfOrderIntegral`, `tendsto_one_sub_exp_pareto_half_div`, `sumPairsMap`, `triCone`, `wedgeAsympConst`, `wedgeAsympConst_lt`, `theorem2_i_fixed_n`, `theorem2_i_seq`, `theorem2_i_critical`, `theorem2_i_exact_fixed_n`, `theorem2_i_exact_seq`, `theorem2_i_exact_critical` |
| `WedgesDistribution.lean` | `Theorem 2(ii)` counterexamples & sharp repair | `theorem2_ii_repaired_tendstoInDistribution`, `theorem2_ii_false_limit`, `theorem2_ii_repaired_tail`, `theorem2_ii_unrepaired_limit_tail`, `theorem2_ii_repaired_tail_ne_unrepaired` |
| `TrianglesAsymptotics.lean` | `Theorem 2(iii)` and `Remark 3` | `triangleTripleIntegral`, `theorem2_iii_fixed_n`, `theorem2_iii_seq`, `theorem2_iii_critical`, `theorem2_iii_totalTriangles_critical`, `theorem2_iii_fixed_n_asymp`, `theorem2_iii_seq_asymp`, `theorem2_iii_critical_asymp`, `remark3_clustering_ratio`, `remark3_clustering_ratio_asymp`, `remark3_clustering_ratio_seq`, `remark3_clustering_ratio_critical` |
| `TrianglesConcentration.lean` | `Theorem 2(iv)` Part 1 (total triangles concentration) | `theorem2_iv_totalTriangles_div_expect`, `theorem2_iv_totalTriangles` |
| `VertexTrianglesDisproof.lean` | `Theorem 2(iv)` Part 2 disproof & non-vacuity | `theorem2_iv_vertexTriangles_tendsto_zero`, `theorem2_iv_vertexTriangles_div_expect_tendsto_zero`, `theorem2_iv_vertexTriangles_not_tendsto`, `theorem2_iv_vertexTriangles_false`, `triangles_wedges_standing_nonvacuous` |

Shared reusable prerequisites developed alongside or imported by this formalization include:
- `PaperLib.Analysis.Asymptotics.KaramataAbelian` (Abelian direction for $1 - \mathbb{E}[\mathrm{e}^{-sX}]$).
- `PaperLib.Analysis.Asymptotics.KaramataInverse` (inverse regular-variation inversion).
- `PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood` (Hardy–Littlewood Tauberian theorem).
- `PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma` (upper incomplete Gamma function and bounds).
- `PaperLib.Probability.Distributions.CountConvergence` (mixed-Poisson count convergence).
- `PaperLib.Probability.Distributions.ParetoProduct` (Pareto product and sum tail asymptotics).

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2212_08462
```

## Formalization Notes

This document records verified statement discrepancies between the compiled source text (`RevisedversionOct2024.tex`, `arXiv:2212.08462v3`, DOI `10.1017/jpr.2025.10037`) and the Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Note that `Theorem 2(i)` (average wedges) and `Proposition 4` (absence of dust) were revised by the authors in `v3` (`Theorem 2(i)` is now stated at $\asymp$ order and holds as stated; the former `v1/v2` `Proposition 3(i)–(ii)` was replaced by the current `Proposition 4`).

### 1. Theorem 2(ii) — Asymptotic Distribution of Wedges (Repairable)

- **Source location**: `RevisedversionOct2024.tex:364–367` (eq. (2.9)), `RevisedversionOct2024.tex:383–386` (Theorem 2(ii)), `RevisedversionOct2024.tex:967–1005` (Section 5 proof).
- **Statement discrepancy**: Equation (2.9) defines the number of wedges at vertex $i$ with a combinatorial factor $\frac{1}{2}$: $\mathbb{W}_n(i) = \frac{1}{2} \sum_{j \ne i} \sum_{k \ne i, j} a_{ij} a_{ik} = \frac{1}{2} D_n(i)(D_n(i) - 1)$. In Theorem 2(ii) and its proof (`L969`), this factor $\frac{1}{2}$ was omitted, giving the un-halved limit $\mathbb{W}_\infty(i) = D_\infty(i)(D_\infty(i) - 1)$ and the tail constant $\Gamma(1-\alpha)$. With the $\frac{1}{2}$ factor retained, the limiting law is $\frac{1}{2} D_\infty(i)(D_\infty(i) - 1)$ and its upper tail scales as $\frac{\Gamma(1-\alpha)}{\sqrt{2}} x^{-1/2}$.
- **Counterexamples & sharp repair (standard Lean axioms)**:
  - `Papers.arxiv_2212_08462.theorem2_ii_false_limit`: proves that for every `α ∈ (0, 1)` and every vertex selector `i`, `vertexWedges G (i n hn)` does not converge in distribution to $D_\infty(i)(D_\infty(i) - 1)$ (uniquely distinguished at atom `1`, which has positive mass under $\frac{1}{2} D_\infty(i)(D_\infty(i)-1)$ via $D_\infty(i) = 2$ and zero mass under $D_\infty(i)(D_\infty(i)-1)$).
  - `Papers.arxiv_2212_08462.theorem2_ii_unrepaired_limit_tail` and `Papers.arxiv_2212_08462.theorem2_ii_repaired_tail_ne_unrepaired`: verify that the un-halved variable has tail $\Gamma(1-\alpha) x^{-1/2}$ whereas the true limiting distribution $\frac{1}{2} D_\infty(i)(D_\infty(i) - 1)$ does not.
  - `Papers.arxiv_2212_08462.theorem2_ii_repaired_tendstoInDistribution` and `Papers.arxiv_2212_08462.theorem2_ii_repaired_tail`: establish the repaired convergence in distribution and the sharp tail asymptotic $\frac{\Gamma(1-\alpha)}{\sqrt{2}} x^{-1/2}$.

### 2. Theorem 2(iv), Second Claim — Single-Vertex Triangles (Irreparably False)

- **Source location**: `RevisedversionOct2024.tex:391–393` (Theorem 2(iv)), `RevisedversionOct2024.tex:1160` (Section 5 proof).
- **Statement discrepancy**: While total triangles satisfy $\Delta_n / \mathbf{E}[\Delta_n] \to^{\mathbb{P}} 1$ (`Papers.arxiv_2212_08462.theorem2_iv_totalTriangles_div_expect`), the second claim at `L392` and `L1160` asserts that the normalized single-vertex triangle count $\Delta_n(i) / \mathbf{E}[\Delta_n(i)]$ also converges in probability to $1$ at $\varepsilon_n = n^{-1/\alpha}$. In fact, truncating the vertex fitness at $W_i \le M$ yields $\mathbb{E}[\Delta_n(i) \mathbf{1}_{W_i \le M}] \le \frac{1}{6} n^2 (\mathbb{E}[1 - e^{-\varepsilon_n M W}])^2 = O_{M,\alpha}(1)$ uniformly in $n$. Since $\mathbf{E}[\Delta_n(i)] \sim -\frac{\alpha^3}{12} \Gamma(-\alpha/2)^3 n^{1/2}$ (`Papers.arxiv_2212_08462.theorem2_iii_critical`) and $\mathbb{P}(W_i > M) = M^{-\alpha} \to 0$ as $M \to \infty$, we obtain $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 0$ for every $\alpha \in (0, 1)$ and every vertex selector $i$.
- **Formal refutation (standard Lean axioms)**:
  - `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_div_expect_tendsto_zero`: proves convergence in probability $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 0$ for all `α ∈ (0, 1)` and all vertex selectors `i`.
  - `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_tendsto_zero`: proves $12 \Delta_n(i) / (\alpha^3 n^{1/2}) \to^{\mathbb{P}} 0$.
  - `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_not_tendsto` and `Papers.arxiv_2212_08462.theorem2_iv_vertexTriangles_false`: disprove the claimed convergence $\Delta_n(i) / \mathbf{E}[\Delta_n(i)] \to^{\mathbb{P}} 1$ under all standing and local hypotheses.
  - `Papers.arxiv_2212_08462.triangles_wedges_standing_nonvacuous`: exhibits an explicit non-vacuous witness at `α = 1 / 2` with $0 < \mathbf{E}[\Delta_3]$ and $0 < \mathbf{E}[\Delta_3(0)]$.
- **Downstream impact**: None (no other results in the paper rely on this claim; Remark 3 uses only annealed expectations from Theorem 2(i) and Theorem 2(iii)).

### 3. Proposition 4, First Claim — Expected Isolated Vertices Asymptotic Formula (Repairable)

- **Source location**: `RevisedversionOct2024.tex:420–422` (Proposition 4), `RevisedversionOct2024.tex:1254–1264` (Section 6 proof).
- **Statement discrepancy**: Proposition 4 states unconditionally that $\mathbf{E}[N_0] \sim n \mathbf{E}[e^{-(n-1)\Gamma(1-\alpha)\varepsilon_n^\alpha W_1^\alpha}]$, deduced at `L1254–1256` by replacing $\mathbf{E}_{W_1}[p_{12}]$ inside $(n-1)\log(1 - \mathbf{E}_{W_1}[p_{12}])$ with its leading term $\Gamma(1-\alpha)\varepsilon_n^\alpha W_1^\alpha$. This ignores both the subleading error $\Theta(n \varepsilon_n)$ in $\mathbf{E}_{W_1}[p_{12}]$ and the second-order term $\Theta(n \varepsilon_n^{2\alpha})$ in $\log(1 - \mathbf{E}_{W_1}[p_{12}])$. Consequently, the unrestricted asymptotic equivalence fails—even under the no-dust assumptions $\varepsilon_n \downarrow 0$ and $\varepsilon_n^\alpha n / \log n \to \infty$—when $\alpha = 1/2$ and $\varepsilon_n = n^{-1/2}$ (where the ratio tends to `0`). Both downstream conclusions of Proposition 4 ($\mathbf{P}(N_0 = 0) \to 1$ when $\varepsilon_n \downarrow 0$ with $\varepsilon_n^\alpha n / \log n \to \infty$, and $\mathbf{E}[N_0]/n \to \mathbf{E}[e^{-\Gamma(1-\alpha) W_1^\alpha}]$ at $\varepsilon_n = n^{-1/\alpha}$) hold unconditionally as stated (`Papers.arxiv_2212_08462.proposition3_no_dust` and `Papers.arxiv_2212_08462.proposition3_critical_isolated_fraction`).
- **Counterexample & sharp repair (standard Lean axioms)**:
  - `Papers.arxiv_2212_08462.proposition3_expected_isolated_counterexample_nodust` and `Papers.arxiv_2212_08462.proposition3_expected_isolated_false`: disprove the general asymptotic formula (even under $\varepsilon_n > 0$, $\varepsilon_n \to 0$, and $\varepsilon_n^\alpha n / \log n \to \infty$) using $\alpha = 1/2$, $\varepsilon_n = n^{-1/2}$.
  - `Papers.arxiv_2212_08462.proposition3_expected_isolated_repaired` and `Papers.arxiv_2212_08462.proposition3_expected_isolated_repaired_log_window`: establish the sharp asymptotic equivalence whenever $n \varepsilon_n \to 0$ and $n \varepsilon_n^{2\alpha} \to 0$, and in particular whenever $\varepsilon_n \le C (\log n / n)^{1/\alpha}$ (covering both the $(\log n / n)^{1/\alpha}$ crossover window and $\varepsilon_n = n^{-1/\alpha}$).
