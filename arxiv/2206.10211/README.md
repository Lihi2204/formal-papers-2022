# FEAT: Fair Coordinated Iterative Water-Filling Algorithm

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Majed Haddad, Piotr Wiecek, Oussama Habachi, Samir M. Perlaza, and Shahid M. Shah, *FEAT: Fair Coordinated Iterative Water-Filling Algorithm*, `arXiv:2206.10211v2` (`cs.IT`, `cs.GT`, `math.IT`, 2022), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *FEAT: Fair Coordinated Iterative Water-Filling Algorithm*
- **Author(s)**: Majed Haddad, Piotr Wiecek, Oussama Habachi, Samir M. Perlaza, Shahid M. Shah
- **Copyright**: Copyright © 2022 Majed Haddad, Piotr Wiecek, Oussama Habachi, Samir M. Perlaza, Shahid M. Shah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.10211 (`arXiv:2206.10211v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This `README.md` file and the accompanying Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **First-iteration threshold (`featAlphaLow` $\underline{\alpha}_1$ vs. `featAlphaLast` $\alpha^*_1$)**:
  - In Phase A of `Algorithm 1`, the bisection loop maintains a guaranteed feasible lower bound $\underline{\alpha}$ (`featAlphaLow`) and tests midpoints $\alpha^*$ (`featAlphaLast` at termination). Because the final midpoint $\alpha^*_1$ may fail the feasibility check (`featTryThreshold = none`), the carrier-quality guarantee (`feat_iter1_carrier_quality`) holds for $\underline{\alpha}_1 \le \alpha^*_1$, whereas both `Proposition 2(a)` and `Proposition 2(c)` (even with the $\ln 2$ normalization repair) fail on concrete $N = 2, K = 2$ instances when evaluated at `featAlphaLast` (formalized in `Papers.arxiv_2206_10211.prop_algo_properties_a_featAlphaLast_counterexample` and `Papers.arxiv_2206_10211.prop_algo_properties_c_featAlphaLast_counterexample` in `Papers/arxiv_2206_10211/Errata.lean`). Accordingly, `Proposition 2(a)–(c)` (`prop_algo_properties_a`, `prop_algo_properties_b`, `prop_algo_properties_c`, and their `*_featAlphaLow` specializations) are stated for $0 < \alpha \le \underline{\alpha}_1$ and instantiated at `featAlphaLow`.

- **`Proposition 2(c)` (`arxiv.tex:396–397, 456–461`, `arXiv:2206.10211v2`)**:
  - **Source statement**: For an output $(\mathcal{L}_1, \dots, \mathcal{L}_N)$ of `FEAT` with subset water-filling strategies $\mathbf{p} = (p_1, \dots, p_N)$ and first-iteration threshold $\alpha^*_1$, Proposition 2(c) writes
    $$\frac{\max_{i \in \{1,\dots,N\}} u_i(\mathbf{p})}{\min_{i \in \{1,\dots,N\}} u_i(\mathbf{p})} \le \frac{\Theta_{\max}}{\sigma^2 \log_2\left(1 + \frac{\alpha^*_1 \Theta_{\min}}{\sigma^2}\right)},$$
    where $u_i(\mathbf{p}) = \sum_{k=1}^K \log_2(1 + \mathrm{SINR}_i^k(\mathbf{p}))$, $\Theta_{\max} = \max_i \max_k \overline{P}_i g_i^k$, and $\Theta_{\min} = \min_i \max_k \overline{P}_i g_i^k$.
  - **Constant-factor discrepancy**: At `arxiv.tex:458`, the proof bounds $\log_2(1 + x)$ above by $x$ for $x = p_i^{\mathrm{WF},k} g_i^k / \sigma^2 > 0$. Because $\log_2(1 + x) = \ln(1 + x) / \ln 2 < x / \ln 2$ with $\ln 2 \approx 0.6931 < 1$, $\log_2(1 + x)$ exceeds $x$ for $0 < x < 1$. Thus the numerator upper bound requires the $\ln 2$ base-conversion factor, i.e., $\Theta_{\max} / (\sigma^2 \ln 2)$, without which the right-hand side can drop strictly below $1$ even when all users have identical positive utilities.
  - **Counterexample**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2206_10211.prop_algo_properties_c_unscaled_counterexample` (`Papers/arxiv_2206_10211/Errata.lean`) on the symmetric $N = 2, K = 2$ instance with $g_i^k = 1$, $\overline{P}_i = 1/5$, $\sigma^2 = 1$, $\delta = 1/4$, and $\beta = 1/2$. All standing and local hypotheses of Proposition 2(c) hold (also confirming non-vacuity of the joint hypotheses), `FEAT` assigns one carrier per user with $u_1(\mathbf{p}) = u_2(\mathbf{p}) = \log_2(6/5) > 0$, and $\underline{\alpha}_1 \ge 3/4$, yielding
    $$\frac{\max_{i} u_i(\mathbf{p})}{\min_{i} u_i(\mathbf{p})} = 1 > \frac{1/5}{\log_2(1 + \underline{\alpha}_1 / 5)} \ge \frac{\Theta_{\max}}{\sigma^2 \log_2\left(1 + \frac{\underline{\alpha}_1 \Theta_{\min}}{\sigma^2}\right)}$$
    since $(23/20)^5 > 2$ implies $\log_2(1 + \underline{\alpha}_1 / 5) \ge \log_2(23/20) > 1/5$.
  - **Sharp repair**: Including the $\ln 2$ factor in the denominator gives the sharp valid bound
    $$\frac{\max_{i \in \{1,\dots,N\}} u_i(\mathbf{p})}{\min_{i \in \{1,\dots,N\}} u_i(\mathbf{p})} \le \frac{\Theta_{\max}}{\sigma^2 (\ln 2) \log_2\left(1 + \frac{\underline{\alpha}_1 \Theta_{\min}}{\sigma^2}\right)},$$
    formalized and proved under standard Lean axioms in `Papers.arxiv_2206_10211.prop_algo_properties_c` and `Papers.arxiv_2206_10211.prop_algo_properties_c_featAlphaLow` (`Papers/arxiv_2206_10211/Properties.lean`); no downstream results are omitted.

- **Section V Observation (c) (`arxiv.tex:288–289`) & Standing Assumptions**:
  - Formalized both as pointwise gain monotonicity on a fixed carrier subset (`subsetUtility_waterfilling_mono_gain`) and as top-$L$ carrier subset-selection optimality (`subsetUtility_waterfilling_le_of_inj`, `subsetUtility_waterfilling_top_carriers`) in `Papers/arxiv_2206_10211/DisjointCarrierGame.lean`.
  - Positivity ($g_n^k > 0, \overline{P}_n > 0, \sigma^2 > 0, \delta > 0$) and $1 \le N \le K$ assumptions implicit in Section V–VI of the paper (and necessary so every user receives at least one carrier to satisfy $\sum_k p_i^k = \overline{P}_i > 0$) are made explicit in `cor_dcwg_feat_ne` and `prop_algo_properties_a`–`c`.

- **`Proposition 3` Complexity (`arxiv.tex:487–493`)**:
  - `featTotalOps` (`featExecOps`) tracks the actual executed recursive operation counts along `featLoopExecOps`, summing `featPhaseAExecOps` (gain sorting plus executed `featBisectionAuxOps`/`assignSlotsOps`/`findEmptySlotOps` checks), `featPhaseBExecOps` (executed `bestCarrierOps` scans and marginal checks), and `featPhaseCExecOps` (subset rate evaluations, sorting, and filtering), proved $O(N K^2 \log(K))$ in `featTotalOps_le` and `prop_complexity_isBigO`.

## Module Map

All declarations live in `namespace Papers.arxiv_2206_10211` and build directly on `PaperLib.Optimization.Waterfilling` and `PaperLib.Optimization.GameTheory.Basic`.

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2206_10211/Defs.lean` | Sections II, III, V | `macUtility`, `socialWelfare`, `powerBudgetSet`, `subsetBudgetSet`, `IsMacWaterfilling`, `IsSubsetWaterfilling`, `IsMulEpsNashEquilibriumOn`, `IsDisjointCarrierNE` |
| `Papers/arxiv_2206_10211/WaterfillingGame.lean` | Sections III–IV (`Lemma 1`, Eq. `(7)`, `(10)`, `(16)`–`(20)`) | `isBestResponseOn_mac_iff_waterfilling`, `lemma_ne_eq_waterfilling`, `isNashEquilibriumOn_mac_iff_waterfilling`, `exists_nontrivial_mac_nash_equilibrium`, `sum_rate_chain_rule`, `sum_achievable_rate_le_sic`, `macUtility_le_sic_bound`, `existsUnique_isSubsetWaterfilling` |
| `Papers/arxiv_2206_10211/FeatPhaseA.lean` | Section V (`Algorithm 1`, Phase A) | `normGain`, `assignmentRatio`, `goodCarrierCount`, `featTryThreshold`, `featBisection`, `featBisection_steps_le`, `featBisection_perm_and_bounds`, `featBisection_invariant`, `featBisection_lo_pos`, `featTryThresholdOps`, `featPhaseAExecOps` |
| `Papers/arxiv_2206_10211/FeatPhaseBC.lean` | Section V (`Algorithm 1`, Phases B & C) | `bestCarrier`, `featPhaseB`, `featPhaseB_card`, `featPhaseB_disjoint`, `featPhaseB_progress`, `featPhaseB_iter1_quality`, `featPhaseC`, `featPhaseC_props`, `featPhaseBExecOps`, `featPhaseCExecOps` |
| `Papers/arxiv_2206_10211/FeatAlgorithm.lean` | Section V (`Algorithm 1` full execution) | `featRun`, `featCarriers`, `featAlphaLow`, `featAlphaLast`, `feat_outerSteps_le`, `feat_carriers_pairwiseDisjoint`, `feat_carriers_active_waterfilling`, `feat_unassigned_carriers_inactive`, `feat_iter1_carrier_quality`, `featExecOps` |
| `Papers/arxiv_2206_10211/DisjointCarrierGame.lean` | Sections V–VI (`Obs. (c)`, `Proposition 1`, `Corollary 1`) | `subsetUtility_waterfilling_mono_gain`, `subsetUtility_waterfilling_le_of_inj`, `subsetUtility_waterfilling_top_carriers`, `prop_dcwg_equilibria`, `cor_dcwg_feat_ne`, `exists_nontrivial_feat_dcwg_ne` |
| `Papers/arxiv_2206_10211/Properties.lean` | Section VI (`Propositions 2` & `3`) | `thetaMax`, `thetaMin`, `featOmega`, `featOmega_gt_one`, `prop_algo_properties_a`, `prop_algo_properties_b`, `prop_algo_properties_c`, `prop_algo_properties_a_featAlphaLow`, `prop_algo_properties_b_featAlphaLow`, `prop_algo_properties_c_featAlphaLow`, `exists_nontrivial_prop_algo_properties_witness`, `featTotalOps`, `featTotalOps_le`, `prop_complexity_isBigO` |
| `Papers/arxiv_2206_10211/Errata.lean` | Section VI (`Proposition 2` counterexamples) | `errataCounterexampleG`, `errataCounterexamplePbar`, `errataCounterexampleP`, `prop_algo_properties_c_unscaled_counterexample`, `prop_algo_properties_a_featAlphaLast_counterexample`, `prop_algo_properties_c_featAlphaLast_counterexample` |

## Scope

- Every mathematical definition, algorithm specification, lemma, proposition, and corollary compiled in `arxiv.tex` (`arXiv:2206.10211v2`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with explicit $N = 2, K = 2$ non-degenerate joint-hypothesis witness theorems (`exists_nontrivial_mac_nash_equilibrium`, `exists_nontrivial_feat_dcwg_ne`, `exists_nontrivial_prop_algo_properties_witness`).
- Section VII ("Numerical results", `fig/*.pdf`) presents empirical Monte Carlo simulation figures evaluating average spectral efficiency, energy efficiency, fairness, service probability, and deflection ratios; all mathematical statements and proofs of the paper are formalized above.
- `Proposition 2(c)` (`arxiv.tex:396`) omits a $\ln 2$ normalization factor in its denominator when converting from $\log_2$ to linear bounds, and `Proposition 2(a)–(c)` (`arxiv.tex:386–399`) reference the final midpoint $\alpha^*_1$ rather than the guaranteed feasible lower bound $\underline{\alpha}_1$; see `## Formalization Notes` above for the explicit counterexamples (`prop_algo_properties_c_unscaled_counterexample`, `prop_algo_properties_a_featAlphaLast_counterexample`, `prop_algo_properties_c_featAlphaLast_counterexample`) and the sharp repaired statements (`prop_algo_properties_a`–`c`, `*_featAlphaLow`).
