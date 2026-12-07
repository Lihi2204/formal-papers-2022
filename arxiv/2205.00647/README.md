# Formalization of `arXiv:2205.00647`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Maximal Dissent: a State-Dependent Way to Agree in Distributed Convex Optimization* by Ashwin Verma, Marcos M. Vasconcelos, Urbashi Mitra, and Behrouz Touri (`arXiv:2205.00647`, 2022-05-02).

## Source & Attribution

- **Title**: *Maximal Dissent: a State-Dependent Way to Agree in Distributed Convex Optimization*
- **Author(s)**: Ashwin Verma, Marcos M. Vasconcelos, Urbashi Mitra, Behrouz Touri
- **Copyright**: Copyright © 2022 Ashwin Verma, Marcos M. Vasconcelos, Urbashi Mitra, Behrouz Touri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00647 (`arXiv:2205.00647v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, lemmas, theorems, corollaries, and remarks in `arXiv:2205.00647` (`arxiv-version.tex`, `global-local.tex`, and `convergence_rate.tex`; the uncompiled file `local-global.tex` is excluded) are formalized inside `namespace Papers.arxiv_2205_00647` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectures.

Section 7 (`Numerical Examples`) presents empirical simulation plots and Section 8 (`Conclusions`) is prose commentary; neither contains mathematical theorem statements. Three minor statement-level discrepancies found in `convergence_rate.tex` are proved false as literally written via concrete counterexamples, sharply repaired, and proved in full; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Sections & Results |
| :--- | :--- |
| `Papers/arxiv_2205_00647.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2205_00647/ProblemAndLyapunov.lean` | §2 Problem Formulation (`eq:def_DistOpt_Problem`, `def:subgradient`, `asmpn:Nonempty_solution`, `asmpn:bounded_subgrad`, `eq:update_mat_1`, `asmpn:Step-Size`), §5 Lyapunov function & contracting matrices (`eq:Lyapunov`, `asmpn:doublystochastic`), Appendix C distances & Lyapunov drop (`def:distances`, `prop:rel_d`, `lemma:DecreaseLyapunov`) |
| `Papers/arxiv_2205_00647/AlgorithmsAndMaxEdge.lean` | §3 Consensus schemes (Randomized Gossip, Global Max-Gossip `eq:emax`, Local Max-Gossip `eq:max`/`eqn:rsxt`, Load-Balancing & Proposition 1 `prop:LBNecessity`), §4 Max-edge selection bounds (Proposition 2 `prop:LMLBContracting`) |
| `Papers/arxiv_2205_00647/SubgradientConvergence.lean` | Appendix D Robbins–Siegmund Theorem (`thm:R-S`) & Lemma 1 (`lemma:dist_from_mean`), §5 Lemma 2 (`lemma:iterate_decomp`), Appendix E Lemma 3 (`lemma:convex`), §5 Theorem 2 (`thm:main1`: almost-sure convergence of state-dependent subgradient methods) |
| `Papers/arxiv_2205_00647/ContractionProperty.lean` | §5 & Appendix C Theorem 1 (`thm:maxEdgeContraction`: contraction property), Remark on time-varying connected graphs, contraction corollaries for all four averaging schemes, Corollary 1 (`cor:ConvergenceExamples`) |
| `Papers/arxiv_2205_00647/ConvergenceRate.lean` | §6 Convergence Rate for `α(t) = 1 / √t`: Lemma 4 (`lemma:convergence_rate_x`), repaired Lemma 5 (`lemma:converge_f_xbar`), repaired Theorem 3 (`thm:convergence_rate_f`), and Corollary 2 (`cor:constantsRate`) |
| `Papers/arxiv_2205_00647/ErrataAndWitnesses.lean` | Formal counterexamples to the three literal discrepancies in `convergence_rate.tex` and non-degenerate joint non-vacuity witnesses on the 3-node path graph `P₃` in `ℝ²` |

## Key Theorems

- **Load-Balancing Characterization (`prop:LBNecessity`)**: `Papers.arxiv_2205_00647.loadBalancing_necessity` and `Papers.arxiv_2205_00647.loadBalancing_sufficiency`
- **Max-Edge Selection Bounds (`prop:LMLBContracting`)**: `Papers.arxiv_2205_00647.globalMaxGossip_maxEdge_condExp_ge`, `Papers.arxiv_2205_00647.localMaxGossip_maxEdge_condExp_ge`, `Papers.arxiv_2205_00647.randomizedGossip_maxEdge_condExp_ge`, and `Papers.arxiv_2205_00647.loadBalancing_maxEdge_condExp_ge`
- **Contraction Property (`thm:maxEdgeContraction`)**: `Papers.arxiv_2205_00647.maxEdgeContraction` (and `Papers.arxiv_2205_00647.maxEdgeContraction_timeVarying` for time-varying connected graphs)
- **Almost-Sure Convergence (`thm:main1`)**: `Papers.arxiv_2205_00647.ae_tendsto_optSet_of_contracting`
- **Algorithm Convergence Corollaries (`cor:ConvergenceExamples`)**: `Papers.arxiv_2205_00647.ae_tendsto_optSet_globalMaxGossip`, `Papers.arxiv_2205_00647.ae_tendsto_optSet_localMaxGossip`, `Papers.arxiv_2205_00647.ae_tendsto_optSet_loadBalancing`, and `Papers.arxiv_2205_00647.ae_tendsto_optSet_randomizedGossip`
- **Convergence Rate (`lemma:convergence_rate_x`, `lemma:converge_f_xbar`, `thm:convergence_rate_f`, `cor:constantsRate`)**: `Papers.arxiv_2205_00647.convergence_rate_consensus_error_sum`, `Papers.arxiv_2205_00647.convergence_rate_consensus_error_avg`, `Papers.arxiv_2205_00647.convergence_rate_mean_obj`, `Papers.arxiv_2205_00647.convergence_rate_agent_obj`, `Papers.arxiv_2205_00647.constantsRate_localMaxGossip`, `Papers.arxiv_2205_00647.constantsRate_globalMaxGossip`, `Papers.arxiv_2205_00647.constantsRate_loadBalancing`, and `Papers.arxiv_2205_00647.constantsRate_randomizedGossip_general`

## Formalization Notes

All discrepancies below refer to the compiled source of `arXiv:2205.00647` (2022-05-02): Ashwin Verma, Marcos M. Vasconcelos, Urbashi Mitra, and Behrouz Touri, *Maximal Dissent: a State-Dependent Way to Agree in Distributed Convex Optimization*. Each item is a minor, locally repairable discrepancy; every counterexample and repaired theorem is formally proved under standard Lean axioms.

### 1. Missing Exponent `2` on Initial Distance in `lemma:converge_f_xbar` and `thm:convergence_rate_f`

- **Location**: `convergence_rate.tex:75` and `convergence_rate.tex:115`, `arXiv:2205.00647`.
- **Literal Statement**: Both inequalities write the leading right-hand-side term as $\frac{n}{2} \frac{\|\bar{\mathbf{x}}(0) - \mathbf{w}^*\|}{\sqrt{t+1}}$ (exponent `1`).
- **Discrepancy**: The proof of `lemma:converge_f_xbar` (`convergence_rate.tex:83,90,103`) actually derives the squared initial distance $\frac{n}{2} \frac{\|\bar{\mathbf{x}}(0) - \mathbf{w}^*\|^2}{\sqrt{t+1}}$ (exponent `2`). As literally written with exponent `1`, both inequalities fail for large $\|\bar{\mathbf{x}}(0) - \mathbf{w}^*\|$.
- **Formal Counterexample**: `Papers.arxiv_2205_00647.counterexample_convergence_rate_exponent_one` (in `Papers/arxiv_2205_00647/ErrataAndWitnesses.lean`) constructs a 2-node system on `EuclideanSpace ℝ (Fin 1)` over the complete graph `K₂` with `f_i(w) = ‖w‖`, `L_i = 1`, `α(t) = 1 / √t`, Global Max-Gossip (`λ = 1 / 4`), `w* = 0`, and consensus initialization `X₀ = 100`, proving that all standing hypotheses hold while the literal exponent-1 right-hand sides of both `lemma:converge_f_xbar` and `thm:convergence_rate_f` are strictly smaller than the left-hand sides at `t = 1`.
- **Sharp Repair**: Replacing $\|\bar{\mathbf{x}}(0) - \mathbf{w}^*\|$ by $\|\bar{\mathbf{x}}(0) - \mathbf{w}^*\|^2$ (or $\mathbb{E}[\|\bar{\mathbf{x}}(0) - \mathbf{w}^*\|^2]$ for random initial states) restores both bounds, formalized as `Papers.arxiv_2205_00647.convergence_rate_mean_obj`, `Papers.arxiv_2205_00647.convergence_rate_mean_obj_det`, `Papers.arxiv_2205_00647.convergence_rate_agent_obj`, and `Papers.arxiv_2205_00647.convergence_rate_agent_obj_det` (`Papers/arxiv_2205_00647/ConvergenceRate.lean`).

### 2. Missing Factor of `2` in the Load-Balancing Rate Constant Bound (`cor:constantsRate`)

- **Location**: `convergence_rate.tex:149` and `convergence_rate.tex:154`, `arXiv:2205.00647`.
- **Literal Statement**: For Load-Balancing with $\delta = \frac{1}{2(n-1)^2}$ and $\lambda = 1 - \frac{2\delta}{(n-1)\mathrm{diam}(\mathcal{G})^2} = 1 - \frac{1}{(n-1)^3\mathrm{diam}(\mathcal{G})^2}$, the corollary states $K_1, K_2 = \frac{\sqrt{\lambda}}{1 - \sqrt{\lambda}} \le (n - 1)^3 \mathrm{diam}(\mathcal{G})^2$.
- **Discrepancy**: In the proof (`convergence_rate.tex:154`), the factor $\frac{1}{2}$ from $1 - \sqrt{\lambda} \ge \frac{1}{2}(1 - \lambda)$ was omitted for Load-Balancing, writing $1 - \sqrt{\lambda} \ge \frac{1}{(n-1)^3\mathrm{diam}(\mathcal{G})^2}$ instead of $\frac{1}{2(n-1)^3\mathrm{diam}(\mathcal{G})^2}$. In fact, for any connected graph with $n \ge 3$, $\frac{\sqrt{\lambda}}{1 - \sqrt{\lambda}} > (n - 1)^3 \mathrm{diam}(\mathcal{G})^2$.
- **Formal Counterexample**: `Papers.arxiv_2205_00647.counterexample_constantsRate_loadBalancing` (`Papers/arxiv_2205_00647/ErrataAndWitnesses.lean`) proves on `K₃` (`n = 3`, `diam = 1`, `λ = 7 / 8`) that `(3 - 1)^3 * 1^2 = 8 < rateConst (7 / 8)`.
- **Sharp Repair**: The bound with the restored factor of `2`, $\frac{\sqrt{\lambda}}{1 - \sqrt{\lambda}} \le 2(n - 1)^3 \mathrm{diam}(\mathcal{G})^2$, is proved as `Papers.arxiv_2205_00647.constantsRate_loadBalancing` (`Papers/arxiv_2205_00647/ConvergenceRate.lean`).

### 3. Missing Minimum Edge Probability Hypothesis in the Randomized Gossip Rate Constant Bound (`cor:constantsRate`)

- **Location**: `convergence_rate.tex:149` and `convergence_rate.tex:152`, `arXiv:2205.00647`.
- **Literal Statement**: For Randomized Gossip with $\delta = P_* / n$ ($P_* = \min_{\{i,j\}\in\mathcal{E}} P_{ij} > 0$) and $\lambda = 1 - \frac{2\delta}{(n-1)\mathrm{diam}(\mathcal{G})^2}$, the corollary states $K_1, K_2 = \frac{\sqrt{\lambda}}{1 - \sqrt{\lambda}} \le n^2 (n - 1) \mathrm{diam}(\mathcal{G})^2$ without constraining $P_*$.
- **Discrepancy**: Substituting $\delta = P_* / n$ into $1 - \sqrt{\lambda} \ge \frac{1}{2}(1 - \lambda) = \frac{\delta}{(n-1)\mathrm{diam}(\mathcal{G})^2}$ gives $\frac{\sqrt{\lambda}}{1 - \sqrt{\lambda}} \le \frac{n(n-1)\mathrm{diam}(\mathcal{G})^2}{P_*}$. The stated bound $n^2(n-1)\mathrm{diam}(\mathcal{G})^2$ holds when $P_* \ge 1/n$ (for example, uniform neighbor selection $P_{ij} = 1/\deg(i)$), but fails when $P_*$ is arbitrarily small.
- **Formal Counterexample**: `Papers.arxiv_2205_00647.counterexample_constantsRate_randomizedGossip` (`Papers/arxiv_2205_00647/ErrataAndWitnesses.lean`) constructs the 3-node path graph `P₃` (`n = 3`, `diam = 2`) with valid row-stochastic positive-on-edges probabilities `P 1 0 = 1 / 1000`, `P 1 2 = 999 / 1000`, `P 0 1 = P 2 1 = 1` (`P_* = 1 / 1000`), and proves `n^2 * (n - 1) * diam^2 = 72 < rateConst lam`.
- **Sharp Repair**: Both the general bound $\frac{\sqrt{\lambda}}{1 - \sqrt{\lambda}} \le \frac{n(n-1)\mathrm{diam}(\mathcal{G})^2}{P_*}$ and the conditional bound $n^2(n-1)\mathrm{diam}(\mathcal{G})^2$ under $P_* \ge 1/n$ are proved as `Papers.arxiv_2205_00647.constantsRate_randomizedGossip_general` and `Papers.arxiv_2205_00647.constantsRate_randomizedGossip_of_ge_inv` (`Papers/arxiv_2205_00647/ConvergenceRate.lean`).
