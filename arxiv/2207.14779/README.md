# Formalization of `arXiv:2207.14779v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Markov Chain-based Policies for Multi-stage Stochastic Integer Linear
Programming with an Application to Disaster Relief Logistics* (`arXiv:2207.14779v2`, submitted
2022-07-29, updated 2023-05-10) by Margarita P. Castro, Merve Bodur, and Yongjia Song, verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the eight mathematical discrepancies identified in the compiled LaTeX source of
`arXiv:2207.14779v2` (*Markov Chain-based Policies for Multi-stage Stochastic Integer Linear
Programming with an Application to Disaster Relief Logistics* by Margarita P. Castro, Merve Bodur,
and Yongjia Song), together with their repaired Lean 4 definitions and compiling counterexamples.
Every counterexample satisfies all standing assumptions of the paper on genuine scenario-tree,
Markov chain, stochastic matrix, or HDR problem instances.

### 1. SDDP Benders Cut Formula Omitting Local-Copy and Child-Cut Dual Terms

- **Source location**: `sec-methodology.tex`, Section 3.1.2 (`arXiv:2207.14779v2`).
- **Note**: For a child subproblem $\sigma' = \sigma(n') \in \mathcal{C}^S(\sigma)$ with parent
  node $n$ and subproblem $\sigma = \sigma(n)$, let $\pi^{x}$ and $\pi^{\mathrm{all}}$ denote the
  dual multipliers of the continuous state-transition constraint and the full coupling constraint of
  the SDDP subproblem, respectively. The displayed SDDP cut coefficients print
  $$
  \alpha_{\sigma'} = {\pi^{x}}^\top F_{\sigma'} + {\pi^{\mathrm{all}}}^\top A_{\sigma'}, \qquad
  \beta_{\sigma'} = {\pi^{\mathrm{all}}}^\top B_{\sigma'}, \qquad
  \gamma_{\sigma'} = \hat{Q}^A_{\sigma'} - \bigl(\alpha_{\sigma'}^\top \hat{x}_\sigma + \beta_{\sigma'}^\top \hat{\zeta}_{\phi_{t-1}(\sigma)}\bigr),
  $$
  omitting the dual sensitivity $-D_{\sigma'}^\top \pi^{\mathrm{all}}$ with respect to the
  current-stage local-copy variable $\zeta_{\phi_t(n')}$ appearing in the full coupling constraint
  as well as the propagated child-cut dual multipliers $\sum_{\sigma''} \sum_i \eta_{\sigma'', i} \beta_{\sigma'', i}$
  on $\zeta$.
- **Amended formalization**: `Papers.arxiv_2207_14779.repairedSDDPCut`, proved valid across all
  policy-graph parent subproblems in `MSILP.isSDDPSubproblemCut_repairedSDDPCut` and tight under
  primal optimality in `MSILP.exists_tight_repairedSDDPCut_of_primalOptimal`
  (`Papers/arxiv_2207_14779/SDDPBounding.lean`).
- **Counterexample**: `Papers.arxiv_2207_14779.exists_printedSDDPCut_invalid`
  (`Papers/arxiv_2207_14779/SDDPSubproblems.lean`) exhibits a valid two-stage `MarkovScenarioTree`
  instance (`twoStageMarkovTree`) with `IsMarkovStageData`, $B_1 = 0$, $D_1 \neq 0$, and dual
  optimal multipliers at $\hat{z}^A = 0$ where `printedSDDPCut` strictly overestimates
  `aggParentCostToGo` at binary $z^A = 1$, failing both `MSILP.IsSDDPSubproblemCut` and
  `Optimization.IsBendersCut`.

### 2. Two-Stage LDR State-Transition Constraint Missing Right-Hand Side $f_n$

- **Source location**: `sec-methodology.tex`, Section 3.2.2, continuous state-transition constraint
  of `(P^L)` (`arXiv:2207.14779v2`).
- **Note**: In model `(P^L)`, the first-stage LDR constraint replacing the continuous
  state-transition constraint prints
  $$
  J_n \mu_{t(n)}^\top \xi^{t(n)}_n \geq F_n \mu_{t(a(n))}^\top \xi^{t(a(n))}_{a(n)}, \quad \forall n \in \mathcal{N} \setminus \{\mathsf{r}\},
  $$
  omitting the $+ f_n$ term from the original continuous state-transition constraint
  ($J_n x_n \geq F_n x_{a(n)} + f_n$).
- **Amended formalization**: `Papers.arxiv_2207_14779.MSILP.IsLDRFirstStageFeasible`
  (`Papers/arxiv_2207_14779/TwoStageLDR.lean`) enforces $J_n x_n(\mu) \geq F_n x_{a(n)}(\mu) + f_n$,
  yielding exact equivalence with `(P^A)` restriction in
  `MSILP.isLDRExtensiveFeasible_iff_isAggExtensiveFeasible` and the primal bound
  `MSILP.aggRootVal_le_ldrRootVal`.
- **Counterexample**: `Papers.arxiv_2207_14779.exists_printedLDR_infeasible_for_aggMSILP`
  (`Papers/arxiv_2207_14779/TwoStageLDR.lean`) constructs a two-stage `MarkovScenarioTree` MSILP
  with $f_n > 0$ where a feasible solution of the printed `(P^L)` (`IsPrintedLDRFirstStageFeasible`)
  violates `(P^A)` feasibility (`¬ IsAggExtensiveFeasible`) and satisfies
  `printedLDRRootVal < aggRootVal`.

### 3. Non-Invariance of `LDR-T` and `LDR-M` Recourse Values Under $\sigma(n) = \sigma(n')$

- **Source location**: `sec-methodology.tex`, Section 3.2.2 (`arXiv:2207.14779v2`).
- **Note**: The text asserts that for `LDR-T` and `LDR-M`, two nodes $n, n' \in \mathcal{N}_t$
  with the same SDDP policy-graph key $\sigma(n) = \sigma(n') = (t, m_t(n), \phi_t(n))$ have the
  same cost-to-go function `ldrNodeVal`. However, the node recourse constraint in `(P^L)`
  depends on $A_n x_{a(n)}(\mu)$ and $B_n z^A_{\phi_{t-1}(a(n))}$; at stage $t \geq 3$ under
  `MA` (or `HN`/`PM`), two nodes with $\sigma(n) = \sigma(n')$ can have distinct parent MC states
  $m_{t-1}(a(n)) \neq m_{t-1}(a(n'))$ or distinct parent aggregated indices $\phi_{t-1}(a(n)) \neq
  \phi_{t-1}(a(n'))$.
- **Amended formalization**: `Papers.arxiv_2207_14779.MSILP.ldrNodeVal_eq_of_sddpKey_and_parent`
  (`Papers/arxiv_2207_14779/SDDPSubproblems.lean`) provides the sharp sufficient condition requiring
  parent agreement whenever $A_{n_1} \neq 0$ or $B_{n_1} \neq 0$.
- **Counterexample**:
  `Papers.arxiv_2207_14779.exists_ldrT_ldrM_mismatch_of_same_sddpSubproblemKey`
  (`Papers/arxiv_2207_14779/SDDPSubproblems.lean`) constructs an `IsMarkovStageData` instance on
  the 4-stage `example1MarkovTree` under `MA` where stage-3 nodes `trajLDD` and `trajLLD` satisfy
  `sddpSubproblemKey M M.maAgg trajLDD = sddpSubproblemKey M M.maAgg trajLLD`, yet have strictly
  different `ldrNodeVal` under both `LDR-T` and `LDR-M` because their parents `trajLD` and
  `trajLL` have distinct MC states.

### 4. Appendix B Hybrid Benders Cut Formula Omissions for `2SLDR`

- **Source location**: `sec-appendix.tex`, Appendix B (`arXiv:2207.14779v2`).
- **Note**: The displayed Benders cut coefficients for `(t, m)` in Appendix B print
  $\alpha^L_m = \sum_{n \in \mathcal{N}_t(m)} p_n {\pi^n}^\top A_n$, omit the current-node terms
  $-C_n x_n(\mu)$ and $-D_n z^A_{\phi_t(n)}$ from the subproblem right-hand side, and evaluate
  $(\pi^n{}^\top A_n)^\top \hat{\mu}_{t(n)-1}$ directly against a stage vector $\hat{\mu}_{t(n)-1}$
  rather than contracting duals against the realization vectors $\xi^{t(n)}_n$ and
  $\xi^{t(n)-1}_{a(n)}$ in $x_n(\mu)$ and $x_{a(n)}(\mu)$.
- **Amended formalization**: `Papers.arxiv_2207_14779.ldrRepairedCut` (via `ldrCutAlpha`,
  `ldrCutBeta`, `ldrCutGamma`), proved valid in `isBendersCut_ldrRepairedCut` and tight in
  `exists_tight_ldrRepairedCut_of_primalOptimal` (`Papers/arxiv_2207_14779/TwoStageLDRBenders.lean`).
- **Counterexample**: `Papers.arxiv_2207_14779.exists_printedAppendixALDRCut_invalid`
  (`Papers/arxiv_2207_14779/TwoStageLDRBenders.lean`) constructs a two-stage instance with
  relatively complete recourse and primal-dual optimal multipliers at $(\hat{\mu}, 0)$ where
  `printedAppendixALDRCut` fails `Optimization.IsBendersCut`.

### 5. Printed $6 \times 6$ Hurricane Intensity Transition Matrix Non-Stochasticity

- **Source location**: `sec-appendix.tex`, Appendix D.2 (`arXiv:2207.14779v2`).
- **Note**: The displayed $6 \times 6$ hurricane intensity transition matrix $P$ contains
  two non-tridiagonal entries $P_{1,4} = 0.6$ and $P_{4,1} = 1$, causing row `1` to sum to
  `1.6` ($8/5$) and row `4` to sum to `2.0`.
- **Amended formalization**: `Papers.arxiv_2207_14779.hurricaneIntensityMatrix` sets the two
  off-tridiagonal entries $(1, 4)$ and $(4, 1)$ to `0` while matching the printed matrix elsewhere
  (`hurricaneIntensityMatrix_eq_printed_off_typos`), and is proved row-stochastic in
  `hurricaneIntensityMatrix_mem_rowStochastic` (`Papers/arxiv_2207_14779/HurricaneGrid.lean`).
- **Counterexample**: `Papers.arxiv_2207_14779.printedHurricaneIntensityMatrix_row_one_sum`,
  `printedHurricaneIntensityMatrix_row_four_sum`, and
  `printedHurricaneIntensityMatrix_notMem_rowStochastic`
  (`Papers/arxiv_2207_14779/HurricaneGrid.lean`).

### 6. Aggregated `(HDR^A)` Objective Missing Node Probabilities $p_n$ on Modality Costs

- **Source location**: `sec-appendix.tex`, Appendix C, objective of `(HDR^A)`
  (`arXiv:2207.14779v2`).
- **Note**: In the objective of `(HDR^A)`, the relocated contingency-modality cost sum is
  printed as $\sum_{n \in \mathcal{N}} \sum_{\ell \in \mathcal{L}} z^A_{\phi_t(n)\ell} c_\ell$
  without the node occurrence probability weights $p_n$. When $\phi$ is `FH` (injective on nodes),
  the unweighted objective charges $\sum_n \sum_\ell z_{n\ell} c_\ell$ instead of the expected
  cost $\sum_n p_n \sum_\ell z_{n\ell} c_\ell$ of `(HDR)`.
- **Amended formalization**: `Papers.arxiv_2207_14779.HDRProgram.repairedHDRAggObj` and
  `repairedHDRAggVal` include the weights $p_n$ (`Papers/arxiv_2207_14779/DisasterReliefAggregated.lean`),
  restoring exact equivalence with `H.toMSILP.aggRootVal` and `(HDR)` under `FH`
  (`HDRProgram.repairedHDRAggVal_chain` in `Papers/arxiv_2207_14779/DisasterReliefReduced.lean`).
- **Counterexample**: `Papers.arxiv_2207_14779.exists_printedHDRAgg_prob_mismatch`
  (`Papers/arxiv_2207_14779/DisasterReliefAggregated.lean`) builds a nonnegative two-stage
  `HDRProgram` on `twoStageMarkovTree` under `FH` where `hdrNestedRootVal < printedUnweightedHDRAggVal`
  ($2 < 3$).

### 7. Aggregated `(HDR^A)` Capacity Constraint Omitting One-Leg Modality Delay

- **Source location**: `sec-appendix.tex`, Appendix C, non-root production capacity constraint of
  `(HDR^A)` (`arXiv:2207.14779v2`).
- **Note**: The non-root production upper bound in `(HDR^A)` prints
  $v_j \leq C_j + \sum_{n' \in \mathcal{P}(n)} \sum_{\ell \in \mathcal{L}} K_{j\ell} z^A_{\phi_t(n')\ell}$.
  Because Section 2.1 defines $\mathcal{P}(n)$ to include $n$ itself, summing over
  $\mathcal{P}(n)$ omits the one-leg delay specified in Section 4.1 (the capacity-update constraint
  of `(HDR)`), allowing an activation at node $n$ to expand capacity immediately at node $n$.
- **Amended formalization**: `HDRProgram.unrolledCapacityReal` and
  `HDRProgram.IsRepairedHDRAggNodeFeasible` sum strictly over
  $\mathcal{P}(n) \setminus \{n\}$ (`(T.pathNodes n).erase n`), proved equivalent to the
  Section 4.1 capacity-update constraint in `HDRProgram.xCap_eq_unrolledCapacity`
  (`Papers/arxiv_2207_14779/DisasterReliefAggregated.lean`).
- **Counterexample**: `Papers.arxiv_2207_14779.exists_printedHDRAgg_capacity_delay_invalid`
  (`Papers/arxiv_2207_14779/DisasterReliefAggregated.lean`) exhibits a nonnegative two-stage
  `HDRProgram` under `FH` where `printedZeroDelayHDRAggVal < hdrNestedRootVal` ($2 < 4$).

### 8. Demand-Basis `LDR-TH` and `LDR-T` Index Swaps

- **Source location**: `sec-application.tex`, Section 4.3 (`arXiv:2207.14779v2`).
- **Note**: In the two-stage LDR formulas for inventory variables $x^I_{nj}$, the printed
  display for `LDR-TH` writes
  $$
  x^I_{nj} = \sum_{n' \in \mathcal{P}(n)} \sum_{i \in \mathcal{I}} \mu_{t(n') t j i} d_{n i},
  $$
  using $d_{ni}$ instead of the ancestor demand $d_{n'i}$ inside the sum over $n' \in \mathcal{P}(n)$,
  and the display for `LDR-T` writes $\sum_{i \in \mathcal{I}} \mu_{t(n) j i} d_{n' i}$ with an
  unbound node index $n'$ instead of $d_{ni}$. Because $d_{ni}$ is independent of $n'$, the
  printed `LDR-TH` rule collapses identically to `LDR-T` for every HDR instance and aggregation.
- **Amended formalization**: `HDRProgram.evalHDRDemandTH` (using $d_{n'i}$) and
  `HDRProgram.evalHDRDemandT` (using $d_{ni}$), proved linearly equivalent to canonical
  `evalLDRTH H.hdrDemandData` and `evalLDRT H.hdrDemandData` in
  `HDRProgram.evalHDRDemandTH_eq_evalLDRTH` and `HDRProgram.evalHDRDemandT_eq_evalLDRT`
  (`Papers/arxiv_2207_14779/DisasterReliefLDR.lean`).
- **Counterexample**: `HDRProgram.printedHDRDemandTH_ldrRootVal_eq_ldrT` proves that the printed
  `LDR-TH` rule `evalPrintedHDRDemandTH` has identical optimal value to `LDR-T` on every HDR
  instance, and `exists_repairedHDRDemandTH_lt_printed` (`Papers/arxiv_2207_14779/DisasterReliefLDR.lean`)
  constructs a nonnegative 3-stage `MarkovScenarioTree` HDR instance where repaired `LDR-TH`
  achieves `0` cost while printed `LDR-TH` incurs cost at least `5` ($0 < 5$).

## Source & Attribution

- **Title**: *Markov Chain-based Policies for Multi-stage Stochastic Integer Linear Programming with an Application to Disaster Relief Logistics*
- **Author(s)**: Margarita P. Castro, Merve Bodur, Yongjia Song
- **Copyright**: Copyright © 2022 Margarita P. Castro, Merve Bodur, Yongjia Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14779 (`arXiv:2207.14779v2`); arXiv math.OC (2022, updated 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope covered**:
  - **Sections 2.1, 2.3, 2.4, 2.5**: finite scenario trees (`ScenarioTree`), mixed-integer
    multi-stage stochastic linear programs `(P)` (`MSILP`), partially extended formulation
    `(P^R)`, Markov chain scenario trees (`MarkovScenarioTree`, including `ofRowStochastic`),
    Table 1 linear history transformations (`HN`, `MA`, `MM`, `PM`, `FH`), aggregated model
    `(P^A)`, optimal-value monotonicity chain $Q_{\mathsf{r}} = Q^R_{\mathsf{r}} = Q^A_{\mathsf{r}}(\mathrm{FH}) \le Q^A_{\mathsf{r}}(\mathrm{MM}) \le Q^A_{\mathsf{r}}(\mathrm{PM}) \le Q^A_{\mathsf{r}}(\mathrm{MA}) \le Q^A_{\mathsf{r}}(\mathrm{HN})$,
    joint convexity of continuous cost-to-go functions, and the 4-stage Light/Dark strict
    suboptimality separation (`Example 2.1` / `Figure 1`: $-7/8 < -3/4 < -1/2 < 0$).
  - **Sections 3.1–3.2 & Appendix B**: SDDP policy graphs (`Example 3.1` / `Figure 2`), local-copy
    SDDP subproblems (`Example 3.2` / `Figure 3`), repaired Benders optimality and Farkas feasibility
    cuts, multi-cut SDDP master problem, `S-LB`/`S-UB` bounds and exactness, Table 2
    `2SLDR` formulations (`LDR-TH`, `LDR-T`, `LDR-M`) and pairwise separations, and Appendix B
    hybrid MC-aggregated Benders decomposition.
  - **Sections 4.1–4.3 & Appendices C–D**: Hurricane Disaster Relief logistics model `(HDR)`,
    relatively complete recourse, one-leg modality delay unrolling and reduced `(HDR^A)` embedding
    via `toReducedAggMSILP` (Appendix C), demand-basis `2SLDR` variants and loss of relatively
    complete recourse, planar sea/land grid geometry (`Figure 4`, Appendix D.1), tridiagonal
    Pacheco–Batta hurricane intensity and movement Markov chains (Appendix D.2), Euclidean shelter
    demand (Appendix D.3), $16$-option contingency modalities (Appendix D.4), and a multi-stage
    `hurricaneStudyMarkovTree` joint non-vacuity verification.
  - **Sections 5.2 & 5.4**: exact definitions, monotonicity, and gap-overestimation theorems for the
    `% Gain over HN` and `S-LB`/`S-UB` optimality gap metrics (`gainOverHN`, `gainOverHN_chain`,
    `relativeOptimalityGap_le_of_sddpLowerBound`).
- **Source discrepancies**: Eight statement discrepancies in `arXiv:2207.14779v2` are repaired and
  accompanied by compiling counterexamples in `## Formalization Notes`.
- **Non-theorem empirical content**: Tables 3–8, Figure 5, and Appendices E–G report empirical CPLEX
  solver runtimes and randomized synthetic grid statistics rather than formal mathematical theorems,
  and are accordingly outside the scope of theorem proving beyond the formal benchmark metric
  definitions and multi-stage HDR instantiation above.

## Module Map

All modules reside strictly inside `namespace Papers.arxiv_2207_14779` and are re-exported by
[Papers/arxiv_2207_14779.lean](Papers/arxiv_2207_14779/):

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `ExtendedRealInf` | Sec. 2.1, 2.3, 2.5 conventions | `upperAdd` / `upperSum` on `EReal` and exact `sInf` distributivity |
| `ScenarioTree` | Sec. 2.1, 2.3 (`P`, `P^R`) | `ScenarioTree`, `MSILP`, nested-extensive equivalence, joint convexity |
| `AggregatedMSILP` | Sec. 2.5 (`P^A`) | Probability-weight bridges, `StageAggregation`, `(P^A)` equivalence & monotonicity |
| `MarkovScenarioTree` | Sec. 2.4 | `MarkovScenarioTree`, `ofRowStochastic`, `TrajNode`, `mcHistoryVec` |
| `MarkovAggregation` | Sec. 2.4 Table 1, Sec. 2.5 | `HN`/`MA`/`MM`/`PM`/`FH` matrices, equivalence criteria, value chain |
| `MarkovExamples` | Sec. 2.4–2.5 Ex. 2.1, Fig. 1 | 4-stage Light/Dark tree (`15` nodes) and strict suboptimality chain |
| `SDDPBranchCut` | Sec. 3.1.1 Ex. 3.1, Fig. 2 | `IsMarkovStageData`, SDDP policy graphs, subproblem counts |
| `SDDPSubproblems` | Sec. 3.1.1–3.1.2, 3.2.2 Ex. 3.2 | Parent-separated Bellman invariance, local-copy subproblems, printed-cut & `LDR-T`/`M` formalization notes |
| `SDDPBounding` | Sec. 3.1.2–3.1.3, 5.2, 5.4 | Repaired SDDP Benders/Farkas cuts, `S-LB`/`S-UB` bounds, metrics |
| `TwoStageLDR` | Sec. 3.2, Table 2 | `StageRandomData`, `LDR-TH`/`T`/`M`, missing-$f_n$ state-constraint formalization note, incomparability |
| `TwoStageLDRBenders` | Appendix B | Hybrid MC-aggregated Benders cuts, Farkas cuts, printed-cut formalization note |
| `HurricaneGrid` | Appendix D.1–D.4, Fig. 4 | Sea/land grid cells, cone, intensity/movement MC, demand & modalities |
| `DisasterReliefModel` | Sec. 4.1 | Multi-stage `(HDR)` model, `MSILP` embedding, relatively complete recourse |
| `DisasterReliefAggregated` | Appendix C (Sec. 4.2) | One-leg delay capacity unrolling, repaired `(HDR^A)`, two formalization notes witnesses |
| `DisasterReliefReduced` | Sec. 4.2–4.3, App. C | Canonical `toReducedAggMSILP` embedding, Table 1 chain, `2SLDR` API |
| `DisasterReliefLDR` | Sec. 4.3, App. D | Demand-basis `2SLDR`, printed `LDR-TH` collapse, recourse loss, joint non-vacuity |

## Canonical Shared Dependencies

- `Mathlib.LinearAlgebra.Matrix.Stochastic` (`Matrix.rowStochastic`)
- `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace ℝ (Fin 2)`, `dist`)
- `Mathlib.Analysis.Convex.Function`, `Mathlib.Data.EReal.BigOperators`
- `PaperLib.Optimization.StochasticProgramming.Basic` (`Optimization.IsProbWeights`)
- `PaperLib.Optimization.Benders.Basic` (`Optimization.IsBendersCut`, `IsBendersCutFamily`,
  `BendersMasterFeasible`, `bendersMasterLowerBound`, `benders_exact_of_tight_cut`,
  `relativeOptimalityGap`)
- `PaperLib.Optimization.LinearProgramming.UnrestrictedDual`
  (`LinearProgramming.IsUnrestrictedIneqPrimalFeasible`, `IsUnrestrictedIneqDualFeasible`,
  `exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal`)
- `PaperLib.Optimization.IntegerProgramming.Basic` (`Matrix.exists_mulVec_le_iff_not_exists_dual`)
- `PaperLib.Optimization.IntegerProgramming.BlockFixing` (`Optimization.IsBinary`,
  `Optimization.IsBinaryVec`)
