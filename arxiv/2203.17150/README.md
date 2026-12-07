# Online Learning for Traffic Routing under Unknown Preferences (`arXiv:2203.17150v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Online Learning for Traffic Routing under Unknown Preferences* by Devansh
Jalota, Karthik Gopalakrishnan, Navid Azizan, Ramesh Johari, and Marco Pavone
(`arXiv:2203.17150v1`, compiled source `Arxiv_March_2022.tex`).

## Scope

- **Formalized scope**: All mathematical sections and appendices of `arXiv:2203.17150v1` — Sections
  3.1–3.3, Sections 4.1–4.3, Appendix A, and Appendix B (including the 6-vertex, 7-edge network of
  Figure 9 in `countereg.png`). Section 5 reports empirical numerical experiments on the Sioux
  Falls transportation dataset and contains no mathematical propositions, lemmas, or theorems.
- **Namespace**: Every declaration in `Papers/arxiv_2203_17150/` resides inside
  `namespace Papers.arxiv_2203_17150`.
- **Amended statements**: Two compiled statements in `arXiv:2203.17150v1` (Theorem 3 in Section
  4.3 and Lemma 5 in Appendix B.2) require mathematical repairs relative to their literal printed
  text; both compiling counterexamples on genuine road networks and the corresponding sharp
  amended theorems are formalized and documented in `## Formalization Notes`.

## Shared Upstream Carriers

- **Directed networks & multi-commodity path flows** (`PaperLib.Combinatorics.Network.MultiCommodity`,
  `PaperLib.Combinatorics.Network.MinCostFlow`): `TauCeti.Assignment`, `TauCeti.ArrowWalk`,
  `TauCeti.SimplePath`, `TauCeti.simplePathFinset`, `TauCeti.walkCost`, `TauCeti.walkAssignment`,
  `TauCeti.assignmentCost`, `TauCeti.pathFlowToArc`, and `TauCeti.totalArcFlow`.
- **Linear programming strong duality** (`PaperLib.Optimization.LinearProgramming.StrongDuality`):
  `LinearProgramming.IsIneqPrimalFeasible`, `LinearProgramming.IsIneqDualFeasible`, and
  `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`.
- **Probability & i.i.d. stochastic processes** (`Mathlib.Probability.IdentDistrib`,
  `Mathlib.Probability.Independence.Basic`, `Mathlib.Probability.Independence.InfinitePi`):
  `MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`, `MeasureTheory.Integrable`,
  `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.iIndepFun`, and
  `ProbabilityTheory.IdentDistrib`.

## Module Structure & Source Mapping

| Module | Source section (`Arxiv_March_2022.tex`) | Principal formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2203_17150/NetworkModel.lean` | Sections 3.1–3.2 (pp. 4–6) | `RoadNetwork`, `pathCost`, `minUserCost`, `systemCost`, `IsLPFeasible`, `IsIPFeasible`, `IsIPOptimal`, `exists_isIPOptimal` |
| `Papers/arxiv_2203_17150/Equilibrium.lean` | Sections 3.1–3.2 (Def. 1, Thm. 1) | `IsEquilibrium` (Definition 1), `exists_isEquilibrium`, `IsMarketClearing`, `isIPOptimal_of_isMarketClearing` (**Theorem 1**), `exists_twoParallelEdge_isMarketClearing` |
| `Papers/arxiv_2203_17150/Duality.lean` | Section 4.1 (pp. 8–9) | `IsLPOptimal`, `dualLPObj`, `IsDualLPOptimal`, `dualLP_weak_duality`, `tollDualObj`, `IsTollDualOptimal`, `isDualLPOptimal_iff_isTollDualOptimal` |
| `Papers/arxiv_2203_17150/StrongDuality.lean` | Sections 4.1–4.2 (pp. 8–10) | `exists_lpOptimal_and_dualLPOptimal`, `exists_lpOptimal_and_tollDualOptimal`, `isNonAtomicEquilibrium_of_lpOptimal_and_dualOptimal`, `tollDualObj_subgradient` |
| `Papers/arxiv_2203_17150/OnlineModel.lean` | Sections 3.3 & 4.2 (Algorithm 1) | `TollingPolicy`, `algGradientDescent` (**Algorithm 1**), `canonicalEqChoice`, `policyToll`, `offlineOptCost`, `pathwiseRegret`, `pathwiseViolation`, `expectedRegret`, `expectedViolation` |
| `Papers/arxiv_2203_17150/SamplePathBounds.lean` | Section 4.3 & Appendix A | Sample-path **Lemmas 1–4** (`pathwiseRegret_le_of_nonneg_tolls`, `algGradientDescent_pathwiseRegret_le`, `algGradientDescent_pathwiseViolation_le`, `algGradientDescent_toll_le`) and **Theorem 2** (`algGradientDescent_pathwise_sqrt_bounds`) |
| `Papers/arxiv_2203_17150/StochasticBounds.lean` | Section 4.3 & Appendix A | Stochastic i.i.d. **Lemmas 1–3** (`expectedRegret_le_of_nonneg_tolls`, `algGradientDescent_expectedRegret_le`, `algGradientDescent_expectedViolation_le`), **Theorem 2** (`algGradientDescent_sqrt_regret_and_violation`), and `aemeasurable_algGradientDescent_of_measurable_selector` |
| `Papers/arxiv_2203_17150/RegretLowerBound.lean` | Section 4.3 (**Theorem 3**) | Concrete i.i.d. witness for Theorem 2 (`exists_iid_witness_algGradientDescent_sqrt_bounds`), formalization notes counterexamples (`algZeroToll_expectedRegret_le_zero`, `algCapacityPool_expectedRegret_le_zero`), ex-ante fluid benchmark (`exAnteFluidOptCost`, `fluidRegret`), and sharp repaired **Theorem 3** (`lb_fluidRegret_add_expectedViolation_ge`, `lb_fluidRegret_ge_of_zero_violation`, `exists_iid_fluidRegret_lower_bound`) |
| `Papers/arxiv_2203_17150/VCGMechanism.lean` | Appendix B & B.2 (**Lemma 5**) | `IsNoOutsideFeasible`, `IsNoOutsideOptimal`, `IsNoOutsideMarketClearing`, `vcgPayment`, `vcgPayment_nonneg`, `vcg_dominant_strategy_truthful`, sign counterexample (`exists_counterexample_printed_vcgPayment_sign`), and sharp repaired **Lemma 5** (`vcgPayment_eq_sum_latency_diff`) |
| `Papers/arxiv_2203_17150/VCGParallel.lean` | Appendix B.1 (**Theorem 4**) | `IsParallelGraph`, `parallelVCGFlow`, `parallelVCGTolls`, `parallelVCG_isNoOutsideMarketClearing`, `parallelVCG_isNoOutsideOptimal`, `parallelVCGTolls_eq_vcgPayment`, `parallelVCG_truthful_marketClearing_exists` (**Theorem 4**), `exists_parallel_threeUser_twoEdge_vcg_witness` |
| `Papers/arxiv_2203_17150/VCGCounterexample.lean` | Appendix B.2 (Figure 9 & **Lemma 6**) | `CounteregVertex`, `CounteregEdge`, `countereg_simplePath_cases`, `countereg_isNoOutsideOptimal_iff`, `countereg_vcgPayment_high`, `countereg_vcgPayment_low`, `countereg_not_isNoOutsideEquilibrium_of_vcg_tolls` (**Lemma 6**), `exists_countereg_figure7_instance` |

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing the compiled source
`Arxiv_March_2022.tex` (`arXiv:2203.17150v1`), together with the
compiling Lean 4 counterexamples and amended statements proved in `namespace Papers.arxiv_2203_17150`.

### 1. Theorem 3 (Section 4.3, `Arxiv_March_2022.tex` lines 455–469, `arXiv:2203.17150v1`)

- **Compiled statement & proof context**: Theorem 3 (lines 455–457) states that there exists an
  i.i.d. distribution $\mathcal{D}$ over user O-D pairs and values of time such that the regret of
  any online algorithm is $\Omega(\sqrt{T})$. Two subtle mismatches arise between this phrasing,
  the standing performance definitions in Section 3.3 (lines 285–308), and the calculation in the
  proof of Theorem 3 (lines 460–469):
  1. *Omitted capacity-violation condition*: Section 3.3 defines $R_T(\boldsymbol{\pi})$ without
     restricting cumulative capacity violation $V_T(\boldsymbol{\pi})$ (and notes on line 310 that
     setting zero tolls yields low regret at the expense of capacity violations). Without a bound
     on $V_T(\boldsymbol{\pi})$, the constant zero-toll policy $\boldsymbol{\tau}^{(t)} \equiv 0$
     achieves $R_T(\boldsymbol{\pi}) \le 0$ for every horizon $T$ on **every** road network and
     every i.i.d. distribution.
  2. *Per-period offline benchmark vs. ex-ante fluid benchmark*: Section 3.3 (line 286) defines
     $R_T(\boldsymbol{\pi})$ against the sum of per-period integer-program optima
     $\sum_{t=1}^T U^*(\mathbf{w}^t, \mathbf{v}^t)$, each subject to daily edge capacity $c_e = 1$.
     In contrast, the proof of Theorem 3 on lines 462–467 considers a 1-edge ($c_{e_1} = 1$,
     $l_{e_1} = 1$), 2-user network and compares an online algorithm respecting the $T$-period
     cumulative capacity budget $T$ against the ex-ante fluid allocation that routes **both**
     high-surplus users whenever they arrive (which satisfies $\mathbb{E}[x_t] = 1 \le c_{e_1}$ in
     expectation, matching the online linear programming lower-bound framework of Shamir and Srebro
     and Hazan and Kale cited on line 470, whereas the per-period optimum routes at most 1 user per
     day). Because an online policy can pool unused capacity from low-demand days onto high-demand
     days while maintaining zero cumulative violation $\sum_{t=1}^T x_t \le T$, on that 1-edge,
     2-user i.i.d. instance a privacy-preserving capacity-pooling policy achieves
     $V_T(\boldsymbol{\pi}) = 0$ and $R_T(\boldsymbol{\pi}) \le 0$ for every $T \ge 2$ relative to
     Section 3.3's per-period benchmark.
- **Compiling counterexamples** (`Papers/arxiv_2203_17150/RegretLowerBound.lean`):
  - `Papers.arxiv_2203_17150.algZeroToll_pathwiseRegret_le_zero` and
    `Papers.arxiv_2203_17150.algZeroToll_expectedRegret_le_zero` prove that on every finite
    `RoadNetwork` and every i.i.d. distribution with nonnegative values of time and outside-option
    costs, the zero-toll policy `algZeroToll` achieves nonpositive cumulative regret
    `expectedRegret ≤ 0` for all $T \in \mathbb{N}$ and arbitrary equilibrium tie-breaking.
  - `Papers.arxiv_2203_17150.algCapacityPool_expectedViolation_eq_zero` and
    `Papers.arxiv_2203_17150.algCapacityPool_expectedRegret_le_zero` prove on the 1-edge
    ($c = 1, l = 1$), 2-user ($\lambda = 2$, i.i.d. $v \in \{1, 3\}$ under `fairCoinSeq`) road
    network `lbNetwork` that the privacy-preserving policy `algCapacityPool T` achieves both
    `expectedViolation = 0` (`pathwiseViolation = 0` everywhere) and `expectedRegret ≤ 0` for all
    $T \ge 2$ and arbitrary equilibrium tie-breaking.
- **Amended theorem** (`Papers/arxiv_2203_17150/RegretLowerBound.lean`): Defining the ex-ante
  fluid benchmark `exAnteFluidOptCost` ($\sup_{\tau \ge 0} \mathbb{E}[L(\mathbf{w}^0, \mathbf{v}^0; \tau)]$)
  and `fluidRegret`, theorems `Papers.arxiv_2203_17150.lb_fluidRegret_add_expectedViolation_ge`,
  `Papers.arxiv_2203_17150.lb_max_fluidRegret_expectedViolation_ge`,
  `Papers.arxiv_2203_17150.lb_fluidRegret_ge_of_zero_violation`, and
  `Papers.arxiv_2203_17150.exists_iid_fluidRegret_lower_bound` prove on `(lbNetwork, lbLam,
  fairCoinSeq, lbOD, lbVoT)` that for **every** tolling policy $\boldsymbol{\pi}$, every horizon
  $T \in \mathbb{N}$, and every measurable equilibrium selector (with `canonicalEqChoice` as an
  explicit witness),
  $$\mathrm{fluidRegret}(\boldsymbol{\pi}, T) + \mathrm{expectedViolation}(\boldsymbol{\pi}, T) \ge \frac{\sqrt{T}}{2\sqrt{3}},$$
  so $\max(\mathrm{fluidRegret}(\boldsymbol{\pi}, T), \mathrm{expectedViolation}(\boldsymbol{\pi}, T)) \ge \frac{\sqrt{T}}{4\sqrt{3}}$, and any policy with zero expected cumulative violation satisfies $\mathrm{fluidRegret}(\boldsymbol{\pi}, T) \ge \frac{\sqrt{T}}{2\sqrt{3}}$.

### 2. Lemma 5 (Appendix B.2, `Arxiv_March_2022.tex` lines 1017–1032, `arXiv:2203.17150v1`)

- **Compiled statement & proof context**: In Appendix B.2, Lemma 5 (line 1018 and line 1029) states
  that in general road networks without an outside option, the VCG payment for user $u \in \mathcal{U}$
  is $p_u = \sum_{\bar{u} \in \mathcal{U} \setminus \{u\}} v_{\bar{u}} (l_{P^*_{\bar{u}}(\mathbf{v}_{-u})} - l_{P^*_{\bar{u}}(\mathbf{v})})$.
  In the proof on line 1024, the Clarke pivot payment is written as
  $p_u = -[U^*(\mathbf{v}_{-u}) - (U^*(\mathbf{v}) - v_u l_{P^*_u(\mathbf{v})})]$; expanding line
  1024 omits the outer minus sign, reversing the subtraction inside the sum. Because removing user
  $u$ weakly relaxes edge-capacity constraints for the remaining users, the system cost of the
  remaining users weakly decreases ($U^*(\mathbf{v}_{-u}) \le U^*(\mathbf{v}) - v_u l_{P^*_u(\mathbf{v})}$),
  so the true Clarke pivot externality payment is
  $p_u = \sum_{\bar{u} \in \mathcal{U} \setminus \{u\}} v_{\bar{u}} (l_{P^*_{\bar{u}}(\mathbf{v})} - l_{P^*_{\bar{u}}(\mathbf{v}_{-u})}) \ge 0$
  (which is the sign used by the paper itself in Theorem 4 line 990 and in the Figure 9 calculation
  at lines 1053–1054).
- **Compiling counterexample** (`Papers/arxiv_2203_17150/VCGMechanism.lean`):
  `Papers.arxiv_2203_17150.exists_counterexample_printed_vcgPayment_sign` constructs a 2-edge
  parallel `RoadNetwork` with unit capacities, latencies $(1, 3)$, and two users with positive
  values of time $v = (2, 1)$ on which the unique optimal allocations give true VCG payment
  `vcgPayment = 2`, whereas the sign-flipped sum printed on line 1018 evaluates to `-2`.
- **Amended lemma** (`Papers/arxiv_2203_17150/VCGMechanism.lean`):
  `Papers.arxiv_2203_17150.vcgPayment_eq_sum_latency_diff` proves that for every system-optimal
  allocation `f` under `v` and every system-optimal allocation `f_minus` for the subproblem without
  user `u`,
  `vcgPayment N od v f u = ∑ u' : {x : U // x ≠ u}, v u'.1 * (walkCost N.latency (selectedPath f ... u'.1).1 - walkCost N.latency (selectedPath f_minus ... u').1)`,
  with `vcgPayment_nonneg` establishing $p_u \ge 0$ for all feasible allocations.

### 3. Lemma 6 (Appendix B.2 / Figure 9, `Arxiv_March_2022.tex`, `arXiv:2203.17150v1`)

- **Proof-prose edge-index transposition**: In the Appendix B.2 proof discussion for the 6-vertex,
  7-edge counterexample network of Figure 9, the printed edge-toll assignment exhibits a minor
  edge-index transposition relative to the diagram. In
  `Papers/arxiv_2203_17150/VCGCounterexample.lean`, equilibrium impossibility is proved both for
  every edge-toll assignment matching the VCG path payments
  (`Papers.arxiv_2203_17150.countereg_not_isNoOutsideEquilibrium_of_vcg_tolls`,
  `Papers.arxiv_2203_17150.countereg_not_isNoOutsideMarketClearing_of_vcg_tolls`) and for the
  transposed prose toll assignment
  (`Papers.arxiv_2203_17150.countereg_not_isNoOutsideEquilibrium_printedTolls`), accompanied by the
  concrete witness `Papers.arxiv_2203_17150.exists_countereg_figure7_instance`.

## Source & Attribution

- **Title**: *Online Learning for Traffic Routing under Unknown Preferences*
- **Author(s)**: Devansh Jalota, Karthik Gopalakrishnan, Navid Azizan, Ramesh Johari, Marco Pavone
- **Copyright**: Copyright © 2022 Devansh Jalota, Karthik Gopalakrishnan, Navid Azizan, Ramesh Johari, Marco Pavone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.17150 (`arXiv:2203.17150v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
