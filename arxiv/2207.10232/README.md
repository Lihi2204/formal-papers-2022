# Optimal, Centralized Dynamic Curbside Parking Space Zoning (`arXiv:2207.10232`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical optimization models, dynamic programming theory,
Algorithm 1 (`ADP4`), and Dantzig–Wolfe decomposition framework in Nawaf Nazir, Shushman
Choudhury, Stephen Zoepf, Ke Ma, and Chase Dowling, *"Optimal, centralized dynamic curbside parking
space zoning"* (`arXiv:2207.10232v1`, publication date `2022-07-20`, compiled LaTeX source
`main.tex`), inside `namespace Papers.arxiv_2207_10232`.

## Scope

- **Formalized (Sections III-A, IV, and V)**:
  - **Shared carriers & index types (`Defs.lean`)**: baseline curb zone types `ZoneType`
    (`pp`, `cv`, `bus`), general finite-horizon instance carrier `CurbZoningInstance T N M`,
    deterministic dynamic program `DeterministicDP X U`, linking-constraint index
    `CurbLinkingIdx T M`, and structured Lagrange multipliers `CurbDualMultipliers T M`.
  - **MIP formulation (Section III-A, `eq:obj_def`, `eq:change_cons`, `eq:max_min_cons`,
    `eq:max_dist_cons`, `eq:MIP_opt`; `MIPFormulation.lean`)**: exact bijection between binary
    one-hot schedules and zone assignments (`isBinaryOneHot_iff_existsUnique_assign`), exact
    integer characterization of the half-$\ell^1$ inter-temporal switching count
    (`stepChangeCount_oneHotOfAssign_eq`), necessary type-count compatibility
    (`sum_lower_le_card_le_sum_upper`), exact epigraph elimination of the spatial-separation
    variables $w_k^{(i)}$ when $\rho \ge 0$ (`mipObj_le_pureBinaryMIPObj`), stationary
    feasibility (`isMIPFeasible_const_of_typeCountBounds`), existence of global MIP optima on
    feasible finite instances (`exists_isMIPOptimal_of_feasible`), and single-stage additive
    reward decomposition (`pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward`).
  - **Dynamic programming & separability (Section IV, `eq:DP_1`–`eq:DP_sep`;
    `ApproximateDP.lean`)**: finite-horizon Bellman recursion `bellmanVal`, verification bound
    (`bellmanVal_ge_trajectoryReward`), optimal feedback attainment
    (`exists_policy_attaining_bellmanVal`), direct instantiation of `DeterministicDP` on
    `CurbZoningInstance` (`toDeterministicDP`, `curbDPAdmFin`, `exists_isMIPOptimal_eq_bellmanVal`),
    finite-horizon and infinite-horizon Bellman recursion and separability (`bellmanVal_separable_eq`,
    `infHorizonVal_bellman_eq`, `infHorizonVal_separable_eq` under a uniform summable reward
    majorant), and separable upper bound, exact unconstrained attainment, and strict inter-temporal
    coupling gap on curb zoning (`totalUtility_le_sum_stageMaxUtility`,
    `exists_assign_totalUtility_eq_sum_stageMaxUtility`, `exists_strict_coupling_gap_witness`).
  - **Algorithm 1 / ADP4 (Section IV, `alg1`; `ADP4.lean`)**: canonical per-curb greedy zone
    selector (`CurbZoningInstance.greedyZoneAt`), single-stage vs. total objective bridge
    (`pureBinaryMIPObj_adp4LocalGreedyAssign_sub_eq`), formal three-loop analysis
    (`adp4LocalGreedyAssign`, `adp4StepScore`, `adp4InnerBest`, `adp4TimeSweep`, `adp4OuterIter`,
    `adp4Run`) establishing inner-loop optimality (`adp4StepScore_le_adp4InnerBest`), feasibility
    preservation (`adp4OuterIter_feasible`, `adp4Run_feasible`), monotone nondecreasing objective
    (`adp4OuterIter_obj_mono`, `adp4Run_obj_mono`), global MIP upper bounds
    (`adp4OuterIter_obj_le_mipOptimal`, `adp4Run_obj_le_mipOptimal`), a concrete local-trap
    witness illustrating the lack of global optimality guarantees
    (`exists_adp4_suboptimal_local_trap`), and an improving execution witness
    (`exists_adp4Run_improving_witness`).
  - **Dantzig–Wolfe decomposition (Section V, `eq:DW_LP`, `eq:relax_cons`, `eq:MIP_local`, reduced
    cost; `DantzigWolfeCurb.lean` & `DantzigWolfeErrata.lean`)**: reusable convex-combination
    Dantzig–Wolfe master LP, unconditional strong duality, Lagrangian pricing bounds, finite
    column-generation termination, and separable multi-agent pricing decomposition
    (`PaperLib.Optimization.LinearProgramming.DantzigWolfe`), specialized to centralized dynamic
    curbside zoning (`CurbLinkingIdx`, `CurbDualMultipliers`, `curbDWCombined`,
    `curbDW_strong_duality`, `totalUtility_le_curbDWMasterOptimal`, `curbDWReducedCost_eq`,
    `curbLocalSubproblemObj_eq_signedLowerShadow`, `curbDWReducedCost_separable_eq`,
    `curbDW_pricing_optimality_of_local_max`, `exists_localSubproblem_maximizer`,
    `curbDW_pricing_dichotomy`, `curbDW_column_generation_finite_termination`,
    `curbDW_pricing_column_generation_finite_termination`), a joint non-degenerate
    intended-domain benchmark (`exists_intendedDomain_curbZoning_benchmark`), and compiling
    counterexamples on multi-period 3-curb `CurbZoningInstance 2 (Fin 3) ZoneType` instances for
    the Section V statement discrepancies.
- **Outside Formalization Scope (Sections I, II, III-B, VI, VII, and empirical simulations)**:
  - Narrative introduction, background, discussion, and future work (Sections I, II, VI, VII), as
    well as empirical downtown Seattle vehicle arrival-rate datasets, simulation curves, and solver
    runtime comparisons (Section III-B, Figures 1–6), are empirical/expository content and are not
    formalized.
  - Uncompiled `%`-commented draft lines in `main.tex` (including the commented Lipschitz sketch at
    lines 322–328), the IEEE template file `root.tex`, and the reviewer response file `R2R.tex` are
    excluded.

## Formalization Notes

Four mathematical statement discrepancies and a dual-multiplier sign convention note in Section V
of the compiled TeX of `main.tex` (lines 235, 258, 269–271, 274) — together with compiling Lean
counterexamples on genuine feasible `CurbZoningInstance 2 (Fin 3) ZoneType` objects and repaired
formulations — are documented in [Formalization Notes](#formalization-notes).

This document records four mathematical statement discrepancies observed in Section V of the
active compiled LaTeX source `main.tex` (`arXiv:2207.10232`,
publication date `2022-07-20`) by Nawaf Nazir, Shushman Choudhury, Stephen Zoepf, Ke Ma, and Chase
Dowling, together with the repaired Lean formalization, compiling Lean counterexamples on genuine
multi-period 3-curb `Papers.arxiv_2207_10232.CurbZoningInstance 2 (Fin 3) ZoneType` objects
satisfying all standing assumptions of the paper, and a formalization note on the lower-bound
dual sign convention. Uncompiled `%`-commented draft fragments (such as lines 322–328 of
`main.tex`), the IEEE template `root.tex`, and the reviewer response file `R2R.tex` are excluded.

---

### 1. Constant Switching Dual Term in `eq:MIP_local` and the Reduced Cost

- **Source location**: `main.tex`, Section V, lines 258 and 270
  ( and the displayed reduced cost, `arXiv:2207.10232`, `2022-07-20`).
- **Compiled text vs. exact pricing term**: In the local subproblem (line 258) and reduced cost
  (line 270), the dual contribution of the inter-temporal switching constraint `(eq:diff_constraint)`
  is written as
  $$-\sum_{k \in \mathcal{T} \setminus T} \sum_{i \in \mathcal{M}} \nu_k u_{k+1, c_j}^{(i)}.$$
  Because every feasible local allocation satisfies the one-hot constraint
  $\sum_{i \in \mathcal{M}} u_{k+1, c_j}^{(i)} = 1$ (line 260), this double sum reduces identically
  to $-\sum_{k \in \mathcal{T} \setminus T} \nu_k$, which is constant in the decision variables
  $u_{k, c_j}^{(i)}$ regardless of the sign or magnitude of $\nu_k$ and therefore imposes no
  penalty on inter-temporal zone switches. In the exact Dantzig–Wolfe pricing subproblem for the
  linearized switching usage, the dual term is
  $$-\sum_{k \in \mathcal{T} \setminus T} \nu_k \sum_{i \in \mathcal{M}} \frac{1}{2} \lvert u_{k+1, c_j}^{(i)} - u_{k, c_j}^{(i)} \rvert.$$
- **Lean identity & counterexample**:
  - `Papers.arxiv_2207_10232.paperSwitchingDualTerm_eq_const` in
    [DantzigWolfeErrata.lean](Papers/arxiv_2207_10232/DantzigWolfeErrata.lean) proves the identity
    $\sum_k \sum_i \nu_k u_{k+1, c_j}^{(i)} = \sum_k \nu_k$ for every one-hot allocation `u`.
  - `Papers.arxiv_2207_10232.counterexample_switching_dual_const` constructs a feasible
    multi-period 3-curb instance `CurbZoningInstance 2 (Fin 3) ZoneType` (`changeBound = 1`,
    `regWeight = 1`, `∀ i, 1 ≤ lower i`) and switching multiplier $\nu_0 = 10 > 0$ where the paper's
    displayed local subproblem objective at curb `0` strictly prefers a switching plan `uSwitch`
    violating `SatisfiesChangeBound` (`stepChangeCount = 2 > 1`) over the stationary feasible plan
    `uStay`, while the exact local subproblem objective `curbLocalSubproblemObj` strictly favors
    `uStay`.
- **Amended formalization**: `Papers.arxiv_2207_10232.curbLocalSubproblemObj` and
  `Papers.arxiv_2207_10232.curbDWReducedCost_separable_eq` in
  [DantzigWolfeCurb.lean](Papers/arxiv_2207_10232/DantzigWolfeCurb.lean).

---

### 2. Reduced-Cost Sign Convention for Column Insertion in a Maximization Master LP

- **Source location**: `main.tex`, Section V, line 274 (and line 227,
  `arXiv:2207.10232`, `2022-07-20`).
- **Compiled text vs. maximization pricing criterion**: Both the master LP `(eq:DW_LP_obj)`
  (line 233) and the local subproblem `(eq:MIP_local)` (line 257) are formulated as
  **maximization** problems, and the reduced cost displayed at lines 269–271 has the form
  $\mathrm{objective}(u^*) - (\text{dual resource cost}) - \mu$. Line 274 states that a column is
  added to the restricted master problem when this reduced cost is **less than zero** (the standard
  convention for a minimization master LP). For a maximization master LP with reduced cost
  $v_q - \lambda^\top r_q - \mu$, dual feasibility and global optimality hold when the reduced cost
  is $\le 0$ for every column, whereas a strictly improving column to insert has strictly
  **positive** reduced cost $> 0$.
- **Lean counterexample**: `Papers.arxiv_2207_10232.counterexample_reducedCost_sign_convention` in
  [DantzigWolfeErrata.lean](Papers/arxiv_2207_10232/DantzigWolfeErrata.lean) exhibits a feasible multi-period 3-curb instance
  `CurbZoningInstance 2 (Fin 3) ZoneType` (`changeBound = 2`, `regWeight = 1`, `∀ i, 1 ≤ lower i`)
  with three pure-binary feasible schedules `U 0`, `U 1`, `U 2` and an optimal restricted master
  solution on `{0}` where the strictly improving schedule `U 1` (`totalUtility = 10 > 0`) has
  reduced cost `10 > 0`, while the strictly worse schedule `U 2` (`totalUtility = -6 < 0`) has
  reduced cost `-6 < 0`.
- **Amended formalization**: `LinearProgramming.IsDWDualFeasible`,
  `LinearProgramming.isDWMasterOptimal_of_restricted_pricing`,
  `LinearProgramming.not_mem_of_pos_dwReducedCost`, and
  `Papers.arxiv_2207_10232.curbDW_pricing_optimality_of_local_max` use the maximization convention
  (optimality when $\le 0$; insert when $> 0$).

---

### 3. Nonlinearity Gap of the $\ell^1$ Switching Expression under Convex Combination (`eq:diff_constraint`)

- **Source location**: `main.tex`, Section V, line 235
  ( coupled with  and ,
  `arXiv:2207.10232`, `2022-07-20`).
- **Compiled text vs. linearized Dantzig–Wolfe master constraint**: Under the LP relaxation
  $z_m \in [0, 1]$ (`eq:relax_cons`) and convex combination $u = \sum_{m \in \mathcal{Q}} z_m U^{(m)}$
  (`eq:Um_constraint`), evaluating the half-$\ell^1$ switching expression directly on the aggregated
  schedule $u$ yields a convex piecewise-linear functional satisfying
  $$\sum_{c_j, i} \frac{1}{2} \lvert u_{k+1, c_j}^{(i)} - u_{k, c_j}^{(i)} \rvert \le \sum_{m \in \mathcal{Q}} z_m \sum_{c_j, i} \frac{1}{2} \lvert U^{(m)}_{k+1, c_j}{}^{(i)} - U^{(m)}_{k, c_j}{}^{(i)} \rvert$$
  by the triangle inequality, with strict inequality whenever opposite transitions cancel in the
  convex combination. The exact Dantzig–Wolfe master LP linearizes the per-column switching usage
  on the right-hand side, which is strictly tighter than the nonlinear expression on $u$ and is
  linear in $z$ with well-defined LP duals $\nu_k$.
- **Lean theorem & counterexample**: `Papers.arxiv_2207_10232.stepChangeCount_curbDWCombined_le`
  in [DantzigWolfeCurb.lean](Papers/arxiv_2207_10232/DantzigWolfeCurb.lean) proves the general convexity inequality, and
  `Papers.arxiv_2207_10232.counterexample_nonlinear_change_convex_gap` in
  [DantzigWolfeErrata.lean](Papers/arxiv_2207_10232/DantzigWolfeErrata.lean) constructs a feasible
  `CurbZoningInstance 2 (Fin 3) ZoneType` (`lower = 1`, `upper = 1`, `changeBound = 2`) and two
  opposite feasible switching schedules `U 0`, `U 1` whose `1/2`-`1/2` convex combination is
  time-constant with `stepChangeCount = 0`, whereas the linearized master switching usage equals `2`.
- **Amended formalization**: `Papers.arxiv_2207_10232.curbLinkingRes` and
  `Papers.arxiv_2207_10232.curbDW_strong_duality` in [DantzigWolfeCurb.lean](Papers/arxiv_2207_10232/DantzigWolfeCurb.lean)
  use the linearized per-column switching usage
  $\sum_{q \in \mathcal{Q}} z_q \, \mathrm{stepChangeCount}(U^{(q)}, k) \le b$ in the master LP.

---

### 4. Omitted Summation Over Curb Spaces in the Displayed Reduced Cost (Lines 269–271)

- **Source location**: `main.tex`, Section V, lines 269–271
  (displayed reduced cost following , `arXiv:2207.10232`, `2022-07-20`).
- **Compiled text vs. exact master reduced cost**: While `(eq:MIP_local)` (lines 257–262) is solved
  separately for each curb location $c_j \in \mathcal{N}$, lines 269–271 display the reduced cost
  using only the single-curb expression for $c_j$ minus the single master convexity multiplier $\mu$
  (omitting the outer summation $\sum_{c_j \in \mathcal{N}}$ over all $N$ curbs before subtracting
  $\mu$). In exact Dantzig–Wolfe decomposition across $|\mathcal{N}| = N$ subproblems, the reduced
  cost of a full schedule $u = (u_{\cdot, c_j})_{c_j \in \mathcal{N}}$ is
  $$\left(\sum_{c_j \in \mathcal{N}} \mathrm{SubObj}_{c_j}(u_{\cdot, c_j})\right) - \mu,$$
  whereas subtracting $\mu$ inside each per-curb expression and summing over $c_j \in \mathcal{N}$
  introduces an extraneous $-(N - 1)\mu$ offset whenever $N \ne 1$ and $\mu \ne 0$.
- **Lean identity & counterexample**:
  - `Papers.arxiv_2207_10232.sum_perCurbReducedCost_sub_curbDWReducedCost` in
    [DantzigWolfeErrata.lean](Papers/arxiv_2207_10232/DantzigWolfeErrata.lean) proves the exact offset identity
    $\sum_{j \in N} (\mathrm{SubObj}_j(u_{\cdot, j}) - \mu) - \mathrm{RC}(u) = -(|N| - 1)\mu$.
  - `Papers.arxiv_2207_10232.counterexample_reducedCost_missing_curb_sum` exhibits a feasible
    multi-period 3-curb instance `CurbZoningInstance 2 (Fin 3) ZoneType` (`changeBound = 2`,
    `regWeight = 1`, `∀ i, 1 ≤ lower i`) with $\mu = 6 \ne 0$ where summing the per-curb reduced
    cost expression over $j \in \{0, 1, 2\}$ yields `-18 ≠ -6 = curbDWReducedCost P d u`.
- **Amended formalization**: `Papers.arxiv_2207_10232.curbDWReducedCost_separable_eq` in
  [DantzigWolfeCurb.lean](Papers/arxiv_2207_10232/DantzigWolfeCurb.lean).

---

### Formalization Note: Dual-Multiplier Sign Convention for $\underline{\lambda}_k^{(i)}$

In `eq:lagrange_bounds` (line 238), the per-type count bounds
$\underline{u}^{(i)} \le \sum_{c_j} u_{k, c_j}^{(m)(i)} \le \overline{u}^{(i)}$ are paired with
multipliers $[\underline{\lambda}_k^{(i)}, \overline{\lambda}_k^{(i)}]$ whose sign restrictions are
left implicit in `main.tex`, and lines 258 and 270 write both terms with minus signs
$-\overline{\lambda}_k^{(i)} u_{k, c_j}^{(i)} - \underline{\lambda}_k^{(i)} u_{k, c_j}^{(i)}$.

- Under the standard **nonnegative** inequality-dual convention ($\underline{\lambda}_k^{(i)} \ge 0$
  for $-\sum_{c_j} u_{k, c_j}^{(i)} \le -\underline{u}^{(i)}$, used in `CurbDualMultipliers` and
  `LinearProgramming.IsDWDualFeasible`), the exact reduced-cost contribution has a **plus** sign
  $+\underline{\lambda}_k^{(i)} u_{k, c_j}^{(i)}$ (`curbDWReducedCost_eq`), whereas subtracting
  $\underline{\lambda}_k^{(i)} u_{k, c_j}^{(i)}$ with $\underline{\lambda}_k^{(i)} > 0$ makes an
  optimal feasible column's reduced cost strictly negative instead of `0`
  (`Papers.arxiv_2207_10232.counterexample_lowerDual_sign_discrepancy` in
  [DantzigWolfeErrata.lean](Papers/arxiv_2207_10232/DantzigWolfeErrata.lean)).
- Equivalently, under the **signed shadow-price** convention used by maximization LP solvers
  (where the shadow price $\pi_{k, \mathrm{low}}^{(i)} := -\underline{\lambda}_k^{(i)} \le 0$ of a
  $\ge$ constraint in a maximization LP is nonpositive), writing
  $-\pi_{k, \mathrm{low}}^{(i)} u_{k, c_j}^{(i)}$ coincides algebraically with
  $+\underline{\lambda}_k^{(i)} u_{k, c_j}^{(i)}$; this bridge is formalized in
  `Papers.arxiv_2207_10232.curbLocalSubproblemObj_eq_signedLowerShadow` in
  [DantzigWolfeCurb.lean](Papers/arxiv_2207_10232/DantzigWolfeCurb.lean).

## Source & Attribution

- **Title**: *Optimal, centralized dynamic curbside parking space zoning*
- **Authors / Creators**: Nawaf Nazir, Shushman Choudhury, Stephen Zoepf, Ke Ma, and Chase Dowling
  (Pacific Northwest National Laboratory; Lacuna Technologies; ISO New England)
- **Source & Version**: [`arXiv:2207.10232`](https://arxiv.org/abs/2207.10232) (arXiv `math.OC`,
  publication date `2022-07-20`, compiled LaTeX source `main.tex`)
- **Copyright Notice**: Copyright © 2022 Nawaf Nazir, Shushman Choudhury, Stephen Zoepf, Ke Ma, and
  Chase Dowling (retained under the source license; work supported in part by the U.S. Department
  of Energy Vehicle Technologies Office under Contract No. DE-AC05-76RL01830 with Battelle
  Memorial Institute, operator of Pacific Northwest National Laboratory).
- **Source Paper License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  canonical license summary at <https://creativecommons.org/licenses/by/4.0/> and full legal code
  at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: Provided without warranties of any kind in accordance with
  Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2207_10232.lean`,
  `Papers/arxiv_2207_10232/*.lean`, and `README.md`) is an AI-generated formalization
  adapted from the source preprint, translating and formalizing the mathematical definitions,
  optimization formulations, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this adapted formalization by Nawaf Nazir, Shushman
  Choudhury, Stephen Zoepf, Ke Ma, Chase Dowling, Pacific Northwest National Laboratory, Battelle
  Memorial Institute, Lacuna Technologies, ISO New England, or the U.S. Department of Energy is
  implied.

## Module Correspondence

| Source Reference (`main.tex`, `2022-07-20`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Shared problem carriers & dual indices | [Defs.lean](Papers/arxiv_2207_10232/Defs.lean) | `ZoneType`, `card_zoneType`, `sum_zoneType`, `CurbZoningInstance`, `DeterministicDP`, `CurbLinkingIdx`, `curbLinkingIdxEquiv`, `sum_curbLinkingIdx`, `CurbDualMultipliers`, `curbDualOfVec` |
| Sec. III-A (`eq:obj_def`, `eq:change_cons`, `eq:max_min_cons`, `eq:max_dist_cons`, `eq:MIP_opt`) | [MIPFormulation.lean](Papers/arxiv_2207_10232/MIPFormulation.lean) | `IsBinaryOneHot`, `oneHotOfAssign`, `isBinaryOneHot_iff_existsUnique_assign`, `stepChangeCount_oneHotOfAssign_eq`, `mipObj_le_pureBinaryMIPObj`, `exists_isMIPOptimal_of_feasible`, `sum_lower_le_card_le_sum_upper`, `isMIPFeasible_const_of_typeCountBounds`, `pureBinaryMIPObj_oneHotOfAssign_eq_sum_stageMIPReward` |
| Sec. IV (`eq:DP_1`–`eq:DP_sep`) | [ApproximateDP.lean](Papers/arxiv_2207_10232/ApproximateDP.lean) | `bellmanVal`, `bellmanVal_ge_trajectoryReward`, `exists_policy_attaining_bellmanVal`, `toDeterministicDP`, `curbDPAdmFin`, `exists_isMIPOptimal_eq_bellmanVal`, `bellmanVal_separable_eq`, `infHorizonVal`, `infHorizonVal_bellman_eq`, `infHorizonVal_separable_eq`, `totalUtility_le_sum_stageMaxUtility`, `exists_assign_totalUtility_eq_sum_stageMaxUtility`, `exists_strict_coupling_gap_witness` |
| Sec. IV Algorithm 1 (`alg1`) | [ADP4.lean](Papers/arxiv_2207_10232/ADP4.lean) | `CurbZoningInstance.greedyZoneAt`, `pureBinaryMIPObj_adp4LocalGreedyAssign_sub_eq`, `adp4LocalGreedyAssign`, `adp4StepScore`, `adp4InnerBest`, `adp4TimeSweep`, `adp4OuterIter`, `adp4Run`, `adp4Run_feasible`, `adp4Run_obj_mono`, `adp4Run_obj_le_mipOptimal`, `adp4Run_greedy_feasible_and_mono`, `exists_adp4_suboptimal_local_trap`, `exists_adp4Run_improving_witness` |
| Sec. V (`eq:DW_LP`, `eq:relax_cons`, `eq:MIP_local`, reduced cost) | [DantzigWolfeCurb.lean](Papers/arxiv_2207_10232/DantzigWolfeCurb.lean) | `curbLinkingRes`, `curbLinkingRhs`, `curbDWCombined`, `stepChangeCount_curbDWCombined_le`, `totalUtility_le_curbDWMasterOptimal`, `curbDW_strong_duality`, `curbDWReducedCost_eq`, `curbLocalSubproblemObj`, `curbLocalSubproblemObj_eq_signedLowerShadow`, `curbDWReducedCost_separable_eq`, `curbDW_pricing_optimality_of_local_max`, `exists_localSubproblem_maximizer`, `curbDW_pricing_dichotomy`, `curbDW_column_generation_finite_termination`, `curbDW_pricing_column_generation_finite_termination` |
| Sec. V discrepancies & joint benchmark | [DantzigWolfeErrata.lean](Papers/arxiv_2207_10232/DantzigWolfeErrata.lean) | `paperSwitchingDualTerm_eq_const`, `sum_perCurbReducedCost_sub_curbDWReducedCost`, `counterexample_switching_dual_const`, `counterexample_reducedCost_sign_convention`, `counterexample_nonlinear_change_convex_gap`, `counterexample_reducedCost_missing_curb_sum`, `counterexample_lowerDual_sign_discrepancy`, `exists_intendedDomain_curbZoning_benchmark` |
| General Dantzig–Wolfe master LP & column generation | `PaperLib.Optimization.LinearProgramming.DantzigWolfe` | `IsSimplexWeight`, `IsDWMasterFeasible`, `IsDWMasterOptimal`, `IsDWDualFeasible`, `IsDWDualOptimal`, `dw_weak_duality`, `dw_complementary_slackness_iff`, `exists_isDWMasterOptimal_and_isDWDualOptimal_of_feasible`, `isDWMasterOptimal_of_restricted_pricing`, `dw_lagrangian_upper_bound`, `columnGeneration_steps_le_card_sub`, `dwReducedCost_separable_eq` |
| Umbrella export | [../arxiv-2207.10232.lean](Papers/arxiv_2207_10232/) | Re-exports `MIPFormulation`, `ApproximateDP`, `ADP4`, `DantzigWolfeCurb`, and `DantzigWolfeErrata` |
