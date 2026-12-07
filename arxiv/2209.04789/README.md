# Optimal Ordering Policies for Multi-Echelon Supply Networks (`arXiv:2209.04789v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, dynamic programming theory, closed-form base-stock
threshold recursion, and concrete multi-echelon network examples of `arXiv:2209.04789v1`.

## Formalization Notes

The notes below record three mathematical statement discrepancies encountered while formalizing
José I. Caiza, Ian Walter, Jitesh H. Panchal, Junjie Qin, and Philip E. Paré, *"Optimal Ordering
Policies for Multi-Echelon Supply Networks"*, `arXiv:2209.04789v1` (`main.tex`). Each item cites
the compiled source location, describes the discrepancy, points to a compiling counterexample on
genuine probability and inventory carriers in `Papers/arxiv_2209_04789/ClosedFormThreshold.lean`,
and summarizes the adjusted formulations formalized in `MappingRecursion.lean` and
`ClosedFormThreshold.lean`.

---

### 1. Feasible-Interval vs. Unconstrained $\mathbb{R}$-Extrema in Eq. (10) and Lemma 2(d)

- **Source location**: `arXiv:2209.04789v1`, Section III, line 710 and Eq. (10) (lines 711–718), Lemma 2(d) (line 737), and Theorem 1 (Eq. (12), lines 745–748), compared with the Appendix proof of Lemma 2 (line 1202).
- **Note**: Line 710 defines $F_i^{k,\min} = \inf_{y_{ii} \in \mathbb{R}} F_i^k(y_{ii})$ and $F_i^{k,\max} = \sup_{y_{ii} \in \mathbb{R}} F_i^k(y_{ii})$ over all of $\mathbb{R}$, after which Lemma 2(d) states $F_i^{k,\min} = F_i^k(x_{ii}^L + D_i^k)$ and $F_i^{k,\max} = F_i^k(x_{ii}^U)$, and Theorem 1 states that the constrained optimal request equals $(\tilde{M}_i^k - x_{ii}^k)_+$ without clamping. Because $F_i^{T-1}(y) = -s_i + (s_i + h_i)\mathbb{P}(\omega_i^{T-1} \le y)$ approaches $-s_i$ for $y < d_i^{T-1}$ while $x_{ii}^L + D_i^{T-1} \ge D_i^{T-1}$ whenever $x_{ii}^L \ge 0$, the global infimum over $\mathbb{R}$ is $-s_i$ rather than $F_i^{T-1}(x_{ii}^L + D_i^{T-1}) = h_i$. Consequently, when $c_i < s_i$, the global-extrema definition selects the unconstrained quantile ${F_i^{T-1}}^{-1}(-c_i) < x_{ii}^L + D_i^{T-1}$, violating the post-order feasibility bound $x_{ii}^k + N_i^k \ge x_{ii}^L + D_i^k$ (Eq. (3d)). As noted by the authors in the Appendix proof (line 1202), the intended range of $F_i^k$ is over the feasible on-hand stock interval $[x_{ii}^L + D_i^k, x_{ii}^U]$ (Eq. (5c)).
- **Counterexample**: `Papers.arxiv_2209_04789.errata_counterexample_global_extrema` (`ClosedFormThreshold.lean`) instantiates $T = 1$, $c_i = 1$, $s_i = 2$, $h_i = 1$, $x_{ii}^L = 0$, $x_{ii}^U = 2$, $[d_i^0, D_i^0] = [0, 1]$, and $\omega_i^0 \sim \mathrm{Unif}[0, 1]$, showing $\inf_{y \in \mathbb{R}} F_i^0(y) = -2 \neq 1 = F_i^0(x_{ii}^L + D_i^0)$ and that `paperGlobalThreshold` yields $\tilde{M}_{\mathrm{glob}}^0 = 1/3$, whose request $(1/3 - 0)_+ = 1/3$ at $x_{ii}^0 = 0$ violates $x_{ii}^0 + N_i^0 \ge 1$ and disagrees with the optimal clamped request $1$.
- **Formalization**: `mappingMin` and `mappingMax` (`MappingRecursion.lean`) take the infimum and supremum of $F_i^k$ over the feasible interval $[x_{ii}^L + D_i^k, x_{ii}^U]$, under which both Lemma 2(d) (`monotoneOn_and_extrema_mappingF`) and Theorem 1 (`closedForm_optimalRequest_and_bellmanCostToGo`) hold as stated.

---

### 2. State-Threshold Indicator vs. Sublevel Indicator in Eq. (9b) and Eq. (11b)

- **Source location**: `arXiv:2209.04789v1`, Section III, Eq. (9b) (lines 705–707) and Eq. (11b) (lines 724–727), and Appendix proof of Lemma 2 (lines 1211–1218).
- **Note**: Equations (9b) and (11b) write the backward-recursion branch indicators in terms of the sublevel condition $\mathbf{1}(F_i^{k+1}(y_{ii} - \omega_i^k) \le -c_i)$ and $\mathbf{1}(F_i^{k+1}(y_{ii} - \omega_i^k) > -c_i)$. In the Appendix derivation (lines 1212–1215), the identity $\{u \le \tilde{M}_i^{T-1}\} = \{F_i^{T-1}(u) \le -c_i\} \cup \{-c_i < F_i^{T-1,\min}\}$ is simplified to $\{F_i^{T-1}(u) \le -c_i\}$ by omitting the boundary event $\{-c_i \le F_i^{T-1,\min}\}$. Whenever $-c_i \le F_i^{k+1}(x_{ii}^L + D_i^{k+1})$ (the lower-boundary clamping regime where $\tilde{M}_i^{k+1} = x_{ii}^L + D_i^{k+1}$), a post-demand state $u = y_{ii} - \omega_i^k \le \tilde{M}_i^{k+1}$ can satisfy $F_i^{k+1}(u) > -c_i$, yet stage $k+1$ must still order up to $\tilde{M}_i^{k+1}$ to satisfy Eq. (5c), incurring continuation cost $c_i(\tilde{M}_i^{k+1} - u) + G_i^{k+1}(\tilde{M}_i^{k+1})$ rather than $G_i^{k+1}(u)$.
- **Counterexample and interior equivalence**: `Papers.arxiv_2209_04789.errata_counterexample_sublevel_indicator` (`ClosedFormThreshold.lean`) proves that for $T = 2$, $c_i = 1$, $s_i = 2$, $h_i = 1$, $x_{ii}^L = 0$, $x_{ii}^U = 2$, $[d_i^k, D_i^k] = [0, 1]$, and $\omega_i^k \sim \mathrm{Unif}[0, 1]$, at initial state $x_{ii}^0 = 3/2 > \tilde{M}_i^0 = 1$, the sublevel-indicator step `paperSublevelStepG` is strictly smaller than the Bellman cost-to-go $J_i^0(3/2)$. Conversely, `paperSublevel_eq_repaired_of_interior` proves that whenever $-c_i \in (F_i^{k+1}(x_{ii}^L + D_i^{k+1}), F_i^{k+1}(x_{ii}^U))$, the sublevel-indicator formulas and state-threshold formulas coincide for all $y_{ii} \le x_{ii}^U$.
- **Formalization**: `mappingF` and `mappingG` (`MappingRecursion.lean`) branch directly on the state-threshold condition $y_{ii} - \omega_i^k \le \tilde{M}_i^{k+1}$ (matching Appendix line 1218, $\mathbf{1}(x_{ii}^{k+1} \le \tilde{M}_i^{k+1})$), making Lemma 2 and Theorem 1 valid across both interior and boundary regimes.

---

### 3. Atomless Demand Distributions vs. Discrete PMFs in Lemma 2(b)–(c)

- **Source location**: `arXiv:2209.04789v1`, Section II.B (line 358) versus Section III, Lemma 2(b)–(c) (lines 735–736), line 743, and Appendix lines 1190–1198.
- **Note**: Section II.B (line 358) introduces each stage demand via a discrete probability mass function $p_{\Omega_r}(\omega_r^k) = \mathbb{P}(\Omega_r = \omega_r^k)$, whereas Lemma 2(b)–(c) asserts that $G_i^k(y_{ii})$ is everywhere differentiable with derivative ${G_i^k}'(y_{ii}) = F_i^k(y_{ii})$, and line 743 refers to the density of the demand distributions $\omega_i^k$ (with continuous normal distributions used in Section IV, line 863). Because the newsvendor penalty $f_i(u) = s_i(-u)_+ + h_i(u)_+$ has a slope jump of $s_i + h_i > 0$ at $u = 0$, any point mass $\mathbb{P}(\omega_i^{T-1} = a) > 0$ produces a kink in $G_i^{T-1}$ at $y_{ii} = a$, where $G_i^{T-1}$ is not differentiable.
- **Counterexample**: `Papers.arxiv_2209_04789.errata_counterexample_pmf_nondifferentiable` (`ClosedFormThreshold.lean`) instantiates $T = 1$, $c_i = 1$, $s_i = 2$, $h_i = 1$, $x_{ii}^L = 0$, $x_{ii}^U = 2$, $[d_i^0, D_i^0] = [0, 1]$, and the non-degenerate two-point uniform PMF $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on $\{0, 1\} \subseteq [0, 1]$, proving `¬ DifferentiableAt ℝ G0 0` and `deriv G0 0 ≠ F0 0`.
- **Formalization**: Proposition 1, Lemma 1, and multi-stage Bellman optimality (`BellmanOptimality.lean`) are proved for arbitrary probability measures (including discrete PMFs), while Lemma 2 and Theorem 1 (`MappingRecursion.lean`, `ClosedFormThreshold.lean`) assume atomless stage demand laws (`NullSingletonClass ((μ k).map (ω k))`), which encompasses all demand distributions admitting a probability density as in `main.tex` line 743.

## Source & Attribution

- **Title**: *Optimal Ordering Policies for Multi-Echelon Supply Networks*
- **Author(s)**: José I. Caiza, Ian Walter, Jitesh H. Panchal, Junjie Qin, Philip E. Paré
- **Copyright**: Copyright © 2022 José I. Caiza, Ian Walter, Jitesh H. Panchal, Junjie Qin, Philip E. Paré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04789 (`arXiv:2209.04789v1`, submitted 2022-09-11; arXiv `math.OC`, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All definitions, propositions, lemmas, and theorems in Sections II–IV and the Appendix of
`arXiv:2209.04789v1` are formalized inside `namespace Papers.arxiv_2209_04789` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
conditional conjecture hypotheses:

- **Formalized mathematical content**:
  - Section II and Figure 1: directed acyclic supply networks on `Digraph V`, echelon grading,
    distributor/supplier partition, bills of materials, ideal inventory dynamics Eq. (1),
    endogenous supplier demand Eq. (2), independent bounded distributor demand processes, and the
    3-firm notation example.
  - Section III and Appendix (Proposition 2): multi-stage stochastic inventory control Eqs. (3)
    and (4), state-bound invariance, Bellman's recursion Eqs. (5a)–(6), Proposition 2,
    Proposition 1, Lemma 1, backward mapping recursions Eqs. (9)–(11), Lemma 2, and Theorem 1.
  - Section IV.A and Figure 2: realized post-delivery stock, nonnegative truncated inventory
    dynamics Eq. (14), whole-unit floor production policy, value-chain cost constraints Eqs. (15)
    and (16), and the 15-firm, 8-echelon Kodak digital camera supply network instantiated with an
    i.i.d. atomless demand process and optimal closed-form policy.
- **Simulation plots boundary**: Figures 3–6 report empirical Monte Carlo sample trajectories and
  aggregate cost curves rather than mathematical propositions and are outside theorem scope.
- **Formalization notes**: Three boundary and regularity statement discrepancies in Section III and
  the Appendix are documented with compiling counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2209_04789/SupplyNetwork.lean` | `SupplyNetwork`, acyclicity, distributor/supplier structure, ideal & realized inventory updates, supplier demand, `floorProductionPolicy`, `HasMonotoneValueCosts`, `IsDistributorDemandProcess`, `notationExampleNetwork` (Figure 1), and `kodakSupplyNetwork` (Figure 2). |
| `Papers/arxiv_2209_04789/ConvexMinimization.lean` | Partial convex minimization `convexOn_sInf_fiber` (Proposition 2), `clampInterval`, `newsvendorPenalty` and `newsvendorDeriv`, `bellmanFeasible`, `stateActionCost`, `bellmanCostToGo`, `optimalRequestOfThreshold`, and `inventoryTrajectory_mem_Icc`. |
| `Papers/arxiv_2209_04789/BellmanOptimality.lean` | Single-stage clamped base-stock optimality (Lemma 1), backward convexity and continuity of `bellmanCostToGo` (Proposition 1), and multi-stage verification `isLeast_multiStageExpectedCost` for Eq. (3). |
| `Papers/arxiv_2209_04789/MappingRecursion.lean` | Backward mapping functions `mappingF`, `mappingG`, `stageThreshold`, terminal CDF formula `mappingF_last_eq_cdf`, and all four claims of Lemma 2. |
| `Papers/arxiv_2209_04789/ClosedFormThreshold.lean` | Theorem 1 (`closedForm_optimalRequest_and_bellmanCostToGo`), multi-stage closed-form optimality (`closedForm_isLeast_multiStageExpectedCost`), firm-level `SupplyNetwork` specializations, 15-firm Kodak joint witness, interior-regime equivalence, and `## Formalization Notes` counterexamples. |
| `Papers/arxiv_2209_04789.lean` | Top-level umbrella re-exporting all modules in `Papers.arxiv_2209_04789`. |
