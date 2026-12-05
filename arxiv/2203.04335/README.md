# Optimizing Patient Transitions to Skilled Nursing Facilities (`arXiv:2203.04335`)

## Formalization Notes

All citations refer to `main.tex` (`arXiv:2203.04335`, March 8, 2022). Every discrepancy below is backed by a compiling Lean counterexample or witness under standard Lean axioms.

---

### 1. Proposition 3.2(2) (Section 3.2, lines 321–327; Appendix A.1, lines 909–910)

- **Source statement**: For $0 < p^{a,j}_{s,s'} < 1$ ($j \ge 1$) and $0 < \lambda_i < 1$ ($i \ge 1$), "A deterministic stationary policy $f$ is average cost optimal if and only if $f$ satisfies the minimum in the average cost optimality equations."
- **Note**: Sufficiency ("if") holds on all of $\mathbb{X}$ (`SnfTransferModel.prop_acoe_stationary_suff`), whereas necessity ("only if") does not hold on transient states outside the closed communicating class $\mathrm{CoreState} = \{i : \lambda_i > 0\} \times \{1\} \times \{0,1\}^\ell$. Because dummy SNF $0$ satisfies $p^{a,0}_{s_0, 1} = 1$, no state with $s_0 = 0$ is ever visited at any step $t \ge 1$. Consequently, modifying an optimal stationary policy at a state with $s_0 = 0$ (or at $i = 0$ when $\lambda_0 = 0$) leaves its long-run average cost optimal from every initial state $x \in \mathbb{X}$ while violating the ACOE minimum at that transient state.
- **Lean counterexample**: `Papers.arxiv_2203_04335.prop_acoe_only_if_counterexample` (`Papers/arxiv_2203_04335/Counterexamples.lean`) builds `propAcoeCounterModel` ($k = 1, \ell = 2$, $p^{a,j}_{s,s'} = 1/2 \in (0,1)$ for $j \ge 1$, $\lambda_0 = \lambda_1 = 1/2$), verifies the global ACOE solution `(17 / 8, propAcoeBias)`, defines the feasible stationary rule `propAcoeCounterRule`, proves that `propAcoeCounterRule` attains optimal average cost `17 / 8` from every $x \in \mathbb{X}$ (in both `liminf` and `limsup` senses), and proves strict failure of the ACOE minimum equation at `(1, ![0, 1, 1])`.
- **Formalized statement**: `SnfTransferModel.prop_acoe_stationary_iff_on_core` (`Papers/arxiv_2203_04335/AverageCost.lean`) proves exact equivalence between global average-cost optimality of $f$ and attaining the ACOE minimum on `CoreState M` (and `prop_acoe_stationary_iff_of_pos` specializes this to all `ReachableState k ℓ` when $0 < \lambda_i$ for every $i$).

---

### 2. Numerical Values in Examples 1 and 2 (Section 3.3, lines 345–398 and 406–458; Appendix A.2, Tables 7–8)

- **Source statements**:
  - In Example 1 (line 397), under $\lambda_1 = \lambda_2 = 0.4$ ($\lambda_0 = 0.2$) and $r^0 = [0, 10, 10]^\top$, $r^1 = [-, 0.5, 1.3]^\top$, $r^2 = [-, 0.55, 1.2]^\top$, the paper states that the optimal average cost is approximately $2.9$ and the myopic average cost is approximately $6.34$ ("54% higher").
  - In Example 2 (line 457), with the same $\lambda$ and $r^a$ and SNF-independent transitions, the paper states that the optimal and myopic average costs are $1.3$ and $14.7$, respectively ("91% higher").
- **Note**: For the printed transition matrices and readmission costs, the optimal policies, myopic policies, and Tables 7 and 8 action differences hold as stated, including strict suboptimality of the myopic policy. However, the exact rational long-run average costs differ from the printed values:
  - Example 1 exact gains: `ex1OptGain = 6061119 / 6614978` ($\approx 0.9163 < 2.9$) and `ex1MyopicGain = 30163103 / 24148410` ($\approx 1.2491 < 6.34$).
  - Example 2 exact gains: `ex2OptGain = 1376961 / 1830152` ($\approx 0.7524 < 1.3$) and `ex2MyopicGain = 150902781 / 76370522` ($\approx 1.9759 < 10 < 14.7$). Moreover, since every immediate cost satisfies $r^a_i \le 10$ across all states and actions, no policy can incur long-run average cost exceeding $10$, making $14.7$ unattainable under the printed parameters.
- **Lean verification and counterexamples**: `ex1_optimal_avgCost`, `ex1_myopic_avgCost`, `ex1_myopic_suboptimal`, `ex1_printed_discrepancy`, `ex2_optimal_avgCost`, `ex2_myopic_avgCost`, `ex2_myopic_suboptimal`, and `ex2_printed_discrepancy` (`Papers/arxiv_2203_04335/Counterexamples.lean`) verify the exact rational ACOE and Poisson solutions and prove all bounds above.

---

### 3. Complexity of Heuristic $r + pr$ (Proposition 5.1, Section 5.3, lines 697–699 vs. Appendix A.4, lines 1026–1031)

- **Source statements**: Proposition 5.1 states that heuristic $r + pr$ has algorithmic complexity $\mathcal{O}(M \cdot 2^\ell)$, where $M = \sum_{x \in \mathbb{X}} \lvert A(x) \rvert$. Appendix A.4 evaluates the score $\gamma(i, a)$ by scanning all $x' \in \mathbb{X}$ and $a' \in A(x')$ with an $\ell$-factor transition product inside the outer loop over $(x, a)$, concluding $\mathcal{O}(M^2 \cdot \ell)$.
- **Note**: The Appendix A.4 nested-loop algorithm (`rPlusPrNaiveOps`) requires $\Omega(M^2)$ operations when $\ell$ is fixed and $k$ grows, so it is $\mathcal{O}(M^2 \cdot \ell)$ rather than $\mathcal{O}(M \cdot 2^\ell)$. By contrast, precomputing `expectedMyopicAtAvail s'` ($\sum_{i'} \lambda_{i'} \min_{a' \in A(i', s')} r^{a'}_{i'}$) for each $s' \in \{0, 1\}^\ell$ factorizes `rPlusPrScore` (`rPlusPrScore_eq_factorized`) and realizes the $\mathcal{O}(M \cdot 2^\ell)$ bound of Proposition 5.1 (`rPlusPrDPOps`).
- **Lean separation and repair**: `prop_complexity_rPlusPr_DP` and `prop_complexity_naive_appendix` establish both exact asymptotic bounds, and `complexity_naive_not_isBigO_main` (`Papers/arxiv_2203_04335/Heuristics.lean`) constructs `naiveSepModel` ($\ell = 1$, $k_n = n + 1$) proving $\neg(\mathrm{rPlusPrNaiveOps} = \mathcal{O}(M \cdot 2^\ell))$.

---

### 4. Scenario 2 Neighbor-Index Typo (Section 5.5.2, line 747)

- **Source statement**: Scenario 2 states: "we also modify the probability of staying available of the neighboring SNFs according to $p^{a,j}_{1,1} = \beta_2 \, \hat{p}^{j'}_{1,1}$ where $j'$ denotes a neighbor of SNF $j$."
- **Note**: When $j$ is a neighbor of the receiving SNF $a$, scaling $j$'s own baseline probability requires $\hat{p}^j_{1,1}$ rather than $\hat{p}^{j'}_{1,1}$. Using a neighbor $j'$ of $j$ is ambiguous whenever $j$ is an interior SNF with two distinct neighbors (e.g., SNF $B$ has neighbors $A$ and $C$) and fails to recover $\hat{\mathbf{P}}^j$ at the no-impact limit $\beta_2 = 1$.
- **Lean witness and repair**: `scenario2_paper_typo_witness` (`Papers/arxiv_2203_04335/Heuristics.lean`) witnesses the ambiguity on the Section 5.8 baseline matrices (`exOptBaseline`: $1 \cdot \hat{p}^B_{1,1} = 0.22 \ne 0.06 = \hat{p}^A_{1,1}$ and $\hat{p}^A_{1,1} = 0.06 \ne 0.32 = \hat{p}^C_{1,1}$), and `scenario2Transition` formalizes the corrected transition kernel using $\beta_2 \hat{p}^j_{1,1}$ for neighbors $j$ of $a$.

---

### 5. Scenario 3 $\delta_3$ Monotonicity Sign Discrepancy (Section 5.5.3, line 751)

- **Source statement**: Scenario 3 replaces $\beta_2$ and $\gamma_2$ in Scenario 2 with $\beta_3$ and $\gamma_3 / \delta_3$ (for $\beta_3 \in [0,1]$, $\gamma_3 \in [1, \infty)$, $\delta_3 \in [1, \gamma_3]$), so $p^{a,a}_{1,1} = \frac{\beta_3}{\gamma_3 / \delta_3} \hat{p}^a_{1,1}$, while explaining: "Parameter $\delta_3$ provides an additional measure of dependence: increasing its value decreases the likelihood of the SNF being available at the next time period."
- **Note**: Because $\beta_3 / (\gamma_3 / \delta_3) = (\beta_3 / \gamma_3) \delta_3$, increasing $\delta_3$ strictly *increases* $p^{a,a}_{1,1}$, reversing the stated monotonicity direction. Replacing $\gamma_3 / \delta_3$ with $\gamma_3 \delta_3$ (i.e., $p^{a,a}_{1,1} = \frac{\beta_3}{\gamma_3 \delta_3} \hat{p}^a_{1,1}$) gives strict decrease in $\delta_3$ and preserves $p^{a,a}_{1,1} \le p^{a,j}_{1,1}$ for all $j \ne a$ whenever $\gamma_3 \ge 1, \delta_3 \ge 1$.
- **Lean witness and repair**: `scenario3_delta_strictMono` and `scenario3_delta_table6_witness` (`Papers/arxiv_2203_04335/Heuristics.lean`) prove strict increase under `scenario3PaperTransition` and strict decrease under `scenario3CorrectedTransition` on `exOptBaseline` at Table 6 parameters ($\beta_3 = 0.25, \gamma_3 = 4, \delta_3 = 1 < 1.75$).

---

### Additional Conventions and Proof Notes

- **Feasible action fallback when all allowed SNFs are unavailable (`SnfTransferModel.feasibleActions`, Section 3.2)**: In `main.tex` (Section 3.2, lines 293–297), $A(x)$ is written $\{j \in A(i) \mid s_j = 1\}$, with the prose specifying that whenever a patient is discharged ($i \ge 1$) and all real SNFs are occupied ($s_1 = \dots = s_\ell = 0$), the patient is "lost" to dummy SNF $0$ with loss penalty $r^0_i = K$. On arbitrary finite states where $0 \notin A(i)$ and all $j \in A(i)$ have $s_j = 0$ (or on unreachable states with $s_0 = 0$), `{j ∈ A(i) | s_j = 1}` is empty. `SnfTransferModel.feasibleActions x` accordingly falls back to `{0}` whenever `rawFeasible x = ∅` (`feasibleActions_eq_singleton_zero`), ensuring $A(x) \neq \emptyset$ across all of $\mathbb{X}$ and matching Tables 7–8 (`i \in \{1,2\}, s_1 = s_2 = 0 \mapsto 0`), while agreeing identically with `rawFeasible x` whenever $0 \in A(i)$ and $s_0 = 1$ (`feasibleActions_eq_rawFeasible_of_zero_mem`).
- **Proposition 3.9 (Section 3.3, line 480) and Appendix A.3 (lines 1000–1024)**: The theorem statement of Proposition 3.9 itself is valid (`prop_3_bellman`, `prop_3_dcoe`, `prop_3_acoe` in `Papers/arxiv_2203_04335/Myopic.lean`, inhabited nontrivially by `prop_3_nontrivial_witness`). In Appendix A.3, lines 1015–1016 write $v^{n+1}_\alpha$ alongside $v_\alpha$ in an intermediate expression and argue by value-iteration induction on a fixed next state $x''$, whereas summing condition (1) over all $s'' \in \{0, 1\}^\ell$ gives $0 \le 0$ (`snf_prod_diff_eq_of_le`), forcing exact pointwise equality for every $s''$ and yielding Proposition 3.9 directly for any Bellman operator, discounted value function, or ACOE bias function.

## Source & Attribution

- **Title**: *Optimizing Patient Transitions to Skilled Nursing Facilities*
- **Author(s)**: Oguzhan Alagoz, Sebastian A. Alvarez Avendaño, John Oruongo, Gabriel Zayas-Cabán
- **Copyright**: Copyright © 2022 Oguzhan Alagoz, Sebastian A. Alvarez Avendaño, John Oruongo, Gabriel Zayas-Cabán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.04335 (`arXiv:2203.04335`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Formalized**: All mathematical definitions, optimality equations, structural characterizations, counterexamples, transfer heuristics, algorithmic complexity bounds, and parameterized numerical-study transition models from `main.tex` (`arXiv:2203.04335`):
  - **Section 3.2 & Appendix A.1**: Finite-state MDP model (`SnfState`, `ReachableState`, `SnfTransferModel`), discounted-cost optimality equations (Proposition 3.1), and average-cost optimality equations (Proposition 3.2) together with exact stationary characterization on the closed communicating class `CoreState` and a counterexample on transient states with $s_0 = 0$.
  - **Section 3.3 & Appendices A.2–A.3**: Myopic policy (Definition 3.5), optimality under action-independent SNF transitions (Proposition 3.7), threshold-type structural persistence (Proposition 3.9) with a nontrivial rational witness, and exact rational ACOE/Poisson analysis of Examples 1 and 2 (Tables 7 and 8).
  - **Section 4.3, Sections 5.1, 5.3–5.5, 5.7.3, 5.8 & Appendices A.4, A.5.1**: State/action cardinalities, one-step heuristic $r + pr$ and two-step extension $r + wpr + w^2 p^2 r$ (Appendix A.5.1), complexity bounds ($\mathcal{O}(M)$ and $\mathcal{O}(M \cdot 2^\ell)$ in Proposition 5.1 vs. $\mathcal{O}(M^2 \cdot \ell)$ in Appendix A.4), Table 5 readmission rates, Table 6 dependency parameters, Section 5.8 baseline matrices, and Scenarios 1–3 stochasticity and monotonicity properties.
- **Outside formalization scope**: Informal modeling remarks with omitted proofs (Remarks 3.3–3.4), empirical patient-level EHR data collection, logistic regression fitting, ANOVA/$\chi^2$ summary tables on 4,116 discharges (Sections 4.1–4.3 beyond Table 5), and Monte Carlo policy-iteration simulation experiments across sampled random matrices (Sections 5.6–5.8 and Appendices A.5–A.7 beyond the exact baseline inputs, `r + wpr + w^2 p^2 r` score, and Scenario 1–3 structural results).

## Module Structure

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Upstream MDP Foundations | `PaperLib.Probability.Decision.MarkovDecisionProcess.FeasibleAction`, `FeasibleHistoryPolicy`, `UnichainAverageCost`; `PaperLib.Probability.Control.BellmanDuality` | `IsMDPTransitionKernel`, `MdpHistoryPolicy`, `feasibleBellmanOp`, `feasibleOptValue`, `IsFeasibleAvgBellmanSol`, `IsFeasibleUnichainMDP` |
| Section 3.2 (Proposition 3.1), Appendix A.1 | `Papers/arxiv_2203_04335/Model.lean` | `SnfState`, `ReachableState`, `SnfTransferModel`, `bellmanOp`, `discountedOptValue`, `prop_dcoe_stationary_suff`, `prop_dcoe` |
| Section 3.2 (Proposition 3.2), Appendix A.1 | `Papers/arxiv_2203_04335/AverageCost.lean` | `SuppPatient`, `CoreState`, `prop_acoe_exists`, `prop_acoe_unique`, `prop_acoe_part1`, `prop_acoe_avgGain_le_historyAvgCost`, `stationaryAvgCost_eq_of_poisson`, `prop_acoe_stationary_suff`, `prop_acoe_stationary_iff_on_core`, `prop_acoe_stationary_iff_of_pos` |
| Section 3.3 (Definition 3.5, Propositions 3.7 and 3.9), Appendix A.3 | `Papers/arxiv_2203_04335/Myopic.lean` | `IsMyopicRule`, `myopicRule`, `prop_1_of_kernel_indep`, `prop_1`, `snf_prod_diff_eq_of_le`, `prop_3_bellman`, `prop_3_dcoe`, `prop_3_acoe`, `prop_3_nontrivial_witness` |
| Sections 4.3, 5.1, 5.3–5.5, 5.7.3, 5.8 (Proposition 5.1), Appendices A.4, A.5.1 | `Papers/arxiv_2203_04335/Heuristics.lean` | `myopicMinCost`, `rPlusPrScore`, `rPlusPrScore_eq_factorized`, `IsRPlusPrRule`, `rPlusWprW2p2rScore`, `prop_complexity_myopic`, `prop_complexity_rPlusPr_DP`, `prop_complexity_naive_appendix`, `complexity_naive_not_isBigO_main`, `table5ReadmissionRate`, `exOptBaseline`, `scenario1Transition`, `scenario2Transition`, `scenario3PaperTransition`, `scenario3CorrectedTransition`, `scenario3_delta_table6_witness`, `studyModel_scenario1_one_myopic_optimal` |
| Section 3.2 (Proposition 3.2(2)), Section 3.3 (Examples 1 and 2), Appendix A.2 | `Papers/arxiv_2203_04335/Counterexamples.lean` | `prop_acoe_only_if_counterexample`, `ex1_optimal_avgCost`, `ex1_myopic_avgCost`, `ex1_myopic_suboptimal`, `ex1_printed_discrepancy`, `ex1_rPlusPr_agrees`, `ex2_snf_independent`, `ex2_optimal_avgCost`, `ex2_myopic_avgCost`, `ex2_myopic_suboptimal`, `ex2_printed_discrepancy`, `ex2_rPlusPr_agrees` |
| Entry Module | `Papers/arxiv_2203_04335.lean` | Re-exports all five formalization modules |
| Statement Discrepancies | `## Formalization Notes` | Source discrepancies, Lean counterexamples/witnesses, and amended statements |
