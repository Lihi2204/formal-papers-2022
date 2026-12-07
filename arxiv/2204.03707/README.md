# Hub Location with Protection under Link Failures (`arXiv:2204.03707v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, integer programming formulations, structural
propositions, cut-tree separation characterizations, and backbone density bounds from *Hub Location
with Protection under Link Failures* by Víctor Blanco, Elena Fernández, and Yolanda Hinojosa
(`arXiv:2204.03707v1`).

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing
`HLPF_Arxiv.tex` (`arXiv:2204.03707v1`), together with the
corresponding Lean counterexamples (constructed on discounted-cost `HubNetwork` instances satisfying
all standing assumptions) and amended theorems.

### 1. Proposition 3.1 (`HLPF_Arxiv.tex`, Section 3.1, lines 356–358)

- **Source statement**: Asserts that there exists an optimal solution to `(HLPLF-1BP)`
  (`HLPF_Arxiv.tex`, line 350) such that $x^r_{lk} = \bar x^r_{lk} = P^r_{lk} = 0$ for all $r \in R$
  and $(l, k) \in A$ with $C^r_{kl} \le C^r_{lk}$.
- **Note**:
  1. In Section 2 (`HLPF_Arxiv.tex`, lines 145, 151, 156), the edge set $E$ contains loops
     $\{k, k\}$ and the arc set $A$ contains loop arcs $(k, k)$. For $l = k$, the non-strict
     inequality $C^r_{kk} \le C^r_{kk}$ holds for every $k \in V$, forcing
     $x^r_{kk} = \bar x^r_{kk} = 0$ on all loops. On the two-node discounted-cost network
     `prop1LoopNetwork` (`Papers/arxiv_2204_03707/ClusteredBackup.lean`), every optimal solution
     routes via loops (`prop1LoopNetwork_optimal_uses_loop`), providing a counterexample to the literal claim
     (`prop1_literal_counterexample_loop`).
  2. Even when restricted to proper arcs $k \neq l$, whenever $C^r_{kl} = C^r_{lk}$ both
     $C^r_{kl} \le C^r_{lk}$ and $C^r_{lk} \le C^r_{kl}$ hold simultaneously and force both
     orientations $(k, l)$ and $(l, k)$ to zero. On the three-node symmetric discounted-cost
     network `prop1TieNetwork`, no optimal solution can zero both directions of $\{0, 1\}$
     (`prop1_literal_counterexample_tie`).
- **Resolution**: Breaking cost ties on proper arcs $k \neq l$ via a strict preference
  (`preferArc` or an order-free strict tournament orientation on distinct vertices) while preserving
  diagonal loop variables captures the proof in lines 359–363 and establishes the variable-halving
  optimality reduction (`exists_optimal_m1_oriented` and `exists_optimal_m1_half_arcs` in
  `Papers/arxiv_2204_03707/ClusteredBackup.lean`).

### 2. Figure 1 Backbone 2-Connectivity Observation (`HLPF_Arxiv.tex`, Section 4, line 399)

- **Source statement**: Remarks that the four-hub backbone network $(H, E_H)$ of Figure 1(a)
  (`HLPF_Arxiv.tex`, lines 215 and 235, $H = \{k, l, m, q\}$ with activated edges
  $E_H = \{\{k, q\}, \{k, l\}, \{q, m\}, \{l, l\}, \{m, m\}\}$) is $2$-connected under the
  Section 4 cutset model.
- **Note**: While this network satisfies all singleton degree constraints `(2.7)`
  (`HLPF_Arxiv.tex`, line 458) for $\lambda = 2$ (`fig1Network_cutset2`) and admits surviving
  single-arc and two-arc backup paths after failure of $\{k, l\}$ (`fig3b_isComb1bpFeasible`,
  `fig3d_isComb1bpFeasible`, `fig3c_isHlplfCombFeasible`), for the two-node subset $S = \{q, m\}$
  with $q \in S$ and $k \notin S$ one has $\delta(S) = \{\{k, q\}\}$ and $y_{qq} = 0$ (the loop in
  $S$ is at $m$, not $q$). Consequently $y(\delta(S)) + y_{qq} = 1 < 2 = 2(z_q + z_k - 1)$,
  violating constraint `(2.6)` (`HLPF_Arxiv.tex`, line 456) (`fig1Network_not_cutset` and
  `fig1Network_not_feasible` in `Papers/arxiv_2204_03707/LambdaConnected.lean`).
- **Resolution**: Both the combinatorial backup-routing feasibility of Figure 1 / Figure 2
  (`fig3b_isComb1bpFeasible`, `fig3d_isComb1bpFeasible`, `fig3c_isHlplfCombFeasible`,
  `fig2_loop_orig_backup_feasible`) and the exact cutset behavior of `fig1y`
  (`fig1Network_cutset2`, `fig1Network_not_cutset`) are formalized explicitly.

### 3. Post-Proposition 4.1 Constraint Replacement (`HLPF_Arxiv.tex`, Section 4, lines 481 and 493)

- **Source statement**: Proposition 4.1 (`HLPF_Arxiv.tex`, lines 469–474) states and proves that
  for nonempty $S \subset V$ with $|S| \le \lambda - 1$, the single-hub inequalities
  `(2.6')` (`HLPF_Arxiv.tex`, lines 471–473, $y(\delta(S)) + y_{kk} \ge \lambda z_k$ for all
  $k \in S$) dominate `(2.6)` (`HLPF_Arxiv.tex`, line 456) and are valid for `(HLPLF-λ)`
  (`HLPF_Arxiv.tex`, lines 445–462). Line 481 then states that in `(HLPLF-λ)` both `(2.6)` and
  `(2.7)` (`HLPF_Arxiv.tex`, line 458) are replaced by `(2.6')`, and line 493 states the
  separation problem for `(2.6')` over proper subsets $S \subset V$ without a cardinality bound.
- **Note**:
  1. Imposing `(2.6')` only for $1 \le |S| \le \lambda - 1$ while dropping
     `(2.6)` for $|S| \ge \lambda$ strictly enlarges the feasible region: two $K_4$
     cliques on `Fin 8` joined by two bridges satisfy all non-cutset `(HLPLF-3)` constraints and
     `(2.6')` for all $1 \le |S| \le 2$ (`twoK4Bridged_isSingleLambdaCut`,
     `twoK4Bridged_non_cutset_constraints`), yet have cut capacity $2 < 3$ across
     $S = \{0, 1, 2, 3\}$ (`twoK4Bridged_not_cutset`, `twoK4Bridged_not_feasible`).
  2. Conversely, imposing `(2.6')` on all nonempty proper subsets $S \subsetneq V$
     excludes valid `(HLPLF-λ)` solutions whenever closed nodes exist ($H \subsetneq V$): the
     `(HLPLF-3)`-feasible network $K_4 \subset \mathrm{Fin}\, 5$ (`k4InFin5_feasible`, with four
     open hubs $\{0, 1, 2, 3\}$ and closed node $4$) violates `(2.6')` on
     $S = \{0, 1, 2, 3\} \subsetneq V$ since $y(\delta(S)) + y_{00} = 0 < 3 = 3 z_0$
     (`k4InFin5_not_isSingleLambdaCut`).
- **Resolution**: Proposition 4.1 holds unconditionally as stated
  (`IsSingleLambdaCut.dominates_cutset`, `IsHlplfLambdaFeasible.isSingleLambdaCut`), and for
  $\lambda \ge 2$ the formulation `(HLPLF-λ)` is equivalent to replacing `(2.7)` and
  `(2.6)` on $2 \le |S| \le \lambda - 1$ by `(2.6')` on
  $1 \le |S| \le \lambda - 1$ while retaining `(2.6)` on $|S| \ge \lambda$
  (`isHlplfLambdaFeasible_iff_reduced` in `Papers/arxiv_2204_03707/LambdaConnected.lean`). Exact
  Gomory–Hu cut-tree separation is proved for both families (`cutTree_separation_iff`,
  `exists_cutTree_separation`, `cutTree_singleLambda_separation_iff`, and
  `exists_violated_singleLambdaCut_iff_cutTree_argmax`).

### 4. Minor Notation Observations (`HLPF_Arxiv.tex`, lines 314 and 368)

- In `(HLPLF-1BP)` (`HLPF_Arxiv.tex`, line 314), the objective display omits the outer
  $\sum_{r \in R}$ summation sign in the expected routing cost term, whereas lines 199, 343,
  and 351 include it explicitly (`SingleBackupModel.lean`).
- In Remark 3.1 (`HLPF_Arxiv.tex`, line 368), the backup arc $(k, l)$ in $\xi^r_{kls}$ is
  written with $(k, l) \in A_s$ rather than $(k, l) \in A$, whereas the objective display
  (line 372) and constraints `(2)`–`(4)` (lines 376–378) range over $(k, l) \in A$
  (`ClusteredBackup.lean`).

## Source & Attribution

- **Title**: *Hub Location with Protection under Link Failures*
- **Author(s)**: Víctor Blanco, Elena Fernández, Yolanda Hinojosa
- **Copyright**: Copyright © 2022 Víctor Blanco, Elena Fernández, Yolanda Hinojosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03707 (`arXiv:2204.03707v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2204_03707/` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or
unproved hypotheses.

- **Formalized mathematical content**:
  - **Section 2 (`Problem.lean`, `BackboneDensity.lean`)**: Complete loop-enabled hub networks
    (`Sym2 V`), discounted inter-hub routing costs $c_{kl} = \alpha(a_k + c'_{kl} + d_l)$, backbone
    admissibility $E_H \subseteq E[H]$, feasible hub walks and cycle-removal shortcutting to simple
    paths, minimum-cost routing path attainment, Bernoulli link-failure random routing costs
    $\mathcal{C}_r$ and exact conditional expectations $E[\mathcal{C}_r \mid \pi_0]$ via
    `TauCeti.Probability.bernoulliMeasure`, and global optimal attainment for `(HLP)`, `(HLP^1)`,
    and combinatorial `(HLPLF)`.
  - **Section 3 & Section 3.1 (`SingleBackupModel.lean`, `ClusteredBackup.lean`)**: Single-arc
    backup model `(HLPLF-1BP)`, derivability of the Marín valid inequalities `(1.7)`–`(1.8)` from
    the base binary constraints, exact bijection and objective agreement between combinatorial
    single-arc backup plans and INLP solutions, bilinear objective rearrangement, linearized MILP
    `(M1)` (`(1.12)`–`(1.14)`) with tight backup failure probabilities and optimal attainment,
    repaired arc-orientation variable-halving optimality (Proposition 3.1), and clustered edge
    failure-probability linearization with $K = 1$ collapse (Remark 3.1).
  - **Section 4 & Section 4.1 (`LambdaConnected.lean`, `BackboneDensity.lean`)**: Cutsets
    $\delta(S)$ via `TauCeti.pairCutCapacity`, `(HLPLF-λ)` MILP `(2.1)`–`(2.9)` and proportional
    backup cost simplification $\bar C^r_{kl} = (1 + \beta) C^r_{kl}$, open-hub lower bound
    $\lambda \le |H|$, surviving backup-path existence and minimum-cost backup-path decoding after
    link failure, $(\lambda - 1)$-edge-connectivity in general and $\lambda$-edge-connectivity
    without loops with Menger edge-disjoint paths, Proposition 4.1 domination and validity of
    `(2.6')` for $1 \le |S| \le \lambda - 1$, reduced formulation equivalence, and Gomory–Hu
    cut-tree separation (`TauCeti.TerminalCut.IsCutTree`) including the $\arg\max_{k \in S}$
    separation criterion.
  - **Figures 1–2 & Section 5.3 (`BackboneDensity.lean`)**: Concrete four-hub network and backup
    routing modes (`fig3a`–`fig3d`) for both non-loop and loop original paths, loop-inclusive and
    loop-excluding backbone density indices $0 \le I_1, I_2 \le 1$ with extremal characterizations,
    and joint intended-domain non-vacuity on $K_4 \subset \mathrm{Fin}\, 5$.
- **Computational / empirical boundary**: Solver CPU-time and MIP-gap tables for Gurobi 9.1.1 on
  the CAB, AP, and TR benchmark datasets (Sections 5.1–5.3) and the 10,000-trial Monte Carlo
  simulation summaries and plots in Section 6 are empirical computational studies rather than
  mathematical theorems.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2204_03707/Problem.lean` | Section 2 `HubNetwork`, `IsBackbone`, `IsFeasibleHubPath`, `pathRoutingCost`, `arcRoutingCost`, cycle-removal shortcutting, Bernoulli failure expectations, and `(HLP)` / `(HLP^1)` / `(HLPLF)` objectives. |
| `Papers/arxiv_2204_03707/SingleBackupModel.lean` | Section 3 `(HLPLF-1BP)` INLP, Marín valid inequalities, combinatorial-to-INLP equivalence, objective rearrangement, and Section 3.1 linearized MILP `(M1)`. |
| `Papers/arxiv_2204_03707/ClusteredBackup.lean` | Section 3.1 Proposition 3.1 arc-orientation optimality (amended statement and literal counterexamples) and Remark 3.1 clustered failure-probability linearization and $K = 1$ reduction. |
| `Papers/arxiv_2204_03707/LambdaConnected.lean` | Section 4 `(HLPLF-λ)` formulation, open-hub and Menger edge-connectivity guarantees, Proposition 4.1 single-hub cutset domination and validity, sharpness counterexamples, and Gomory–Hu cut-tree separation. |
| `Papers/arxiv_2204_03707/BackboneDensity.lean` | Discounted loop cost reduction, global optimal attainment, `(HLPLF-λ)` minimum-cost backup decoding, Gomory–Hu `argmax` separation, Section 5.3 density bounds $I_1, I_2 \in [0, 1]$, Figures 1–2 networks, and joint non-vacuity. |
