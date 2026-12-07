# Power Network Optimization: A Quantum Approach (`arXiv:2212.01625v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization (using standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`) of the mathematical models, QUBO penalty derivations,
degree-reduction identities, CQM–BQM optimality equivalence, and synthetic benchmark
constructions from:

> Giuseppe Colucci, Stan van der Linde, and Frank Phillipson,
> *"Power network optimization: a quantum approach"*, `arXiv:2212.01625v1` (2022).

## Formalization Notes

This document records statement discrepancies identified while formalizing the compiled source
`main_v1.tex` (`arXiv:2212.01625v1`).

### 1. Appendix A.2, Proposition 2 (, `main_v1.tex` lines 699–753): Uniqueness of the Scaling Constant $\alpha_K$

* **Source statement (`arXiv:2212.01625v1`, Appendix A.2, Proposition 2)**:
  For fixed $(\bm{a}, b) \in \mathbb{R}^{n+1}$ with $F = \{\bm{x} \in \{0, 1\}^n \mid
  \bm{a}^\intercal \bm{x} \le b\}$, $c = \min_{\bm{x} \in \{0,1\}^n} \bm{a}^\intercal \bm{x}$, and
  $P(\bm{x}, z) = (\alpha_K(\bm{a}^\intercal \bm{x} - c) - z)^2$ for
  $z \in \{0, 1, \dots, 2^K - 1\}$, Proposition 2 states that the equivalence
  $$\bm{x} \in F \iff \exists z \in \{0, 1, \dots, 2^K - 1\},\ P(\bm{x}, z) \le \frac{1}{4}$$
  holds if and only if $\alpha_K = \frac{2^K - 1/2}{b - c}$.
* **Note**:
  1. **Discrete counterexample for fixed $(\bm{a}, b)$**: Because $\{0, 1\}^n$ is finite, the
     linear form $\bm{a}^\intercal \bm{x}$ takes only finitely many values on $\{0, 1\}^n$. The
     proof of Proposition 2 in `main_v1.tex` (lines 728 and 744) sets
     $\bm{a}^\intercal \bm{x} = b + \frac{1}{\alpha_K}$ in Case (ii) and
     $\bm{a}^\intercal \bm{x} = c - \frac{1}{\alpha_K}$ in Case (iv), which need not be attained by
     any binary vector $\bm{x} \in \{0, 1\}^n$ for a fixed coefficient vector $\bm{a}$. For example,
     when $n = 2$, $\bm{a} = (\frac{1}{2}, 1)$, $b = \frac{1}{2}$, $c = 0$, and $K = 1$, the
     canonical scaling factor is $\alpha_1 = \frac{2^1 - 1/2}{1/2 - 0} = 3$, but $\alpha = 2 \ne 3$
     also satisfies the feasibility equivalence for every $\bm{x} \in \{0, 1\}^2$.
  2. **Negative scaling root on the continuum $[c, \infty)$**: Even when $\bm{a}^\intercal \bm{x}$
     is replaced by a continuous real variable $y \in [c, \infty)$, Case (iv) ($\alpha_K < 0$,
     line 744) assumes $b \ge c - \frac{1}{\alpha_K}$, which fails for
     $\alpha_K = \frac{-1/2}{b - c} < 0$. At $\alpha_K = \frac{-1/2}{b - c}$, the interval
     $y \in [c, b]$ maps onto $[-\frac{1}{2}, 0]$ (covered within distance $\frac{1}{2}$ by the
     single slack value $z = 0$), while $y > b$ maps to $(-\infty, -\frac{1}{2})$ (distance strictly
     greater than $\frac{1}{2}$ from every $z \in \{0, \dots, 2^K - 1\}$). Thus $\alpha_K \ge 0$ is
     needed to exclude the degenerate negative root $\frac{-1/2}{b - c}$.
* **Lean counterexample and amended statements (`Papers/arxiv_2212_01625/InequalityPenalty.lean`)**:
  * Forward direction for any fixed $(\bm{a}, b)$:
    `Papers.arxiv_2212_01625.scaledIneqPenalty_equiv_of_eq_ineqScale`.
  * Discrete counterexample for fixed $(\bm{a}, b)$:
    `Papers.arxiv_2212_01625.exists_ne_ineqScale_scaledIneqPenalty_equiv`.
  * Complete two-root continuum characterization on $[c, \infty)$:
    `Papers.arxiv_2212_01625.continuum_scaledPenalty_equiv_iff_eq_ineqScale_or_neg_half_div`.
  * Repaired nonnegative continuum uniqueness ($\alpha_K \ge 0$):
    `Papers.arxiv_2212_01625.continuum_scaledPenalty_equiv_iff_eq_ineqScale`.
  * Repaired universal binary-vector uniqueness across all $\bm{a} \in \mathbb{R}^n$ ($n \ge 2$,
    $\alpha_K \ge 0$):
    `Papers.arxiv_2212_01625.universal_scaledIneqPenalty_tightLowerBound_equiv_iff_eq_ineqScale`
    and `Papers.arxiv_2212_01625.universal_scaledIneqPenalty_equiv_iff_eq_ineqScale`.

### 2. Section 4.2, Eq. (31) (`main_v1.tex` lines 318–322): Parenthesization of the Scaling Factor in the Sharing Balancing Penalty

* **Source statement (`arXiv:2212.01625v1`, Section 4.2, Eq. (31) and line 322)**:
  Equation (31) prints the balancing constraint penalty with electricity sharing as
  $$P_{\mathrm{bc}}(\bm{v}, \bm{x}, \bm{y}, \bm{z}) = \sum_{p=1}^P \Bigg(
  \frac{2^K - \frac{1}{2}}{c}\Big(c + \sum_{n=1}^N v_{n,p}(w_n - k)\Big) +
  \sum_{\substack{q=1 \\ q \ne p}}^P G(\bm{y}, \bm{z}; q, p) -
  \sum_{a=0}^{K-1} 2^a x_{a,p}\Bigg)^2,$$
  with $c = \frac{1}{2} \sum_{n=1}^N (|w_n - k| - w_n + k) + \sum_{\{n,m\} \in E} w_{n,m}$.
* **Note**:
  The constant $c$ in line 322 adds $\sum_{\{n,m\} \in E} w_{n,m}$ so that $-c$ is a lower bound on
  the combined balancing expression
  $\sum_{n=1}^N v_{n,p}(w_n - k) + \sum_{q \ne p} G(\bm{y}, \bm{z}; p, q)$ from Eq. (13). By the
  general inequality penalty construction of Section 2.2, Eq. (6) and Appendix A.2, Theorem 1 (with
  lower bound $-c$ and upper bound $b = 0$), the scaling factor $\frac{2^K - 1/2}{c}$ must multiply
  the entire shifted constraint
  $c + \sum_{n=1}^N v_{n,p}(w_n - k) + \sum_{q \ne p} G(\bm{y}, \bm{z}; p, q)$. When the closing
  parenthesis is placed before $+\sum_{q \ne p} G(\bm{y}, \bm{z}; q, p)$ as printed in Eq. (31),
  an assignment that strictly violates the balancing constraint with sharing can still achieve a
  penalty below $\frac{1}{4}$.
* **Lean counterexample and amended statements (`Papers/arxiv_2212_01625/SharingQubo.lean`)**:
  * Consistently scaled and printed Eq. (31) variants:
    `Papers.arxiv_2212_01625.sharingBalancePenaltyTerm`,
    `Papers.arxiv_2212_01625.sharingBalancePenalty`,
    `Papers.arxiv_2212_01625.sharingBalancePenaltyTermPrinted`, and
    `Papers.arxiv_2212_01625.sharingBalancePenaltyPrinted`.
  * Counterexample on a 2-vertex complete graph showing an infeasible partition ($E_0 = +1 > 0$)
    with $P_{\mathrm{aux}} = 0$ whose printed penalty term is $(\frac{9}{26})^2 \le \frac{1}{4}$:
    `Papers.arxiv_2212_01625.exists_printed_sharingBalancePenalty_le_quarter_of_infeasible`.
  * Repaired $\frac{1}{4}$-threshold feasibility equivalences for the consistently scaled penalty:
    `Papers.arxiv_2212_01625.clusterExcess_add_linearizedFlow_le_zero_iff_exists_le_quarter` and
    `Papers.arxiv_2212_01625.isBalancedWithSharing_iff_exists_canonical_penalty_le_quarter`.

### 3. Section 4.2 (`main_v1.tex` lines 302 and 341–342): Off-Diagonal Partition Pair Count $|\mathcal{P}|$

* **Source statement (`arXiv:2212.01625v1`, Section 4.2, lines 302 and 341–342)**:
  Line 302 defines $\mathcal{P} = \{(p, q) \in \{1, \dots, P\}^2 \mid p \ne q\}$. Lines 341–342
  state that the size of each of the auxiliary variable vectors $\bm{a}, \bm{y}, \bm{z}$ is
  $|E|(P^2 - 1)$, giving a total variable count of $P(N + K + |E|) + 3|E|(P^2 - 1)$.
* **Note**:
  Removing the $P$ diagonal pairs $(p, p)$ from $\{1, \dots, P\}^2$ leaves
  $|\mathcal{P}| = P^2 - P = P(P - 1)$ off-diagonal pairs rather than $P^2 - 1$ (which differs from
  $P(P - 1)$ for all $P \ge 2$). Thus each of $\bm{a}, \bm{y}, \bm{z}$ indexed over
  $E \times \mathcal{P}$ has $|E| P(P - 1)$ variables, and the total number of binary variables is
  $P(N + K + |E|) + 3|E|P(P - 1)$.
* **Lean declarations (`Papers/arxiv_2212_01625/ElectricitySharing.lean` and `SharingQubo.lean`)**:
  * `Papers.arxiv_2212_01625.card_offDiagPartitionPairs` ($|\mathcal{P}| = P(P - 1)$),
  * `Papers.arxiv_2212_01625.card_offDiagPartitionPairs_eq_sq_sub_self` ($|\mathcal{P}| = P^2 - P$),
  * `Papers.arxiv_2212_01625.card_offDiagPartitionPairs_ne_sq_sub_one` ($|\mathcal{P}| \ne P^2 - 1$
    for $P \ge 2$),
  * `Papers.arxiv_2212_01625.sharing_qubo_var_card`,
  * `Papers.arxiv_2212_01625.sharing_qubo_var_card_ne_printed`.

## Source & Attribution

* **Title**: Power network optimization: a quantum approach
* **Authors**: Giuseppe Colucci (Quantum Quants, Rotterdam, The Netherlands), Stan van der Linde
  (TNO, The Hague, The Netherlands), and Frank Phillipson (TNO, The Hague, The Netherlands;
  Maastricht University, School of Business and Economics, The Netherlands)
* **Copyright**: Copyright © 2022 Giuseppe Colucci, Stan van der Linde, and Frank Phillipson,
  retained under the Creative Commons Attribution 4.0 International license.
* **Source**: <https://arxiv.org/abs/2212.01625> (formalized version: `arXiv:2212.01625v1`,
  submitted 2022-12-03)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: <https://creativecommons.org/licenses/by/4.0/>; full legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>
* **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties
  of any kind, as set forth in Section 5 of the CC BY 4.0 legal code
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2212_01625/` and
  `Papers/arxiv_2212_01625.lean`, together with this `README.md`, are an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2212.01625v1` by
  translating the paper's mathematical definitions, problem formulations, propositions, theorems,
  and proofs into Lean 4. No endorsement by, or affiliation with, the original authors or
  copyright holders is implied.

## Scope of the Formalization

All mathematical definitions, constrained optimization models, QUBO penalty derivations, theorems,
propositions, exact CQM–BQM optimality equivalence without sharing, and synthetic graph
constructions in `arXiv:2212.01625v1` are formalized inside `namespace Papers.arxiv_2212_01625`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms
or external megatheorems:

* **Section 2 & Appendix A.1 (`PenaltyToolbox.lean`)**:
  * Homogeneous QUBO objective $\bm{x}^\intercal Q \bm{x}$ (`quboObjective`), upper-triangular
    matrix folding (`toUpperTriangularQubo`, `quboObjective_toUpperTriangularQubo`), and
    diagonal folding of inhomogeneous QUBOs (`inhomogeneousToUpperTriangularQubo`,
    `quboObj_eq_quboObjective_add_const`), built on `Optimization.IsBinary`,
    `UnitCommitment.IsBinaryVec`, and `Optimization.Qubo.quboObj`.
  * Section 2.1 linear equality constraint penalty $P(\bm{x}) = (\bm{a}^\intercal \bm{x} - b)^2$
    (`eqPenalty`, `eqPenalty_nonneg`, `eqPenalty_eq_zero_iff`).
  * Section 2.2 & Appendix A.1 linear inequality lower bound
    $c = \sum_{a_i < 0} a_i = \frac{1}{2}\sum_i (a_i - |a_i|)$ (`tightLowerBound`,
    `halfAbsLowerBound`, `tightLowerBound_eq_halfAbsLowerBound`, `tightLowerBound_le_dotProduct`,
    `dotProduct_minBinaryVec`, `csInf_dotProduct_isBinaryVec_eq_tightLowerBound`), rescaling
    factor $\alpha_K = \frac{2^K - 1/2}{b - c}$ (`ineqScale`), and the integer-slack penalty
    $P_{\mathrm{int}}(\bm{x}, \bm{z})$ together with its half-integer failure
    (`intSlackPenalty`, `quarter_le_intSlackPenalty_of_half_int`,
    `exists_intSlackPenalty_eq_quarter_of_eq_add_half`).
  * Section 2.3 pairwise degree-reduction penalty
    $M(x_1, x_2, z) = x_1 x_2 - 2 z (x_1 + x_2) + 3 z$ (`degReductionPenalty`,
    `degReductionPenalty_nonneg`, `degReductionPenalty_eq_zero_iff`,
    `one_le_degReductionPenalty_of_ne`, `cubic_degReduction_eq`, `csInf_cubic_degReduction_eq`).
* **Appendix A.2 (`InequalityPenalty.lean`)**:
  * Theorem 1: the $\frac{1}{4}$-threshold feasibility equivalence for the
    approximate inequality penalty
    $P(\bm{x}, \bm{z}) = (\alpha_K(\bm{a}^\intercal \bm{x} - c) - \sum_{i=0}^{K-1} 2^i z_i)^2$
    (`mem_feasibleSet_iff_exists_ineqPenalty_le_quarter`,
    `csInf_ineqPenalty_le_quarter_iff_mem_feasibleSet`,
    `not_mem_feasibleSet_iff_forall_quarter_lt_ineqPenalty`).
  * Proposition 2: forward implication
    (`scaledIneqPenalty_equiv_of_eq_ineqScale`), discrete counterexample to fixed-$(\bm{a}, b)$
    uniqueness (`exists_ne_ineqScale_scaledIneqPenalty_equiv`), and repaired continuum and
    universal uniqueness theorems
    (`continuum_scaledPenalty_equiv_iff_eq_ineqScale_or_neg_half_div`,
    `continuum_scaledPenalty_equiv_iff_eq_ineqScale`,
    `universal_scaledIneqPenalty_tightLowerBound_equiv_iff_eq_ineqScale`,
    `universal_scaledIneqPenalty_equiv_iff_eq_ineqScale`).
  * Proposition 3: exact minimum penalty
    $\min_{\bm{z} \in \{0, 1\}^K} P(\bm{x}, \bm{z}) =
    \frac{1}{4} + \alpha_K \varepsilon + (\alpha_K \varepsilon)^2$ for infeasible
    $\bm{x} \notin F$ with violation $\varepsilon = \bm{a}^\intercal \bm{x} - b$
    (`ineqPenalty_ones_eq`, `le_ineqPenalty_of_not_mem_feasibleSet`,
    `csInf_ineqPenalty_eq_of_not_mem_feasibleSet`).
* **Sections 3.1 & 4.1 Setup (`GraphPartitioning.lean`)**:
  * Binary partition assignments $\bm{v} \in \mathbb{B}^{P N}$ (`IsBinaryAssignment`,
    `finite_isBinaryAssignment`), one-hot constraint $\sum_{p=1}^P v_{n,p} = 1$ (`IsOneHot`),
    quadratic one-hot penalty $P_{\mathrm{oh}}(\bm{v})$ (`oneHotPenalty`,
    `oneHotPenalty_eq_zero_iff`, `one_le_oneHotPenalty_of_not_isOneHot`), unique-cluster
    characterization (`IsBinaryAssignment.isOneHot_iff_existsUnique`), and partition bijection
    (`assignmentOfPartition`, `assignmentOfPartition_injective`,
    `exists_assignmentOfPartition_of_isBinary_isOneHot`).
  * Cluster sizes (`clusterSize`), intra-cluster edge indicators (`edgeSameClusterWeight`),
    internal edge sum (`internalEdgeSum`), cut-edge count (`cutEdgeWeight`), and graph partitioning
    objective Hamiltonian $H(\bm{v})$ (`partitionObjective`, plus comparison with the per-cluster
    summation scope `partitionObjectivePerCluster_eq_add_const`).
  * Self-sufficiency balancing constraint (`clusterExcess`, `IsBalanced`,
    `clusterExcess_le_zero_iff_avg_le`) and lower bound
    $c = \frac{1}{2}\sum_{n \in V} (w_n - k - |w_n - k|)$ (`balanceLowerBound`,
    `balanceLowerBound_le_clusterExcess`).
* **Sections 4.1 & 5.1 Without Sharing (`NoSharingQubo.lean`)**:
  * Balancing constraint penalty $P_{\mathrm{bc}}(\bm{v}, \bm{x}; K)$ (`balancePenaltyTerm`,
    `balancePenalty`, `clusterExcess_le_zero_iff_exists_balancePenaltyTerm_le_quarter`,
    `isBalanced_iff_exists_forall_balancePenaltyTerm_le_quarter`,
    `exists_balancePenalty_le_of_isBalanced`, `le_balancePenalty_of_not_isBalanced`), full QUBO
    Hamiltonian without electricity sharing (`quboHamiltonianNoSharing`), and exact variable
    count $P(|V| + K)$ (`noSharing_qubo_var_card`).
  * Section 5.1 exact CQM–BQM optimality equivalence (`exists_cqm_optimal_noSharing`,
    `exists_bqm_minimizer_noSharing`, `bqm_minimizer_cqm_optimal_of_bounds`,
    `exists_qubo_params_cqm_eq_bqm`).
* **Sections 3.2 & 4.2 Flows and Linearization (`ElectricitySharing.lean`)**:
  * Skew-symmetric inter-partition flows $F(\bm{v}; p, q) = -F(\bm{v}; q, p)$
    (`IsSkewSymmetricFlow`), balancing constraint with electricity sharing
    (`clusterExcessWithSharing`, `IsBalancedWithSharing`), and global surplus conservation
    (`sum_clusterExcessWithSharing_eq_sum_clusterExcess`,
    `sum_weights_le_of_isBalancedWithSharing`).
  * Cross-cluster edge indicators $v_{n,p} v_{m,q} + v_{m,p} v_{n,q}$ (`edgeCrossClusterWeight`),
    cubic inter-partition flow $F(\bm{v}, \bm{f}; p, q)$ (`partitionFlow`), off-diagonal partition
    pairs $\mathcal{P} = \{(p, q) \mid p \ne q\}$ (`offDiagPartitionPairs`,
    `card_offDiagPartitionPairs`, `card_offDiagPartitionPairs_ne_sq_sub_one`), ordered edge
    endpoints (`edgeMin`, `edgeMax`), and degree-reduced linear flow $G(\bm{y}, \bm{z}; p, q)$
    (`linearizedFlow`, `partitionFlow_eq_linearizedFlow_of_aux_eq`).
* **Section 4.2 QUBO With Electricity Sharing (`SharingQubo.lean`)**:
  * Eq. (32) auxiliary degree-reduction penalty $P_{\mathrm{aux}}$ (`auxDegreeReductionPenalty`,
    `auxDegreeReductionPenalty_eq_zero_iff`, `one_le_auxDegreeReductionPenalty_of_ne`,
    `canonicalAuxA`, `canonicalAuxY`, `canonicalAuxZ`).
  * Balancing lower-bound constant $c$ with sharing (`sharingBalanceConstant`), consistently scaled
    balancing penalty (`sharingBalancePenalty`,
    `clusterExcess_add_linearizedFlow_le_zero_iff_exists_le_quarter`,
    `isBalancedWithSharing_iff_exists_canonical_penalty_le_quarter`), literally printed Eq. (31)
    variant (`sharingBalancePenaltyPrinted`) with infeasible 2-vertex counterexample
    (`exists_printed_sharingBalancePenalty_le_quarter_of_infeasible`), full Eq. (33) QUBO
    Hamiltonian (`quboHamiltonianWithSharing`), and exact variable count
    $P(|V| + K + |E|) + 3|E|P(P - 1)$ (`sharing_qubo_var_card`,
    `sharing_qubo_var_card_ne_printed`).
* **Section 5.2 Synthetic Two-Clique Benchmark (`TwoCliqueBenchmark.lean`)**:
  * Figure 1 (`images/clique_graphs.tex`) two-clique barbell graph (`twoCliqueGraph`), exact edge
    count $m(m - 1) + 1$ (`card_edgeFinset_twoCliqueGraph`), cut weight $1$
    (`cutEdgeWeight_twoCliqueAssignment`), and global CQM optimality of `twoCliqueAssignment m`
    among all binary one-hot partitions (`twoClique_cutEdgeWeight_ge_one_of_nonconst`,
    `partitionObjective_twoCliqueAssignment_le`,
    `partitionObjective_twoCliqueAssignment_benchmark_le`).
  * Non-constant surplus profile `twoCliqueSurplus` satisfying both Property (1) (clique average
    $0.45$, hence balanced at $k = 0.5$: `avg_twoCliqueSurplus_clique_zero`,
    `avg_twoCliqueSurplus_clique_one`, `isBalanced_twoCliqueAssignment`,
    `balanceLowerBound_twoClique_lt_zero`) and Property (2) (strictly more than $1/3$ of all
    $2^{2m}$ partitions violate balance for all $m \ge 2$: `violatingPartitions`,
    `card_lt_three_mul_card_violatingPartitions`, `twoClique_more_than_one_third_violate`).

Sections 4.3, 4.4, 5.1 (hand/brute-force numerical checks), 5.2 (D-Wave QPU minor-embedding
timings), and 5.3 describe empirical hyperparameter grid search, hardware minor-embedding runtime
measurements, and 10-second heuristic solver comparisons on the SciGRID German transmission
network dataset; these empirical benchmark tables are not mathematical theorems.

## Module Structure

| Module | Sections Covered | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2212_01625/PenaltyToolbox.lean` | Section 2, Appendix A.1 | QUBO objective, matrix folding, equality/inequality penalties, degree reduction |
| `Papers/arxiv_2212_01625/InequalityPenalty.lean` | Appendix A.2 | Theorem 1, Proposition 2 + discrete counterexample & repairs, Proposition 3 |
| `Papers/arxiv_2212_01625/GraphPartitioning.lean` | Sections 3.1, 4.1 | Graph partitioning model, one-hot penalty, objective, cluster excess, lower bound |
| `Papers/arxiv_2212_01625/NoSharingQubo.lean` | Sections 4.1, 5.1 | Balancing penalty, no-sharing QUBO Hamiltonian, variable count, CQM–BQM equivalence |
| `Papers/arxiv_2212_01625/ElectricitySharing.lean` | Sections 3.2, 4.2 | Skew-symmetric flows, cross-cluster weights, off-diagonal pairs, linearized flow |
| `Papers/arxiv_2212_01625/SharingQubo.lean` | Section 4.2 | Degree-reduction penalty, sharing balancing penalties + Eq. (31) counterexample, Eq. (33) |
| `Papers/arxiv_2212_01625/TwoCliqueBenchmark.lean` | Section 5.2, Figure 1 | Two-clique barbell graph, edge count, global optimality, surplus Properties (1)–(2) |
| `Papers/arxiv_2212_01625.lean` | All | Umbrella module re-exporting all formalization modules |
