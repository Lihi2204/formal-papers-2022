# Preference-Aware Inverse Optimization (`arXiv:2212.05201`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `[propext, Classical.choice, Quot.sound]`) of the mathematical framework, optimization formulations, and algorithmic convergence results in Farzin Ahmadi, Tinglong Dai, and Kimia Ghobadi, *"You Are What You Eat: A Preference-Aware Inverse Optimization Approach"*.

## Formalization Notes

Source: Farzin Ahmadi, Tinglong Dai, Kimia Ghobadi, *"You Are What You Eat: A Preference-Aware Inverse Optimization Approach"*, `arXiv:2212.05201` (2022-12-09). All line numbers refer to the compiled sections of `main.tex` (excluding commented-out blocks).

---

### 1. Forward Optimization Sign Convention (Equation (1) vs. Equation (2) / Equation (4))

- **Source location**: Equations (1) (lines 394–400), (2b)–(2c) (lines 410–411), (4b)–(4c), (4g) (lines 531–532, 537), Proposition 3 (line 549), and Theorem 1 (lines 555–557).
- **Note**: Formulation `(1)` states the forward problem $\mathrm{FO}(\mathbf{c}, \Omega)$ as maximizing $\mathbf{c}^\top \mathbf{x}$ subject to $\mathbf{A}\mathbf{x} \ge \mathbf{b}$, whereas the dual constraints $\mathbf{A}^\top \mathbf{y} = \mathbf{c}$, $\mathbf{y} \ge \mathbf{0}$, and strong duality $\mathbf{c}^\top \mathbf{z} = \mathbf{b}^\top \mathbf{y}$ in `(2)` and `(4)` correspond by weak LP duality to **minimizing** $\mathbf{c}^\top \mathbf{x}$ over $\mathbf{A}\mathbf{x} \ge \mathbf{b}$ (equivalently maximizing $(-\mathbf{c})^\top \mathbf{x}$).
- **Lean counterexample**:
  - `Papers.arxiv_2212_05201.exists_isIOOptimal_not_isForwardMaxOptimal` (`Foundations.lean`): On $\Omega = [1, 5] = \{x \in \mathbb{R} : x \ge 1,\; -x \ge -5\}$ (satisfying Slater's strict interior condition at $x_0 = 3$ and nonzero constraint rows) with observation $X_0 = \{1\}$ and loss $\mathcal{D}(z, X_0) = \|z - 1\|$, $(c^*, y^*, z^*, E^*) = (1, (1, 0), 1, 0)$ is optimal for `IO` with zero loss, yet $\max_{x \in [1, 5]} 1 \cdot x = 5 > 1$, so $z^* = 1$ fails forward maximization for $c^* = 1$.
  - `Papers.arxiv_2212_05201.exists_isMIBPOptimal_not_isMLIOMaxOptimal` (`BilinearModel.lean`): Same polyhedron and $L = 1$ show an `MLIO-MIBP` optimum failing literal maximization `MLIO` (`IsMLIOMaxFeasible`).
- **Amended statements**: Dual-consistent forward minimization (`IsForwardMinOptimal`, `IsMLIOFeasible`, `IsMLIOOptimal`) agrees with `IO` and `MLIO-MIBP`, while `isForwardMinOptimal_iff_isForwardMaxOptimal_neg` and `isMLIOMaxOptimal_iff_neg` translate between the minimization and maximization conventions by negating $c$.

---

### 2. Unconstrained ($\Omega = \mathbb{R}^n$) and Non-Slater Zero-Cost Edge Cases in `IO` / Appendix Proofs

- **Source location**: Section 3.1 prose after Equation (2) (line 421: *"when $\Omega \neq \emptyset$, $\mathrm{IO}$ is feasible for any $\mathbf{X}_0$ and for any metric $\mathcal{D}$"*), constraint (3e) (line 437: $\mathbf{c}_l = \mathbf{0} \iff \Omega = \mathbb{R}^n$), and Appendix proofs of Propositions 1, 2, 4, and 5 (lines 932–939, 957–963).
- **Note**:
  1. When $\Omega = \mathbb{R}^n$ is written in inequality form with zero matrix $\mathbf{A} = \mathbf{0}$ and negative bound $b = -1$ ($0 \cdot x \ge -1$), $\Omega$ is nonempty, yet the `IO` constraints $\mathbf{A}^\top \mathbf{y} = \mathbf{c}$, $\sum_j y_j = 1$, $\mathbf{y} \ge \mathbf{0}$, and $\mathbf{c}^\top \mathbf{z} = \mathbf{b}^\top \mathbf{y}$ require $\mathbf{c} = \mathbf{0}$ and $0 = -1$, making `IO` infeasible.
  2. When $\Omega \neq \mathbb{R}^n$ has all nonzero rows in $\mathbf{A}$ but fails Slater's strict feasibility condition, `IO` can satisfy $\sum_j y_j = 1$, $\mathbf{y} \ge \mathbf{0}$, and $\mathbf{A}^\top \mathbf{y} = \mathbf{0}$, producing $\mathbf{c} = \mathbf{0}$ in violation of condition `(3e)` ($\mathbf{c}_l = \mathbf{0} \iff \Omega = \mathbb{R}^n$) of `MLIO`. Consequently, deriving condition `(3e)` of `MLIO` directly from an arbitrary `IO` dual solution (as in Propositions 1–2 and 4–5) requires separating $\Omega = \mathbb{R}^n$, assuming Slater's condition, or re-selecting a nonzero supporting cost vector from $\Omega^{\mathrm{opt}}$ when $\mathbf{A}$ has nonzero rows.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_05201.not_exists_isIOFeasible_of_strict_slack_zero_matrix` (`Foundations.lean`): $A = 0$, $b = (-1)$ yields $\Omega = \mathbb{R}$ nonempty with no feasible `IO` solution.
  - `Papers.arxiv_2212_05201.exists_isIOFeasible_cost_zero_of_singleton_zero` (`Foundations.lean`): $\Omega = \{0\}$ via $x \ge 0,\; -x \ge 0$ (all rows nonzero, $\Omega \neq \mathbb{R}$) admits the `IO`-feasible solution $(c, y, z, E) = (0, (1/2, 1/2), 0, \mathrm{id})$ with $c = 0$.
- **Amended statements**: Propositions 1 and 2 (`exists_isMLIOFeasible`, `exists_isMLIOFeasible_of_partition`, `mlioProjectedPartitions_eq_allPartitions`) hold unconditionally for every nonempty polyhedron $\Omega$ by splitting on $\Omega = \mathbb{R}^n$ vs. $\Omega \neq \mathbb{R}^n$ (choosing an active nonzero boundary constraint of $\Omega$); Proposition 4 and Proposition 5 hold with exact cost vectors under Slater's condition (`IsSeqMLIOSolution.isMLIOFeasible_of_slater`, `embMLIORunWith_isMLIOFeasible`) and after cost re-selection under nonzero rows (`IsSeqMLIOSolution.exists_cost_isMLIOFeasible`).

---

### 3. Cost-Vector Normalization and Slater Condition in Theorem 1

- **Source location**: Theorem 1 (lines 555–557) and Appendix proof (lines 951–953).
- **Note**: Theorem 1 states that $(\mathbf{x}^*, \mathbf{v}^*, \mathbf{Y}^*, \mathbf{C}^*, \mathbf{E}^*)$ is optimal for $\mathrm{MLIO\text{-}MIBP}(\mathbf{X}_0, \Omega, L)$ if and only if there exists a partition $\bar{\mathbf{X}} \in \mathbf{P}_L(\mathbf{X})$ such that $(\bar{\mathbf{X}}, \mathbf{x}^*, \mathbf{C}^*)$ is optimal for $\mathrm{MLIO}(\mathbf{X}, \Omega, L)$. Even under the dual-consistent minimization convention, exact cost-vector equality fails in both directions without additional conditions:
  1. **`MLIO` $\to$ `MIBP` scaling mismatch**: `MLIO` requires only $\mathbf{c}_l \neq \mathbf{0}$ (and is positively homogeneous in $\mathbf{c}_l$), whereas `MLIO-MIBP` forces $\mathbf{C}_l = \mathbf{A}^\top \mathbf{y}_l$ to lie in the convex hull of the rows of $\mathbf{A}$ ($\sum_i y_{l,i} = 1$, $\mathbf{y}_l \ge \mathbf{0}$). Thus an `MLIO` optimum with large $\|\mathbf{C}^*_l\|$ may admit no feasible `MIBP` multipliers $(\mathbf{v}^*, \mathbf{Y}^*, \mathbf{E}^*)$ unless positively rescaled.
  2. **`MIBP` $\to$ `MLIO` zero-cost obstruction**: Without Slater's condition, an `MIBP` optimum may choose $\mathbf{C}^*_l = \mathbf{0}$ on a proper polyhedron $\Omega \neq \mathbb{R}^n$, violating `(3e)` of `MLIO`.
- **Lean counterexamples**:
  - `Papers.arxiv_2212_05201.exists_isMLIOOptimal_not_exists_isMIBPOptimal_same_cost` (`BilinearModel.lean`): On $\Omega = [1, 5]$ ($x \ge 1,\; -x \ge -5$, Slater at $3$, all rows nonzero) and $X_0 = \{1\}$, $C^* = (2)$ is `MLIO`-optimal with zero loss, while $A^\top y \in [-1, 1]$ precludes any `MIBP`-feasible multipliers for $C^* = (2)$.
  - `Papers.arxiv_2212_05201.exists_isMIBPOptimal_not_isMLIOOptimal_without_slater` (`BilinearModel.lean`): On $\Omega = \{0\}$ ($x \ge 0,\; -x \ge 0$) with $X_0 = \{0\}$, $C^* = 0$ via $y^* = (1/2, 1/2)$ is `MLIO-MIBP`-optimal with zero loss, yet fails `IsMLIOFeasible`.
- **Amended statements**:
  - Forward equivalence under Slater's condition with identical `(xStar, CStar)`: `IsMIBPOptimal.isIndexedMLIOOptimal_of_slater` and `IsSetMIBPOptimal.isMLIOOptimal_of_slater`.
  - Converse equivalence under nonzero rows and $\Omega \neq \mathbb{R}^n$ up to positive scaling $s_l \cdot C^*_l$: `exists_smul_isMIBPOptimal_of_isIndexedMLIOOptimal` and `exists_smul_isSetMIBPOptimal_of_isMLIOOptimal`.
  - Exact bidirectional equivalence for fixed `(xStar, CStar)` (under Slater, nonzero rows, and simplex image condition): `isSetMIBPOptimal_iff_exists_partition_isMLIOOptimal`.
  - Exact bidirectional equivalence on `(X_part, xStar)` without Slater (under `[Nonempty m]` and nonzero rows): `exists_isSetMIBPOptimal_iff_exists_isMLIOOptimal` and objective equality `IsSetMIBPOptimal.mibpObj_eq_of_isMLIOOptimal`.

---

### 4. Zero-Improvement Partition Overwrite in `EMB-MLIO` Algorithm 1 Line 18 and Theorem 2 Case 2

- **Source location**: Algorithm 1 (lines 669–671, step 18: if $\mathbf{D}(\mathbf{X}^{\mathrm{New}}, \mathbf{x}) = \mathbf{D}(\mathbf{X}, \mathbf{x})$ then $\mathbf{X}_1, \dots, \mathbf{X}_L \gets \mathbf{X}^{\mathrm{New}}_1, \dots, \mathbf{X}^{\mathrm{New}}_L$ and **STOP**) and Theorem 2 (lines 695–697; Appendix Case 2, line 982).
- **Note**: In Case 2 of Algorithm 1, the reassigned partition $\mathbf{X}^{\mathrm{New}}$ differs from $\mathbf{X}$ solely on observations whose minimum cluster distance is tied, leaving the objective value unchanged for the fixed representatives $\mathbf{x}$. Because Algorithm 1 overwrites $\mathbf{X} \gets \mathbf{X}^{\mathrm{New}}$ and terminates immediately without re-solving $\mathrm{IO}$ for $\mathbf{X}^{\mathrm{New}}$, the representatives $\mathbf{x}$ were optimized for $\mathbf{X}$ rather than $\mathbf{X}^{\mathrm{New}}$. As a result, $(\mathbf{X}^{\mathrm{New}}, \mathbf{x}, \mathbf{c})$ always satisfies condition `(i)` of partial optimality (Definition 1), but need not satisfy condition `(ii)` (optimality of $\mathbf{x}$ over $(\Omega^{\mathrm{opt}})^L$ for fixed partition $\mathbf{X}^{\mathrm{New}}$).
- **Lean counterexample**:
  - `Papers.arxiv_2212_05201.exists_embLiteral_not_isPartialOptimalMLIO` (`Algorithms.lean`): On the square $\Omega = [0, 4]^2$ (satisfying Slater's condition at $(2, 2)$ and nonzero constraint rows) with squared Euclidean distance, sample $X = \{(0, 0), (2, 2), (6, -2)\}$, and initial partition $P_0 = (\{(0, 0)\}, \{(2, 2), (6, -2)\})$, solving `IO` yields $x = ((0, 0), (4, 0))$ with total loss $0 + 16 = 16$. Since $(2, 2)$ is equidistant (squared distance $8$) from $(0, 0)$ and $(4, 0)$, canonical least-index tie-breaking moves $(2, 2)$ into cluster $0$, producing $P_{\mathrm{new}} = (\{(0, 0), (2, 2)\}, \{(6, -2)\}) \neq P_0$ with equal objective $D(P_{\mathrm{new}}, x) = 16$. Literal Algorithm 1 (`embLiteralRun`) returns $(P_{\mathrm{new}}, ((0, 0), (4, 0)), c)$, which fails condition `(ii)` because $(0, 1) \in \Omega^{\mathrm{opt}}$ achieves $D(P_{\mathrm{new}}, ((0, 1), (4, 0))) = (1 + 5) + 8 = 14 < 16$.
- **Formalized statement**: Returning the pre-reassignment partition `(P, x, c)` when $D(P_{\mathrm{new}}, x) = D(P, x)$ (`embMLIORunWith` / `embMLIORun`) preserves `MLIO` feasibility, non-strict improvement over `SEQ-MLIO`, and the finite iteration upper bound $|\mathbf{P}_L(\mathbf{X})|$, while restoring both conditions `(i)` and `(ii)` of Definition 1 (`isPartialOptimalMLIO_embMLIORun`, `isIndexedPartialOptimalMLIO_embMLIORunWith`, and `embMLIORunWith_exists_cost_isPartialOptimalMLIO`).

## Source & Attribution

- **Title**: *You Are What You Eat: A Preference-Aware Inverse Optimization Approach*
- **Author(s)**: Farzin Ahmadi, Tinglong Dai, Kimia Ghobadi
- **Copyright**: Copyright © 2022 Farzin Ahmadi, Tinglong Dai, Kimia Ghobadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.05201 (`arXiv:2212.05201v1`, 2022-12-09); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Included theory (§§3.1–3.3, §§4.1–4.3, Appendix)**:
  - Forward linear optimization (`FO`), simplex-normalized inverse learning (`IO`), polyhedral optimal-boundary characterization (`\Omega^{opt} = \partial\Omega`), global attainment for `IO` and `MLIO`, feasibility and all-partition coverage (`Propositions 1–2`), and reductions (`\Omega = \mathbb{R}^n` and `L = 1`).
  - Mixed-integer bilinear program (`MLIO-MIBP`), binary assignment matrix–partition bijection, global attainment, per-cluster `IO` optimality reduction (`Proposition 3`), and equivalence / rescaling theorems (`Theorem 1`).
  - Sequential `SEQ-MLIO` feasibility and strict suboptimality (`Proposition 4`), partial optimality (`Definition 1`), embedded `EMB-MLIO` algorithm (`Algorithm 1`), iterate and terminal feasibility (`Proposition 5`), improvement over `SEQ-MLIO` (`Proposition 6`), strict objective descent and at-most-once partition visitation (`Lemma 1`), finite convergence bound (`Proposition 7`), partial optimality at termination (`Theorem 2`), and the two-dimensional polyhedral illustration (`Example 1`).
- **Outside mathematical theorem scope**: Synthetic random sampling and Gurobi numerical solver runtimes (`Example 1` Table 2) and the empirical 900-patient NHANES / DASH dietary data-analysis case study (`Section 5`) are empirical experiments rather than general mathematical theorems; the exact polyhedron and mixed feasible/infeasible benchmark structure of `Example 1` are formalized in `Algorithms.lean`.
- **Statement discrepancies**: Four discrepancies between literal compiled statements and hypotheses/conventions (sign convention in `FO` vs `IO`/`MIBP`, degenerate `\Omega = \mathbb{R}^n` / non-Slater zero-cost cases in `IO`, simplex cost scaling and Slater regularity in `Theorem 1`, and Case 2 partition overwrite in `Algorithm 1` / `Theorem 2`) are resolved with explicit Lean counterexamples and amended theorems in `## Formalization Notes`.

## Modules and Section Mapping

| Source section | Source references (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| §3.1 `FO`, `\Omega^{opt}`, `IO` | Equation (1), Equation (2) | [`Foundations.lean`](Papers/arxiv_2212_05201/Foundations.lean) | `polyhedronOmega`, `IsForwardMinOptimal`, `IsForwardMaxOptimal`, `omegaOptSet_polyhedronOmega_eq_frontier`, `IsIndexedIOFeasible`, `IsIOOptimal`, `exists_isIOOptimal_of_nonempty_ne_univ` |
| §3.2 `MLIO` model & props | Equation (3), Proposition 1, Proposition 2 | [`Foundations.lean`](Papers/arxiv_2212_05201/Foundations.lean) | `mlioObj`, `IsMLIOFeasible`, `IsMLIOOptimal`, `IsMLIOMaxOptimal`, `exists_isMLIOFeasible`, `mlioProjectedPartitions_eq_allPartitions`, `exists_isMLIOOptimal_of_nonempty`, `isMLIOOptimal_univ_iff`, `isMLIOOptimal_fin_one_iff` |
| §3.3 `MLIO-MIBP` | Equation (4), Proposition 3, Theorem 1 | [`BilinearModel.lean`](Papers/arxiv_2212_05201/BilinearModel.lean) | `IsBinaryClusterMatrix`, `binaryClusterMatrixEquivPartition`, `mibpObj`, `IsMIBPFeasible`, `IsSetMIBPOptimal`, `exists_isMIBPOptimal_of_nonempty_ne_univ`, `IsSetMIBPOptimal.isIOOptimal`, `IsSetMIBPOptimal.isMLIOOptimal_of_slater`, `exists_smul_isSetMIBPOptimal_of_isMLIOOptimal`, `isSetMIBPOptimal_iff_exists_partition_isMLIOOptimal`, `exists_isSetMIBPOptimal_iff_exists_isMLIOOptimal` |
| §4.1 `SEQ-MLIO` | Proposition 4 | [`Algorithms.lean`](Papers/arxiv_2212_05201/Algorithms.lean) | `IsIndexedSeqMLIOSolution`, `IsSeqMLIOSolution`, `exists_isSeqMLIOSolution_of_voronoi`, `IsSeqMLIOSolution.isMLIOFeasible_of_slater`, `IsSeqMLIOSolution.exists_cost_isMLIOFeasible`, `exists_seqMLIO_strictly_suboptimal` |
| §4.2 `EMB-MLIO` | Definition 1, Proposition 5, Proposition 6, Algorithm 1, Lemma 1, Proposition 7, Theorem 2 | [`Algorithms.lean`](Papers/arxiv_2212_05201/Algorithms.lean) | `IsPartialOptimalMLIO`, `IsMLIOOptimal.isPartialOptimalMLIO`, `canonicalIOSolver`, `embReassign`, `embNextPartition`, `embTrace`, `embMLIORun`, `embLiteralRun`, `embMLIORunWith_isMLIOFeasible`, `embMLIORun_vs_seqMLIO`, `embTrace_pairwise_ne`, `embActiveSequence_pairwise_ne`, `embMLIORun_card_bound`, `isPartialOptimalMLIO_embMLIORun`, `exists_embLiteral_not_isPartialOptimalMLIO` |
| §4.3 2D illustration | Example 1 | [`Algorithms.lean`](Papers/arxiv_2212_05201/Algorithms.lean) | `example1Matrix`, `example1Rhs`, `example1Omega`, `example1Sample`, `example1Sample_mixed_feasibility`, `example1Sample_seqMLIO_and_embMLIO` |

Root re-export umbrella: [`../arxiv-2212.05201.lean`](Papers/arxiv_2212_05201/).
