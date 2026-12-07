# Round and Sleek Topological Spaces (`arXiv:2210.15311`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX text of Jitender Singh, *Round and sleek topological spaces* (`arXiv:2210.15311`, submitted 2022-10-27), in `main.tex`.

### 1. Open-Subset Localization for Round Maps (Section 2, Proposition 2.6(a), `main.tex:169-184`)

- **Source statement**: For a continuous map $f : X^2 \to \mathbb{R}_0$, if $f$ restricts to a round map on every proper nonempty open subset of $X$ and $X$ is Hausdorff, then $f$ is a round map for $X$.
- **Note**: On any two-point discrete Hausdorff space $X$ (satisfying the standing assumption $|X| \ge 2$), every proper nonempty open subset is a singleton, which itself has no proper nonempty open subsets; thus the restriction condition holds vacuously for every continuous $f : X^2 \to \mathbb{R}_0$, whereas no nontrivial discrete space admits a round map. Moreover, `main.tex:183` of the proof asserts that in a general Hausdorff space a point $x \notin U$ can be separated from an open set $U$ by a disjoint open neighborhood $V \ni x$, which holds for closed sets or points in Hausdorff spaces but not for arbitrary open sets $U$.
- **Counterexample in Lean**: `bool_discrete_counterexample_prop_p2a` in [`BasicProperties.lean`](Papers/arxiv_2210_15311/BasicProperties.lean) (using `WithTopology Bool ⊥` and $f \equiv 0$).
- **Formalized statement**: `isRoundMap_of_forall_proper_nonempty_isOpen` and `isRoundMap_iff_forall_proper_nonempty_isOpen` in [`BasicProperties.lean`](Papers/arxiv_2210_15311/BasicProperties.lean), valid for every $T_1$ space having at least three distinct points.

### 2. Converse Generalized-Ball Characterization for Sleek Maps (Section 2, Proposition 2.8(b) and Section 4, Remark, `main.tex:226-238` and `main.tex:407-414`)

- **Source statement**: Assuming $|X| \ge 2$, $f : X^2 \to \mathbb{R}_0$ continuous, and $f(x, x) = 0$ for all $x \in X$, $f$ is a sleek map for $X$ if and only if $B_f^\circ[x, r] = B_f(x, r)$ for all $x \in X$ and $r > 0$.
- **Note**: In the proof of the converse (`main.tex:237`), knowing $f(x, y) = 0$ is used to deduce $B_f[x, 0] = \{x\}$ (requiring $f(x, u) = 0 \implies x = u$). Without the zero-set separation assumption $f(x, y) = 0 \implies x = y$, the identically zero map $f \equiv 0$ on $X = \mathbb{R}$ satisfies all hypotheses and $B_f^\circ[x, r] = \mathbb{R} = B_f(x, r)$ for every $x \in \mathbb{R}$ and $r > 0$, yet $f \equiv 0$ is not sleek.
- **Counterexample in Lean**: `zeroMap_real_counterexample_prop_p3b` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean).
- **Formalized statement**: `isSleekMap_of_interior_roundClosedBall_eq` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean), assuming `Nontrivial X` and `∀ x y, f (x, y) = 0 → x = y`.

### 3. Converse $T_1$ Generalized-Ball Equivalence for Round Maps (Section 2, Corollary 2.10, `main.tex:246-251`)

- **Source statement**: For a $T_1$-space $X$ and a continuous map $f : X^2 \to \mathbb{R}_0$ with $f(x, x) = 0$ for all $x \in X$, $f$ is a round map for $X$ if and only if $\overline{B_f(x, r)} = B_f[x, r]$ for all $x \in X$ and $r > 0$.
- **Note**: The proof invokes Proposition 2.9 (`main.tex:239-241`, showing $f(x, y) = 0 \implies x = y$ for round maps on $T_1$ spaces) before roundness of $f$ is established. Without explicitly including $f(x, y) = 0 \implies x = y$, the identically zero map $f \equiv 0$ on $X = \mathbb{R}$ satisfies $\overline{B_f(x, r)} = \mathbb{R} = B_f[x, r]$ for all $r > 0$, yet is not round.
- **Counterexample in Lean**: `zeroMap_real_counterexample_cor_c3` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean).
- **Formalized statement**: `isRoundMap_iff_closure_ball_and_eq_of_zero` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean), conjoining `∀ x y, f (x, y) = 0 → x = y` on the right-hand side.

### 4. Connected-Component Union Criterion (Section 2, Proposition 2.12, `main.tex:259-267`)

- **Source statement**: A locally connected Hausdorff space $X$ is round (respectively sleek) if and only if for every pair of distinct connected components $C_1, C_2$ of $X$, $C_1 \cup C_2$ is round (respectively sleek) in the subspace topology.
- **Note**: When $X$ is connected, there are no pairs of distinct connected components, so the pairwise-union condition holds vacuously regardless of whether $X$ is round or sleek. For sleekness, the compact unit interval $[0, 1]$ is nontrivial, Hausdorff, locally connected, and connected, yet not sleek. For both roundness and sleekness simultaneously, the Kirch arithmetic space (`KirchSpace`) is nontrivial, Hausdorff, locally connected, and connected, yet every continuous $\mathbb{R}_{\ge 0}$-valued function on it is constant, so it is neither round nor sleek.
- **Counterexamples in Lean**: `unitInterval_counterexample_prop_p7_sleek` and `kirchSpace_not_isRoundSpace_not_isSleekSpace` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean).
- **Amended theorems**: `isRoundSpace_iff_forall_pair_connectedComponent` and `isSleekSpace_iff_forall_pair_connectedComponent` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean), adding the hypothesis `¬ ConnectedSpace X` (and `[Nonempty X]`, without requiring `T2Space`).

### 5. Product Spaces and Roundness (Section 2, Proposition 2.13(a), `main.tex:268-280`)

- **Source statement**: For a nonempty index set $J$ and spaces $(X_\alpha)_{\alpha \in J}$, $\prod_{\alpha \in J} X_\alpha$ is round if and only if $X_\alpha$ is round for every $\alpha \in J$.
- **Note**: Both implications fail in general:
  1. *(Product round does not imply every factor is round)*: `WithTopology Bool ⊥ × ℝ` is round (witnessed by $((x_1, y_1), (x_2, y_2)) \mapsto \exp(y_2)$), while its discrete factor `WithTopology Bool ⊥` is not round.
  2. *(Every factor round does not imply an uncountable product is round)*: $[0, 1]$ is round, yet the uncountable product $\mathbb{R} \to [0, 1]$ is not round because every continuous map on the compact product depends on at most countably many coordinates, allowing a minimum to be attained on a basic open cylinder by varying an unused coordinate.
- **Counterexamples in Lean**: `bool_prod_real_counterexample_prop_p10a` and `uncountable_pi_unitInterval_counterexample_prop_p10a` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean).
- **Formalized statement**: `isRoundSpace_pi_of_countable` in [`BallsAndConstructions.lean`](Papers/arxiv_2210_15311/BallsAndConstructions.lean), proving that any countable product of round spaces is round.

### 6. Separating Families of Seminorms and Round Maps (Section 3, Corollary 3.2, `main.tex:349-359`)

- **Source statement**: If a separating family of seminorms $(p_\alpha)_{\alpha \in J}$ induces the topology $\tau$ on a real vector space $X$, then each $p_\alpha$ (understood as $f_\alpha(x, y) = p_\alpha(x - y)$) is a round map for $X$.
- **Note**: Joint separation of a family $(p_\alpha)_{\alpha \in J}$ ensures $X$ is Hausdorff, not that each individual $p_\alpha$ separates points from $0$. On $X = \mathbb{R} \times \mathbb{R}$ with the standard topology, $q_{\mathrm{false}}(u, v) = |u|$ and $q_{\mathrm{true}}(u, v) = |v|$ are nonzero continuous seminorms that jointly separate points and induce the topology, yet $f_{\mathrm{false}}((u_1, v_1), (u_2, v_2)) = |u_1 - u_2|$ attains the minimum $0$ on $U = \mathbb{R} \times (0, 1)$ for $x = (0, 2) \notin U$ and $y = (0, 1/2) \in U$.
- **Counterexample in Lean**: `seminormFamily_separating_not_round_counterexample` in [`Seminorms.lean`](Papers/arxiv_2210_15311/Seminorms.lean).
- **Amended theorems**: `isRoundMap_seminormDiff_of_eq_zero`, `isRoundMap_seminormFamily_of_eq_zero`, `isSleekMap_seminormDiff_of_eq_zero`, and `isSleekMap_seminormFamily_of_eq_zero` in [`Seminorms.lean`](Papers/arxiv_2210_15311/Seminorms.lean), showing roundness and sleekness whenever the individual continuous seminorm separates points from $0$.

### 7. Proof Step in Example 4.1 on $\mathbb{R}_{\ge 0}$ (Section 4, Example 4.1, `main.tex:361-367`)

- **Source statement**: In showing that $d(x, y) = |x - y|$ is not sleek for $\mathbb{R}_0$, `main.tex:364` asserts that $d(0, \cdot) : [0, 2) \to \mathbb{R}_0$ attains the maximum $d(0, 1) = 1$ (and `main.tex:366` writes $z \in (y - \epsilon, y) \cap U$ instead of $z \in (y, y + \epsilon) \cap U$ when refuting a maximum at $y$ for $f(x, y) = y$).
- **Note**: On $[0, 2)$, $u \mapsto d(0, u) = u$ is strictly increasing and attains no maximum at $1$ (e.g., $d(0, 3/2) = 3/2 > 1$). The non-sleekness of $d$ on $\mathbb{R}_0$ holds using $d(1, \cdot)$ on $[0, 2)$, which attains maximum $d(1, 0) = 1$.
- **Counterexample and repaired proof in Lean**: `nnreal_absDist_zero_not_isMaxOn_one` and `nnreal_absDist_not_isSleekMap` in [`Examples.lean`](Papers/arxiv_2210_15311/Examples.lean).

### 8. Non-Roundness of $(a, b) \mapsto |b|$ on Smirnov's $K$-Topology $\mathbb{R}_K$ (Section 4, Example 4.3, `main.tex:371-383`)

- **Source statement**: The map $f(a, b) = |b|$ is a round map for $\mathbb{R}_K$.
- **Note**: The proof (`main.tex:376-382`) infers $0 \notin U$ from $(-|y|, |y|) \cap U = \emptyset$; however, when $y = 0$, the interval $(-|y|, |y|)$ is empty, so $0 \in U$ is possible. Taking $U = (-1, 1)$ (open in $\mathbb{R}_K$), $x = 2 \notin U$, and $y = 0 \in U$, the map $b \mapsto |b|$ attains its minimum $0$ on $U$ at $y = 0$.
- **Counterexample in Lean**: `absSnd_not_isRoundMap_realK` in [`Examples.lean`](Papers/arxiv_2210_15311/Examples.lean).
- **Amended witness in Lean**: $\mathbb{R}_K$ is indeed both round and sleek: $(a, b) \mapsto |a - b|$ is a round map for $\mathbb{R}_K$ (`realK_absDiff_isRoundMap`), and $(a, b) \mapsto |b|$ is a sleek map for $\mathbb{R}_K$ (`absSnd_isSleekMap_realK`), yielding `realK_isRoundSpace_and_isSleekSpace` in [`Examples.lean`](Papers/arxiv_2210_15311/Examples.lean).

## Source & Attribution

- **Title**: *Round and sleek topological spaces*
- **Author(s)**: Jitender Singh
- **Copyright**: Copyright © 2022 Jitender Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.15311 (`arXiv:2210.15311v1`, submitted 2022-10-27); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, and examples in the compiled text of `main.tex` (Sections 1–4). Every declaration is proved in Lean 4 using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Where a statement or proof step in the source preprint omits hypotheses needed for validity, the formalization supplies both a verified counterexample on spaces satisfying the paper's standing assumptions and an amended theorem; see `## Formalization Notes`.

## Module Overview

| Module | Sections | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2210_15311.Defs`](Papers/arxiv_2210_15311/Defs.lean) | Section 2 | `IsRoundMap`, `IsSleekMap`, `IsRoundSpace`, `IsSleekSpace`, `roundOpenBall`, `roundClosedBall`, extremum equivalences, openness/closedness, and ball inclusions. |
| [`Papers.arxiv_2210_15311.BasicProperties`](Papers/arxiv_2210_15311/BasicProperties.lean) | Section 2 | Obstructions (isolated points, closed-compact decompositions, compactness, finite topologies), bounded rescaling, functoriality and homeomorphism invariance, open-subset restrictions and $T_1$ localization (`bool_discrete_counterexample_prop_p2a`), and dense subspaces. |
| [`Papers.arxiv_2210_15311.BallsAndConstructions`](Papers/arxiv_2210_15311/BallsAndConstructions.lean) | Sections 1–2 | Metric-ball characterizations (Theorem A), generalized-ball characterizations and zero-set separation on $T_1$ spaces, pairwise unions, connected-component union criteria (`unitInterval_counterexample_prop_p7_sleek`, `kirchSpace_not_isRoundSpace_not_isSleekSpace`), and product theorems (`bool_prod_real_counterexample_prop_p10a`, `uncountable_pi_unitInterval_counterexample_prop_p10a`, `isRoundSpace_pi_of_countable`). |
| [`Papers.arxiv_2210_15311.Seminorms`](Papers/arxiv_2210_15311/Seminorms.lean) | Section 3 | Difference maps `seminormDiff`, generalized balls for continuous real seminorms on convex and externally ray-approximated subspaces, indexed seminorm families, counterexample to the separating-family roundness claim, and repaired single-seminorm criteria. |
| [`Papers.arxiv_2210_15311.Examples`](Papers/arxiv_2210_15311/Examples.lean) | Section 4 | Example 4.1 ($\mathbb{R}_{\ge 0}$), Example 4.2 ($\mathbb{R}_D \times \mathbb{R}_u$), Example 4.3 ($\mathbb{R}_u$, $\mathbb{R}_K$, $\mathbb{R}_\ell$, and `(a, b) ↦ \|a - b\|` on $\mathbb{R}_K$), Example 4.4 (non-$T_1$ sleek space `Ex44Space`), and Example 4.5 (cofinite $\mathbb{R}$ and the $T_3$ space `MysiorSpiral` admitting only constant continuous real-valued functions). |

## Verification

- All modules build cleanly with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and pass `runLinter` and `module-system`.
