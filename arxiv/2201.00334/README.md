# Primal-Dual Method for Optimization Problems with Changing Constraints (`arXiv:2201.00334v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing Igor V. Konnov, *"Primal-Dual Method for Optimization Problems with Changing Constraints"*, `arXiv:2201.00334v1` (`main.tex`, submitted 2022-01-02).

### Note

#### 1. Omitted constraint qualification in Section 3 opening and Theorem 2

- **Source location**: `main.tex` (`arXiv:2201.00334v1`), Section 3 opening (lines 303–307) and Theorem 2 (lines 520–532; proof lines 533–546).
- **Note**: Lines 303–307 state that under standing assumptions `(A1)`–`(A2)` alone ($D^* \neq \varnothing$, $X$ closed convex in $\mathbb{R}^{mn}$, $f : \mathbb{R}^{mn} \to \mathbb{R}$ convex), the full saddle-point set $W^*$ is nonempty by Rockafellar [Roc70, Corollary 28.2.2], and Theorem 2 assumes only `(A1)`–`(A2)`, the stepsize condition (12), and a nonempty basic index set $I \subseteq I_k$ before asserting in its proof (line 533) that $W^*_I$ and $W^*$ are nonempty. However, Rockafellar Corollary 28.2.2 requires either polyhedrality of $X$ or a relative-interior constraint qualification (e.g., $\mathrm{ri}(X) \cap F_L \neq \varnothing$, or interior Slater $\mathrm{int}(X) \cap F_L \neq \varnothing$). Without such a qualification, $D^*$ can be nonempty while no finite Lagrange multiplier exists, making $W^* = \varnothing$ and falsifying both parts (i) and (ii) of Theorem 2. (Note that the conditional transfer claim in lines 305–307—that $W^* \neq \varnothing \implies W^*_I \neq \varnothing$ for any basic index set $I$—holds unconditionally and is proved as `saddlePointSet_nonempty_of_isBasicIndexSet` in [SaddlePoint.lean](Papers/arxiv_2201_00334/SaddlePoint.lean).)
- **Formal counterexample (`PrimalDualMethod.lean`)**: With $m = 2, n = 1, l = 1$, taking $X = \overline{B}((1, 0), 1) \subset \mathbb{R}^2$ (`tangentDiskSet`), $f(x_1, x_2) = x_2$ (`tangentDiskObj`), $A = \begin{pmatrix} 1 & 0 \end{pmatrix}$ (`tangentDiskMat`), and $b = 0$:
  - `tangentDisk_assumptionA1` and `tangentDisk_assumptionA2` verify `(A1)`–`(A2)` (unique feasible point $(0, 0)$, so $D^* = \{(0, 0)\} \neq \varnothing$);
  - `tangentDisk_stepsizeCond` verifies (12) for $I_k = \{1\}$ (which is nonempty and basic), $\tau = 1/4$, and $\lambda_k = 1/4$;
  - `tangentDisk_fullSaddlePointSet_empty` proves $W^* = \varnothing$ (for any multiplier $y \in \mathbb{R}$, $x_t = (t^2, -t) \in X$ gives $\mathcal{L}(x_t, y) = -t + y t^2 < 0 = \mathcal{L}(0, y)$ for small $t > 0$);
  - `exists_counterexample_unrepaired_thm_3_2` constructs a valid `IsPDMSeq` trajectory from `(0, 0)` satisfying every stated hypothesis of Theorem 2 for which both parts (i) and (ii) fail.
- **Amended formalization**:
  - `pdm_convergence_of_isBasicIndexSet` (together with `pdm_convergence_of_isBasicIndexSet_eventually` and monotone variants `pdm_tendsto_of_isBasicIndexSet_of_{subset_succ,succ_subset}` in [PrimalDualMethod.lean](Papers/arxiv_2201_00334/PrimalDualMethod.lean)) adds the sharp hypothesis `(fullSaddlePointSet X f A b).Nonempty`.
  - Unconditional sufficient-condition corollaries under `(A1)`–`(A2)` are proved via `fullSaddlePointSet_nonempty_of_interior` and `fullSaddlePointSet_nonempty_of_eq_univ` (`pdm_convergence_of_isBasicIndexSet_of_interior` assuming `(interior X ∩ fullAffineSet A b).Nonempty`, and `pdm_convergence_of_isBasicIndexSet_of_eq_univ` assuming `X = Set.univ`). Theorem 3 holds unconditionally because $F^* \cap F_L \neq \varnothing$ ensures $(x^*, 0) \in W^*$.

#### 2. Inherited constraint qualification omission in Corollary 2

- **Source location**: `main.tex` (`arXiv:2201.00334v1`), Corollary 2 (lines 765–775).
- **Note**: Corollary 2 applies Theorem 2 to the multi-agent problem under standing assumptions `(B1)`–`(B2)` alone, inheriting the unproved claim $W^* \neq \varnothing$. Without polyhedrality or a relative-interior constraint qualification on the agent sets $X_j$, `(B1)`–`(B2)` do not imply $W^* \neq \varnothing$, so parts (i) and (ii) can fail even when $I_k = L$ gives a connected graph at every step.
- **Formal counterexample (`MultiAgentMethod.lean`)**: With $m = 2$ agents in $\mathbb{R}^2$ ($n = 2, l = 1$) under the canonical orientation, taking $X_0 = \overline{B}((1, 0), 1)$ and $X_1 = \overline{B}((-1, 0), 1)$ (`twoDiskSet`), $f_0(u_0, u_1) = u_1$ and $f_1(u) = 0$ (`twoDiskObj`):
  - `twoDisk_assumptionB1` and `twoDisk_assumptionB2` verify `(B1)`–`(B2)` ($X_0 \cap X_1 = \{(0, 0)\}$, so $D^* = \{((0, 0), (0, 0))\} \neq \varnothing$);
  - `twoDisk_commGraph_connected` and `twoDisk_multiAgentStepsizeCond` verify connectedness of $\mathcal{F}_L$ and the stepsize bounds (29) and (12) for $I_k = L$ and $\tau = \lambda_k = 1/4$;
  - `twoDisk_fullSaddlePointSet_empty` proves $W^* = \varnothing$;
  - `exists_counterexample_unrepaired_cor_4_1` exhibits a valid `IsPDMISeq` trajectory satisfying every stated hypothesis of Corollary 2 for which both parts (i) and (ii) fail.
- **Amended formalization**:
  - `pdmi_convergence_of_isBasicIndexSet` (and `pdmi_convergence_of_commGraph_connected`, `pdmi_convergence_of_multiAgentStepsizeCond`, `pdmi_convergence_of_isBasicIndexSet_eventually`, `pdmi_tendsto_of_isBasicIndexSet_of_{subset_succ,succ_subset}` in [MultiAgentMethod.lean](Papers/arxiv_2201_00334/MultiAgentMethod.lean)) adds `(fullSaddlePointSet ...).Nonempty`.
  - Unconditional corollaries under `(B1)`–`(B2)` with explicit Slater or full-space qualifications are proved as `pdmi_convergence_of_interior_inter` (assuming `(⋂ j, interior (X_i j)).Nonempty`) and `pdmi_convergence_of_eq_univ` (assuming `∀ j, X_i j = Set.univ`). Corollary 3 holds unconditionally without extra qualification.

### Formalization Notes on Intermediate Proof Expressions

The following minor typographical slips occur in intermediate proof lines of Section 3 (`arXiv:2201.00334v1`) without affecting the statements of Proposition 3 or Theorem 1:

1. **Line 396 (Equation (9))**: The coupling term $+ 2 \lambda_k \langle p^k - y^*, A x^k - b \rangle$ has the opposite sign; summing lines 386 and 391 yields $+ 2 \lambda_k \langle y^* - p^k, A x^k - b \rangle$ (formalized with the corrected sign in `pdmPair_norm_sq_le_add_inner` in [PrimalDualMethod.lean](Papers/arxiv_2201_00334/PrimalDualMethod.lean)), which cancels as intended with line 412 to give Equation (8).
2. **Line 407**: After setting $\varphi(z) = -\mathcal{L}(x^k, z)$, $v = y^k$, and $z = y^*$ in Lemma 3 (Equation (7)), the first term reads $\mathcal{L}(x^{k-1}, y^*)$ instead of $\mathcal{L}(x^k, y^*)$.
3. **Line 496**: After setting $\varphi(z) = -\mathcal{L}(x^k, z)$, $v = y^k$, and $z = y \in Y_J$ in Lemma 3 (Equation (7)), the subtracted Lagrangian reads $\mathcal{L}(x^k, p^k)$ instead of $\mathcal{L}(x^k, y^k)$; the proof of `mem_saddlePointSet_of_subseq_eq` uses the exact Lemma 3 inequality at $v = y^k$ together with $\|p^{k_s} - y^{k_s}\| \to 0$.

## Source & Attribution

- **Title**: *Primal-Dual Method for Optimization Problems with Changing Constraints*
- **Author(s)**: Igor V. Konnov
- **Copyright**: Copyright © 2022 Igor V. Konnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00334v1 (`arXiv:2201.00334v1`, submitted 2022-01-02); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes Sections 2–4 of `main.tex` (`arXiv:2201.00334v1`) inside `namespace Papers.arxiv_2201_00334` in Lean 4 (`v4.36.0`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section 1 is the motivating introduction.

- **Exact carrier representation**: Primal spaces $\mathbb{R}^{mn}$ (`PrimalSpace m n`), dual spaces $\mathbb{R}^{ln}$ (`DualSpace l n`), and primal-dual pairs (`PrimalDualSpace m l n`) are modeled over Mathlib's `EuclideanSpace ℝ` and `WithLp 2`, linear operators via `Matrix.toEuclideanLin` (`matCLM`, `submatCLM`), dual subspaces $Y_I$ (`dualSubspace`) via `Submodule ℝ (DualSpace l n)` with orthogonal projections `Submodule.starProjection`, and communication topologies via `SimpleGraph (Fin m)` (`commGraph`) and its Laplacian matrix `SimpleGraph.lapMatrix`.
- **Upfront scope & formalization note disclosure**: In `arXiv:2201.00334v1`, the opening of Section 3 (lines 303–307), Theorem 2, and Corollary 2 assert nonemptiness of the full saddle-point set $W^*$ under `(A1)`–`(A2)` or `(B1)`–`(B2)` alone via Rockafellar Corollary 28.2.2, omitting polyhedrality of $X$ or a relative-interior Slater constraint qualification. Because $W^*$ can be empty under `(A1)`–`(A2)` or `(B1)`–`(B2)` alone (demonstrated explicitly by `tangentDisk_fullSaddlePointSet_empty` / `exists_counterexample_unrepaired_thm_3_2` and `twoDisk_fullSaddlePointSet_empty` / `exists_counterexample_unrepaired_cor_4_1`), our formalized `pdm_convergence_of_isBasicIndexSet` and `pdmi_convergence_of_isBasicIndexSet` include `(fullSaddlePointSet ...).Nonempty` as an explicit repair hypothesis, complemented by unconditional Slater (`interior X ∩ fullAffineSet A b`) and full-space (`X = Set.univ`) corollaries. See `## Formalization Notes` for details.

## Module Architecture & Section Mapping

Umbrella module: [Papers/arxiv_2201_00334.lean](Papers/arxiv_2201_00334/) (`Papers.arxiv_2201_00334`).

| Source section (`main.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2: General problem & saddle points | [SaddlePoint.lean](Papers/arxiv_2201_00334/SaddlePoint.lean) | Block-Euclidean spaces, subproblems (`feasibleSet`, `solSet`, `optVal`), Lemma 1, basic index sets (Definition 1, Lemma 2), Lagrangians and dual subspaces `dualSubspace`, saddle points `IsSaddlePointFor`, Proposition 1, Corollary 1, Proposition 2, basic-index saddle-point transfer (`saddlePointSet_nonempty_of_isBasicIndexSet`), Slater existence (`fullSaddlePointSet_nonempty_of_interior`, `fullSaddlePointSet_nonempty_of_eq_univ`), and `StepsizeCond`. |
| Section 3: Primal-dual method (PDM) | [PrimalDualMethod.lean](Papers/arxiv_2201_00334/PrimalDualMethod.lean) | Proximal operator `IsProxMinOn`, Lemma 3 (three-point inequality in any real inner product space), `IsPDMSeq` existence/uniqueness, Proposition 3 (one-step descent), Theorem 1, amended Theorem 2 (`pdm_convergence_of_isBasicIndexSet`) + Slater/monotone/eventual corollaries, Theorem 3, and the tangent-disk counterexample (`exists_counterexample_unrepaired_thm_3_2`). |
| Section 4 (part 1): Graphs & Kirchhoff Laplacian | [MultiAgentGraph.lean](Papers/arxiv_2201_00334/MultiAgentGraph.lean) | Complete orientations `IsCompleteOrientation` (arc count `l = m(m - 1)/2`, canonical lexicographic orientation), communication graphs `commGraph`, multi-agent matrix `multiAgentMatrix`, consensus equivalence (`consensusSet`, `consensusSolSet`, `consensusOptVal`), `(B1)`–`(B2)` transfer, connectedness $\implies$ basic index set, Lagrangian expansion (Equation (25)), Kirchhoff Kronecker identity `transpose_mul_submatrixRow_multiAgentMatrix`, Laplacian norm bound `norm_lapMatrix_le_two_mul_maxDegree`, `MultiAgentStepsizeCond` (Equation (29)), and penalized feasibility setup (`feasibilityObj`, `feasibilitySet`). |
| Section 4 (part 2): Decentralized method (PDMI) | [MultiAgentMethod.lean](Papers/arxiv_2201_00334/MultiAgentMethod.lean) | Decentralized iterates `IsPDMISeq`, equivalence `isPDMISeq_iff_isPDMSeq`, amended Corollary 2 (`pdmi_convergence_of_isBasicIndexSet`) + two-disk counterexample (`exists_counterexample_unrepaired_cor_4_1`), unconditional Corollary 3, uniform maximum-degree constant-stepsize strategy, penalized feasibility convergence (`pdmi_convergence_feasibility`), and 3-agent 2D intended-domain witness (`threeAgent_converges_of_const_stepsize`). |
