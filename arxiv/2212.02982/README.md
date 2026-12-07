# Formalization of `arXiv:2212.02982v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Olga Frolkina, *All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`, *Topology and its Applications* 281 (2020), art. 107192).

## Formalization Notes

This file records discrepancies identified during the formalization of Olga Frolkina, *All projections of a typical Cantor set are Cantor sets* (`arXiv:2212.02982v1`, `main.tex`).

### 1. Empty index set in $\lambda(A)$ for $N = 1$ (Section 4, Lemmas 4.2 and 4.3)

- **Source location**: `main.tex` (`arXiv:2212.02982v1`):
  - Notation defining $\lambda(A)$, lines 1177–1195 (specifically lines 1188–1189: "over all linear subspaces $L \subset \mathbb{R}^N$, $\dim L \neq 0, N$"),
  - Lemma 4.2, lines 1197–1205 (stated for $N \ge 1$),
  - Lemma 4.3, lines 1238–1254 (stated for $N \ge 1$).
- **Issue**: Restricting the infimum in the definition of $\lambda(A)$ to subspaces $L \subset \mathbb{R}^N$ with $\dim L \neq 0, N$ leaves the index set empty when $N = 1$, because every linear subspace of $\mathbb{R}^1$ has dimension $0$ or $1$.
  - Under the real-number infimum convention $\inf \emptyset = 0$ (used by Lean's `Real.sInf`), $\lambda(A) = 0$ for every finite set $A \subset \mathbb{R}^1$, contradicting Lemma 4.2 ($\lambda(A) > 0$).
  - Under the extended-real convention $\inf \emptyset = +\infty$, every $\delta > 0$ satisfies $\delta < \frac{\lambda(A)}{2(|A| - 1)}$, contradicting Lemma 4.3 for $A = \{0, 1, 2, 3, 4\} \subset \mathbb{R}^1$, $\delta = 1$, and $L = \mathbb{R}^1$: the projection $p_{\mathbb{R}^1}(\bigcup_{a \in A} B(a, 1)) = [-1, 5]$ is connected and has diameter $6 \ge 4 = 2\delta(N + 1)$.
- **Formalized counterexample**: `Papers.arxiv_2212_02982.erratum_lemma_4_2_and_4_3_dim_one` in `Papers/arxiv_2212_02982/ZeroDim.lean` (proved under standard Lean axioms) verifies that $A = \{0, 1, 2, 3, 4\} \subset \mathbb{R}^1$ is in general position with $|A| \ge 2$, the set of proper nonzero subspaces $\{L \subset \mathbb{R}^1 \mid L \neq \perp \land L \neq \top\}$ is empty, `properSubspaceProjPathInf A = 0`, and for $\delta = 1$ and $L = \top$ the projected union of closed balls is connected with diameter $\ge 2 \cdot 1 \cdot (1 + 1)$.
- **Adjusted formulation and downstream impact**: Taking the infimum over all nonzero linear subspaces $L \neq \{0\}$ (`nonzeroSubspaceProjPathInf A`) agrees identically with the verbatim proper-subspace infimum `properSubspaceProjPathInf A` for every $N \ge 2$ (`properSubspaceProjPathInf_eq_nonzeroSubspaceProjPathInf`), since orthogonal projection onto any proper subspace is $1$-Lipschitz and therefore bounded above by the identity projection onto $\mathbb{R}^N$. With this adjusted formulation:
  - Lemma 4.2 holds for all $N \ge 1$ (`nonzeroSubspaceProjPathInf_pos`) and verbatim for all $N \ge 2$ (`properSubspaceProjPathInf_pos`).
  - Lemma 4.3 holds for all $N \ge 1$ (`diam_connectedComponentIn_orthProj_iUnion_closedBall_lt`) and verbatim for all $N \ge 2$ (`diam_connectedComponentIn_orthProj_iUnion_closedBall_lt_of_two_le`).
  - Statement 1.6 (`statement_zero_dim`), Theorem 1.1 (`theorem_main`), Corollary 1.2 (`corollary_space_of_compacta`), and Corollary 1.3 (`corollary_space_of_embeddings`) all hold unconditionally for all $N \ge 1$ as stated in the paper.

## Source & Attribution

- **Title**: *All projections of a typical Cantor set are Cantor sets*
- **Author(s)**: Olga Frolkina
- **Copyright**: Copyright © 2022 Olga Frolkina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02982 (`arXiv:2212.02982v1`); DOI: https://doi.org/10.1016/j.topol.2020.107192; Topol. Appl. 281 (2020) art.107192
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All declarations in `Papers/arxiv_2212_02982/` live inside `namespace Papers.arxiv_2212_02982`, are exported by `Papers/arxiv_2212_02982.lean`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization uses shared canonical mathematical carriers:
- Euclidean space `EuclideanSpace ℝ (Fin N)` and linear subspaces `Submodule ℝ (EuclideanSpace ℝ (Fin N))`,
- the Grassmannian `TauCeti.finiteGrassmannian ℝ ℓ N`,
- the Hausdorff hyperspace `TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin N))`,
- the Cantor-set predicate `Descriptive.IsCantorSet` (`PaperLib.SetTheory.Descriptive.CantorEngelking`),
- covering dimension `coveringDim` (`PaperLib.Topology.Dimension.CoveringDimension`) and zero-dimensionality `ZeroDimensionalSpace` (`PaperLib.Topology.Dimension.ZeroDimensional`).

One minor $N = 1$ index-set edge case in the Section 4 definition of $\lambda(A)$ and Lemmas 4.2–4.3 is documented with a formalized counterexample and adjusted formulation in `## Formalization Notes`; all main results (Theorem 1.1, Corollaries 1.2–1.3, Statements 1.4–1.6, Remark 1.7, Statement 5.1, Corollary 5.2, and Lemma 5.3) hold as stated.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2212_02982.lean` | Top-level export module re-exporting all six submodules |
| `Papers/arxiv_2212_02982/Defs.lean` | Orthogonal projections `orthProj`, hyperspace action `orthProjCompacts`, `CantorSubsets N` ($\mathcal{C}(\mathbb{R}^N)$) as a dense $G_\delta$ Baire subspace of $\mathcal{K}(\mathbb{R}^N)$, `CantorEmbeddings N` ($\mathrm{Emb}(\mathcal{C}, \mathbb{R}^N)$) as a $G_\delta$ Baire subspace, and `embeddingImage` ($\mathcal{E}$) |
| `Papers/arxiv_2212_02982/Projections.lean` | Oblique projections (Remark 1.7), general position of finite point sets, Grassmannian continuity (Lemma 3.1), and finite general-position approximation (Lemma 3.2) |
| `Papers/arxiv_2212_02982/IsolatedPoints.lean` | Closed nowhere-dense one-point projection locus (Statement 1.4) and meagre $F_\sigma$ isolated-point projection locus (Statement 1.5) |
| `Papers/arxiv_2212_02982/ZeroDim.lean` | Ball-chain lemma (Lemma 4.1), path-length infimum $\lambda(A)$ (Lemmas 4.2–4.3 and $N = 1$ formalization note/repair), and zero-dimensional projection locus (Statement 1.6) |
| `Papers/arxiv_2212_02982/Appendix.lean` | Openness of $\mathcal{E}$ (Lemma 5.3), single-projection generic Cantor sets (Statement 5.1), and countable families of projections (Corollary 5.2) |
| `Papers/arxiv_2212_02982/Main.lean` | Theorem 1.1, Corollary 1.2, Corollary 1.3, oblique-projection corollary of Remark 1.7, and non-vacuity witnesses |

## Result Correspondence

| Source (`main.tex`, `arXiv:2212.02982v1`) | Formalized Declaration (`Papers.arxiv_2212_02982`) |
|:--- |:--- |
| Theorem 1.1 | `theorem_main`, `isGδ_typicalCantorProjSet`, `dense_typicalCantorProjSet`, `isCantorSet_orthProj_of_mem_typicalCantorProjSet` |
| Corollary 1.2 | `corollary_space_of_compacta`, `isGδ_typicalCantorProjCompacts`, `dense_typicalCantorProjCompacts` |
| Corollary 1.3 | `corollary_space_of_embeddings`, `isGδ_typicalCantorProjEmbeddings`, `dense_typicalCantorProjEmbeddings` |
| Statement 1.4 | `statement_one_point`, `isClosed_onePointProjSet`, `isNowhereDense_onePointProjSet` |
| Statement 1.5 | `statement_isolated_point`, `isMeagre_isolatedPointProjSet`, `isGδ_compl_isolatedPointProjSet` |
| Statement 1.6 | `statement_zero_dim`, `isGδ_zeroDimProjSet`, `dense_zeroDimProjSet`, `coveringDim_orthProj_eq_zero_of_mem_zeroDimProjSet` |
| Remark 1.7 | `exists_continuousLinearEquiv_obliqueProj_eq_orthProj`, `isCantorSet_obliqueProj_of_mem_typicalCantorProjSet` |
| Lemma 3.1 | `dist_orthProjCompacts_le`, `tendsto_hausdorffDist_orthProj_of_tendsto_grassmannian`, `continuous_orthProjCompacts_grassmannian` |
| Lemma 3.2 | `exists_finset_inGeneralPosition_hausdorffDist_lt` |
| Lemma 4.1 | `lemma_ball_chain` |
| Lemma 4.2 | `nonzeroSubspaceProjPathInf_pos` ($N \ge 1$, repaired), `properSubspaceProjPathInf_pos` ($N \ge 2$, verbatim), `erratum_lemma_4_2_and_4_3_dim_one` |
| Lemma 4.3 | `diam_connectedComponentIn_orthProj_iUnion_closedBall_lt` ($N \ge 1$, repaired), `diam_connectedComponentIn_orthProj_iUnion_closedBall_lt_of_two_le` ($N \ge 2$, verbatim) |
| Statement 5.1 | `statement_easier_cantorSubsets`, `statement_easier_nonemptyCompacts`, `statement_easier_cantorEmbeddings` |
| Corollary 5.2 | `corollary_countable_projections_cantorSubsets`, `corollary_countable_projections_nonemptyCompacts`, `corollary_countable_projections_cantorEmbeddings` |
| Lemma 5.3 | `lemma_openness`, `continuous_embeddingImage`, `isOpenMap_embeddingImage`, `surjective_embeddingImage` |
