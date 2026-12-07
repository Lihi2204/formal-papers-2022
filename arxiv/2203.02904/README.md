# Isometric Embeddings of Bounded Metric Spaces into the Gromov–Hausdorff Class

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander O. Ivanov and Alexey A. Tuzhilin, *Isometric Embeddings of Bounded Metric Spaces into the Gromov–Hausdorff Class* (`arXiv:2203.02904v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 2, line 289 (`IsoEmbGHEng.tex`, `arXiv:2203.02904v1`) — Typographical index misprint in the triangle-inequality display defining $C_n$**:
   - **Printed statement**: In the display defining the metric cone $C_n \subset \mathbb{R}^{\mathcal{N}}$ after quantifying over triples $ij, jk, ik \in \mathcal{N}$, the inequality is printed as
     $$v_{ij} + v_{jk} \ge v_{jk}$$
     with $v_{jk}$ on the right-hand side instead of $v_{ik}$.
   - **Note**: Because $v_{ij} > 0$ is already required by the first conjunct in the same display, $v_{ij} + v_{jk} \ge v_{jk}$ holds identically for every vector $v \in \mathbb{R}_{>0}^{\mathcal{N}}$ and imposes no triangle-inequality constraint on $v_{ik}$. For instance, on a three-element index set $\{0, 1, 2\}$, the positive vector $v$ with $v_{01} = 1$, $v_{12} = 1$, and $v_{02} = 3$ satisfies $v_{pq} > 0$ and $v_{pq} + v_{qr} \ge v_{qr}$ for all triples, yet violates $v_{01} + v_{12} \ge v_{02}$ ($1 + 1 < 3$) and therefore does not define a metric on $\{0, 1, 2\}$, contradicting the paper's subsequent identification of $C_n$ with the cone of metrics on a set of cardinality $n$ (lines 291–293 and Section 3, line 546).
   - **Counterexample (`Papers/arxiv_2203_02904/MetricCones.lean`)**: `Papers.arxiv_2203_02904.exists_pos_not_mem_distanceCone_fin3` constructs the positive vector $v \in \mathrm{PairSpace}(\mathrm{Fin}\,3)$ with $v_{01} = 1$, $v_{12} = 1$, and $v_{02} = 3$ and proves that it satisfies $v(p) > 0$ and $v_{ij} + v_{jk} \ge v_{jk}$ for all pairwise distinct triples while $v \notin \mathrm{distanceCone}(\mathrm{Fin}\,3)$.
   - **Formalization resolution**: In `Papers/arxiv_2203_02904/MetricCones.lean`, `distanceCone` formalizes the intended triangle inequality $v_{ij} + v_{jk} \ge v_{ik}$ for all pairwise distinct $i, j, k \in I$.

## Source & Attribution

- **Title**: *Isometric Embeddings of Bounded Metric Spaces into the Gromov-Hausdorff Class*
- **Author(s)**: Alexander O. Ivanov, Alexey A. Tuzhilin
- **Copyright**: Copyright © 2022 Alexander O. Ivanov, Alexey A. Tuzhilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.02904 (`arXiv:2203.02904`, `v1`); arXiv math.MG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, and counterexamples in `IsoEmbGHEng.tex` (`arXiv:2203.02904v1`) under standard Lean axioms, stated on canonical Gromov–Hausdorff carriers (`Metric.ScaledMetric`, `Metric.ProdL1`, `Metric.ProdL2`, `Metric.GHRealization`, `Metric.correspondenceEGHDist`, `Metric.GHCloud`, `Metric.BoundedGHCloud`) with all declarations scoped inside `namespace Papers.arxiv_2203_02904`.

## Section-to-Module Mapping

| Source Section & Labels (`arXiv:2203.02904v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1: Preliminaries | `Papers.arxiv_2203_02904.Preliminaries` | Metric combinations (`metricSpaceOfNonnegCombo`, `metricSpaceOfPosSemiCombo`), strata `GHCard` / `GHLe` / `BoundedGHCard` / `BoundedGHLe`, topological classes `TopologicalClass`, distortion bounds, optimal correspondences and correspondence geodesics (`instIsGeodesicSpaceGHSpace`), product metric equivalences, scaling laws, and the $\lambda \mathbb{R} \simeq_i \mathbb{R}$ unbounded counterexample (`correspondenceEGHDist_ghScale_real`). |
| Section 2: Metric Cones and Clouds | `Papers.arxiv_2203_02904.MetricCones` | Pair space `PairSpace I`, half-sup metric, bounded subspace `PairSpace.boundedSubmodule`, affine clouds `PairSpace.cloudOf`, metric cone `distanceCone I`, canonical projection `coneProj`, $1$-Lipschitz continuity (`lipschitzWith_one_coneProj`), and `image_coneProj_boundedSubmodule`. |
| Section 2: Cloud-Merging & Distortion Examples | `Papers.arxiv_2203_02904.CloudExamples` | Merging of distinct clouds in $\mathbb{R}^{\mathbb{N}_{>0}}$ under $\pi$ (`coneProj_posNatReflVec_eq_posNatOddPowVec`) and the $\{2^n\}$ vs $\{2^n\} \cup \{2^n+1\}$ infinite bijection distortion example (`correspondenceEGHDist_powersOfTwo_le_half`, `mapEDistortion_equiv_powersOfTwo_eq_top`). |
| Section 3: Generic Metric Spaces — Part I | `Papers.arxiv_2203_02904.GenericSpace` | Numerical invariants `minSep`, `minTriangleSlack`, `minEAsymm`, `minAsymm`; `IsTotallyDiscrete`, `IsTotallyNonDegenerate`, `IsTotallyAsymmetric`, `IsGenericMetricSpace`; low-distortion correspondence partitions (`eq_and_optimal_of_isTotallyAsymmetric`) and canonical relation decompositions (`exists_correspondence_and_decomp_of_isTotallyDiscrete`, `exists_correspondence_and_id_decomp_of_isTotallyAsymmetric`). |
| Section 3: Shramov's Construction & Finite Generic Spaces | `Papers.arxiv_2203_02904.ShramovGraph` | Rigid graph `shramovGraph` (`shramovGraph_aut_eq_refl`), infinite generic space `ShramovSpace` (`sInf_dist_shramovSpace`, `sInf_triangleSlack_shramovSpace`, `iInf_edistortion_shramovSpace`), and finite generic spaces `FiniteGenericSpace` ($n \ge 3$). |
| Section 3: Local Isometry Theorems | `Papers.arxiv_2203_02904.LocalIsometry` | Local isometry of $\pi|_{U_\varepsilon(w) \cap C_n}$ (`edist_coneProj_eq_of_edist_lt`, `isometry_coneProj_restrict`) and finite-$n$ surjective local isometry into the interior of the metric cone (`image_coneProj_fin_ball_eq_ghCard_ball`, `image_ball_subset_interior_finiteCone`). |
| Section 4: Isometric Embeddings into $\mathcal{GH}$ and $\mathcal{B}$ | `Papers.arxiv_2203_02904.IsometricEmbedding` | Kuratowski isometric embeddings (`kuratowskiFun`, `iSup_edist_kuratowskiFun_eq`, `kuratowskiPairVec`, `isometry_kuratowskiPairVec`, `kuratowskiFinPairVec`, `edist_kuratowskiFinPairVec_eq`) and isometric universality of $\mathcal{GH}_{[n]}$, $\mathcal{GH}_n$, $\mathcal{B}_{[n]}$, and $\mathcal{B}$ (`exists_isometry_to_ghCard`, `exists_isometry_to_ghLe`, `exists_isometry_to_boundedGHCard`, `exists_isometry_to_boundedGHCloud`). |
