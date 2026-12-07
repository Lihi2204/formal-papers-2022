# On the Optimal Rank-1 Approximation of Matrices in the Chebyshev Norm (`arxiv-2212.01438`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms of:

> Stanislav Morozov, Matvey Smirnov, and Nikolai Zamarashkin, *On the optimal rank-1 approximation
> of matrices in the Chebyshev norm*, `arXiv:2212.01438` (DOI: `10.1016/j.laa.2023.09.007`).

## Source & Attribution

- **Title**: *On the optimal rank-1 approximation of matrices in the Chebyshev norm*
- **Author(s)**: Stanislav Morozov, Matvey Smirnov, Nikolai Zamarashkin
- **Copyright**: Copyright © 2023 Stanislav Morozov, Matvey Smirnov, Nikolai Zamarashkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.01438 (`arXiv:2212.01438v4`); DOI: https://doi.org/10.1016/j.laa.2023.09.007; Linear Algebra and its Applications (Rank #116)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Cited prerequisites formalized**: Every external result cited by the paper — including the Udell–Townsend randomized Johnson–Lindenstrauss low-rank Chebyshev approximation bound, Lebesgue nullity of $\mathbb{R}^{m \times n} \setminus \mathrm{PC}_{m,n}$, and Daugavet's two-dimensional alternance optimality theorem — is proved from first principles.
- **Standing dimension convention**: The paper's standing assumption $m > 1$ and $n > 1$ (`prelim.tex:23`) is carried explicitly as `(hm : 1 < m)` and `(hn : 1 < n)` on declarations that require at least two rows or columns.

## Module Architecture & Source Correspondence

All Lean 4 declarations reside inside `namespace Papers.arxiv_2212_01438`.

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2212_01438.*`) |
|:--- |:--- |:--- |
| `Townsend.lean` | `related.tex` (, identity-matrix contrast) | `Matrix.townsendRank`, `Matrix.exists_chebyshev_low_rank_approx`, `Matrix.sInf_chebyshev_dist_rank_le_le`, `Matrix.one_le_sInf_frobNorm_one_sub_rank_le_pred`, `Matrix.exists_strict_rank_reduction_identity_witness` |
| `Preliminaries.lean` | `prelim.tex` (, , $\mathrm{PC}_{m,n}$ genericity, , ) | `Matrix.IsChebyshevVec`, `Matrix.IsAlternanceFree`, `Matrix.chebyshevMu`, `Matrix.continuousOn_chebyshevMu`, `Matrix.chebyshevGap_def`, `Matrix.chebyshevPhi`, `Matrix.chebyshevPsi`, `Matrix.PreservesChebyshev`, `Matrix.isOpen_preservesChebyshevSet`, `Matrix.dense_preservesChebyshevSet`, `Matrix.volume_compl_preservesChebyshevSet`, `Matrix.altMinU`, `Matrix.altMinV`, `Matrix.altMinEnergy`, `Matrix.upperSemicontinuousOn_altMinEnergy` |
| `SignCore.lean` | `signAnalysis.tex` (, , $G_A$, $G_A^{sd}$, digraph depth/acyclicity) | `Digraph.IsLoopVertex`, `Digraph.IsAcyclicApartFromLoops`, `Digraph.depth`, `Matrix.SignVec`, `Matrix.chebyshevSign`, `Matrix.chebyshevSign_chebyshevPhi_eq_of_chebyshevSign_eq`, `Matrix.signMapR`, `Matrix.signMapT`, `Matrix.signMapV`, `Matrix.signTransitionDigraph`, `Matrix.signDepDigraph` |
| `SignAnalysis.lean` | `signAnalysis.tex` ($k > \min(m,n)$ stabilization, , , , , ) | `Matrix.existsUnique_in_edge_signDepDigraph`, `Matrix.isAcyclicApartFromLoops_signDepDigraph`, `Matrix.depth_signDepDigraph_eq_sSup_absColRowProcess`, `Matrix.stabilizedSign`, `Matrix.signDiffVec`, `Matrix.depth_signTransitionDigraph_eq_depth_signDepDigraph`, `Matrix.depth_signDepDigraph_sub_one_le_min`, `Matrix.toSignVec_altMinV_eq_stabilizedSign_of_min_le`, `Matrix.toSignVec_altMinU_eq_of_min_lt` |
| `SignComponents.lean` | `signAnalysis.tex` ( –, Remarks 1–2 on $\mathrm{PC}_{m,n}$ components and rank-1 components) | `Matrix.loopCols`, `Matrix.card_connectedComponents_signTransitionDigraph`, `Matrix.card_connectedComponent_signTransitionDigraph`, `Matrix.connectedComponent_toSimpleGraph_isTree`, `Matrix.existsUnique_isLoopVertex_mem_connectedComponent`, `Matrix.connectedComponentSignDiffEquiv`, `Matrix.depth_induce_connectedComponent_signTransitionDigraph`, `Matrix.convex_connectedComponentIn_preservesChebyshevSet`, `Matrix.connectedComponent_preservesChebyshevSet_iff`, `Matrix.exists_rank_one_mem_connectedComponentIn_iff` |
| `Alternance.lean` | `Convergence.tex` (stencils, two-dimensional alternance, , , ) | `Matrix.chebyshevStencil`, `Matrix.chebyshevSignTensor`, `Matrix.IsTwoDimAlternance`, `Matrix.HasTwoDimAlternance`, `Matrix.daugavet_norm_sub_vecMulVec_le`, `Matrix.hasTwoDimAlternance_of_chebyshevStencil_eq`, `Matrix.isTwoDimAlternance_of_norm_eq_next_step`, `Matrix.hasTwoDimAlternance_of_norm_eq_altMinEnergy`, `Matrix.exists_limit_chebyshevVec_hasTwoDimAlternance` |
| `Convergence.lean` | `Convergence.tex` (, , Remarks 1, 2, 5 including $2 \times 2$ and $I_n$ convergence), `introduction.tex`, `related.tex` | `Matrix.isLocalMin_norm_sub_vecMulVec_of_hasTwoDimAlternance`, `Matrix.altMinEnergy_eq_of_chebyshevSign_eq`, `Matrix.loopSignSet`, `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_loopSignSet`, `Matrix.exists_chebyshevVec_norm_sub_vecMulVec_eq_sInf`, `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_of_antipodal_cover`, `Matrix.sInf_norm_sub_vecMulVec_eq_altMinEnergy_of_rank_one_component`, `Matrix.isBounded_range_altMinU_and_altMinV_of_hasTwoDimAlternance`, `Matrix.exists_tendsto_altMin_fin_two`, `Matrix.preservesChebyshev_one`, `Matrix.exists_tendsto_altMin_one` |
| `DNFPruning.lean` | `numres.tex` ($L_A(j)$, , DNF pruning algorithm), intended-domain non-vacuity benchmarks | `Matrix.loopAncestor`, `Matrix.alternanceConj`, `Matrix.sInf_norm_sub_vecMulVec_eq_inf'_of_dnf_antipodal_cover`, `Matrix.exists_dnf_runs_achieving_sInf`, `Matrix.benchmarkMatrix3_global_min_and_attainment`, `Matrix.rankOneCompBenchmark3`, `Matrix.rankOneCompBenchmark3_joint_nonvacuity` |

## Intended-Domain Non-Vacuity Witnesses

- **`Matrix.exists_strict_rank_reduction_identity_witness`** (`Townsend.lean`): instantiates  on the $10000 \times 10000$ identity matrix at $\varepsilon = 1/2$, achieving strict rank compression (`townsendRank 10000 (1/2) ≤ 4320 < 10000`) with Chebyshev error $\le 1/2$ while every such approximation has Frobenius error $\ge 1$.
- **`Matrix.benchmarkMatrix3`** (`Preliminaries.lean`, `Alternance.lean`, `DNFPruning.lean`): nonsingular $3 \times 3$ matrix in $\mathrm{PC}_{3,3}$ ($\det = 896 \ne 0$) jointly instantiating normalized-iterate compactness, two-dimensional alternance existence, and global rank-1 Chebyshev minimum attainment (`Matrix.benchmarkMatrix3_global_min_and_attainment`).
- **`Matrix.signBenchmarkMatrix3` & `Matrix.fourCompBenchmarkMatrix3`** (`SignComponents.lean`): nonsingular $3 \times 3$ matrices in $\mathrm{PC}_{3,3}$ ($\det = 232$ and $\det = 30$) witnessing maximum depth $3 > 2$ (`signBenchmarkMatrix3_depth_eq_three`) and multi-component tree decomposition with $|F| = 2$ and $4$ isomorphic components (`fourCompBenchmarkMatrix3_card_components`).
- **`Matrix.rankOneCompBenchmark3`** (`DNFPruning.lean`): nonsingular $3 \times 3$ matrix in $\mathrm{PC}_{3,3}$ ($\det = 11 \ne 0$) belonging to the same connected component of $\mathrm{PC}_{3,3}$ as a rank-1 matrix, jointly certifying `Matrix.rankOneCompBenchmark3_joint_nonvacuity` (every Chebyshev starting point converges in residual energy to the global rank-1 Chebyshev distance).
