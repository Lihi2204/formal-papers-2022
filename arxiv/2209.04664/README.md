# Backward Martingale Transport and Fitzpatrick Functions in Pseudo-Euclidean Spaces

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Kramkov and Mihai Sîrbu, *Backward martingale transport and
Fitzpatrick functions in pseudo-Euclidean spaces* (`arXiv:2209.04664`).

## Source & Attribution

- **Title**: *Backward martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces*
- **Author(s)**: Dmitry Kramkov, Mihai Sîrbu
- **Copyright**: Copyright © 2024 Dmitry Kramkov, Mihai Sîrbu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04664 (`arXiv:2209.04664`); DOI: https://doi.org/10.1214/23-aap1998; The Annals of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all 24 core statements (Theorems 2.5, 3.1–3.2, 3.4–3.5, 4.1–4.5, A.1–A.4,
Lemmas 2.7–2.14, Claims 1–2) together with Examples 2.1–2.4 and Remarks 2.6, 3.3 from
`bmt-plan.tex` (`arXiv:2209.04664v3`).

## Theorem & Result Map

| Source item (`bmt-plan.tex`) | Module | Lean declaration(s) in `Papers.arxiv_2209_04664` |
|:--- |:--- |:--- |
| Example 2.1 | `Examples.lean` | `isMaximalSMonotone_iff_eq_univ_of_sigPos_eq_dim`, `example1_posDef_fitzpatrick_proj_forward` |
| Example 2.2 | `Examples.lean` | `IsPseudoEuclideanMatrix.neg_of_sigPos_eq_zero`, `example2_negDef_fitzpatrick_proj_forward` |
| Example 2.3 | `Examples.lean` | `skewBlockMatrix`, `isSMonotone_skewBlockMatrix_iff` |
| Example 2.4 | `Examples.lean` | `canonicalSignatureMatrix`, `isSMonotone_canonicalSignatureMatrix_iff`, `isMaximalSMonotone_canonicalSignatureMatrix_iff_exists_lipschitzWith` |
| Theorem 2.5 | `OptimalityChar.lean` | `backward_martingale_duality_tfae` |
| Remark 2.6 | `OptimalityChar.lean` | `mem_sProj_tfae` |
| Lemma 2.7 | `MartingalePlan.lean`, `FirstOrderOpt.lean` | `primalValue_le_dualValue`, `primalValue_le_dualValue_of_isMaximalSMonotone` |
| Lemma 2.8 | `MartingalePlan.lean` | `isCompact_iUnion_backwardMartingalePlans` |
| Lemma 2.9 | `FirstOrderOpt.lean` | `first_order_optimality_condition` |
| Lemma 2.10 | `StrongDuality.lean` | `exists_optimal_backwardMartingalePlan`, `exists_optimal_primal_and_dual` |
| Lemma 2.11 | `OptimalityChar.lean` | `optimal_iff_mem_sProj_support` |
| Lemma 2.12 | `SubdifferentialProj.lean` | `sForwardSet_eq_intrinsicInteriorSubset`, `sForwardSet_isGreatest_convex_intrinsicInterior` |
| Lemma 2.13 | `SubdifferentialProj.lean` | `integral_mem_and_support_subset_intrinsicInteriorSubset` |
| Lemma 2.14 | `OptimalityChar.lean` | `mem_sProj_support_iff_ae_mem_sForwardSet` |
| Theorem 3.1 | `Properties.lean` | `sForwardGraph_eq_iUnion_support` |
| Theorem 3.2 | `Properties.lean` | `exists_optimal_convexOrder_and_tfae` |
| Remark 3.3 | `Properties.lean` | `unique_optimal_convexOrder_and_coupling_of_unique_plan` |
| Theorem 3.4 | `Properties.lean` | `optimal_backwardMartingalePlan_is_optimal_coupling` |
| Theorem 3.5 | `Properties.lean`, `DualUniqueness.lean` | `unique_dual_solution_on_support` |
| Theorem 4.1 | `LinearAlgebra.lean` | `existsUnique_riccati_decomp`, `riccati_decomp_properties` |
| Theorem 4.2 | `LinearAlgebra.lean` | `existsUnique_idempotent_proj`, `idempotent_proj_properties` |
| Theorem 4.3 | `LinearAlgebra.lean` | `affine_maximal_strictly_sMonotone_iff`, `sProj_affine_maximal_strictly_sMonotone` |
| Theorem 4.4 | `LinearSolutions.lean` | `affine_optimal_set_iff_linear_martingale` |
| Theorem 4.5 | `GaussianDecomp.lean` | `gaussian_optimal_decomposition` |
| Theorem A.1 | `Fitzpatrick.lean` | `isMaximalSMonotone_subdifferential_of_min_ge` |
| Theorem A.2 | `Fitzpatrick.lean` | `fitzpatrickS_closed_convex_and_sandwich`, `mem_iff_subdifferential_fitzpatrickS` |
| Claim 1 | `FitzpatrickMin.lean` | `exists_minimal_closedConvex_ge_half` |
| Claim 2 | `FitzpatrickMin.lean` | `fenchelConj_ge_half_of_minimal` |
| Theorem A.3 | `FitzpatrickMin.lean` | `tfae_forall_finSupp_ge_half_pseudoSq` |
| Theorem A.4 | `SubdifferentialProj.lean`, `Duality.lean` | `subdifferential_fitzpatrickS_of_nonempty_interior`, `subdifferential_fitzpatrickS_eq_closure_convexHull_add_normalCone` |

## Module Architecture

- **`Papers/arxiv_2209_04664.lean`**: Umbrella module importing all 15 sub-modules.
- **`Papers/arxiv_2209_04664/Defs.lean`**: Core definitions and basic APIs for pseudo-Euclidean
  bilinear pairings $S(x, y)$, signature matrices $\mathcal{S}^d_m$, maximal $S$-monotone sets
  $\mathfrak{M}(S)$, $S$-Fitzpatrick functions $\psi_G$, projection multifunctions $P_G, Q_G$,
  and backward martingale transport plans $\Gamma(\nu)$.
- **`Papers/arxiv_2209_04664/Examples.lean`**: Examples 2.1–2.4 of Section 2.
- **`Papers/arxiv_2209_04664/Fitzpatrick.lean`**: Orthogonal inertia factorization and Theorems
  A.1–A.2 of Appendix A.
- **`Papers/arxiv_2209_04664/FitzpatrickMin.lean`**: Minimal elements of $\Psi$, Claims 1–2, and
  Theorem A.3 of Appendix A.
- **`Papers/arxiv_2209_04664/SubdifferentialProj.lean`**: Projection identities (equation (29)),
  Lemmas 2.12–2.13, and the nonempty-interior case of Theorem A.4.
- **`Papers/arxiv_2209_04664/Duality.lean`**: General-domain subdifferential formula of Theorem A.4
  (equation (30)).
- **`Papers/arxiv_2209_04664/MartingalePlan.lean`**: Quadratic-growth integrability, identity
  (10), weak duality (Lemma 2.7), and $\mathcal{W}_2$-compactness (Lemma 2.8).
- **`Papers/arxiv_2209_04664/FirstOrderOpt.lean`**: Unconditional weak duality (Lemma 2.7) and the
  first-order optimality condition (Lemma 2.9).
- **`Papers/arxiv_2209_04664/StrongDuality.lean`**: Primal attainment and strong duality with
  joint primal and dual attainment (Lemma 2.10).
- **`Papers/arxiv_2209_04664/OptimalityChar.lean`**: Support characterization (Lemma 2.11),
  backward–forward equivalence (Lemma 2.14), Theorem 2.5, and Remark 2.6.
- **`Papers/arxiv_2209_04664/Properties.lean`**: Minimal support representation (Theorem 3.1),
  convex-order equivalence and uniqueness (Theorem 3.2, Remark 3.3), unconstrained optimal transport
  optimality (Theorem 3.4), and dual uniqueness (Theorem 3.5).
- **`Papers/arxiv_2209_04664/DualUniqueness.lean`**: Uniqueness of optimal dual sets and
  Fitzpatrick functions on $\operatorname{supp}(\nu)$ (Theorem 3.5).
- **`Papers/arxiv_2209_04664/LinearAlgebra.lean`**: Riccati-type PSD decomposition (Theorem 4.1),
  idempotent pseudo-orthogonal projection (Theorem 4.2), and affine maximal strictly $S$-monotone
  sets (Theorem 4.3).
- **`Papers/arxiv_2209_04664/LinearSolutions.lean`**: Linear backward martingale transport and
  affine optimal sets (Theorem 4.4).
- **`Papers/arxiv_2209_04664/GaussianDecomp.lean`**: Optimal Gaussian decomposition in
  pseudo-Euclidean spaces (Theorem 4.5).

General reusable background results developed alongside this formalization are placed in:
- `PaperLib/Analysis/Convex/ClosedHull.lean` (convex, lower semicontinuous, and closed convex
  hulls of extended-real functions and dense agreement extension)
- `PaperLib/Analysis/Convex/ClusterSubdiff.lean` (relative-interior kernels, barycenter
  support localization, and gradient-cluster subdifferential formulas)
- `PaperLib/MeasureTheory/OptimalTransport/BoundedDensityApprox.lean` (bounded-density
  approximation in $p$-Wasserstein distance)
