# Isospectral Graphs via Spectral Bracketing (`arXiv:2207.03924v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Stewart Fabila-Carrasco, Fernando Lledó, and Olaf Post,
*"Isospectral graphs via spectral bracketing"* (`arXiv:2207.03924v1`, DOI
`10.1016/j.laa.2024.04.027`), proven unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Isospectral graphs via spectral bracketing*
- **Author(s)**: John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post
- **Copyright**: Copyright © 2022–2025 John Stewart Fabila-Carrasco, Fernando Lledó, Olaf Post (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.03924 (`arXiv:2207.03924v1`); DOI: https://doi.org/10.1016/j.laa.2024.04.027; Linear Algebra and its Applications (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper constructs infinite families of non-isomorphic graphs that are isospectral with respect
to both the standard normalized Laplacian $\Delta_G$ and the signless standard Laplacian
$\Delta_{G^+}$, as well as their equilateral metric-graph realizations $\Gamma_L(G)$ under
Kirchhoff vertex conditions, without relying on Sunada's group-theoretic method. Instead, the
authors combine eigenvalue interlacing under admissible vertex contractions with a spectral
bracketing criterion that reconstructs the full eigenvalue multiset from lower-bound spectral
families and one missing eigenvalue via the trace identity $\operatorname{tr}(\Delta_G) = |V|$.

All results in Sections 2, 3, and 4 of `arXiv:2207.03924v1`—including the general spectral
bracketing theorem, the fuzzy ball construction $\widehat{K}_r(A)$, the fuzzy complete bipartite
construction $\widehat{K}_{p,r}(A)$, all-edge subdivisions $S(G)$, the equilateral metric-graph
isospectrality corollaries for all three families, and all concrete examples (Remark 4.5,
Example 4.6, the $p = 2, r = 5, s = 2$ complete bipartite example, $S(\widehat{K}_5(A))$ vs
$S(\widehat{K}_5(B))$, and Example 4.7)—are formalized in Lean 4 under standard Lean axioms.

## Module Structure

| Module | Paper Section | Key Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2207_03924.lean`](Papers/arxiv_2207_03924/) | All | Root re-export module |
| [`Papers/arxiv_2207_03924/Basic.lean`](Papers/arxiv_2207_03924/Basic.lean) | Section 2 | Finite simple graphs without isolated vertices, degree lists, admissible vertex contractions (Definition 2.1), $\ell^2(V, \deg)$, $\Delta_G$ and $\Delta_{G^+}$ (Definition 2.2), orthonormal degree-basis matrices (Remark 2.3), operator-eigenvalue equivalence, ordered spectra in $[0, 2]$ |
| [`Papers/arxiv_2207_03924/Defs.lean`](Papers/arxiv_2207_03924/Defs.lean) | Section 4 | Combinatorial $s$-partitions `SPartition r s` backed by Mathlib's `Nat.Partition r` and canonical block maps |
| [`Papers/arxiv_2207_03924/Bracketing.lean`](Papers/arxiv_2207_03924/Bracketing.lean) | Section 3 | Spectral preorders $\preccurlyeq_t$ (Definition 3.1), spectral bracketing (Eq. (1.1), Remark 3.3), eigenvalue counting bounds (Proposition 3.4), admissible contraction bracketing (Proposition 3.5), multiset reconstruction (Theorem 3.7), trace completion (Remark 3.8(b)), bipartite spectral symmetry |
| [`Papers/arxiv_2207_03924/FuzzyBall.lean`](Papers/arxiv_2207_03924/FuzzyBall.lean) | Section 4.1 | Decorated complete graphs $\widehat{K}_r$ (Lemma 4.1), fuzzy balls $\widehat{K}_r(A)$, exact spectra for $\Delta$ and $\Delta^+$ (Corollary 4.3), discrete and equilateral metric-graph non-isomorphism & isospectrality (Theorem 4.2, Corollary 4.4), Remark 4.5 ($r = 4$), Example 4.6 ($r = 6$) |
| [`Papers/arxiv_2207_03924/CompleteBipartite.lean`](Papers/arxiv_2207_03924/CompleteBipartite.lean) | Section 4.2 | Decorated complete bipartite graphs $\widehat{K}_{p,r}$, fuzzy complete bipartite graphs $\widehat{K}_{p,r}(A)$, exact spectra, discrete and equilateral metric-graph non-isomorphism & isospectrality, $p = 2, r = 5, s = 2$ discrete & metric examples and Section 4.2 table counterexamples |
| [`Papers/arxiv_2207_03924/Subdivision.lean`](Papers/arxiv_2207_03924/Subdivision.lean) | Section 4.3 | All-edge subdivisions $S(G)$, discrete and equilateral metric-graph isospectrality transfer, subdivided fuzzy-ball & bipartite families, $S(\widehat{K}_5(A))$ vs $S(\widehat{K}_5(B))$, Example 4.7 $S(\widehat{K}_{2,5}(A))$ vs $S(\widehat{K}_{2,5}(B))$ |

## Main Declarations (`namespace Papers.arxiv_2207_03924`)

- **Section 2 ([`Basic.lean`](Papers/arxiv_2207_03924/Basic.lean))**: `degreeList`, `isEmpty_iso_of_degreeList_ne`,
  `contractGraph`, `shrinkingNumber`, `IsAdmissibleContraction`, `degreeInner`, `degreeNormSq`,
  `standardLaplacian`, `signlessStandardLaplacian`, `standardLaplacian_const`,
  `signlessStandardLaplacian_const`, `degreeInner_standardLaplacian_symm`,
  `degreeInner_signlessStandardLaplacian_symm`, `degreeBasisVec`,
  `degreeInner_degreeBasisVec_standardLaplacian`,
  `degreeInner_degreeBasisVec_signlessStandardLaplacian`,
  `mem_laplacianSpectrum_iff_exists_eigenfunction`,
  `mem_signlessSpectrum_iff_exists_eigenfunction`, `laplacianSpectrum`, `signlessSpectrum`,
  `laplacianSpectrum_mem_Icc`, `signlessSpectrum_mem_Icc`, `count_zero_laplacianSpectrum_eq_one_iff`,
  `two_mem_signlessSpectrum`, `two_mem_laplacianSpectrum_iff_isBipartite`.
- **Section 4 Preliminaries ([`Defs.lean`](Papers/arxiv_2207_03924/Defs.lean))**: `SPartition`, `SPartition.partsList`,
  `SPartition.part`, `SPartition.blockMap`, `SPartition.blockMap_surjective`,
  `SPartition.card_fiber_blockMap`.
- **Section 3 ([`Bracketing.lean`](Papers/arxiv_2207_03924/Bracketing.lean))**: `SpectralPreorder`,
  `SignlessSpectralPreorder`, `SpectralBracketing`, `SignlessSpectralBracketing`,
  `contraction_spectralBracketing`, `contraction_spectralBracketing_symm`,
  `contraction_signlessSpectralBracketing`, `contraction_signlessSpectralBracketing_symm`,
  `laplacianSpectrum_eq_biUnion_of_spectralBracketing`,
  `signlessSpectrum_eq_biUnion_of_spectralBracketing`, `laplacianSpectrum_eq_of_one_missing`,
  `signlessSpectrum_eq_of_one_missing`, `knownEigenvalue_singleton_spec`,
  `knownEigenvalue_singleton_signlessSpec`, `bipartite_signlessSpectrum_eq_laplacianSpectrum`,
  `bipartite_mem_laplacianSpectrum_iff_two_sub`, `bipartite_count_laplacianSpectrum_eq_two_sub`.
- **Section 4.1 ([`FuzzyBall.lean`](Papers/arxiv_2207_03924/FuzzyBall.lean))**: `decoratedCompleteGraph`,
  `completeGraph_eigenvalue_multiplicity`, `decoratedCompleteGraph_eigenvalues_multiplicity`,
  `decoratedCompleteGraph_eigenvalues_count`, `fuzzyBall`, `fuzzyBall_laplacianSpectrum_multiset`,
  `fuzzyBall_signlessSpectrum_multiset`, `fuzzyBall_not_iso_and_isospectral`,
  `fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral`,
  `fuzzyBall_four_two_remark`, `fuzzyBall_six_three_example`.
- **Section 4.2 ([`CompleteBipartite.lean`](Papers/arxiv_2207_03924/CompleteBipartite.lean))**: `decoratedCompleteBipartite`,
  `completeBipartiteGraph`, `fuzzyCompleteBipartite`,
  `fuzzyCompleteBipartite_laplacianSpectrum_multiset`,
  `fuzzyCompleteBipartite_signlessSpectrum_multiset`,
  `fuzzyCompleteBipartite_not_iso_and_isospectral`,
  `fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral`,
  `fuzzyCompleteBipartite_two_five_example`, `fuzzyCompleteBipartite_two_five_metric_example`,
  `fuzzyCompleteBipartite_two_five_erratum_counterexample`,
  `decoratedCompleteBipartite_two_five_erratum_counterexample`.
- **Section 4.3 ([`Subdivision.lean`](Papers/arxiv_2207_03924/Subdivision.lean))**: `edgeSubdivision`,
  `edgeSubdivision_not_iso_and_isospectral`,
  `edgeSubdivision_equilateralMetricGraph_not_iso_and_isospectral`,
  `subdivided_fuzzyBall_not_iso_and_isospectral`,
  `subdivided_fuzzyBall_equilateralMetricGraph_not_iso_and_isospectral`,
  `subdivided_fuzzyCompleteBipartite_not_iso_and_isospectral`,
  `subdivided_fuzzyCompleteBipartite_equilateralMetricGraph_not_iso_and_isospectral`,
  `subdivided_fuzzyBall_five_two_spectrum_multiset`, `subdivided_fuzzyBall_five_two_example`,
  `subdivided_fuzzyCompleteBipartite_two_five_example`.

## Formalization Notes

1. **Eigenvalue table for $\widehat{K}_{2,5}(A)$ in Section 4.2 (`arXiv:2207.03924v1`)**:
   - For $p = 2$, $r = 5$, and $s = 2$ (with $A = \{4, 1\}$ and $B = \{2, 3\}$), the source text
     lists $\Lambda_1 = \{\frac{1}{2}, \frac{3}{2}\}$ (as well as $\frac{1}{3}$ in the surrounding
     multiplicity discussion) of multiplicity $\mu_1 = 4$ as eigenvalues of the auxiliary graph
     $G_1 = \widehat{K}_{2,5}$, and concludes
     $\sigma(\widehat{K}_{2,5}(A)) = \{0, \frac{1}{2}, 1^{(5)}, \frac{3}{2}, 2\}$.
   - For general $p \ge 1$ and $r \ge 1$, the partially pendant-decorated complete bipartite graph
     $\widehat{K}_{p,r}$ has eigenvalues $1 \pm \frac{1}{\sqrt{p + 1}}$ of multiplicity $r - 1$
     (since contracting the $p$ degree-$r$ vertices to a single vertex of degree $pr$ yields a
     starlike quotient whose nontrivial eigenvalues satisfy $(\lambda - 1)^2 = \frac{1}{p+1}$).
     For $p = 2$ and $r = 5$, $r - 1 = 4$ and $1 \pm \frac{1}{\sqrt{p + 1}} = 1 \pm \frac{1}{\sqrt{3}}$
     (whereas $\frac{1}{2}$ and $\frac{3}{2}$ correspond to $p = 3$), so for every $2$-partition $A$
     of $5$:
     $$\sigma\bigl(\widehat{K}_{2,5}(A)\bigr) = \sigma\bigl(\widehat{K}_{2,5}^{+}(A)\bigr) = \Bigl\{0,\; 1 - \frac{1}{\sqrt{3}},\; 1^{(5)},\; 1 + \frac{1}{\sqrt{3}},\; 2\Bigr\}.$$
     (Section 4.3, Example 4.7, transfers signless isospectrality from $\widehat{K}_{2,5}(A)$ and
     $\widehat{K}_{2,5}(B)$ without repeating the Section 4.2 eigenvalue table.)
   - Formalized in Lean 4:
     - Counterexamples refuting $\frac{1}{2}, \frac{3}{2} \in \sigma(\widehat{K}_{2,5})$ and
       $\frac{1}{2}, \frac{3}{2}, \frac{1}{3} \in \sigma(\widehat{K}_{2,5}(A))$:
       `Papers.arxiv_2207_03924.decoratedCompleteBipartite_two_five_erratum_counterexample` and
       `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_erratum_counterexample` in
       [`CompleteBipartite.lean`](Papers/arxiv_2207_03924/CompleteBipartite.lean).
     - Exact general formula and corrected $p = 2, r = 5, s = 2$ discrete & metric examples:
       `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_laplacianSpectrum_multiset`,
       `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_example`, and
       `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_metric_example` in
       [`CompleteBipartite.lean`](Papers/arxiv_2207_03924/CompleteBipartite.lean).
2. **Parameter and partition-label typography in Section 4.2 (`arXiv:2207.03924v1`)**:
   - In Section 4.2, the text writes $\mu_1 - (r - s) = 4 - (6 - 3) = 1$ (writing $6 - 3$ in place
     of $5 - 2$, yielding the same shift $3$), and later writes $r = 6$ with $A = \{2, 3\}$,
     $B = \{1, 4\}$ (whereas $r = 5$ throughout Figure 2 and the rest of Section 4.2, and the
     labels $A$ and $B$ are swapped relative to Figure 2, where $A = (4, 1)$ and $B = (2, 3)$).
   - `Papers.arxiv_2207_03924.fuzzyCompleteBipartite_two_five_example` formalizes
     $p = 2, r = 5, s = 2$ with $A = \{4, 1\}$ and $B = \{2, 3\}$ (matching Figure 2) and proves
     the 9-vertex sorted degree lists `[1, 3, 3, 3, 3, 3, 4, 5, 5]` for $\widehat{K}_{2,5}(A)$ and
     `[2, 3, 3, 3, 3, 3, 3, 5, 5]` for $\widehat{K}_{2,5}(B)$.
