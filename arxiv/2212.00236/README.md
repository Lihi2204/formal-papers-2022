# Hyperfiniteness of Boundary Actions of Relatively Hyperbolic Groups (`arXiv:2212.00236v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hyperfiniteness of boundary actions of relatively hyperbolic groups*
- **Author(s)**: Chris Karpinski
- **Copyright**: Copyright © 2022, 2024 Chris Karpinski (retained under CC BY 4.0).
- **Source**: Preprint https://arxiv.org/abs/2212.00236v1 (`arXiv:2212.00236v1`, 2022); published version: *Groups, Geometry, and Dynamics* 18 (2024), 1071–1095, DOI: https://doi.org/10.4171/ggd/813
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes **Theorem A** and **Corollary B** of Chris Karpinski (`arXiv:2212.00236v1`) together with every intermediate definition, claim, lemma, proposition, and theorem in Sections 1–4, proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Theorem A**: For any finitely generated group $G$ hyperbolic relative to a finite collection of subgroups $\mathcal{P} = \{H_k\}_{k \in \kappa}$ (`Group.IsRelativelyHyperbolic G H`) and any finite generating set $X$ of $G$, the left-multiplication action of $G$ on the geodesic boundary $\partial \hat{\Gamma}$ of the relative Cayley graph $\hat{\Gamma} = \mathrm{Cay}(G, X \cup \mathcal{H})$ induces a hyperfinite Borel orbit equivalence relation (`Papers.arxiv_2212_00236.isHyperfiniteBorel_relBoundaryOrbitRel_of_isRelativelyHyperbolic`), invariant under change of finite generating set (`relBoundaryOrbitRel_isHyperfiniteBorel_iff_of_finGen`).
- **Corollary B**: Under the same hypotheses, the natural action of $G$ on the Bowditch boundary $\partial(G, \mathcal{P})$ induces a hyperfinite Borel orbit equivalence relation (`Papers.arxiv_2212_00236.isHyperfiniteBorel_bowditchBoundaryOrbitRel`, `exists_bowditchBoundary_isHyperfiniteBorel`).

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Theorem A, Corollary B | `Papers.arxiv_2212_00236.MainResults` | `isHyperfiniteBorel_relBoundaryOrbitRel`, `relBoundaryOrbitRel_isHyperfiniteBorel_iff_of_finGen`, `isHyperfiniteBorel_relBoundaryOrbitRel_of_isRelativelyHyperbolic`, `isHyperfiniteBorel_bowditchBoundaryOrbitRel`, `exists_bowditchBoundary_isHyperfiniteBorel` |
| §2.1–2.2 Theorem 2.1, Definitions 2.2–2.6 | `Papers.arxiv_2212_00236.Defs` | `RelCayleyGraph`, `RelCayleyBoundary`, `relBoundaryOrbitRel`, `BowditchBoundary`, `bowditchBoundaryOrbitRel`, `bowditchBoundaryEmbedding`, `isEmbedding_bowditchBoundaryEmbedding`, `bowditchBoundaryEmbedding_smul`, `countable_compl_range_bowditchBoundaryEmbedding`, `isHyperfiniteBorel_bowditch_of_relBoundary`, `cgrSet`, `geoZeroSet`, `horoLimitSet`, `sector`, `specialVertices`, `minSpecialSet`, `modifiedCgrSet`, `geoOneSet` |
| §3 Theorem 3.1, Theorem 3.2, Theorem 3.3 | `Papers.arxiv_2212_00236.GeodesicRayBundle` | `cgrSliceBound`, `finite_cgrSlice_and_ncard_le`, `nonempty_cgrSet`, `finite_geoZeroSet_inter_closedBall_and_ncard_le`, `finite_geoOneSet_inter_closedBall`, `finite_symmDiff_geoOneSet`, `exists_finGenSet_finite_symmDiff_geoOneSet` |
| §4 Binary edge coding, Definitions 4.1–4.2, Proposition 4.3, Definition 4.4 ($T_n^\eta$, $g_n^\eta$, $k_n^\eta$) | `Papers.arxiv_2212_00236.LabelCoding` | `BinaryMatrix`, `restrictMatrix`, `truncSeq`, `codedRayLabel`, `codedRayLabel_leftMul`, `eq_of_zero_eq_of_codedRayLabel_eq`, `minInfMatrix`, `restrictMatrix_minInfMatrix_succ`, `minInfMatrix_smul`, `tSet`, `tSet_infinite`, `gMin`, `kDist` |
| §4 Proposition 4.5, Claims 4.6–4.9 | `Papers.arxiv_2212_00236.SequentialCompactness` | `exists_seq_cgrSet_subseq_tendsto`, `isClosed_cgrRaySet`, `isCompact_cgrSet`, `isClosed_cgrRelSet`, `measurableSet_finitePrefixCgrSet`, `measurableSet_horoLimitRelSet` |
| §4 Claims 4.10–4.17 | `Papers.arxiv_2212_00236.BorelClaims` | `horoSectionFn`, `measurable_horoSectionFn`, `measurableSet_sectorSectionRelSet`, `measurableSet_specialVerticesRelSet`, `measurableSet_specialHoroLimitRelSet`, `measurableSet_minSpecialRelSet`, `measurableSet_geoOneWitnessRelSet`, `measurableSet_geoOneRelSet`, `measurableSet_geoOnePrefixCgrSet`, `measurableSet_minInfMatrixGraph` |
| §4 Definition 4.18, Lemmas 4.19–4.20 | `Papers.arxiv_2212_00236.NonDivergentSmoothness` | `nonDivRelBoundarySet`, `stableMinWitness`, `measurableSet_nonDivRelBoundarySet`, `nonDivReduction`, `borelReducible_relBoundaryOrbitRel_nonDiv`, `isSmooth_relBoundaryOrbitRel_saturation_nonDiv` |
| §4 Definition 4.21, Lemmas 4.22–4.25 | `Papers.arxiv_2212_00236.Hyperfiniteness` | `divRelBoundarySet`, `hSetFn`, `shiftMulAction`, `ncard_range_hSetFn_inter_orbit_le`, `measurable_hSetFn`, `finiteBorelShiftExt`, `shiftExtReductionFn`, `eOneCodingFn`, `ePrimeSetoid`, `isHyperfiniteBorel_ePrimeSetoid`, `homomorphism_relBoundaryOrbitRel_div_to_eOne` |
