# Formalization of `arXiv:2208.12746v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A geometric decomposition of real diagonalizable matrices with complex eigenvalues*
- **Author(s)**: Cristobal Arratia
- **Copyright**: Copyright © 2022 Cristobal Arratia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12746 (`arXiv:2208.12746v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [GeometricWedge.lean](Papers/arxiv_2208_12746/GeometricWedge.lean): Clifford-algebra geometric product and $2$-blade identities (`clifford_mul_eq_scalar_add_bivector`, `clifford_twoBlade_sq`), matrix outer product `outerWedge` (`u ∧ v = u vᵀ - v uᵀ`), orthogonality `dotProduct_outerWedge_mulVec`, plane-span containment `outerWedge_mulVec_mem_span`, annihilation of orthogonal vectors `outerWedge_mulVec_eq_zero_of_ortho`, cubic identity `outerWedge_cube`, and $\pi/2$ rotation geometry (`outerWedge_sq_mulVec_of_orthonormal`, `outerWedge_mulVec_right_direction`).
- [ComplexEigenComponent.lean](Papers/arxiv_2208_12746/ComplexEigenComponent.lean): real/imaginary splitting of complex eigenvectors (`realPartVec`, `imagPartVec`, `complexVec`), real $2 \times 2$ canonical block `realCanonicalBlock`, left/right eigenvector equivalences, biorthogonality (`dotProduct_star_eq_zero_of_ne`, `conj_biorthogonal_iff`, `conj_biorthogonal_of_imag_ne_zero`, `cross_pair_biorthogonal_eq_zero`), biorthogonal rank-one spectral expansion `eq_sum_rankOne_of_biorthogonal`, and the single-pair real operator $M_\lambda$ (`complexEigenComponent`) with left/right-blade equivalence (`complexEigenComponent_eq_rightBlade`), conjugate and phase invariance (`complexEigenComponent_conj_invariant`, `complexEigenComponent_phase_invariant`), transpose symmetry (`complexEigenComponent_transpose`), normal-matrix specialization (`complexEigenComponent_normal`), eigenvector reproduction and annihilation, and complexification identity (`complexEigenComponent_map_ofReal_eq`).
- [RealGeometricDecomposition.lean](Papers/arxiv_2208_12746/RealGeometricDecomposition.lean): full real geometric decomposition `realGeometricDecomposition` and recovery theorem `realGeometricDecomposition_eq_of_biorthogonal`, real block-diagonal canonical form `realCanonicalFormMatrix` / `realEigenBasisMatrix` with invertibility and intertwining identity (`exists_inv_realEigenBasisMatrix`, `mul_realEigenBasisMatrix_eq_mul_realCanonicalFormMatrix`), and the concrete non-normal $2 \times 2$ witness `example_nonnormal_fin2_decomposition`.
- [DiagonalizableExistence.lean](Papers/arxiv_2208_12746/DiagonalizableExistence.lean): unconditional existence of the real geometric decomposition (`exists_realGeometricDecomposition`) and real block-diagonal canonical similarity form (`exists_realCanonicalForm`) for every real square matrix whose complexification is diagonalizable (`Matrix.IsDiagonalizable`).
- [../arxiv-2208.12746.lean](Papers/arxiv_2208_12746/): umbrella module exporting all submodules above.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using scoped `lake build`, `lake exe runLinter`, `lake exe module-system`, and `lake exe axioms --module`.
