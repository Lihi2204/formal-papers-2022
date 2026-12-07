# Graph Fourier Transforms on Directed Product Graphs (`arXiv:2209.01336v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Cheng Cheng, Yang Chen, Jeon Yu Lee (written Yeon Ju Lee in the TeX manuscript), and Qiyu Sun, *"Graph Fourier transforms on directed product graphs"* (`arXiv:2209.01336v2`, `MultipleDGFTarXivSubmissionR1.tex`).

## Scope

All mathematical definitions, intermediate lemmas, algorithms, theorems, and appendices in Sections 2–3 and Appendices A–C (together with the algebraic bandlimiting formulation  of Section 4) of `arXiv:2209.01336v2` are formalized inside `namespace Papers.arxiv_2209_01336`.

## Formalization Notes

- **Section 4 empirical material**: Section 4 consists of empirical MATLAB denoising experiments, plots, and SNR tables on hourly weather station temperature datasets (Brest, France and U.S. locations); its algebraic low-frequency projection formulas / and  are covered by `lowFreqBox_eq_sum_vecMulVec`, `lowFreqBox_vecLinearEquiv`, `lowFreqBox_vec`, and `lowFreqKron_vec`, while empirical simulations and figures carry no formal theorems.
- **Matrix signal shape convention**: Prose at `MultipleDGFTarXivSubmissionR1.tex:395` writes $\mathbf{X} = [\mathbf{x}_i]_{i \in V_1} \in \mathbb{R}^{N_1 \times N_2}$ where each $\mathbf{x}_i$ is a graph signal on $\mathcal{G}_2$ (length $N_2$), whereas eq. (3.9), Algorithms 3.1–3.2, and eq. (4.3) consistently treat $\mathbf{X}$ as an $N_2 \times N_1$ matrix (`X : Matrix V₂ V₁ ℝ`) so that column-major vectorization `X.vec : V₁ × V₂ → ℝ` (`X.vec (i, j) = X j i`) satisfies `(D₁ ⊗ₖ D₂)ᵀ *ᵥ X.vec = (D₂ᵀ * X * D₁).vec`.
- **Domain hypotheses, self-loops, and matrix generality**:
  - The box-product in-degree Laplacian identity `digraphInLaplacian_boxProd` holds unconditionally for arbitrary finite digraphs `D₁, D₂` (even with self-loops), as do the weighted Kronecker-sum Laplacian identities `inLaplacian_kroneckerSum` and `outLaplacian_transpose_kroneckerSum`, and the bandlimiting Theorems 2.2 and 3.2 (`l2Norm_sub_lowFreqBox_le_digraph`, `l2Norm_sub_lowFreqKron_le_digraph`).
  - Bandlimiting Theorems 2.2 and 3.2 ( and ) are proved both unconditionally in multiplicative form (`2 * σ_{M-1} * ...` and `2 * μ_{M-1} * ...`, covering `σ_{M-1} = 0` or `μ_{M-1} = 0`) and in divided form under strict positivity of the cutoff frequency (`0 < σ_{M-1}` and `0 < μ_{M-1}`), alongside full-bandwidth boundary identities (`lowFreqBox_full`, `lowFreqKron_full`).
  - Theorem 3.3 makes explicit the standing looplessness hypotheses (`D₁.IsLoopless`, `D₂.IsLoopless`) alongside non-edgelessness (`D₁ ≠ ⊥`, `D₂ ≠ ⊥`), accompanied by joint non-vacuity (`witness_theorem33_pos`) and sharpness witnesses for both non-edgelessness (`witness_theorem33_sharpness_edgeless`) and looplessness (`witness_theorem33_sharpness_selfLoop`, since `digraphInLaplacian D.loopless = digraphInLaplacian D`). Core results are also stated for general real matrices `L₁, L₂` (covering weighted directed graphs) and undirected `SimpleGraph` / `SimpleGraph.WeightedGraph` carriers.
- **Upstream canonical bridges**: `MatrixSVD` is bridged on `Fin N` to `PaperLib.Analysis.Matrix.CompactSVD` (`Matrix.CompactSVD`, `Matrix.FullSVD` via `toCompactSVD`, `ofCompactSVD`, `toFullSVDRev`, `ofFullSVDRev`) and `Matrix.orthogonalGroup`, and in the undirected setting `svdGFT_eigenvectorUnitary_eq_graphFourierTransform` connects directly to `Matrix.IsHermitian.graphFourierTransform` (`PaperLib.Combinatorics.SpectralGraph.GraphFilter`).

## Source & Attribution

- **Title**: *Graph Fourier transforms on directed product graphs*
- **Author(s)**: Cheng Cheng, Yang Chen, Jeon Yu Lee, Qiyu Sun (written as Yeon Ju Lee in the TeX manuscript)
- **Copyright**: Copyright © 2022 Cheng Cheng, Yang Chen, Jeon Yu Lee, Qiyu Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.01336 (`arXiv:2209.01336v2`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2209_01336.lean](Papers/arxiv_2209_01336/) | Umbrella module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2209_01336/Defs.lean) | In-degree Laplacians, box-product Kronecker sum (eq. 2.1), `l2Norm`, ascending `MatrixSVD` bridged to `CompactSVD`/`FullSVD`, $\mathcal{F}_\square$ and $\mathcal{F}_\otimes$ (Defs. 2.1 & 3.1), frequency sum ordering, and Algs. 3.1–3.2 |
| [CartesianProductGFT.lean](Papers/arxiv_2209_01336/CartesianProductGFT.lean) | Rank-one SVD expansion (eq. 2.2), inversion (eq. 2.7), Parseval (eq. 2.6 & stacked `Fin.append`), low-frequency formulas (eqs. 2.7 & 4.2), Theorem 2.2, Appendix A |
| [SeparableProductGFT.lean](Papers/arxiv_2209_01336/SeparableProductGFT.lean) | Kronecker orthogonality (eq. 3.2), inversion (eq. 3.6) & Parseval (eq. 3.5 & stacked `Fin.append`), mixed Kronecker formulas (eq. 3.9, Algs. 3.1–3.2, eq. 4.3), Theorem 3.2, Appendix B, non-vacuity witness |
| [UndirectedCoincidence.lean](Papers/arxiv_2209_01336/UndirectedCoincidence.lean) | Symmetric eigendecompositions (eqs. 2.3–2.4), undirected coincidence (eq. 3.7) & `graphFourierTransform` bridge, Theorem 3.3 & Appendix C, positive and sharpness witnesses |

## Main Results

- **Section 2 (Joint GFT $\mathcal{F}_\square$)**:
  - Box-product Laplacian : `digraphInLaplacian_boxProd`, `digraphInLaplacian_boxProd_uncond`, `inLaplacian_kroneckerSum`, `outLaplacian_kroneckerSum`, `outLaplacian_transpose_kroneckerSum`, `reverse_adjMatrix_boxProd`.
  - Ascending SVD existence  and zero singular value: `exists_isAscSVD`, `exists_isAscSVD_fin`, `MatrixSVD.IsAscSVD.s_zero_eq_zero_of_mulVec_one`, `digraphInLaplacian_s_zero_eq_zero`.
  - Rank-one expansion, inversion , and Parseval: `MatrixSVD.IsOrthoSVD.eq_sum_vecMulVec`, `invGftBox_gftBox`, `l2Norm_gftBox`, `l2Norm_gftBox_finAppend`.
  - Bandlimiting Theorem 2.2  (Appendix A ): `lowFreqBox_eq_sum_vecMulVec`, `lowFreqBox_vecLinearEquiv`, `lowFreqBox_vec`, `lowFreqBox_full`, `l2Norm_sub_lowFreqBox_le_kronecker`, `l2Norm_sub_lowFreqBox_le_digraph`, `witness_theorem22_orientedPath_boxProd`.
- **Section 3 (Separable GFT $\mathcal{F}_\otimes$ and Rigidity)**:
  - Kronecker orthogonality , inversion , and Parseval: `kronecker_transpose_mul_self`, `kronecker_mul_transpose_self`, `invGftKron_gftKron`, `l2Norm_gftKron`, `l2Norm_gftKron_finAppend`.
  - Directional algorithms , , and eq. 4.3 : `gftKron_vec`, `invGftKron_vec`, `algGftKron_spec`, `algInvGftKron_spec`, `lowFreqKron_vec`.
  - Bandlimiting Theorem 3.2  (Appendix B ): `kronLowFreqSet_full`, `lowFreqKron_full`, `l2Norm_sub_lowFreqKron_le`, `l2Norm_sub_lowFreqKron_le_digraph`, `l2Norm_sub_lowFreqKron_le_digraph_asc`, `exists_nonvacuous_gft2approximation_witness`.
  - Undirected eigendecomposition & coincidence: `exists_symm_eigen_decomp_digraph`, `symm_kroneckerSum_eigen_eq`, `symm_digraphInLaplacian_boxProd_eigen_eq`, `undirected_gftBox_eq_gftKron`, `undirected_digraph_gftBox_eq_gftKron`, `undirected_weightedGraph_gftBox_eq_gftKron`, `undirected_simpleGraph_gftBox_eq_gftKron`, `svdGFT_eigenvectorUnitary_eq_graphFourierTransform`, `witness_undirected_gftBox_eq_gftKron`.
  - Symmetry rigidity Theorem 3.3  (Appendix C ): `isSymm_of_gftBox_eq_gftKron`, `isSymmetric_of_gftBox_eq_gftKron`, `isSymmetric_of_gftBox_eq_gftKron_eq`, `isSymmetric_of_ascSVD_gftBox_eq_gftKron`, `witness_theorem33_pos`, `witness_theorem33_sharpness_edgeless`, `witness_theorem33_sharpness_selfLoop`.
