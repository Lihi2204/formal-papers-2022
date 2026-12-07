# Formalization of `arXiv:2208.09875v2`: Tensor-Based Flow Reconstruction from Optimally Located Sensor Measurements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mohammad Farazmand and Arvind K. Saibaba, *"Tensor-based flow reconstruction from optimally located sensor measurements"*, `arXiv:2208.09875v2` (physics.flu-dyn, 2022; published in *Journal of Fluid Mechanics*, DOI `10.1017/jfm.2023.269`).

## Source & Attribution

- **Title**: *Tensor-based flow reconstruction from optimally located sensor measurements*
- **Author(s)**: Mohammad Farazmand, Arvind K. Saibaba
- **Copyright**: Copyright © 2022 Mohammad Farazmand, Arvind K. Saibaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.09875 (`arXiv:2208.09875v2`); DOI: https://doi.org/10.1017/jfm.2023.269; arXiv physics.flu-dyn (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, constructions, intermediate lemmas, and theorems live inside `namespace Papers.arxiv_2208_09875` and are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every mathematical claim in Sections 2.1–2.3, Eq. (3.2) of Section 3.2, and Appendix A of `main_JFMRapids.tex`, including self-contained proofs under standard Lean axioms of the cited supporting theorems:

- **Tensor setup & HOSVD tail bound (Section 2.1, Appendix A)**: mode unfoldings, mode-$n$ product commutativity/composition, Kronecker spectral norm multiplicativity, snapshot-matrix equivalence $\mathbf{G} = \mathbf{G}_{(d+1)}^\top$, and the spatial-mode HOSVD orthogonal-projection bound (Vannieuwenhoven et al. 2012, Corollary 5.2).
- **Vectorized POD-DEIM (Section 2.2 Eqs. (2.2)–(2.3), Section 3.2 Eq. (3.2))**: block CPQR sensor placement, invertibility of $\mathbf{S}^\top \mathbf{U}_r$, exact sensor interpolation, training-set Frobenius error bound Eq. (2.3), and test-sample $\ell_2$ error bound Eq. (3.2) (Chaturantabut–Sorensen 2010, Lemma 3.2).
- **Strong rank-revealing QR & conditioning (Eq. (2.9))**: Gu–Eisenstat (1996, Algorithm 4 / Theorem 3.2) sRRQR existence for any $f \ge 1$ and Drmač–Saibaba (2018, Lemma 2.1) conditioning bound $\|(\mathbf{S}^\top \mathbf{\Phi})^{-1}\|_2 \le \sqrt{1 + f^2 r (N - r)}$.
- **Tensor-DEIM reconstruction, interpolation & cost analysis (Section 2.3 Eqs. (2.5)–(2.6), Eq. (2.8), Sections 2.3.1–2.3.2 Eq. (2.10))**: Cartesian sensor reconstruction, sequential mode-product equivalence, reduction to vector-DEIM when $d = 1$, exact sensor interpolation, test-sample Frobenius error bound Eq. (2.8) (Kirsten 2022, Proposition 1), storage compression ratio Eq. (2.10) with the 3D $1024^3$, $r = 25$ calculation, and SVD / index-selection operation-count inequalities.
- **Main training error bound (Theorem 1 / `thm:mainten`, Eq. (2.7), Eq. (2.9), Appendix A)**: Szyld (2006, Theorem 2.1) Kronecker oblique-projector norm equality, Theorem 1 under general, CPQR, and ordered-thin-SVD constructions, the $f = 2$ sRRQR specialization Eq. (2.9), and concrete non-degenerate order-$(2+1)$ non-vacuity and sharpness witnesses.

The numerical experiments and plots in Section 3 (2D Kolmogorov flow DNS, NOAA OI SST V2 sea surface temperature dataset, and 3D Tangaroa large-eddy simulation MATLAB computations) are empirical evaluations outside the formal mathematical theorem scope; all mathematical error, storage, and complexity statements in Sections 2 and 3 are formalized.

## Formalization Notes

None.

## Module Overview

- [`Papers/arxiv-2208.09875.lean`](Papers/arxiv_2208_09875/): Root re-export module for `Papers.arxiv_2208_09875`.
- [`Papers/arxiv-2208.09875/Prelims.lean`](Papers/arxiv_2208_09875/Prelims.lean): Tensor operations, multirank, weighted-to-Euclidean norm bridges, Kronecker spectral norm multiplicativity, snapshot matrices, and spatial-mode HOSVD tail bounds (`sq_frobeniusNorm_sub_spatialProj_le_sum`).
- [`Papers/arxiv-2208.09875/VectorDeim.lean`](Papers/arxiv_2208_09875/VectorDeim.lean): Vectorized POD-DEIM reconstruction (`vectorDeimRecon`), CPQR block factorization, invertibility, training error Eq. (2.3) (`vectorDeim_training_frobenius_error_le`), and test error Eq. (3.2) (`vectorDeim_test_l2_error_le`).
- [`Papers/arxiv-2208.09875/StrongRRQR.lean`](Papers/arxiv_2208_09875/StrongRRQR.lean): Gu–Eisenstat `IsStrongRankRevealingQR`, existence for $f \ge 1$ (`exists_strongRankRevealingQR`), and Drmač–Saibaba Lemma 2.1 (`srrqr_inv_l2_opNorm_le`).
- [`Papers/arxiv-2208.09875/TensorDeim.lean`](Papers/arxiv_2208_09875/TensorDeim.lean): Tensor-DEIM reconstruction (`tensorDeimRecon`), $d = 1$ reduction (`tensorDeim_d_one_eq_vectorDeim`), interpolation Eq. (2.6) (`tensorDeim_interp_eq`), Szyld Kronecker projector bounds, test error Eq. (2.8) (`tensorDeim_test_frobenius_error_le`), storage Eq. (2.10) (`storageRatio_uniform_eq`, `storageRatio_3d_illustration`), and flop bounds.
- [`Papers/arxiv-2208.09875/MainTheorem.lean`](Papers/arxiv_2208_09875/MainTheorem.lean): Appendix A Szyld step (`theorem_1_appendixA_szyld_step`), Theorem 1 (`theorem_1_tensor_deim_error_cpqr`, `theorem_1_tensor_deim_error_orderedThinSVD`, `theorem_1_tensor_deim_error`), Eq. (2.9) (`tensorDeim_srrqr_f_two_error_le`, `exists_srrqr_tensorDeim_error_f_two`), and concrete order-$(2+1)$ witnesses (`theorem_1_non_degenerate_witness_fin_two`, `tensorDeim_rank_zero_boundary_witness`).
