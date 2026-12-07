# Sparse Signal Reconstruction with QUBO Formulation in $\ell_0$-Regularized Linear Regression (`arXiv:2202.00452`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical formulations, reductions, and analytical results in Naoki Ide and Masayuki Ohzeki, *"Sparse Signal Reconstruction with QUBO Formulation in $l_0$-regularized Linear Regression"* (`arXiv:2202.00452`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sparse Signal Reconstruction with QUBO Formulation in l0-regularized Linear Regression*
- **Author(s)**: Naoki Ide, Masayuki Ohzeki
- **Copyright**: Copyright © 2022 Naoki Ide, Masayuki Ohzeki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00452 (`arXiv:2202.00452v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algebraic reductions, equivalence theorems, and analytical bounds across Sections I, II.A–II.C, III.A, and IV.A (Eqs. (1)–(3) and (5)–(19)) of `arXiv:2202.00452`. Sections III.B–III.C (empirical quantum annealing experiments on D-Wave Advantage 4.1 and simulated annealing comparisons) and Eq. (4) (physical transverse-field quantum annealing Hamiltonian background) are experimental/descriptive and carry no formal theorem claims.

Upstream shared library reuse:
- `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic` (`Matrix.OrderedSVD.exists_svd_factorization`, `Matrix.OrderedSVD.singVal`, `Matrix.OrderedSVD.rectDiag`, `Matrix.OrderedSVD.singVal_pos_iff_lt_rank`, `Matrix.OrderedSVD.singVal_eq_zero_iff_rank_le`)
- `PaperLib.Statistics.HighDimensional.GroupLassoOracle` (`Optimization.groupLassoNorm`)
- `PaperLib.Statistics.HighDimensional.SparseRegression` (`Matrix.vecL1Norm`, `Matrix.vecL2NormSq`)

## Module Structure

- `Papers/arxiv_2202_00452.lean` — Root umbrella re-exporting all submodules.
- `Papers/arxiv_2202_00452/Defs.lean` — Core binary/spin domains, $\ell_0$/$\ell_1$/group-LASSO/group-$\ell_0$ objectives, QUBO and Ising Hamiltonians, $K$-bit quantization weights, Rosenberg penalty, single- and multiple-observation penalized objectives, DOA steering-vector entries, and perturbation difference.
- `Papers/arxiv_2202_00452/QuboIsing.lean` — Exact QUBO-to-Ising algebraic identity and minimizer equivalence (Eqs. (2)–(3)), index-equivalence transport, binary $\ell_1 = \ell_0$ coincidence (Section II.A), and a non-degenerate `Fin 3` witness.
- `Papers/arxiv_2202_00452/SingleObservation.lean` — Quantization weight properties (uniform $2^{-K}$ gap, injectivity, unique zero representation, ranges $[0, 1 - 2^{-K}]$ and $[-1/2, 1/2 - 2^{-K}]$, cardinality $2^K$), Eq. (7) binary $\ell_0$ identity, Eqs. (8)–(10) Rosenberg cubic-elimination identity and auxiliary chain, Eq. (11) exact penalty equivalence with the sharp $\lambda_c \ge 1$ / $\lambda_c > 1$ threshold and counterexample for $\lambda_c \in (0, 1)$, explicit real QUBO matrix realization, end-to-end Ising equivalence, and a $K = 4, \lambda_c = 3/2$ witness.
- `Papers/arxiv_2202_00452/SvdPreprocessing.lean` — Row-support dominance ($\|l_2(Z)\|_0 \le \|\zeta\|_0$), unscaled and left-singular-vector SVD preprocessing row-support invariance via `PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic` (Section II.C), and a non-degenerate underdetermined witness.
- `Papers/arxiv_2202_00452/MultipleObservations.lean` — Counterexamples for literal Eqs. (15)–(16), repaired group-$\ell_0$ binary identity and penalized QUBO objective, sharp lower bound ($\lambda_c, \lambda_d \ge 1$) and strict minimizer equivalence ($\lambda_c, \lambda_d > 1$), explicit real QUBO matrix realization, end-to-end Ising equivalence, and an $L = 2, K = 4$ witness.
- `Papers/arxiv_2202_00452/DoaAndQuantization.lean` — DOA steering-vector reduction from Eq. (17) to signed DFT Eq. (18), unit-modulus and monotonicity properties, proof of $< 1^\circ$ angular resolution inside $\pm 45^\circ$ for $M = 160$, Section IV.A perturbation identity Eq. (19) (complex `[RCLike 𝕜]` and real with $A^T$), missing-transpose counterexample, quantized noise-shift identity ($n \mapsto n + A r$), and $\Delta^2 / (2 \gamma_0)$ discretization margin bound.

## Result Correspondence

| Source location (`paper.md`) | Main Lean declaration(s) (under `Papers.arxiv_2202_00452`) |
| :--- | :--- |
| Section I, Eq. (1) (`paper.md:28`) | `l0RegObj`, `l1RegObj`, `l1RegObj_real_eq` |
| Section I–II.A, Eqs. (2)–(3) (`paper.md:38–55`) | `quboObj`, `isingObj`, `quboObj_eq_isingObj_add_const`, `isMinOn_quboObj_iff_isMinOn_isingObj`, `isMinOn_quboObj_iff_isMinOn_isingObj_spinOfBit`, `quboIsing_fin3_witness` |
| Section II.A, binary $\ell_1 = \ell_0$ (`paper.md:70`) | `vecL1Norm_eq_vecL0_of_isBinary`, `l1RegObj_eq_l0RegObj_of_isBinary` |
| Section II.B, Eq. (5) & weights (`paper.md:77–80`) | `unsignedWeights`, `signedWeights`, `abs_dotProduct_sub_ge_of_binary_weights`, `unsignedWeights_range_mem`, `signedWeights_range_mem`, `unsignedWeights_grid_card`, `signedWeights_grid_card`, `unsignedWeights_hasUniqueZeroRep`, `signedWeights_hasUniqueZeroRep` |
| Section II.B, Eqs. (6)–(7) (`paper.md:83–96`) | `quantizedL0Obj`, `binaryL0Formula`, `vecL0_mulVec_le_binaryL0Formula`, `vecL0_mulVec_eq_binaryL0Formula`, `vecL0_mulVec_eq_binaryL0Formula_unsigned`, `vecL0_mulVec_eq_binaryL0Formula_signed`, `exists_binaryL0Formula_ne_vecL0` |
| Section II.B, Eqs. (8)–(10) (`paper.md:100–118`) | `rosenbergPenalty_eq_sq_add_cubic_cancel`, `rosenbergPenalty_nonneg`, `rosenbergPenalty_eq_zero_iff`, `rosenbergPenalty_ge_one_of_ne`, `canonicalAuxC_satisfiesSingleConstraints`, `singleConstraints_unique`, `auxC_tail_eq_prod` |
| Section II.B, Eq. (11) & QUBO (`paper.md:120–129`) | `singlePenaltyObj_eq_quantizedL0Obj_of_constraints`, `counterexample_singlePenaltyObj_of_lt_one`, `counterexample_singlePenaltyObj_half`, `quantizedL0Obj_le_singlePenaltyObj`, `quantizedL0Obj_lt_singlePenaltyObj_of_not_constraints`, `isMinOn_singlePenaltyObj_iff`, `singleQuboMatrix`, `singlePenaltyObj_eq_quboObj_add_const`, `isMinOn_quantizedL0Obj_iff_ising`, `singleObservation_witness` |
| Section II.C, Eq. (12) & SVD (`paper.md:138–151`) | `groupLassoObj`, `rowL2L0Norm_le_vecL0_of_support_subset`, `svd_preprocess_preserves_rowSupport`, `svd_leftSingularVectors_preserves_rowSupport`, `svdPreprocess_witness` |
| Section II.C, Eqs. (13)–(16) (`paper.md:148–174`) | `groupL0Obj`, `counterexample_literalGroupL0Formula`, `counterexample_literalGroupPenaltyObj`, `rowL2L0Norm_eq_repairedGroupL0Formula`, `repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints`, `groupL0Obj_le_repairedGroupPenaltyObj`, `groupL0Obj_lt_repairedGroupPenaltyObj_of_not_constraints`, `isMinOn_repairedGroupPenaltyObj_iff`, `groupQuboMatrix`, `repairedGroupPenaltyObj_eq_quboObj_add_const`, `isMinOn_groupL0Obj_iff_ising`, `multipleObservation_witness` |
| Section III.A, Eqs. (17)–(18) & resolution (`paper.md:187–198`) | `doaSteeringEntry`, `nonuniformAzimuth`, `signedDftEntry`, `doaSteeringEntry_eq_signedDftEntry`, `doaSteeringEntry_norm`, `nonuniformAzimuth_strictMono`, `nonuniformAzimuth_resolution_lt_one_deg` |
| Section IV.A, Eq. (19) & margin (`paper.md:259–265`) | `unique_minimizer_iff_lossDelta_pos`, `lossDelta_eq_rclike`, `lossDelta_eq_real`, `counterexample_literalEq19_missing_transpose`, `lossDelta_quantized_noise_shift`, `quantization_discretization_margin` |

## Formalization Notes

During formalization of `arXiv:2202.00452`, we observed three local statement discrepancies in the compiled source text, each paired below with a compiling counterexample and a sharp repaired formulation proved under standard Lean axioms:

1. **Penalty weight threshold in Eq. (11) (`paper.md:120–126`)**: The text states only that $\lambda_c$ is a positive real parameter. However, when $0 < \lambda_c < 1$, setting an auxiliary variable to violate Eq. (9) can reduce $1 - c_{i, K-2}(1 - b_{i, K})$ from $1$ to $0$ at a penalty cost of $\lambda_c < 1$, causing $L_p(B, C) < L(B)$ strictly (`Papers.arxiv_2202_00452.counterexample_singlePenaltyObj_of_lt_one`, with positive-parameter instance `counterexample_singlePenaltyObj_half`). Requiring $\lambda_c \ge 1$ restores the exact lower bound $L(B) \le L_p(B, C)$ (`quantizedL0Obj_le_singlePenaltyObj`), and requiring $\lambda_c > 1$ (satisfied by the paper's experimental choice $\lambda_c = 1.5$) guarantees that every global minimizer of $L_p$ satisfies Eq. (9) and recovers a global minimizer of $L$ (`isMinOn_singlePenaltyObj_iff`).
2. **Sign, indexing, and summation range in multiple-observation Eqs. (15)–(16) (`paper.md:160–172`)**:
   - In Eq. (15), since the inner bit-product constraints give $c_{i, l, K-1} = \prod_{k=1}^K (1 - b_{i, l, k})$ ($1$ when $Z_{i, l} = 0$, and $0$ when $Z_{i, l} \neq 0$), the factor $1 - c_{i, l, K-1}$ is $1$ when $Z_{i, l} \neq 0$; hence the literal expression $\sum_i (1 - \prod_{l=1}^L (1 - c_{i, l, K-1}))$ returns $M$ on $B = 0$ and $0$ on all-ones $B$ (`Papers.arxiv_2202_00452.counterexample_literalGroupL0Formula`). Replacing $1 - c_{i, l, K-1}$ by $c_{i, l, K-1}$ yields the exact identity $\|l_2(B w)\|_0 = \sum_i (1 - \prod_{l=1}^L c_{i, l, K-1})$ (`rowL2L0Norm_eq_repairedGroupL0Formula`).
   - Correspondingly, in Eq. (16), the text declares $D \in \{0, 1\}^{M \times (L - 2)}$ while indexing $d_{i, L-1}$ and summing the $C$-constraints only over $l = 1, \dots, L - 1$ (omitting observation $L$) with $1 - c_{i, l, K-1}$ (`Papers.arxiv_2202_00452.counterexample_literalGroupPenaltyObj`). Using $D \in \{0, 1\}^{M \times (L - 2)}$ with quadratic tail $1 - d_{i, L-2} c_{i, L, K-1}$, $D$-constraints $d_{i, l} = d_{i, l-1} c_{i, l+1, K-1}$ over $l = 1, \dots, L - 2$, $C$-constraints over all $l = 1, \dots, L$, and $\lambda_c, \lambda_d > 1$ (matching the paper's experimental choice $\lambda_c = \lambda_d = 1.5$) restores exact equivalence with $L^{\mathrm{group}}(B)$ (`repairedGroupPenaltyObj_eq_groupL0Obj_of_constraints`, `isMinOn_repairedGroupPenaltyObj_iff`, `repairedGroupPenaltyObj_eq_quboObj_add_const`).
3. **Missing matrix transpose in Eq. (19) (`paper.md:262`)**: For $A \in \mathbb{R}^{N \times M}$, $e \in \mathbb{R}^M$, and $n \in \mathbb{R}^N$, the linear noise cross-term in $\delta = L_0(s) - L_0(z)$ is $-\frac{1}{\gamma_0} e^T A^T n = -\frac{1}{\gamma_0} \langle A e, n \rangle$ (`lossDelta_eq_real`, and $-\frac{1}{\gamma_0} \mathrm{Re}\langle A e, n \rangle$ in the complex case `lossDelta_eq_rclike`). The printed expression $-\frac{1}{\gamma_0} e^T A n$ is not dimensionally conformable when $N \neq M$ and disagrees with $L_0(s) - L_0(z)$ even for square invertible non-symmetric $A$ (`Papers.arxiv_2202_00452.counterexample_literalEq19_missing_transpose`).

Additionally, two standing hypotheses are made explicit in our theorem statements: (i) Eq. (7) holds whenever the weight vector $w$ represents $0$ uniquely on $\{0, 1\}^K$ (`HasUniqueZeroRep w`, proved unconditionally for both weight schemes in Section II.B and shown necessary for general $w$ by `exists_binaryL0Formula_ne_vecL0`), and (ii) SVD preprocessing support preservation (`svd_preprocess_preserves_rowSupport`, `svd_leftSingularVectors_preserves_rowSupport`) assumes the standard sparse-recovery identifiability condition that $A$ is injective on the row support of $Z$.
