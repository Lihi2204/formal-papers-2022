# Message Recovery Attack to NTRU Using a Lattice Independent from the Public Key

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Message recovery attack to NTRU using a lattice independent from the public key*
- **Author(s)**: Marios Adamoudis, K. A. Draziotis
- **Copyright**: Copyright © 2022 Marios Adamoudis, K. A. Draziotis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.09620 (`arXiv:2203.09620v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, propositions, remarks, and algorithmic guarantees of Adamoudis and Draziotis (`arXiv:2203.09620`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Experimental SageMath/fpylll benchmark runs in Section 4.1.1 (Examples 1–7) are empirical experiments rather than theorems, though Remark 4.1's mathematical claim that none of those parameter sets satisfies the heuristic inequality (3.3) is formally proved.

All declarations live inside `namespace Papers.arxiv_2203_09620` and are re-exported by `Papers/arxiv_2203_09620.lean`.

## Module Structure & Formalized Results

### 1. `Papers/arxiv_2203_09620/ConvolutionRing.lean` (§1.1.1–1.1.3)

- **Convolution polynomial rings** (`main.tex:80-86`): `ConvRing`, `ConvRingInt` ($R = \mathbb{Z}[x]/\langle x^N - 1\rangle$), and `ConvRingMod` ($R_q = \mathbb{Z}_q[x]/\langle x^N - 1\rangle$), defined canonically via Mathlib's `AdjoinRoot (Polynomial.X ^ N - 1)`.
- **Vector representation & star multiplication** (`main.tex:88-118`): `starMul`, `circMat` ($C(\mathbf{h}) = (\mathrm{Matrix.circulant}\,\mathbf{h})^\top$), `polyOfVec`, `vecEquivConvRing`, `coeffVec`, `reduceMod`, proving `polyOfVec_starMul` and `starMul_eq_vecMul_circMat` ($\mathbf{a} \star \mathbf{h} = [\mathbf{a}] C(\mathbf{h})$).
- **NTRU-HPS cryptosystem** (`main.tex:119-137`): `IsTernary`, `IsTernaryCounts` ($\mathcal{T}(d_1, d_2)$), `centerLiftInt`, `centerLiftVec`, `InPlaintextRange`, `IsNTRUEncryption` (equation (1.2)), and exact decryption correctness `ntru_decrypt_eq`.

### 2. `Papers/arxiv_2203_09620/NTRULattice.lean` (§1.1.4–1.1.6)

- **SVP, CVP, and Babai + LLL** (`main.tex:138-179`): `IsSVPSolution` (recalling `Cslib.Crypto.SVP.IsSolution 1`), `isSVPSolution_iff_forall_norm_le`, `CVP.IsSolution`, `CVP.exists_isSolution_one`, and `CVP.babai_isSolution` (bridging `Cslib.Algorithms.LatticeReduction.babai_dotProduct_le` to prove that Babai's nearest-plane algorithm on an LLL-reduced basis solves $\mathrm{CVP}_{2^{n/2}}$).
- **Circulant $q$-ary NTRU lattice** (`main.tex:180-199, 243-258`): `ntruBlockMatrix`, `ntruMatrix` ($M_{\mathbf{a}}$), `ntruIntLattice`, `ntruLattice` ($\mathcal{L}_{\mathbf{a}}$), `det_ntruMatrix` ($\det M_{\mathbf{a}} = q^N$), `covolume_ntruLattice` ($\mathrm{vol}(\mathcal{L}_{\mathbf{a}}) = q^N$), `append_mem_ntruIntLattice_iff` (equation (1.3)), `privateKey_mem_ntruLattice`, `q_smul_mem_ntruIntLattice`, and `exists_svp_ntruLattice`.
- **Classic CVP embedding** (`main.tex:200-209`): `classic_cvp_mem_ntruLattice`, `classic_cvp_dist_eq`, and `classic_cvp_dist_le_sqrt_ten_mul` ($\|(3\mathbf{r}, \mathbf{e} - \mathbf{m}) - (\mathbf{0}, \mathbf{e})\| \le \sqrt{10N}$).

### 3. `Papers/arxiv_2203_09620/Attack.lean` (§3–§4)

- **Standing assumption & Gaussian heuristic** (`main.tex:260-271`): `LambdaOneAssumption` (equation (3.2), $\lambda_1(\mathcal{L}_{\mathbf{a}}) > q^{1/y}$ via `ZLattice.minimum`), `HeuristicInequality` (equation (3.3), $0.35\sqrt{q} > q^{1/y}$), and `gaussianHeuristic_ntruLattice_eq`.
- **Proposition 3.1** (`main.tex:275-326`): `prop1` and `prop1_exists_unique` (under $\lambda_1(\mathcal{L}_{\mathbf{a}}) > q^{1/y}$ and $\|\mathbf{V} - \mathbf{E}\| < \frac{1}{2} q^{1/y}$, the unique exact CVP solution on $(\mathcal{L}_{\mathbf{a}}, \mathbf{E} + (\mathbf{0}_N, \mathbf{b}))$ is $\mathbf{u} = (\mathbf{m}, \mathbf{b} + \mathbf{c})$, recovering $\mathbf{V} = (\mathbf{m}, \mathbf{c})$).
- **Remark 3.1** (`main.tex:327-329`): `remark_cvp_generalized` and `classic_cvp_recovery`.
- **Section 4 attack & Algorithm 1** (`main.tex:334-375`): `attack_reduction_eq` (equation (4.1)), `ntru_message_recovery`, `ntruBabaiOutput`, `ntruBabaiAttack`, `ntruBabaiOutput_cvp_approx`, and `ntruBabaiAttack_recovers_message`.
- **Remarks 4.1 & 4.3** (`main.tex:414-425`): `remark4_1_examples_not_heuristicInequality`, `remark_dist_sq_bound`, `remark_y_bound_iff`, and `remark_message_recovery_of_y_lt`.

### 4. `Papers/arxiv_2203_09620/AppendixA.lean` (Appendices A & B, Non-Vacuity Witnesses)

- **Appendix A** (`main.tex:489-575`): `appendixAVec`, `appendixAVec_example` verifying $\mathbf{a}(11, 2^5, 1) = (-5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 353)$, `sum_sq_appendixAVec` ($\sum a_j^2 = (N^2 - 1)N/12 + a_{N-1}^2$), `ntruTopSublattice`, `norm_gt_of_not_mem_ntruTopSublattice`, and **Proposition A.1** (`oldTheorem1`).
- **Appendix B analysis** (`main.tex:577-580`): `not_heuristicInequality_of_le_two` and `not_heuristicInequality_appendixB`.
- **Non-vacuity witnesses**: `appendixA_nonvacuity`, `lambdaOneAssumption_witness`, and `ntru_attack_nonvacuity` jointly inhabit all main hypotheses (including NTRU-HPS key invertibility, encryption/decryption, Assumption (3.2), Heuristic Inequality (3.3), Proposition 3.1, the Section 4 attack, Remark 4.3, and Proposition A.1) unconditionally at $(N, p, q, y) = (3, 3, 256, 4)$ with nonzero ternary polynomials and $\mathbf{E} \neq \mathbf{V}$.

## Upstream Libraries Reused

- `Mathlib.RingTheory.AdjoinRoot`, `Mathlib.LinearAlgebra.Matrix.Circulant`, `Mathlib.Algebra.Module.ZLattice.Covolume`, `Mathlib.Analysis.SpecialFunctions.Log.Base`
- `CslibFrontier.Foundations.Analysis.Lattice.Minimum` (`ZLattice.minimum`, `ZLattice.exists_norm_eq_minimum`)
- `CslibFrontier.Crypto.Computational.Lattice.ShortestVector` (`Cslib.Crypto.SVP.IsSolution`, `Cslib.Crypto.SVP.exists_isSolution_one`)
- `CslibFrontier.Algorithms.LatticeReduction.Babai` (`Cslib.Algorithms.LatticeReduction.babai`, `babai_mem_span`, `babai_dotProduct_le`, `intToEuclidean`, `rows`, `realRows`)

## Formalization Notes

- **Appendix B heuristic inequality examples (`main.tex:579`, `arXiv:2203.09620`)**: Appendix B states that for the four parameter tuples $(N, q, y) = (21, 2^5, 1.5), (23, 2^5, 2), (25, 2^9, 2), (27, 2^9, 2)$, both Assumption (3.2) and the scaled heuristic inequality (3.3) ($0.35\sqrt{q} > q^{1/y}$, `main.tex:270`) are satisfied. As proved in `Papers.arxiv_2203_09620.not_heuristicInequality_of_le_two` and `Papers.arxiv_2203_09620.not_heuristicInequality_appendixB`, for every integer $q \ge 1$ and real $0 < y \le 2$ we have $0.35\sqrt{q} \le \sqrt{q} \le q^{1/y}$, so equation (3.3) cannot hold when $y \le 2$ (whereas larger $y > 2$, such as $(N, q, y) = (3, 256, 4)$ witnessed in `Papers.arxiv_2203_09620.lambdaOneAssumption_witness`, satisfy both (3.2) and (3.3)). Note that this discrepancy affects only the illustrative parameter list in Appendix B and does not affect any proposition or attack theorem in Sections 3, 4, or Appendix A.
- **Star-multiplication index notation (`main.tex:98`)**: The display equation at `main.tex:98` writes $c_k = \sum_{i+j \equiv k \pmod N} a_i b_{k-j}$; as confirmed by polynomial multiplication in $\mathbb{Z}[x]/\langle x^N - 1\rangle$ and the circulant product $[\mathbf{a}] C(\mathbf{h})$ (`main.tex:117`), the intended cyclic convolution formula is $c_k = \sum_{i+j \equiv k \pmod N} a_i b_j = \sum_{i=0}^{N-1} a_i b_{(k-i) \bmod N}$ (`starMul`).
- **Lattice characterization modulus (`main.tex:197`)**: Line 197 writes $\mathbf{u} C(\mathbf{h}) = \mathbf{v}$ omitting the $\pmod q$ shown explicitly in equation (1.3) (`main.tex:193`); our `append_mem_ntruIntLattice_iff` formalizes the exact modular characterization of equation (1.3).
