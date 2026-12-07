# An Improved Approximation Algorithm for Quantum Max-Cut (`arXiv:2209.02589`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Improved Approximation Algorithm for Quantum Max-Cut*
- **Author(s)**: Robbie King
- **Copyright**: Copyright © 2022 Robbie King (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02589 (`arXiv:2209.02589`); DOI: https://doi.org/10.22331/q-2023-11-09-1180
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, lemmas, algorithms, and main theorems of Robbie King, *An Improved Approximation Algorithm for Quantum Max-Cut* (`arXiv:2209.02589`), in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2209_02589`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, or `native_decide` calls. In particular, both headline theorems—the `0.582`-approximation guarantee for Quantum Max-Cut (QMC, Theorem 1, `main.tex:91-93`, `main.tex:576-578`) and the `1 / √2`-approximation guarantee for the EPR Hamiltonian (Theorem 2, `main.tex:95-97`, `main.tex:470-472`)—are proved unconditionally on arbitrary finite weighted graphs (including graphs with arbitrary triangles and common-neighbor configurations).

Five localized statement discrepancies in intermediate formulas and prose remarks of `main.tex` were identified during formalization, verified by compiling counterexamples/witnesses, and repaired so that every downstream theorem holds unconditionally; see [Formalization Notes](#formalization-notes) below. Minor typographic symbol slips in `main.tex` are resolved directly to match the paper's proofs and surrounding definitions (`main.tex:96` writes `‖H‖` for the EPR Hamiltonian norm `‖G‖` stated at `main.tex:471`; `main.tex:211` writes `y_{ij}` for `x_{ij}` in Part (2) of Corollary `starbound_corollary`, proved and applied with `x_{ij}` at `main.tex:802, 551, 554`; and `main.tex:303, 793` omit the leading `E_{ij}` factor present at `main.tex:314, 763`). The numerical plots in Figures 1–3 (`plt_prod`, `plt_ratio_EPR`, `plt_QMC`) are visual illustrations rather than formal theorems, while the analytic lower bounds and parameter optimality they depict are formalized directly.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2209_02589` | Public umbrella re-exporting all 13 submodules. |
| `Papers.arxiv_2209_02589.Defs` | Weighted graphs, Pauli algebra, singlet/EPR projectors, `SU(2)`/`U(2)` invariance, bipartite `Y`-conjugation (`equivalence`), QMC/EPR Hamiltonians, spectral norm, Bloch sphere, and product-state energy (`Bloch_energy`). |
| `Papers.arxiv_2209_02589.Lasserre` | Pauli basis `\mathcal{P}^{(d)}_n`, Definition `SDP` (`LasserreFeasible`), compactness and attainment of `Lasserre_d(H)` and `Lasserre_d(G)`, edge variables `x_{ij}, y_{ij}`, and relaxation upper bounds. |
| `Papers.arxiv_2209_02589.Starbound` | Bounds `-1 ≤ x_{ij}, y_{ij} ≤ 1`, two-qubit benchmarks, Lemma `starbound_lemma`, Corollary `starbound_corollary` (Parts 1 & 2), and generalized common-neighbor starbound product inequalities. |
| `Papers.arxiv_2209_02589.Circuit` | Commuting two-qubit rotation gates `exp(i θ_{ij} P_i P_j)`, `PauliTriple` conjugation identities, and exact expectation formulas for commuting circuits on arbitrary simple graphs. |
| `Papers.arxiv_2209_02589.CircuitEpr` | EPR rotation circuit (`P = (X - Z) / √2`), exact energy formula (`epr_circuit_energy_exact`), repaired `rotation_lemma_EPR`, and `diamondGraph` counterexamples. |
| `Papers.arxiv_2209_02589.EprAlgorithm` | Deterministic Algorithm `alg_EPR`, repaired per-edge lower bound, Jensen's inequality, Theorem 2 (`1 / √2`-approximation for EPR), and `K_3` non-vacuity witness. |
| `Papers.arxiv_2209_02589.CircuitQmcFrame` | Uniform circle measure `AddCircle (2π)`, canonical Bloch frames, complex overlap `qmcOverlap`, sign rule (`main.tex:318`), and exact fixed-axis QMC circuit edge energy. |
| `Papers.arxiv_2209_02589.CircuitQmc` | Angle-averaged QMC circuit edge energy (`qmc_circuit_expected_energy_exact`), repaired `rotation_lemma_QMC`, universal pointwise lower bound, and `pathGraph3`/`diamondGraph` counterexamples. |
| `Papers.arxiv_2209_02589.ProductStateSchwinger` | Gauss hypergeometric series `₂F₁(1/2, 1/2; 5/2; z)`, correlated bivariate Gaussian moment integrals, and the 2D Schwinger integral evaluation. |
| `Papers.arxiv_2209_02589.ProductStateGaussian` | Unconditional `d = 3` BOV12 Lemma 2.1 unit-vector correlation identity for all `|ρ| ≤ 1`, `₂F₁(1/2, 1/2; 5/2; 1) = 3π/8`, and rational polynomial bounds on `₂F₁`. |
| `Papers.arxiv_2209_02589.ProductState` | Single-edge `1 / 2` product-state barriers for QMC and EPR, Gharibian–Parekh rounding from `Lasserre_2`, Lemma `eq_prod`, and the missing-square counterexample. |
| `Papers.arxiv_2209_02589.QmcAnalysis` | Rotation multiplier `qmcFactor`, combined function `qmcF`, exact algebraic certification of `(582/1000)(1 + x) ≤ qmcF (39/100) x`, `β = 0.34` witness, and existence of optimal `qmcOptimalBeta` (`β*`). |
| `Papers.arxiv_2209_02589.QmcAlgorithm` | Edge angles `qmcAngle`, Lemma `beta_lower_bound` on arbitrary graphs, Algorithm `alg_QMC`, expected energy bounds, Theorem 1 (`0.582`-approximation for QMC), and `K_2`/`K_3` non-vacuity witnesses. |

## Source-to-Lean Theorem Mapping

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2209_02589` |
| :--- | :--- |
| Problem `problem_QMC` (`main.tex:65-68`), Problem `problem_EPR` (`main.tex:74-77`) | `WeightedGraph`, `qmcHamiltonian`, `eprHamiltonian`, `stateEnergy`, `exists_unit_stateEnergy_eq_norm` |
| Eq. `equivalence` (`main.tex:81-85`) | `eprTwoQubit_conj_pauliY`, `bipartite_eprHamiltonian_conj_eq_qmcHamiltonian` |
| Single-edge `1/2` product-state barrier (`main.tex:87, 366`) | `singleEdgeGraph`, `single_edge_qmc_norm`, `single_edge_product_state_energy_le_one`, `single_edge_epr_norm`, `single_edge_epr_product_state_energy_le_one` |
| Theorem 1 (`main.tex:91-93`, `main.tex:576-578`) | `qmc_algorithm_expected_energy_bounds`, `exists_qmc_approximation_state` |
| Theorem 2 (`main.tex:95-97`, `main.tex:470-472`) | `epr_algorithm_energy_bounds`, `exists_epr_approximation_state` |
| Definition `SDP` (`main.tex:161-174`) | `PauliBasis`, `LasserreFeasible`, `lasserreQmcValue`, `lasserreEprValue`, `exists_optimal_lasserreQmc`, `exists_optimal_lasserreEpr` |
| Theorem (`main.tex:176-178`) | `norm_qmcHamiltonian_le_lasserreQmcValue`, `norm_eprHamiltonian_le_lasserreEprValue` |
| Eqs. `x_values`, `y_values` & benchmarks (`main.tex:184-194`) | `xVal`, `yVal`, `xVal_ge_neg_one`, `xVal_le_one`, `xVal_singlet`, `xVal_orth_singlet`, `xVal_ket01` |
| Lemma `starbound_lemma` (`main.tex:199-201`) | `starbound_xVal`, `starbound_yVal` |
| Corollary `starbound_corollary` (`main.tex:205-213`, `main.tex:797-804`) | `starbound_corollary_xVal_part1`, `starbound_corollary_yVal_part1`, `starbound_corollary_xVal_part2`, `starbound_corollary_yVal_part2`, `starbound_commonNeighbor_prod_ge` |
| Lemma `rotation_lemma_EPR` (`main.tex:275-277`, `main.tex:666-698`) | `epr_circuit_energy_exact`, `rotation_lemma_EPR_of_card_common_le_one`, `rotation_lemma_EPR_lower_bound` |
| Eq. `Bloch_energy` (`main.tex:287-288`, `main.tex:345`) | `blochVec`, `ketOfBloch`, `stateEnergy_qmcTerm_productKet` |
| Lemma `rotation_lemma_QMC` (`main.tex:313-315`, `main.tex:701-768`) | `qmc_circuit_expected_energy_exact`, `rotation_lemma_QMC_of_card_common_le_one`, `qmc_circuit_expected_energy_lower_bound` |
| Lemma `eq_prod` (`main.tex:353-362`) & BOV12 Lemma 2.1 (`main.tex:364`) | `integral_correlatedGaussianPi_fin3_unit_inner`, `gpLowerBound`, `gp_rounding_expected_edge_energy_eq`, `gp_rounding_expected_edge_energy_ge` |
| Algorithm `alg_EPR` (`main.tex:395-406`) & EPR edge lemma (`main.tex:422-432`) | `eprAlgState`, `epr_rotated_edge_energy_ge`, `epr_rotated_energy_ge` |
| Algorithm `alg_QMC` (`main.tex:496-518`) & optimal `β*` (`main.tex:503`) | `qmcOptimalBeta`, `exists_optimal_qmcBeta`, `qmcF_beta_39_ge`, `qmcAlgState`, `qmc_algorithm_expected_energy_ge_lasserre` |
| Lemma `beta_lower_bound` (`main.tex:537-563`) | `qmc_rotated_edge_energy_ge` |

## Upstream Libraries Reused

- **`Mathlib`**: finite-dimensional spectral theorem and `l2` operator norm (`Matrix.PosSemidef.l2_opNorm_eq_eigenvalues₀_zero`), `EuclideanSpace`, `SimpleGraph`, `AddCircle.haarAddCircle`, `ascPochhammer`, real binomial series (`Real.hasSum_one_add_rpow`), Gaussian integrals and `Measure.pi`, `Real.pi_gt_d4`/`Real.pi_lt_d4`, and `UpperSemicontinuousOn.exists_isMaxOn`.
- **`TauCeti`**: `TauCeti.Analysis.Matrix.Pauli` (`TauCeti.pauli`, `TauCeti.pauli_apply`) and `TauCeti.Analysis.Matrix.GramFactorization` (`Matrix.posSemidef_iff_eq_conjTranspose_mul_self`).
- **`Cslib`**: `Cslib.Foundations.Quantum.State` (`Cslib.Quantum.ket`, `Cslib.Quantum.bell`, `Cslib.Quantum.pureState`, `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.posSemidef_pureState`, `Cslib.Quantum.isDensityMatrix_pureState`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, `CslibFrontier.Foundations.Probability.Gaussian.Correlated` (`ProbabilityTheory.correlatedGaussian`, `ProbabilityTheory.correlatedGaussianPi`, `ProbabilityTheory.stdGaussian_map_inner_prod_eq_correlatedGaussian`), and `CslibFrontier.Foundations.Probability.Gaussian.Multivariate`.

## Formalization Notes

Five localized statement discrepancies in `main.tex` (`arXiv:2209.02589`) were observed, verified by compiling counterexample theorems under standard Lean axioms, and repaired while keeping both main theorems (Theorem 1 and Theorem 2) unconditionally valid on arbitrary weighted graphs:

1. **Common-neighbor parity terms in Lemma `rotation_lemma_EPR` (`main.tex:276`, Appendix A `main.tex:689-690`)**: The factorized formula `∏_{k ~ i} cos 2θ_{ik} · ∏_{l ~ j} cos 2θ_{lj}` in the `Z_i Z_j` term holds when `i` and `j` share at most one common neighbor (`rotation_lemma_EPR_of_card_common_le_one`), whereas on graphs with `≥ 2` common neighbors, pairs of edges `(i, w)` and `(w, j)` contribute additional `sin(2θ_{iw}) sin(2θ_{wj})` terms with sign depending on parity (`epr_circuit_energy_exact`). On the 4-vertex `diamondGraph` with `θ = π/4`, `epr_rotation_equality_counterexample` shows the literal equality fails, and `epr_rotation_inequality_sign_counterexample` shows that for mixed-sign angles the `≥` inequality fails as well. For the non-negative angles produced by Algorithm `alg_EPR` (`y_{ij} ≥ 0`), the generalized common-neighbor starbound (`starbound_commonNeighbor_prod_ge`) restores the lower bound unconditionally on all graphs (`epr_rotated_edge_energy_ge`).

2. **Non-negative `(1 - E_{ij})` remainder and common-neighbor terms in Lemma `rotation_lemma_QMC` (`main.tex:314`, Appendix A `main.tex:765`)**: The exact expected edge energy (`qmc_circuit_expected_energy_exact`) contains an additional non-negative term `(1/2)(1 - E_{ij}) 𝔼_φ[1 - VV(φ) - cos(φ_i - φ_j + δ_-) QQ(φ)]` as well as common-neighbor parity terms in `VV(φ)` when `|N(i) ∩ N(j)| ≥ 2`. On `pathGraph3` (`E_{01} = 1/2`, zero common neighbors), `qmc_rotation_equality_path_counterexample` shows that the literal equality in `main.tex:314` does not hold, and on `diamondGraph` with `θ = π/4`, `qmc_rotation_inequality_common_neighbors_counterexample` shows that even the `≥` inequality fails for general `≥ 2` common-neighbor configurations. For `|N(i) ∩ N(j)| ≤ 1` the `≥` inequality holds (`rotation_lemma_QMC_of_card_common_le_one`), and for arbitrary graphs the universal pointwise lower bound (`qmc_circuit_expected_energy_lower_bound`) combines with `starbound_commonNeighbor_prod_ge` to prove Lemma `beta_lower_bound` (`qmc_rotated_edge_energy_ge`) and Theorem 1 unconditionally.

3. **Missing square in the fourth argument of `₂F₁` in Lemma `eq_prod` (`main.tex:355`)**: By BOV12 Lemma 2.1 (`integral_correlatedGaussianPi_fin3_unit_inner`), the fourth argument of `₂F₁(1/2, 1/2; 5/2; ·)` is `(-(1 + 2 x_{ij}) / 3)^2` rather than `-(1 + 2 x_{ij}) / 3`. At `x = 1`, the repaired function `gpLowerBound` satisfies `gpLowerBound 1 = 1` (matching `E_{ij} = 1` and ratio `1/2`), whereas the literal unsquared formula `gpLiteralFormula` satisfies `gpLiteralFormula 1 < 9 / 10` and `gpLiteralFormula 1 / 2 < 0.498`, contradicting the `0.498` minimum ratio cited at `main.tex:366` (`eq_prod_missing_square_counterexample`). The repaired identity is proved in `gp_rounding_expected_edge_energy_eq`.

4. **Unconditional middle inequality in the EPR edge-energy lemma (`main.tex:428`)**: The displayed lemma statement at `main.tex:428` writes `⟨g_{ij}⟩ ≥ 1/2 ≥ 1/2 + y_{ij} + (1/2) y_{ij}^2` unconditionally for all edges (carrying over the `y_{ij} < 0` proof step from `main.tex:446`). While the outer inequality `⟨g_{ij}⟩ ≥ 1/2 + y_{ij} + (1/2) y_{ij}^2` holds unconditionally on all graphs (`epr_rotated_edge_energy_ge`), the literal middle inequality `1/2 ≥ 1/2 + y_{ij} + (1/2) y_{ij}^2` fails whenever `y_{ij} > 0`. On the unit-weight single-edge graph with an optimal `Lasserre_2(G)` matrix `M` (where `y_{01} = 1`), `epr_edge_lemma_middle_ineq_counterexample` refutes the literal middle inequality (`1/2 < 2`).

5. **Numerical approximation `β* ≈ 0.340` (`main.tex:571`)**: Evaluating `F(0.34; 1/2) / (3/2)` yields `≈ 0.58004 < 0.582` (`qmc_beta_034_below_0582`). The actual global maximizer `qmcOptimalBeta` (`β* ≈ 0.390`, `exists_optimal_qmcBeta`) achieves worst-case ratio `≥ 0.582`, certified analytically at `β = 0.39` in `qmcF_beta_39_ge` and transferred to `qmcOptimalBeta` in `qmcF_qmcOptimalBeta_ge`.
