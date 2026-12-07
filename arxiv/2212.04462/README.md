# Formalization of *How to Sum and Exponentiate Hamiltonians in ZXW Calculus* (`arXiv:2212.04462`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a standalone Lean 4 (`v4.36.0`) formalization of Razin A. Shaikh, Quanlong Wang, and Richie Yeung, *How to Sum and Exponentiate Hamiltonians in ZXW Calculus* (`arXiv:2212.04462`, DOI `10.4204/EPTCS.394.14`). All theorems are proved unconditionally under standard Lean axioms with zero `sorry`s, zero `admit`s, zero `native_decide`s, zero custom axioms, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *How to Sum and Exponentiate Hamiltonians in ZXW Calculus*
- **Author(s)**: Razin A. Shaikh, Quanlong Wang, Richie Yeung
- **Copyright**: Copyright © 2022 Razin A. Shaikh, Quanlong Wang, Richie Yeung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04462 (`arXiv:2212.04462v2`); DOI: https://doi.org/10.4204/EPTCS.394.14
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2212_04462` and are exported via `Papers/arxiv_2212_04462.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | ZXW syntax (`ZXWDiag`), qubit-matrix semantics (`QMatrix`, `ZXWDiag.interp`), Kronecker products, qubit permutations, caps/cups, transpose, and Hadamard bridge to `Cslib.Quantum`. |
| `Notation.lean` | Section 2.2 derived generators (`greenSpider`, `redSpider`, `pinkSpider`, `triangle`, `triangleInv`, `andGate`, Pauli/Clifford gates, computational-basis kets/bras), bridges to `Cslib.Quantum`, and Section 2.4 `W`-spider generalizations (`wSpider`, `wSpiderT`). |
| `Rules.lean` | Soundness of all 18 ZXW rewrite rules `(S1)`–`(Wdc)` (Section 2.3). |
| `AppendixLemmas.lean` | Derived ZXW lemmas of Appendix A.1 (`S1r`, `H2`, `zx2elm`, `traingleinverse`, `trianglerpidotlm`, `hopfnslm`, `pimultiplecplm`, `1iprf`, `2formcphasegen`, `generalpsgte`, `phasedetriangle`, `wfuse1eq`). |
| `Controlled.lean` | Controlled matrices and states (Definitions 3.1–3.2), controlled matrix product (Proposition 3.3), controlled matrix linear combination (Proposition 3.4), and controlled state linear combination (Proposition 3.5). |
| `Realisation.lean` | Controlled elementary row multiplication and addition (Section 4.1), universal controlled-matrix realisation for every `2^m × 2^m` complex matrix, and controlled/uncontrolled normal forms of states (Section 4.2, Propositions 4.2–4.3). |
| `RealisationSwap.lean` | Controlled elementary row switching via CNOT fanout and multi-controlled `X` gates (Section 4.1). |
| `Schrodinger.lean` | Differentiation of normal-form state diagrams (Appendix A.1) and linearity of solutions to the Schrödinger equation (Section 5, Proposition 5.1). |
| `Hamiltonians.lean` | Summing conjugated diagonal matrices (Section 6, Lemma 6.1), summing Pauli Hamiltonians (Theorem 6.2), Example 6.3, anticommuting Pauli lemma (Appendix A.1), and commutativity of Pauli summation (Proposition 6.4). |
| `Exponentiation.lean` | Stone's one-parameter unitary group (`opug`), phase gadgets and commuting Pauli exponentiation (Section 7.1), exact Cayley–Hamilton exponentiation (Section 7.2.1), and convergent Taylor expansion diagrams (Section 7.2.2). |
| `Trotter.lean` | ZXW Trotterization diagrams, quantitative `O(t² / n)` Lie–Trotter operator-norm error bound, convergence as `n → ∞`, and 5-step example `H = 3 ZY + 2 ZZ` (Section 7.2.3). |
| `CircuitExtraction.lean` | Appendix B propositions (`prop:WGreenEqualsCup`, `prop:TriangleGreenHad`) and Example 7.1 (`H = a X + b Z`) closed-form exponential, complex circuit extraction (`a, b ∈ ℂ`), and 5-gate unitary circuit extraction (`a, b ∈ ℝ`). |

## Coverage Map (`main.tex`)

Every compiled definition, remark, lemma, proposition, theorem, and example in `main.tex` is formalized 1-to-1:

| Source Item (`main.tex:line`) | Lean Declaration(s) (`Papers.arxiv_2212_04462.*`) |
| :--- | :--- |
| Sec 2.1 Generators (`691`) & Sec 2.4 / App A Interpretation (`758`, `1188`) | `QMatrix`, `ZXWDiag`, `ZXWDiag.interp` |
| Sec 2.2 Derived notation (`710`) | `ZXWDiag.greenSpider`, `ZXWDiag.redSpider`, `ZXWDiag.pinkSpider`, `ZXWDiag.triangle`, `ZXWDiag.triangleInv`, `ZXWDiag.andGate`, `ZXWDiag.pauliXDiag`, `ZXWDiag.pauliYDiag`, `ZXWDiag.pauliZDiag`, `ZXWDiag.sGate`, `ZXWDiag.vGate`, `ZXWDiag.czDiag`, `ZXWDiag.cnotDiag` |
| Sec 2.3 Rewrite rules `(S1)`–`(Wdc)` (`737`) | `ZXWDiag.rule_S1_zBox_fuse` through `ZXWDiag.rule_Wdc_w1to2_decomp` (`Rules.lean`) |
| Sec 2.4 Remark (`796`, `1274`, `mlegsblackspider0and1eq`) | `ZXWDiag.wSpider`, `ZXWDiag.interp_wSpider_ket0`, `ZXWDiag.interp_wSpider_ket1`, `ZXWDiag.wSpiderT` |
| Sec 3 Def 3.1 Controlled matrix (`815`) | `ZXWDiag.IsControlledMatrix`, `ZXWDiag.isControlledMatrix_iff` |
| Sec 3 Def 3.2 Controlled state (`830`) | `ZXWDiag.IsControlledState`, `ZXWDiag.isControlledState_iff` |
| Sec 3 Prop 3.3 (`ProductControlledMatrix`, `846`) | `ZXWDiag.ctrlMatrixProd`, `ZXWDiag.isControlledMatrix_ctrlMatrixProd` |
| Sec 3 Prop 3.4 (`SumControlledMatrix`, `852`) | `ZXWDiag.ctrlMatrixSum`, `ZXWDiag.isControlledMatrix_ctrlMatrixSum` |
| Sec 3 Prop 3.5 (`SumControlledState`, `867`) | `ZXWDiag.ctrlStateSum`, `ZXWDiag.isControlledState_ctrlStateSum` |
| Sec 4.1 Prop (`892`): controlled elementary matrices & universality | `ZXWDiag.isControlledMatrix_ctrlElemMulDiag`, `ZXWDiag.isControlledMatrix_ctrlElemAddDiag`, `ZXWDiag.isControlledMatrix_ctrlElemSwapDiag`, `ZXWDiag.exists_controlledMatrix` |
| Sec 4.2 Prop (`910`): controlled normal-form state | `ZXWDiag.ctrlNormalFormDiag`, `ZXWDiag.isControlledState_ctrlNormalFormDiag`, `ZXWDiag.interp_normalFormDiag` |
| Sec 4.2 Prop (`2normalformssumpr`, `918`): summing normal-form states | `ZXWDiag.interp_ctrlNormalFormDiag_linear_comb`, `ZXWDiag.interp_normalFormDiag_two_sum` |
| Sec 5 Eq (`Schrodinger`, `943`) & Prop (`thm:schro-linear`, `953`) | `ZXWDiag.SatisfiesSchrodinger`, `ZXWDiag.schrodinger_linear_comb`, `ZXWDiag.schrodinger_linear_comb_diag` |
| Sec 6 Lemma (`lem:summatrix`, `963`) | `ZXWDiag.ctrlSumConjDiag`, `ZXWDiag.isControlledMatrix_ctrlSumConjDiag`, `ZXWDiag.interp_sumConjDiagDiag` |
| Sec 6 Theorem (`lem:paulisum`, `972`) | `ZXWDiag.ctrlPauliSumDiag`, `ZXWDiag.isControlledMatrix_ctrlPauliSumDiag`, `ZXWDiag.interp_pauliHamiltonianDiag` |
| Sec 6 Example (`hamiexample1`, `978`) | `ZXWDiag.example_hamiexample1` |
| Sec 6 Prop (`lem:paulicom`, `998`) | `ZXWDiag.prop_pauliSum_comm`, `ZXWDiag.ctrlPauliSumDiag_perm` |
| Sec 7.1 OPUG & commuting Pauli exponentiation (`sec:HamiltonianCommuting`, `1065`) | `ZXWDiag.opug`, `ZXWDiag.opug_zero`, `ZXWDiag.opug_add`, `ZXWDiag.opug_unitary`, `ZXWDiag.hasDerivAt_opug_apply_zero`, `ZXWDiag.interp_pauliExpDiag`, `ZXWDiag.interp_commutingExpDiag`, `ZXWDiag.example_commuting_ZZZ_2XZX`, `ZXWDiag.example_commuting_table` |
| Sec 7.2.1 Exact exponential diagram (`1098`) | `ZXWDiag.exactExpDiag`, `ZXWDiag.exists_exp_eq_poly`, `ZXWDiag.exists_exactExpDiag_of_ctrl`, `ZXWDiag.exists_exactExpDiag` |
| Sec 7.2.1 Example (`eq:ExtractionHamiltonianExponential`, `1112`) | `ZXWDiag.exists_exp_pauliXZ_closed_form`, `ZXWDiag.interp_extractionHamiltonianDiag`, `ZXWDiag.exists_complex_circuit_extraction`, `ZXWDiag.exists_unitary_circuit_extraction` |
| Sec 7.2.2 Taylor expansion & Example (`1129`, `1140`) | `ZXWDiag.taylorExpDiag`, `ZXWDiag.interp_taylorExpDiag`, `ZXWDiag.tendsto_taylorExpDiag`, `ZXWDiag.example_taylor_Z1Z2_Z1X2` |
| Sec 7.2.3 Trotterization & Example (`1151`, `1158`) | `ZXWDiag.trotterDiag`, `ZXWDiag.interp_trotterDiag`, `ZXWDiag.norm_opug_sub_orderedExpProd_pow_le`, `ZXWDiag.norm_trotterDiag_sub_opug_le`, `ZXWDiag.tendsto_trotterDiag`, `ZXWDiag.example_trotter_3ZY_2ZZ` |
| App A.1 Useful lemmas (`1297`–`1383`) | `ZXWDiag.lemma_S1r_pinkSpider_fuse` through `ZXWDiag.lemma_wfuse1_parallel`, `ZXWDiag.hasDerivAt_interp_normalFormDiag`, `ZXWDiag.lemma_pauli_anticommute_cz` |
| App B Prop (`prop:WGreenEqualsCup`, `1459`) | `ZXWDiag.prop_wGreen_left_eq_id`, `ZXWDiag.prop_wGreen_right_eq_id`, `ZXWDiag.prop_WGreenEqualsCup` |
| App B Prop (`prop:TriangleGreenHad`, `1465`) | `ZXWDiag.prop_triangle_hBox_zBox`, `ZXWDiag.prop_triangle_hadamard_zBox`, `ZXWDiag.prop_hBox_triangleInv_zBox`, `ZXWDiag.prop_hadamard_triangleInv_zBox` |

## Upstream Declarations Reused

- **`Cslib` / `CslibFrontier`**: `Cslib.Quantum.ket`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.pauliZ`, `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ` (exact matrix bridges proved in `Defs.lean` and `Notation.lean`).
- **`TauCeti`**: `TauCeti.norm_exp_le_exp_norm`, `NormedSpace.hasSum_exp_sub_one` (`TauCeti.Analysis.Normed.Algebra.Exponential`, used in `Trotter.lean` and `CircuitExtraction.lean`).
- **`Mathlib`**: `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, `Matrix.aeval_self_charpoly`, `Matrix.charpoly_natDegree_eq_dim`, `Matrix.charpoly_monic`, `Matrix.exp_diagonal`, `Matrix.exp_conjTranspose`, `Matrix.exp_add_of_commute`, `Matrix.exp_nsmul`, `Matrix.exp_units_conj`, `Matrix.Norms.Operator`, `hasDerivAt_exp_smul_const'`, `Submodule.isClosed_of_finiteDimensional`, `HasDerivAt.ofReal_comp`.

## Formalization Notes

No mathematical discrepancies were found in `main.tex` (`arXiv:2212.04462`); every compiled claim is formalized unconditionally under standard Lean axioms. Two representation details are worth noting for readers inspecting the Lean modules alongside `main.tex`:

1. **Staged source scope**: The staged source directory `arXiv:2212.04462` contains `main.tex` without external `.tikz` or `.pdf` figure files; every generator, rewrite rule, controlled-diagram construction, matrix semantics, and worked example is formalized directly from the equations and text of `main.tex` (with commented-out `%` and `\iffalse...\fi` blocks excluded).
2. **Example 7.1 circuit extraction (`CircuitExtraction.lean`)**: For the single-qubit Hamiltonian `H = a X + b Z`, we formalize the exact closed-form exponential `s₀ I + s₁ (a X + b Z)` with unit determinant (`exists_exp_pauliXZ_closed_form`) and provide both a universal complex ZXW gate-sequence extraction for all `a, b ∈ ℂ` (`exists_complex_circuit_extraction`) and a pure-unitary five-gate quantum circuit extraction `S · R_x(φ) · R_z(θ) · R_x(-φ) · S†` for all real Hermitian parameters `a, b ∈ ℝ` (`exists_unitary_circuit_extraction`).
3. **Non-vacuity witnesses**: Explicit joint-satisfiability witnesses are included for controlled matrices and states (`isControlledMatrix_ctrlPauliX`, `isControlledMatrix_ctrlPauliZ`, `isControlledState_id_ket1`, `exists_controlledMatrix_pauliX_witness`), the Schrödinger equation predicate (`satisfiesSchrodinger_pauliZ_witness`), and anticommuting Pauli operators (`pauliAnticommute_X_Z`).
