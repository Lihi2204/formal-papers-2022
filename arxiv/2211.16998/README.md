# Efficient Classical Algorithms for Simulating Symmetric Quantum Systems (`arXiv:2211.16998`)

Lean 4 (`v4.36.0`) formalization of Eric R. Anschuetz, Andreas Bauer, Bobak T. Kiani, and Seth Lloyd, *Efficient classical algorithms for simulating symmetric quantum systems* (`arXiv:2211.16998v1`, DOI: `10.22331/q-2023-11-28-1189`).

Every formalizable result in `arXiv:2211.16998v1` — Definition 1, Theorems 2–4, Corollaries 5, 6, and 8, the bicommutant dimension identity, the Schur–Weyl commutant bridge, the Young-symmetrizer construction, Appendix B (Lemma 9, Eq. (B1)), Appendix C (Lemma 10, Eq. (C1)), and a sharpened analysis of Remark 7 with compiling lower- and upper-bound witnesses — is formalized in `namespace Papers.arxiv_2211_16998` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient classical algorithms for simulating symmetric quantum systems*
- **Author(s)**: Eric R. Anschuetz, Andreas Bauer, Bobak T. Kiani, Seth Lloyd
- **Copyright**: Copyright © 2022 Eric R. Anschuetz, Andreas Bauer, Bobak T. Kiani, Seth Lloyd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.16998v1 (`arXiv:2211.16998v1`); DOI: https://doi.org/10.22331/q-2023-11-28-1189
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2211_16998` and are re-exported by `Papers/arxiv_2211_16998.lean`:

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2211_16998/Defs.lean` | Definition 1 (`IsInvariantOperator`, `invariantSubalgebra`), Reynolds operator (`reynoldsOperator`, Eq. (2)), ground-state energy & ground states (`groundStateEnergy`, `IsGroundState`), structure constants, left-regular representation matrix (`regularMatrix`), `BlockDiagBasis`, and `SymmetryTransformOperator`. |
| `Papers/arxiv_2211_16998/GeneralAlgorithms.lean` | Left-regular spectrum preservation and Theorem 2 (`theorem1_general_gse`), block-diagonal ground-state extraction and Theorem 3 (`theorem2_general_gs`), bicommutant dimension identity (`finrank_invariantSubalgebra_eq_sum_sq`), and construction of `BlockDiagBasis` from an irreducible decomposition (`exists_blockDiagBasis`). |
| `Papers/arxiv_2211_16998/PauliAlgebra.lean` | Single-qubit and `n`-qubit Pauli operators, qubit permutation representation (`permRep`), completely symmetrized Pauli basis (`symPauliBasis`, dimension `C(n + 3, 3)`), and Appendix B (Lemma 9) structure constants (`pauliStructConst`, `structureConstants_symPauliBasis`, `card_structCountTable_le`). |
| `Papers/arxiv_2211_16998/SymmetryTransform.lean` | Symmetry transform operator isometry (`matrix_isometry`), reduced state density property (`reducedState_isDensityMatrix`), exact Heisenberg-picture trace reduction (`equivariantExpectation_eq_heisenberg_trace`), operator-norm contraction (`opNorm_heisenbergOp_le`), compact STO existence (`exists_compact_sto`), and approximate STO stability (`approx_sto_expectation_error`). |
| `Papers/arxiv_2211_16998/ClassicalShadows.lean` | Unconditional random-Pauli classical shadow channel (`pauliShadowPMF`, `pauliShadowEstimate`), unbiasedness (`expect_pauliShadowEstimate`), variance bound `≤ 4^k ‖M‖²` (`variance_pauliShadowEstimate_le`), median-of-means concentration (`medianOfMeans_fail_le`), and Theorem 4 (`theorem3_sym_dyn`). |
| `Papers/arxiv_2211_16998/DickeStates.lean` | Degrees-of-freedom identities (`dof_eq_choose`, `sum_irrep_dim_sq`), singlet & Dicke states (`singletState`, `dickeState`), ballot paths (`BallotPath`, `SchurIdx`), explicit Clebsch–Gordan qubit Schur vectors (`schurVec`), and orthonormal Schur basis (`schurOrthonormalBasis`). |
| `Papers/arxiv_2211_16998/YoungSymmetrizer.lean` | Canonical two-row column-standard Young symmetrizer (`canonicalRowSubgroup`, `canonicalColSubgroup`, `rowSymmetrizer`, `colAntisymmetrizer`, `unnormYoungSymmetrizer`) and exact proportionality to `canonicalSchurState` (`unnormYoungSymmetrizer_seedState`). |
| `Papers/arxiv_2211_16998/SchurBasis.lean` | `U(2)` intertwining of `cgPlus`/`cgMinus`, Schur–Weyl commutant bridge via `TauCeti.Algebra.Representation.SymmetricPower` (`mem_span_kroneckerPower_of_mem_invariantSubalgebra`), and the explicit `qubitSchurBasis n : BlockDiagBasis (invariantSubalgebra (permRep n))` with `⌊n/2⌋ + 1` irreps of dimension at most `n + 1`. |
| `Papers/arxiv_2211_16998/SchurMatrixElements.lean` | Appendix C (Lemma 10, Eq. (C1)) closed-form Schur-basis matrix element formula (`schurMatrixElement`, `lemma_sn_f_formula`) and formal resolution of Remark 7 (`schurElemTable_constraint_dependent`, `card_schurElemTable_le`, `card_schurElemTable_witness_ge`, `not_isBigO_schurElemTable_pow_four`). |
| `Papers/arxiv_2211_16998/PermutationCorollaries.lean` | Corollaries 5, 6, and 8 (`corollary1_perm_gse`, `isBigO_perm_gse_cost`, `corollary2_perm_gs`, `isBigO_perm_gs_cost`, `corollary3_perm_classification`) and concrete non-degenerate `n = 2` joint-hypothesis witnesses (`witness_corollaries12_n2`, `witness_theorem3_corollary3_n2`). |

## Main Results Inventory

All identifiers below live in `namespace Papers.arxiv_2211_16998`. Numbering follows the compiled LaTeX shared counter of `arXiv:2211.16998v1`.

| Paper reference (`arXiv:2211.16998v1`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (Section 2, Eq. (1)) | `IsInvariantOperator`, `invariantSubalgebra`, `isInvariantOperator_iff_commute` |
| Reynolds operator (Section 2, Eq. (2)) | `reynoldsOperator`, `reynoldsOperator_isInvariant`, `reynoldsOperator_idem`, `reynoldsOperator_isHermitian`, `trace_reynoldsOperator` |
| Structure constants & left-regular matrix (Section 3, Eqs. (3), (5)) | `structureConstants`, `regularMatrix`, `basis_mul_eq_sum_structureConstants` |
| **Theorem 2** (Section 3, `thm:general_gse`) | `leftRegularAlgHom_injective`, `spectrum_complex_regularMatrix_eq`, `groundStateEnergy_eq_regularMatrix`, `theorem1_general_gse` |
| **Theorem 3** (Section 3, `thm:general_gs`) | `BlockDiagBasis`, `BlockDiagBasis.groundStateEnergy_eq_inf_block`, `BlockDiagBasis.isGroundState_embedState_of_min`, `theorem2_general_gs` |
| **Theorem 4** (Section 3, `thm:sym_dyn`, Eq. (16)) | `SymmetryTransformOperator`, `equivariantExpectation_eq_heisenberg_trace`, `SymmetryTransformOperator.opNorm_heisenbergOp_le`, `exists_compact_sto`, `approx_sto_expectation_error`, `variance_pauliShadowEstimate_le`, `medianOfMeans_fail_le`, `theorem3_sym_dyn` |
| Bicommutant dimension identity (Section 3, Eq. (21)) | `GroupIrrepDecomp`, `finrank_invariantSubalgebra_eq_sum_sq`, `exists_blockDiagBasis` |
| Permutation representation & symmetrized Pauli basis (Section 4, Eqs. (22)–(24)) | `permRep`, `symPauliOp`, `symPauliOp_eq_reynolds_sum`, `symPauliBasis`, `card_pauliCount`, `finrank_permInvariantSubalgebra` |
| **Corollary 5** (Section 4) | `corollary1_perm_gse`, `isBigO_perm_gse_cost` |
| **Corollary 6** (Section 4) | `corollary2_perm_gs`, `isBigO_perm_gs_cost` |
| **Remark 7** & Appendix C runtime (Section 4 & Appendix C) | `schurElemTable_constraint_dependent`, `card_schurElemTable_le`, `card_schurElemTable_witness_ge`, `not_isBigO_schurElemTable_pow_four` (see `## Formalization Notes`) |
| **Corollary 8** (Section 4, Eqs. (25)–(26)) | `exists_compact_qubitSchur_sto`, `empiricalLoss`, `empLossMedianOfMeans`, `expect_empLossSample`, `variance_empLossSample_le`, `corollary3_perm_classification` |
| Appendix A: Schur basis & DOF (Appendix A, Eq. (A6)) | `dof_eq_choose`, `sum_irrep_dim_sq`, `schurOrthonormalBasis`, `qubitSchurBasis`, `qubitSchurBasis_numIrreps`, `qubitSchurBasis_maxIrrepDim` |
| Appendix A & C: Young symmetrizer (Eqs. (A7), (C5)) | `canonicalRowSubgroup`, `canonicalColSubgroup`, `unnormYoungSymmetrizer`, `rowSymmetrizer_seedState`, `unnormYoungSymmetrizer_seedState` |
| **Lemma 9** (Appendix B, `lemma:x_struct_consts`, Eqs. (B1)–(B3)) | `StructCountTable`, `pauliStructConst`, `symPauliOp_mul`, `structureConstants_symPauliBasis`, `card_structCountTable_le` |
| **Lemma 10** (Appendix C, `eq:sn_f_formula`, Eqs. (C1)–(C2)) | `SchurElemTable`, `schurMatrixElement`, `singlet_pauli_overlap`, `lemma_sn_f_formula` |
| Non-degenerate joint-hypothesis witnesses | `witness_corollaries12_n2`, `witness_theorem3_corollary3_n2` |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` libraries:

- **`Cslib.Quantum`** (`Cslib.Foundations.Quantum.*`): single-qubit Pauli operators (`pauliX`, `pauliZ`), pure states (`pureState`), and density matrices (`IsDensityMatrix`).
- **`CslibFrontier.Probability.PMF`** (`CslibFrontier.Probability.PMF.*`): finite product distributions (`pi`), expectation factorization (`sum_pi_mul_eval`), and Hoeffding/Chernoff tail bounds (`pi_sum_ge_mean_add_card_mul`) powering the median-of-means proof of Theorem 4 and Corollary 8.
- **`TauCeti.Algebra.Representation.SymmetricPower`** (`span_pow_eq_symmetric`): polarization of symmetric tensors used in `SchurBasis.lean` to show that every permutation-invariant matrix lies in the span of tensor powers `M^{⊗ n}`.
- **`Mathlib`**: `StarSubalgebra`, `Matrix.IsHermitian` spectral theorem, `Matrix.Norms.L2Operator`, `Matrix.kroneckerMap`, `EuclideanSpace`, `Equiv.Perm`, and `Asymptotics.IsBigO`.

## Formalization Notes

### Remark 7 and Appendix C Summation-Domain Exponent (`arXiv:2211.16998v1`)

In the closing paragraph of Appendix C and Remark 7 of `arXiv:2211.16998v1`, the naive numerical evaluation cost of each closed-form matrix element $F^{\bm{i},\lambda}_{q_\lambda, q_\lambda'}$ in Eq. (C1) (`eq:sn_f_formula`) is estimated as $\operatorname{O}(n^4)$ — yielding $\operatorname{O}(n^{10})$ across all $\operatorname{O}(n^6)$ components — by subtracting the 8 linear constraints in Eq. (C2) (`eq:f_formula_constraints`) from the 12 nonnegative integer summation variables $(f_{11}, f_{xx}, f_{yy}, f_{zz}, g_{010}, g_{111}, g_{0x1}, g_{1x0}, g_{0y1}, g_{1y0}, g_{0z0}, g_{1z1})$.

However, the first four constraints (`eq1`–`eq4`) are linearly dependent: summing `eq1 + eq3` and `eq2 + eq4` gives the exact identity
$$(g_{010} + g_{0z0} + g_{0x1} + g_{0y1}) + (g_{111} + g_{1z1} + g_{1x0} + g_{1y0}) = (g_{010} + g_{0z0} + g_{1x0} + g_{1y0}) + (g_{111} + g_{1z1} + g_{0x1} + g_{0y1}),$$
both equal to $n - 2\lambda_1$. Consequently, the 8 constraints have rank 7 rather than 8 and leave **5** independent integer summation variables rather than 4, giving a naive evaluation domain of size $\Theta(n^5)$ per component and $\Theta(n^{11})$ across all $\operatorname{O}(n^6)$ components. This affects only the informal polynomial-exponent remark in Remark 7 and the closing paragraph of Appendix C; the closed-form formula in Lemma 10 (Eq. (C1), `eq:sn_f_formula`) and all main theorems and corollaries (Theorems 2–4 and Corollaries 5, 6, and 8) hold verbatim.

This observation and sharp bound are formalized in `Papers/arxiv_2211_16998/SchurMatrixElements.lean` under standard Lean axioms:

- `Papers.arxiv_2211_16998.schurElemTable_constraint_dependent`: formal identity `(eq1) + (eq3) = (eq2) + (eq4)`.
- `Papers.arxiv_2211_16998.schurElemTableToFive` and `Papers.arxiv_2211_16998.card_schurElemTable_le`: injective encoding into 5 independent coordinates yielding the sharp upper bound $\lvert\mathrm{SchurElemTable}\rvert \le (n + 1)^5$.
- `Papers.arxiv_2211_16998.witnessPauliCount`, `Papers.arxiv_2211_16998.witnessSchurElemTable`, `Papers.arxiv_2211_16998.witnessSchurElemTable_injective`, and `Papers.arxiv_2211_16998.card_schurElemTable_witness_ge`: explicit balanced family on $n = 32m$ qubits with $\bm{i} = (8m, 8m, 8m, 8m)$ and $\lambda_1 = q_\lambda = q_\lambda' = 8m$ attaining at least $(m + 1)^5$ valid 12-tuples.
- `Papers.arxiv_2211_16998.not_isBigO_schurElemTable_pow_four`: formal asymptotic refutation showing that the summation-domain cardinality along this family is not $\operatorname{O}(n^4)$ as $m \to \infty$.
