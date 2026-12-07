# Quantum Weight Enumerators and Tensor Networks (`arXiv:2211.02756`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor
networks* (`arXiv:2211.02756`, DOI: `10.1109/tit.2023.3340503`, source:
`enumerators_journal.tex`),
completed inside `namespace Papers.arxiv_2211_02756` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Source & Attribution

- **Title**: *Quantum Weight Enumerators and Tensor Networks*
- **Author(s)**: ChunJun Cao, Brad Lackey
- **Copyright**: Copyright © 2022 ChunJun Cao, Brad Lackey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02756 (`arXiv:2211.02756v2`); DOI: https://doi.org/10.1109/tit.2023.3340503
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers **100%** of the compiled mathematical definitions, lemmas, propositions,
theorems, corollaries, and concrete code examples across Sections 2–7 of
`enumerators_journal.tex`, built on two reusable `PaperLib` modules for unitary error bases and
generalized Weyl/qubit Pauli operators:

- `PaperLib/InformationTheory/QuantumCode/ErrorBasis.lean`:
  `QuantumInformation.IsUnitaryBasis`, `QuantumInformation.IsErrorBasis`, tensor-product and
  reindexing constructors, and concrete qubit Pauli basis witnesses.
- `PaperLib/InformationTheory/QuantumCode/GeneralizedPauli.lean`:
  `QuantumInformation.weylXPow`, `QuantumInformation.weylZPow`, `QuantumInformation.weylPauliMat`,
  `QuantumInformation.qubitPauliMat`, commutation/trace/conjugation lemmas, and `q = 2, 3`
  witnesses.

Every paper-specific definition and result lives in `Papers/arxiv-2211.02756/` and is re-exported
by [`Papers/arxiv-2211.02756.lean`](Papers/arxiv_2211_02756/). Note on Figure 3 (`3by150_surfaceCode_doubleEnum.png`,
`enumerators_journal.tex:1024-1028`): the numerical plot of $\log C[d_x,d_z]$ for a `3 × 150`
surface code (`748` qubits) is an illustrative numerical output; the underlying `[[5, 1, 2]]` seed
lego (`stabilizer512`) and the `748`-qubit stabilizer cardinality bound `2^747`
(`natCard_surface_strip_748`) are formally proved in `ConcreteCodes.lean`.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers/arxiv-2211.02756.lean` | Public umbrella re-export of all 27 paper modules |
| `Defs.lean` | Hamming support/weight, scalar/complete/double/vector/reduced/tensor enumerators, `conjCoeff`, `unitaryRep`, `wignerTransform` |
| `ScalarEnumerators.lean` | Complete/double/scalar specializations, reality of `A`/`B`, tensor-product multiplicativity (Lemma 3.2) |
| `ScalarInvariance.lean` | Local-unitary support preservation, bilinear orthogonality (Lemma 3.1), `A`/`B` LU invariance (Theorem 3.1) |
| `RankOneEnumerators.lean` | Rank-one projectors `ketBra`, `A = B` for pure states (Lemma 3.3), `|0⟩` and Bell `|β⟩` enumerators |
| `MacWilliamsInvariants.lean` | Order-2 MacWilliams group invariant subalgebra `ℝ[w+(q-1)z, w²+(q-2)wz+(q²-q+1)z²]` |
| `DihedralInvariants.lean` | Order-12 dihedral `D_6` action and invariant ring for even binary encoding tensors |
| `WeightFunctions.lean` | Generalized weight functions (Def. 6.1) and master quantum MacWilliams identity (Theorem 6.1) |
| `MacWilliams.lean` | Quantum MacWilliams identities for scalar, complete, double, refined double, vector, reduced vector, and tensor enumerators (Cors. 6.1–6.6, Thms. 4.3, 5.2, Cor. 4.2) |
| `UnitaryRep.lean` | Adjoint representation `Λ(U)` group laws, orthogonality, and Kronecker factorization (Def. 5.2) |
| `VectorTensorTraces.lean` | Empty/singleton bridges and weighted traces `vectorWeightedTrace` (Lemma 4.1) and `tensorWeightedTrace` (Prop. 5.1) |
| `TensorHomomorphisms.lean` | Tensor-product multiplicativity for vector (Prop. 4.1) and tensor (Prop. 5.3) enumerators |
| `LocalUnitaryCovariance.lean` | LU covariance for `A`/`B` vector and tensor enumerators, weighted-trace equivariance (Prop. 5.2), discrete Wigner commutation (Thm. 4.1, Lem. 4.3, Thm. 4.4, Thm. 5.1, Cor. 5.1) |
| `BellContractions.lean` | Maximally entangled Bell ket/projector `|β⟩⟨β|`, two-leg splicing `twoLegsInsert`, and contraction `wedgeOp` |
| `ConjugationClosedBasis.lean` | Commutation of `E ⊗ E*`, `|β⟩⟨β| = q⁻² ∑ E ⊗ E*` (Lemma 7.1), phased conjugation-closed bases |
| `EnumeratorTrace.lean` | Algebraic enumerator traces `enumTrace`/`enumTracePure` and Wigner intertwining |
| `TensorNetworks.lean` | Enumerator-trace contraction theorem (Theorem 7.1) in rescaled, phased, and phase-free forms |
| `StabilizerCodes.lean` | Bridge to `PauliStabilizer`, stabilizer/normalizer counts (Example 3.1), symplectic generator API |
| `StabilizerEncoding.lean` | Choi encoding tensor `|T_C⟩` (Def. 3.1), `[[n,1]]` recurrence (Theorem 3.2), invariant-ring membership |
| `StabilizerDiagonality.lean` | Off-diagonal characterizations (Lemma 4.2, Prop. 5.4) and reduced enumerators (Def. 4.2) |
| `StabilizerDichotomy.lean` | Diagonal vs. separable factor dichotomy for stabilizer vector enumerators (Theorem 4.2) |
| `StabilizerCleaning.lean` | Example 4.1, Bravyi–Terhal Cleaning Lemma, strong cleaning cardinality bound, 1-qubit Corollary 4.1 |
| `MultiQubitEncodingDefs.lean` | Multi-qubit `[[n,k]]` Choi encoding stabilizer `encodingStabilizerK` and coset membership |
| `MultiQubitEncoding.lean` | Multi-qubit `encodingStabilizerK` properties, logical cosets, and `k`-qubit Corollary 4.1 |
| `MultiQubitTensorEnum.lean` | Multi-qubit Proposition 5.5 and unconditional `k = 2` Bacon–Shor `[[4,2,2]]` witness |
| `ConcreteCodes.lean` | Concrete `[[5,1,3]]`/`[[6,0,4]]`, `[[4,2,2]]`/`[[6,0,3]]`, `⟨YYIII,YIYII,YIIYI,YIIIY⟩`, `[[4,1,2]]` Y-gauge (Ex. 7.1), `[[5,1,2]]` & `748`-qubit (Ex. 7.2) |
| `Errata.lean` | Concrete counterexamples for Sections 4–7 non-stabilizer discrepancies |
| `StabilizerErrata.lean` | Concrete witnesses (`sCNOT211`, `negZ422`, `s311YYI`) and counterexamples E1–E8 for stabilizer claims |

## Source-to-Lean Correspondence

| Compiled Source Item | Location (`enumerators_journal.tex`) | Lean Formalization (`Papers.arxiv_2211_02756` / `QuantumInformation`) |
| --- | --- | --- |
| Def. 2.1 (Error basis) | L86–92 | `QuantumInformation.IsUnitaryBasis`, `QuantumInformation.IsErrorBasis` |
| Def. 2.2 (Scalar enumerators $A,B,C,D,E,F$) | L115–148 | `scalarEnumA/B`, `homScalarEnumA/B`, `doubleEnumC/D`, `homDoubleEnumC/D`, `completeEnumE/F` |
| Lemma 3.1 (`lemma:bilinear-sum`) | L161–185 | `inv_card_mul_sum_conjTranspose_mul_trace_localUnitary` |
| Theorem 3.1 (`thm:scalar-unitary-invariance`) & $B$ invariance | L187–207 | `scalarEnumA_localUnitary_conj`, `homScalarEnumA_localUnitary_conj`, `scalarEnumB_localUnitary_conj`, `homScalarEnumB_localUnitary_conj` |
| Lemma 3.2 (`lemma:scalar-homomorphism`) | L210–226 | `scalarEnumA/B_prodToSumMatrix`, `doubleEnumC/D_prodToSumMatrix`, `completeEnumE/F_prodToSumMatrix` |
| Example 3.1 (Stabilizer codes) | L228–248 | `scalarEnumA/B_stabilizerProjFin2`, `stabilizerMinDist_eq_sInf_weight_ne` |
| Lemma 3.3 (Rank-one `A = B`) | L252–260 | `scalarEnumA_ketBra_eq_scalarEnumB`, `homScalarEnumA_ketBra_eq_homScalarEnumB` |
| Def. 3.1 (Encoding tensor) | L262–266 | `choiEncodingState`, `choiEncodingStateOption`, `encodingStabilizer`, `encodingStabilizerK` |
| Theorem 3.2 (`thm:scalar-enumerator-encoded`) | L268–284 | `scalarWeightA_encodingStabilizer_succ`, `scalarWeightA_ketBra_encodingStabilizer_succ`, `stabilizerMinDist_eq_sInf_encoding` |
| `[[5,1,3]]`/`[[6,0,4]]` & `[[4,2,2]]`/`[[6,0,3]]` examples | L286–298 | `scalarEnumA/B_stabilizer513`, `scalarEnumA_encodingStabilizer513`, `scalarEnumA/B_stabilizer422`, `scalarEnumA_stabilizer603` |
| Order-2 MacWilliams & $D_6$ invariant rings | L300–318 | `macWilliamsInvariantSubalgebra_eq_adjoin`, `homScalarEnumA_ketBra_mem_adjoin`, `d6InvariantSubalgebra_eq_adjoin`, `homScalarEnumA_evenStabilizer_mem_adjoin`, `homScalarEnumA_encodingStabilizerEven5` |
| Def. 4.1 (Vector enumerators) | L337–344 | `vectorEnumA/B`, `homVectorEnumA/B` |
| Lemma 4.1 (`lemma:vector-to-scalar`) | L348–352 | `vectorWeightedTrace_vectorEnumA`, `vectorWeightedTrace_vectorEnumB` |
| Theorem 4.1 (`theorem:vector-LU-covariant`) | L358–360 | `vectorEnumA_localUnitary_conj`, `homVectorEnumA_localUnitary_conj` |
| Proposition 4.1 (`prop:vector-functoral`) | L364–376 | `vectorEnumA_inl/inr`, `vectorEnumB_inl/inr` |
| Example 4.1 (Logical-leg vector enumerator) | L381–404 | `coeff_vectorEnumA_encodingStabilizer_diag`, `scalarEnumA_eq_four_mul_vectorEnumA_encodingStabilizer`, `scalarEnumB_eq_two_mul_sum_vectorEnumA_encodingStabilizer`, `sum_vectorEnumA_ketBra_encodingStabilizer` |
| Lemma 4.2 (`lemma:diagonal-terms`) | L406–422 | `vectorEnumA_stabilizerProjFin2_ne_zero_iff`, `single_site_prod_mem_iff`, `vectorEnumB_stabilizerProjFin2_ne_zero_iff_vectorEnumA` |
| Theorem 4.2 (`theorem:vector-diagonal`) | L424–437 | `vectorEnum_stabilizerProjFin2_dichotomy` |
| Cleaning Lemma & Corollary 4.1 | L439–446 | `cleaning_lemma`, `cleaning_of_card_lt_stabilizerMinDist`, `card_le_half_sub_of_strong_cleaning`, `vectorEnum_encodingStabilizer_diagonal`, `vectorEnum_encodingStabilizerK_diagonal` |
| Def. 4.2 (Reduced vector enumerators) | L448–453 | `reducedVectorEnumA/B`, `homReducedVectorEnumA/B` |
| Theorem 4.3 & Corollary 4.2 (Vector MacWilliams) | L459–479 | `homVectorEnumB_eq_wignerTransform`, `homReducedVectorEnumB_eq_reducedWignerTransform` |
| Lemma 4.3 & Theorem 4.4 (`B`-vector covariance) | L483–512 | `wignerTransform_comp_unitaryRep`, `vectorEnumB_localUnitary_conj`, `homVectorEnumB_localUnitary_conj` |
| Def. 5.1 & Prop. 5.1 (Tensor enumerators & trace) | L530–548 | `tensorEnumA/B`, `homTensorEnumA/B`, `tensorWeightedTrace_tensorEnumA/B` |
| Def. 5.2 (`definition:unitary-representation`) | L552–558 | `unitaryRep`, `tensorUnitaryRep`, `unitaryRep_mul`, `tensorUnitaryRep_mul` |
| Theorem 5.1 & Prop. 5.2 (`A`-tensor covariance) | L565–618 | `tensorEnumA_localUnitary_conj`, `tensorUnitaryRep_comp_tensorWeightedTrace` |
| Proposition 5.3 (`proposition:tensor-homomorphism`) | L623–643 | `tensorEnumA_disjSum`, `tensorEnumB_disjSum` |
| Proposition 5.4 (Tensor off-diagonal terms) | L647–653 | `tensorEnumA_stabilizerProjFin2_ne_zero_iff`, `tensorEnumB_stabilizerProjFin2_ne_zero_iff` |
| Proposition 5.5 (Multi-qubit logical-leg enumerator) | L657–663 | `scalarEnumA_eq_four_pow_mul_tensorEnumA_encodingStabilizerK`, `scalarEnumB_eq_two_pow_mul_sum_tensorEnumA_encodingStabilizerK`, `tensorEnumA_ketBra_encodingStabilizerK_zero_zero`, `sum_tensorEnumA_ketBra_encodingStabilizerK` |
| Theorem 5.2 & Cor. 5.1 (Tensor MacWilliams & `B` cov.) | L667–689 | `homTensorEnumB_eq_tensorWignerTransform`, `tensorEnumB_localUnitary_conj` |
| Def. 6.1 & Theorem 6.1 (`equation:condition`) | L695–772 | `WeightFunction`, `IsScalarWeightFunction`, `genEnumB_eq_genEnumA`, `genEnumB_eq_aeval_genEnumA` |
| Corollaries 6.1–6.6 (All MacWilliams identities) | L776–883 | `completeEnumF_eq_aeval_completeEnumE`, `homScalarEnumB_eq_aeval_homScalarEnumA`, `refinedDoubleEnumB_weylPauliMat`, `homDoubleEnumD_weylPauliMat`, `completeEnumF_weylPauliMat`, `corollary_tensor_macwilliams` |
| Lemma 7.1 (Bell projector expansion) | L913–927 | `bellProj_eq_inv_card_sq_smul_sum`, `bellProj_eq_inv_card_sq_smul_sum_bar` |
| Theorem 7.1 (`theorem:enumerator-trace`) | L936–994 | `enumTrace_homTensorEnumA`, `enumTrace_homTensorEnumB`, `inv_card_pow_four_smul_enumTrace_homTensorEnumA`, `enumTracePure_homTensorEnumA_weylPauliMat` |
| Examples 7.1–7.2 (Holographic & surface codes) | L1004–1022 | `tensorEnumA_stabilizer412Y_diag`, `tensorEnumA_stabilizer604_diag`, `stabilizerMinDist_stabilizer512`, `natCard_surface_strip_748` |

## Formalization Notes

Several statements in `enumerators_journal.tex` (`arXiv:2211.02756`)
contain minor normalization, sign, or side-condition discrepancies that admit concrete
counterexamples on canonical carriers while admitting sharp, repaired formulations that preserve
all downstream results in full:

1. **Example 3.1 (`enumerators_journal.tex:247`)**: The text writes that code distance is the
   smallest `d` with `A_d ≠ B_d`, omitting the `4⁻ᵏ` and `2⁻ᵏ` normalizations from lines 236 and
   246. Counterexample on `stabilizer513` at `d = 0` (`4 ≠ 2`):
   `Papers.arxiv_2211_02756.not_stabilizerMinDist_eq_sInf_unnormalized`. Sharp repaired form:
   `Papers.arxiv_2211_02756.stabilizerMinDist_eq_sInf_weight_ne`.
2. **Theorem 3.2 (`enumerators_journal.tex:270`), Example 4.1 (`enumerators_journal.tex:389-403`), and Proposition 5.5 (`enumerators_journal.tex:660-661`)**:
   The unnormalized Choi state outer product `|T_C⟩⟨T_C|` has trace `2^k`, whereas the stabilizer
   projector `Π_T` has trace `1` (`|T_C⟩⟨T_C| = 2^k · Π_T`), producing a `4^k` vs. `2^k` relative
   scaling in `A` and `B` weights. Explicit counterexamples on `sCNOT211` / `cnotUnitary`:
   `Papers.arxiv_2211_02756.not_scalarWeightA_ketBra_encodingStabilizer_unscaled`,
   `Papers.arxiv_2211_02756.not_ketBra_choiEncodingState_eq_stabilizerProjFin2`,
   `Papers.arxiv_2211_02756.not_tr_choiEncodingState_eq_pm_one`,
   `Papers.arxiv_2211_02756.not_sum_vectorEnumA_ketBra_eq_scalarEnumB`, and
   `Papers.arxiv_2211_02756.not_prop58_ketBra_scaling`. Both the exact `Π_T` identities and the
   exact `|T_C⟩⟨T_C|` rescaled identities are proved in `StabilizerEncoding.lean`,
   `StabilizerCleaning.lean`, and `MultiQubitTensorEnum.lean`.
3. **Lemma 4.2 (`enumerators_journal.tex:409`) and Proposition 5.4 (`enumerators_journal.tex:650-651`)**:
   Stating `A^{(j)}(P, P') ≠ 0 ↔ P P' ∈ S` for `P ≠ P'` misses single-leg commutativity
   (`P = I ∨ P' = I`, since `A^{(j)}(P, P')` is nonzero only if `P ⊗_j Q ∈ ±S` and `P' ⊗_j Q ∈ ±S`
   with the same `Q`, forcing `P` and `P'` to commute), and for multi-leg `J` misses that `(e, e')`
   must extend by a common off-`J` Pauli `f` to `±S`. Counterexamples on `⟨X⟩` and `s311YYI`:
   `Papers.arxiv_2211_02756.not_lemma45_offdiag_iff_prod_mem` and
   `Papers.arxiv_2211_02756.not_prop57_offdiag_iff_prod_mem`. Sharp characterizations are proved
   in `StabilizerDiagonality.lean`.
4. **Theorem 4.2 (`enumerators_journal.tex:429-430`)**: When a single-qubit stabilizer `-P ⊗_j I`
   carries a `-1` sign, the off-diagonal coefficients of `e_{I,P} + e_{P,I}` carry a `-1` sign.
   Counterexample on `negZ422`: `Papers.arxiv_2211_02756.not_theorem46_unsigned_offdiag`. Sharp
   signed dichotomy (valid without the unused `d ≥ 2` hypothesis) is proved in
   `Papers.arxiv_2211_02756.vectorEnum_stabilizerProjFin2_dichotomy`.
5. **Lemma 4.3 (`enumerators_journal.tex:484, 494`), Theorem 4.4 (`enumerators_journal.tex:501`), and Corollary 5.1 (`enumerators_journal.tex:677`)**:
   Expanding `Tr[(U† F† U) E (U† F' U) (E')†]` yields `c*_{GF} c_{G'F'}` rather than
   `c_{FG} c*_{F'G'}`, so `Ψ ∘ Λ(U) = Λ(U) ∘ Ψ` and `B`-enumerators transform covariantly under
   `Λ(U_j)` / `Λ(U_J)` rather than `Λ(U_j†)` / `Λ(U_J†)`. Counterexamples using a non-Hermitian
   real rotation `rotMat`: `Papers.arxiv_2211_02756.not_wignerTransform_comp_unitaryRep_eq_adjoint`,
   `Papers.arxiv_2211_02756.not_vectorEnumB_contravariant`, and
   `Papers.arxiv_2211_02756.not_tensorEnumB_contravariant`. Repaired forms are proved in
   `LocalUnitaryCovariance.lean`.
6. **Corollaries 4.2 (`enumerators_journal.tex:476`), 6.3 (`enumerators_journal.tex:818`), 6.4 (`enumerators_journal.tex:839`), and 6.5 (`enumerators_journal.tex:857`)**:
   In Corollary 4.2, the leg range prints `q` instead of `n`. In Corollaries 6.3 and 6.5, under the
   paper's own convention `EF = ω(E,F)FE` and `XZ = ζ^{-1} ZX`, `ω(X^a Z^b, X^c Z^d) = ζ^{bc - ad}`
   rather than `ζ^{ad - bc}`; in Corollary 6.4, the third argument omits `z` in `w + (q - 1)z`.
   Counterexamples: `Papers.arxiv_2211_02756.not_refinedDoubleEnumB_printed_signs`,
   `Papers.arxiv_2211_02756.not_homDoubleEnumD_printed_omitted_z`, and
   `Papers.arxiv_2211_02756.not_completeEnumF_printed_signs`. Repaired identities are proved in
   `MacWilliams.lean`.
7. **Theorem 7.1 (`enumerators_journal.tex:925, 933, 938, 979`) and Example 7.1 (`enumerators_journal.tex:1007-1008`)**:
   Under the normalized Bell projector `|β⟩⟨β|`, `∑_E E ⊗ E* = q² |β⟩⟨β|` introduces a `q⁴` factor
   in the enumerator trace, and entrywise conjugation `E*` carries a `-1` phase on Hermitian
   `Y = qubitPauliMat (1, 1)` (`Y* = -Y`). Counterexamples:
   `Papers.arxiv_2211_02756.not_enumTracePure_pauliFinTwoOp_unscaled`,
   `Papers.arxiv_2211_02756.not_enumTracePure_qubitPauliMat_unscaled`,
   `Papers.arxiv_2211_02756.qubitPauliMat_one_one_map_star_ne`, and
   `Papers.arxiv_2211_02756.not_enumTracePure_qubitPauliMat_phaseFree`. For Example 7.1, the
   8-term formula for `𝐀^{(3,4)}_{[[4,1,2]]}` requires the `¼` normalization:
   `Papers.arxiv_2211_02756.not_tensorEnumA_stabilizer412Y_unscaled` and
   `Papers.arxiv_2211_02756.tensorEnumA_stabilizer412Y_diag`.
