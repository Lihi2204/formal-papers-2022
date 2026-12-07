# An Algorithm for Computing the Covering Radius of a Linear Code Based on Vilenkin-Chrestenson Transform

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *An Algorithm for Computing the Covering Radius of a Linear Code Based on Vilenkin-Chrestenson Transform* (`arXiv:2202.12111v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An Algorithm for Computing the Covering Radius of a Linear Code Based on Vilenkin-Chrestenson Transform*
- **Author(s)**: Paskal Piperkov, Iliya Bouyukliev, Stefka Bouyuklieva
- **Copyright**: Copyright © 2022 Paskal Piperkov, Iliya Bouyukliev, Stefka Bouyuklieva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.12111 (`arXiv:2202.12111v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Conventions

All formalizable definitions, lemmas, theorems, corollaries, remarks, and worked examples from the compiled paper (`main.tex`, `arXiv:2202.12111v1`, Sections 2–5 up to `\end{document}`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or omitted theorems.

The formalization tracks the following explicit conventions and natural generalizations:

1. **Coset-leader weight distribution (Section 4.1 Remark 2 and Example 2)**: Following the standard coding-theory convention (Huffman and Pless), counting coset leaders of weight $j$ counts the cosets $u \in \mathbb{F}_q^n / C$ of coset weight $j$ (selecting one minimal-weight coset leader per coset, so the counts over $0 \le j \le \rho(C)$ sum to $q^{n-k}$). This is formalized via `TauCeti.LinearCode.cosetWeight` on `(ι → ZMod q) ⧸ C` in `card_cosetWeight_eq_zero`, `card_cosetWeight_eq_one`, `card_cosetWeight_eq_of_two_le`, and `example2Code_cosetWeight_counts`.
2. **Parity-check matrix row rank**: The paper assumes an $(n - k) \times n$ parity-check matrix $H$ of a $[n, k]_q$ code (which has linearly independent rows and surjective syndrome map). The theorems are stated both with the dimension-matching hypothesis `s = Fintype.card ι - Module.finrank F C` and directly with `LinearIndependent F H.row`.
3. **Field enumerations**: The recursive simplex generator matrix $G_k$ (`simplexGenMatrix α k`), extended parity-check matrix $\widehat{H}$ (`extParityMatrix α H`), and composition/reduced-distribution constructions take an explicit field enumeration `α : Fin q ≃ F`, with `α 0 = 0` (and `α 1 = 1` where needed, proved always to exist in `exists_field_enum` and given canonically on `ZMod q` by `zmod_finEquiv_zero_one` and `enumThree`).
4. **Natural modulus and extension generality**: Character orthogonality (`sum_vilenkinKernel_eq`) holds for any positive modulus `q` (`[NeZero q]`), while Section 5 (`TraceTransform`) holds for any finite field extension `F` of `ZMod p` (degree `l = Module.finrank (ZMod p) F ≥ 1`, generalizing $l \ge 2$); `compositeCheckCode_coveringRadius_gf4` and `compositeCheckCode_coveringRadius_gf9` instantiate Section 5 on `GaloisField 2 2` and `GaloisField 3 2`.
5. **Implementation and heuristic remarks**: Informal complexity and hardware remarks in Section 4.2 (SIMD/CUDA parallelization and butterfly networks) and Section 6 (heuristic lower bounds) are non-formal commentary; all underlying algebraic identities (`reducedBlockMatrix_mulVec_eq_vilenkinTransform`, `reducedBlockMatrix_mulVec_eq_traceTransform`, and projective reduction corollaries) are proved.

## Modules & Source Correspondence

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Section 2.1 (Linear codes) | `isLinearCombCols`, `IsParityCheckMatrix.coveringRadius_eq_sInf_isLinearCombCols`, `eq_zero_of_mem_of_isCosetLeader`, `IsGeneratorMatrix.isFullLength_iff_forall_col_ne_zero`, `zeroPadCode_parameters_of_isFullLength` |
| `VilenkinTransform.lean` | Sections 2.2 & 4.1 | `vilenkinKernel`, `vilenkinBaseMatrix`, `vilenkinMatrixRec`, `vilenkinTransform`, `truthTable_vilenkinTransform`, `sum_vilenkinKernel_eq`, `vilenkinTransform_vilenkinTransform_pow` |
| `SimplexAndReduced.lean` | Section 3 (Weight distribution & $r(v)$) | `simplexGenMatrix`, `weightDistribution_generatedBy_simplexGenMatrix`, `charVec`, `isMonomialEquivalent_of_charVec_eq`, `simplexGramMatrix`, `supportIndicator`, `row_simplexGenMatrix_transpose_mul_spec`, `compMatrix`, `reducedMatrix`, `reducedDist`, `reducedDist_eq` |
| `PrimeCovering.lean` | Section 4 (Prime fields) | `extParityMatrix`, `charFunParityCheck`, `coveringRadius_eq_sInf_vilenkinTransform`, `exists_hammingNorm_le_of_sum_charFunParityCheck`, `card_cosetWeight_eq_one`, `card_cosetWeight_eq_of_two_le`, `vilenkinTransform_eq_int_of_smul_invariant`, `reducedBlockMatrix_mulVec_eq_vilenkinTransform`, `coveringRadius_eq_sInf_vilenkinTransform_simplexCols` |
| `CompositeCovering.lean` | Section 5 (Composite fields) | `traceKernel`, `traceTransform`, `traceMatrixRec`, `truthTableField_traceTransform`, `sum_traceKernel_eq`, `coveringRadius_eq_sInf_traceTransform_odd`, `traceEvenPartialSum`, `coveringRadius_eq_sInf_traceTransform_even`, `coveringRadius_eq_sInf_traceTransform_even_Icc`, `traceTransform_eq_int_of_smul_invariant`, `reducedBlockMatrix_mulVec_eq_traceTransform`, `_simplexCols` corollaries |
| `Examples.lean` | Section 4.2 (Examples 1–2, Table 1) & Section 5 checks | `example1_truthTable_vilenkinTransform`, `example1_reducedBlockMatrix_mulVec`, `example2_table1_charFun`, `example2_table1_hat`, `example2_table1_doubleHat_sq`, `example2_table1_doubleHat_cube`, `example2Code_coveringRadius`, `example2Code_cosetWeight_counts`, `compositeCheckCode_coveringRadius_gf4`, `compositeCheckCode_coveringRadius_gf9` |
