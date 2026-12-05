# Box Dimension of Generalized Affine Fractal Interpolation Functions (`arXiv:2208.04126`)

Lean 4 formalization of Lai Jiang and Huo-Jun Ruan, *Box dimension of generalized affine fractal
interpolation functions*, `arXiv:2208.04126`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Box dimension of generalized affine fractal interpolation functions*
- **Author(s)**: Lai Jiang, Huo-Jun Ruan
- **Copyright**: Copyright © 2023 Lai Jiang, Huo-Jun Ruan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04126 (`arXiv:2208.04126`); DOI: https://doi.org/10.4171/jfg/136; Journal of Fractal Geometry (Rank #182)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- Every compiled definition, lemma, proposition, theorem, corollary, and worked example in
  `FIF-JR.tex` (Sections 1–5) is formalized and proved
  unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The two open conjectures (`Conjecture5_1`, `Conjecture5_2`) and one open question
  (`Question5_1`) posed in Section 5.2 are formalized strictly as `Prop` definitions, without
  axioms.
- Numerical plot output (`FIF-example.pdf`) is a graphical illustration of Example 5.1; all
  analytical properties and the exact box dimension of Example 5.1 are proved formally in
  `Papers/arxiv_2208_04126/ExampleAndRemarks.lean`.

## Module Map

| Module | Source Section | Key Declarations (`Papers.arxiv_2208_04126.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_04126.lean` | Umbrella export | Re-exports all 10 submodules |
| `Papers/arxiv_2208_04126/Defs.lean` | Sections 1–4 | `piecewiseLinearInterp`, `generalizedAffineMap`, `generalizedAffineIFS`, `IsGeneralizedAffineFIF`, `IsLipschitzOnIcc`, `IsPositiveOnIcc`, `NotIdenticallyZeroOnSubintervals`, `IsVerticallyContractiveOnIcc`, `IsSteadyOnIcc`, `upperScalingMatrix`, `lowerScalingMatrix`, `sampleScalingMatrix`, `sumFunction`, `oscillationOn`, `levelOscillation`, `coordUpperBoxDim`, `coordLowerBoxDim`, `seqUpperBoxDim`, `seqLowerBoxDim` |
| `Papers/arxiv_2208_04126/ExistenceAndScaling.lean` | Propositions 1.1 & 2.1 | `existsUnique_isGeneralizedAffineFIF`, `isGeneralizedAffineFIF_scale` |
| `Papers/arxiv_2208_04126/BoxDimEquivalence.lean` | Lemma 2.2, Proposition 2.3, Remark 2.4 | `coordUpperBoxDim_eq_seqUpperBoxDim`, `coordLowerBoxDim_eq_seqLowerBoxDim`, `coordUpperBoxDim_eq_upperBoxDim`, `coordLowerBoxDim_eq_lowerBoxDim`, `coordUpperBoxDim_biLipschitzImage`, `coordLowerBoxDim_biLipschitzImage` |
| `Papers/arxiv_2208_04126/Normalization.lean` | Proposition 2.5 & Lemma 2.6 | `coordBoxDim_graphOn_general_iff_normalized`, `coordBoxDim_graphOn_iff_zero_endpoints` |
| `Papers/arxiv_2208_04126/SubintervalsAndPF.lean` | Lemma 3.1, Proposition 3.2, Remark 3.3 | `upperScalingMatrix_isPrimitive`, `lowerScalingMatrix_isPrimitive`, `upperScalingMatrix_isIrreducible`, `lowerScalingMatrix_isIrreducible` |
| `Papers/arxiv_2208_04126/VerticalMatrices.lean` | Lemmas 3.4–3.5, Proposition 3.6, Corollary 3.7 | `perronRoot_upperScalingMatrix_antitone`, `perronRoot_lowerScalingMatrix_monotone`, `tendsto_perronRoot_upperScalingMatrix`, `tendsto_perronRoot_lowerScalingMatrix`, `verticalSpectralRadius`, `one_le_verticalSpectralRadius_of_one_lt` |
| `Papers/arxiv_2208_04126/SumFunction.lean` | Proposition 3.8 & Corollary 3.9 | `perronRoot_lowerScalingMatrix_ge_sumFunctionInf`, `perronRoot_upperScalingMatrix_le_sumFunctionSup`, `sumFunctionInf_le_verticalSpectralRadius`, `verticalSpectralRadius_le_sumFunctionSup`, `one_lt_verticalSpectralRadius_of_one_lt_sumFunctionInf` |
| `Papers/arxiv_2208_04126/OscillationAndUpper.lean` | Lemmas 4.1–4.5, Proposition 4.4, Theorem 4.6 | `levelOscillation_monotone`, `upperBoxDim_graphOn_le_limsup_levelOscillation`, `lowerBoxDim_graphOn_ge_liminf_levelOscillation`, `coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit` |
| `Papers/arxiv_2208_04126/LowerAndFormula.lean` | Lemma 4.7, Theorems 4.8–4.10, Remark 4.11, Corollary 4.12, Remark 4.13 | `exists_levelOscillationVec_ge`, `one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn`, `coordBoxDim_graphOn_eq_of_normalized`, `coordBoxDim_graphOn_eq`, `coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one`, `coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one_lipS`, `coordBoxDim_graphOn_eq_of_sumFunction_const`, `coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`, `coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const` |
| `Papers/arxiv_2208_04126/ExampleAndRemarks.lean` | Section 5 (Example 5.1, Remark on $T_k$, Section 5.2) | `abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_lt`, `hasSum_isGeneralizedAffineFIF_of_address`, `exampleFIF`, `sumFunction_exampleS_eq`, `levelOscillation_exampleFIF_one_ge`, `coordBoxDim_graphOn_exampleFIF`, `upperScalingMatrix_exampleS_one`, `lowerScalingMatrix_exampleS_one`, `Conjecture5_1`, `Conjecture5_2`, `Question5_1` |
