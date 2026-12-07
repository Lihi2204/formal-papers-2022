# Box Dimension of Generalized Affine Fractal Interpolation Functions (`arXiv:2208.04126`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lai Jiang and Huo-Jun Ruan, *Box dimension of generalized affine fractal
interpolation functions*, `arXiv:2208.04126`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Box dimension of generalized affine fractal interpolation functions*
- **Author(s)**: Lai Jiang, Huo-Jun Ruan
- **Copyright**: Copyright © 2023 Lai Jiang, Huo-Jun Ruan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.04126 (`arXiv:2208.04126v1`); DOI: https://doi.org/10.4171/jfg/136; Journal of Fractal Geometry
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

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

## Formalization Notes

- **Remark 4.13 (`coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`)**: In `FIF-JR.tex`
  (Section 4.4), Remark 4.13 states without proof (citing [KRZ18]) that Corollary 4.12 continues
  to hold when positivity of $S$ is weakened to steadiness (`IsSteadyOnIcc S N`) with constant
  sum function $\gamma(x) \equiv \gamma_0$. The Lean formalization proves this full dichotomy
  (splitting on $1 < \gamma_0$ and non-collinearity $\exists k,\, y_k \ne 0$, under the standing
  vertical contractivity hypothesis `(A3)`) unconditionally under standard Lean axioms by
  eliminating the linear boundary drift via $g(x) = f(x) - c_0 x$ to establish
  $\lim_{p \to \infty} O_p(f, [0, 1]) = \infty$.
- **Example 5.1 (`levelOscillation_exampleFIF_one_ge`)**: `FIF-JR.tex` writes
  $O_1(f, I) = 2 > \lambda' M_f / (\gamma_* - 1)$, whereas the exact level-1 oscillation is
  strictly larger than $2$ (since $f(1/2) = 12/5$, giving $O_1(f, I) \ge 17/5$). The Lean
  formalization proves the sound lower bound `2 ≤ levelOscillation 3 exampleFIF 0 1 1`, which
  implies the required threshold inequality $18/23 < O_1(f, I)$.

## Module Map

| Module | Source Section | Key Declarations (`Papers.arxiv_2208_04126.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2208_04126/Defs.lean` | Sections 1–5 | `piecewiseLinearInterp`, `generalizedAffineMap`, `generalizedAffineIFS`, `IsGeneralizedAffineFIF`, `IsLipschitzOnIcc`, `IsPositiveOnIcc`, `NotIdenticallyZeroOnSubintervals`, `IsVerticallyContractiveOnIcc`, `IsSteadyOnIcc`, `upperScalingMatrix`, `lowerScalingMatrix`, `sampleScalingMatrix`, `sumFunction`, `oscillationOn`, `levelOscillation`, `coordUpperBoxDim`, `coordLowerBoxDim`, `seqUpperBoxDim`, `seqLowerBoxDim` |
| `Papers/arxiv_2208_04126/ExistenceAndScaling.lean` | Section 1 | `segmentInterp_castSucc`, `segmentInterp_succ`, `piecewiseLinearInterp_eq_segmentInterp`, `piecewiseLinearInterp_node`, `continuousOn_piecewiseLinearInterp`, `generalizedAffineFIF`, `isGeneralizedAffineFIF_generalizedAffineFIF`, `eqOn_generalizedAffineFIF_of_isGeneralizedAffineFIF`, `iUnion_generalizedAffineIFS_graphOn_eq` |
| `Papers/arxiv_2208_04126/BoxDimEquivalence.lean` | Section 2.1 | `ofReal_coordUpperBoxDim_eq`, `ofReal_coordLowerBoxDim_eq`, `coordLowerBoxDim_le_coordUpperBoxDim`, `coordUpperBoxDim_eq_seqUpperBoxDim`, `coordLowerBoxDim_eq_seqLowerBoxDim`, `one_le_coordLowerBoxDim_graphOn` |
| `Papers/arxiv_2208_04126/Normalization.lean` | Section 2.2 (Lemma 2.1) | `normNodes`, `normScale`, `normValues`, `normFunc`, `isGeneralizedAffineFIF_normFunc`, `normNodes_eq_uniformGrid`, `isLipschitzOnIcc_normScale`, `isPositiveOnIcc_normScale`, `isVerticallyContractiveOnIcc_normScale`, `coordLowerBoxDim_graphOn_normFunc`, `coordUpperBoxDim_graphOn_normFunc`, `isGeneralizedAffineFIF_eq_on_Icc_of_normalized` |
| `Papers/arxiv_2208_04126/SubintervalsAndPF.lean` | Section 3 (Lemma 3.1) | `subinterval_nonempty`, `diam_unitSubinterval`, `abs_le_upperScaleBound`, `lowerScaleBound_le_abs`, `upperScaleBound_pos`, `lowerScaleBound_pos`, `upperScaleBound_sub_lowerScaleBound_le`, `perronRoot_mono`, `perronRoot_lt_of_isIrreducible_of_le_of_ne`, `perronFrobenius_irreducible` |
| `Papers/arxiv_2208_04126/VerticalMatrices.lean` | Section 3.1 (Lemma 3.2, Theorems 3.3–3.4, Proposition 3.5) | `upperScalingMatrix_isPrimitive`, `lowerScalingMatrix_isPrimitive`, `perronRoot_upperScalingMatrix_antitone`, `tendsto_perronRoot_upperScalingMatrix`, `perronRoot_lowerScalingMatrix_monotone`, `tendsto_perronRoot_lowerScalingMatrix`, `lowerSpectralLimit_eq_upperSpectralLimit`, `verticalSpectralRadius`, `verticalSpectralRadius_pos` |
| `Papers/arxiv_2208_04126/SumFunction.lean` | Section 3.2 (Lemma 3.6, Remark 3.7) | `tendsto_upperLevelSum`, `tendsto_lowerLevelSum`, `perronRoot_upperScalingMatrix_le_upperLevelSum`, `lowerLevelSum_le_perronRoot_lowerScalingMatrix`, `sumFunctionInf_le_verticalSpectralRadius`, `verticalSpectralRadius_le_sumFunctionSup`, `verticalSpectralRadius_eq_of_sumFunction_const`, `sumFunction_eq_of_piecewiseAffine` |
| `Papers/arxiv_2208_04126/OscillationAndUpper.lean` | Sections 4.1–4.2 (Lemmas 4.1–4.2, Corollaries 4.3–4.4, Lemma 4.5, Theorem 4.6) | `levelOscillation_monotone`, `upperBoxDim_graphOn_le_limsup_levelOscillation`, `lowerBoxDim_graphOn_ge_liminf_levelOscillation`, `coordUpperBoxDim_graphOn_le_max_one_add_log_upperSpectralLimit` |
| `Papers/arxiv_2208_04126/LowerEstimate.lean` | Section 4.3 (Lemma 4.7, Theorem 4.8) | `exists_levelOscillationVec_ge`, `one_add_log_verticalSpectralRadius_le_coordLowerBoxDim_graphOn` |
| `Papers/arxiv_2208_04126/LowerAndFormula.lean` | Section 4.4 (Theorems 4.9–4.10, Remark 4.11, Corollary 4.12, Remark 4.13) | `coordBoxDim_graphOn_eq_of_normalized`, `coordBoxDim_graphOn_eq`, `coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one`, `coordBoxDim_graphOn_eq_of_sumFunctionInf_gt_one_lipS`, `coordBoxDim_graphOn_eq_of_sumFunction_const`, `coordBoxDim_graphOn_eq_of_isSteadyOnIcc_of_sumFunction_const`, `coordBoxDim_graphOn_eq_of_nonneg_of_sumFunction_const` |
| `Papers/arxiv_2208_04126/ExampleAndRemarks.lean` | Section 5 (Example 5.1, Remark 5.1, Conjectures 5.1–5.2, Question 5.1) | `abs_verticalSpectralRadius_sub_perronRoot_sampleScalingMatrix_lt`, `hasSum_isGeneralizedAffineFIF_of_address`, `exampleFIF`, `sumFunction_exampleS_eq`, `levelOscillation_exampleFIF_one_ge`, `coordBoxDim_graphOn_exampleFIF`, `upperScalingMatrix_exampleS_one`, `lowerScalingMatrix_exampleS_one`, `Conjecture5_1`, `Conjecture5_2`, `Question5_1` |
