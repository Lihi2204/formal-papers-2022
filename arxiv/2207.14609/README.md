# Formalization of *Spline Representation and Redundancies of One-Dimensional ReLU Neural Network Models* (`arXiv:2207.14609`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gerlind Plonka, Yannick Riebe, and Yurii Kolomoitsev, *"Spline Representation and Redundancies of One-Dimensional ReLU Neural Network Models"* (`arXiv:2207.14609v1`).

## Formalization Notes

Verified against `Relu_spline.tex` (`arXiv:2207.14609v1`, 2022-07-29).

1. **Typographical inversion $\mathbf{D}^{-1}$ vs. $\mathbf{D}$ in Remark 3.8 (the scaling remark after Example 3.7)** (`Relu_spline.tex`, line 598):
   - **Printed statement**: When rescaling the second hidden layer of the two-hidden-layer network in Example 3.7 using $\mathbf{D} = \mathrm{diag}(1, 1/2, 1/2)$ so that $\tilde{\mathbf{c}}^{(2)} = \mathbf{D}^{-1}\mathbf{c}^{(2)} = (1, 1, -1)^T$, the outer weight vector is printed as $(1, 1, 1)\,\mathbf{D}^{-1}$.
   - **Counterexample**: Using $(1, 1, 1)\,\mathbf{D}^{-1} = (1, 2, 2)$ with the rescaled second-layer parameters evaluates to $4/5$ at $t = 0$, whereas the original network evaluates to $f_3(0) = 1/5$. This mismatch is formalized in [`example36_remark_inv_diag_ne_at_zero`](Papers/arxiv_2207_14609/Examples.lean) on `twoHiddenNormEval`.
   - **Formalization**: By positive homogeneity $\sigma(d^{-1} u) = d^{-1} \sigma(u)$ ($d > 0$), compensating for $\mathbf{D}^{-1}$ inside the ReLU requires multiplying the outer weights by $\mathbf{D}$, yielding $(1, 1, 1)\,\mathbf{D} = (1, 1/2, 1/2)$. Exact equality on $\mathbb{R}$ is proved in [`example36Eval_eq_signNormEval`](Papers/arxiv_2207_14609/Examples.lean).

All other compiled definitions, algorithms, lemmas, theorems, corollaries, and numerical examples in `Relu_spline.tex` match their formalized statements without further formalization notes.

## Source & Attribution

- **Title**: *Spline Representation and Redundancies of One-Dimensional ReLU Neural Network Models*
- **Author(s)**: Gerlind Plonka, Yannick Riebe, Yurii Kolomoitsev
- **Copyright**: Copyright © 2022 Gerlind Plonka, Yannick Riebe, Yurii Kolomoitsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.14609 (`arXiv:2207.14609v1`, submitted 2022-07-29); arXiv math.NA, cs.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Built directly over `FreeKnotSpline.relu` (`PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline`), `TauCeti.IsPiecewiseAffineOn` and `TauCeti.IsPLOn` (`PaperLib.Topology.PL.Algebra`), `TauCeti.Neuromanifold.reluActivation` (`TauCeti.Geometry.Neuromanifold.Activation`), and `TauCeti.Neuromanifold.MLPSpec` / `realizedFunctions` (`TauCeti.Geometry.Neuromanifold.MLP.Basic`), with all paper declarations scoped inside `namespace Papers.arxiv_2207_14609`.
- **Formalization notes**: One verified typographical inversion in Remark 3.8 (the scaling remark following Example 3.7, `Relu_spline.tex`, line 598) is documented with a counterexample and adjusted formulation in `## Formalization Notes`.

## Module Map

| Module | Paper Coverage & Key Declarations |
| --- | --- |
| [`../arxiv_2207_14609.lean`](Papers/arxiv_2207_14609/) | Root umbrella re-exporting all 13 modules |
| [`Defs.lean`](Papers/arxiv_2207_14609/Defs.lean) | CPL spline spaces (`cplSplineEval`, `cplSplineSpace`), knot cells (`knotCell`), cumulative slopes/intercepts (`splineSlope`, `splineIntercept`), one-sided slopes (`rightSlope`, `leftSlope`, `slopeJump`), `activeBreakpointSet`, active representation uniqueness, `TauCeti.IsPiecewiseAffineOn` / `TauCeti.IsPLOn` |
| [`NetworkDefs.lean`](Papers/arxiv_2207_14609/NetworkDefs.lean) | `IsSignVector`, `shallowEval` / `shallowSpace`, `twoHiddenEval` / `twoHiddenSpace`, `FirstLayerNonDegenerate`, `threeHiddenEval` / `threeHiddenSpace`, general $(m+1)$-layer `SourceReLUNetwork` / `deepSpace`, and zero-source bridge `eval_zeroSource_eq_mlpRealize` to `TauCeti.Neuromanifold.MLPSpec.realize` |
| [`NetworkEquiv.lean`](Papers/arxiv_2207_14609/NetworkEquiv.lean) | Recursive penultimate subnetwork peeling (`SourceReLUNetwork.subnetwork`, `eval_succ`) and low-depth equivalences `deepSpace_one`, `deepSpace_two`, `deepSpace_three` |
| [`ShallowNetwork.lean`](Papers/arxiv_2207_14609/ShallowNetwork.lean) | Section 2: Algorithm 1 (`shallowEval_transfer_alg1`), Lemma 2.1 (`shallowSpace_eq_cplSplineSpace`, `ncard_activeBreakpointSet_shallowEval_eq`), Remark 2.2 (`shallow_pos_scaling`, `shallowEval_eq_sign_firstLayer`) |
| [`ShallowAndComposition.lean`](Papers/arxiv_2207_14609/ShallowAndComposition.lean) | Section 3.1: Lemma 3.1 (`relu_comp_cplSplineEval`, `relu_comp_mem_cplSplineSpace`) and sharp active-breakpoint bound (`ncard_activeBreakpointSet_relu_comp_le`) |
| [`TwoLayerRepresentation.lean`](Papers/arxiv_2207_14609/TwoLayerRepresentation.lean) | Section 3.1: Theorem 3.3 (`twoHiddenNormEval_eq_mo2`, `mem_twoHiddenSpace_exists_mo2`), Corollary 3.4 (`twoHiddenSpace_subset_cplSplineSpace`, `isPiecewiseAffineOn_and_breakpoints_of_mem_twoHiddenSpace`), Corollary 3.5 (`twoHiddenSpace_eq_signNormalizedSpace`) |
| [`TwoLayerBreakpoints.lean`](Papers/arxiv_2207_14609/TwoLayerBreakpoints.lean) | Section 3.2: Theorem 3.9 (`exists_twoHiddenSpace_activeBreakpointSet_eq`), Lemma 3.10 (`splineSlope_succ_eq_mul_knot_ratio`, `splineSlope_eq_mul_knotSlopeProd`), Corollaries 3.12–3.13 (`weight_eq_of_maximal_breakpoints`, `spline_coeffs_of_maximal_breakpoints`), Theorem 3.14 (`constructedTwoHidden_maximal_breakpoints`), Example 3.15 / Remark 3.17(1) (`xrel_fin3_pair_iff_last_knot`), Lemma 3.16 (`zeroSource_maximal_breakpoints_redundancy`), Remark 3.17(2) (`ncard_activeBreakpointSet_zeroSource_lt`) |
| [`DeepRepresentation.lean`](Papers/arxiv_2207_14609/DeepRepresentation.lean) | Sections 4.1 & 4.3: Theorem 4.1 (`mem_deepSpace_exists_cplSplineEval`, `deepSpace_subset_cplSplineSpace`, `isPiecewiseAffineOn_and_breakpoints_of_mem_deepSpace`), Corollary 4.2 (`deepSplineStep_eq_corLL`), Remark 4.3 (`deepSplineStep_eq_sign_q1`), Algorithm 2 (`algo2LayerTransfer`, `SourceReLUNetwork.exists_cplSplineEval_algo2`), Corollary 4.7 (`deepSpace_eq_normalizedDeepSpace`, `deepNormRealParamCount_add_sign_eq_raw`, `threeHiddenSpace_eq_signNormalizedSpace`) |
| [`ThreeLayerKnots.lean`](Papers/arxiv_2207_14609/ThreeLayerKnots.lean) | Section 4.2: Knot partition (`threeLayerKnotX1`, `threeLayerKnotX2`, `threeLayerKnotX3`), Layer-2/Layer-3 parameters (`prescribedCellSlope`, `threeLayerWeight2`, `threeLayerWeight3`, `threeLayerSource3`, `threeLayerBias3`), Theorem 4.4 (`exists_threeHiddenEval_prescribed_breakpoints_normalized`, `exists_threeHiddenSpace_of_prescribed_breakpoints`) |
| [`ParameterIndependence.lean`](Papers/arxiv_2207_14609/ParameterIndependence.lean) | Section 3.3: Theorem 3.18 (`twoHiddenSpace_eq_coordSpace`, `twoHiddenRestrictedSpace_ssubset`, `card_twoHiddenRealCoord`) plus shared algebraic-independence and `IsFieldSpline` engines |
| [`ThreeLayerIndependenceBase.lean`](Papers/arxiv_2207_14609/ThreeLayerIndependenceBase.lean) | Section 4.3: Theorem 4.8 Part 1 (`threeHiddenSpace_eq_coordSpace`, `card_threeHiddenRealCoord`) and width $n_2 = 1$ independence (`exists_threeHidden_notMem_width_one`) |
| [`ThreeLayerIndependence.lean`](Papers/arxiv_2207_14609/ThreeLayerIndependence.lean) | Section 4.3: Theorem 4.8 Part 2 (`threeHiddenRestrictedSpace_ssubset`, `threeHiddenZeroRestrictedSpace_ssubset`) for all $n_1 \ge 0$, $n_2 \ge 1$, $n_3 \ge 1$ |
| [`Examples.lean`](Papers/arxiv_2207_14609/Examples.lean) | Example 3.7 & Remark 3.8 (`example36Eval_eq_cplSplineEval`, `example36Eval_eq_signNormEval`, `example36_remark_inv_diag_ne_at_zero`), Example 3.15 (`example313_knot_dependency`), Example 3.19 (`example317Eval_closed_form_and_zeros`, `activeBreakpointSet_example317Eval`), Section 4 numerical example (`example44Eval_eq_cplSplineEval`, `activeBreakpointSet_example44Eval`), and joint intended-domain non-vacuity witnesses (`exists_threeHiddenSpace_1_2_3_fourteen_knots`, `sourceReLUNetwork_three_layer_nonvacuity`) |
