# SEEK: Model Extraction Attack Against Hybrid Secure Inference Protocols (`arXiv:2209.06373`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical model, security analysis, and model-extraction
algorithms of Si Chen and Junfeng Fan, *SEEK: model extraction attack against hybrid secure
inference protocols* (`arXiv:2209.06373`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *SEEK: model extraction attack against hybrid secure inference protocols*
- **Author(s)**: Si Chen, Junfeng Fan
- **Copyright**: Copyright © 2022 Si Chen, Junfeng Fan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.06373 (`arXiv:2209.06373v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Hybrid secure inference protocols evaluate linear layers (fully connected and convolutional
layers) using additively homomorphic encryption (HE) and non-linear layers (ReLU, maxpool-ReLU)
using garbled circuits / additive secret sharing (MPC), while exposing only the final predicted
class label `argmax(y_last)` to the client. SEEK shows that a malicious client can malleate its
additive secret shares `⟨y_ℓ⟩_C` and `⟨z_ℓ⟩_C` by arbitrary offsets `δy_ℓ`, `δz_ℓ` without
altering the server's uniform random-mask view, and thereby extract every intermediate feature and
every linear/convolutional layer parameter exactly (up to the `1 + n_0` additive constants
inherently unobservable under label-only `argmax` output on the final layer).

This formalization covers all mathematical definitions, protocol properties, algorithms,
identifiability results, and piecewise-linear extensions in `main.tex` (Sections 2–4 and 6, and
Algorithms 1–3; empirical timing/accuracy experiments in Section 5, `main.tex:483-506`, are out of
mathematical proof scope). Every declaration lives in `namespace Papers.arxiv_2209_06373` and
reuses canonical upstream carriers from `Mathlib`, `TauCeti`, and `CslibFrontier` / `Cslib`:

- `TauCeti.Neuromanifold.reluActivation`, `TauCeti.Neuromanifold.dense`,
  `TauCeti.Neuromanifold.MLPSpec`, `TauCeti.Neuromanifold.parameterSetoid`,
  `TauCeti.Neuromanifold.IdentifiableAt`, `TauCeti.Neuromanifold.fiber`
- `Cslib.Crypto.Protocols.SecretSharing.additiveShare`, `additiveReconstruct`,
  `additiveReconstruct_share`, `additiveAccessStructure`, `additiveUniformAccessScheme`,
  `additiveUniform_viewDist_eq`
- `Mathlib`: `Matrix.mulVec`, `EuclideanSpace ℝ (Fin d)`, `List.argmax`, `Module.finrank`,
  `Relation.EqvGen`, `Filter.Tendsto`, `IsCompact.tendsto_subseq`

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2209_06373.lean` | Public umbrella re-exporting all five submodules |
| `Papers/arxiv_2209_06373/Defs.lean` | `HybridNet` DAG model, `ShiftInput`, `argmax`, `maxPool`, `maxPoolReLU`, safe-error invariance, continuity, `TauCeti.Neuromanifold.MLPSpec` bridge, strict/weak criticality & batch sensitivity |
| `Papers/arxiv_2209_06373/Protocol.lean` | Linear-layer merging, additive-share malleability & server-view uniformity, plaintext ReLU scaling non-identifiability, two-query criticality test & margin |
| `Papers/arxiv_2209_06373/Bisection.lean` | Spherical midpoint geometry, Algorithm 1 (`search_critical`) invariant, exponential chord shrinkage, compactness convergence to a weak critical point |
| `Papers/arxiv_2209_06373/FeatureExtraction.lean` | Algorithm 2 (`extract_feature`) for ReLU (sign test, negative/positive safe errors, batch extraction, threshold bisection), maxpool-ReLU suppression & extraction, LeakyReLU & ReLU6 extensions |
| `Papers/arxiv_2209_06373/ParameterExtraction.lean` | Section 4.3 linear-layer zeroing & exact extraction, stride-1 same-padded `conv2D` & Algorithm 3 (`full_extraction`) with boundary analysis, Section 4.4 last-layer exact identifiability & `Module.finrank` degrees of freedom, unconditional non-degenerate witnesses |

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2209_06373.*`) |
| :--- | :--- |
| §2 Plaintext ReLU scaling symmetry & impossibility of exact weight extraction (`main.tex:68`) | `relu_pos_homogeneous`, `scaleTwoLayerParams`, `plaintext_relu_scaling_symmetry`, `plaintext_exact_extraction_impossible` |
| §3 DAG network, ReLU, maxpool-ReLU, `argmax` (`main.tex:119-163`) | `HybridNet`, `ActivationKind`, `argmax`, `maxPool`, `maxPoolReLU`, `HybridNet.ofReLUMLP`, `HybridNet.evalLogits_ofReLUMLP_ofX₀` |
| §3 Merging consecutive linear layers (`main.tex:119-133`) | `merge_linear_layers` (via `TauCeti.Neuromanifold.dense`) |
| §3 Additive secret sharing, malicious share shifts, undetectable server view (`main.tex:171-188`) | `ShiftInput`, `malleateClientShare`, `honest_mask_reconstruct`, `malicious_shift_reconstruct`, `server_view_uniform_of_mask` |
| §3, §4 & §4.1 Critical points, two-query criticality test & safe-error invariance (`main.tex:189-205, 270, 324-334`) | `IsCriticalLogits`, `IsWeakCriticalLogits`, `HybridNet.IsCritical`, `HybridNet.IsWeakCritical`, `HybridNet.PassesCriticalityTest`, `HybridNet.criticality_test_sound`, `HybridNet.criticality_test_margin`, `HybridNet.forall_criticality_test_iff_weak_critical`, `HybridNet.safe_error_invariance_logits`, `HybridNet.safe_error_invariance_classify`, `HybridNet.safe_error_invariance_isCritical` |
| §4 Algorithm 1 (`search_critical`) spherical bisection & convergence (`main.tex:205, 272-301`) | `sphereMid`, `BisectState`, `bisectStep`, `bisectIter`, `bisectStep_invariant`, `bisectIter_invariant`, `bisectIter_chord_le_eps`, `bisectIter_converges_to_weak_critical`, `HybridNet.search_critical_converges_deltaY`, `HybridNet.search_critical_converges_deltaZ` |
| §4.1 Algorithm 2 (`extract_feature`) ReLU sign test, safe-error thresholds & exact batch extraction (`main.tex:303-390, 421`) | `relu_sign_test_iff`, `relu_neg_safe_error_iff`, `relu_pos_safe_error_iff`, `HybridNet.relu_batch_safe_error_neg`, `HybridNet.relu_batch_safe_error_pos`, `HybridNet.extractFeature`, `HybridNet.extractFeature_eq`, `HybridNet.extractFeature_single_eq`, `thresholdBisectIter_error_le` |
| §4.2 Maxpool-ReLU suppression (`Z_{ℓ, i}`) & exact extraction (`main.tex:392-405`) | `affectedOutputs`, `suppressOther`, `maxPoolReLU_eq_relu_of_other_nonpos`, `HybridNet.maxPoolReLU_suppression_post_eq`, `HybridNet.extractMaxPoolFeature`, `HybridNet.extractMaxPoolFeature_eq` |
| §4.3 Linear-layer zeroing & exact bias/weight recovery (`main.tex:407-420`) | `HybridNet.relu_zeroing_control`, `HybridNet.maxPool_zeroing_control`, `HybridNet.linear_layer_bias_eq`, `HybridNet.linear_layer_weight_eq`, `HybridNet.extract_linear_bias_exact`, `HybridNet.extract_linear_weight_exact` |
| §4.3 Algorithm 3 (`full_extraction`) 2D convolution & periodic impulse extraction (`main.tex:421-424, 445-481`) | `conv2D`, `conv2D_zero_input`, `conv2D_eq_linear`, `convDelta`, `convDelta_pos`, `periodicImpulse`, `periodicImpulse_cond_iff_zmod`, `singleChannelInput`, `convBatchCond`, `convBatchCond_iff_zmod`, `conv2D_periodic_output_eq`, `conv2D_extract_weight_eq`, `convBatch_all_interior_iff`, `convBatch_interior_nonempty` |
| §4.4 Last linear layer extraction & exact label-only identifiability (`main.tex:425-437`) | `lastLayerLogits`, `lastLayerClassifier`, `lastLayer_bias_diff`, `lastLayer_bias_unique_of_connected`, `extractLastBias_eq`, `lastLayer_weight_diff`, `lastLayer_weight_unique_up_to_const`, `lastLayerSetoid`, `lastLayer_parameterSetoid_iff`, `lastLayer_identifiableAt`, `lastLayerKernel`, `finrank_lastLayerKernel`, `finrank_lastLayerQuotient` |
| §6 Extensions to LeakyReLU & ReLU6 (`main.tex:552`) | `leakyReLU`, `relu6`, `leakyReLU_sign_test_iff`, `leakyReLU_neg_safe_error_iff`, `leakyReLU_pos_safe_error_iff`, `relu6_neg_safe_error_iff`, `relu6_mid_safe_error_iff`, `relu6_sat_safe_error_iff` |
| Unconditional non-degenerate joint-hypothesis witnesses | `witnessReLUNet`, `witness_relu_end_to_end`, `witnessMaxPoolNet`, `witness_maxpool_end_to_end`, `witness_bisection_valid_bracket` |

Note on Section 4.2 maxpool-ReLU suppression (`main.tex:398`): suppressing all non-target features
`r ≠ i` makes outputs in `Z_{ℓ, i}` take the value `ReLU(y_{ℓ, i}) = max 0 (y_{ℓ, i})` rather than
unclipped `y_{ℓ, i}` when `y_{ℓ, i} < 0` (`maxPoolReLU_eq_relu_of_other_nonpos`); exact recovery
of both positive and negative `y_{ℓ, i}` still holds via `HybridNet.extractMaxPoolFeature_eq`. As
also noted in Section 5 (`main.tex:505`), exact feature extraction requires local criticality
sensitivity (`HybridNet.IsBatchSensitive`), which is unconditionally inhabited in
`witness_relu_end_to_end` and `witness_maxpool_end_to_end`.

## Formalization Notes

Three minor boundary conditions in `arXiv:2209.06373` require explicit hypotheses or sharpened
formulations for universal validity; each is accompanied by a compiling counterexample and its
sharp repair under standard Lean axioms:

1. **Zero-padding boundary indices in Algorithm 3 (`main.tex:473`, `arXiv:2209.06373`)**:
   For stride-1 same-padded 2D convolution with odd kernel size `k_h = 2 k_h' + 1`, the unfiltered
   batch `β = {(c_out, i', j') | (i' - k_h + 1 + i) % k_h = 0, (j' - k_w + 1 + j) % k_w = 0}` can
   contain boundary indices `(i', j')` whose aligned impulse falls in the zero-padding region
   (`i' + i ≥ f_h + k_h'`), causing different entries in `β` to disagree whenever
   `1 ≤ f_h % k_h ≤ k_h'`.
   - Counterexample: `Papers.arxiv_2209_06373.convBatch_boundary_counterexample` (`k_h = 3`,
     `f_h = 4`, `i = 2`, where `i' = 0` yields `1` while `i' = 3` yields `0`).
   - Sharp condition & repair: `Papers.arxiv_2209_06373.convBatch_all_interior_iff` proves that
     unfiltered `β` is boundary-free for every `(i, j)` iff
     `f_h % k_h = 0 ∨ k_h' < f_h % k_h` (and analogously for `f_w`); restricting `β` to interior
     indices `i' + i < f_h + k_h' ∧ j' + j < f_w + k_w'` is always nonempty for `k_h ≤ f_h`,
     `k_w ≤ f_w` (`convBatch_interior_nonempty`) and yields exact uniform recovery
     (`conv2D_periodic_output_eq`, `conv2D_extract_weight_eq`).

2. **Reachability and non-antipodality in Algorithm 1 (`main.tex:205, 290`, `arXiv:2209.06373`)**:
   Finding a critical point (`main.tex:205`) requires at least two classes to be reachable under
   the chosen shift family, and normalizing `(δy¹ + δy²) / 2` onto the sphere (`main.tex:290`)
   requires non-antipodal initial endpoints `δy¹ + δy² ≠ 0`.
   - Counterexamples: `Papers.arxiv_2209_06373.constant_classifier_no_critical_point` (a
     constant classifier has no weak critical point) and
     `Papers.arxiv_2209_06373.antipodal_midpoint_zero` (antipodal unit vectors have zero
     midpoint).
   - Repair: assuming a valid initial bracket `BisectState.IsValid` (sphere norms `r > 0`,
     `u + w ≠ 0`, distinct predicted classes) is preserved across all iterations
     (`bisectStep_invariant`, `bisectIter_invariant`) and guarantees convergence to a weak
     critical point (`bisectIter_converges_to_weak_critical`,
     `HybridNet.search_critical_converges_deltaY`, `HybridNet.search_critical_converges_deltaZ`,
     inhabited unconditionally by `witness_bisection_valid_bracket`).

3. **Three-way ties under the two-query criticality test (`main.tex:200, 328-334`, `arXiv:2209.06373`)**:
   Passing the two-query criticality test (`HybridNet.PassesCriticalityTest`) for every `ε > 0`
   characterizes weak criticality (`y c₁ = y c₂ ≥ y c'` for all `c'`, proved in
   `HybridNet.forall_criticality_test_iff_weak_critical`), rather than strict two-class
   criticality (`y c' < y c₁` for `c' ∉ {c₁, c₂}`), because a three-way tie also passes the test
   for all `ε > 0`.
   - Counterexample: `Papers.arxiv_2209_06373.criticality_test_three_way_tie_counterexample`.

## Verification

Build, lint, module-system, and axiom checks for this package:

```bash
lake build
lake exe module-system Papers.arxiv_2209_06373
lake exe axioms --module Papers.arxiv_2209_06373
lake exe runLinter --no-build
```
