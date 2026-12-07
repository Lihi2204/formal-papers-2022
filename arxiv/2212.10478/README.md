# Machine Learning and Polymer Self-Consistent Field Theory in Two Spatial Dimensions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, architectural invariance theorems, Sobolev-space training gradient and loss identities, conditional ScftGAN architectures and measure-theoretic expected objectives, Algorithm 1 selection pipeline, and projected gradient-descent cell-size relaxation from *Machine Learning and Polymer Self-Consistent Field Theory in Two Spatial Dimensions* (`arXiv:2212.10478v2`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Machine Learning and Polymer Self-Consistent Field Theory in Two Spatial Dimensions*
- **Author(s)**: Yao Xuan, Kris T. Delaney, Hector D. Ceniceros, Glenn H. Fredrickson
- **Copyright**: Copyright © 2022 Yao Xuan, Kris T. Delaney, Hector D. Ceniceros, Glenn H. Fredrickson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.10478 (`arXiv:2212.10478v2`); DOI: https://doi.org/10.1063/5.0142608; arXiv cond-mat.mtrl-sci (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: Lemma 1, Theorem 2 (shift invariance of the proposed circular-padded CNN, Eqs. (8)–(9)), 2D cell rotation/isometry invariants and simultaneous rotation + translation invariance of `H̃` (Sections 2 and 3.1, Eqs. (1)–(9)), coordinate gradient cancellation and network-coupled Sobolev loss equivalence (Section 3.2, Eqs. (10)–(13)), full 11-layer `ScftGenerator` and 5-layer `ScftDiscriminator` networks together with measure-theoretic Vanilla GAN / ScftGAN expected value functions and Bayes-optimal discriminator bounds (Section 4.1–4.2, Eqs. (14)–(17), Appendix A.2 Tables 4–5), Algorithm 1 minimum-gradient selection, gradient-descent fine-tuning (Eq. (18)), and validation-MSE early stopping (Appendix A.1, Eq. (A.1)), as well as Euclidean box projection, projected mini-batch SGD contraction, multi-start selection, and hexagonal `p6mm` chain-rule / continuous `sInf` comparison for cell-size relaxation (Section 5.4, Eqs. (19)–(20),  and ).
- **Out of scope**: Empirical numerical experiments, pseudospectral Fokker–Planck SCFT dataset generation, training/test RMSE tables (Tables 2–3), flooded contour plots, CPU/GPU runtime measurements, and sample-size learning curves in Sections 5.1–5.3, 5.5, and Appendix A.3.

## Module Structure

| Source Section (`arXiv:2212.10478v2`) | Lean Module | Contents |
| :--- | :--- | :--- |
| Section 3.1, Figure 3 | `Papers/arxiv_2212_10478/CircularConv2D.lean` | 2D periodic matrix grids (`Matrix.circShift2D`), circular padding, `Conv^c`, `AvgP^c`, `MaxP^c`, `AcF`, `GlA`, `GlM`, Lemma 1, and Figure 3 zero-padding vs. circular-padding counterexample and `6 × 6` benchmark (`89` vs. `9`). |
| Section 2 Eq. (1), Section 3.1 Eqs. (2)–(9), Theorem 2, Appendix A.2 Table 4 | `Papers/arxiv_2212_10478/InvariantCNN.lean` | Parallelogram cell invariants `(l₁, l₂, θ)`, exact area formula `|a₁ × a₂| = ‖a₁‖ ‖a₂‖ sin θ`, rectangular-cell witness for the `cos θ` typo in Eqs. (5) & (11), 5-conv / 4-`AffineLayer` `ScftHamiltonianCNN`, Theorem 2 shift invariance, and simultaneous rotation + shift invariance of `H̃`. |
| Section 3.2 Eqs. (10)–(13) | `Papers/arxiv_2212_10478/SobolevTraining.lean` | Canonical `Matrix.matrixFrobNorm` shift invariance, coordinate gradient `gradGrid2D`, surrogate gradient identity Eq. (12), equivalence of network-coupled Hamiltonian and remainder Sobolev losses (Eq. (10) = Eq. (13)), saddle-point vanishing-gradient characterization, and unconditional non-degenerate witness `sobolevTraining_nonvacuous`. |
| Section 4 Eqs. (14)–(18), Algorithm 1, Appendix A.1–A.2 Table 5 | `Papers/arxiv_2212_10478/ScftGAN.lean` | 11-layer `ScftGenerator` (Eq. (16)) and 5-layer `ScftDiscriminator` (Eq. (17), reusing `NeuralNetwork.StridedConv2DLayer`, `NeuralNetwork.BatchNorm2DParams`, `NeuralNetwork.featureBatchNorm2D`, and `SpecialActivation.leakyReluFn`), measure-theoretic Vanilla GAN (Eq. (14)) and ScftGAN (Eq. (15)) expected value functions and Bayes-optimal discriminator bounds, Algorithm 1 minimum-gradient selection, GD step (Eq. (18)), and Appendix A.1 validation-MSE early stopping. |
| Section 5.4 Eqs. (19)–(20) | `Papers/arxiv_2212_10478/CellRelaxation.lean` | Canonical Euclidean box `[3, 5.5] × [3, 5.5] × [π / 2, 5π / 6]` (`BoxProjection.extendedBox` / `extendedEuclideanBoxProj`), coupled Monte Carlo objective (Eq. (19)), un-clamped cell gradient + projected mini-batch SGD trajectory feasibility and contraction bound (Eq. (20)), multi-start selection, and hexagonal `p6mm` (`l₁ = l₂ = l`, `θ = 2π / 3`) chain-rule derivative and continuous `sInf` comparison. |
| Umbrella export | `Papers/arxiv_2212_10478.lean` | Public module exports and overview. |

## Formalization Notes

1. **Cell parallelogram area formula in Section 3.1 Eq. (5) and Section 3.2 Eq. (11)** (`XDCF2020_v3.tex`, `arXiv:2212.10478v2`,  line 234 and  line 322):
   - **Discrepancy**: In Section 2 Eq. (1) (, line 159), the enthalpic interaction term divides by the cell parallelogram area `|a₁ × a₂|`. When rewriting `H̃` and the remainder target `R_i` in terms of the cell side lengths `l₁ = ‖a₁‖`, `l₂ = ‖a₂‖` and the angle `θ` between `a₁` and `a₂`, Section 3.1 Eq. (5) (, line 234) and Section 3.2 Eq. (11) (, line 322), together with the accompanying cancellation remark on line 328, write `|l₁ l₂ cos θ|` in the denominator instead of `|l₁ l₂ sin θ| = l₁ l₂ sin θ` (`θ ∈ [0, π]`). For an orthogonal cell (`θ = π / 2`, which lies inside the paper's parameter interval `[π / 2, 5π / 6]`), `|l₁ l₂ cos(π / 2)| = 0`, whereas `|a₁ × a₂| = l₁ l₂ > 0`. Notably, the discretized gradient formula in Section 3.2 Eq. (12) (, line 326) cancels the angle factor between the sub-parallelogram area `Δl₁ Δl₂ sin θ` and the total cell area `l₁ l₂ sin θ`, which is consistent with `sin θ`.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2212_10478.cellArea2D_ne_abs_mul_cos_angle` in `Papers/arxiv_2212_10478/InvariantCNN.lean` proves that for `a₁ = !₂[l₁, 0]` and `a₂ = !₂[0, l₂]` with `l₁, l₂ > 0`, `cellAngle a₁ a₂ = π / 2` and `cellArea2D a₁ a₂ = l₁ * l₂ ≠ 0 = |l₁ * l₂ * Real.cos (cellAngle a₁ a₂)|`.
     - Repaired statement: `Papers.arxiv_2212_10478.cellArea2D_eq_mul_sin_angle` proves `cellArea2D a₁ a₂ = cellLength1 a₁ * cellLength2 a₂ * Real.sin (cellAngle a₁ a₂)` for all `a₁, a₂ ∈ EuclideanSpace ℝ (Fin 2)`, and `ScftTrainingSample.remainderTarget` in `Papers/arxiv_2212_10478/SobolevTraining.lean` divides by `cellArea2D a₁ a₂ = l₁ * l₂ * Real.sin θ > 0`.
