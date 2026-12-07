# Formalization of `arXiv:2203.10055v1`: Time evolution of superoscillations for the Schrödinger equation on `ℝ \ {0}`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies between literal displayed formulas in Peter Schlosser, *Time evolution of superoscillations for the Schrödinger equation on `ℝ \ {0}`* (`arXiv:2203.10055v1`, `main.tex`), and the intended conditions required for the theorems in Section 3 and Subsection 5.2. Each item below is accompanied by a compiling counterexample in Lean 4 under the paper's standing hypotheses.

### 1. Left-Hand Boundary Vector in the Transmission Condition (`main.tex:104`, `303`)

- **Source location**: `Eq_Transmission_R0` (`main.tex:104`) and `Eq_Psi_transmission` (`main.tex:303`) in `main.tex`.
- **Note**: Both displays write the left-hand column vector with `Ψ(t, 0^+)` in both entries,
  $$M \begin{pmatrix} \Psi(t, 0^+) \\ \Psi(t, 0^+) \end{pmatrix} = N \begin{pmatrix} \Psi_x(t, 0^+) \\ -\Psi_x(t, 0^-) \end{pmatrix},$$
  whereas the second entry is intended to be `Ψ(t, 0^-)`, matching `Eq_G_transmission` (`main.tex:325`), `main.tex:509`, and `Eq_Interface_condition` (`main.tex:1038`).
- **Lean counterexample**: `Papers.arxiv_2203_10055.exists_counterexample_transmissionLiteralTypo` in [`GreensSolver.lean`](Papers/arxiv_2203_10055/GreensSolver.lean) (using `SatisfiesTransmissionLiteralTypo` from [`Defs.lean`](Papers/arxiv_2203_10055/Defs.lean)) exhibits `M = I`, `N = 0`, and `u(x) = 0` for `x > 0`, `u(x) = 1` for `x ≤ 0`, which satisfies the literal display with `(u(0^+), u(0^+))^T = (0, 0)^T` while violating the intended Dirichlet interface condition `SatisfiesTransmission 1 0 u` since `u(0^-) = 1 ≠ 0`.
- **Formalized statement**: `SatisfiesTransmission` in [`Defs.lean`](Papers/arxiv_2203_10055/Defs.lean) uses the vector `(u(0^+), u(0^-))^T`, under which Theorem 3.3, Corollary 3.4, and Proposition 5.3 hold.

### 2. Case I Coefficient Signs in Arbitrary Point Interactions (`main.tex:1066`)

- **Source location**: Subsection 5.2 (`sec_Arbitrary_point_interactions`), Case I (`Re(α) ≠ -cos(ϕ)`), `main.tex:1064–1067`.
- **Note**: The source prints
  $$\mu_\pm^{(x,y)} = \frac{\omega_\pm}{2}\bigl(\Theta(xy) + \eta^{(x,y)}\bigr),$$
  omitting the overall minus sign in both coefficients and printing `+η^{(x,y)}` instead of `-η^{(x,y)}` in `μ_-^{(x,y)}` (compare Case II at `main.tex:1071`, where `μ_+^{(x,y)} = -(ω_+ / 2)(Θ(xy) + η^{(x,y)})`, and Y. Aharonov, J. Behrndt, F. Colombo, and P. Schlosser, *J. Diff. Eq.* **277** (2021), Theorem 2.4).
- **Lean counterexample**: `Papers.arxiv_2203_10055.not_satisfiesTransmission_pointInteractionGreenLiteralTypo` in [`PointInteractions.lean`](Papers/arxiv_2203_10055/PointInteractions.lean) (using `pointInteractionGreenLiteralTypo` from [`PointInteractionModel.lean`](Papers/arxiv_2203_10055/PointInteractionModel.lean)) takes the unitary parameters `ϕ = π / 2 ∈ [0, π)`, `α = 1`, `β = 0` (`|α|^2 + |β|^2 = 1`, `Re(α) = 1 ≠ 0 = -cos(π / 2)`), `t = 1 > 0`, and `y = 1 ≠ 0`, and proves that the literal Case I expression violates `SatisfiesTransmission (1 - J) (i (1 + J))`.
- **Formalized statement**: `pointMuPlus` and `pointMuMinus` in [`PointInteractionModel.lean`](Papers/arxiv_2203_10055/PointInteractionModel.lean) use `μ_±^{(x,y)} = -(ω_± / 2)(Θ(xy) ± η^{(x,y)})`, under which `prop_point_interaction_greensAssumptions` verifies Proposition 5.3 across all three regimes `Case I`, `Case II`, and `Case III`.

### 3. Sign of the Gaussian Exponent in `G_1` (`main.tex:1093`)

- **Source location**: Subsection 5.2, equation `Eq_G1` (`main.tex:1093`) inside the proof of Proposition 5.3.
- **Note**: While the defining Green's function `Eq_G_point` (`main.tex:1050`) and `Eq_G0` (`main.tex:1092`) both carry the negative exponent `exp(-(|x| + z)^2 / (4 i t))`, `Eq_G1` prints a positive exponent,
  $$G_1(t, x, z; \omega) \coloneqq \Lambda\Bigl(\frac{|x| + z}{2\sqrt{it}} + \omega\sqrt{it}\Bigr) e^{\frac{(|x| + z)^2}{4it}}, \qquad \Re(z) > 0.$$
  With the positive exponent, `G_1` does not agree with `Eq_G_point` on `ℝ \ {0}` and does not satisfy the free Schrödinger equation used in `main.tex:1097`.
- **Lean counterexample**: `Papers.arxiv_2203_10055.not_schrodinger_pointKernelG1LiteralTypo` in [`PointInteractionModel.lean`](Papers/arxiv_2203_10055/PointInteractionModel.lean) (using `pointKernelG1LiteralTypo`) takes `ω = 0` and `z₀ = 6√i - 1` (`Re(z₀) = 3√2 - 1 > 0`) and proves that `pointKernelG1LiteralTypo 0 · · z₀` fails `i ∂_t G_1 = -∂_xx G_1` both pointwise at `(t, x) = (1, 1)` and on a positive-measure open neighborhood of `(1, 1)` in `(0, ∞) × (ℝ \ {0})`.
- **Formalized statement**: `pointKernelG1` in [`PointInteractionKernel.lean`](Papers/arxiv_2203_10055/PointInteractionKernel.lean) uses `exp(-(|x| + z)^2 / (4 i t))`, agreeing with `Eq_G_point` on `ℝ \ {0}` and satisfying the free Schrödinger equation, initial-value vanishing, and reduced-kernel bounds on `S_{π/4}` in Proposition 5.3.

## Source & Attribution

- **Title**: *Time evolution of superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$*
- **Author(s)**: Peter Schlosser
- **Copyright**: Copyright © 2022 Peter Schlosser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10055 (`arXiv:2203.10055v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, propositions, theorems, corollaries, remarks, and explicit Schrödinger Green's function examples in `arXiv:2203.10055v1` (`main.tex`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

General complex right-half-plane asymptotics and global bounds for the Hankel functions (`Complex.hankelH2`, `Complex.hankelH1`) and Bessel functions of the first kind (`Complex.besselJ`) — used in Subsections 5.1 and 5.2 in place of external Abramowitz–Stegun citations — are proved unconditionally under standard Lean axioms in the reusable library modules `PaperLib/Analysis/CylinderFunction/ComplexLargeArg.lean` and `PaperLib/Analysis/CylinderFunction/HalfPlaneBounds.lean`.

Three statement/display discrepancies in `arXiv:2203.10055v1` are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes` (`Eq_Transmission_R0`/`Eq_Psi_transmission`, the Case I weight signs in Section 5.2, and the exponential sign in `Eq_G1`). In addition, the introductory binomial coefficient in `Eq_Example_coefficients` (`main.tex:75`) prints `\binom{n}{m}` with an unbound `m` for `j`; `aharonovBerryCoeff` uses `Nat.choose n j`.

## Module Map

- [`Papers/arxiv_2203_10055.lean`](Papers/arxiv_2203_10055/): root export module (`Papers.arxiv_2203_10055`).
- [`Defs.lean`](Papers/arxiv_2203_10055/Defs.lean): sectors `S_α^+`, `S_α`, `D_{α,h}`, local absolute continuity spaces `AC(I)`, `AC(ℝ \ {0})`, `AC_{1,2}`, transmission conditions, Green's function assumptions (Assumption 3.1), exponential-growth entire spaces `𝒜_q(ℂ)` (Definition 3.2), wave functions, supershift (`AdmitsSupershift`, Definition 4.1), and the Aharonov–Berry sequence.
- [`Fresnel.lean`](Papers/arxiv_2203_10055/Fresnel.lean): sector Fresnel integrals and Gaussian-damped contour rotation (Proposition 2.1, Corollary 2.2).
- [`GreensFresnelRep.lean`](Papers/arxiv_2203_10055/GreensFresnelRep.lean): Step 1 contour-rotated representation, linearity on `𝒜_q(ℂ)`, and kernel-derivative domination.
- [`GreensCore.lean`](Papers/arxiv_2203_10055/GreensCore.lean): Step 2 `AC_{1,2}` regularity and almost-everywhere Schrödinger PDE for `waveFunction G F`.
- [`GreensTransmission.lean`](Papers/arxiv_2203_10055/GreensTransmission.lean): damped Fresnel identities and Step 3 transmission condition across `x = 0±`.
- [`GreensSolver.lean`](Papers/arxiv_2203_10055/GreensSolver.lean): Steps 4–5 initial condition and continuous dependence, Theorem 3.3 (`thm_greensFunction_cauchy`), and counterexample `exists_counterexample_transmissionLiteralTypo`.
- [`EasyInitialCondition.lean`](Papers/arxiv_2203_10055/EasyInitialCondition.lean): extended-sector initial limit `cor_easy_greens_initial` and Corollary 3.4 (`cor_greensFunction_easy_cauchy`).
- [`CentrifugalKernel.lean`](Papers/arxiv_2203_10055/CentrifugalKernel.lean), [`CentrifugalFresnel.lean`](Papers/arxiv_2203_10055/CentrifugalFresnel.lean), [`CentrifugalExamples.lean`](Papers/arxiv_2203_10055/CentrifugalExamples.lean): unified cylinder-function Green's framework, Fresnel cosine integration by parts, and Propositions 5.1–5.2 (`prop_centrifugal_hankel_easyGreensAssumptions`, `prop_centrifugal_bessel_greensAssumptions`).
- [`PointInteractionKernel.lean`](Papers/arxiv_2203_10055/PointInteractionKernel.lean), [`PointInteractionModel.lean`](Papers/arxiv_2203_10055/PointInteractionModel.lean), [`PointInteractions.lean`](Papers/arxiv_2203_10055/PointInteractions.lean): scaled complementary error-function kernels, unitary `2 × 2` interface matrices, Proposition 5.3 (`prop_point_interaction_greensAssumptions`), and counterexamples `not_schrodinger_pointKernelG1LiteralTypo` and `not_satisfiesTransmission_pointInteractionGreenLiteralTypo`.
- [`Supershift.lean`](Papers/arxiv_2203_10055/Supershift.lean): Aharonov–Berry `𝒜_1(ℂ)` convergence (`tendsto_aharonovBerrySeq_in_expGrowthEntire`), Remark 4.2, Theorem 4.3 (`thm_supershift_property`, `cor_supershift_property_easy`), Remark 4.4 (`remark_supershift_time_persistence`), Theorem 4.5 (`thm_supershift_analyticity`), and concrete joint-hypothesis non-vacuity witnesses (`witness_cauchy_centrifugalBessel`, `witness_easy_cauchy_centrifugalHankel`, `witness_supershift_and_analyticity_centrifugal`, `witness_cauchy_pointInteraction`).
- Reusable upstream cylinder-function library modules (under standard Lean axioms): [`PaperLib/Analysis/CylinderFunction/ComplexLargeArg.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CylinderFunction/ComplexLargeArg.lean) and [`PaperLib/Analysis/CylinderFunction/HalfPlaneBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CylinderFunction/HalfPlaneBounds.lean).

## Formalized Results

| Paper item | Location (`main.tex`) | Lean declaration(s) |
|:--- |:--- |:--- |
| Aharonov–Berry sequence (`Eq_Example`, `Eq_Example_coefficients`, `Eq_Example_convergence_formal`) | 70–81 | `aharonovBerrySeq_eq_sum`, `aharonovBerryFreq_mem_Icc`, `tendsto_aharonovBerrySeq_in_expGrowthEntire` |
| Proposition 2.1 (`prop_Fresnel_integral`) | 128–162 | `prop_fresnel_integral`, `fresnel_integral_pos_without_limit` |
| Corollary 2.2 (`cor_Fresnel_integral`) | 242–279 | `cor_fresnel_integral`, `fresnel_integral_doubleSector_without_limit` |
| `AC(I)`, `AC(ℝ \ {0})`, `AC_{1,2}`, Cauchy problem (`Eq_Psi_Cauchy`) | 287–306 | `IsLocallyACOn`, `isLocallyACOn_iff_exists_locallyIntegrableOn`, `IsLocallyACPunctured`, `MemAC12`, `SatisfiesTransmission`, `IsSchrodingerSolution` |
| Assumption 3.1 (`ass_Greensfunction`) | 315–360 | `SatisfiesGreensCoreOn`, `SatisfiesGreensAssumptions` |
| Definition 3.2 (`defi_Ap`) | 368–377 | `expGrowthEntireSpace`, `TendstoInExpGrowthEntire` |
| Theorem 3.3 (`satz_Greensfunction`) | 379–389 | `thm_greensFunction_cauchy` |
| Corollary 3.4 (`cor_Greensfunction`) | 419–430 | `SatisfiesEasyGreensAssumptionsAt`, `SatisfiesEasyGreensAssumptions`, `cor_easy_greens_initial`, `cor_greensFunction_easy_cauchy` |
| Definition 4.1 (`defi_Supershift`) | 743–758 | `supershiftCombo`, `AdmitsSupershift` |
| Remark 4.2 | 766–768 | `remark_aharonovBerry_admitsSupershift` |
| Theorem 4.3 (`satz_Supershift_property`) | 776–790 | `thm_supershift_property`, `cor_supershift_property_easy` |
| Remark 4.4 (`bem_Supershift`) | 794–796 | `remark_supershift_time_persistence` |
| Theorem 4.5 (`satz_Analyticity`) | 809–823 | `thm_supershift_analyticity_of_core`, `thm_supershift_analyticity` |
| Proposition 5.1 (`prop_Example_centrifugal_Hankel`) | 857–863 | `centrifugalHankelGreen`, `prop_centrifugal_hankel_easyGreensAssumptionsAt`, `prop_centrifugal_hankel_easyGreensAssumptions` |
| Proposition 5.2 (`prop_Example_centrifugal_Bessel`) | 865–871 | `centrifugalBesselGreen`, `prop_centrifugal_bessel_greensAssumptions` |
| Proposition 5.3 (`sec_Arbitrary_point_interactions`) | 1036–1080 | `unitaryPointMatrix`, `pointInteractionGreen`, `prop_point_interaction_greensAssumptions` |
