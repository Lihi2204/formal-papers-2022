# Formalization of *Computing the theta function* (`arXiv:2208.05405`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Alexander Barvinok, *Computing the theta function*
(`arXiv:2208.05405`, June 4, 2023 manuscript), covering Sections 1–8. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
custom axioms.

## Formalization Notes

Paper: Alexander Barvinok, *Computing the theta function*, `arXiv:2208.05405` (June 4, 2023).

### 1. Missing Exponent `2` on `(1 - e^{-s})` in Section 7.3 Input (`main.tex:654`)

### Location in Source

In Section 7.3 (*Algorithm for sampling from the discrete Gaussian distribution*, **Input**,
`main.tex:651-656`), the eigenvalue lower bound on the Gram matrix $B$ of the lattice basis
$u_1, \dots, u_n$ is written as

$$\lambda_{\min} \ge \pi^2 \left(s + \frac{e^s}{4}\bigl(1 - e^{-s}\bigr)\bigl(1 - e^{-2s}\bigr)\right)^{-1}
  \quad \text{and} \quad \lambda_{\max} \le \pi^2 s^{-1}$$

for some $s \ge 1$. Comparing with equation `(2.1.3)` (`main.tex:101`) and the summary of discrete
Gaussian sampling in Section 2.4 (`main.tex:162`, which explicitly refers to `(2.1.3)`), the factor
$\bigl(1 - e^{-s}\bigr)$ in `main.tex:654` omits the exponent $2$: equation `(2.1.3)` requires

$$\lambda_{\min} \ge \pi^2 \left(s + \frac{e^s}{4}\bigl(1 - e^{-s}\bigr)^2\bigl(1 - e^{-2s}\bigr)\right)^{-1}.$$

### Why the Literal Inequality in `main.tex:654` Fails

Step $k$ of the algorithm (`main.tex:677`) approximates the shifted theta values
$\Theta_{\Lambda_\alpha}(v_\alpha) = \Theta(B^{(k)}, y)$ by applying Bellman–Sherman reciprocity
`(1.1.4)` together with the log-concave integration algorithm of Section 3.2 to the dual matrix
$\widetilde{B}^{(k)} = \pi^2 (B^{(k)})^{-1}$. Log-concavity of the Section 3.2 integrand across
arbitrary phase shifts $b = 2\pi y \in \mathbb{R}^n$ requires Theorem 3.1(2), whose operator-norm
threshold corresponds precisely to the squared factor $(1 - e^{-s})^2$ in `(2.1.1)` and `(2.1.3)`
(derived via Lemma 4.3, where $\max_\theta |g''(\theta)| = \frac{2q}{(1-q)^2}$ is achieved at
$\cos\theta = -1$, i.e., $\theta = \pi$, corresponding to half-integer shift $y_1 = 1/2$).

Because $0 < 1 - e^{-s} < 1$ for every $s \ge 1$, we have $(1 - e^{-s})^2 < 1 - e^{-s}$, so the
literal lower bound on $\lambda_{\min}$ in `main.tex:654` is strictly smaller than `(2.1.3)`. At
$s = 1$ in any dimension $n = m + 1 \ge 1$, taking the scalar matrix
$B = \lambda_0 I$ with

$$\lambda_0 = \pi^2 \left(1 + \frac{e}{4}(1 - e^{-1})(1 - e^{-2})\right)^{-1}$$

satisfies all literal input conditions of `main.tex:652-656`, yet:

1. $\widetilde{B} = \pi^2 B^{-1} = \bigl(1 + \frac{e}{4}(1 - e^{-1})(1 - e^{-2})\bigr) I$ violates
   the direct log-concavity range `(2.1.1)` (`¬ InDirectThetaRange 1 (π^2 • B⁻¹)`), and $B$
   violates `(2.1.3)` (`¬ InReciprocalThetaRange 1 B`);
2. At the shift $y = \frac{1}{2} e_0$ ($b = 2\pi y = \pi e_0$), for **every** truncation cutoff
   $K \ge 1$, the log-integrand
   $\ln \widehat{G}_K(t) = \ln \bigl(\mathrm{truncLogConcaveIntegrand}\; A\; (2\pi y)\; 1\; K\; t\bigr)$
   of Algorithm 3.2 is strictly convex near $t = 0$ along the first column of $A$ and hence is
   **not concave** on $\mathbb{R}^{m+1}$.

### Formalization in Lean 4

- **Counterexample & Non-Vacuity (proved under standard Lean axioms, zero custom axioms)**:
  - `Papers.arxiv_2208_05405.sec73_input_missing_square_counterexample`
    (`Papers/arxiv_2208_05405/DiscreteGaussianSlices.lean`)
  - `Papers.arxiv_2208_05405.sec73_counterexample_witness`
    (`Papers/arxiv_2208_05405/DiscreteGaussianSlices.lean`)
- **Sharp Repaired Theorem**:
  - `Papers.arxiv_2208_05405.theorem_7_4`
    (`Papers/arxiv_2208_05405/DiscreteGaussianSampling.lean`) restores the squared factor
    $(1 - e^{-s})^2$ from `(2.1.3)` (`Real.pi ^ 2 * (directThetaUpper s)⁻¹ ≤ lamMin` and
    `lamMax ≤ Real.pi ^ 2 * s⁻¹`), under which Lemma 7.2(4) preserves `InReciprocalThetaRange s` across
    all sub-bases $u_1, \dots, u_{n-k+1}$ and Theorem 7.4 holds in full.

## Source & Attribution

- **Title**: *Computing the theta function*
- **Author(s)**: Alexander Barvinok
- **Copyright**: Copyright © 2023 Alexander Barvinok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.05405 (`arXiv:2208.05405v2`); arXiv math.NA (June 4, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

### Reusable `PaperLib` Foundations

- `PaperLib/NumberTheory/GeometryOfNumbers/LatticeTheta.lean`: Multivariate
  Bellman–Sherman theta reciprocity for positive-definite real symmetric matrices, Euclidean
  `ℤ`-lattice shifted Gaussian theta series `ZLattice.shiftedTheta`, superlattice coset
  decompositions, and the Banaszczyk–Aharonov–Regev shifted theta inequalities.
- `PaperLib/Geometry/IsotropicConvex/GaussianSandwiched.lean`: Positive log-concave
  densities uniformly sandwiched around the standard Gaussian (`IsGaussianSandwichedLogConcave`),
  Lebesgue integrability, strict integral positivity, and closure under linear isometries.
- `PaperLib/Geometry/IsotropicConvex/LogConcaveIntegration.lean`: Proved Lovász–Vempala
  randomized log-concave integration theorem
  `MeasureTheory.lovasz_vempala_logConcave_integration`, coordinate-free transfer
  (`exists_logConcave_integration`), and median-of-$(2r + 1)$ confidence amplification
  (`exists_amplified_logConcave_integration`), all proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

### Paper Modules (`Papers/arxiv_2208_05405/`)

- `Papers/arxiv_2208_05405/Defs.lean`: Standard integer lattice `stdZLattice`, quadratic forms
  `quadForm`, Loewner ordering `loewnerLE`, spectral ranges `InDirectThetaRange` `(2.1.1)`,
  `InSimpleDirectThetaRange` `(2.1.2)`, `InReciprocalThetaRange` `(2.1.3)`,
  `InSimpleReciprocalThetaRange` `(2.1.4)`, Loewner inversion duality, and Jacobi cosine factors.
- `Papers/arxiv_2208_05405/IntegralRepresentation.lean`: Jacobi triple product
  (`jacobiTripleProduct_1d`, `jacobiTripleProduct_nfold`), Theorem 3.1(1) integral representation
  (`ofReal_thetaIntegrand_integral_eq_posDefThetaChar`, `thetaIntegrand_integral_eq_posDefThetaChar`),
  Lemma 4.3 (`deriv2_log_one_add_two_mul_q_cos_add_sq_le`), and Theorem 3.1(2) log-concavity
  (`concaveOn_log_truncLogConcaveIntegrand_of_opNorm_le`,
  `concaveOn_log_fullLogConcaveIntegrand_of_opNorm_le`).
- `Papers/arxiv_2208_05405/MainAlgorithm.lean`: Gram covolume identity and shortest nonzero lattice
  vector attainment (Section 1.2), spectral square-root factorization `thetaFactorMatrix` and
  product truncation tail estimates (Section 3.2), Theorem 3.3 direct FPRAS (`theorem_3_3`,
  `theorem_3_3_amplified`), Section 2.1 reciprocal FPRAS (`reciprocal_theta_fpras`,
  `reciprocal_theta_fpras_amplified`), and Section 2.2 algorithmic subspace theta approximation
  (`subspace_theta_fpras_asymptotic`).
- `Papers/arxiv_2208_05405/SubspacePoints.lean`: Kernel subspace `kerSubspace`, kernel lattice
  `kerLattice`, Lemma 5.3 (`opNorm_inv_le_infDist_kerSubspace`), Lemma 5.4
  (`posDefTheta_smul_one_le`, `tsum_exp_neg_mul_norm_zVec_sq_ge_le`), Theorem 5.1
  (`abs_posDefTheta_sub_shiftedTheta_kerLattice_le`), Example 5.2, and Section 5.5 separation
  theorems (`tendsto_shiftedTheta_kerLattice_one_of_no_short_vec`,
  `exp_le_shiftedTheta_kerLattice_of_coordSubspace`).
- `Papers/arxiv_2208_05405/DistanceToLattice.lean`: Lemma 6.3 (`lemma_6_3`), Theorem 6.1 and
  Section 2.3 dual / `q`-ary specializations (`theorem_6_1`, `shiftedTheta_div_posDefTheta_le`,
  `exp_le_shiftedTheta_div_posDefTheta`, `theorem_6_1_dual`, `theorem_6_1_qary`), and Example 6.2
  (`superLatticeOfBasis`, `covolume_superLatticeOfBasis`, `example_6_2_negligible_covolume`,
  `example_6_2_inSimpleReciprocalThetaRange`, `example_6_2_nonsmooth_necessity`).
- `Papers/arxiv_2208_05405/DiscreteGaussianSlices.lean`: Total variation distance `pmfTVDist` and
  monadic chain rule, `latticeDiscreteGaussianPMF` `(1.2.2)` / `(7.1.1)`, coordinate
  characterization `(7.1.2)`, inequality `(7.1.3)`, affine hyperplane slices and orthogonal
  projections, Lemma 7.2(1)–(4), and the Section 7.3 Input missing-square counterexample.
- `Papers/arxiv_2208_05405/DiscreteGaussianStepZero.lean`: Initial coordinate-window cutoff
  `samplerCutoff`, logarithmic bound `samplerCutoff_le`, union tail inequality
  `step_0_tail_bound`, and Schur-complement Gaussian slice factorization.
- `Papers/arxiv_2208_05405/DiscreteGaussianSampling.lean`: Constructive coordinate-slicing discrete
  Gaussian sampler (`blackBoxGaussianSamplerWithCost`, `discreteGaussianSamplerWithCost`),
  Section 2.4 black-box reduction (`discrete_gaussian_sampling_of_theta_oracle`), and repaired
  Theorem 7.4 (`theorem_7_4`).
- `Papers/arxiv_2208_05405/SmoothRange.lean`: Theorem 8.1(1)–(3) (`theorem_8_1_part1`,
  `theorem_8_1_part2`, `theorem_8_1_part3`), Algorithm 8.2 deterministic FPTAS
  (`smooth_fptas_direct`, `smooth_fptas_reciprocal`), and Remark 2.1.5 asymptotics and Gaussian
  integral identity (`smooth_asymptotic_direct`, `smooth_asymptotic_reciprocal`,
  `integral_exp_neg_quadForm_sub`).

## Source-to-Lean Correspondence

| Paper Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| `(1.1.1)`–`(1.1.4)` Theta series & reciprocity | `Matrix.posDefTheta`, `Matrix.posDefThetaShift`, `Matrix.posDefThetaChar`, `Matrix.posDefThetaShift_eq_pi_pow_div_sqrt_det_mul_re_posDefThetaChar` | `LatticeTheta.lean` |
| Section 1.2 Covolume, $\lambda(\Lambda)$, `(1.2.2)` | `covolume_eq_sqrt_det_gram`, `exists_min_norm_nonzero_mem`, `latticeDiscreteGaussianPMF` | `MainAlgorithm.lean`, `DiscreteGaussianSlices.lean` |
| `(2.1.1)`–`(2.1.4)` Spectral ranges & Section 2.1 FPRAS | `InDirectThetaRange`, `InSimpleDirectThetaRange`, `InReciprocalThetaRange`, `InSimpleReciprocalThetaRange`, `reciprocal_theta_fpras` | `Defs.lean`, `MainAlgorithm.lean` |
| Remark 2.1.5 Smooth asymptotics & Gaussian integral | `smooth_asymptotic_direct`, `smooth_asymptotic_reciprocal`, `integral_exp_neg_quadForm_sub` | `SmoothRange.lean` |
| Section 2.2 Subspace theta FPRAS | `subspace_theta_fpras_asymptotic` | `MainAlgorithm.lean` |
| `(2.3.1)` & Section 2.3 Dual / `q`-ary distance bounds | `theorem_6_1`, `theorem_6_1_dual`, `theorem_6_1_qary` | `DistanceToLattice.lean` |
| Section 2.4 Black-box discrete Gaussian sampling | `blackBoxGaussianSamplerWithCost`, `discrete_gaussian_sampling_of_theta_oracle` | `DiscreteGaussianSampling.lean` |
| Theorem 3.1(1)–(2) Integral formula & log-concavity | `ofReal_thetaIntegrand_integral_eq_posDefThetaChar`, `thetaIntegrand_integral_eq_posDefThetaChar`, `concaveOn_log_truncLogConcaveIntegrand_of_opNorm_le`, `concaveOn_log_fullLogConcaveIntegrand_of_opNorm_le` | `IntegralRepresentation.lean` |
| Section 3.2 Factorization & product truncation | `thetaFactorMatrix_spec`, `abs_log_one_add_le_two_mul_abs`, `abs_tsum_log_one_sub_pow_tail_le`, `abs_tsum_log_jacobiCosFactor_tail_le`, `abs_truncThetaIntegral_sub_posDefThetaChar_le` | `MainAlgorithm.lean` |
| Theorem 3.3 Main direct FPRAS | `evalDirectThetaTree`, `theorem_3_3`, `theorem_3_3_amplified` | `MainAlgorithm.lean` |
| Section 4.1 & Lemma 4.3 Jacobi product and second-derivative bound | `jacobiTripleProduct_1d`, `jacobiTripleProduct_nfold`, `deriv2_log_one_add_two_mul_q_cos_add_sq_le` | `IntegralRepresentation.lean` |
| Theorem 5.1, Example 5.2, Lemma 5.3, Lemma 5.4, Section 5.5 | `abs_posDefTheta_sub_shiftedTheta_kerLattice_le`, `tendsto_abs_posDefTheta_sub_shiftedTheta_kerLattice_example52`, `opNorm_inv_le_infDist_kerSubspace`, `posDefTheta_smul_one_le`, `tsum_exp_neg_mul_norm_zVec_sq_ge_le`, `tendsto_shiftedTheta_kerLattice_one_of_no_short_vec`, `exp_le_shiftedTheta_kerLattice_of_coordSubspace` | `SubspacePoints.lean` |
| Theorem 6.1, Example 6.2, Lemma 6.3 | `theorem_6_1`, `lemma_6_3`, `example_6_2_negligible_covolume`, `example_6_2_inSimpleReciprocalThetaRange`, `example_6_2_nonsmooth_necessity` | `DistanceToLattice.lean` |
| `(7.1.2)`, `(7.1.3)`, Lemma 7.2(1)–(4) | `mem_lattice_iff_exists_int_coords`, `shiftedTheta_one_le_zero_and_zero_le_mul_exp_infDist_sq`, `lemma_7_2_part1`, `lemma_7_2_part2`, `lemma_7_2_part3`, `lemma_7_2_part4` | `DiscreteGaussianSlices.lean` |
| Section 7.3 Step 0, missing-square counterexample, Theorem 7.4 | `samplerCutoff`, `step_0_tail_bound`, `sec73_input_missing_square_counterexample`, `discreteGaussianSamplerWithCost`, `theorem_7_4` | `DiscreteGaussianSlices.lean`, `DiscreteGaussianStepZero.lean`, `DiscreteGaussianSampling.lean` |
| Theorem 8.1(1)–(3) & Section 8.2 Deterministic FPTAS | `theorem_8_1_part1`, `theorem_8_1_part2`, `theorem_8_1_part3`, `smooth_fptas_direct`, `smooth_fptas_reciprocal` | `SmoothRange.lean` |
