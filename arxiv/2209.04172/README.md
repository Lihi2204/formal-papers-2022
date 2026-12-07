# Formalization of *Constellations on the Sphere with Efficient Encoding-Decoding for Noncoherent Communications* (`arXiv:2209.04172v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Statement Discrepancy in Section 3.4, Lemma 3

- **Source location**: Section 3.4, Lemma 3 (`section3.tex`, `arXiv:2209.04172v1`, lines 86–102).
- **Compiled source statement**: For the mapping
  $$\Theta : \mathbb{C}^{(T-M) \times M} \to \{\mathbf{W} \in \mathbb{C}^{(T-M) \times M} : \|\mathbf{W}\|_{\mathrm{op}} < 1\}, \qquad \Theta(\mathbf{A}) = \mathbf{A}(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-1/2}$$
  with inverse $\Theta^{-1}(\mathbf{W}) = \mathbf{W}(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-1/2}$, the lemma statement writes that the real Jacobian of $\Theta$ equals
  $$\det(\mathbf{I}_M + \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-T}.$$
- **Mathematical discrepancy and amended statement**: As derived in Appendix B (`appendix4.tex`, line 62) and applied in Proposition 1 (`section3.tex`, line 113), the real Jacobian determinant of $\Theta$ at $\mathbf{A}$ is
  $$|\det D\Theta(\mathbf{A})| = \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T} = \det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{T},$$
  whereas $\det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-T} = \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{T}$ is the real Jacobian determinant of the inverse map $\Theta^{-1}$ at $\mathbf{W} = \Theta(\mathbf{A})$.
- **Concrete counterexample (`T = 2`, `M = 1`, `A = I₁`)**: Taking $T = 2$, $M = 1$, and $\mathbf{A} = \mathbf{I}_1 \in \mathbb{C}^{1 \times 1}$ gives $\mathbf{I}_1 + \mathbf{A}^{\mathrm{H}}\mathbf{A} = [2]$, so the true Jacobian determinant is
  $$|\det D\Theta(\mathbf{I}_1)| = \det([2])^{-2} = \frac{1}{4},$$
  while $\mathbf{W} = \Theta(\mathbf{I}_1) = [1/\sqrt{2}]$ satisfies $\mathbf{I}_1 + \mathbf{W}^{\mathrm{H}}\mathbf{W} = [3/2]$, giving
  $$\det(\mathbf{I}_1 + \mathbf{W}^{\mathrm{H}}\mathbf{W})^{-2} = \left(\frac{3}{2}\right)^{-2} = \frac{4}{9} \neq \frac{1}{4}.$$
- **Formalization**:
  - Counterexample: `Papers.arxiv_2209_04172.erratum_lem_otrojacobian_counterexample` (`Papers/arxiv_2209_04172/MappingTheta3.lean`).
  - Repaired Jacobian theorems: `absDet_fderiv_thetaMatrix_general`, `absDet_fderiv_thetaMatrix`, `absDet_fderiv_thetaMatrix_eq_one_sub`, and `absDet_fderiv_thetaMatrixInv` (`Papers/arxiv_2209_04172/MappingTheta3.lean`).

## Source & Attribution

- **Title**: *Constellations on the Sphere with Efficient Encoding-Decoding for Noncoherent Communications*
- **Author(s)**: Diego Cuevas, Javier Álvarez-Vizoso, Carlos Beltrán, Ignacio Santamaría, Vít Tuček, Gunnar Peters (arXiv metadata entry: Javier Álvarez-Vizoso, Carlos Beltrán, Ignacio Santamaria, Vit Tucek, Gunnar Peters)
- **Copyright**: Copyright © 2022 Diego Cuevas, Javier Álvarez-Vizoso, Carlos Beltrán, Ignacio Santamaría, Vít Tuček, Gunnar Peters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.04172 (`arXiv:2209.04172v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical theory
and algorithms in Diego Cuevas, Javier Álvarez-Vizoso, Carlos Beltrán, Ignacio Santamaría, Vít
Tuček, and Gunnar Peters, *"Constellations on the Sphere with Efficient Encoding-Decoding for
Noncoherent Communications"* (`arXiv:2209.04172v1`), proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All declarations live strictly inside `namespace Papers.arxiv_2209_04172` and are stated on the
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for finite complex Grassmannians
(`TauCeti.finiteGrassmannian ℂ M T`), chordal distance (`TauCeti.finiteGrassmannian.chordalDist`),
complex projective spaces (`ℙ ℂ (Fin T → ℂ)`), proper complex Gaussian distributions
(`TauCeti.Probability.properComplexGaussianMeasure`), uniform ball and interval measures
(`TauCeti.Probability.uniformBallMeasure`, `TauCeti.Probability.uniformMeasure`), chi-squared and
beta laws (`TauCeti.Probability.chiSquaredMeasure`, `ProbabilityTheory.betaMeasure`), and lower
incomplete gamma functions (`TauCeti.lowerIncompleteGamma`).

### Formalized Scope

1. **System Model & Noncoherent ML Detection (Section 2)**:
   - Noiseless SIMO block-fading channel $\mathbf{Y} = \mathbf{x}\mathbf{h}^{\mathrm{T}}$,
     rank-`1` subspace invariance, unit-modulus phase invariance, chordal-distance equivalence for
     $N = 1$, and exact noiseless ML optimality.
2. **Grass-Lattice Mapping Properties & Component Maps (Section 3, Appendices A–C)**:
   - **Overview Properties (1)–(3)** (Section 3.1): open image $\vartheta(\mathcal{I}) = \{L \in
     \mathbb{G}(1, \mathbb{C}^T): \exists \mathbf{v} \in L, v_0 \neq 0\}$ with zero-measure
     complement, global $C^\infty$ diffeomorphism between $\mathcal{I} = (0, 1)^{2(T-1)}$ and
     $\vartheta(\mathcal{I})$, constant Euclidean Jacobian $\pi^{T-1}/\Gamma(T)$ for $\vartheta_2
     \circ \vartheta_1$, and constant Fubini–Study Jacobian $\pi^{T-1}/\Gamma(T)$ for $\vartheta$.
   - **Lemma 1 (Section 3.2)**: inverse transform sampling via $F(t) =
     \frac{1}{\sqrt{\pi}} \int_{-\infty}^t e^{-s^2}\,ds$, establishing that $F^{-1}(a_k),
     F^{-1}(b_k) \sim \mathcal{N}(0, 1/2)$ independently and $z_k = F^{-1}(a_k) + j F^{-1}(b_k)
     \sim \mathcal{CN}(0, 1)$.
   - **Lemma 2 (Section 3.3 & Appendix A)**: ODE characterization and uniqueness
     $f_d(t)^{2d-1}(f_d(t) + t f_d'(t)) = e^{-t^2}/\Gamma(d+1)$ with $\lim_{t\to\infty} t f_d(t) = 1$,
     Jacobian $|\det D\vartheta_2(\mathbf{z})| = e^{-\|\mathbf{z}\|_2^2}/\Gamma(T)$, and uniform
     unit-ball distribution of $\mathbf{w} = \vartheta_2(\mathbf{z}) = \mathbf{z} f_{T-1}(\|\mathbf{z}\|_2)$.
   - **Remark 1 (Section 3.3)**: $2\|\mathbf{z}\|_2^2 \sim \chi^2_{2(T-1)}$, chi-squared CDF
     representation of $\vartheta_2$, $\|\mathbf{w}\|_2^2 \sim \mathrm{Beta}(T-1, 1)$, and lower
     incomplete gamma identity $\int_0^{t^2} s^{T-2} e^{-s}\,ds = \gamma(T-1, t^2)$.
   - **Lemma 3 (Section 3.4 & Appendix B, repaired)**: global bijection
     $\Theta(\mathbf{A}) = \mathbf{A}(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-1/2}$,
     unitary equivariance, $C^\infty$ regularity, exact Jacobian $|\det D\Theta(\mathbf{A})| =
     \det(\mathbf{I}_M + \mathbf{A}^{\mathrm{H}}\mathbf{A})^{-T} =
     \det(\mathbf{I}_M - \mathbf{W}^{\mathrm{H}}\mathbf{W})^T$, and an explicit counterexample
     at $T = 2, M = 1, \mathbf{A} = \mathbf{I}_1$ to the sign/inversion typo in the preprint's
     lemma statement (see `## Formalization Notes`).
   - **Proposition 1, Corollary 1, and Lemma 4 (Section 3.4)**: change-of-variables integral
     identities over $\mathbb{C}^{(T-M)\times M}$, $\mathbb{B}_{\mathrm{op}}$, and
     $\mathbb{G}(M, \mathbb{C}^T)$ via the intrinsic affine-chart Riemannian volume measure and
     unique $U(T)$-invariant Haar measure, and rank-`1` measure preservation of $\vartheta_3$.
   - **Theorem 1 (Section 3.5 & Appendix C)**: measure preservation and integral
     change-of-variables identity for $\vartheta = \vartheta_3 \circ \vartheta_2 \circ
     \vartheta_1: \mathcal{I} \to \mathbb{G}(1, \mathbb{C}^T)$ alongside closed-form Grassmannian
     volume $\mathrm{Vol}(\mathbb{G}(1, \mathbb{C}^T)) = \pi^{T-1}/\Gamma(T)$.
3. **Encoding, Hopf Map, Decoders & Performance Analysis (Sections 4–5)**:
   - Discretized lattice $\hat{x}_p = \alpha + p\frac{1-2\alpha}{2^B-1}$ ($0 \le p \le 2^B-1$),
     constellation cardinality $|\mathcal{C}| = 2^{2B(T-1)}$, spectral efficiency
     $R = \frac{2B(T-1)}{T} = 2B(1 - 1/T)$, and $T = 2$ Hopf map into $\mathbb{S}^2$.
   - Single-antenna ($N = 1$) decoder: chordal-distance minimization and uniqueness of Step 1,
     root uniqueness and strict monotonicity of $s f_{T-1}(s) = \|\mathbf{w}\|_2$ in Step 2,
     Voronoi optimality of Step 4, and exact noiseless recovery.
   - Multi-antenna ($N > 1$) decoder: Eckart–Young best rank-`1` Frobenius approximation,
     Rayleigh-quotient characterization, and exact noiseless MIMO recovery.
   - Minimum chordal distance $d_{\min}(\alpha) > 0$ for $0 < \alpha < 1/2$ and coherent pilot
     baseline $\mathbf{x}_{\mathrm{coh}} = [1, x_d]^{\mathrm{T}}/\sqrt{2}$ with unit average
     transmit power $\mathbb{E}[\|\mathbf{x}_{\mathrm{coh}}\|_2^2] = 1$.

Numerical Monte Carlo simulation plots in Section 5 (Figs. 2–9) are empirical experiments outside
formal theorem scope, and the uncompiled draft file `appendix2.tex` is excluded.

## Module & Section Correspondence

| Source Section / Item | Module | Key Declarations |
|:--- |:--- |:--- |
| Definitions & maps ($\vartheta_1, \vartheta_2, \vartheta_3, \Theta, \vartheta$, channel, decoders) | `Defs.lean` | `hypercubeOpen`, `hypercubeMeasure`, `gaussianHalfCdf`, `gaussianHalfInv`, `vartheta1`, `fRadial`, `vartheta2`, `thetaMatrix`, `thetaMatrixInv`, `grassmannianHaarMeasure`, `ballToGrassmannian`, `grassmannianVolumeMeasure`, `vartheta3`, `codewordVec`, `vartheta`, `simoReceivedSignal`, `mlMetric`, `latticePoint`, `grassLatticeCodebook`, `hopfMap`, `decodeSIMO`, `decodeMIMO` |
| Sec. 3.2, Lemma 1 | `MappingTheta1.lean` | `gaussianHalfInv_gaussianHalfCdf`, `gaussianHalfCdf_gaussianHalfInv`, `hasDerivAt_gaussianHalfInv`, `map_gaussianHalfInv_uniformMeasure`, `map_vartheta1_hypercubeMeasure`, `measurePreserving_vartheta1`, `lemma_twofold_component`, `lemma_twofold` |
| Sec. 3.3, Lemma 2, Remark 1, App. A | `MappingTheta2.lean` | `fRadial_eq_paper_formula`, `fRadial_ode`, `fRadial_ode_unique`, `fRadial_ode_unique_of_continuousAt`, `absDet_fderiv_vartheta2`, `map_vartheta2_properComplexGaussianMeasure`, `lemma_pointsunitball`, `hasLaw_two_mul_norm_sq_properComplexGaussian`, `vartheta2_eq_chiSquared_cdf_smul`, `map_norm_sq_unitBallMeasure`, `integral_rpow_mul_exp_neg_eq_lowerIncompleteGamma` |
| Sec. 3.4, Cayley-type matrix map $\Theta$ & regularity | `ThetaMatrix.lean` | `posDef_one_add_mul_conjTranspose_self`, `matRpow_mul_self_eq_one_add`, `thetaMatrix_mem_opUnitBall`, `thetaMatrixInv_thetaMatrix`, `thetaMatrix_thetaMatrixInv`, `thetaMatrix_unitary_equivariant`, `contDiff_thetaMatrix`, `contDiffOn_thetaMatrixInv`, `fderiv_thetaMatrix_rectDiag` |
| Sec. 3.4, Lemma 3 (repaired), Prop. 1, App. B | `MappingTheta3.lean` | `absDet_fderiv_thetaMatrix_general`, `absDet_fderiv_thetaMatrix`, `absDet_fderiv_thetaMatrix_eq_one_sub`, `absDet_fderiv_thetaMatrixInv`, `integral_thetaMatrix_eq`, `integral_thetaMatrix_complex_eq`, `lintegral_thetaMatrix_eq`, `erratum_lem_otrojacobian_counterexample` |
| Sec. 3.4, $U(T)$-Haar uniqueness & Möbius Jacobian | `GrassmannianMeasure.lean` | `isProbabilityMeasure_grassmannianHaarMeasure`, `map_smul_grassmannianHaarMeasure`, `eq_grassmannianHaarMeasure_of_smulInvariant`, `map_ballToGrassmannian_matrixLebesgueMeasure`, `map_smul_grassmannianVolumeMeasure` |
| Sec. 3.4, Cor. 1 & Lemma 4 | `BallToGrassmannian.lean` | `grassmannianVolumeMeasure_eq_smul_haar`, `measurePreserving_ballToGrassmannian`, `integral_grassmannianVolumeMeasure_eq_ballToGrassmannian`, `integral_grassmannianHaarMeasure_eq_ballToGrassmannian`, `grassmannianVolumeMeasure_univ_eq`, `ballToGrassmannian_one_eq_vartheta3`, `continuous_vartheta3`, `measurePreserving_vartheta3`, `hasLaw_vartheta3_unitBallMeasure`, `integral_vartheta3_eq` |
| Sec. 2, Sec. 4 lattice, cardinality, rate & Hopf map | `EncodingDecoding.lean` | `simoReceivedSignal_noiseless`, `isMLCodeword_iff_min_chordalDist`, `isMLCodeword_noiseless`, `ncard_grassLatticeCodebook`, `spectralEfficiency_eq`, `logb_ncard_grassLatticeCodebook_div`, `norm_hopfMap`, `hopfMap_surjective`, `hopfMap_codewordVec_two` |
| Sec. 4 ($N=1$ & $N>1$ decoders), Sec. 5.2–5.3 (`minChordalDist`, `coherentPilotSignal`) | `GrassLatticeDecoders.lean` | `decodeUnitBall_chordalDist_le`, `decodeUnitBall_chordalDist_eq_iff`, `existsUnique_nonneg_mul_fRadial`, `abs_sub_nearestLatticePoint_le`, `decodeSIMO_smul_codewordVec`, `eckartYoung_rankOne_frobenius`, `mlMetric_le_leadingLeftSingularVec`, `decodeMIMO_noiseless`, `minChordalDist_pos`, `integral_euclidNormSq_coherentPilotSignal` |
| Sec. 3.1 Properties (1)–(3), Sec. 3.5 Theorem 1, App. C | `MainTheorem.lean` | `mem_image_vartheta_iff`, `isOpen_image_vartheta`, `grassmannianHaarMeasure_compl_image_vartheta`, `varthetaInv_vartheta`, `vartheta_varthetaInv`, `contMDiffOn_vartheta`, `contMDiffOn_varthetaInv`, `absDet_fderiv_vartheta2_comp_vartheta1`, `fubiniStudyJacobian_vartheta_eq_const`, `measurePreserving_vartheta`, `theorem_genproj_iid`, `theorem_genproj`, `theorem_genproj_volume_form` |
