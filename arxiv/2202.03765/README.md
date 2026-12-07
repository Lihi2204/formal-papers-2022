# Formalization of `arXiv:2202.03765`: *Towards modified bimetric theories within non-product spectral geometry*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2202.03765`, Arkadiusz Bochniak, *"Towards
modified bimetric theories within non-product spectral geometry"*) during formalization in Lean 4,
together with compiling counterexamples and amended formulations.

### 1. Section 2 (Following Eq. (2.1)): Adjoint Property of the Grading $\gamma$ When $\kappa = -1$

- **Source statement** (Section 2, text following Eq. (2.1)): The text requires
  $\gamma^* = \gamma$ together with $\gamma^2 = \kappa = \pm 1$.
- **Note**: On a nontrivial complex inner product space, any Hermitian operator
  ($\gamma^* = \gamma$) satisfies $\gamma^2 = \gamma^* \gamma \ge 0$ and therefore cannot satisfy
  $\gamma^2 = -I$. For $\kappa = 1$, the standard chirality operator $\gamma_1 = \gamma_5$ is
  Hermitian ($\gamma_1^* = \gamma_1$) with $\gamma_1^2 = I_4$; for $\kappa = -1$, multiplying by
  $i$ yields $\gamma_{-1} = i\gamma_5$, which is skew-Hermitian ($\gamma_{-1}^* = -\gamma_{-1}$,
  hence normal and unitary) with $\gamma_{-1}^2 = -I_4$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2202_03765.not_exists_hermitian_sq_eq_neg_one` in
    `Papers/arxiv_2202_03765/DiagonalModel.lean`.
  - Repaired realization: `Papers.arxiv_2202_03765.diracGrading` with
    `diracGrading_one_conjTranspose`, `diracGrading_neg_one_conjTranspose`, and `diracGrading_sq` in
    `Papers/arxiv_2202_03765/DiagonalModel.lean`.

### 2. Section 3, Eqs. (3.1), (3.2), and (3.4)–(3.6): Display Typos in Denominators

- **Source statements** (Section 3, Eqs. (3.1), (3.2), and (3.4)–(3.6)):
  1. **Eq. (3.1)** prints $(\mathfrak{b}_0)^i_{\ i} =
     \frac{a_i^2 b_i^2}{a_i^2(\xi_0^2 + \xi_1^2) + b_i(\xi_2^2 + \xi_3^2)}$ with $b_i$ instead of
     $b_i^2$.
  2. **Eq. (3.2)** prints prefactors $\frac{(b_1 - b_2)^2}{b_1^2 b_1^2}$ and
     $\frac{(a_1 - a_2)^2}{a_1^2 a_1^2}$ instead of $\frac{(b_1 - b_2)^2}{b_1^2 b_2^2}$ and
     $\frac{(a_1 - a_2)^2}{a_1^2 a_2^2}$.
  3. **Eqs. (3.4)–(3.6)** print denominators
     $[a_1^2 \cos^2\varphi (a_1^2 \cos^2\theta + b_1^2 \sin^2\theta) \sin^2\varphi]^2
      [a_2^2 \cos^2\varphi (a_2^2 \cos^2\theta + b_2^2 \sin^2\theta) \sin^2\varphi]^2$
     with spurious $\cos^2\varphi \cdots \sin^2\varphi$ factors (whereas Eq. (3.8) uses the
     uncorrupted denominator $(a_1^2 \cos^2\theta + b_1^2 \sin^2\theta)^2
     (a_2^2 \cos^2\theta + b_2^2 \sin^2\theta)^2$).
- **Formalization**:
  - Disproofs: `Papers.arxiv_2202_03765.not_hopfPrincipalInvEntry_literal_typo`,
    `Papers.arxiv_2202_03765.not_hopfPotential_literal_denom_typo`, and
    `Papers.arxiv_2202_03765.not_hopfPrincipalDet_mul_trace_hopfSphereMap_literal_typo` in
    `Papers/arxiv_2202_03765/HopfReduction.lean`.
  - Amended statements: `hopfPrincipalInvEntry_eq_div`, `hopfPotential_eq_det_trace_integral`,
    `hopfPrincipalDet_mul_trace_hopfSphereMap`, `hopfIntegralCos_eq_hopfSphereMap_integral`, and
    `hopfIntegralSin_eq_hopfSphereMap_integral` in `Papers/arxiv_2202_03765/HopfReduction.lean`.

### 3. Section 3, Eq. (3.7): Symmetry Relations Among $I_{\mu,c}$ and $I_{\mu,s}$

- **Source statement** (Section 3, Eq. (3.7)): Eq. (3.7) states
  $I_{0,c} = I_{1,c} = I_{2,c} = I_{3,c}$, $I_{0,s} = I_{1,s}$, and $I_{2,s} = I_{3,s}$.
- **Note**: In Hopf coordinates, $\xi_0^2, \xi_1^2$ carry $\cos^2\theta$ while
  $\xi_2^2, \xi_3^2$ carry $\sin^2\theta$. Consequently, $I_{0,c} = I_{1,c}$ (integrating
  $\cos^4\theta$) and $I_{2,c} = I_{3,c} = I_{0,s} = I_{1,s}$ (integrating
  $\cos^2\theta \sin^2\theta$), whereas $I_{0,c} \ne I_{2,c}$ in general. At
  $a_1 = a_2 = b_1 = b_2 = 1$, $I_{0,c} = \pi^2 / 3 \ne \pi^2 / 6 = I_{2,c}$. (Eq. (3.8) already
  uses the corrected identities $I_{2,c} = I_{0,s}$ and $I_{3,c} = I_{1,s}$.)
- **Formalization**:
  - Disproof: `Papers.arxiv_2202_03765.not_hopfIntegralCos_zero_eq_two` in
    `Papers/arxiv_2202_03765/HopfReduction.lean`.
  - Amended identities: `hopfIntegralCos_symm`, `hopfIntegralCos_two_three_eq_sin`,
    `hopfIntegralSin_symm`, and `hopfPotential_eq_hopfIntegral` in
    `Papers/arxiv_2202_03765/HopfReduction.lean`.

### 4. Section 3, Eq. (3.12): Missing $2\pi^2$ Factor in the Diagonal Limit

- **Source statement** (Section 3, Eq. (3.12)): Eq. (3.12) states
  $\lim_{b_1 \to b_2 \frac{a_1}{a_2}} \widehat{V}(g_1, g_2) =
  \frac{b_2^2}{a_2^2}(a_1 - a_2)^2(a_1^2 + a_2^2)$.
- **Note**: The overall spherical normalization factor $2\pi^2$ is omitted; the actual
  limit is $2\pi^2 \frac{b_2^2}{a_2^2}(a_1 - a_2)^2(a_1^2 + a_2^2)$ (which matches Eq. (3.13)
  at $x = y = a_1 / a_2$, where $\mathbb{V}(y, y) = (y - 1)^2 (y^2 + 1)$ and
  $2\pi^2 \mathbb{V}(y, y)\sqrt{\det g_2} = 2\pi^2 \frac{b_2^2}{a_2^2}(a_1 - a_2)^2(a_1^2 + a_2^2)$).
  At $(a_1, a_2, b_2) = (2, 1, 1)$, the true limit is $10\pi^2$ rather than $5$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2202_03765.not_tendsto_hopfPotential_diagonal_literal_typo` in
    `Papers/arxiv_2202_03765/HopfPotential.lean`.
  - Repaired limit theorems: `hopfPotential_diagonal_ratio`, `tendsto_hopfPotential_diagonal`,
    and `tendsto_hopfClosedForm_diagonal` in `Papers/arxiv_2202_03765/HopfPotential.lean`.

### 5. Section 4, Eqs. (4.2) and (4.10): Series Factor $(-2)^m$ vs. $(-1)^m$

- **Source statements** (Section 4, Eqs. (4.2) and (4.10)): Eq. (4.2)
  writes $I = \frac{1}{\Omega}\sum_{m \ge 0} (-2)^m \epsilon_{\alpha_1\beta_1}\cdots
  \epsilon_{\alpha_m\beta_m} I^{\alpha_1\beta_1\dots\alpha_m\beta_m}_{4,m}$, and Eq. (4.10)
  writes $+\frac{2\pi^2}{3}\mathrm{tr}(\epsilon^2)$ for the $m = 2$ term.
- **Note**: Because $\frac{1}{1 + x} = \sum_{m \ge 0} (-1)^m x^m$ for $|x| < 1$ (with
  $x = \epsilon_{\alpha\beta}\xi^\alpha\xi^\beta$), the alternating prefactor is $(-1)^m$ rather
  than $(-2)^m$, and the $m = 2$ term is $+\frac{\pi^2}{6}\mathrm{tr}(\epsilon^2)$ rather than
  $+\frac{2\pi^2}{3}\mathrm{tr}(\epsilon^2)$. For $\Omega = 1$ and the symmetric traceless
  matrix $\epsilon = \mathrm{diag}(1/4, -1/4, 0, 0)$ (where $|\epsilon_{\mu\nu}\xi^\mu\xi^\nu|
  \le 1/4 < 1$ on $S^3$), the literal $(-2)^m$ series converges to a value strictly larger than
  $I(1, \epsilon)$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2202_03765.not_hasSum_genericMetricIntegral_literal_neg_two` in
    `Papers/arxiv_2202_03765/GenericMetrics.lean`.
  - Repaired series: `hasSum_genericMetricIntegral` and
    `hasSum_genericMetricIntegral_repaired_expansion` in `Papers/arxiv_2202_03765/GenericMetrics.lean`.

### 6. Section 4, Eqs. (4.7) and (4.10): Multi-Cycle Pairings at $m \ge 4$

- **Source statements** (Section 4, Eqs. (4.7) and (4.10)):
  Eq. (4.7) claims $\epsilon_{\gamma_1\gamma_2}\cdots\epsilon_{\gamma_{2m-1}\gamma_{2m}}
  I^{\gamma_1\dots\gamma_{2m}} = \mathcal{N}_{2m} c_m \mathrm{tr}(\epsilon^m)$ for all $m$, and
  Eq. (4.10) sums $\mathcal{N}_{2m}\mathrm{tr}(\epsilon^m)$ for all $m \ge 3$.
- **Note**: Each loopless canonical pairing array $T \in \mathcal{P}_2^{\mathrm{loopless}}(2m)$
  decomposes the $m$ edges $\{2r, 2r + 1\}$ into disjoint cycles of lengths $l_1 + \dots + l_r = m$
  with each $l_s \ge 2$, contributing $\prod_{s=1}^r \mathrm{tr}(\epsilon^{l_s})$. For $m \le 3$,
  every partition of $m$ into parts $\ge 2$ has a single cycle, so Eq. (4.7) holds exactly. For
  $m \ge 4$, disconnected cycle decompositions appear: at $m = 4$ ($\mathcal{N}_8 = 60$), $48$
  loopless pairings form a single $4$-cycle (contributing $\mathrm{tr}(\epsilon^4)$) while $12$
  form two disjoint $2$-cycles (contributing $(\mathrm{tr}(\epsilon^2))^2$), so the exact
  contraction is $c_{n,4}\bigl(48\,\mathrm{tr}(\epsilon^4) + 12\,(\mathrm{tr}(\epsilon^2))^2\bigr)$.
  For the symmetric traceless matrix $\epsilon = \mathrm{diag}(1, 1, -1, -1)$, the true contraction
  at $m = 4$ is $384\,c_{4,4}$ whereas $60\,c_{4,4}\,\mathrm{tr}(\epsilon^4) = 240\,c_{4,4}$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2202_03765.not_indexPairContraction_four_eq_single_trace` in
    `Papers/arxiv_2202_03765/GenericMetrics.lean`.
  - Amended identities: `indexPairContraction_zero` through `indexPairContraction_four` and
    `hasSum_genericMetricIntegral_repaired_expansion` in
    `Papers/arxiv_2202_03765/GenericMetrics.lean`.

## Source & Attribution

- **Title**: *Towards modified bimetric theories within non-product spectral geometry*
- **Author(s)**: Arkadiusz Bochniak
- **Copyright**: Copyright © 2022 Arkadiusz Bochniak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03765 (`arXiv:2202.03765v1`); DOI: https://doi.org/10.1088/1751-8121/ac9438; *Journal of Physics A: Mathematical and Theoretical*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, derivations, asymptotic and integral
identities, and combinatorial expansions of Arkadiusz Bochniak's *"Towards modified bimetric
theories within non-product spectral geometry"* (`main.tex`,
`arXiv:2202.03765`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` placeholders and zero custom axioms:

- **Section 2 (The generic diagonal model, Eqs. (2.1)–(2.16))** is formalized in
  `Papers/arxiv_2202_03765/DiagonalModel.lean`, including an explicit four-dimensional Euclidean
  Clifford representation via `CliffordAlgebra.lift`, the doubled Dirac operator $\mathcal{D}$
  and its second-order Laplace operator $\mathcal{D}^2$ on $C^2$ two-sheeted spinor fields, the
  homogeneous symbol decomposition and formal parametrix terms $\mathfrak{b}_0, \mathfrak{b}_1,
  \mathfrak{b}_2$ connected to `TauCeti.ClassicalSymbol.leftInverseTerms`, the effective
  spectral action density, sheet-exchange symmetry of $\widehat{V}(g_1, g_2)$, and a complete
  proof of the bimetric scaling representation
  $\widehat{V}(g_1, g_2) = 2\pi^2\,\mathbb{V}(\sqrt{g_2^{-1} g_1})\sqrt{\det g_2}$ (Eq. (2.16))
  with eigenvalue permutation invariance for all positive four-dimensional diagonal metrics.
- **Section 3 (The Hopf model, Eqs. (3.1)–(3.15))** is formalized across
  `Papers/arxiv_2202_03765/HopfReduction.lean` and `Papers/arxiv_2202_03765/HopfPotential.lean`,
  covering the determinant-trace decomposition, Hopf toroidal coordinate reductions on $S^3$,
  symmetry identities among the auxiliary integrals $I_{\mu,c}$ and $I_{\mu,s}$, the closed-form
  rational-logarithmic potential Eqs. (3.9)–(3.11), the equal-scale specializations $a_1 = a_2$
  and $b_1 = b_2$, the continuous diagonal limit $b_1 \to b_2 a_1 / a_2$, and the Hopf bimetric
  potential $\mathbb{V}$ with sheet-exchange symmetry Eqs. (3.13)–(3.15).
- **Section 4 (Comment on generic metrics, Eqs. (4.1)–(4.10))** is formalized in
  `Papers/arxiv_2202_03765/GenericMetrics.lean`, covering the rational $S^3$ perturbation
  integral $I(\Omega, \epsilon)$, its convergent geometric series expansion for small symmetric
  traceless perturbations, Othmani–Wick–Isserlis moment tensor reduction, loopless canonical
  pairing array counts $\mathcal{N}_{2m}$ ($\mathcal{N}_0 = 1$, $\mathcal{N}_2 = 0$,
  $\mathcal{N}_4 = 2$, $\mathcal{N}_6 = 8$, $\mathcal{N}_8 = 60$), exact single-trace agreement
  for $m \le 3$, the multi-cycle trace expansion at $m = 4$, and the repaired series expansion.
- **Section 5 (Conclusions and outlook)** consists of concluding remarks without formal theorems.
- Compiling disproofs and adjusted formulations for six minor display and algebraic discrepancies in
  `main.tex` are recorded in `## Formalization Notes`.

## Module Map

| Source Section (`main.tex`) | Lean Module | Main Declarations (`namespace Papers.arxiv_2202_03765`) |
|:--- |:--- |:--- |
| Section 2, Eqs. (2.1)–(2.16) | `Papers/arxiv_2202_03765/DiagonalModel.lean` | `diracGamma`, `diracGrading`, `diracCliffordRep`, `doubledDirac`, `doubledDirac_sq`, `laplaceClassicalSymbol`, `laplaceClassicalSymbol_leftInverseTerms_eq`, `cliffordPartialTrace_parametrixB2`, `trace_parametrixB2_interaction`, `spectralActionDensity_eq`, `diagPotential`, `diagPotential_eq_bimetricPotential`, `diagBimetricPotential_comp_perm`, `diagBimetricPotential_mul_prod_symm` |
| Section 3, Eqs. (3.1)–(3.8) | `Papers/arxiv_2202_03765/HopfReduction.lean` | `hopfScale`, `hopfMetricQuadForm`, `hopfPrincipalInvEntry_eq_div`, `hopfPotential_eq_det_trace_integral`, `hopfPrincipalDet_mul_trace_hopfSphereMap`, `hopfIntegralCos`, `hopfIntegralSin`, `hopfIntegralCos_symm`, `hopfIntegralCos_two_three_eq_sin`, `hopfIntegralSin_symm`, `hopfPotential_eq_simplex_integral`, `hopfPotential_eq_hopfIntegral` |
| Section 3, Eqs. (3.9)–(3.15) | `Papers/arxiv_2202_03765/HopfPotential.lean` | `hopfLogNumeratorF`, `hopfPolyNumeratorG`, `hopfPotential_eq_closed_form`, `hopfPotential_eq_of_a_eq`, `hopfPotential_eq_of_b_eq`, `hopfPotential_diagonal_ratio`, `tendsto_hopfPotential_diagonal`, `hopfBimetricPotential`, `hopfPotential_eq_bimetricPotential`, `hopfBimetricPotential_mul_det_symm` |
| Section 4, Eqs. (4.1)–(4.10) | `Papers/arxiv_2202_03765/GenericMetrics.lean` | `genericMetricIntegral`, `hasSum_genericMetricIntegral`, `spherePairMoment_eq_sphereWickConst_mul`, `IsLooplessPairingArray`, `looplessPairingCount`, `indexPairContraction_zero`–`indexPairContraction_four`, `hasSum_genericMetricIntegral_repaired_expansion` |
| Root Export | `Papers/arxiv_2202_03765.lean` | Re-exports all modules above |
