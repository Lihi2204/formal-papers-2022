# Poissonian Blurred Image Deconvolution by Framelet based Local Minimal Prior

Lean 4 formalization of Reza Parvaz, *Poissonian Blurred Image Deconvolution by Framelet based
Local Minimal Prior*, `arXiv:2206.05283v1` (2022), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and typographical notes identified during the Lean 4
formalization of Reza Parvaz, *Poissonian Blurred Image Deconvolution by Framelet based Local
Minimal Prior*, `arXiv:2206.05283v1` (`parvaz.tex`). Each item
below is accompanied by both the amended theorem and a compiling counterexample on genuine
carriers in `Papers/arxiv_2206_05283/`.

---

### 1. Boundary-Halo Condition for Patch-Wise Framelet Minima (Property 2.1 and Property 2.2)

- **Source location (`arXiv:2206.05283v1`)**: Section 2.2, Property 2.1 (`parvaz.tex`, lines
  205–211) and Property 2.2 (`parvaz.tex`, lines 212–218).
- **Source statement**: For a clear image $I$ and blurred image $B = k \circledast I$,
  $$P_w(B) \ge P_w(I) \qquad \text{and} \qquad D_w(B) \ge D_w(I),$$
  where $P_w(I)(i) = \min_{(x,y) \in \Omega_i} \min_{c \in \{r,g,b\}} W I(x,y,c)$ and
  $D_w(I)(i,j) = \min_{(x,y) \in \Omega_{i,j}} \min_{c \in \{r,g,b\}} W I(x,y,c)$.
- **Mathematical observation**: Because the 2D framelet transform $W$ commutes with spatial
  convolution ($W(k \circledast I) = k \circledast (W I)$, proved in `framelet2D_conv2D` and
  `framelet2DColor_conv2DColor`), for any normalized non-negative point spread function $k \in
  \omega$ ($k \ge 0$, $\sum_{q} k(q) = 1$), each blurred framelet coefficient $(W B)(p, c)$ at
  $p \in \Omega$ is a convex combination of the clear framelet coefficients $(W I)(p - q, c)$ over
  shifts $q \in \mathrm{supp}(k)$. Consequently, $(W B)(p, c)$ is bounded below by the minimum of
  $W I$ over the *kernel-padded patch* $\Omega - \mathrm{supp}(k)$ (as noted for the spatial dark
  channel in Pan et al., CVPR 2016, Reference `[15]` of `arXiv:2206.05283v1`). On a proper
  sub-patch $\Omega$ without padding, if $W I$ assumes a smaller value at a pixel immediately
  outside $\Omega$ than anywhere inside $\Omega$, convolution with a non-trivial PSF $k \in \omega$
  averages that outer value into the boundary pixels of $\Omega$, yielding $P_w(B)(i) < P_w(I)(i)$
  and $D_w(B)(i,j) < D_w(I)(i,j)$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2206_05283.exists_fpmp_conv2DColor_lt`
    (`Papers/arxiv_2206_05283/FrameletPrior.lean`): constructs a non-negative $4 \times 4$ RGB
    image $I \ge 0$, a normalized non-negative PSF kernel $k$ (`IsNormalizedPSF k`), and a
    nonempty patch $\Omega_i$ on which $P_w(k \circledast I)(ab, i) < P_w(I)(ab, i)$.
  - `Papers.arxiv_2206_05283.exists_fdc_conv2DColor_lt`
    (`Papers/arxiv_2206_05283/FrameletPrior.lean`): constructs a non-negative $4 \times 4$ RGB
    image $I \ge 0$, a normalized non-negative PSF kernel $k$ (`IsNormalizedPSF k`), and a
    pixel-centered patch family $\Omega$ on which $D_w(k \circledast I)(ab, p) < D_w(I)(ab, p)$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2206_05283.fpmp_conv2DColor_ge_of_halo_le` and
    `Papers.arxiv_2206_05283.fdc_conv2DColor_ge_of_halo_le`
    (`Papers/arxiv_2206_05283/FrameletPrior.lean`): prove $P_w(k \circledast I)(ab, i) \ge
    P_w(I)(ab, i)$ and $D_w(k \circledast I)(ab, p) \ge D_w(I)(ab, p)$ for any normalized
    non-negative PSF $k$ whenever the channel-minimum framelet coefficients on the shifted support
    $\{p - q \mid p \in \Omega,\, k(q) \ne 0\}$ are at least the patch minimum on $\Omega$.
  - `Papers.arxiv_2206_05283.fpmp_conv2DColor_ge_padded` and
    `Papers.arxiv_2206_05283.fdc_conv2DColor_ge_padded`
    (`Papers/arxiv_2206_05283/FrameletPrior.lean`): prove the unconditional lower bounds over the
    padded patch domain for all images $I$ and all normalized non-negative PSFs $k$.

---

### 2. Omitted Dual Multiplier $p_3$ in the Closed-Form $z$-Subproblem Formulas (3.16) and (3.17)

- **Source location (`arXiv:2206.05283v1`)**: Section 3.1, Equation (3.5) (`parvaz.tex`, line 295)
  vs. Section 3.2, Equations (3.16) and (3.17) (`parvaz.tex`, lines 390 and 396).
- **Source statement**: Subproblem (3.5) defines the $z$-update as
  $$z^{j+1} = \arg\min_z \|z\|_l + \frac{\beta}{2} \|\nabla^\alpha x^{j+1} - z + \beta^{-1} p_3^j\|_2^2.$$
  In Section 3.2, the closed-form solutions for $l = 1$ and $l = 0$ are written as
  $$z = \mathrm{shrink}(\nabla^\alpha x + \beta^{-1},\, \beta^{-1}) \quad (3.16)$$
  and
  $$z = \begin{cases} \nabla^\alpha x, & |\nabla^\alpha x|^2 \ge \frac{2}{\beta}, \\ 0, & \text{otherwise} \end{cases} \quad (3.17).$$
- **Mathematical observation**: In subproblem (3.5), the quadratic penalty is centered at
  $\xi_3' = \nabla^\alpha x^{j+1} + \beta^{-1} p_3^j$. The exact proximal minimizers are therefore
  obtained by applying soft-thresholding (for $l = 1$) or hard-thresholding at threshold $2/\beta$
  (for $l = 0$) to $\nabla^\alpha x + \beta^{-1} p_3$. Equation (3.16) omits the multiplier
  factor $p_3$ after $\beta^{-1}$ (coinciding with the minimizer of (3.5) when $p_3 \equiv 1$,
  but differing at Algorithm 1's initialization $p_3^0 = 0$ on line 419), and Equation (3.17)
  omits the shift $\beta^{-1} p_3$ (coinciding with the minimizer of (3.5) when $p_3 \equiv 0$,
  but differing once $p_3^j \ne 0$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2206_05283.exists_zUpdateL1Paper_not_min`
    (`Papers/arxiv_2206_05283/NonBlindDeconv.lean`): proves that for $\beta > 0$ and $p_3 = 0$
    (matching Algorithm 1's initialization on line 419), the verbatim formula `zUpdateL1Paper`
    (3.16) has strictly larger (3.5) objective value than `zUpdateL1`.
  - `Papers.arxiv_2206_05283.exists_zUpdateL0Paper_not_min`
    (`Papers/arxiv_2206_05283/NonBlindDeconv.lean`): proves that for $\beta > 0$ and nonzero dual
    multiplier $p_3$, the verbatim formula `zUpdateL0Paper` (3.17) has strictly larger (3.5)
    objective value than `zUpdateL0`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2206_05283.zSubproblemL1_min_of_zUpdateL1` and
    `Papers.arxiv_2206_05283.zSubproblemL0_min_of_zUpdateL0`
    (`Papers/arxiv_2206_05283/NonBlindDeconv.lean`): prove that
    `zUpdateL1 β gradX p₃ = fun i ↦ shrink (gradX i + β⁻¹ * p₃ i) β⁻¹` and
    `zUpdateL0 β gradX p₃ = fun i ↦ hardThreshold (2 / β) (gradX i + β⁻¹ * p₃ i)` are global
    minimizers of subproblem (3.5) for $l = 1$ (with strong convexity gap $\frac{\beta}{2}\|z -
    z^*\|_2^2$) and $l = 0$, respectively, and coincide with `zUpdateL1Paper` when $p_3 \equiv 1$
    (`zUpdateL1_eq_zUpdateL1Paper_of_p3_eq_one`) and with `zUpdateL0Paper` when $p_3 \equiv 0$
    (`zUpdateL0_eq_zUpdateL0Paper_of_p3_eq_zero`).

---

### 3. Minor Displayed-Formula Typographical Notes (Section 3 Likelihood and Section 4 SSIM)

- **Poisson PMF exponent sign (`arXiv:2206.05283v1`, Section 3, `parvaz.tex`, line 244 vs. line
  248)**:
  - The unnumbered displayed Poisson likelihood on line 244 prints $e^{(kx)_i}$ in the numerator
    instead of $e^{-(kx)_i}$, whereas the negative log-likelihood on line 248 (`-\log
    \mathbf{P}(y \mid kx) = \langle 1, kx \rangle - \langle y, \log(kx) \rangle + \sum_{i=1}^N
    \log(y_i!)`) and all subsequent variational objectives use the standard Poisson distribution
    with $e^{-(kx)_i}$.
  - Both formulas are formalized in `Papers/arxiv_2206_05283/NonBlindDeconv.lean`:
    `neg_log_poissonLikelihood_eq` proves the negative log-likelihood identity on line 248 for the
    standard Poisson likelihood `poissonLikelihood`, while `neg_log_poissonLikelihoodPaper_eq` and
    `exists_neg_log_poissonLikelihoodPaper_ne` record the sign difference for the literal line 244
    expression `poissonLikelihoodPaper`.
- **Luminance numerator factor in displayed SSIM formula (`arXiv:2206.05283v1`, Section 4,
  `parvaz.tex`, line 518)**:
  - The unnumbered displayed SSIM formula on line 518 prints $(\mu_o \mu_r + C_1)$ in the first
    numerator factor instead of $(2 \mu_o \mu_r + C_1)$.
  - Both `ssimPaper` (line 518 verbatim) and `ssimStandard` (with $2 \mu_o \mu_r + C_1$) are
    formalized in `Papers/arxiv_2206_05283/BlindAndMetrics.lean`, together with
    `ssimStandard_self` ($\mathrm{ssimStandard}(C_1, C_2, o, o) = 1$), `ssimStandard_le_one`
    ($\mathrm{ssimStandard}(C_1, C_2, o, r) \le 1$), and `ssimPaper_self_lt_one` /
    `exists_ssimPaper_self_ne_one` (showing $\mathrm{ssimPaper}(C_1, C_2, o, o) =
    \frac{\mu_o^2 + C_1}{2\mu_o^2 + C_1} < 1$ whenever $\mu_o \ne 0$).

## Source & Attribution

- **Title**: *Poissonian Blurred Image Deconvolution by Framelet based Local Minimal Prior*
- **Author(s)**: Reza Parvaz
- **Copyright**: Copyright © 2022 Reza Parvaz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05283 (`arXiv:2206.05283v1`); arXiv eess.IV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every theorem in this formalization is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without external megatheorem axioms or unproven conjecture
hypotheses:

- **Sections 1 & 2 (`Papers/arxiv_2206_05283/FrameletPrior.lean`)**: Two-dimensional periodic
  image spaces, 2D spatial convolution and its correlation adjoint, tight frames in real inner
  product spaces and Parseval's identity, the piecewise linear B-spline framelet filters
  $h_0 = \frac{1}{4}[1, 2, 1]$, $h_1 = \frac{\sqrt{2}}{4}[1, 0, -1]$, and
  $h_2 = \frac{1}{4}[-1, 2, -1]$, their spatial and frequency-domain Unitary Extension Principle
  (UEP) partition-of-unity identities, the 1D and 2D 9-subband framelet analysis and synthesis
  operators ($W^T W = I$ and commutativity with 2D spatial convolution), the discrete
  Grünwald–Letnikov fractional gradient $\nabla^\alpha u = (\nabla_h^\alpha u, \nabla_v^\alpha u)$,
  the framelet patch-wise minimal pixels (FPMP) $P_w(I)$ and framelet dark channel (FDC) $D_w(I)$,
  and the monotonicity properties of $P_w$ and $D_w$ under blurring (Property 2.1 and Property 2.2,
  together with boundary-halo counterexamples; see `## Formalization Notes`).
- **Sections 3.1 & 3.2 (`Papers/arxiv_2206_05283/NonBlindDeconv.lean`)**: Independent Poisson
  likelihood and negative log-likelihood derivation, the non-blind $l_0$-FPMP and $l_1$-FPMP
  variational deconvolution objective (3.1), variable splitting and the augmented
  Lagrangian (3.2), and closed-form global optimality proofs for all ADMM subproblems:
  - $v$-subproblem (3.3) and its positive quadratic root solution (3.7),
  - $x$-subproblem (3.4), auxiliary variable splitting (3.8)–(3.10), binary patch-minimal mask
    decomposition $x = W^T(x_P^w + \widehat{x}_P^w) = x_p + \widehat{x}_p$, quadratic subproblems
    (3.11)–(3.12), their normal equations, and their Fourier-domain closed-form solutions
    (3.13)–(3.14),
  - $n$-subproblem (3.10) and its $\ell_0$ hard-thresholding solution (3.15),
  - $z$-subproblem (3.5) and its $\ell_1$ soft-thresholding (`shrink`) and $\ell_0$
    hard-thresholding solutions (3.16)–(3.17) (see `## Formalization Notes` regarding the dual
    multiplier $p_3$),
  - $m$-subproblem (3.6) and its non-negative orthant projection solution (3.18),
  - Dual multiplier updates and the complete single-step transition of Algorithm 1.
- **Sections 3.3 & 4 (`Papers/arxiv_2206_05283/BlindAndMetrics.lean`)**: The point spread function
  simplex $\omega = \{k \mid k_{i,j} \ge 0, \sum_{i,j} k_{i,j} = 1\}$, the uniform average kernel
  $k^0 \in \omega$, 2D spatial specializations of the non-blind and blind deconvolution models,
  reduction of the joint blind objective at fixed image $x$ to the kernel subproblem, the
  multiplicative Richardson–Lucy total-variation kernel update (3.19)–(3.20) and its simplex
  invariance, Algorithm 2 state transition, the quantitative evaluation metrics of Section 4
  (relative Frobenius stopping error, Mean Squared Error, Peak Signal-to-Noise Ratio, and
  Structural Similarity Index), and a joint intended-domain non-vacuity verification on
  $4 \times 4$ 2D images with the 9-subband B-spline framelet transform and Grünwald–Letnikov
  fractional gradient.

Empirical MATLAB benchmark runs in Section 4 (`fspecial`, `poissrnd`, Tables 1–3, Figures 1–8) are
numerical experiments; their mathematical evaluation functionals and parameter regimes are
formalized in `Papers/arxiv_2206_05283/BlindAndMetrics.lean`.

## Section-to-Module Mapping

| Paper Section / Item (`arXiv:2206.05283v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Eqs. (1.1)–(1.2) | `Papers/arxiv_2206_05283/FrameletPrior.lean` | `Image2D`, `ColorImage2D`, `conv2D`, `conv2DColor`, `reflect2D`, `inner2D_conv2D_eq` |
| Section 2.1, Tight frames & wavelet systems | `Papers/arxiv_2206_05283/FrameletPrior.lean` | `IsTightFrame`, `IsTightFrame.sum_inner_sq_eq_norm_sq`, `waveletSystemElem`, `SatisfiesRefinementEq` |
| Section 2.1, Piecewise linear B-spline framelets $h_0, h_1, h_2$ | `Papers/arxiv_2206_05283/FrameletPrior.lean` | `bSplineH0`, `bSplineH1`, `bSplineH2`, `bSplineFilter`, `sum_bSplineFilter_sq`, `bSplineSymbol_sum_sq`, `framelet1D`, `framelet2D`, `framelet2DSynthesis_framelet2D`, `sum_inner2D_framelet2D`, `framelet2D_conv2D` |
| Section 2.1, Discrete Grünwald–Letnikov fractional gradient $\nabla^\alpha$ | `Papers/arxiv_2206_05283/FrameletPrior.lean` | `glCoeff`, `glCoeff_eq_neg_one_pow_mul_gammaChoose`, `glDerivH`, `glDerivV`, `glGrad`, `glDerivH_conv2D`, `glDerivV_conv2D`, `glDerivH_one_two`, `glDerivV_one_two` |
| Section 2.2, FPMP $P_w(I)$, FDC $D_w(I)$, Property 2.1 & Property 2.2 | `Papers/arxiv_2206_05283/FrameletPrior.lean` | `fpmp`, `fpmpTotalDim_eq`, `fdc`, `fdcTotalDim_eq`, `IsNormalizedPSF`, `fpmp_conv2DColor_ge_of_halo_le`, `fdc_conv2DColor_ge_of_halo_le`, `fpmp_conv2DColor_ge_padded`, `fdc_conv2DColor_ge_padded`, `exists_fpmp_conv2DColor_lt`, `exists_fdc_conv2DColor_lt` |
| Section 3, Poisson likelihood & negative log-likelihood | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `poissonLikelihood`, `poissonLikelihoodPaper`, `neg_log_poissonLikelihood_eq`, `exists_neg_log_poissonLikelihoodPaper_ne`, `poissonDataFidelity`, `poissonDataFidelity_min_self` |
| Section 3.1, Non-blind model (3.1) & Augmented Lagrangian (3.2) | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `nonBlindObjective`, `nonBlindSplitObjective`, `nonBlindSplitObjective_eq_nonBlindObjective`, `augLagrangian`, `scaledAugPenalty_eq` |
| Section 3.2, $v$-subproblem (3.3) & quadratic solution (3.7) | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `vSubproblemObj`, `vUpdateCoord`, `vUpdate`, `vUpdateCoord_pos`, `vUpdateCoord_quadratic_eq`, `vSubproblemObj_min_of_vUpdate` |
| Section 3.2, $x$-subproblem (3.4), mask decomposition, normal equations & FFT solutions (3.13)–(3.14) | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `xwP`, `xwPHat`, `xp`, `xpHat`, `xp_add_xpHat_eq_self`, `xpSubproblemObj_min_of_normalEq`, `xpHatSubproblemObj_min_of_normalEq`, `xpFourierUpdate`, `xpHatFourierUpdate`, `xpFourierUpdate_solves_normalEq`, `xpHatFourierUpdate_solves_normalEq` |
| Section 3.2, $n$-subproblem (3.10) & hard thresholding (3.15) | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `hardThreshold`, `nUpdate`, `nSubproblem_min_of_nUpdate` |
| Section 3.2, $z$-subproblem (3.5), shrinkage (3.16) & hard thresholding (3.17) | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `shrink`, `zUpdateL1`, `zUpdateL0`, `zSubproblemL1_min_of_zUpdateL1`, `zSubproblemL0_min_of_zUpdateL0`, `zUpdateL1Paper`, `zUpdateL0Paper`, `exists_zUpdateL1Paper_not_min`, `exists_zUpdateL0Paper_not_min` |
| Section 3.2, $m$-subproblem (3.6), projection (3.18) & Algorithm 1 | `Papers/arxiv_2206_05283/NonBlindDeconv.lean` | `mUpdate`, `mUpdate_nonneg`, `mSubproblem_min_of_mUpdate`, `p1Update`, `p2Update`, `p3Update`, `nonBlindADMMStep` |
| Section 3.3, Blind deconvolution, PSF simplex $\omega$, kernel update (3.19)–(3.20) & Algorithm 2 | `Papers/arxiv_2206_05283/BlindAndMetrics.lean` | `PSFSimplex`, `convex_PSFSimplex`, `avgKernel_mem_PSFSimplex`, `nonBlindObjective2D`, `blindObjective`, `blindObjective2D`, `blindKernelSubproblemObj`, `blindKernelRawUpdate`, `blindKernelNormalize`, `blindKernelUpdate_mem_PSFSimplex`, `blindDeconvStep` |
| Section 4, Relative error, MSE, PSNR, SSIM & 2D intended-domain non-vacuity | `Papers/arxiv_2206_05283/BlindAndMetrics.lean` | `frobNorm`, `relFrobError`, `mse`, `psnr`, `psnr_lt_psnr_of_mse_lt`, `imgMean`, `imgCov`, `imgVar`, `ssimPaper`, `ssimStandard`, `ssimStandard_self`, `ssimStandard_le_one`, `ssimPaper_self_lt_one`, `intended_domain_nonblind_and_blind_nonvacuity` |
