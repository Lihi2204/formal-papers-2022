# Large Deviations for Quadratic Functionals of Stable Gauss–Markov Chains and Entropy Production

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Zamparo and Massimiliano Semeraro, *Large deviations for quadratic
functionals of stable Gauss–Markov chains and entropy production*
(`main.tex`, `arXiv:2204.08059v1`, DOI
`https://doi.org/10.1063/5.0096315`).

## Source & Attribution

- **Title**: *Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy production*
- **Author(s)**: Marco Zamparo, Massimiliano Semeraro
- **Copyright**: Copyright © 2023 Marco Zamparo, Massimiliano Semeraro (retained under CC BY 4.0; arXiv preprint 2022, published in *Journal of Mathematical Physics*, 2023).
- **Source**: https://arxiv.org/abs/2204.08059 (`arXiv:2204.08059v1`); DOI: https://doi.org/10.1063/5.0096315; *Journal of Mathematical Physics* (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX coverage**: Formalizes every compiled definition, construction, lemma, proposition,
  theorem, and example in `main.tex` (2,605 compiled lines):
  - Section 1 (Equation (1.1), Equation (1.2), Lemma 1.1, Lemma 1.2, Theorem 1.1, Example 1.1
    [1D autoregressive chain, distinct from Theorem 1.1], Theorem 1.2, Example 1.2 including
    Equation (1.10), and Section 1.2 on normal drift matrices);
  - Section 2 (HQT theory: Definition 2.1, Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.4,
    Proposition 2.1; CGF & effective domain: Lemma 2.5, Lemma 2.6, Lemma 2.7, Proposition 2.2,
    Remark 2.1, Equation (2.11); upper & lower LDP bounds: Lemma 2.8, Proposition 2.3, Lemma 2.9,
    Lemma 2.10);
  - Section 3 (Gallavotti–Cohen symmetries) and Appendices A–F (proofs of Lemmas 1.1, 2.1, 2.2,
    2.3, 2.4, and 2.6).
- **Note on the open conjecture in `main.tex:610–621`**: The paper remarks as an open question whether
  stationary stable Gauss–Markov chains with general drift always satisfy $\mathcal{L}_\lambda \succ 0$
  and $\mathcal{R}_\lambda \succ 0$ whenever $f_\lambda > 0$, and proves this unconditionally when the
  drift matrix $S$ is normal (formalized in `NormalDriftSpectral.lean` and `NormalDrift.lean`).
- **Statement discrepancies**: Three minor discrepancies in `main.tex`
  (the $\arctan$ phase formula at line 658, the unfiltered $\min_{1 \le k \le d}$ in $\lambda_o$ at
  line 726, and the sign typo $K_{\lambda-1}$ at line 1940) are documented with concrete compiling
  counterexamples and repairs in [Formalization Notes](#formalization-notes). All downstream results remain valid and
  are proved in full under the repaired definitions.

## Module Map

All declarations live in `namespace Papers.arxiv_2204_08059` and are re-exported by
[`Papers/arxiv_2204_08059.lean`](Papers/arxiv_2204_08059/):

- `Defs.lean`: Core definitions (`forwardTrajLaw`, `reverseTrajLaw`, `entropyProductionRateEReal`,
  `entropyProductionRate`, `IsStableDrift`, `stationaryCov`, `IsCenteredGaussMarkovChain`,
  `quadraticFunctional`, HQT carriers `hqtBulk`/`hqtMatrix`/`IsHQTSeq`/`hqtBoundary`/`hqtSymbol`/
  `hqtLimitBoundary`, spectral symbol `symbolMatrix`/`symbolInf`, `asymptoticCGF`, `boundaryLeft`,
  `boundaryRight`, `effectiveDomainSet`, `lambdaMinus`, `lambdaPlus`, `rateFunction`, and
  entropy-production specializations).
- `QuasiToeplitz.lean`: Rayleigh quotient API, Hermiticity, `lem_norm`, `lem_primo_part1`,
  `lem_primo_part2`, `lem_primo`.
- `QuasiToeplitzAsymptotics.lean`: Fourier representation of `hqtBulk` and Szegő asymptotics
  (`lem_secondo_part1`–`3`, `lem_secondo`).
- `QuasiToeplitzBoundary.lean`: Riemann–Lebesgue decay of `hqtInvFourier`, `lem_terzo`,
  `prop_detQ`.
- `TrajectoryGaussian.lean`: Canonical Gauss–Markov chain realization (`canonicalChain`),
  exponential power decay of stable drifts, `posDef_stationaryCov`, Lyapunov equation, block Cholesky
  factorization of `trajectoryCovGen`, and `lem_sigma`.
- `TrajectoryQuadratic.lean`: Finite-horizon trajectory law (`hasLaw_flatTraj`), mutual absolute
  continuity of `forwardTrajLaw` and `reverseTrajLaw`, `lem_quad`, stationary-symmetric
  reversibility, and Gaussian quadratic-functional MGF (`lem_gauss_int`).
- `ConvexTilting.lean`: 1D Rockafellar convex-analysis and restricted Fenchel–Legendre toolkit
  (`tendsto_deriv_of_eventually_convexOn_tendsto`, `slopeMinus`, `slopePlus`, `cgfMinus`,
  `cgfPlus`, `intervalLegendre`, `tilted_get_general`, `hasLDP_borel_bounds`).
- `SmallBall.lean`: Bryc–Dembo uniform small-ball probability inequality (`lem_dembo`,
  `lem_dembo_stdGaussian_sq_sub_one`).
- `TrajectoryWhitening.lean`: Whitened quadratic matrix `whitenedQuadMatrix`, finite-horizon CGF
  analyticity and convexity, generalized Rayleigh extrema `genRayleigh`, and orthogonal tilted
  whitening (`exists_tilted_whitened_gaussian`).
- `PoissonTrigIntegrals.lean`: Poisson-kernel Fourier integrals and Szegő log-cosine integrals.
- `PencilHQT.lean`: HQT identification of the pencil $\xi \Sigma_N^{-1} - \lambda M_N$, `lem_tech`,
  and effective-domain CGF convergence (`tendsto_finiteCGF_of_mem_effectiveDomain`).
- `NormalDriftSpectral.lean`: Simultaneous unitary diagonalization of normal stable drift matrices
  (`exists_unitary_diag_of_normal_drift`), `arctan` phase erratum counterexample (`arctanErratumS`,
  `arctanErratum_counterexample`) and `Complex.arg` repair (`eprNormalTheta`,
  `eprNormal_trig_identity`), closed-form symbol/CGF/Fourier coefficients, and `posDef_eprNormalM`.
- `CumulantDomain.lean`: Spectral characterization of `Λ` (`lem_lambdaset`, `xiMinus`, `xiPlus`),
  `prop_cgf`, `tendsto_deriv_cgf`, endpoint limits, and divergence outside $\overline{\Lambda}$
  (`tendsto_erealCGF_top_of_not_mem_closure`).
- `QuadraticLDP.lean`: Tilted upper LDP (`lem_get`, `prop_upper_ldp`), lower bound on
  $\overline{(d_-, d_+)}$ (`lem_lower_diff`), affine-stretch lower bounds for $w > d_+$ and
  $w < d_-$, and main LDP (`thm_main`, `thm_main_borel_bounds`).
- `ExampleAR1.lean`: Worked Example 1.1 for 1D stable autoregressive chains (`ar1Rate`, `ar1_hasLDP`,
  steep vs non-steep regimes).
- `EntropyProduction.lean`: Entropy-production LDP (`thm_ldp_eN`, `thm_ldp_eN_borel_bounds`),
  Gallavotti–Cohen symmetries (`eprRateFunction_symm`, `techK_epr_symm`), and Example 1.2 for
  symmetric drift matrices (`eprRateFunction_sym`, `hasLDP_eN_sym`).
- `NormalDrift.lean`: Active complex modes (`eprNormalLambdaO`), `main.tex:726` counterexample
  (`eprNormalLambdaOErratumS`, `eprNormalLambdaOErratum_counterexample`), `main.tex:1940` sign-typo
  counterexample (`techKErratumS`, `techK_epr_typo_counterexample`), and stationary normal-drift
  steepness (`existsUnique_deriv_eq_epr_normal_stationary`).
- `NormalDriftNonStationary.lean`: Non-stationary normal-drift boundary extensions (`eprNormalMExt`,
  `eprNormalLExt`, `eprNormalRExt`), concavity (`concaveOn_re_inner_eprNormalLExt`,
  `concaveOn_re_inner_eprNormalRExt`), steepness endpoint criterion
  (`steep_of_posDef_eprNormalExt_at_lambdaO`), 3-branch piecewise affine-stretch regime
  (`nonsteep_of_exists_not_posDef_normal`), and small-`σ` breakdown
  (`exists_small_sigma_nonsteep_normal`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2204_08059
lake exe axioms --module Papers.arxiv_2204_08059
```

## Formalization Notes

This note documents three minor statement discrepancies encountered while formalizing Marco Zamparo
and Massimiliano Semeraro, *Large deviations for quadratic functionals of stable Gauss–Markov chains
and entropy production* (`main.tex`, `arXiv:2204.08059v1`, DOI
`https://doi.org/10.1063/5.0096315`), together with their Lean 4 counterexamples and repairs under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All downstream theorems and
corollaries in the paper remain intact and are proved in full under the repaired formulas.

### 1. Phase formula $\vartheta_k = \arctan((\beta_k + 2\lambda\beta_k)/\alpha_k)$ when $\alpha_k \le 0$ (`main.tex:658`)

- **Compiled source (`main.tex:650–658`)**: In Section 1.2, for a normal stable drift matrix
  $S$ with eigenvalues $\alpha_k + \mathrm{i}\beta_k$ ($\alpha_k^2 + \beta_k^2 < 1$), the diagonal
  entries of $\Gamma F_\lambda(\theta) \Gamma^{-1}$ are written as
  $$1 + \alpha_k^2 + \beta_k^2 - 2\alpha_k \cos\theta - 2\beta_k(2\lambda + 1)\sin\theta
    = (1 + \alpha_k^2 + \beta_k^2)[1 - \varrho_k \cos(\theta - \vartheta_k)]$$
  with $\varrho_k := 2\frac{\sqrt{\alpha_k^2 + (2\lambda + 1)^2\beta_k^2}}{1 + \alpha_k^2 + \beta_k^2}$
  and $\vartheta_k := \arctan\bigl(\frac{\beta_k + 2\lambda\beta_k}{\alpha_k}\bigr)$.
- **Discrepancy**: Because $\arctan$ takes values in $(-\pi/2, \pi/2)$, we always have
  $\cos\vartheta_k > 0$, whereas matching $-2\alpha_k \cos\theta - 2\beta_k(2\lambda + 1)\sin\theta$
  requires $\sqrt{\alpha_k^2 + (2\lambda + 1)^2\beta_k^2}\cos\vartheta_k = \alpha_k$ and
  $\sqrt{\alpha_k^2 + (2\lambda + 1)^2\beta_k^2}\sin\vartheta_k = (2\lambda + 1)\beta_k$. Whenever
  $\alpha_k < 0$ (or $\alpha_k = 0$), the $\arctan$ branch has the wrong sign on $\cos\vartheta_k$
  (or divides by zero).
- **Lean counterexample (`Papers/arxiv_2204_08059/NormalDriftSpectral.lean`)**:
  - `Papers.arxiv_2204_08059.arctanErratumS` (`![![-1/2, -1/2], ![1/2, -1/2]]`), verified normal
    (`arctanErratumS_isNormal`), stable (`isStableDrift_arctanErratumS`, eigenvalue modulus
    $1/\sqrt{2} < 1$), and having eigenvalue $-1/2 + \mathrm{i}/2$ with $\alpha = -1/2 < 0$
    (`arctanErratumS_eigenvalue`).
  - `Papers.arxiv_2204_08059.arctanErratum_counterexample` proves at $\lambda = 0$, $\theta = \pi$
    that the $\arctan$-based expression evaluates to $5/2$ rather than $1/2$.
- **Repair**: Defining the principal-branch polar angle
  `Papers.arxiv_2204_08059.eprNormalTheta α β lam := Complex.arg ((α : ℂ) + ((2 * lam + 1) * β : ℂ) * Complex.I)`
  yields the unconditional identity `Papers.arxiv_2204_08059.eprNormal_trig_identity` for all
  $\alpha, \beta, \lambda, \theta \in \mathbb{R}$, supporting `symbolInf_epr_normal`,
  `asymptoticCGF_epr_normal`, and `invSymbolFourier_epr_normal_conj_diag`.

### 2. Unfiltered $\min_{1 \le k \le d}$ in $\lambda_o$ when a real mode $\beta_k = 0$ is present (`main.tex:726`)

- **Compiled source (`main.tex:643, 726`)**: Under the standing assumption that $\beta_k \neq 0$ for
  *some* $k \in \{1, \dots, d\}$ (`main.tex:643`), the upper effective-domain endpoint for a
  stationary normal stable drift matrix is written as
  $$\lambda_+ = \lambda_o := -\frac{1}{2} + \min_{1 \le k \le d}
    \sqrt{\frac{(1 + \alpha_k^2 + \beta_k^2)^2 - 4\alpha_k^2}{16\beta_k^2}}.$$
- **Discrepancy**: In dimension $d \ge 3$, a real non-symmetric normal stable matrix $S$ can possess
  both complex conjugate eigenvalues ($\beta_k \neq 0$) and real eigenvalues ($\beta_{k_0} = 0$). For
  any real mode with $\beta_{k_0} = 0$, stability gives $\varrho_{k_0}(\lambda) =
  2|\alpha_{k_0}| / (1 + \alpha_{k_0}^2) < 1$ for every $\lambda \in \mathbb{R}$ (so the mode
  imposes no bound on $\lambda$), while the expression under the minimum has positive numerator
  $(1 - \alpha_{k_0}^2)^2 > 0$ and zero denominator $16\beta_{k_0}^2 = 0$. The index set of the
  minimum must therefore be restricted to active complex modes $\{k \mid \beta_k \neq 0\}$.
- **Lean counterexample (`Papers/arxiv_2204_08059/NormalDrift.lean`)**:
  - `Papers.arxiv_2204_08059.eprNormalLambdaOErratumS` (`diag(1/2, [[0, -1/2], [1/2, 0]])`),
    verified normal (`eprNormalLambdaOErratumS_isNormal`), non-symmetric
    (`not_isSymm_eprNormalLambdaOErratumS`), and stable (`isStableDrift_eprNormalLambdaOErratumS`,
    eigenvalues $1/2, \pm\mathrm{i}/2$).
  - `Papers.arxiv_2204_08059.eprNormalLambdaOErratum_counterexample` proves for *every* unitary
    diagonalization $(\Gamma, \alpha, \beta)$ of `eprNormalLambdaOErratumS` that: (1) some mode
    $k_0$ satisfies $\beta_{k_0} = 0$ with positive numerator and $16\beta_{k_0}^2 = 0$, (2) the
    unfiltered formula `eprNormalLambdaOPaper α β` evaluates to $-1/2 < 0$, while (3) the actual
    upper effective-domain endpoint is `eprLambdaPlus S (stationaryCov S) = 1 / 8`.
- **Repair**: Restricting the minimum to active modes `{k | β k ≠ 0}` in
  `Papers.arxiv_2204_08059.eprNormalLambdaO` recovers `eprNormalLambdaO_pos`,
  `symbolInf_epr_normal_pos_iff_lambdaO`, `eprLambdaPlus_normal_stationary`, and
  `eprLambdaMinus_normal_stationary`.

### 3. Sign typo $K_{\lambda-1} = H_\lambda^\dagger$ instead of $K_{-\lambda-1} = H_\lambda^\dagger$ (`main.tex:1940`)

- **Compiled source (`main.tex:1939–1941`)**: In Section 3, after deriving
  $H_{-\lambda-1} = K_\lambda^\dagger$ and $\mathcal{L}_{-\lambda-1} = \mathcal{R}_\lambda$ under
  the Gallavotti–Cohen involution $\lambda \mapsto -\lambda - 1$, line 1940 writes:
  "By similar arguments, we find that $K_{\lambda-1}=H_\lambda^\dagger$ and
  $\mathcal{R}_{-\lambda-1}=\mathcal{L}_\lambda\succ 0$."
- **Discrepancy**: The index on $K$ is a typographical omission of the minus sign on $\lambda$; the
  involution pairs $\lambda$ with $-\lambda - 1$, so the identity is
  $K_{-\lambda-1} = H_\lambda^\dagger$ rather than $K_{\lambda-1} = H_\lambda^\dagger$.
- **Lean counterexample (`Papers/arxiv_2204_08059/NormalDrift.lean`)**:
  - `Papers.arxiv_2204_08059.techKErratumS` (`![![0, -1/10], ![1/10, 0]]`), verified normal
    (`techKErratumS_isNormal`), non-symmetric (`not_isSymm_techKErratumS`), and stable
    (`isStableDrift_techKErratumS`, eigenvalues $\pm\mathrm{i}/10$).
  - `Papers.arxiv_2204_08059.techK_epr_typo_counterexample` proves that $\lambda = 1$ lies in the
    effective domain `effectiveDomainSet` for `(techKErratumS, stationaryCov techKErratumS)` while
    `techK techKErratumS 0 (eprCross techKErratumS) (1 - 1) ≠ (techH techKErratumS 0 (eprCross techKErratumS) 1)ᴴ`.
- **Repair**: `Papers.arxiv_2204_08059.techK_epr_symm` (`Papers/arxiv_2204_08059/EntropyProduction.lean`)
  proves `techK S 0 (eprCross S) (-lam - 1) = (techH S 0 (eprCross S) lam)ᴴ` for every drift
  matrix `S` and `lam : ℝ`, used cleanly to establish `boundaryRight_epr_symm` and
  `eprRateFunction_symm`.
