# On the Capacity of Zero-Drift First Arrival Position Channels in Diffusive Molecular Communication

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of zero-drift diffusive first arrival position (FAP) molecular communication channels from Yen-Chi Lee and Min-Hsiu Hsieh (`arXiv:2201.11383v3`).

## Formalization Notes

The notes below record two statement discrepancies identified in the compiled LaTeX source of Yen-Chi Lee and Min-Hsiu Hsieh, *On the Capacity of Zero-Drift First Arrival Position Channels in Diffusive Molecular Communication*, `arXiv:2201.11383v3` (the source archive). Neither discrepancy affects the main capacity results (Theorem 1 and Theorem 2) or their proofs.

---

### 1. Missing Square Root on the Scale Parameter in Linear Projections of Multivariate Cauchy Vectors

- **Source location**: `arXiv:2201.11383v3`, Appendix C (`recap-B.tex`, Lemma 3, lines 37–46).
- **Source statement**: For $\mathbf{X} \sim \mathrm{Cauchy}_p(\boldsymbol{\mu}, \Sigma)$ and $\mathbf{v} \in \mathbb{R}^{p \times 1}$, the source writes
  $$\mathbf{v}^\top \mathbf{X} \sim \mathrm{Cauchy}(\mathbf{v}^\top \boldsymbol{\mu}, \mathbf{v}^\top \Sigma \mathbf{v}).$$
- **Note**: In the preprint's parameterization (Appendix A, `Appendix-A.tex`, Eqs. (29) and (32)), the univariate Cauchy scale parameter $\gamma$ scales linearly with the random variable ($c X \sim \mathrm{Cauchy}(0, |c|\gamma)$), whereas the multivariate scale matrix $\Sigma$ enters quadratically (for example, $\Sigma = \mathrm{diag}(\gamma^2, \gamma^2)$ in Eq. (34), yielding the simplified central bivariate Cauchy density in Eq. (35)). Consequently, the univariate scale parameter of $\mathbf{v}^\top \mathbf{X}$ is $\sqrt{\mathbf{v}^\top \Sigma \mathbf{v}}$ rather than $\mathbf{v}^\top \Sigma \mathbf{v}$.
- **Lean counterexample**: `Papers.arxiv_2201_11383.not_map_inner_multivariateCauchy_without_sqrt` in `Papers/arxiv_2201_11383/MultivariateCauchy.lean` instantiates $p = 2$, $\boldsymbol{\mu} = \mathbf{0}$, positive-definite scale matrix $\Sigma = 4 I_2$, and $\mathbf{v} = (1, 0)^\top$, proving that the pushforward law of $\mathbf{v}^\top \mathbf{X}$ is $\mathrm{Cauchy}(0, 2) \neq \mathrm{Cauchy}(0, 4)$.
- **Formalized statement**: `Papers.arxiv_2201_11383.map_inner_multivariateCauchy` and `Papers.arxiv_2201_11383.hasLaw_inner_multivariateCauchy` in `Papers/arxiv_2201_11383/MultivariateCauchy.lean` prove that for any positive-semidefinite scale matrix $\Sigma$,
  $$\mathbf{v}^\top \mathbf{X} \sim \mathrm{Cauchy}\!\left(\mathbf{v}^\top \boldsymbol{\mu}, \sqrt{\mathbf{v}^\top \Sigma \mathbf{v}}\right).$$

---

### 2. Non-Equivalence of the Unscaled Logarithmic Constraint for $k \neq 1$

- **Source location**: `arXiv:2201.11383v3`, Section IV-B (`section-MR-B.tex`, Eqs. (9)–(10), lines 4–13).
- **Source statement**: The prose introducing the univariate Cauchy maximum-entropy principle states that $X \sim \mathrm{Cauchy}(0, k)$ maximizes differential entropy among all random variables satisfying
  $$\mathbb{E}_X \ln\!\left[1 + \left(\frac{X}{k}\right)^2\right] = 2 \ln(2), \qquad (9)$$
  "or equivalently,"
  $$\mathbb{E}_X \ln\!\left[1 + X^2\right] = 2 \ln(1 + k). \qquad (10)$$
- **Note**: While $X \sim \mathrm{Cauchy}(0, k)$ ($k > 0$) satisfies both Eq. (9) and Eq. (10), the two equations are not equivalent as constraints on general random variables $X$ when $k \neq 1$ (the scaled constraint Eq. (9) is instead equivalent to $\mathbb{E}_X \ln[k^2 + X^2] = 2 \ln(2k)$). Moreover, for $k \neq 1$, $\mathrm{Cauchy}(0, k)$ does not maximize differential entropy over all random variables satisfying Eq. (10). Notice that the feasible sets $\mathcal{D}_k$ and $\mathcal{D}(A)$ (Eqs. (13) and (12)) and Theorem 1 in `section-MR-B.tex` use Eq. (9) exclusively, so Theorem 1 is unaffected.
- **Lean counterexample**: `Papers.arxiv_2201_11383.exists_not_diffEntropy_le_of_integral_log_one_add_sq_eq` in `Papers/arxiv_2201_11383/CauchyMaxEntropy.lean` exhibits the uniform probability distribution $\mu = \mathrm{Unif}[-1/2, 1/2]$ and $k = \exp(\mathbb{E}_\mu[\ln(1 + X^2)] / 2) - 1 \in (0, 1/23]$, showing that $\mu$ satisfies Eq. (10) while achieving differential entropy $h(\mu) = 0 > \ln(4 \pi k) = h(\mathrm{Cauchy}(0, k))$ (and hence also violating Eq. (9)).
- **Formalized statement**: `Papers.arxiv_2201_11383.integral_log_one_add_sq_cauchyMeasure_unscaled` in `Papers/arxiv_2201_11383/CauchyMoments.lean` proves that $\mathrm{Cauchy}(0, k)$ satisfies Eq. (10) for every $k > 0$, while `Papers.arxiv_2201_11383.diffEntropy_le_of_integral_log_eq` and `Papers.arxiv_2201_11383.diffEntropy_eq_iff_cauchyMeasure` in `Papers/arxiv_2201_11383/CauchyMaxEntropy.lean` prove the sharp maximum-entropy inequality $h(\mu) \le \ln(4 \pi k)$ and unique attainment at $\mathrm{Cauchy}(0, k)$ under the scaled constraint Eq. (9).

## Source & Attribution

- **Title**: *On the Capacity of Zero-Drift First Arrival Position Channels in Diffusive Molecular Communication*
- **Authors**: Yen-Chi Lee, Min-Hsiu Hsieh
- **Copyright**: Copyright © 2022–2023 Yen-Chi Lee, Min-Hsiu Hsieh (retained under the Creative Commons Attribution 4.0 International license).
- **Source**: `arXiv:2201.11383v3` (<https://arxiv.org/abs/2201.11383>; initial preprint posted 2022, v3 submitted October 2023), published in *Proc. IEEE International Conference on Communications (ICC)*, 2024, DOI: <https://doi.org/10.1109/ICC51166.2024.10622901> (staged LaTeX source in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original work and this formalization are provided "as is", without warranties of any kind (see Section 5 of the CC BY 4.0 license at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2201_11383.lean`, `Papers/arxiv_2201_11383/*.lean`) and its accompanying documentation (`README.md`) constitute an AI-generated adaptation translating and formalizing the mathematical definitions, lemmas, and theorems of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, densities, zero-drift limits, the $1$-power dispersion measure $P_1$ (Axioms P1–P2), univariate and multivariate Cauchy properties, logarithmic moments, and maximum-entropy characterizations, and the closed-form Shannon capacities of the 2D and 3D zero-drift FAP channels (Theorems 1 and 2) alongside the additive Gaussian channel comparison (Table I). Numerical plot rendering in Figures 1 and 2 of the preprint is outside the formal scope.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2201_11383`.

## Section-to-Module Mapping

| Preprint Section / Appendix | Compiled `.tex` Source | Lean Module (`Papers/arxiv_2201_11383/`) | Key Declarations (`Papers.arxiv_2201_11383.*`) |
|:--- |:--- |:--- |:--- |
| Section II (Preliminary: differential entropy, $I(X;Y) = h(Y) - h(N)$, Gaussian capacity $C_{\text{G}}$) | `recap-A.tex` | `FAPChannel.lean`, `ChannelEntropy.lean`, `Capacity.lean` | `additiveCauchyKernel1D`, `additiveCauchyKernel2D`, `channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub`, `channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub`, `gaussianCapacity`, `capacity_gaussian` |
| Section III (Channel Model: $1$-power $P_1(\mathbf{X})$, Axioms P1–P2, $w_2(t;a)$) | `model-v1.tex` | `OnePower.lean`, `ChannelEntropy.lean` | `w2`, `w2_one_half`, `w2_three_halves_one`, `onePower`, `onePower_nonneg`, `onePower_eq_zero_iff`, `onePower_map_smul`, `integral_log_one_add_norm_div_onePower_sq`, `onePower_eq_of_mem_feasibleSet2D` |
| Section IV-A (2D and 3D FAP densities & zero-drift Cauchy limits) | `section-MR-A.tex` (Eqs. (5)–(8)) | `FAPChannel.lean` | `fapDensity2D`, `fapDensity2D_tendsto_zero_drift`, `fapDensity3D`, `fapDensity3D_zero_drift`, `fapDensity3D_tendsto_zero_drift`, `fapDensity3D_zero_drift_eq_bivariateCauchy` |
| Section IV-B & Appendix B (2D FAP capacity $C_{\text{2D,FAP}} = \ln(A/\lambda)$) | `section-MR-B.tex`, `Appendix-B.tex` (Eqs. (12)–(13), Theorem 1) | `CauchyMaxEntropy.lean`, `ChannelEntropy.lean`, `Capacity.lean` | `diffEntropy_le_of_integral_log_eq`, `diffEntropy_eq_iff_cauchyMeasure`, `feasibleSet1D`, `feasibleUnion1D`, `fapCapacity2D`, `capacity_2d_fap`, `capacity_2d_fap_achieving_iff` |
| Section IV-C & Table I (3D FAP capacity $C_{\text{3D,FAP}} = 2\ln(A/\lambda)$ & Gaussian comparison) | `section-MR-C.tex` (Eqs. (17)–(18), Theorem 2, Table I) | `CauchyMaxEntropy.lean`, `ChannelEntropy.lean`, `Capacity.lean` | `relDiffEntropy_le_of_integral_log_norm_sq_eq`, `relDiffEntropy_eq_iff_bivariateIsoCauchy`, `feasibleSet2D`, `feasibleUnion2D`, `fapCapacity3D`, `capacity_3d_fap`, `capacity_3d_fap_achieving_iff`, `gaussianCapacity_eq_fapCapacity2D`, `fapCapacity3D_eq_two_mul_fapCapacity2D` |
| Appendix A (Univariate, $p$-variate, and bivariate Cauchy PDFs, moments & differential entropies) | `Appendix-A.tex` (Appendix A, Eqs. (29)–(38)) | `MultivariateCauchy.lean`, `CauchyMoments.lean`, `CauchyMaxEntropy.lean` | `univariateCauchyPDF_eq`, `symmetricCauchyPDF_eq`, `multivariateCauchyPDF_eq`, `bivariateIsoCauchyPDF_eq`, `integral_log_one_add_quad_multivariateCauchy`, `diffEntropy_cauchyMeasure`, `cauchyEntropyConst`, `relDiffEntropy_multivariateCauchy`, `relDiffEntropy_bivariateIsoCauchy` |
| Appendix C (Cauchy addition closure & linear projections) | `recap-B.tex` (Lemmas 1–3) | `MultivariateCauchy.lean` | `hasLaw_add_cauchyMeasure_zero`, `conv_bivariateIsoCauchy`, `hasLaw_add_bivariateIsoCauchy`, `map_inner_multivariateCauchy`, `charFun_multivariateCauchy` |

## Mathematical Highlights

1. **Zero-Drift Reduction (`FAPChannel.lean`)**: Using the small-argument asymptotic $x K_1(x) \to 1$ as $x \to 0^+$, the 2D diffusive FAP transition density converges to the univariate Cauchy density $\mathrm{Cauchy}(x_1, \lambda)$ as the drift velocity $\mathbf{v} \to \mathbf{0}$, while the 3D diffusive FAP transition density converges to the isotropic bivariate Cauchy density $\mathrm{Cauchy}_2((x_1, x_2), \lambda^2 I_2)$.
2. **$1$-Power Dispersion Measure (`OnePower.lean`)**: For any probability measure $\mu$ on $\mathbb{R}^p$ with finite logarithmic moment $\mathbb{E}[\ln(1 + \|\mathbf{X}\|^2)] < \infty$, the equation $\mathbb{E}[\ln(1 + \|\mathbf{X} / P_1(\mathbf{X})\|^2)] = w_2((1 + p)/2; p/2)$ has a unique positive root whenever $\mu \neq \delta_0$ (and $P_1(\delta_0) = 0$), satisfying nonnegativity, Dirac-zero rigidity (Axiom P1), and absolute homogeneity $P_1(k\mathbf{X}) = |k| P_1(\mathbf{X})$ (Axiom P2).
3. **Closed-Form Zero-Drift FAP Capacities (`ChannelEntropy.lean`, `Capacity.lean`)**: Combining the Kemperman–Golden variational identity for additive Cauchy Markov kernels with the Cauchy maximum-entropy characterizations establishes $C_{\text{2D,FAP}} = \ln(A / \lambda)$ (Theorem 1) and $C_{\text{3D,FAP}} = 2 \ln(A / \lambda)$ (Theorem 2) for all $0 < \lambda \le A$, with unique capacity-achieving output distributions $Y^* \sim \mathrm{Cauchy}(0, A)$ and $\mathbf{Y}^* \sim \mathrm{Cauchy}_2(\mathbf{0}, A^2 I_2)$ and unique capacity-achieving input distributions $X^* \sim \mathrm{Cauchy}(0, A - \lambda)$ and $\mathbf{X}^* \sim \mathrm{Cauchy}_2(\mathbf{0}, (A - \lambda)^2 I_2)$ (including the zero-capacity boundary $A = \lambda$, where $X^* = \delta_0$).
