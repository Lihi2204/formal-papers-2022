# Near-Field Channel Estimation in Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yu Lu and Linglong Dai, *Near-Field Channel Estimation in Mixed
LoS/NLoS Environments for Extremely Large-Scale MIMO Systems* (`arXiv:2205.03615v2`).

## Formalization Notes

All references below correspond to the compiled manuscript `LOS-CE-v3-black.tex` of
`arXiv:2205.03615v2` (Yu Lu and Linglong Dai, *Near-Field Channel Estimation in Mixed LoS/NLoS
Environments for Extremely Large-Scale MIMO Systems*).

1. **Section III-A, Eq. (13): sign of $\varphi$ in the expanded squared distance.**
   In the first line of Eq. (13), the Euclidean distance between transmitter element $(0, d_1)$
   and receiver element $(r\cos\theta - d_2\sin\varphi,\, r\sin\theta + d_2\cos\varphi)$ is
   $$r_{n_2, n_1} = \sqrt{(r\cos\theta - d_2\sin\varphi)^2 + (r\sin\theta + d_2\cos\varphi - d_1)^2}.$$
   Expanding the square yields
   $$r^2 + d_1^2 + d_2^2 + 2\bigl(r d_2 (\sin\theta\cos\varphi - \cos\theta\sin\varphi) - r d_1 \sin\theta - d_1 d_2 \cos\varphi\bigr),$$
   whose cross term is $r d_2 \sin(\theta - \varphi)$, whereas the second line of Eq. (13) writes
   $r d_2 \sin(\varphi + \theta)$. At $(r, \theta, \varphi, d_1, d_2) = (10, 0, \pi/6, 0, 1)$, the
   first expression equals $\sqrt{91}$ while the expanded expression equals $\sqrt{111}$
   (proved in `Papers.arxiv_2205_03615.erratum1_eq13_counterexample` and repaired in
   `Papers.arxiv_2205_03615.losDistanceSqGeom_eq` in [GradientsAndErrata.lean](Papers/arxiv_2205_03615/GradientsAndErrata.lean)).

2. **Appendix A, Eq. (53): missing overall minus sign (and omitted wavenumber $2\pi/\lambda$ in Eqs. (51)–(53)).**
   Using the paper's expanded distance $r_{n_2, n_1} = \sqrt{S(\varphi)}$ with
   $S(\varphi) = r^2 + d_1^2 + d_2^2 + 2(r d_2 \sin(\varphi + \theta) - r d_1 \sin\theta - d_1 d_2 \cos\varphi)$
   and kernel $f(x) = \frac{1}{x} e^{-j k x}$ (where Eqs. (51)–(53) drop the factor $k = 2\pi/\lambda$, i.e., specialize to $k = 1$),
   $\frac{\partial S}{\partial \varphi} = 2 d_2 (r\cos(\theta + \varphi) + d_1\sin\varphi)$ and
   $f'(\sqrt{S}) \frac{\partial S/\partial\varphi}{2\sqrt{S}}$ carries an overall minus sign:
   $$\frac{\partial f(\sqrt{S})}{\partial\varphi} = -d_2 \bigl(d_1\sin\varphi + r\cos(\theta + \varphi)\bigr)(1 + j k r_{n_2, n_1})\Gamma = -j d_2 \bigl(d_1\sin\varphi + r\cos(\theta + \varphi)\bigr)(r_{n_2, n_1} - j)\Gamma$$
   (at $k = 1$), whereas Eq. (53) omits the leading minus sign. At
   $(k, r, \theta, \varphi, d_1, d_2) = (1, 10, 0, 0, 0, 1)$, the true partial derivative is
   $-10(1 + j\sqrt{101})\Gamma$ while Eq. (53) evaluates to $+10(1 + j\sqrt{101})\Gamma$
   (proved in `Papers.arxiv_2205_03615.erratum2_app8_counterexample` and repaired in
   `Papers.arxiv_2205_03615.hasDerivAt_losKernel_expanded_phi` in
   [GradientsAndErrata.lean](Papers/arxiv_2205_03615/GradientsAndErrata.lean)).

3. **Minor algebraic typos absorbed by the formal definitions (no separate counterexample needed).**
   In Section II-B Eq. (4), Section II-C Eq. (9), and Section IV-A vs. Section IV-B Eq. (23), the
   paper varies the sign convention of the complex exponential and omits the $2\pi/\lambda$
   prefactor inside Eq. (23) and Appendix A Eqs. (51)–(53); in Section IV-A Eq. (22),
   `r \le 2(D_1+D_2)^2/\lambda` replaces the strict inequality `<` from `> \pi/8`
   (`mimoRD_threshold_iff` proves the exact `<` equivalence); in Section VI,
   `2(256 \cdot 0.003 + 128 \cdot 0.003)^2 / 0.006 = 442.368\,\mathrm{m}` and
   `4(256 \cdot 0.003)(128 \cdot 0.003) / 0.006 = 196.608\,\mathrm{m}` are rounded to `442.7` and
   `196.6` in the prose (`section6_rayleigh_values` proves the exact rational values); in
   Section V-A Algorithm 1 Steps 8–9, $\hat{\theta}^{(i+1)}$ appears where $\hat{\varphi}^{(i+1)}$
   is meant; and in Section V-C Eq. (38), $\mathbf{n}_u$ appears in the imaginary-part line for
   $\mathbf{n}_v$, while Eq. (41) omits the log in $\partial^2 \ln p / \partial h_{u,m}\partial h_{u,n}$
   (`gaussianLogLik_neg_hessian_eq_fisher` proves the standard Fisher information identity on $\ln p$).

## Source & Attribution

- **Title**: *Near-Field Channel Estimation in Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems*
- **Author(s)**: Yu Lu, Linglong Dai
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2205.03615 (`arXiv:2205.03615v2`); DOI: https://doi.org/10.1109/TCOMM.2023.3260242; arXiv cs.IT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formal definition, channel model factorization, Rayleigh-distance derivation, estimation
algorithm specification, Cramér-Rao lower bound derivation, and Appendix A gradient theorem is
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero custom axioms. Empirical simulation figures and
QuaDRiGa Monte Carlo benchmarks in Section VI are out of scope as numerical experiments, while the
analytical Rayleigh-distance benchmark values in Section VI (`442.368 m` and `196.608 m`) and the
three-region regime classification are formally verified.

## Module Map

| File | Paper Coverage |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2205_03615/Defs.lean) | System signal model, near-field array responses, polar transform, mixed LoS/NLoS channel model, MIMO-RD, MIMO-ARD, least-squares objective, vectorization, closed-form CRLB (Sections II–V) |
| [ChannelAndRayleigh.lean](Papers/arxiv_2205_03615/ChannelAndRayleigh.lean) | Pilot matrix aggregation, unit-norm and second-order spherical distance remainders, polar factorization, LoS non-degeneracy, exact MIMO-RD and MIMO-ARD derivations, three-region partition, Section VI numerical values |
| [EstimationAndCRLB.lean](Papers/arxiv_2205_03615/EstimationAndCRLB.lean) | Stage 1 LoS coarse search and coordinate descent monotonicity, Stage 2 NLoS residual OMP, Kronecker vectorization identity, real Gaussian log-likelihood Hessian, spectral inverse-trace inequality, CRLB optimality |
| [GradientsAndErrata.lean](Papers/arxiv_2205_03615/GradientsAndErrata.lean) | Appendix A matrix quadratic objective derivative, elementwise partial derivatives with respect to $r$, $\theta$, and $\varphi$, and compiling counterexamples for `## Formalization Notes` |
