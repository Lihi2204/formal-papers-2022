# Continuous-Time Multi-Type Ehrenfest Model and Ornstein–Uhlenbeck Diffusion on a Star Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2201.03977v1` (`paper_arxiv.tex`), exported under `namespace Papers.arxiv_2201_03977` via `Papers/arxiv_2201_03977.lean`.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing `paper_arxiv.tex` (`arXiv:2201.03977v1`, *Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck diffusion on a star graph*, by Antonio Di Crescenzo, Barbara Martinucci, and Serena Spina). Each item below is paired with a compiling counterexample on the canonical carriers under the paper's standing assumptions together with the corresponding amended theorem in `namespace Papers.arxiv_2201_03977`.

---

### 1. Missing Leading-Coefficient Factor $2$ in the Residue Denominator $\beta_k$ (Section 3, Eq. (27))

- **Compiled location**: Section 3, Proposition 3.4, Eq. (27) (`paper_arxiv.tex`, lines 744–748).
- **Source statement**: For the $(N + 1)$-degree spectral polynomial
  $$P(x) = x \left[\prod_{r=0}^{N-1} (x + 2\mu(2r + 1)) + \prod_{r=0}^{N-1} (x + 2\mu(2r + 2))\right]$$
  with simple roots $0 = \alpha_0 > \alpha_1 > \dots > \alpha_N$ (1-indexed as $\alpha_1, \dots, \alpha_{N+1}$ in the manuscript), Eq. (27) writes
  $$\beta_k = \lim_{\eta \to \alpha_k} \frac{P(\eta)}{\eta - \alpha_k} = \prod_{\substack{s=1 \\ s \ne k}}^{N+1} (\alpha_k - \alpha_s).$$
- **Note**: Each degree-$N$ product inside the brackets is monic, so their sum has leading coefficient $2$, giving $P(x) = 2 \prod_{s} (x - \alpha_s)$ rather than $\prod_{s} (x - \alpha_s)$. Consequently, the derivative / difference-quotient limit at $\alpha_k$ carries an overall factor of $2$:
  $$\lim_{\eta \to \alpha_k} \frac{P(\eta)}{\eta - \alpha_k} = P'(\alpha_k) = 2 \prod_{s \ne k} (\alpha_k - \alpha_s).$$
  For $N = 1$ and $\mu = 1$, $P(x) = x((x + 2) + (x + 4)) = 2x(x + 3)$ has roots $\alpha_0 = 0$ and $\alpha_1 = -3$, so $\lim_{\eta \to 0} P(\eta)/\eta = 6$, whereas the unscaled product equals $\alpha_0 - \alpha_1 = 3$. Note that Proposition 3.4's transient expansion $p(0, t) = \rho(0) + 2 \sum_{k \ge 1} \frac{Q(\alpha_k)}{\beta_k} e^{\alpha_k t}$ remains valid once $\beta_k$ is defined via the limit $\lim_{\eta \to \alpha_k} P(\eta)/(\eta - \alpha_k) = P'(\alpha_k)$.
- **Formal counterexample & repair (`Papers/arxiv_2201_03977/SpectralPoly.lean`)**:
  - Counterexample: `Papers.arxiv_2201_03977.exists_tendsto_polyP_div_sub_ne_prod`
  - Amended identities: `Papers.arxiv_2201_03977.tendsto_polyP_div_sub_eq_polyPResidueDenom`, `Papers.arxiv_2201_03977.polyPResidueDenom_eq_two_mul_prod`, and `Papers.arxiv_2201_03977.two_mul_polyQ_div_polyP_eq_sum`

---

### 2. Multiplicative vs. Divisive Normalization Constant $c(\lambda, N)$ in Classical Ehrenfest Folding (Section 4, Remark 4.3)

- **Compiled location**: Section 4, Remark 4.3 (`paper_arxiv.tex`, lines 1054–1065).
- **Source statement**: Letting $\widetilde{q}_k = \binom{2N}{N - k} 4^{-N}$ ($k = -N, \dots, N$) denote the symmetric classical Ehrenfest stationary probabilities, line 1055 writes the normalization condition as the product
  $$c(\lambda, N) \left(\sum_{j=-N}^{0} \widetilde{q}_j + \sum_{j=0}^{N} \widetilde{q}_j\right) = 1,$$
  with $c(\lambda, N) = 4^{-N} \left\{2\binom{2N}{N} + \left[\binom{2N}{N - 1} + \binom{2N}{N + 1}\right] {}_2F_1(1, 1 - N; N + 2; -1)\right\}$ (line 1060), and then expresses the folded stationary probabilities as $\rho(k) = (\widetilde{q}_k + \widetilde{q}_{-k}) / c(\lambda, N)$ (line 1064).
- **Note**: For every $N \ge 1$, the hypergeometric expression in line 1060 evaluates to
  $$c(\lambda, N) = 1 + \binom{2N}{N} 4^{-N} = \sum_{j=-N}^{0} \widetilde{q}_j + \sum_{j=0}^{N} \widetilde{q}_j > 1.$$
  Because $c(\lambda, N)$ is already the divisor in $\rho(k) = (\widetilde{q}_k + \widetilde{q}_{-k}) / c(\lambda, N)$, the normalization identity holds with division by $c(\lambda, N)$, whereas the product in line 1055 equals $(1 + \binom{2N}{N} 4^{-N})^2 > 1$.
- **Formal counterexample & repair (`Papers/arxiv_2201_03977/StationaryDistribution.lean`)**:
  - Counterexample: `Papers.arxiv_2201_03977.ehrenfestNormConst_mul_sum_ne_one`
  - Amended identities: `Papers.arxiv_2201_03977.ehrenfestNormConst_eq_one_add`, `Papers.arxiv_2201_03977.sum_classicalEhrenfestProb_div_ehrenfestNormConst`, and `Papers.arxiv_2201_03977.stationaryProb_one_eq_classicalEhrenfest`

---

### 3. Subcritical Large-$N$ Variance and Coefficient of Variation Limits (Section 4, Proposition 4.4)

- **Compiled location**: Section 4, Proposition 4.4, Eqs. (39) and (40) (`paper_arxiv.tex`, lines 1180–1193 and proof lines 1212–1216).
- **Source statement**: For $0 < \varrho < 1$, Proposition 4.4 states
  $$\lim_{N \to \infty} \mathrm{Var}[\mathcal{N}] = \frac{3(1 - \varrho)^3}{8(1 + \varrho)^2 \left(\log\left[\frac{(1 + \varrho)^2}{4\varrho}\right]\right)^{5/2}} - \frac{145\varrho^4 + 492\varrho^3 + 374\varrho^2 + 12\varrho + 1}{128(1 - \varrho^2)^2}$$
  and the corresponding square-root expression for $\lim_{N \to \infty} \mathrm{CV}[\mathcal{N}]$.
- **Note**: In the proof (lines 1212–1216), the asymptotic approximation $\tilde{g}(\varrho, N)$ of Lemma 4.1 (Eq. (37)) is substituted directly into the exact finite-$N$ variance formula of Proposition 4.3, which multiplies $g(\varrho, N)$ by $N^2$. Although $\tilde{g}(\varrho, N) = (1 - \varrho) + \frac{\varrho(1 + \varrho)}{1 - \varrho} N^{-1} + c_{\mathrm{log}}(\varrho) N^{-2} + O(N^{-3})$ matches $g(\varrho, N)$ through $O(N^{-1})$ (recovering the exact mean limit $\varrho / (1 - \varrho)$), its $O(N^{-2})$ coefficient differs from that of $g(\varrho, N)$, altering the $O(1)$ constant limit of the $N^2$-weighted variance terms. In fact, at $\varrho = 10^{-3} \in (0, 1)$, the right-hand side of Eq. (39) (as well as the radicand in Eq. (40)) is strictly negative, whereas $\mathrm{Var}[\mathcal{N}] \ge 0$ for all $N$. Since $\binom{2N}{N + k} / \binom{2N}{N} \to 1$ pointwise as $N \to \infty$, the stationary distribution $\rho(k)$ converges to the geometric distribution $(1 - \varrho)\varrho^k$ on $\mathbb{N}$, yielding the exact subcritical limits
  $$\lim_{N \to \infty} \mathrm{Var}[\mathcal{N}] = \frac{\varrho}{(1 - \varrho)^2}, \qquad \lim_{N \to \infty} \mathrm{CV}[\mathcal{N}] = \frac{1}{\sqrt{\varrho}}.$$
- **Formal counterexamples & repairs (`Papers/arxiv_2201_03977/LargeNAsymptotics.lean`)**:
  - Counterexamples: `Papers.arxiv_2201_03977.paperFalseVarLimit_neg_at_milli`, `Papers.arxiv_2201_03977.exists_tendsto_statVar_ne_paperFalseVarLimit`, and `Papers.arxiv_2201_03977.exists_tendsto_statCV_ne_paperFalseCVLimit`
  - Repaired limits: `Papers.arxiv_2201_03977.tendsto_statVar_lt_one` and `Papers.arxiv_2201_03977.tendsto_statCV_lt_one`

---

### 4. Mode of the Stationary Spider Density $w(x)$ on $[0, \infty)$ when $\beta < 0$ (Section 5.1, Remark 5.3)

- **Compiled location**: Section 5.1, Remark 5.3 (`paper_arxiv.tex`, lines 1702–1704).
- **Source statement**: Under the standing parameter domain $\alpha > 0$, $\beta \in \mathbb{R}$, and $\sigma > 0$ of Proposition 5.3 (line 1629), Remark 5.3 states that the stationary marginal radial density $w(x)$ ($x \ge 0$) is unimodal with mode at $x = \beta$.
- **Note**: While the unnormalized Gaussian $\exp(-\frac{\alpha}{\sigma^2}(x - \beta)^2)$ on $\mathbb{R}$ peaks at $x = \beta$, the radial domain of the spider diffusion is $[0, \infty)$. When $\beta < 0$ (corresponding to subcritical drift $\lambda < \mu$ in Eq. (41)), $\beta \notin [0, \infty)$ and $w(x)$ is strictly decreasing on $[0, \infty)$, attaining its unique maximum on $[0, \infty)$ at the boundary $x = 0$. Across all $\beta \in \mathbb{R}$, $w(x)$ on $[0, \infty)$ is unimodal with unique mode at $x = \max(\beta, 0)$ (agreeing with $x = \beta$ whenever $\beta \ge 0$).
- **Formal counterexample & repair (`Papers/arxiv_2201_03977/SpiderStationary.lean`)**:
  - Counterexample ($\alpha = 1, \beta = -1, \sigma = 1$): `Papers.arxiv_2201_03977.exists_neg_beta_mode_ne_beta`
  - Amended theorems: `Papers.arxiv_2201_03977.isMaxOn_spiderMarginalDensity_max`, `Papers.arxiv_2201_03977.spiderMarginalDensity_eq_max_iff`, and `Papers.arxiv_2201_03977.isMaxOn_spiderMarginalDensity_of_nonneg`

## Source & Attribution

- **Title**: *Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck diffusion on a star graph*
- **Author(s)**: Antonio Di Crescenzo, Barbara Martinucci, Serena Spina
- **Copyright**: Copyright © 2022 Antonio Di Crescenzo, Barbara Martinucci, Serena Spina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03977 (`arXiv:2201.03977`, version `arXiv:2201.03977v1`, submitted 2022-01-11); DOI: https://doi.org/10.1002/mma.8123; *Mathematical Methods in the Applied Sciences* (Wiley, 2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: Formalizes every definition, construction, lemma, proposition, analytical remark, example, and Appendix A derivation in `paper_arxiv.tex` (`arXiv:2201.03977v1`). The star-graph state-space diagram in Figure 1 is modeled as the quasi-birth-death continuous-time Markov chain `starGenerator` on `Fin (N + 1) × Fin d`; Figures 2–9 and Tables 1–3 are illustrative numerical plots and evaluations of the proved closed-form formulas in Sections 3–5. An unreferenced secondary file `V2 paper su Arxive/paper_arxiv.tex` in the source archive is not `\input`-included by the main manuscript and is excluded from scope.
- **Statement discrepancies**: Four mathematical statement discrepancies in `arXiv:2201.03977v1` are paired with counterexamples on the canonical carriers and sharp amended theorems; see `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`arXiv:2201.03977v1`) | Principal Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2201_03977/Model.lean` | Section 2 (Eqs. (1)–(6)), Section 6 QBD state space | Star-graph QBD rate matrix `starGenerator`, verification as a conservative `Matrix.IsMarkovGenerator`, semigroup `starTransition`, transient probabilities `jointProb`, and joint Kolmogorov forward ODEs |
| `Papers/arxiv_2201_03977/Lumpability.lean` | Section 2 (Eqs. (7)–(9) & marginal forward equations), Section 3 (Eq. (10)) | Strong Markov lumpability (`ProbabilityTheory.IsStronglyLumpable`) onto radial occupancy `Fin (N + 1)`, lumped generator `marginalGenerator`, marginal forward ODEs, and generating functions `probGenFun`, `rayGenFun` |
| `Papers/arxiv_2201_03977/SpectralPoly.lean` | Section 3 & Appendix A (Lemma 3.1, Eqs. (24), (26)–(28)) | Spectral polynomials `polyQ`, `polyQEven`, `polyH`, `polyP`, Lemma 3.1 simple interlacing roots `polyPRoots`, residue denominators `polyPResidueDenom`, partial fraction expansion, and Gamma-ratio identities |
| `Papers/arxiv_2201_03977/GeneratingFunction.lean` | Section 3 (Propositions 3.1–3.3, Eqs. (13), (15), (20)–(21)) | First-order PDE for `probGenFun` (Proposition 3.1), characteristic integral solution (Proposition 3.2), and Gauss hypergeometric / Gamma Laplace transform of $p(0, t)$ (Proposition 3.3) |
| `Papers/arxiv_2201_03977/SymmetricTransient.lean` | Section 3 & Appendix A (Propositions 3.4 & 3.5, Eqs. (25)–(29), $N = 1$ examples) | Closed-form symmetric ($\lambda = \mu$) transient marginal probabilities $p(0, t)$ and $p(r, t)$ via Lerch Laplace uniqueness and recurrence induction (Propositions 3.4 & 3.5) |
| `Papers/arxiv_2201_03977/StationaryDistribution.lean` | Section 4 & Appendix A (Propositions 4.1–4.3, Remarks 4.1–4.4, Eqs. (30)–(36), Shannon entropy) | Ergodic convergence $\lim_{t\to\infty} p(k, t) = \rho(k)$ via primitivity of uniformized chains, hypergeometric stationary PGF and probabilities (Propositions 4.1 & 4.2), classical Ehrenfest folding, exact stationary moments (Proposition 4.3), and Shannon entropy bounds |
| `Papers/arxiv_2201_03977/LargeNAsymptotics.lean` | Sections 4 & 5.2, Appendix A (Lemma 4.1, Proposition 4.4, Eqs. (37)–(40), Stirling & critical-regime moment equivalences) | Parabolic-cylinder asymptotic equivalence $g(\varrho, N) \sim \tilde{g}(\varrho, N)$ (Lemma 4.1), supercritical/critical/subcritical large-$N$ limits of mean, variance, and CV (Proposition 4.4), and Stirling equivalences |
| `Papers/arxiv_2201_03977/DiffusionApproximation.lean` | Section 5 (Eq. (41), Propositions 5.1 & 5.2, Remark 5.1) | Diffusive scaling parameters, $C^2$ finite-difference convergence to the spider Fokker–Planck PDE and origin reflection/switching boundary conditions (Proposition 5.1, Remark 5.1), cumulative radial PDE (Proposition 5.2), and reflected zero-drift kernel witness |
| `Papers/arxiv_2201_03977/SpiderStationary.lean` | Section 5.1 (Proposition 5.3, origin probability-current balance, Remarks 5.2 & 5.3) | Truncated-Gaussian stationary densities `spiderMarginalDensity` and `spiderJointDensity` (Proposition 5.3), ODE uniqueness, long-time convergence of `reflectedZeroDriftSpiderKernel`, origin probability-current balance, and half-line unimodality at $\max(\beta, 0)$ |
| `Papers/arxiv_2201_03977/SpiderMoments.lean` | Section 5.1 (Proposition 5.4, general & $\beta = 0$ cases) | Closed-form stationary spider mean and variance in $(\alpha, \beta, \sigma)$ and $(\tau, \beta)$ coordinates, exact half-line Lebesgue integral evaluations, and strict positivity |
| `Papers/arxiv_2201_03977/SpiderParameterLimits.lean` | Section 5.1 (Properties (i) & (ii), lines 1750–1764) | Strict monotonicity and $\beta \to \pm\infty$, $\tau \to 0^+$, $\tau \to +\infty$ limits of stationary spider mean and variance via Komatu and Sampford hazard-ratio bounds |
| `Papers/arxiv_2201_03977/SpiderExamples.lean` | Sections 5.1–5.2 (Example 5.1 & Subsection 5.2) | All five switching matrices and stationary ray distributions in Example 5.1, plus Subsection 5.2 asymptotic equivalences $\rho(k) \sim w(k\epsilon)\epsilon$, $\Delta(k) \to 0$, $\mathbb{E}[\mathcal{N}] \sim \mathbb{E}[X/\epsilon]$, and $\mathrm{Var}[\mathcal{N}] \sim \mathrm{Var}[X/\epsilon]$ |
