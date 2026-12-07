# On the Lack of Gaussian Tail for Rough Line Integrals along Fractional Brownian Paths

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the lack of Gaussian tail for rough line integrals along fractional Brownian paths*
- **Author(s)**: Horatio Boedihardjo, Xi Geng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2206.12161 (`arXiv:2206.12161v3`); DOI: https://doi.org/10.1007/s00440-023-01242-4; Probability Theory and Related Fields
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, unconditional Lean 4 formalization of Boedihardjo–Geng
(`arXiv:2206.12161`, `main.tex`) under **standard Lean axioms**
only (`propext`, `Classical.choice`, `Quot.sound`), with no additional custom axioms.

Every definition, construction, intermediate lemma, proposition, theorem, remark, and corollary in
the paper is proved faithfully on canonical fractional Brownian motion, Gaussian measure, and
fractional Sobolev / Cameron–Martin carriers:

- **Theorem 1.1 (Eq. (1.4))**: for a two-dimensional fractional Brownian motion $(X, Y)$ with Hurst
  parameter $H \in (1/4, 1/2)$, a $C_b^\infty$ integrand $\phi : \mathbb{R} \to \mathbb{R}$
  satisfying the uniform non-degeneracy condition Eq. (1.3), and every $\gamma > 2H + 1$, there
  exist $C_1, C_2 > 0$ such that
  $$\mathbb{P}\!\left(\left|\int_0^1 \phi(X_t) \, dY_t\right| > \lambda\right) \ge C_1 e^{-C_2 \lambda^\gamma} \qquad \forall \lambda > 0$$
  (`Papers.arxiv_2206_12161.roughLineIntegral_tail_lower`, as well as the $C_b^2$ variant
  `Papers.arxiv_2206_12161.roughLineIntegral_tail_lower_of_contDiff2`).
- **Lack of Gaussian tail**: `Papers.arxiv_2206_12161.roughLineIntegral_not_gaussian_tail`
  rules out any upper bound $D_1 e^{-D_2 \lambda^2}$.
- **Remark 1.2**: `Papers.arxiv_2206_12161.nonDegPhi_of_periodic_nonconstant` proves that every
  non-constant periodic $C^1$ function satisfies Eq. (1.3), and
  `Papers.arxiv_2206_12161.uniformlyElliptic_sin_spec` constructs the uniformly elliptic
  $C_b^\infty$ example $\phi(y) = 2 + \sin(c + y)$.
- **Corollary 1.3 (and the 2-component SDE Eq. (1.5))**: for $d \ge 2$ and $N \ge 2$,
  `Papers.arxiv_2206_12161.roughSDE_tail_lower` constructs explicit $C_b^\infty$ vector fields on
  $\mathbb{R}^N$ realizing Eq. (1.5), verifies the exact dyadic ODE solutions and their a.s. and
  $L^p$ convergence ($p \ge 1$), proves the Weibull lower tail for every $\gamma > 1 + 2H$, and
  proves sharpness of the Cass–Litterer–Lyons $1 + 2H$ exponent
  (`Papers.arxiv_2206_12161.roughSDE_cll_exponent_optimal`).
- **Section 4 constant-integrand remark**: `Papers.arxiv_2206_12161.roughLineIntegral_const_ae_eq`
  and `Papers.arxiv_2206_12161.hasLaw_roughLineIntegral_const` verify that
  $\int_0^1 c \, dY_t = c Y_1$ a.s. with exact centered Gaussian law.
- **Explicit model witness**: `Papers.arxiv_2206_12161.exists_mainTheorem_witness`
  constructs a concrete probability measure $P$ on `Fin 2 → ℝ≥0 → ℝ`, independent continuous
  measurable fBMs $(X, Y)$, and a uniformly elliptic $C_b^\infty$ function $\phi$ satisfying all
  hypotheses and the conclusion of Theorem 1.1.

Four minor stated-hypothesis or formula omissions in `main.tex` (Theorem 2.5 / Eq. (2.1) missing
$H < 1/2$, Lemma 3.14 missing $\rho\mu$, Lemma 3.17 missing the initial-value anchor
$u(0) = v(0)$, and Corollary 1.3 missing $d \ge 2$) are documented with formalized counterexamples
and sharp repairs under `## Formalization Notes` below.

## Formalization Notes

Source: Horatio Boedihardjo and Xi Geng, *"On the lack of Gaussian tail for rough line integrals
along fractional Brownian paths"*, `arXiv:2206.12161` (`main.tex`).

The following minor omissions in stated hypotheses or formulas appear in `main.tex`. Each item
below is accompanied by a formalized counterexample to the literal unadjusted statement (under
standard Lean axioms) together with the sharp corrected statement used in the rest of the proof.
None of these affect the main theorem (Theorem 1.1).

### 1. Fractional Sobolev norm representation (Theorem 2.5, Eq. (2.1), `main.tex:306–314`)

- **Statement in `main.tex`**: Definition 2.1 introduces fractional Brownian motion for
  $H \in (0, 1)$ (and the paragraph immediately following Eq. (2.1) at line 322 considers
  two-dimensional fBMs with $H \in (1/4, 1)$), while Theorem 2.5 (Eq. (2.1), lines 306–314) is
  stated without restricting to $H < 1/2$:
  $$\|f\|_{\mathcal{H}}^2 = \frac{1}{2} H (1 - 2H) \int_{\mathbb{R}^2} \frac{(\bar{f}(x) - \bar{f}(y))^2}{|x - y|^{2 - 2H}} \, dx \, dy.$$
- **Statement discrepancy**: For $H \ge 1/2$, the double integral diverges for non-zero
  compactly supported step functions such as $\mathbf{1}_{[0,1]}$, and the prefactor
  $\frac{1}{2} H(1 - 2H)$ is non-positive (zero at $H = 1/2$, strictly negative for
  $H \in (1/2, 1)$), whereas $\|f\|_{\mathcal{H}}^2 \ge 0$.
- **Counterexample & repair**: `Papers.arxiv_2206_12161.sobolevRep_counterexample_ge_half`
  (`Papers/arxiv_2206_12161/HolderEmbedding.lean`) proves that for $f = \mathbf{1}_{[0, 1]}$ and
  $H \in [1/2, 1)$, the double integral diverges (`lintegral` equals $\infty$) and the prefactor is
  zero (for $H = 1/2$) or strictly negative (for $H > 1/2$), making the right-hand side
  non-positive while the true norm squared is $R(1, 1) = 1$. Restricting to $H \in (0, 1/2)$
  restores the exact identity (used throughout Section 3, where $H \in (1/4, 1/2)$).

### 2. Missing $\rho\mu$ factor in Lemma 3.14 (`main.tex:833–847`)

- **Statement in `main.tex`**: Line 844 states
  $$\big|\phi(\rho \mu h_\alpha(v + k)) - \phi(\rho \mu h_\alpha(v + k - u))\big| \ge \frac{\eta}{4} \big|h_\alpha(v + k) - h_\alpha(v + k - u)\big|,$$
  omitting the factor $\rho \mu$ on the right-hand side. The proof in `main.tex` line 874
  correctly derives the factor $\rho \mu$:
  $$\big|\phi(\rho \mu h_\alpha(v + k)) - \phi(\rho \mu h_\alpha(v + k - u))\big| \ge \frac{\eta}{4} \big|\rho \mu h_\alpha(v + k) - \rho \mu h_\alpha(v + k - u)\big|.$$
- **Statement discrepancy**: When $\rho \mu < 1$ (e.g., $\phi(y) = \frac{1}{M}\sin(M y)$ with
  $M = 8 \cdot 2^\alpha \pi / \operatorname{osc}(h_\alpha)$ and $r = \pi / M$, giving
  $\rho \mu = 1/8$), $\phi \in C_b^\infty(\mathbb{R})$ satisfies $\|\phi''\|_\infty \le M$ and the
  non-degeneracy condition with $\eta = 1$, yet $|\phi(a) - \phi(b)| \le |a - b|$ implies that
  the left-hand side is at most $\frac{1}{8} |h_\alpha(v + k) - h_\alpha(v + k - u)|$, which is
  strictly smaller than $\frac{\eta}{4} |h_\alpha(v + k) - h_\alpha(v + k - u)|$ whenever
  $h_\alpha(v + k) \ne h_\alpha(v + k - u)$.
- **Counterexample & repair**:
  `Papers.arxiv_2206_12161.compositionLemma_counterexample_missing_factor`
  (`Papers/arxiv_2206_12161/HolderEmbedding.lean`) refutes the literal inequality without $\rho \mu$
  using $\phi(y) = \frac{1}{M}\sin(M y) \in C_b^\infty(\mathbb{R})$. The repaired statement with
  $\frac{\eta}{4} \rho \mu$ is proved in `Papers.arxiv_2206_12161.composition_lower_bound`
  (`Papers/arxiv_2206_12161/WeierstrassGrowth.lean`) and used in the proof of Lemma 3.15 (note
  also that in `main.tex` lines 936 and 987, the squared lower bounds Eq. (3.17) and Eq. (3.18)
  carry $\rho \mu$ rather than $(\rho \mu)^2$; this is handled cleanly in
  `Papers/arxiv_2206_12161/JGrowth.lean`).

### 3. Missing initial-value anchor in Lemma 3.17 (`main.tex:1082–1095`)

- **Statement in `main.tex`**: Lemma 3.17 (Eq. (3.24)) states the continuity bound
  $$|J(u) - J(v)| \le C \big(\|u - v\|_{H - \delta}^2 + \|u - v\|_{H - \delta} \|v\|_\alpha^\sigma + \|u - v\|_{H - \delta}^\beta \|v\|_\alpha^{2\beta}\big)$$
  for all continuous paths $u, v : [0, 1] \to \mathbb{R}$ with $\|u - v\|_{H - \delta} \le 1$, where
  $\|\cdot\|_\gamma$ denotes the $\gamma$-Hölder seminorm.
- **Statement discrepancy**: Because the Hölder seminorm $\|u - v\|_{H - \delta}$ is blind to
  constant shifts, shifting $u$ by a constant $c$ (e.g., $u(t) = v(t) + \pi/2$ with $\phi = \sin$)
  gives $\|u - v\|_{H - \delta} = 0$ so the right-hand side vanishes, while $J(v + \pi/2) \ne J(v)$
  in general. In the proof (`main.tex:1157`), the bound
  $|B_{s,t}| \le C \|\phi''\|_\infty \|u - v\|_{H-\delta} \|v\|_\alpha |t - s|^\alpha$ relies on
  $|u_s - v_s| \le \|u - v\|_{H - \delta}$, which requires $u(0) = v(0)$ (satisfied in every
  application in Section 3.2, where $u(0) = v(0) = 0$).
- **Counterexample & repair**:
  `Papers.arxiv_2206_12161.sobolevTriFunctional_counterexample_unanchored`
  (`Papers/arxiv_2206_12161/JGrowthLocal.lean`) constructs continuous paths
  $u(t) = \frac{\pi}{4} t + \frac{\pi}{2}$ and $v(t) = \frac{\pi}{4} t$ with $\phi = \sin$, where
  $\|u - v\|_{H-\delta} = 0$ yet $J(u) \ne J(v)$. Adding the anchor $u(0) = v(0)$ yields the exact
  bound proved in `Papers.arxiv_2206_12161.sobolevTriFunctional_continuity_est`
  (`Papers/arxiv_2206_12161/SobolevGrowth.lean`).

### 4. Missing dimension condition $d \ge 2$ in Corollary 1.3 (`main.tex:190–210`)

- **Statement in `main.tex`**: Corollary 1.3 states that for a $d$-dimensional fractional Brownian
  motion $(B^\alpha)_{\alpha = 1}^d$ with $H \in (1/4, 1/2)$ and any $\gamma > 1 + 2H$, there
  exist $C_b^\infty$ vector fields $(V_\alpha)_{\alpha = 1}^d$ in $\mathbb{R}^N$ whose rough SDE
  solution satisfies $\mathbb{P}(|U_1 - x| > \lambda) \ge C_1 e^{-C_2 \lambda^\gamma}$ for all
  $\lambda > 0$, without stating $d \ge 2$ (and $N \ge 2$ for the two-component realization in
  Eq. (1.5)).
- **Statement discrepancy**: When $d = 1$, a single autonomous $C_b^\infty$ vector field $V$ in
  $\mathbb{R}^N$ with $\|V\|_\infty \le M$ solves the geometric rough SDE via the Doss–Sussmann
  flow $U_t = \Phi(B_t, x)$ ($\Phi' = V(\Phi)$, $\Phi(0) = x$), which satisfies
  $|U_1 - x| \le M |B_1|$. Since $B_1 \sim \mathcal{N}(0, 1)$, this enforces a Gaussian upper tail
  $\mathbb{P}(|U_1 - x| > \lambda) \le e^{-\lambda^2 / (2 (M + 1)^2)}$, contradicting any lower
  bound $C_1 e^{-C_2 \lambda^\gamma}$ with $\gamma \in (1 + 2H, 2)$.
- **Counterexample & repair**: `Papers.arxiv_2206_12161.roughSDE_counterexample_d_eq_one`
  (`Papers/arxiv_2206_12161/MainTheorem.lean`) proves this Gaussian upper tail and refutes the
  sub-Gaussian lower bound for $d = 1$. Requiring $d \ge 2$ and $N \ge 2$ yields the full
  Corollary 1.3 and optimality of the Cass–Litterer–Lyons $1 + 2H$ exponent in
  `Papers.arxiv_2206_12161.roughSDE_tail_lower` and
  `Papers.arxiv_2206_12161.roughSDE_cll_exponent_optimal`.

## Module Map

### Supporting `PaperLib` Fractional Brownian Motion Foundations

| Module | Mathematical Content |
|---|---|
| `PaperLib/Probability/StochasticProcess/FbmSmallBall.lean` | Small-ball probability lower bound for 1D fBM in Hölder norm (Lemma 3.19) |
| `PaperLib/Probability/StochasticProcess/FbmSobolevSpace.lean` | Fractional Sobolev Hilbert space $\mathcal{H} = W^{\frac{1}{2}-H,2}$ and Gagliardo seminorm |
| `PaperLib/Probability/StochasticProcess/FbmSobolevApproximation.lean` | Dyadic step and cell-average approximations in $\mathcal{H}$ |
| `PaperLib/Probability/StochasticProcess/FbmSobolevDensity.lean` | Density of dyadic step functions in $\mathcal{H}$ and $\mathcal{H}$-norm representation |
| `PaperLib/Probability/StochasticProcess/FbmCameronMartin.lean` | Intrinsic Cameron–Martin space $\bar{\mathcal{H}}$, Paley–Wiener map $\mathcal{I}_1$, and isometric isomorphism $\mathcal{R}$ (Theorem 2.4) |
| `PaperLib/Probability/StochasticProcess/FbmCameronShift.lean` | Cameron–Martin quasi-invariance / shift theorem for fBM |
| `PaperLib/Probability/StochasticProcess/FbmHolderInclusion.lean` | Continuous inclusion $C^\alpha_0([0,1]) \hookrightarrow \bar{\mathcal{H}}$ (Lemma 3.3) |

### Paper Modules (`Papers/arxiv_2206_12161/`, `namespace Papers.arxiv_2206_12161`)

| Module | Paper Section / Labels | Key Declarations |
|---|---|---|
| `Weierstrass.lean` | Section 3.2.2 (Eq. (3.9), Lemma 3.9, Lemma 3.10, Lemma 3.12) | `weierstrassPath`, `weierstrassLow_lipschitz_bound`, `weierstrassHigh_holder_bound`, `weierstrassHigh_limsup_ratio_eq_top`, `weierstrassPath_oscillation_pos` |
| `WeierstrassGrowth.lean` | Section 3.2.3–3.2.4 (Lemma 3.13, Lemma 3.14, Lemma 3.16 / Eq. (3.19)) | `second_order_taylor_lower_bound`, `composition_lower_bound`, `weierstrassHighTail_l2_lower_bound` |
| `SobolevFunctional.lean` | Section 2–3 (`I(x)`, `J(x)`, Lemma 3.5, Weibull optimization) | `dyadicPLI`, `dyadicPLI_holder_sub_bound`, `sobolevVarFunctional`, `sobolevTriFunctional`, `weibull_tail_optimization` |
| `SobolevEstimates.lean` | Section 3.2.1 (Lemma 3.7, Eq. (3.8)) | `sobolevVarFunctional_sub_tri_bound` |
| `SobolevGrowth.lean` | Section 3.2.5 (Lemma 3.17, Eq. (3.24)) | `sobolevTriFunctional_continuity_est` |
| `JGrowth.lean` | Section 3.2.4 (Lemma 3.15, Eq. (3.22)) | `sobolevTriFunctional_weierstrass_growth`, `sobolevTriFunctional_weierstrass_growth_large` |
| `JGrowthLocal.lean` | Section 3.2.5 (Lemma 3.18, Lemma 3.17 counterexample) | `sobolevTriFunctional_localisation`, `exists_localisation_params`, `sobolevTriFunctional_counterexample_unanchored` |
| `HolderEmbedding.lean` | Section 3.1, 3.2.5 & 2 (Lemma 3.19, Lemma 3.3, counterexamples) | `fbm_smallBall_holderSeminorm`, `holder_continuous_embedding_fbmSobolev`, `sobolevRep_counterexample_ge_half`, `compositionLemma_counterexample_missing_factor` |
| `RoughLineIntegral.lean` | Section 2 & 3.1 (dyadic bilinear & rough line integrals) | `dyadicRoughLineIntegral`, `roughLineIntegral`, `semiDiscreteRoughIntegral` |
| `RoughLineConvergence.lean` | Section 2 & 3.1 (a.s. and $L^p$ convergence for all $p \ge 1$) | `tendsto_ae_dyadicRoughLineIntegral`, `tendsto_Lp_dyadicRoughLineIntegral` |
| `ConditionalVariance.lean` | Section 3.1 & 3.3 (Lemma 3.2, Proposition 3.1, Step 1) | `roughLineIntegral_tail_ge_exp_condVar_tail` |
| `TailEstimates.lean` | Section 3.2 (Proposition 3.6, Step 2) | `sobolevTriFunctional_tail_lower`, `sobolevVarFunctional_tail_lower` |
| `MainTheorem.lean` | Section 1, 3.3, 4 (Theorem 1.1, Remark 1.2, Corollary 1.3, witness) | `nonDegPhi`, `roughLineIntegral_tail_lower`, `roughLineIntegral_not_gaussian_tail`, `roughSDE_tail_lower`, `roughSDE_cll_exponent_optimal`, `roughSDE_counterexample_d_eq_one`, `exists_mainTheorem_witness` |
| `../arxiv_2206_12161.lean` | Umbrella export | Publicly imports all 13 paper modules |
