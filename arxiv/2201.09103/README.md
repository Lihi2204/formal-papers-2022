# Formalization of `arXiv:2201.09103v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled LaTeX source `Nasir_Katheejah_21.tex` (`arXiv:2201.09103v1`, H. M. Nasir and Khadija Al Hasani, *Analysis of a new type of fractional linear multistep method of order two with improved stability*, 2022), together with Lean counterexamples and the amended statements formalized in `Papers/arxiv_2201_09103/`.

### 1. Section 2.4, Theorem 1 and Eq. (25) (lines 375–380)

- **Source statement**: Theorem 1 displays the stability region of an FLMM with generating function $\delta(\xi)$ in Eq. (25) as
  $$S = \{ \delta(\xi) : |\xi| > 1 \}.$$
- **Note**: Following Lubich (1986), the stability region of a causal convolution quadrature / FLMM is the complement of the image of the closed unit disk $\{ \xi \in \mathbb{C} : |\xi| \le 1 \}$ under $\delta(\xi)$ (i.e., $\mathbb{C} \setminus \{ \delta(\xi) : |\xi| \le 1 \}$, which under the inversion $\zeta = 1/\xi$ corresponds to $\mathbb{C} \setminus \{ \delta(1/\zeta) : |\zeta| \ge 1 \}$ rather than $\{ \delta(\xi) : |\xi| > 1 \}$). Taking $\{ \delta(\xi) : |\xi| > 1 \}$ includes unstable points and also overlaps the true stability region because $\delta$ is not injective across $\{ |\xi| \le 1 \}$ and $\{ |\xi| > 1 \}$.
- **Lean witnesses and amended statements**:
  - `Papers.arxiv_2201_09103.errata_thm1_nflmm2_one` (`StabilityRegion.lean`): for NFLMM2 at $\beta = 1$, where $\delta(\xi) = \frac{3}{2} - 2\xi + \frac{1}{2}\xi^2$, the point $\frac{3}{2} = \delta(4)$ belongs to $\{ \delta(\xi) : |\xi| > 1 \}$ yet lies outside `flmmStabilityRegion (nflmm2Weight 1)` (since $\delta(0) = \frac{3}{2}$ has root $\xi = 0$ in the closed unit disk), whereas $-1 = \delta(2 + i)$ lies inside `flmmStabilityRegion (nflmm2Weight 1)` while also belonging to $\{ \delta(\xi) : |\xi| > 1 \}$.
  - `Papers.arxiv_2201_09103.errata_thm1_grunwald_half` (`StabilityRegion.lean`): for the Grünwald weights at $\beta = 1/2$ with $\delta(\xi) = (1 - \xi)^{1/2}$, $1 = \delta(0) \notin S$ while $2i = \delta(5) \in S$.
  - Repaired characterizations: `Papers.arxiv_2201_09103.flmmStabilityRegion_grunwaldWeight` and `Papers.arxiv_2201_09103.flmmStabilityRegion_nflmm2Weight` prove $S = \mathbb{C} \setminus \{ \delta(\xi) : \|\xi\| \le 1 \}$ via Paley–Wiener invertibility in the discrete convolution Banach algebra $\ell^1(\mathbb{N}, \mathbb{C})$.

### 2. Section 3, Nodal Alignment (Eq. (28), line 446) and Remark 2 (line 523)

- **Source statements**:
  - Equation (28) prints
    $$y(t_{n - k + \beta/2}) = (1 + \beta/2) y(t_n - k h) - (\beta/2) y(t_n - (k - 1) h) + O(h^2).$$
  - Remark 2 (line 523) states *"When $\alpha = 1$, the new FLMM coincides with the BDF2 method..."*.
- **Note**:
  - In Eq. (28), the second evaluation point should be $t_n - (k + 1) h$ (corresponding to $t_{n - k - 1}$ in the immediately preceding prose on line 444 and producing the scheme in Eq. (29) on line 454). With $t_n - (k - 1) h$, the linear combination extrapolates in the reversed direction and leaves an $O(h)$ truncation error.
  - In Remark 2, the fractional order parameter of the method is $\beta$ rather than $\alpha$.
- **Lean witnesses and amended statements**:
  - `Papers.arxiv_2201_09103.errata_eq_align_printed_sign` (`GeneratingOrder.lean`): evaluates the printed right-hand side on the smooth linear function $y(t) = t$ and proves that the residual equals $\beta h$ (first-order rather than $O(h^2)$).
  - Amended statements: `Papers.arxiv_2201_09103.nodal_alignment_error_le` proves the $O(h^2)$ interpolation bound at $t_n - (k + 1) h$, and `Papers.arxiv_2201_09103.nflmm2Weight_one_order_eq_bdf2` formalizes the $\beta = 1$ coincidence with `LinearMultistep.bdf2`.

### 3. Section 3.1, Reformulated Scheme (Eq. (33), line 541)

- **Source statement**: Equation (33) writes the general reformulated FLMM scheme as
  $$\sum_{k=0}^n w_k y_{n-k} = \mathbf{w}_{0,n} * \mathbf{y}_{0,n} = w_0 y_n + \mathbf{w}_{1,n} * \mathbf{y}_{0,n-1} = \lambda h^\beta f_n.$$
- **Note**: The general right-hand side is $h^\beta f_n$ (as in Eq. (29), line 454, and Algorithm 2, line 582); the factor $\lambda$ appears only after specializing $f(t, y) = \lambda y(t) + s(t)$ in the linear test equation on line 546 (where the right-hand side becomes $h^\beta(\lambda y_n + s_n)$ on line 550).
- **Lean witness and amended statements**:
  - `Papers.arxiv_2201_09103.nflmm2LinearSeq_stray_lam_ne` (`ImplementationTests.lean`): for $\beta = 1$, $h = 1$, $t_0 = 0$, $\lambda = -1$, $s = 0$, and $y_0 = 1$, the first step $y_1 = 4/5$ satisfies $\sum_{k=0}^1 w_k y_{1-k} = h^\beta (\lambda y_1) = -4/5$, whereas multiplying by an extra $\lambda$ gives $+4/5 \neq -4/5$.
  - Amended formulations: `Papers.arxiv_2201_09103.nflmm2LinearSeq_solves_and_unique` and `Papers.arxiv_2201_09103.nflmm2StageResidual`.

### 4. Section 5, Definition 2 (lines 671–674) and Theorem 5 (lines 701–703)

- **Source statements**:
  - Definition 2 defines the wedge $S(\alpha)$ for an angle $\alpha$ as
    $$S(\alpha) = \{ \xi : |\arg(\xi) - \pi| \le \alpha \} = \{ \xi : |\arg(\xi)| > \alpha \}.$$
  - Theorem 5 states: *"The unstable region $S^c$ is bounded and symmetric about the real axis. Moreover, For $0 < \beta \le 1$, if $\Im(\xi) > 0$, then $\Re \delta(\xi) = \Re \delta(\bar{\xi}) > 0$ and $\Im \delta(\xi) = -\Im \delta(\bar{\xi}) < 0$."*
- **Note**:
  - In Definition 2, under the principal argument $\arg(\xi) \in (-\pi, \pi]$ (for $0 \le \alpha < \pi$), $\{ \xi \neq 0 : |\arg(\xi) - \pi| \le \alpha \}$ is only the upper half-cone $\{ \xi \neq 0 : \pi - \alpha \le \arg(\xi) \le \pi \}$ (for example, at $\alpha = \pi/4$, $\xi = -1 - i/2$ has $|\arg(\xi)| > 3\pi/4$ yet $\arg(\xi) < 0$, so $|\arg(\xi) - \pi| > \pi > \pi/4$). The full symmetric cone $\{ \xi \neq 0 : |\arg(\xi)| \ge \pi - \alpha \}$ of opening $2\alpha$ around the negative real axis $(-\infty, 0)$ is obtained from $|\arg(\xi) - \pi| \le \alpha$ only when $\arg(\xi) - \pi$ is interpreted modulo $2\pi$ (equivalently $\arg(\xi) \in [0, 2\pi)$ or $|\arg(-\xi)| \le \alpha$), and in either convention it differs from the second displayed formula $\{ \xi : |\arg(\xi)| > \alpha \}$. Moreover, line 680's identification of $A$-stability ($\Sigma_\beta = \{ \xi \neq 0 : |\arg(\xi)| > \beta\pi/2 \} \subseteq S$) with $A(\beta\pi/2)$-stability relies on that second formula $S(\alpha) = \{ \xi : |\arg(\xi)| > \alpha \}$ rather than the negative-real-axis cone `stabilityWedge` $S(\alpha) = \{ \xi \neq 0 : |\arg(\xi)| > \pi - \alpha \}$; under `stabilityWedge`, fractional $A$-stability of order $\beta$ matches $A(\pi - \beta\pi/2)$-stability (`isAStable_iff_isAAlphaStable`), while classical $A(\pi/2)$-stability matches $\{ \xi : \mathrm{Re}\,\xi < 0 \} \subseteq S$ (`isAAlphaStable_pi_div_two_iff`), as used on lines 782 and 803.
  - In Theorem 5, the positivity of $\mathrm{Re}\,\delta(\xi)$ and negativity of $\mathrm{Im}\,\delta(\xi)$ when $\mathrm{Im}(\xi) > 0$ hold on the closed unit disk $|\xi| \le 1$ (which is where the proof on lines 707–716 works), not for arbitrary $\xi \in \mathbb{C}$ with $\mathrm{Im}(\xi) > 0$.
- **Lean witnesses and amended statements**:
  - `Papers.arxiv_2201_09103.errata_def2_wedge_ne` (`AnalyticalStability.lean`): proves $\{ z \neq 0 : |\arg(z) - \pi| \le \pi/4 \} \neq \{ z \neq 0 : \pi/4 < |\arg(z)| \}$ via $z = i$. Amended definition: `Papers.arxiv_2201_09103.stabilityWedge`.
  - `Papers.arxiv_2201_09103.errata_thm4_outside_disk` (`StabilityComparison.lean`): proves that at $\beta = 1$ and $\xi = 2 + i$ ($\mathrm{Im}(\xi) = 1 > 0$, $\|\xi\| > 1$), $\delta(2 + i) = -1$ has $\mathrm{Re}\,\delta(2 + i) = -1 < 0$ and $\mathrm{Im}\,\delta(2 + i) = 0$. Amended theorems: `Papers.arxiv_2201_09103.re_nflmm2Gen_pos_of_im_pos` and `Papers.arxiv_2201_09103.im_nflmm2Gen_neg_of_im_pos` (assuming $\|\xi\| \le 1$).

### 5. Section 6, Displayed Formula for $\delta_{\mathrm{FBDF2}}(\xi)$ (line 820)

- **Source statement**: The displayed equation on line 820 prints
  $$\delta_{FBDF2}(\xi) = \left(\frac{3}{2} - 2\xi + \frac{1}{2}\right)^\beta.$$
- **Note**: The quadratic factor $\xi^2$ on the third term $\frac{1}{2}\xi^2$ is omitted in print (compare Section 2.4 line 399 and Remark 2 line 525, where the BDF2 polynomial is $\frac{3}{2} - 2\xi + \frac{1}{2}\xi^2$).
- **Lean witness and amended definition**:
  - `Papers.arxiv_2201_09103.errata_sec6_fbdf2_typo` (`StabilityComparison.lean`): proves that at $\beta = 1$, $(\frac{3}{2} - 2\xi + \frac{1}{2})^1$ differs from $\delta_{\mathrm{FBDF2}}(\xi) = (\frac{3}{2} - 2\xi + \frac{1}{2}\xi^2)^1$ at $\xi = 2$ and $\xi = i$.
  - Amended definition: `Papers.arxiv_2201_09103.fbdf2Gen` (`Preliminaries.lean`, `fbdf2Gen_eq`).

## Source & Attribution

- **Title**: *Analysis of a new type of fractional linear multistep method of order two with improved stability*
- **Author(s)**: H. M. Nasir, Khadija Al Hasani
- **Copyright**: Copyright © 2022 H. M. Nasir, Khadija Al Hasani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.09103 (`arXiv:2201.09103v1`, submitted 2022-01-22), `Nasir_Katheejah_21.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical theory, algorithms, stability analysis, and nonlinear test problem of H. M. Nasir and Khadija Al Hasani (`arXiv:2201.09103v1`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Fractional calculus and FIVP–Volterra equivalence (Sections 1 & 2.0–2.3)**: Left Riemann–Liouville fractional integrals and derivatives (`rlIntegral`, `rlDeriv`), left Caputo fractional derivatives (`caputoDerivAt`), Grünwald weights and closed-disk generating series $\sum_{k=0}^\infty g_k^{(\beta)} \xi^k = (1 - \xi)^\beta$ ($0 < \beta \le 1$, $\|\xi\| \le 1$), homogeneous boundary coincidence of Riemann–Liouville and Caputo derivatives, Taylor-polynomial reduction of general Caputo FIVPs to homogeneous origin Riemann–Liouville FIVPs, equivalence with second-kind Volterra integral equations, and uniqueness under a Lipschitz source condition via the fractional Grönwall inequality.
2. **Generating-function consistency characterization and $O(h^2)$ superconvergence (Sections 2.1, 2.3, 2.4 & 3)**: Equivalence of Volterra and Grünwald-type FLMM schemes under discrete causal convolution inversion ($\delta(\xi)\omega(\xi) = 1$), the generating-function order-$p$ consistency theorem $x^{-\beta}\delta(e^{-x}) = 1 + O(x^p)$ and asymptotic Riemann–Liouville derivative expansion (Theorem 2), $O(h)$ convergence of the Grünwald and integer-shift Grünwald approximations, $O(h^2)$ superconvergence of the shifted Grünwald approximation at $r = \beta / 2$, second-order nodal alignment, the closed-disk generating series $\delta(\xi) = (1 - \xi)^\beta ((1 + \frac{\beta}{2}) - \frac{\beta}{2}\xi)$, the exact asymptotic expansion $x^{-\beta}\delta(e^{-x}) = 1 - \frac{\beta(3\beta + 5)}{24}x^2 + O(x^3)$, order-2 consistency of NFLMM2 (Theorems 3–4), and the classical $\beta = 1$ bridge to `LinearMultistep.bdf2` (Remark 2).
3. **Stability region characterization, sectorial $A$-stability, and stability comparisons (Sections 2.4, 5 & 6)**: Paley–Wiener characterization of the FLMM linear stability region $S = \mathbb{C} \setminus \{ \delta(\xi) : \|\xi\| \le 1 \}$ via invertibility in the discrete convolution Banach algebra $\ell^1(\mathbb{N}, \mathbb{C})$, Mittag–Leffler exact test solutions $E_\beta(\lambda t^\beta) y_0$ and sectorial decay on $\Sigma_\beta = \{ \xi \neq 0 : |\arg(\xi)| > \beta\pi/2 \}$ for $0 < \beta \le 1$, boundedness, conjugate symmetry, and right-half-plane localization $\mathrm{Re}\,\delta(\xi) > 0$ and $\mathrm{Im}\,\delta(\xi) < 0$ for $\|\xi\| \le 1$ with $\mathrm{Im}(\xi) > 0$, $A$-stability, $A(\pi/2)$-stability, and unconditional stability of NFLMM2 for all $0 < \beta \le 1$ (Theorems 5–6 of Section 5), and positive-real-axis unstable-region intercept comparisons $0 < \delta_{\mathrm{FBDF2}}(-1) < \delta_{\mathrm{NFLMM2}}(-1) < \delta_{\mathrm{FAM1}}(-1)$ at $\xi = -1$ for $0 < \beta < 1$ together with $\beta \to 1^-$ limits (Section 6).
4. **Implementation algorithms and nonlinear test problem (Sections 3.1 & 4)**: Well-posedness and unique solvability of the linear solver (Algorithm 1), Newton–Raphson stage residual, exact Jacobian, limit soundness, and contractive unique solvability for the nonlinear solver (Algorithm 2), verification of the nonlinear benchmark exact solution $y(t) = t_+^{2\beta + 4} - 2 t_+^5$ of regularity $C^4(\mathbb{R})$ for all $0 < \beta \le 1$ (including $\beta \in \{0.4, 0.6, 0.8, 1.0\}$), and convergence of the dyadic computational order $p_{j+1} = \log(E_{j+1}/E_j)/\log(h_{j+1}/h_j)$ to $2$. Floating-point table entries in Table 1 and numerical plots in Figures 1–2 are represented via their underlying analytical equations, sectorial bounds, and asymptotic order theorems.

## Module Map

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2201_09103/Preliminaries.lean) | Sec. 1, Sec. 2.0–2.3 | Fractional operators, Grünwald weights & closed-disk series, FIVP–Volterra equivalence, Lipschitz uniqueness, FLMM/NFLMM2/FT2/FBDF/FAM1 definitions |
| [`GeneratingOrder/BromwichBase.lean`](Papers/arxiv_2201_09103/GeneratingOrder/BromwichBase.lean) | Sec. 2.4 | Scaled generating symbol, order-$p$ consistency definitions, Bromwich half-plane operational calculus & asymptotic expansion |
| [`GeneratingOrder.lean`](Papers/arxiv_2201_09103/GeneratingOrder.lean) | Sec. 2.1, 2.3, 2.4, Sec. 3 | Convolution quadrature equivalence, Theorem 2 consistency `iff`, GA/SGA $O(h)$ & $O(h^2)$ superconvergence, nodal alignment, NFLMM2 order-2 expansion & BDF2 bridge |
| [`StabilityRegion.lean`](Papers/arxiv_2201_09103/StabilityRegion.lean) | Sec. 2.4 | Recurrence stability, Paley–Wiener $\ell^1(\mathbb{N})$ invertibility, amended Theorem 1 stability region $S = \mathbb{C} \setminus \{ \delta(\xi) : \|\xi\| \le 1 \}$ |
| [`AnalyticalStability.lean`](Papers/arxiv_2201_09103/AnalyticalStability.lean) | Sec. 5 | Mittag–Leffler test solution $E_\beta(\lambda t^\beta)y_0$, sector $\Sigma_\beta$, $A(\alpha)$-/$A$-/unconditional stability definitions |
| [`StabilityComparison.lean`](Papers/arxiv_2201_09103/StabilityComparison.lean) | Sec. 5, Sec. 6 | Boundedness, symmetry, half-plane bounds, $A$-/$A(\pi/2)$-/unconditional stability of NFLMM2, FT2/FBDF2/FAM1 comparisons & $\beta \to 1^-$ limits |
| [`ImplementationTests.lean`](Papers/arxiv_2201_09103/ImplementationTests.lean) | Sec. 3.1, Sec. 4 | Algorithms 1–2 (linear & Newton–Raphson solvers), nonlinear test exact solution $y(t) = t_+^{2\beta+4} - 2t_+^5$, dyadic computational order $p_{j+1} \to 2$ |
