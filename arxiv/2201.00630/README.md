# A Generalized Lerche-Newberger Formula (`arXiv:2201.00630`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *A Generalized Lerche-Newberger Formula* by Parker Kuklinski, Michael Warnock, and David A. Hague (`lercheNewbergerArxiv.tex`, `arXiv:2201.00630`).

All theorems and counterexamples in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with eight local statement discrepancies repaired and witnessed by formalized counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Generalized Lerche-Newberger Formula*
- **Author(s)**: Parker Kuklinski, Michael Warnock, David A. Hague
- **Copyright**: Copyright © 2022 Parker Kuklinski, Michael Warnock, David A. Hague (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00630v1 (`arXiv:2201.00630v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2201_00630`)

- `Papers/arxiv_2201_00630.lean`: Root export importing the four paper modules.
- [`AppendixGlobalMax.lean`](Papers/arxiv_2201_00630/AppendixGlobalMax.lean): Appendix A (Eqs. (34)–(47)) and Section 2 (Eqs. (8)–(10)) — difference function `diffFn`, first and second derivative tests, monotonicity of local maxima increments via `omegaFn`, Euler–Maclaurin asymptotics of `f(θ_2) - f(θ_0)`, global maximum location at `θ_{2n}`, and the uniform `O(1)` upper bound.
- [`LercheNewberger1D.lean`](Papers/arxiv_2201_00630/LercheNewberger1D.lean): Section 2 (Eqs. (1)–(13)) — alternating trigonometric Lerch partial sums `fPartialSum`/`gPartialSum`, logarithmic-singularity dominating bound, symmetric/one-sided Lerch series, dominated convergence interchange, and the 1D Lerche–Newberger formula (`lercheNewberger_1d`, `lercheNewberger_1d_split`, `lercheNewberger_1d_eq4`).
- [`GeneralizedAnger.lean`](Papers/arxiv_2201_00630/GeneralizedAnger.lean): Section 3 (Eqs. (14)–(22), Figure 1) — two-dimensional generalized Bessel function `genBessel2D`, generalized Anger function `genAnger`, integer-order and strip decay bounds, Fubini/dominated-convergence interchange, the `0 ≤ γ ≤ 1/2` formula, triangle regions `deltaPlus`/`deltaMinus`, and repaired Eq. (22) for `1/2 < γ ≤ 1`.
- [`Applications.lean`](Papers/arxiv_2201_00630/Applications.lean): Section 4 (Eqs. (23)–(33), Figure 3) — Berns et al. persistent-qubit transition rate `qubitTransitionRate`, repaired partial-fraction and closed-form Bessel evaluations, unalternated Lerch kernels `lerchUnaltKernel`, diagonal-split subregions `tildeDeltaPlus`/`tildeDeltaMinus`, sign-weighted double integral `genAngerSignDoubleIntegral`, and repaired Eq. (33) for generalized Anger and generalized 2D Bessel square sums.

### Reusable Mathematical Infrastructure (`PaperLib`)

- `PaperLib/Analysis/SpecialFunctions/BesselProductIntegral.lean`: Cauchy's trigonometric Beta–Cosine integral (`Complex.integral_cos_cpow_mul_cos`, `Real.integral_cos_rpow_mul_cos`) and Watson's Bessel product integral formula (`Complex.besselJ_mul_besselJ_eq_integral`, `Real.besselJ_mul_besselJ_eq_integral`, Eq. (2)).
- `PaperLib/Analysis/Fourier/AlternatingLogSeries.lean`: Alternating logarithmic cosine and sawtooth series, uniform and logarithmic-singularity partial-sum estimates, local integrability of `|log(1 + cos θ) + log 2|`, one-sided and symmetric Lerch/cotangent series, and shifted/unalternated Lerch exponential series (`Fourier.tendsto_sum_*`, `Fourier.posAlternatingLerchLimit`, `Fourier.negAlternatingLerchLimit`).

## Paper Correspondence

| Source section & equations | Lean declarations |
| :--- | :--- |
| Section 2, Eq. (1) | `lercheNewberger_1d`, `lercheNewberger_1d_split` |
| Section 2, Eq. (2) | `Complex.besselJ_mul_besselJ_eq_integral` |
| Section 2, Eqs. (3)–(4) | `lercheTerm1D_eq_integral`, `sum_lercheTerm1D_eq_integral`, `sum_lercheTerm1D_split_asym`, `sum_lercheTerm1D_split`, `lercheNewberger_1d_eq4` |
| Section 2, Eqs. (5)–(7) | `fPartialSum`, `gPartialSum`, `fPartialSum_sub_logSeries_eq`, `fPartialSum_triangle_bound`, `tendsto_cosLogSeries` |
| Section 2, Eqs. (8)–(11) | `diffFn_last_extremum_eq`, `cosPartialSum_sub_limit_le`, `abs_cosPartialSum_le_eq11`, `norm_fPartialSum_le`, `norm_gPartialSum_le` |
| Section 2, Eq. (12) | `eq12_cos`, `eq12_sin`, `erratum_eq12_sin_at_pi`, `erratum_eq12_sin_at_pi_half` |
| Section 2, Eq. (13) | `tendsto_lerchePos1D`, `tendsto_lercheNeg1D`, `lercheLimit1D_eq_eq13`, `lercheLimit1D_eq_rhs` |
| Section 3, Eqs. (14)–(15) | `genBessel2D`, `summable_norm_genBessel2D`, `summable_genBessel2D`, `genAnger`, `genAnger_two_zero_eq_genBessel2D` |
| Section 3, decay (`line 138`) | `genAnger_int_norm_le`, `genAnger_int_decay`, `genAnger_strip_norm_le`, `genAnger_strip_decay_one`, `erratum_line138_nonint_counterexample` |
| Section 3, Eqs. (16)–(20) | `lerchKernel`, `lercheNewberger_genAnger_eq17`, `lercheNewberger_genAnger_eq18`, `lercheNewberger_genAnger_fubini`, `lercheNewberger_genAnger_hasSum_le_half`, `lercheNewberger_genAnger_tsum_le_half`, `lercheNewberger_genAnger_le_half`, `erratum_eq16_gamma_zero_not_summable` |
| Section 3, Eqs. (21)–(22), Fig. 1 | `deltaPlus`, `deltaMinus`, `fig1_triangle_corners`, `lercheNewberger_genAnger_doubleIntegral`, `lercheNewberger_genAnger_gt_half`, `lercheNewberger_genAnger_gt_half_complex`, `erratum_eq22_counterexample` |
| Section 4, Eqs. (23)–(25) | `qubitTransitionRate`, `qubitMuPlus`, `qubitMuMinus`, `summable_qubitTransitionRate`, `qubitTransitionRate_partialFractions`, `qubitTransitionRate_closedForm`, `qubitTransitionRate_zero_drive`, `erratum_eq24_counterexample`, `erratum_eq25_counterexample` |
| Section 4, Eqs. (26)–(30), Fig. 3 | `lerchUnaltKernel`, `eq27_lerch_pos`, `eq28_lerch_neg`, `tildeDeltaPlus`, `tildeDeltaMinus`, `genAnger_sq_lercheNewberger_eq29`, `genAnger_sq_lercheNewberger_eq30` |
| Section 4, Eqs. (31)–(33) | `genAngerSignDoubleIntegral`, `tildeDelta_sum_integral`, `tildeDelta_sub_integral`, `genAnger_sq_lercheNewberger`, `genBessel2D_sq_lercheNewberger`, `erratum_eq33_counterexample` |
| Appendix A, Eqs. (34)–(39) | `diffFn`, `hasDerivAt_diffFn`, `extremumPt`, `hasDerivAt_diffFn_extremumPt_eq_zero`, `secondDeriv_diffFn_extremumPt_even_neg`, `omegaFn`, `hasDerivAt_omegaFn`, `omegaFn_deriv_pos`, `diffFn_maxima_diff_lt`, `erratum_eq37_counterexample`, `erratum_eq39_counterexample` |
| Appendix A, Eqs. (40)–(47) | `diffFn_two_sub_zero`, `log_cos_asymptotic`, `riemannIntegrand`, `ciIntegralConst`, `split_even_odd_sum`, `even_sum_eq_riemann`, `even_sum_asymptotic`, `odd_sum_asymptotic`, `diffFn_two_sub_zero_asymptotic`, `exists_globalMax_at_last_extremum`, `diffFn_last_extremum_isBigO`, `exists_const_diffFn_le` |

## Formalization & Non-Degeneracy Notes

- **Explicit non-degeneracy assumptions**: Eq. (1) and Eq. (2) require `z ≠ 0` when $\mathrm{Re}(\alpha + \beta) \le 0$ (`lercheNewberger_1d` and `Complex.besselJ_mul_besselJ_eq_integral` assume `z ≠ 0` uniformly); Eqs. (23)–(25) make explicit `Γ₂ ≠ 0` and `ω ≠ 0` (plus `A ≠ 0` in `qubitTransitionRate_closedForm`, with `A = 0` handled separately by `qubitTransitionRate_zero_drive`).
- **Odd partial sums in Eq. (8)–(11)**: Appendix A establishes the `O(1)` bound on `diffFn n` for even truncation indices `2 * n` (`exists_const_diffFn_le`); `LercheNewberger1D.cosPartialSum_sub_limit_le` absorbs the single `(2n + 1)`-st term of magnitude at most `1` so Eq. (11) holds for all `N : ℕ`.
- **Prose and figure caption discrepancies**: In `Figure_2.pdf` (`lercheNewbergerArxiv.tex:197`), the caption swaps the Blue and Red curve labels relative to the plot legend and prints `ω = 0.07` instead of `ω = 1.0` shown in the figure legend (`Red: Γ₂ = 3, ε = 2.1, ω = 1.0`; `Blue: Γ₂ = 10, ε = 1.3, ω = 2.0`; `Green: Γ₂ = 1, ε = 0.6, ω = 3.0`). At `lercheNewbergerArxiv.tex:200`, the second harmonic modulation term prints `B_k cos(2πvkt)` in place of `B_k sin(2πvkt)`.

## Formalization Notes

During the Lean 4 formalization of *A Generalized Lerche-Newberger Formula* by Parker Kuklinski, Michael Warnock, and David A. Hague (`arXiv:2201.00630v1`, `lercheNewbergerArxiv.tex`), eight local statement discrepancies were identified between the literal printed formulas or figures and the valid mathematical statements. Each discrepancy is witnessed by a formalized counterexample under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2201_00630`, together with a proved sharp repair.

1. **Eq. (12) sine boundary at $\theta = \pm\pi$ (`lercheNewbergerArxiv.tex:118–120`)**
   - **Printed statement**: Eq. (12) asserts both
     $\sum_{n=-\infty}^\infty \frac{(-1)^n}{n+\mu}\cos(n\theta) = \frac{\pi\cos(\mu\theta)}{\sin(\pi\mu)}$ and
     $\sum_{n=-\infty}^\infty \frac{(-1)^n}{n+\mu}\sin(n\theta) = -\frac{\pi\sin(\mu\theta)}{\sin(\pi\mu)}$
     for all $\theta \in [-\pi, \pi]$.
   - **Discrepancy**: The cosine series converges on the closed interval $[-\pi, \pi]$, whereas at the endpoints $\theta = \pm\pi$ every symmetric partial sum of the sine series vanishes ($\sin(n\pi) = 0$) while the right-hand side equals $\mp\pi \ne 0$.
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2201_00630.erratum_eq12_sin_at_pi` (for all $\mu \in \mathbb{C} \setminus \mathbb{Z}$) and `Papers.arxiv_2201_00630.erratum_eq12_sin_at_pi_half` (explicit witness at $\mu = 1/2$).
     - Repairs: `Papers.arxiv_2201_00630.eq12_cos` on $[-\pi, \pi]$ and `Papers.arxiv_2201_00630.eq12_sin` on the open interval $(-\pi, \pi)$.

2. **Section 3 asymptotic decay of $A_\alpha(\mathbf{x}, \mathbf{y})$ for non-integer complex orders (`lercheNewbergerArxiv.tex:138`)**
   - **Printed statement**: Section 3 states that for fixed $\mathbf{x}, \mathbf{y} \in \mathbb{C}^m$, $A_\alpha(\mathbf{x}, \mathbf{y}) = O(\alpha^{-k})$ for all $k > 0$ as $|\alpha| \to \infty$.
   - **Discrepancy**: This super-polynomial decay holds for integer orders $n \in \mathbb{Z}$ (where the integrand is $2\pi$-periodic and boundary terms cancel under integration by parts), but fails along non-integer real rays and imaginary axes. Specifically, at $\mathbf{x} = \mathbf{y} = 0$, $A_{n + 1/2}(0, 0) = (-1)^n / (\pi (n + 1/2)) \ne O(|\alpha|^{-2})$, and along the imaginary axis $A_{i t}(0, 0) = \sinh(\pi t) / (\pi t) \to \infty$ as $t \to \infty$. What actually holds for arbitrary complex $\alpha$ along a strip $\alpha - \gamma n$ ($\gamma \ne 0$) is $O((1 + |n|)^{-1})$, which suffices for the subsequent Fubini and dominated-convergence arguments.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2201_00630.erratum_line138_nonint_counterexample`.
     - Repairs: `Papers.arxiv_2201_00630.genAnger_int_decay` ($O(|n|^{-k})$ for $n \in \mathbb{Z}$) and `Papers.arxiv_2201_00630.genAnger_strip_decay_one` ($O((1 + |n|)^{-1})$ along $\alpha - \gamma n$ for $\gamma \ne 0$).

3. **Eq. (16) boundary $\gamma = 0$ convergence mode (`lercheNewbergerArxiv.tex:142–144`)**
   - **Printed statement**: Eq. (16) states $\sum_{n=-\infty}^\infty \frac{(-1)^n A_{\alpha - \gamma n}(\mathbf{x}, \mathbf{y}) A_{\beta + \gamma n}(\mathbf{x}, \mathbf{y})}{n + \mu} = \frac{\pi}{\sin(\mu\pi)} A_{\alpha+\gamma\mu}(\mathbf{x}, \mathbf{y}) A_{\beta-\gamma\mu}(\mathbf{x}, \mathbf{y})$ for $\gamma \in [0, 1/2]$.
   - **Discrepancy**: For $0 < \gamma \le 1/2$, the $O((1 + |n|)^{-2})$ decay gives unconditional (`HasSum`) convergence over $\mathbb{Z}$. At the boundary $\gamma = 0$, the Anger factors are independent of $n$; whenever $A_\alpha(\mathbf{x}, \mathbf{y}) A_\beta(\mathbf{x}, \mathbf{y}) \ne 0$ (for example $\alpha = \beta = 0, \mathbf{x} = \mathbf{y} = 0, \mu = 1/2$), the summands have modulus $\asymp 1/|n|$ and fail unconditional `Summable` convergence, though the symmetric partial sums $\sum_{n=-N}^N$ still converge to the stated limit.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2201_00630.erratum_eq16_gamma_zero_not_summable`.
     - Repairs: `Papers.arxiv_2201_00630.lercheNewberger_genAnger_hasSum_le_half` (unconditional `HasSum` on $(0, 1/2]$) and `Papers.arxiv_2201_00630.lercheNewberger_genAnger_le_half` (symmetric partial sums on $[0, 1/2]$).

4. **Figure 1 placement of the triangle labels $\Delta_+(\gamma)$ and $\Delta_-(\gamma)$ (`lercheNewbergerArxiv.tex:167, 175`, `Figure_1.pdf`)**
   - **Printed figure**: `Figure_1.pdf` draws dashed lines with negative slope and places $\Delta_+$ in the upper-right corner $(\pi, \pi)$ and $\Delta_-$ in the lower-left corner $(-\pi, -\pi)$.
   - **Discrepancy**: By the prose definition at `lercheNewbergerArxiv.tex:167`, $\Delta_+(\gamma)$ is the triangle bounded by $\theta = -\pi$, $\phi = \pi$, and $\gamma(\phi - \theta) = \pi$ (the region $\gamma(\phi - \theta) \ge \pi$, containing the upper-left corner $(-\pi, \pi)$), and $\Delta_-(\gamma)$ is bounded by $\theta = \pi$, $\phi = -\pi$, and $\gamma(\phi - \theta) = -\pi$ (the region $\gamma(\phi - \theta) \le -\pi$, containing the lower-right corner $(\pi, -\pi)$). At both $(\pi, \pi)$ and $(-\pi, -\pi)$, $\gamma(\phi - \theta) = 0 \in (-\pi, \pi)$, so neither corner lies in $\Delta_\pm(\gamma)$.
   - **Formalization**:
     - Corner verification: `Papers.arxiv_2201_00630.fig1_triangle_corners` (using definitions `deltaPlus` and `deltaMinus`).

5. **Eq. (22) boundary exponential factors (`lercheNewbergerArxiv.tex:169–171`)**
   - **Printed statement**: Eq. (22) prints correction terms
     $+2\pi i e^{2i\pi\mu}\iint_{\Delta_+} p_{\alpha+\gamma\mu}(\theta)p_{\beta-\gamma\mu}(\phi)\,d\theta\,d\phi
     - 2\pi i e^{-2i\pi\mu}\iint_{\Delta_-} p_{\alpha+\gamma\mu}(\theta)p_{\beta-\gamma\mu}(\phi)\,d\theta\,d\phi$.
   - **Discrepancy**: In Eq. (20), shifting the kernel on $\Delta_\pm(\gamma)$ changes $e^{-i\mu u}$ to $e^{\pm 2\pi i \mu} e^{-i\mu u}$. Subtracting the main term multiplies the correction integral by $\frac{\pi}{\sin(\pi\mu)}(e^{\pm 2\pi i \mu} - 1) = \pm 2\pi i e^{\pm i\pi\mu}$, with $\pm i\pi\mu$ in the exponent rather than $\pm 2i\pi\mu$. At $\mathbf{x} = \mathbf{y} = 0$, $\alpha = \beta = 0$, $\gamma = 1$, $\mu = 1/2$, the series equals $2$ while the literal Eq. (22) right-hand side evaluates to $0$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2201_00630.erratum_eq22_counterexample`.
     - Repairs: `Papers.arxiv_2201_00630.lercheNewberger_genAnger_gt_half` ($\alpha, \beta \in \mathbb{Z}$) and `Papers.arxiv_2201_00630.lercheNewberger_genAnger_gt_half_complex` ($\alpha, \beta \in \mathbb{C}$).

6. **Eqs. (24) and (25) factor of $\omega$ in the numerator instead of the denominator (`lercheNewbergerArxiv.tex:187, 191`)**
   - **Printed statements**: Eq. (24) writes
     $W(\epsilon, A) = \frac{i\omega\Delta^2}{4}\bigl[\sum_n \frac{J_n^2(x)}{n - \mu_+} - \sum_n \frac{J_n^2(x)}{n - \mu_-}\bigr]$,
     and Eq. (25) writes
     $W(\epsilon, A) = \frac{i\pi\omega\Delta^2}{4}\bigl[\frac{J_{\mu_+}(x)J_{-\mu_+}(x)}{\sin \mu_+\pi} - \frac{J_{\mu_-}(x)J_{-\mu_-}(x)}{\sin \mu_-\pi}\bigr]$.
   - **Discrepancy**: Factoring $(\epsilon - \omega n)^2 + \Gamma_2^2 = \omega^2(n - \mu_+)(n - \mu_-)$ with $\mu_\pm = (\epsilon \pm i\Gamma_2)/\omega$ places $\omega$ in the denominator and yields $\frac{1}{n - \mu_+} - \frac{1}{n - \mu_-} = \frac{2 i \Gamma_2 / \omega}{(n - \mu_+)(n - \mu_-)}$, so Eq. (24) has prefactor $-i\Delta^2 / (4\omega)$ (not $+i\omega\Delta^2/4$) and Eq. (25) has prefactor $i\pi\Delta^2 / (4\omega)$ (not $i\pi\omega\Delta^2/4$). At $(\Delta, \Gamma_2, \epsilon, \omega, A) = (2, 1, 0, 2, 2)$, the true rate $W > 0$ differs by factors of $-4$ and $4$ from the literal Eqs. (24) and (25) right-hand sides, respectively.
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2201_00630.erratum_eq24_counterexample` and `Papers.arxiv_2201_00630.erratum_eq25_counterexample`.
     - Repairs: `Papers.arxiv_2201_00630.qubitTransitionRate_partialFractions` and `Papers.arxiv_2201_00630.qubitTransitionRate_closedForm`.

7. **Eq. (33) leading factor $2\pi$ vs. $\pi$ (`lercheNewbergerArxiv.tex:236`)**
   - **Printed statement**: Eq. (33) states $\sum_{n=-\infty}^\infty \frac{J_n(\mathbf{x}, \mathbf{y})^2}{n + \mu} = 2\pi\bigl(\cot(\pi\mu) A_{-\mu}(\mathbf{x}, \mathbf{y})^2 + i B_{-\mu}(\mathbf{x}, \mathbf{y})\bigr)$.
   - **Discrepancy**: Substituting Eqs. (31) and (32) (both carrying $4\pi^2$) into Eq. (30) (prefactor $\frac{1}{4\pi\sin\pi\mu}$) simplifies $\frac{4\pi^2}{4\pi\sin\pi\mu} = \frac{\pi}{\sin\pi\mu}$, leaving an overall factor of $\pi$ rather than $2\pi$. At $\mathbf{x} = \mathbf{y} = 0$, $\mu = 1/2$, the true sum is $2$ while the literal Eq. (33) right-hand side equals $4$.
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2201_00630.erratum_eq33_counterexample`.
     - Repairs: `Papers.arxiv_2201_00630.genAnger_sq_lercheNewberger` and `Papers.arxiv_2201_00630.genBessel2D_sq_lercheNewberger`.

8. **Appendix A Eqs. (37)–(39) prefactors and omitted trigonometric factors (`lercheNewbergerArxiv.tex:425–435`)**
   - **Printed statements**: Eq. (37) prints a leading factor $\frac{2\sin t}{4n+1}$ (doubled to $8$ in Eq. (38) and $16$ in Eq. (39)), and Eq. (39) simplifies the bracketed difference to
     $\frac{16\sin t\sin\bigl(\frac{\pi}{4n+1}\bigr)\sin\bigl(\frac{t}{4n+1}\bigr)\cos\bigl(\frac{2\pi k}{4n+1}\bigr)}{(4n+1)\bigl(\cos\bigl(\frac{4\pi k + 2t}{4n+1}\bigr) + \cos\bigl(\frac{2\pi}{4n+1}\bigr)\bigr)}$.
   - **Discrepancy**: Differentiating Eq. (36) gives leading factor $\frac{\sin t}{4n+1}$ (not $\frac{2\sin t}{4n+1}$), halving the prefactor in Eqs. (37)–(39) ($1$, $4$, $8$ instead of $2$, $8$, $16$). Moreover, combining the two fractions in Eq. (38) retains the extra positive numerator factor $1 + \cos\bigl(\frac{2\pi}{4n+1}\bigr) + \cos\bigl(\frac{2t}{4n+1}\bigr) - \cos\bigl(\frac{4\pi k}{4n+1}\bigr)$ and the second positive denominator factor $\cos\bigl(\frac{4\pi k - 2t}{4n+1}\bigr) + \cos\bigl(\frac{2\pi}{4n+1}\bigr)$.
   - **Formalization**:
     - Counterexamples: `Papers.arxiv_2201_00630.erratum_eq37_counterexample` (at $n = 2, k = 1, t = \pi/2$) and `Papers.arxiv_2201_00630.erratum_eq39_counterexample` (at $n = 2, k = 1, t = \pi/4$).
     - Repairs: `Papers.arxiv_2201_00630.hasDerivAt_omegaFn`, `Papers.arxiv_2201_00630.omegaFn_deriv_pos`, and `Papers.arxiv_2201_00630.diffFn_maxima_diff_lt`.
