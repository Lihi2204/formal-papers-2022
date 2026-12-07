# arXiv:2205.04084 — A quick sneak-peek at the $s$-fractional Laplacian operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Each item below records a mathematical statement or formula in `notes_on_fractional_Laplacian.tex` (`arXiv:2205.04084v1`, dated 2022-05-09) that does not hold verbatim under its stated assumptions, together with the verified Lean 4 counterexample theorem and the repaired formal statement (all proved under standard Lean axioms inside `namespace Papers.arxiv_2205_04084`).

### 1. Normalization constant $C_{N,s}$ vs. $c_{N,2s}$ (Section 2, Eq. (2.1), lines 92–103)

- **Printed statement**: Line 103 states
  $$C_{N,s} = \frac{4^s\Gamma(\frac{N}{2}+s)}{\pi^{N/2}\Gamma(1-s)},$$
  omitting the factor $s$ in the numerator relative to the standard fractional-Laplacian normalization $c_{N,2s} = \frac{4^s\Gamma(\frac{N}{2}+s)}{\pi^{N/2}|\Gamma(-s)|}$ (since $\Gamma(1-s) = -s\Gamma(-s) > 0$ for $0 < s < 1$, giving $c_{N,2s} = s \cdot C_{N,s}^{\mathrm{paper}}$).
- **Lean witness**: [`fractionalKernelConst_one_one_ne_paperConst`](Papers/arxiv_2205_04084/Definition.lean) proves `MeasureTheory.fractionalKernelConst 1 1 ≠ fracLaplacianPaperConst 1 (1 / 2)` (specifically `fractionalKernelConst_one_one` gives $c_{1,1} = \pi^{-1}$ whereas `fracLaplacianPaperConst_one_half` gives $C_{1,1/2}^{\mathrm{paper}} = 2\pi^{-1}$).
- **Amended identity**: [`fractionalKernelConst_two_mul_eq_s_mul_paperConst`](Papers/arxiv_2205_04084/Definition.lean) proves `MeasureTheory.fractionalKernelConst N (2 * s) = s * fracLaplacianPaperConst N s` for $N \ge 1$ and $0 < s < 1$, and [`fracLaplacianConst1D_eq_fractionalKernelConst`](Papers/arxiv_2205_04084/Definition.lean) identifies `FractionalEvolution.fracLaplacianConst1D s = MeasureTheory.fractionalKernelConst 1 (2 * s)`.

### 2. Omitted normalization constants in principal-value and regional formulas (Section 2, Eq. (2.2), lines 98–102; Section 3, Eqs. (3.7) and (3.9), lines 186 and 197)

- **Printed statements**: Eq. (2.2) (lines 98–102) and the Surprise 3 regional/exterior displays (3.7) and (3.9) (lines 186 and 197) omit the leading normalization constant $C_{N,s}$ (i.e. $c_{N,2s}$).
- **Lean witnesses**: [`fracLaplacianRawPV_ne_fracLaplacianPV_sqrtBall1D`](Papers/arxiv_2205_04084/NonlocalDirichlet.lean) and [`regionalFracLaplacianRawPV_ne_regionalFracLaplacianPV_sqrtBall1D`](Papers/arxiv_2205_04084/NonlocalDirichlet.lean) show on `sqrtBall1D` at $N = 1$, $s = 1/2$, $x = 0$, $\Omega = (-1,1)$ that the unnormalized integrals evaluate to $\pi$ and $\pi - 2$ rather than $1$ and $1 - 2/\pi$.
- **Amended identities**: [`tendsto_fracLaplacianPV_eq_fracLaplacianPointwise`](Papers/arxiv_2205_04084/Definition.lean) and [`fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior`](Papers/arxiv_2205_04084/NonlocalDirichlet.lean) include the canonical constant $c_{N,2s}$.

### 3. Sign and scale factor in the second-difference formula (Section 3, Eq. (3.2), line 160)

- **Printed statement**: Line 160 writes $(-\Delta)^s u(x) := C_{N,s} \int_{\mathbb{R}} \frac{u(x+y) + u(x-y) - 2u(x)}{|y|^{1+2s}}\,dy$ (using `C_{N,s}` on $\mathbb{R}$ without the $-1/2$ factor and without the factor $s$ relating $C_{1,s}^{\mathrm{paper}}$ to $c_{1,2s}$, producing an overall scale factor of $-2/s$).
- **Lean witnesses**: [`fracLaplacianPaperSecondDiff_inv_one_add_sq_zero`](Papers/arxiv_2205_04084/Definition.lean) evaluates `fracLaplacianPaperSecondDiff (1 / 2)` on $u(y) = (1 + y^2)^{-1}$ at $x = 0$ to `-4`, and [`pos_fracLaplacian1D_and_neg_fracLaplacianPaperSecondDiff_inv_one_add_sq`](Papers/arxiv_2205_04084/Definition.lean) establishes `0 < fracLaplacian1D (1 / 2) u 0` ($= 1$) while `fracLaplacianPaperSecondDiff (1 / 2) u 0 < 0` ($= -4$).
- **Amended identity**: [`fracLaplacianPaperSecondDiff_eq_neg_two_div_mul_fracLaplacian1D`](Papers/arxiv_2205_04084/Definition.lean) proves `fracLaplacianPaperSecondDiff s u x = -(2 / s) * fracLaplacian1D s u x`.

### 4. Caffarelli–Silvestre energy variation: variable swap, $H_0^{1,2}(\mathbb{R}_+^2)$ trace vanishing, and Neumann/PDE signs (Section 2.1, Eqs. (2.3)–(2.9), lines 118–145)

- **Printed statements**:
  1. Lines 118–124 write $V(0,y) = v(y)$, $\int_{\mathbb{R}} W(v(y))\,dy$, and $\int_{\mathbb{R}} W'(v(x))\phi(x)\,dy$, swapping $x$ and $y$ relative to the upper half-plane $y > 0$.
  2. Display (2.6)–(2.7) (lines 131–132) tests over $\Phi \in H_0^{1,2}(\mathbb{R}_+^2)$ (whose trace along $y = 0$ vanishes identically) and omits the minus sign from the outward normal $-\partial_y$, producing $\frac{\partial V}{\partial y}(x, 0) = -W'(v(x))$ in (2.8) (line 138) and $(-\Delta)^{1/2} V = W'(v)$ in (2.9) (line 144).
- **Lean witnesses**:
  - [`exists_harmonic_critical_interior_ne_neumann_boundary`](Papers/arxiv_2205_04084/ExtensionEnergy.lean) constructs $V(x, y) = y$ and $W = 0$, which is harmonic on $\mathbb{R} \times (0, \infty)$ and critical against every $\Phi \in C_c^\infty(\mathbb{R}^2)$ vanishing on $y = 0$, yet $\partial_y V(x, 0) = 1 \ne \pm W'(V(x, 0)) = 0$.
  - [`partialY_peierlsNabarroExtension_one_ne_neg_deriv_potential`](Papers/arxiv_2205_04084/PoissonDtN.lean) and [`fracLaplacian1D_peierlsNabarroProfile_one_ne_deriv_potential`](Papers/arxiv_2205_04084/PoissonDtN.lean) refute both line 138 ($\partial_y V_{\mathrm{PN}}(1,0) = -1/2 \ne +1/2 = -W'(\arctan 1)$) and line 144 ($(-\Delta)^{1/2} v_{\mathrm{PN}}(1) = +1/2 \ne -1/2 = W'(\arctan 1)$) for the Peierls–Nabarro kink $V_{\mathrm{PN}}(x, y) = \arctan(x / (1 + y))$.
- **Amended statements**: [`partialY_boundary_eq_deriv_potential_of_critical`](Papers/arxiv_2205_04084/ExtensionEnergy.lean) derives $\partial_y V(x, 0) = +W'(V(x, 0))$ using test functions active on $y = 0$, and [`fracLaplacian1D_add_deriv_potential_eq_zero_of_neumann`](Papers/arxiv_2205_04084/PoissonDtN.lean) couples this with the Dirichlet-to-Neumann relation $(-\Delta)^{1/2} v(x) = -\lim_{y\to 0^+} \partial_y V(x,y)$ to obtain $(-\Delta)^{1/2} v + W'(v) = 0$.

### 5. Fractional Allen–Cahn sign, Theorem 3.1, linearized signs, and compact-support decay (Section 3, Surprise 1, lines 152–168)

- **Printed statements**:
  1. Display (3.1) (line 152) writes $(-\Delta)^s v = W'(v)$ and linearized displays (3.3)–(3.4) (lines 165–167) write $(-\Delta)^s w = W''(1) w$ and $(-\Delta)^s w = W''(0) w$ under the double-well assumptions $W'(t) < 0$ ($t < 0$), $W'(t) > 0$ ($t > 1$), $W''(0), W''(1) > 0$.
  2. Theorem 3.1 (line 153) states $|u(x) - H(x) + \frac{x}{2s W''(0) |x|^{1+2s}}| \le \frac{C}{|x|^{\theta+2s}}$, omitting the fractional-Laplacian constant $c_{1,2s}$ and writing $W''(0)$ on both $(-\infty,-1]$ and $[1,\infty)$ rather than $W''(1)$ on $[1,\infty)$.
  3. Line 157 states that for smooth compactly supported $u$, $(-\Delta)^s u$ is of order $1/|x|^{2s}$, whereas line 163 derives the actual far-field order $1/|x|^{1+2s}$; lines 157 and 168 additionally assume $u$ is a *"compactly supported smooth, analytic function in $\mathbb{R}$"*.
  4. Line 163 states: *"On expanding the Taylor series of $u$ around $x$ which is near the origin, we get that $(-\Delta)^su(x)\sim|x|^{2-2s}$, i.e. for $s<1$."* Literally, $(-\Delta)^s u(x)$ need not vanish like $|x|^{2-2s}$ as $x \to 0$: only the local inner-ball Taylor integral over $B_r(0)$ scales as $O(r^{2-2s})$.
- **Lean witnesses**:
  - [`fracLaplacian1D_unitPeierlsNabarroKink_one_ne_deriv`](Papers/arxiv_2205_04084/PeierlsNabarroKink.lean) proves `fracLaplacian1D (1 / 2) unitPeierlsNabarroKink 1 ≠ deriv unitPeierlsNabarroPotential (unitPeierlsNabarroKink 1)` for the $C^3$ double-well solution `unitPeierlsNabarroKink x = 1 / 2 + π⁻¹ arctan x` solving `fracLaplacian1D_unitPeierlsNabarroKink_add_deriv_eq_zero`.
  - [`not_allen_cahn_unnormalized_heaviside_asymptotic`](Papers/arxiv_2205_04084/PeierlsNabarroKink.lean) provides a counterexample to the literal bound of Theorem 3.1 for all $C > 0$ and $\theta > 0$ on `unitPeierlsNabarroKink` at $s = 1/2$ (where $W''(0) = W''(1) = 1$, $c_{1,1} = \pi^{-1} \ne 1$, and $x(1 - u(x)) \to \pi^{-1}$).
  - [`eq_zero_of_analyticOnNhd_of_hasCompactSupport`](Papers/arxiv_2205_04084/CompactSupportDecay.lean) proves that any real-analytic compactly supported function on $\mathbb{R}$ vanishes identically; [`tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop`](Papers/arxiv_2205_04084/CompactSupportDecay.lean) and [`tendsto_abs_rpow_two_mul_fracLaplacian1D_of_hasCompactSupport_atTop`](Papers/arxiv_2205_04084/CompactSupportDecay.lean) prove $|x|^{1+2s} (-\Delta)^s u(x) \to -c_{1,2s} \int u$ and $|x|^{2s} (-\Delta)^s u(x) \to 0$ as $x \to +\infty$ for $C^2$ compactly supported data.
  - [`exists_smooth_compactSupport_pos_fracLaplacian1D_zero`](Papers/arxiv_2205_04084/CompactSupportDecay.lean) constructs a smooth compactly supported bump $u$ with $0 < (-\Delta)^s u(0)$ for every $0 < s < 1$, giving a counterexample to $|(-\Delta)^s u(x)| \le C |x|^{2-2s}$ on every neighborhood of $0$, while [`abs_integral_ball_secondDiff_le`](Papers/arxiv_2205_04084/BarrierDecay.lean) captures the true $O(r^{2-2s})$ inner-ball estimate.
- **Amended statements**: [`allen_cahn_heaviside_asymptotic`](Papers/arxiv_2205_04084/AllenCahnAsymptotics.lean) proves the sharp two-sided asymptotic with $c_{1,2s}$ and $W''(1)$ on $[1,\infty)$, $W''(0)$ on $(-\infty,-1]$ (instantiated jointly on `unitPeierlsNabarroKink` by [`allen_cahn_heaviside_asymptotic_unitPeierlsNabarroKink`](Papers/arxiv_2205_04084/PeierlsNabarroKink.lean)), and [`allen_cahn_deriv_linearization`](Papers/arxiv_2205_04084/CompactSupportDecay.lean) proves $(-\Delta)^s (u') + W''(u) u' = 0$.

### 6. Fractional heat kernel Fourier integral sign and normalization (Section 3, Surprise 2, line 176)

- **Printed statement**: Line 176 writes $u(x,1) = \mathfrak{F}^{-1}(e^{-|\xi|}) = \int_{\mathbb{R}} e^{i\xi\cdot x} e^{|\xi|}\,d\xi = \frac{2}{1+|x|^2}$, printing $+|\xi|$ in the exponent and omitting the inverse Fourier factor $(2\pi)^{-1}$.
- **Lean witnesses**: [`not_integrable_cexp_mul_exp_abs`](Papers/arxiv_2205_04084/FractionalHeat.lean) proves that $\xi \mapsto e^{i\xi x} e^{|\xi|}$ is not Lebesgue integrable on $\mathbb{R}$ for any $x \in \mathbb{R}$, and [`integral_two_div_one_add_sq_ne_one`](Papers/arxiv_2205_04084/FractionalHeat.lean) proves $\int_{\mathbb{R}} \frac{2}{1+x^2}\,dx = 2\pi \ne 1$.
- **Amended identity**: [`inv_two_pi_mul_integral_cexp_mul_exp_neg_abs`](Papers/arxiv_2205_04084/FractionalHeat.lean) proves `(2 * Real.pi)⁻¹ * (∫ ξ, exp (i ξ x) * exp (-|ξ|)).re = poissonHeatKernel 1 x`.

### 7. Surprise 4 vanishing domain: $\mathbb{R}$ vs. $(-1, 1)$ (Section 3, Surprise 4, Eq. (3.11), line 203)

- **Printed statement**: Display (3.11) asserts $(-\Delta)^{1/2} u = 0$ in $\mathbb{R}$ for $u(x) = (1-x^2)^{-1/2}\mathbf{1}_{(-1,1)}(x)$.
- **Lean witnesses**: [`fracLaplacian1D_invSqrtBall1D_of_one_lt_abs`](Papers/arxiv_2205_04084/HarnackFailure.lean) proves $(-\Delta)^{1/2} u(x) = -|x| / (x^2 - 1)^{3/2} < 0$ for $|x| > 1$, and [`not_isFracLaplacianZeroOn_invSqrtBall1D_univ`](Papers/arxiv_2205_04084/HarnackFailure.lean) refutes global distributional vanishing `IsFracLaplacianZeroOn (1 / 2) invSqrtBall1D Set.univ`.
- **Formalized statement**: [`fracLaplacian1D_invSqrtBall1D_eq_zero`](Papers/arxiv_2205_04084/HarnackFailure.lean) and [`isFracLaplacianZeroOn_invSqrtBall1D`](Papers/arxiv_2205_04084/HarnackFailure.lean) prove that $(-\Delta)^{1/2} u = 0$ holds strictly on $(-1, 1)$.

### 8. Surprise 5 complex harmonic extension sign `-iz` vs. `+iz` (Section 3, Surprise 5, line 228)

- **Printed statement**: Line 228 defines $w(z) = \mathrm{Re}[(1 - z^2)^{1/2} - iz]$ on the upper half-plane, which diverges to $+\infty$ along $z = iy$ ($y \to +\infty$) and yields $-\partial_y w(x, 0^+) = -1$ on $(-1,1)$ rather than $+1$.
- **Lean witnesses**: [`tendsto_sqrtComplexPaperExtension_re_atTop`](Papers/arxiv_2205_04084/BoundaryBehavior.lean) proves $w_{\mathrm{bad}}(iy) = \sqrt{1+y^2} + y \to +\infty$, and [`tendsto_neg_deriv_sqrtComplexPaperExtension_re_of_abs_lt`](Papers/arxiv_2205_04084/BoundaryBehavior.lean) proves $-\partial_y w_{\mathrm{bad}}(x, 0^+) \to -1$ for $|x| < 1$.
- **Formalized statement**: [`sqrtComplexExtension`](Papers/arxiv_2205_04084/BoundaryBehavior.lean) replaces $-iz$ with $+iz$, proving $w_5(iy) \to 0$ ([`tendsto_sqrtComplexExtension_re_atTop`](Papers/arxiv_2205_04084/BoundaryBehavior.lean)), global boundary trace `sqrtBall1D` ([`tendsto_sqrtComplexExtension_re_boundary`](Papers/arxiv_2205_04084/BoundaryBehavior.lean)), and $-\partial_y w_5(x, 0^+) \to 1$ ([`tendsto_neg_deriv_sqrtComplexExtension_re_of_abs_lt`](Papers/arxiv_2205_04084/BoundaryBehavior.lean)).

## Source & Attribution

- **Title**: *A quick sneak-peek at the $s$-fractional Laplacian operator*
- **Author(s)**: Debajyoti Choudhuri
- **Copyright**: Copyright © 2022 Debajyoti Choudhuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04084 (`arXiv:2205.04084v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, calculations, and theorems in Sections 2, 2.1, and 3 (Surprises 1–5) of `notes_on_fractional_Laplacian.tex` (`arXiv:2205.04084v1`, dated 2022-05-09). All declarations live inside `namespace Papers.arxiv_2205_04084`, reuse canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.RealFracSobolev.fracLaplacianPointwise`, `FractionalEvolution.fracLaplacian1D`, `FractionalEvolution.halfLaplacian1D`, `FractionalEvolution.fractionalHeatKernel`, `TauCeti.RealFracSobolev.fracPoissonKernel`, `TauCeti.RealFracSobolev.csPoissonExtension`, `TauCeti.RealFracSobolev.exteriorTraceCLM`, `TauCeti.RealFracSobolev.fracDirichletFormCLM`, `heavisideStep`, `SchwartzMap`), and compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only.

Note on Figure 1: the graphics file `potwell.pdf` referenced by `\includegraphics{potwell.pdf}` (Figure 1, lines 111–115) is not included in the source archive; its prose description as a symmetric/double-well potential with minima at `0` and `1` is formalized cleanly via $C^3$ double-well assumptions and instantiated explicitly on `unitPeierlsNabarroPotential`.

## Module Map

| Module | Lines | Source Section | Summary |
| --- | ---: | --- | --- |
| [`Definition.lean`](Papers/arxiv_2205_04084/Definition.lean) | 819 | Sec. 2, Sec. 3 (Eq. (3.2)) | Principal-value fractional Laplacian, normalization constant $C_{N,s}$ vs $c_{N,2s}$, second-difference bridges, constant/sign witnesses |
| [`HalfPlaneBranchCut.lean`](Papers/arxiv_2205_04084/HalfPlaneBranchCut.lean) | 604 | Sec. 3 (Surprises 4–5) | Shared singular-integral tail bounds, chord-logarithm antiderivatives, and upper half-plane complex branch-cut limits |
| [`ExtensionEnergy.lean`](Papers/arxiv_2205_04084/ExtensionEnergy.lean) | 941 | Sec. 2.1 (Eqs. (2.3)–(2.8)) | Half-plane Dirichlet & total energy, first variation, interior harmonicity, Green identity, repaired Neumann condition $\partial_y V = +W'(v)$, $H_0^{1,2}$ boundary invisibility witness |
| [`PoissonDtN.lean`](Papers/arxiv_2205_04084/PoissonDtN.lean) | 1400 | Sec. 2.1 (Eq. (2.9)) | Poisson half-plane extension (`csPoissonExtension`), harmonicity, Dirichlet-to-Neumann limit, and `peierlsNabarroProfile`/`peierlsNabarroExtension` sign witnesses |
| [`BarrierDecay.lean`](Papers/arxiv_2205_04084/BarrierDecay.lean) | 963 | Sec. 3 (Surprise 1) | Maximum/minimum principles, range $[0,1]$, inner/outer splitting, Pass 1 $O(\|x\|^{-2s})$ barrier bounds, $C^3$ Taylor parameters, comparison principles |
| [`SharpUpperBarrier.lean`](Papers/arxiv_2205_04084/SharpUpperBarrier.lean) | 810 | Sec. 3 (Surprise 1) | Subsolution `lowerSharpBarrier` and Pass 2 sharp right-tail upper bound on $1 - u(x)$ |
| [`SharpLowerBarrier.lean`](Papers/arxiv_2205_04084/SharpLowerBarrier.lean) | 722 | Sec. 3 (Surprise 1) | Supersolution `upperSharpBarrier` and Pass 2 sharp right-tail lower bound on $1 - u(x)$ |
| [`AllenCahnAsymptotics.lean`](Papers/arxiv_2205_04084/AllenCahnAsymptotics.lean) | 305 | Sec. 3 (Surprise 1, Theorem 3.1) | Sharp two-sided Heaviside-defect expansion (`allen_cahn_heaviside_asymptotic`), symmetric global version, and exact rescaled tail limits |
| [`PeierlsNabarroKink.lean`](Papers/arxiv_2205_04084/PeierlsNabarroKink.lean) | 567 | Sec. 3 (Surprise 1) | Unit Peierls–Nabarro kink $\frac{1}{2} + \pi^{-1}\arctan x$, piecewise $C^3$ double-well potential, joint instantiation & refutation of unnormalized Theorem 3.1 |
| [`CompactSupportDecay.lean`](Papers/arxiv_2205_04084/CompactSupportDecay.lean) | 664 | Sec. 3 (Eqs. (3.3)–(3.4)) | Far-field $\|x\|^{-(1+2s)}$ decay for compactly supported $C^2$ data, near-origin & analyticity witnesses, derivative linearization, non-compactness, non-Schwartz, and super-exponential blow-up |
| [`FractionalHeat.lean`](Papers/arxiv_2205_04084/FractionalHeat.lean) | 551 | Sec. 3 (Surprise 2, Eq. (3.5)) | Cauchy/Poisson heat kernel (`s = 1/2`), PDE verification, Dirac delta limit, algebraic vs Gaussian decay, line 176 Fourier formalization note witnesses |
| [`HarnackFailure.lean`](Papers/arxiv_2205_04084/HarnackFailure.lean) | 1159 | Sec. 3 (Surprise 4, Eqs. (3.11)–(3.12)) | $(1-x^2)_+^{-1/2}$ vanishing on $(-1,1)$, exterior non-vanishing on $\|x\| > 1$, harmonic extension, and failure of Harnack's inequality |
| [`BoundaryBehavior.lean`](Papers/arxiv_2205_04084/BoundaryBehavior.lean) | 750 | Sec. 3 (Surprise 5, Eqs. (3.13)–(3.14)) | $(1-x^2)_+^{1/2}$ torsion profile, $(-\Delta)^{1/2} u = 1$ on $(-1,1)$, corrected $+iz$ complex extension, $d^{1/2}$ boundary growth |
| [`NonlocalDirichlet.lean`](Papers/arxiv_2205_04084/NonlocalDirichlet.lean) | 916 | Sec. 3 (Surprise 3, Eqs. (3.6)–(3.10)) | Regional/exterior splitting, local-data non-uniqueness on $(-1,1)$, maximum-principle & variational $H^s$ exterior Dirichlet well-posedness |

## Paper-to-Lean Correspondence

- **Section 2 (Eqs. (2.1)–(2.2))**: `fracLaplacianPaperConst`, `fractionalKernelConst_two_mul_eq_s_mul_paperConst`, `fracLaplacianRawPV`, `fracLaplacianPV`, `tendsto_fracLaplacianPV_eq_fracLaplacianPointwise`, `fracLaplacianPV_eq_fracLaplacian1D` (`Definition.lean`).
- **Section 2.1 (Eqs. (2.3)–(2.9))**: `halfPlaneTotalEnergy`, `hasDerivAt_halfPlaneTotalEnergy`, `harmonic_of_halfPlaneEnergyDeriv_eq_zero`, `partialY_boundary_eq_deriv_potential_of_critical` (`ExtensionEnergy.lean`); `poissonHalfPlane`, `poissonHalfPlane_eq_csPoissonExtension`, `tendsto_neg_partialY_poissonHalfPlane_eq_fracLaplacian1D`, `fracLaplacian1D_add_deriv_potential_eq_zero_of_neumann` (`PoissonDtN.lean`).
- **Section 3, Surprise 1 (Theorem 3.1, Eqs. (3.1)–(3.4))**: `exists_sharp_asymptotic_right`, `exists_sharp_asymptotic_left`, `allen_cahn_heaviside_asymptotic`, `allen_cahn_heaviside_asymptotic_symm`, `tendsto_rpow_mul_one_sub_atTop`, `tendsto_abs_rpow_mul_atBot` (`AllenCahnAsymptotics.lean`); `unitPeierlsNabarroKink`, `unitPeierlsNabarroPotential`, `allen_cahn_heaviside_asymptotic_unitPeierlsNabarroKink` (`PeierlsNabarroKink.lean`); `tendsto_abs_rpow_mul_fracLaplacian1D_of_hasCompactSupport_atTop`, `eq_zero_of_analyticOnNhd_of_hasCompactSupport`, `exists_smooth_compactSupport_pos_fracLaplacian1D_zero`, `allen_cahn_deriv_linearization`, `not_hasCompactSupport_sub_heaviside_of_allen_cahn`, `not_exists_schwartzMap_sub_heaviside_of_allen_cahn`, `tendsto_exp_mul_one_sub_atTop_of_allen_cahn` (`CompactSupportDecay.lean`).
- **Section 3, Surprise 2 (Eq. (3.5))**: `poissonHeatKernel`, `fractionalHeatKernel_one_half_eq_poissonHeatKernel`, `hasDerivAt_poissonHeatKernel_eq_neg_fracLaplacian1D`, `tendsto_integral_poissonHeatKernel_mul`, `tendsto_sq_mul_poissonHeatKernel`, `tendsto_exp_mul_fractionalHeatKernel_one_atTop`, `tendsto_exp_mul_poissonHeatKernel_atTop` (`FractionalHeat.lean`).
- **Section 3, Surprise 3 (Eqs. (3.6)–(3.10))**: `regionalFracLaplacianPV`, `fracLaplacianPV_eq_regionalFracLaplacianPV_add_exterior`, `exists_two_solutions_local_dirichlet_halfLaplacian`, `eq_of_fracLaplacianPV_eq_of_eqOn_compl`, `existsUnique_weak_exterior_dirichlet`, `eqOn_closure_of_regionalFracLaplacianPV_eq_of_eqOn_frontier` (`NonlocalDirichlet.lean`).
- **Section 3, Surprise 4 (Eqs. (3.11)–(3.12))**: `invSqrtBall1D`, `fracLaplacian1D_invSqrtBall1D_eq_zero`, `isFracLaplacianZeroOn_invSqrtBall1D`, `fracLaplacian1D_invSqrtBall1D_of_one_lt_abs`, `invSqrtComplexExtension`, `harnack_failure_invSqrtBall1D` (`HarnackFailure.lean`).
- **Section 3, Surprise 5 (Eqs. (3.13)–(3.14))**: `sqrtBall1D`, `fracLaplacian1D_sqrtBall1D_eq_one`, `sqrtComplexExtension`, `tendsto_neg_deriv_sqrtComplexExtension_re_of_abs_lt`, `tendsto_sqrtBall1D_div_sqrt_one_sub_nhdsLT_one`, `tendsto_sqrtBall1D_div_one_sub_nhdsLT_one` (`BoundaryBehavior.lean`).

See `## Formalization Notes` for verified mathematical discrepancies between `notes_on_fractional_Laplacian.tex` and the formally proved statements.
