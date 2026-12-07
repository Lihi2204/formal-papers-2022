# An Explicit Exponential Time Integrator Based on Faber Polynomials and Its Application to Seismic Wave Modelling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, analytical derivations, spectral enclosures,
finite-difference discretizations, von Neumann stability and numerical dispersion analyses, and
benchmark test-case definitions from Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified
under standard Lean axioms.

## Formalization Notes

The following formula and piecewise-definition discrepancies were identified in the compiled LaTeX
source `manuscript_Faber_polynomials.tex` of Fernando V. Ravelo,
Pedro S. Peixoto, and Martin Schreiber, *An explicit exponential time integrator based on Faber
polynomials and its application to seismic wave modelling* (`arXiv:2211.00084`). Each item is
accompanied by a compiling Lean 4 counterexample and the amended definition used in the
formalization.

### 1. Overlapping, Empty, and Depth-Inverted Branches in Test Cases #5 and #7

- **Location**: Appendix A.3, Test Case #5
  (`manuscript_Faber_polynomials.tex`, ll. 1439–1443), Test Case #7 (ll. 1466–1475), and Figure 9
  (`\label{fig_snapshoots}`, `figures/vel_map.pdf` and `figures/wave_propagation_example{0..3}.pdf`,
  ll. 980–998).
- **Note**: On $\Omega = [0, 8] \times [0, 8]$, the piecewise definitions of $c(x, y)$ (Test
  Case #5) and $\mu(x, y), \lambda(x, y)$ (Test Case #7) list the three branches
  1. $y \ge 4$,
  2. $(y < 4 \text{ and } x \le 6) \text{ or } (16/3 < y < 4 \text{ and } x > 6)$,
  3. $6 \le x \text{ and } y \le 16/3$.
  Because $4 < 16/3$, the second disjunct $16/3 < y < 4$ is empty, while the third branch overlaps
  the first branch on $[6, 8] \times [4, 16/3]$ (for example, at $(7, 5)$) and overlaps the second
  branch on $\{6\} \times [0, 4)$ (for example, at $(6, 2)$). As written, the literal branch
  specifications are multi-valued on $\Omega$ rather than single-valued functions. In addition,
  Figure 9 (`vel_map.pdf` and `wave_propagation_example{0..3}.pdf`) plots the vertical axis as
  downward `Depth [km]` from $0$ (top) to $8$ (bottom): the initial perturbation at $(4, 2)$ lies
  inside the upper layer $\text{Depth} \le 4$ ($c = 3$), the middle/left region
  $(4 < \text{Depth} \wedge x < 6) \vee (4 < \text{Depth} < 16/3 \wedge 6 \le x)$ has $c = 6$, and
  the lower-right corner block $6 \le x \wedge 16/3 \le \text{Depth}$ has $c = 1$, indicating that
  the vertical inequalities in the first and third Appendix A.3 branches were inverted relative to
  downward depth.
- **Counterexamples**: In `Papers/arxiv_2211_00084/TestCases.lean`,
  - `not_exists_tc5_middle_branch` proves $\neg \exists y \in \mathbb{R},\; 16/3 < y \wedge y < 4$;
  - `isTc5VelocityLiteralBranch_multivalued`, `isTc7MuLiteralBranch_multivalued`, and
    `isTc7LambdaLiteralBranch_multivalued` prove that the literal branch relations
    `IsTc5VelocityLiteralBranch`, `IsTc7MuLiteralBranch`, and `IsTc7LambdaLiteralBranch` assign
    distinct values at both $(7, 5) \in \Omega$ and $(6, 2) \in \Omega$.
- **Formalization**:
  - `tc5VelocityRepaired`, `tc7MuRepaired`, and `tc7LambdaRepaired` formalize the unambiguous
    upward-$y$ corner partition ($y \ge 4$, $y < 4 \wedge x < 6$, $y < 4 \wedge 6 \le x$);
  - `tc5VelocityDepth`, `tc7MuDepth`, and `tc7LambdaDepth` formalize the exact Figure 9(a)
    downward-depth corner partition ($\text{Depth} \le 4$,
    $4 < \text{Depth} \wedge (x < 6 \vee \text{Depth} < 16/3)$, $6 \le x \wedge 16/3 \le \text{Depth}$),
    preserving the source location $(4, 2)$ in the $c = 3$ layer (`tc5VelocityDepth_values`) and
    exact maximum acoustic and P-/S-wave speeds (`tc5VelocityDepth_max`,
    `tc7PWaveSpeedSqDepth_max`, `tc7SWaveSpeedSqDepth_pos_and_max`).

### 2. Missing Square on $\pi$ in the Ricker Wavelet Prefactor for Test Cases #6 and #7

- **Location**: Appendix A.3, Test Case #6
  (`manuscript_Faber_polynomials.tex`, l. 1459) and Test Case #7 (l. 1478).
- **Note**: The time-dependent Ricker factor in $f(x, y, t)$ is written as
  $(1 - f_0^2 \pi (t - t_0)^2) e^{-f_0^2 \pi^2 (t - t_0)^2}$, with $\pi$ instead of $\pi^2$ in the
  polynomial prefactor, differing from the standard Ricker wavelet used in Test Case #3 (l. 1422),
  which has $(1 - f_0^2 \pi^2 (t - t_0)^2) e^{-f_0^2 \pi^2 (t - t_0)^2}$.
- **Counterexample**: In `Papers/arxiv_2211_00084/TestCases.lean`,
  `rickerWaveletMissingPiSq_ne_rickerWavelet` proves that `rickerWaveletMissingPiSq f₀ t₀ t`
  differs strictly from `rickerWavelet f₀ t₀ t` for every $f_0 \neq 0$ and $t \neq t_0$.
- **Formalization**: `tc6Source` and `tc7Source` use the standard `rickerWavelet` factor with $\pi^2$.

### 3. Omitted Imaginary Unit $i$ and Axis-Index Slip in Appendix A.4 Fourier Multipliers

- **Location**: Appendix A.4, 4th-order and
  8th-order multiplier tables (`manuscript_Faber_polynomials.tex`, ll. 1527–1530 and 1537–1548).
- **Note**:
  1. In the 4th-order formulas for $g_{11}, g_{12}, g_{21}, g_{22}$ (ll. 1527–1530) and the
     8th-order formulas (ll. 1537–1544), the outer shift exponentials omit the imaginary unit $i$
     (writing $e^{-2 k_x \Delta x} - e^{k_x \Delta x}$ instead of
     $e^{-2 i k_x \Delta x} - e^{i k_x \Delta x}$, whereas Section 5.1, ll. 806–807 includes $i$).
     The resulting literal expressions lose skew-adjointness $\overline{g_{11}} = -g_{21}$ and
     produce a positive real product $g_{11}(2\pi) g_{21}(2\pi) > 0$.
  2. In the 4th-order formula for $g_{22}$ (l. 1530), the argument is written with $k_x \Delta x$
     instead of $k_y \Delta x$, making it vanish identically for modes $(0, k_y)$ along the
     $y$-axis.
  3. In the 8th-order collocated second-derivative multipliers $h_{11}, h_{22}$ (ll. 1545–1548),
     the exponentials omit $i$ (writing $e^{\pm m k_x \Delta x}$ instead of
     $e^{\pm m i k_x \Delta x}$), turning trigonometric cosines into hyperbolic cosines; as a
     result, the literal expression is strictly positive at $\theta = 1$ (violating non-positivity
     of the discrete Laplacian symbol) and disagrees with the true symbol at $\theta = 1$ and
     $\theta = \pi$.
- **Counterexamples**: In `Papers/arxiv_2211_00084/FourierSymbols.lean`,
  - `staggered4G11LiteralAppA4_pi_ne` proves that `staggered4G11LiteralAppA4` and
    `staggered4G21LiteralAppA4` disagree with `staggered4G11`, violate skew-adjointness at
    $\theta = \pi$, fail $g_{11}(\pi) g_{21}(\pi) = -(7/3)^2$, and have strictly positive real
    product at $\theta = 2\pi$;
  - `staggered4G22LiteralAppA4_zero_pi_counterexample` proves
    `staggered4G22LiteralAppA4 0 π = 0 ≠ staggered4G21 π`;
  - `centered8HLiteralAppA4_counterexamples` and `centered8HLiteralAppA4_pi_ne` prove
    `0 < centered8HLiteralAppA4 1`, `centered8HLiteralAppA4 1 ≠ centered8H 1`, and
    `centered8HLiteralAppA4 π ≠ centered8H π`.
- **Formalization**: `staggered4G11`, `staggered4G21`, `staggered8G11`, `staggered8G21`, and `centered8H`
  formalize the exact Fourier symbols derived directly from the staggered and collocated
  finite-difference stencils in `Papers/arxiv_2211_00084/StaggeredDiscretization.lean`.

## Source & Attribution

- **Title**: *An explicit exponential time integrator based on Faber polynomials and its application to seismic wave modelling*
- **Author(s)**: Fernando V. Ravelo, Pedro S. Peixoto, Martin Schreiber
- **Copyright**: Copyright © 2022 Fernando V. Ravelo, Pedro S. Peixoto, Martin Schreiber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00084 (`arXiv:2211.00084v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers/arxiv_2211_00084/` live inside `namespace Papers.arxiv_2211_00084`
  and are proved with zero `sorry`s.
- Shared paper-independent Faber-ellipse theory (ellipse capacity, exterior conformal map,
  Chebyshev-Faber recurrence, uniform Faber expansion of $\exp$, and matrix $\ell^2$-operator norm
  error bounds) lives in `PaperLib.NumericalAnalysis.Approximation.FaberEllipse`, alongside
  existing `PaperLib.Analysis.Complex.FaberSeries` and
  `PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.*`.
- All analytical derivations, definitions, PDE formulations, finite-difference stencils and Taylor
  orders, spectral enclosures, Fourier symbol matrices, von Neumann stability and dispersion
  results, and benchmark test-case specifications from Sections 2–6 and Appendix A.1–A.4 of
  `manuscript_Faber_polynomials.tex` are formalized. Empirical
  numerical simulations, floating-point runtime measurements, and benchmark plots (e.g., error vs.
  CPU time curves and wavefield snapshots in Sections 4.2–6) are experimental artifacts outside the
  scope of formal proof.
- Minor LaTeX typesetting omissions in `manuscript_Faber_polynomials.tex` that do not affect the
  intended definitions — an omitted `+` before $(0, f, 0)^T$ in Section 3.1 (`\label{eq_2SD_1D}`,
  restored in Appendix A.1), an extra opening parenthesis in Appendix A.3 Test Case #1 `u_0(x)`,
  and a missing variable `x` in Appendix A.3 Test Case #3 `5.25 ≤` — are normalized directly in
  `WaveEquations.lean` and `TestCases.lean`. Mathematical discrepancies in literal Appendix A.3
  and Appendix A.4 formulas are documented with compiling counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2211_00084.SemilinearODE` | Sec. 2.1 (`eq_1st_ord`, `eq_const_var`) | Complex semilinear ODE solution predicate, two-way Duhamel equivalence, polynomial-forcing $\varphi$-series evaluation, non-vacuity witnesses |
| `Papers.arxiv_2211_00084.AugmentedMatrix` | Sec. 2.1 (`eq_matrix_ampli`) | Al-Mohy–Higham augmented block matrix $\tilde{H}$, block-exponential Duhamel bridge, step update, column-order separation witness |
| `Papers.arxiv_2211_00084.FaberApproximation` | Sec. 2.2 (`eq_faber_pol_0`–`eq_error_bound_FA`, `sec_conics`) | Matrix Faber recurrence, Chebyshev representation, scaling-and-squaring bounds, maximal convergence of Faber series for $\exp$, Bergamaschi–Vianello comparison |
| `Papers.arxiv_2211_00084.PMLDamping` | Sec. 3.1, Sec. 4.1 (`eq_bound_eigen_real`), App. A.1 | Quadratic PML profile $\beta_z$, continuity, clamping and half-cell grid bounds, `Metric.infDist` equivalence |
| `Papers.arxiv_2211_00084.WaveEquations` | Sec. 3.1 (`eq_2SD_1D`, `eq_1SD_1D`), App. A.1 | Continuous 1D/2D 1SD & 2SD acoustic and 2D elastic PML PDE predicates and zero-damping interior reductions |
| `Papers.arxiv_2211_00084.WaveWitnesses` | Sec. 3.1, App. A.1 | Exact plane-wave, elastic P-wave, damped PML mode, and mismatched-speed non-vacuity witnesses |
| `Papers.arxiv_2211_00084.StaggeredDiscretization` | Sec. 3.2 (`fig_staggered_2D`), App. A.2 (`fig_staggered_1D_b`) | 1D/2D staggered grid layouts, 4th- and 8th-order staggered and collocated finite-difference stencils, $O(\Delta x^4)$/$O(\Delta x^8)$ Taylor accuracy, discrete zero-Dirichlet operators |
| `Papers.arxiv_2211_00084.SpectrumAnalysis` | Sec. 4 (`sec_spectrum`, `eq_bound_eigen_real`) | Conjugation symmetry of real matrix spectra, continuum 1D 1SD symbol spectrum $\{0, -\beta \pm i c k\}$, spectral box bounds, capacity-optimal enclosing ellipse |
| `Papers.arxiv_2211_00084.FourierSymbols` | Sec. 5.1 (`eq_alpha`, `eq_deltaH`), App. A.4 | Courant number, 4th/8th-order discrete Fourier multipliers, all five scaled spatial symbol matrices, similarity reductions, exact spectra, Appendix A.4 counterexamples |
| `Papers.arxiv_2211_00084.StabilityDispersion` | Sec. 5.1 (`sec_stab`), Sec. 5.2 (`sec_disp`), Sec. 6 | Faber amplification matrix, von Neumann stability, exact 1D-to-2D $\sqrt{2}$ scaling, CFL bounds, numerical dispersion, phase-velocity convergence, efficiency metrics |
| `Papers.arxiv_2211_00084.TestCases` | Sec. 3.3 (`tab_num_experiments`), Sec. 4.2, Sec. 5.3, App. A.3 | Test Cases #1–#7 medium profiles (including Figure 9(a) Depth-coordinate corner profiles), smooth compactly supported bump/Ricker functions, maximum P/S-wave speeds, Appendix A.3 branch and Ricker counterexamples |
| `Papers.arxiv_2211_00084` | Umbrella | Re-exports all 11 modules above |
