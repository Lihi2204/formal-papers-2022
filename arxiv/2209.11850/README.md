# Griffiths inequalities for non-interacting rotors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ira Herbst, *Griffiths inequalities for non-interacting rotors*
(`arXiv:2209.11850v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Source: Ira Herbst, *Griffiths inequalities for non-interacting rotors*, `arXiv:2209.11850v1` (`main.tex`).

All three items below are minor typographical discrepancies in the source preprint. Each is witnessed by a Lean 4 counterexample theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems in Sections 2 and 3 hold in full under the corrected expressions.

1. **Chordal distance exponent in hemisphere coordinates (`main.tex`, lines 446, 450, and 453; `arXiv:2209.11850v1`)**:
   - *Source text*: Writes $|\sigma' - \sigma|^2 = |x|^2 (1 + |x|^4 (\sqrt{1 - |x|^2} + 1)^{-2})$ at line 446, and repeats the $|x|^4$ exponent inside the exponential kernel at lines 450 and 453.
   - *Discrepancy & repair*: For $\sigma' = \sqrt{1 - |x|^2}\,\sigma + x$ with $x \perp \sigma$, $(1 - \sqrt{1 - |x|^2})^2 = |x|^4 (\sqrt{1 - |x|^2} + 1)^{-2}$, so factoring out $|x|^2$ gives $|\sigma' - \sigma|^2 = |x|^2 (1 + |x|^2 (\sqrt{1 - |x|^2} + 1)^{-2})$ (`norm_sub_hemisphere_sq` in `Papers/arxiv-2209.11850/SphericalHeatKernel.lean`).
   - *Counterexample*: `Papers.arxiv_2209_11850.hemisphere_chordal_sq_source_counterexample` (`Papers/arxiv-2209.11850/SphericalHeatKernel.lean`) verifies that at $d = 1$, $\sigma = e_0$, and $x = (1/2) \in B_1(0)$, $|\sigma'(x) - \sigma|^2 \ne |x|^2 (1 + |x|^4 (\sqrt{1 - |x|^2} + 1)^{-2})$. Using the sharp identity `norm_sub_hemisphere_sq`, all downstream small-time asymptotics, generator consistency, Chernoff convergence, and `Theorem 2.1` follow in full.

2. **Normalization exponent sign in polar-to-Gaussian conversion (`main.tex`, line 472; `arXiv:2209.11850v1`)**:
   - *Source text*: Writes $C^{-1} = A_{n-1} \int_0^\infty s^{(\sum n_k + n - 1 + \sum_j n_{1,j})} e^{-s^2/2}\, ds / (\sqrt{2\pi})^{-n}$ with denominator $(\sqrt{2\pi})^{-n}$ instead of $(\sqrt{2\pi})^n$.
   - *Discrepancy & repair*: Dividing by $(\sqrt{2\pi})^n$ cancels the Gaussian normalization factor in line 471 and yields the exact polar-to-Gaussian conversion ratio `sphereGaussianMomentRatio` (`integral_sphere_eq_sphereGaussianMomentRatio_mul_integral_stdGaussian` and `integral_sphere_prod_inner_eq_sphereGaussianMomentRatio` in `Papers/arxiv-2209.11850/RotorGriffiths.lean`).
   - *Counterexample*: `Papers.arxiv_2209_11850.polar_gaussian_const_source_counterexample` (`Papers/arxiv-2209.11850/RotorGriffithsMain.lean`) evaluates the literal expression for $n = 2$ and total degree $L = 0$ (constant integrand $1$), obtaining $C_{\mathrm{lit}}^{-1} = 4\pi^2 \ne 1 = (C_{1,0})^{-1}$ and $\int_{\mathbb{S}^1} 1\, d\sigma \ne C_{\mathrm{lit}} \int_{\mathbb{R}^2} 1\, d\gamma_2$. Using the corrected $+n$ exponent in `sphereGaussianMomentRatio`, all downstream Isserlis–Wick contractions and `Theorem 2.1` follow in full.

3. **Trace coefficient in harmonic oscillator conjugation (`main.tex`, line 520; `arXiv:2209.11850v1`)**:
   - *Source text*: States that for $Q(x) = \sum_{i,j} f_{ij} x_i \cdot x_j / 2$ ($x_i \in \mathbb{R}^n$) and $A = \Delta - \nabla Q \cdot \nabla$, the unitary conjugate $e^{-Q/2} A e^{Q/2}$ is the negative of the harmonic oscillator Hamiltonian $H = -\Delta + |Fx|^2 / 4 - n\,\mathrm{tr}\,F$.
   - *Discrepancy & repair*: Since $\Delta(Q/2)(x) = \frac{n}{2}\,\mathrm{tr}\,F$, conjugation yields $e^{-Q/2} A (e^{Q/2} \psi) = \Delta\psi - (\|\widetilde{F} x\|^2 / 4 - \frac{n}{2}\,\mathrm{tr}\,F)\psi$, so the trace term in $H$ carries a factor of $n/2$ rather than $n$ (`exp_half_Q_ouGenerator_eq_neg_harmonicOscillator` in `Papers/arxiv-2209.11850/GaussianHarmonicAndTrotter.lean`).
   - *Counterexample*: `Papers.arxiv_2209_11850.harmonic_oscillator_trace_coeff_source_counterexample` (`Papers/arxiv-2209.11850/GaussianHarmonicAndTrotter.lean`) proves that for $n = 1$, $N = 1$, ferromagnetic coupling $F = (1)$, constant cone function $\psi \equiv 1 \in \mathcal{E}_{\mathrm{Gauss}}$, and $x = 0$, $e^{-Q(0)/2} A(e^{Q/2} \psi)(0) = 1/2 \ne 1$, where $1$ is the value given by the literal $-(-n\,\mathrm{tr}\,F)$ formula. All downstream Lie–Trotter convergence and `Proposition 3.1` proofs hold in full.

## Source & Attribution

- **Title**: *Griffiths inequalities for non-interacting rotors*
- **Author(s)**: Ira Herbst
- **Copyright**: Copyright © 2022 Ira Herbst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.11850 (`arXiv:2209.11850v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live inside `namespace Papers.arxiv_2209_11850` and formalize every result
in Sections 2 and 3 of `arXiv:2209.11850v1` under standard Lean axioms (`## Formalization Notes` records
three minor typographical discrepancies in `main.tex`, each verified with a counterexample
theorem and repaired with all downstream proofs intact):

- **Section 2 — Non-interacting rotors on $(\mathbb{S}^{n-1})^N$ (`Theorem 2.1`)**:
  - `griffiths_first_rotor`, `griffiths_first_rotor_ferromagnetic`: First Griffiths inequality
    $E(f) \ge 0$ for all $f \in \mathcal{E}$ (non-interacting and ferromagnetic cases).
  - `dirichletForm_rotorCone_nonneg`: Positivity of the spherical Dirichlet form on
    $\mathcal{E} \times \mathcal{E}$ using the identity
    $\langle \nabla_{\mathbb{S}^{n-1}} x_a, \nabla_{\mathbb{S}^{n-1}} x_b \rangle = \delta_{ab} - x_a x_b$.
  - `tendsto_heatKernelNormConst_mul`, `tendstoUniformly_sphericalHeatKernelOp_generator`,
    `tendsto_sphericalHeatKernelCLM_generator_of_mem_sphericalHarmonicSubmodule`,
    `chernoff_theorem_banach`, `tendsto_chernoffApprox_sphericalHeatKernel`: Small-time
    asymptotic normalization $c(t) (4\pi t)^{d/2} \to A_d$, uniform and $L^2$ generator
    consistency $(U(t) Y - Y)/t \to \Delta_{\mathbb{S}^d} Y$ on spherical harmonics,
    Chernoff's theorem (`Theorem 2.2`), and convergence $U(t/m)^m \to e^{t\Delta_{\mathbb{S}^d}}$.
  - `integral_prod_inner_mul_mem_rotorCone`, `multiSiteHeatSemigroup_mem_closure_rotorConeLp`:
    Preservation of $\mathcal{E}$ by polynomial inner-product kernels $\langle \sigma, \sigma' \rangle^k$
    and invariance of the $L^2((\mathbb{S}^{n-1})^N)$-closure $\overline{\mathcal{E}}$ under $e^{t\Delta}$.
  - `griffiths_second_rotor`, `griffiths_rotor_theorem`: Second Griffiths inequality
    $(E f)(E g) \le E(f g)$ and combined Theorem 2.1 for all $n \ge 2$, $N \in \mathbb{N}$, and
    $f, g \in \mathcal{E}$, with non-vacuity witness `rotor_griffiths_nonvacuous`.

- **Section 3 — Ferromagnetic Gaussian spins on $(\mathbb{R}^n)^N$ (`Proposition 3.1`)**:
  - `griffiths_first_gaussian`: First Griffiths inequality $\mathbb{E}(f) \ge 0$ for
    $f \in \mathcal{E}_{\mathrm{Gauss}}$ with respect to $Z^{-1} e^{-\frac{1}{2}\sum_{i,j} f_{ij} \langle x_i, x_j \rangle}\, dx$
    for positive-definite ferromagnetic coupling matrices $F = (f_{ij})$ ($f_{ij} \le 0$ for $i \ne j$).
  - `ouMehlerOp_mem_gaussianCone`, `euclideanHeatOp_mem_gaussianCone`,
    `ferromagneticDriftOp_mem_gaussianCone`, `trotterStep_iterate_mem_gaussianCone`: Cone
    invariance under the Ornstein–Uhlenbeck Mehler semigroup $e^{tA}$ ($A = \Delta - \nabla Q \cdot \nabla$),
    the heat and drift semigroups $e^{t\Delta}$ and $e^{-t\nabla Q \cdot \nabla}$, and the
    iterated Lie–Trotter step `(trotterStep n N F s)^[m]`.
  - `tendsto_trotterCovDiff_div`, `tendsto_trotterStep_iterate_pointwise`,
    `tendsto_trotterStep_iterate_L2`, `exp_half_Q_ouGenerator_eq_neg_harmonicOscillator`:
    Pointwise and $L^2(\mu)$ Lie–Trotter product convergence to `ouMehlerOp` / `ouSemigroupL2`,
    and unitary conjugation $e^{-Q/2} A e^{Q/2}$ to the harmonic oscillator Hamiltonian.
  - `gaussianDirichletForm_nonneg`, `integral_mul_ouGenerator_eq_neg_gaussianDirichletForm`:
    Positivity of the Gaussian Dirichlet form and integration by parts
    $\int f A u\, d\mu = -\int \sum_i \langle \nabla_i f, \nabla_i u \rangle\, d\mu$.
  - `hasDerivAt_inner_ouSemigroupL2`, `antitoneOn_inner_ouSemigroupL2`,
    `griffiths_second_gaussian`, `griffiths_gaussian_proposition`: Correlation decay, second
    Griffiths inequality $(\mathbb{E} f)(\mathbb{E} g) \le \mathbb{E}(f g)$, and combined
    Proposition 3.1 for all $n, N \in \mathbb{N}$, ferromagnetic couplings $F$, and
    $f, g \in \mathcal{E}_{\mathrm{Gauss}}$, with non-vacuity witness `gaussian_griffiths_nonvacuous`.

- **Formalization notes counterexamples (`## Formalization Notes`)**:
  - `hemisphere_chordal_sq_source_counterexample` (`main.tex`, lines 446, 450, 453),
  - `polar_gaussian_const_source_counterexample` (`main.tex`, line 472),
  - `harmonic_oscillator_trace_coeff_source_counterexample` (`main.tex`, line 520).

## Module Map

- `Papers/arxiv-2209.11850.lean`: Root export umbrella importing all modules below.
- `Papers/arxiv-2209.11850/RotorCone.lean`: Rotor space $(\mathbb{S}^{n-1})^N$, generating cone
  $\mathcal{E}$, coordinate expectations, and first Griffiths inequality (`griffiths_first_rotor`).
- `Papers/arxiv-2209.11850/DirichletForm.lean`: Tangential sphere gradient identity and
  positivity of the Dirichlet form on $\mathcal{E} \times \mathcal{E}$.
- `Papers/arxiv-2209.11850/SphericalHeatKernel.lean`: Approximate spherical heat kernel $U(t)$,
  normalization constant $c(t)$, $L^2(\mathbb{S}^d)$ operator bounds, and
  `hemisphere_chordal_sq_source_counterexample`.
- `Papers/arxiv-2209.11850/SphericalHeatNormAsymptotic.lean`: Small-time asymptotic
  $c(t) (4\pi t)^{d/2} \to A_d$ as $t \to 0^+$.
- `Papers/arxiv-2209.11850/SphericalHeatGenerator.lean`: Uniform and $L^2$ small-time generator
  limits $(U(t) Y - Y)/t \to \Delta_{\mathbb{S}^d} Y$ on spherical harmonics.
- `Papers/arxiv-2209.11850/SphericalHeatSemigroup.lean`: Spectral heat semigroup
  $e^{t\Delta_{\mathbb{S}^d}}$, Chernoff convergence $U(t/m)^m \to e^{t\Delta_{\mathbb{S}^d}}$,
  multi-site semigroup $e^{t\Delta}$, derivative formula, and $t \to \infty$ ergodicity.
- `Papers/arxiv-2209.11850/RotorGriffiths.lean`: Polar-to-Gaussian conversion, Isserlis–Wick
  pairings, and vanishing of odd-degree single-site coordinate integrals.
- `Papers/arxiv-2209.11850/RotorPolynomialKernel.lean`: Preservation of $\mathcal{E}$ under
  tensor products of inner-product kernels $\prod_r \langle \sigma_r, \sigma'_r \rangle^{k_r}$.
- `Papers/arxiv-2209.11850/RotorGriffithsMain.lean`: Multi-site kernel closure invariance
  $e^{t\Delta}\mathcal{E} \subseteq \overline{\mathcal{E}}$, correlation decay, **Theorem 2.1**
  (`griffiths_second_rotor`, `griffiths_rotor_theorem`),
  `polar_gaussian_const_source_counterexample`, and `rotor_griffiths_nonvacuous`.
- `Papers/arxiv-2209.11850/GaussianGriffiths.lean`: Ferromagnetic coupling matrices $F$,
  M-matrix exponential and $F^{-1}$ positivity, Gaussian spin measure, and first Griffiths
  inequality (`griffiths_first_gaussian`).
- `Papers/arxiv-2209.11850/GaussianOrnsteinUhlenbeck.lean`: Mehler formula for the
  Ornstein–Uhlenbeck semigroup $e^{tA}$ and $L^2(\mu)$ contraction semigroup construction.
- `Papers/arxiv-2209.11850/GaussianIntegrationByParts.lean`: Positivity of the Mehler covariance
  $S - e^{-t\tilde F} S e^{-t\tilde F}$ and multivariate Gaussian integration by parts.
- `Papers/arxiv-2209.11850/GaussianConeInvariance.lean`: Cone invariance under $e^{tA}$,
  Euclidean heat semigroup $e^{t\Delta}$, and ferromagnetic drift semigroup
  $e^{-t \nabla Q \cdot \nabla}$.
- `Papers/arxiv-2209.11850/GaussianTrotter.lean`: Self-adjointness of $e^{tA}$ on $L^2(\mu)$
  and $t \to \infty$ ergodicity.
- `Papers/arxiv-2209.11850/GaussianDirichletForm.lean`: Generator $A = \Delta - \nabla Q \cdot \nabla$
  and positivity of the Gaussian Dirichlet form on $\mathcal{E}_{\mathrm{Gauss}} \times \mathcal{E}_{\mathrm{Gauss}}$.
- `Papers/arxiv-2209.11850/GaussianGeneratorBounds.lean`: Gaussian generator integration by parts
  and uniform small-time polynomial growth bounds.
- `Papers/arxiv-2209.11850/GaussianHarmonicAndTrotter.lean`: Pointwise and $L^2(\mu)$ Lie–Trotter
  product convergence $(e^{t\Delta/m} e^{-t\nabla Q \cdot \nabla/m})^m \to e^{tA}$, harmonic
  oscillator unitary conjugation $e^{-Q/2} A e^{Q/2}$, and
  `harmonic_oscillator_trace_coeff_source_counterexample`.
- `Papers/arxiv-2209.11850/GaussianTrotterGriffiths.lean`: Time derivative of correlations,
  antitone decay, **Proposition 3.1** (`griffiths_second_gaussian`,
  `griffiths_gaussian_proposition`), and `gaussian_griffiths_nonvacuous`.
