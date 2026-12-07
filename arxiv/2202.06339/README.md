# A Simple Model of Radiating Solitary Waves (`arXiv:2202.06339v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. Douglas Wright, *"A simple model of radiating solitary waves"*
(`arXiv:2202.06339v1`, 2022), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A simple model of radiating solitary waves*
- **Author(s)**: J. Douglas Wright
- **Copyright**: Copyright © 2022 J. Douglas Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06339 (`arXiv:2202.06339v1`); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formal definitions, lemmas, propositions, theorems, and corollaries in
`simplestmodel.tex` (`arXiv:2202.06339v1`) are formalized and proved
under standard Lean axioms:

- **Section 1 & Section 2.1 (Model Setup & Global Well-Posedness)**: Coupled ODE system
  $\psi_t = i\omega\psi + \omega a(t) q(x-t)$ and $\dot{a}(t) = -\omega^{-1}\int_{\mathbb{R}} \operatorname{Re}(\psi(x,t))\,q(x-t)\,dx$
  on $L^2(\mathbb{R}; \mathbb{C}) \times \mathbb{R}$, conserved energy
  $E = \frac{1}{2} a(t)^2 + \frac{1}{2\omega^2}\int_{\mathbb{R}} |\psi(x,t)|^2\,dx$, global existence,
  uniqueness, and continuous dependence on compact time intervals (Theorem 2.1).
- **Section 2.2 & Section 2.3 (Delay & Renewal Reductions)**: Duhamel representation of $\psi(x,t)$,
  scalar continuous delay differential equation $\dot{a}(t) = j_\omega(t) - \int_0^t \cos(\omega(t-s))(q \star q)(t-s)a(s)\,ds$,
  integrated Volterra renewal equation, and $L^1$ Fourier convolution identity
  $K_\omega(0) = 2\pi^2 |\hat{q}(\omega)|^2$.
- **Section 3 (Long-Time Amplitude Asymptotics)**: Exponential-weight Laplace decay bounds,
  frequency shifting $K_\omega(z) = \frac{1}{2}\mathcal{L}[q \star q](z + i\omega) + \frac{1}{2}\mathcal{L}[q \star q](z - i\omega)$,
  unique simple resolvent pole $z = -\theta_\omega \in \mathbb{R}$ in $\{\operatorname{Re}(z) \ge -\rho/2\}$
  with $\theta_\omega = 2\pi^2 |\hat{q}(\omega)|^2 (1 + O(1/\omega))$ via Rouché's theorem and the
  intermediate value theorem (Lemma 3.1), simple-pole residue $r_\omega = 1 + O(1/\omega)$, and
  exponential amplitude decay $a(t) = \alpha e^{-\theta_\omega t} + b_\omega(t)$ with
  $\|b_\omega\|_{\rho'} < \infty$ for all $\rho' < \rho/2$ via half-plane Bromwich inversion
  (Theorem 3.2).
- **Section 4 (Oscillator Field & Moving-Frame Asymptotics)**: Stationary-frame convergence of
  $e^{-i\omega t}\psi(x,t)$ as $t \to \infty$ (Corollary 4.1), moving-frame radiation asymptotics
  $\psi(t + l, t) = \beta \omega r_\omega \sigma_\omega(l) e^{-\theta_\omega t} + \eta(l,t)$
  (Theorem 4.2), trailing periodic-wave limit as $l \to -\infty$, leading-edge exponential decay
  as $l \to +\infty$, and high-frequency solitary-wave core expansion
  $\sigma_\omega(l) = i q(l)/\omega + O(\theta_\omega + 1/\omega^2)$.
- **Section 5 (Simulations — Subsections 5.1–5.4 Profile Spectra)**: Exponentially weighted
  $W^{1,\infty}$ regularity, exact Fourier transforms, leading damping rates, and resonance vanishing
  for $q(x) = \operatorname{sech}(x)$, $q(x) = e^{-x^2}$, $q(x) = e^{-|x|}$, and
  $q(x) = (1 - |x|)_+$ (including exact zero exponential decay $\theta_{2\pi k} = 0$ for the unit
  tent profile at nonzero even multiples of $\pi$).

Section 5 (introduction and Figures 1–12) also presents qualitative MATLAB Runge–Kutta/Simpson
numerical simulations and plots, Remark 1 (Section 4) notes an open question on stronger modes of
convergence, and Section 6 (*Conclusions, remarks and future directions*) discusses generalizations
and open directions; these qualitative remarks and numerical plots are non-theorem prose outside
the formal theorem inventory.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2202_06339.lean` | Root umbrella importing all paper modules |
| [`Model.lean`](Papers/arxiv_2202_06339/Model.lean) | Fourier normalization, $L^2(\mathbb{R};\mathbb{C}) \times \mathbb{R}$ ODE vector field, conserved energy, and Theorem 2.1 |
| [`Defs.lean`](Papers/arxiv_2202_06339/Defs.lean) | Duhamel field, autocorrelation $q \star q$, delay/renewal kernels, Laplace transforms, and $K_\omega(0) = 2\pi^2|\hat{q}(\omega)|^2$ |
| [`ProfileSpectra.lean`](Papers/arxiv_2202_06339/ProfileSpectra.lean) | Subsections 5.1–5.4 profiles (`Real.sech`, Gaussian, peakon, `Fourier.tentKernel`), $W^{1,\infty}$ weights, spectra, and resonance zeros |
| [`DelayEquation.lean`](Papers/arxiv_2202_06339/DelayEquation.lean) | Bochner & pointwise Duhamel formulas, scalar delay & renewal equations, and Laplace resolvent equation |
| [`ResolventPole.lean`](Papers/arxiv_2202_06339/ResolventPole.lean) | Weighted Laplace decay estimates, high-frequency $K_\omega, K'_\omega$ bounds, and Lemma 3.1 |
| [`AmplitudeAsymptotics.lean`](Papers/arxiv_2202_06339/AmplitudeAsymptotics.lean) | Resolvent residue $r_\omega$, pole-subtracted transforms $W_\omega, B_\omega$, and Theorem 3.2 |
| [`MovingFrameProfile.lean`](Papers/arxiv_2202_06339/MovingFrameProfile.lean) | Corollary 4.1, moving-frame Laplace representation, spatial profile asymptotics, and Duhamel transfer |
| [`FieldAsymptotics.lean`](Papers/arxiv_2202_06339/FieldAsymptotics.lean) | Solution transfer for Corollary 4.1, Theorem 4.2 moving-frame asymptotics, and Subsections 5.1–5.4 decay-rate theorems |

## Building

```bash
lake build
```

## Formalization Notes

All numbered theorems, lemmas, and corollaries in J. Douglas Wright, *"A simple model of
radiating solitary waves"* (`arXiv:2202.06339v1`, `simplestmodel.tex`)
hold mathematically as stated under the paper's hypotheses.

Minor typographical misprints in intermediate displays and informal remarks of `arXiv:2202.06339v1`
do not affect any theorem statement or proof:

- **Section 2.3 (`simplestmodel.tex`, line 370)**: In the informal heuristic motivation preceding
  Section 3, $\pi^2$ is duplicated in $-2\pi^2\pi^2|\hat{q}(\omega)|^2 a$.
- **Section 3 (`simplestmodel.tex`, lines 471, 487, 561)**: In `\eqref{K is small}` (line 471), the
  second denominator prints $|z + i\omega|$ instead of $|z - i\omega|$; on lines 487 and 561, the
  pole $-\theta_\omega$ is printed $-\theta_\mu$.
- **Section 4 (`simplestmodel.tex`, lines 662, 713)**: In `\eqref{duhammove}` (line 662), the
  integrand phase prints $e^{i(t-s)}$ instead of $e^{i\omega(t-s)}$ (corrected in the definition of
  $\gamma_\omega(l,t)$ on line 667); in the formal expansion on line 713, $Q_l(\theta_\omega - i\omega)$
  appears for $Q_l(-\theta_\omega - i\omega)$.
- **Section 5 (`simplestmodel.tex`, lines 774, 812)**: In the figure-panel prose on line 774, the
  exponent prints $-2\pi|\hat{q}(\omega)|^2 t$ instead of $-2\pi^2|\hat{q}(\omega)|^2 t$; in the
  Section 5.4 summary display on line 812, the $(1 + \mathcal{O}(1/\omega))$ error factor on
  $\theta_\omega$ is suppressed.
