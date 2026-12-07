# Concentration Inequalities for Paley–Wiener Spaces (`arXiv:2210.10029v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Syed Husain and Friedrich Littmann, *Concentration inequalities for Paley–Wiener spaces*, proving all theorems, propositions, lemmas, and corollaries of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on four minor mathematical discrepancies between statements and proofs/conventions in `Reconstruction_theorems_v4.tex` (`arXiv:2210.10029v2`). Each discrepancy is accompanied by a compiling counterexample on genuine carriers in [`Papers/arxiv-2210.10029/Errata.lean`](Papers/arxiv_2210_10029/Errata.lean).

### 1. Proposition 1 (Section 3, line 212): missing `2 / π` factor and doubled integration limits

- **Source statement (line 212)**:
  $$\frac{\partial}{\partial t}\bigl(\widehat{g}_\tau(t)\bigr) + \frac{\partial}{\partial \tau}\bigl(\widehat{g}_\tau(t)\bigr) = \int_{2\pi(t+\tau)}^{2\pi(t+\tau+1)} \frac{\sin^2 u}{u^2}\,du.$$
- **Corrected identity**:
  $$\frac{\partial}{\partial t}\bigl(\widehat{g}_\tau(t)\bigr) + \frac{\partial}{\partial \tau}\bigl(\widehat{g}_\tau(t)\bigr) = \frac{2}{\pi}\int_{\pi(t+\tau)}^{\pi(t+\tau+1)} \frac{\sin^2 u}{u^2}\,du.$$
- **Explanation & verification**: Line 245 of the paper's own proof derives the exact expression with prefactor $2/\pi$ and integration limits $\pi(t+\tau)$ to $\pi(t+\tau+1)$ (formalized in `deriv_gTauHat_t_add_tau` in `OneDimKernel.lean`). At $(t, \tau) = (-1, 1)$ (satisfying $\tau > 0$ from line 195), the true directional derivative is $(2/\pi)\int_0^\pi (\sin u / u)^2\,du$, which is strictly smaller than $\int_0^{2\pi} (\sin u / u)^2\,du$ (`erratum_prop1_counterexample` in `Errata.lean`).

### 2. Theorem 1 (Section 2, line 102): asymptotic limit of the normalized prefactor

- **Source statement (line 102)**: States $\lim_{\tau\delta \to \infty} C_{\tau,\delta} = 2$ for the normalized prefactor $2 / \widehat{g}_{\tau\delta/2}(\tau\delta/2)$ in $C_{\tau,\delta} = \frac{2}{\widehat{g}_{\tau\delta/2}(\tau\delta/2)}(\tau + \delta^{-1})$ (line 339).
- **Corrected limit**:
  $$\lim_{u \to \infty} \frac{2}{\widehat{g}_{u/2}(u/2)} = \frac{4}{1 + \widehat{g}_0(0)} > 2.$$
- **Explanation & verification**: While $\lim_{\tau \to \infty} \widehat{g}_\tau(0) = 1$ (`tendsto_gTauHat_zero_atTop` in `OneDimKernelProps.lean`), along the diagonal $t = \tau$ one has $\widehat{g}_\tau(\tau) = \frac{1}{2}(\widehat{g}_{2\tau}(0) + \widehat{g}_0(0)) \to \frac{1 + \widehat{g}_0(0)}{2} < 1$ (`tendsto_gTauHat_diag_atTop`). Because $0.65 < \widehat{g}_0(0) < 1$ (`gTauHat_zero_zero_gt`, `gTauHat_zero_zero_lt_one`), the normalized prefactor converges to $4 / (1 + \widehat{g}_0(0)) > 2$ (`theorem_1_prefactor_limit` in `OneDimTheorem.lean`; refuted limit $2$ in `erratum_thm1_prefactor_limit_counterexample`).

### 3. Theorem 2 (Section 2, line 110): missing `2π` factor in the smallness hypothesis

- **Source statement (line 110)**: Requires $\alpha\lambda < j_{d/2}(1)\,d^{-1/2}$ (with minor typographical slips $N \subseteq \mathbb{R}^d)$ and $[\lambda, \lambda]^d$ for $[-\lambda, \lambda]^d$), concluding
  $$\|G\chi_N\|_1 \le \frac{(\sqrt{d}\lambda)^{d/2}}{\alpha^{d/2} J_{d/2}(2\pi\sqrt{d}\alpha\lambda)} \sup_{x \in \mathbb{R}^d} |N \cap B(x, \alpha)|\,\|G\|_1.$$
- **Corrected hypothesis**:
  $$2\pi\sqrt{d}\,\alpha\lambda < j_{d/2}(1), \qquad\text{i.e.,}\qquad 2\pi\alpha\lambda < j_{d/2}(1)\,d^{-1/2}.$$
- **Explanation & verification**: The factor $2\pi$ is present in the ball Nyquist bound on line 130 ($\alpha < \frac{j_{d/2}(1)}{2\pi\sqrt{d}\lambda}$) and throughout Section 4 (lines 391 and 428), and is needed so that $2\pi\sqrt{d}\alpha\lambda$ lies strictly below the first positive zero $j_{d/2}(1)$ of $J_{d/2}$. Without the $2\pi$ factor, for $d = 1$ ($j_{1/2}(1) = \pi$), $\alpha = 1$, $\lambda = 3/4$, $N = \mathbb{R}$, and $G(x) = \mathrm{sinc}^2(\pi x / 2) \in \mathcal{B}_1([-3/4, 3/4])$, we have $\alpha\lambda = 3/4 < \pi$ while $2\pi\sqrt{1}\alpha\lambda = 3\pi/2 \in (\pi, 2\pi)$, giving $J_{1/2}(3\pi/2) < 0$ and making the right-hand side strictly negative while $\|G\chi_N\|_1 > 0$ (`erratum_thm2_missing_two_pi_counterexample` in `Errata.lean`, repaired in `theorem_2` in `HighDimTheorem.lean`).

### 4. Section 2 hypercube Nyquist bound (lines 131–134): Fourier normalization factor `2π`

- **Source statement (lines 131–134)**: Under the paper's unitary Fourier transform convention $\widehat{\varphi}(t) = \int \varphi(x) e^{-2\pi i x t}\,dx$ (line 56), states for $\lambda\delta < 2\pi$ that
  $$\rho(N, [-\delta/2, \delta/2]^d) < \frac{1}{2}\left(\frac{\sin(\lambda\delta/2)}{\lambda\delta/2}\right)^d.$$
- **Corrected bound (unitary Fourier convention)**: For $\lambda\delta < 1$,
  $$\rho(N, [-\delta/2, \delta/2]^d) < \frac{1}{2}\left(\frac{\sin(\pi\lambda\delta)}{\pi\lambda\delta}\right)^d.$$
- **Explanation & verification**: The expression on line 133 corresponds to the non-unitary $e^{-i x \cdot \xi}$ Fourier transform rather than the paper's unitary $e^{-2\pi i x \cdot t}$ normalization, where the one-dimensional Donoho–Logan threshold on line 77 is $\frac{\sin(\pi\tau\delta)}{2\pi\tau\delta}$ for $\tau\delta < 1$. At $d = 1$, $\lambda = 1/2$, $\delta = 2\pi$ ($\lambda\delta = \pi < 2\pi$), $N = [-9/10, 9/10]$, $F = 0$, $\widetilde{F}(x) = \mathrm{sinc}^2(\pi x / 2) \in \mathcal{B}_1([-1/2, 1/2])$ (with $\|\widetilde{F}\|_1 = 2$ and $\|\widetilde{F}\chi_{N^c}\|_1 \le 80/(9\pi^2) < 1$), and $n = \widetilde{F}\chi_N$, we have $\rho(N, [-\pi, \pi]) \le \frac{9}{10\pi} < \frac{1}{\pi} = \frac{1}{2}\frac{\sin(\lambda\delta/2)}{\lambda\delta/2}$, yet $\|F + n - \widetilde{F}\|_1 < 1 < \|F + n - F\|_1$, giving a counterexample to exact $L^1$ recovery under the paper's unitary convention (`erratum_cube_nyquist_convention_counterexample` in `Errata.lean`; repaired in `highDim_cube_nyquist_recovery` in `HighDimTheorem.lean`).

## Source & Attribution

- **Title**: *Concentration inequalities for Paley-Wiener spaces*
- **Author(s)**: Syed Husain, Friedrich Littmann
- **Copyright**: Copyright © 2022 Syed Husain, Friedrich Littmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10029 (`arXiv:2210.10029v2`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All formalizable results in `Reconstruction_theorems_v4.tex` (`arXiv:2210.10029v2`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four minor statement discrepancies documented and accompanied by compiling counterexamples in `## Formalization Notes` and [`Papers/arxiv-2210.10029/Errata.lean`](Papers/arxiv_2210_10029/Errata.lean). The heuristic large-dimension asymptotic comparisons in Section 2 (using Stirling's formula and Olver's Bessel expansion via $\simeq$ and $\sim$) are informal prose comparisons rather than formal theorem statements.

## Module Structure

- [`Papers/arxiv-2210.10029.lean`](Papers/arxiv_2210_10029/): Umbrella import module exporting the entire formalization under `namespace Papers.arxiv_2210_10029`.
- [`Papers/arxiv-2210.10029/Basic.lean`](Papers/arxiv_2210_10029/Basic.lean): Symmetric frequency intervals `[-τ, τ]` and hypercubes `[-λ, λ]^d`, integrable Paley–Wiener spaces `PW¹(Ω)`, maximum Nyquist density `ρ(N, K)`, Logan's `L¹` signal recovery theorem, the general convolution-inversion concentration bound, and discrete atomic measure convolution and Fourier inversion.
- [`Papers/arxiv-2210.10029/OneDimKernel.lean`](Papers/arxiv_2210_10029/OneDimKernel.lean): The compactly supported one-dimensional kernel `g_τ`, its Fourier transform `ĝ_τ`, and the directional derivative identity (Proposition 1).
- [`Papers/arxiv-2210.10029/OneDimKernelProps.lean`](Papers/arxiv_2210_10029/OneDimKernelProps.lean): Monotonicity, limit, numerical, and convexity properties of `ĝ_τ` (Corollary 1).
- [`Papers/arxiv-2210.10029/OneDimTheorem.lean`](Papers/arxiv_2210_10029/OneDimTheorem.lean): Rescaled kernel `g_{τ,δ}`, discrete convolution inverse `ν_{τ,δ}`, Theorem 1 (`(80 / 13)(τ + δ⁻¹)` and `(5 / 2)(τ + δ⁻¹)` bounds and exact prefactor limit), and one-dimensional Nyquist density recovery.
- [`Papers/arxiv-2210.10029/LaplaceBessel.lean`](Papers/arxiv_2210_10029/LaplaceBessel.lean): Euclidean ball indicator Fourier transform via Bessel functions `J_{d/2}` and the Laplace-transform representation of `x^p / J_p(x)` on `(-j_p(1), j_p(1))` (Lemma 1).
- [`Papers/arxiv-2210.10029/HighDimCoeffs.lean`](Papers/arxiv_2210_10029/HighDimCoeffs.lean): Continuous reciprocal of the ball-kernel Fourier transform and sign alternation of its hypercube Fourier coefficients `H_α(n)` (Lemma 2).
- [`Papers/arxiv-2210.10029/HighDimTheorem.lean`](Papers/arxiv_2210_10029/HighDimTheorem.lean): Absolute summability and exact `ℓ¹` norm of `H_α`, higher-dimensional discrete convolution inverse (Lemma 3), Theorem 2, and ball/hypercube Nyquist density recovery thresholds.
- [`Papers/arxiv-2210.10029/Errata.lean`](Papers/arxiv_2210_10029/Errata.lean): Compiling counterexamples on genuine carriers for the four statement discrepancies in `Reconstruction_theorems_v4.tex`.

## Correspondence with Source Statements

| Source Location | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (Logan's phenomenon) | `logan_recovery_uniqueness`, `recovery_of_concentration_bound` |
| Section 2, Theorem 1 | `theorem_1`, `theorem_1_Icc`, `theorem_1_large_product`, `theorem_1_prefactor_limit`, `oneDim_nyquist_recovery` |
| Section 2, Theorem 2 | `theorem_2` |
| Section 2 (lines 117–134) | `nyquistDensity`, `highDim_ball_nyquist_recovery`, `highDim_cube_nyquist_recovery` |
| Section 3 (lines 176–189) | `concentration_of_convolution_inverse` |
| Section 3, Proposition 1 | `deriv_gTauHat_t_add_tau`, `deriv_gTauHat_t_add_tau_pos` |
| Section 3, Corollary 1 | `abs_gTau_le`, `gTau_zero`, `strictMonoOn_gTauHat_zero`, `tendsto_gTauHat_zero_atTop`, `gTauHat_zero_zero_gt`, `gTauHat_one_one_gt`, `deriv2_gTauHat`, `concaveOn_gTauHat`, `convexOn_inv_gTauHat` |
| Section 4, Lemma 1 | `exists_laplace_rpow_div_besselJ`, `exists_laplace_besselJNormalized_inv` |
| Section 4, Lemma 2 (lines 404–408) | `HAlpha_sign` |
| Section 4, Lemma 3 | `d_dim_conv_inv` |
