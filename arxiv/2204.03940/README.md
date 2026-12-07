# IgA-BEM for 3D Helmholtz Problems on Multi-Patch Domains (`arXiv:2204.03940v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`Main_rev_all.tex` of Antonella Falini, Tadej Kanduč, Maria Lucia
Sampoli, and Alessandra Sestini, *IgA-BEM for 3D Helmholtz problems on multi-patch domains using
B-spline tailored numerical integration* (`arXiv:2204.03940v2`). Each item is paired with a
formally verified counterexample and a sharp amended theorem proved under standard Lean axioms in
`Papers/arxiv_2204_03940/`.

### 1. Extraneous $\frac{1}{4\pi}$ factor in the $m = 1$ singular kernel expansion (Section 4.1)

- **Location**: `Main_rev_all.tex`, lines 461–462 (`arXiv:2204.03940v2`).
- **Source statement**: After defining the stripped weakly singular kernels $U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t}) = \|\tilde{\mathbf{x}}(\mathbf{s}) - \tilde{\mathbf{F}}(\mathbf{t})\|_2^{-1}$ and $U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t}) = (\tilde{\mathbf{x}}(\mathbf{s}) - \tilde{\mathbf{F}}(\mathbf{t})) \cdot \tilde{\boldsymbol{\nu}}(\mathbf{t}) / \|\tilde{\mathbf{x}}(\mathbf{s}) - \tilde{\mathbf{F}}(\mathbf{t})\|_2^3$ without the $\frac{1}{4\pi}$ fundamental-solution factor in Eq. (22) (lines 426–428) and the general series Eq. (25) (line 454), the unnumbered $m = 1$ display on lines 461–462 writes
  $$U_{\mathbf{s}}^1(\mathbf{z}) = \frac{1}{4\pi} R_{\mathbf{s}}(\mathbf{z})^{-1} \quad (U = U_{\mathrm{SL}}), \qquad U_{\mathbf{s}}^1(\mathbf{z}) = \frac{1}{4\pi} R_{\mathbf{s}}(\mathbf{z})^{-3} P_{\mathbf{s},2}^{[1]}(\mathbf{z}) \quad (U = U_{\mathrm{DL}}).$$
- **Note**: With the $\frac{1}{4\pi}$ prefactor present, $U(\mathbf{s}, \mathbf{t}) - U_{\mathbf{s}}^1(\mathbf{s} - \mathbf{t})$ retains an uncancelled $\left(1 - \frac{1}{4\pi}\right) R_{\mathbf{s}}(\mathbf{s} - \mathbf{t})^{-1}$ singularity as $\mathbf{t} \to \mathbf{s}$ and is therefore unbounded on $D \setminus \{\mathbf{s}\}$, contradicting the $C^{m-2}$ boundedness claim on line 450 and the $m = 1$ uniform remainder bound on line 620.
- **Formal counterexample**: `Papers.arxiv_2204_03940.fourPi_asym1_unbounded_counterexample` (`Papers/arxiv_2204_03940/SingularitySubtraction.lean`) proves that on the regular curved surface patch `curvedWitnessPatch` at the interior point $\mathbf{s} = (1/2, 1/2) \in [0, 1]^2$, for every $M \in \mathbb{R}$ there exists $\mathbf{t} \in [0, 1]^2 \setminus \{\mathbf{s}\}$ such that both $|U_{\mathrm{SL}}(\mathbf{s}, \mathbf{t}) - \frac{1}{4\pi} R_{\mathbf{s}}(\mathbf{s} - \mathbf{t})^{-1}| > M$ and $|U_{\mathrm{DL}}(\mathbf{s}, \mathbf{t}) - \frac{1}{4\pi} R_{\mathbf{s}}(\mathbf{s} - \mathbf{t})^{-3} P_{\mathbf{s},2}^{[1]}(\mathbf{s} - \mathbf{t})| > M$.
- **Formalization**: Omitting the extraneous $\frac{1}{4\pi}$ factor (`Papers.arxiv_2204_03940.singleLayerAsym1` and `Papers.arxiv_2204_03940.doubleLayerAsym1`, matching Eqs. (22) and (25)) cancels the leading $O(\|\mathbf{t} - \mathbf{s}\|_2^{-1})$ singularity and yields uniform $O(1)$ boundedness on $[0, 1]^2 \setminus \{\mathbf{s}\}$ (`Papers.arxiv_2204_03940.exists_singleLayer_sub_asym1_bound` and `Papers.arxiv_2204_03940.exists_doubleLayer_sub_asym1_bound`), which directly feeds the downstream singular quadrature error bounds in `Papers/arxiv_2204_03940/SingularQuadrature.lean`.

### 2. `min` instead of `max` in the asymptotic regular quadrature error displays (Section 4.3)

- **Location**: `Main_rev_all.tex`, lines 576–582 (`arXiv:2204.03940v2`).
- **Source statement**: Following the two-direction error bound Eq. (32) (lines 571–572), the paper writes the convergence orders in $H_{1,\mathbf{j}}$ and $\nu_1, \nu_2$ as
  $$C_1 \min\{H_{1,\mathbf{j}}^{p_1 + r_1 + 3}, H_{1,\mathbf{j}}^{p_2 + r_2 + 3}\} \qquad \text{and} \qquad \tilde{C}_1 \min\{(\nu_1 - 1)^{-p_1 - r_1 - 1}, (\nu_2 - 1)^{-p_2 - r_2 - 1}\}.$$
- **Note**: For $0 < H_{1,\mathbf{j}} < 1$ and $\nu_1, \nu_2 \ge 2$, the sum of two positive directional powers is controlled by the *larger* (slower-decaying) power, corresponding to the *smaller* exponent $\min\{p_1 + r_1, p_2 + r_2\} + 3$ (resp. $+ 1$). Placing $\min$ outside the powers selects the smaller (faster-decaying) term and fails whenever the two directional exponents or node counts differ. (Note that the analogous singular quadrature displays in Section 4.4, lines 629 and 633, correctly use $\max$ outside the powers.)
- **Formal counterexamples**: On the smooth polynomial $f(t_1, t_2) = t_1^2$ (`Papers/arxiv_2204_03940/QuadratureConvergence.lean`):
  - `Papers.arxiv_2204_03940.regQuad_min_H_counterexample`: for every $C_1 \in \mathbb{R}$, there exists $m \ge 1$ ($h = 2^{-m}$, $p_1 = 1, p_2 = 2$) where `regQuadErrorBound` strictly exceeds $C_1 \min\{h^{p_1 + r_1 + 3}, h^{p_2 + r_2 + 3}\}$.
  - `Papers.arxiv_2204_03940.regQuad_min_nu_counterexample`: for every $\tilde{C}_1 \in \mathbb{R}$, there exists $\nu \ge 2$ ($p_1 = 1, p_2 = 2$) where `regQuadErrorBound` strictly exceeds $\tilde{C}_1 \min\{(\nu - 1)^{-p_1 - r_1 - 1}, (\nu - 1)^{-p_2 - r_2 - 1}\}$.
  - `Papers.arxiv_2204_03940.clampedLinear_actual_quadError_gt_min_nu`: for every $\tilde{C}_1 \in \mathbb{R}$, with clamped bi-linear quasi-interpolation ($p_1 = p_2 = 1$), $\nu_1 = 2$, and $\nu_2 = \nu \to \infty$, the *actual* quadrature error equals $1/6$ and strictly exceeds $\tilde{C}_1 \min\{(\nu_1 - 1)^{-2}, (\nu_2 - 1)^{-2}\}$ for sufficiently large $\nu$.
- **Formalization**: Replacing the outer $\min$ with $\max$ yields the valid sharp upper bounds `Papers.arxiv_2204_03940.regQuadErrorBound_le_max_H` and `Papers.arxiv_2204_03940.regQuadErrorBound_le_max_nu`.

### 3. Sign of $(\mathbf{r} \cdot \mathbf{n}_{\mathbf{y}}) / r^2$ for the inward sphere normal (Section 5.2)

- **Location**: `Main_rev_all.tex`, lines 790–793 (`arXiv:2204.03940v2`).
- **Source statement**: For a sphere of radius $R$ with $\mathbf{r} = \mathbf{x} - \mathbf{y}$ (defined on line 226) and $\mathbf{n}$ pointing toward the center of the sphere (line 793, the normal pointing outward from the exterior domain $\Omega^{[e]}$), the paper writes
  $$\frac{\mathbf{r} \cdot \mathbf{n}_{\mathbf{y}}}{r^2} = -\frac{1}{2R}.$$
- **Note**: For any two distinct points $\mathbf{x}, \mathbf{y}$ on the sphere $\|\mathbf{z} - \mathbf{O}\|_2 = R$, the identity $r^2 = \|\mathbf{x} - \mathbf{y}\|_2^2 = 2R^2 - 2(\mathbf{x} - \mathbf{O}) \cdot (\mathbf{y} - \mathbf{O})$ gives $(\mathbf{x} - \mathbf{y}) \cdot (\mathbf{y} - \mathbf{O}) = -r^2 / 2$. Consequently, $(\mathbf{r} \cdot \mathbf{n}_{\mathbf{y}}) / r^2 = -1/(2R)$ holds for the *outward* unit normal $\mathbf{n}_{\mathbf{y}} = R^{-1}(\mathbf{y} - \mathbf{O})$, whereas for the *inward* unit normal $\mathbf{n}_{\mathbf{y}} = -R^{-1}(\mathbf{y} - \mathbf{O})$ pointing toward $\mathbf{O}$ (as specified on line 793), $(\mathbf{r} \cdot \mathbf{n}_{\mathbf{y}}) / r^2 = +1/(2R)$.
- **Formal counterexample**: `Papers.arxiv_2204_03940.sphere_chord_normal_inward_counterexample` (`Papers/arxiv_2204_03940/Benchmarks.lean`) exhibits $\mathbf{x} = (1, 0, 0)$ and $\mathbf{y} = (0, 1, 0)$ on the unit sphere ($R = 1$, $\mathbf{O} = 0$) with inward unit normal $\mathbf{n}_{\mathbf{y}} = -\mathbf{y}$, showing $(\mathbf{r} \cdot \mathbf{n}_{\mathbf{y}}) / r^2 = +1/2 \ne -1/2$.
- **Formalization**: Both exact sphere-normal identities are proved in `Papers.arxiv_2204_03940.sphere_chord_normal_outward` (for $\mathbf{n}_{\mathbf{y}} = R^{-1}(\mathbf{y} - \mathbf{O})$, yielding $-1/(2R)$) and `Papers.arxiv_2204_03940.sphere_chord_normal_inward` (for $\mathbf{n}_{\mathbf{y}} = -R^{-1}(\mathbf{y} - \mathbf{O})$, yielding $+1/(2R)$).

## Source & Attribution

- **Title**: *IgA-BEM for 3D Helmholtz problems on multi-patch domains using B-spline tailored numerical integration*
- **Author(s)**: Antonella Falini, Tadej Kanduč, Maria Lucia Sampoli, Alessandra Sestini
- **Copyright**: Copyright © 2022 Antonella Falini, Tadej Kanduč, Maria Lucia Sampoli, Alessandra Sestini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.03940 (`arXiv:2204.03940v2`, submitted 2022-04-08); arXiv math.NA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section in `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory of Falini, Kanduč, Sampoli, and Sestini (`arXiv:2204.03940v2`), exported by `Papers/arxiv_2204_03940.lean` inside `namespace Papers.arxiv_2204_03940`. Every declaration is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or open-conjecture axioms.

The formalization covers all analytical and mathematical content of Sections 2, 3, 4, 5, and the Appendix of `Main_rev_all.tex`:

- **Section 2 (3D Helmholtz problem & CBIE)**: time-harmonic wave-to-Helmholtz reduction, the 3D Helmholtz fundamental solution $\mathcal{G}_\kappa$ (bridged at $\kappa = 0$ to `TauCeti.newtonianKernel 3`), Euler real/imaginary splits, PDE and Sommerfeld radiation proofs, Dirichlet and Neumann CBIE operator formulations, and dominated-convergence derivation of the far-field pattern $u_\infty$.
- **Section 3 (Multi-patch isogeometric model)**: regular $C^2$ NURBS patches, Greville and improved Greville abscissas, discontinuous and $C^0$-glued multi-patch B-spline spaces (with a concrete curved two-patch rational arch witness `curvedArchSurface`), parametric collocation pullbacks via `μHE[2]` area formulas, and conformal patch-scaling identities.
- **Section 4 (B-spline tailored quadratures)**:
  - *Section 4.1*: smooth factorization of $\mathrm{Im}\,\partial_{\mathbf{n}}\mathcal{G}_\kappa$, degree-$0$ B-spline partition of unity, on-patch singularity characterization and minimum scaled distance, singularity subtraction, $m = 1$ asymptotic kernel cancellation (together with the $\frac{1}{4\pi}$ discrepancy counterexample), and inter-patch extrapolated source-point projection.
  - *Section 4.2*: Kronecker matrix factorization of the derivative-free bivariate quasi-interpolation scheme, tensor-product separability, clamped bi-linear QI error bound matching Eq. (29), and directional asymptotic decay orders.
  - *Section 4.3*: bivariate B-spline support integral, matrix evaluation in the local product spline space, general regular quadrature error transfer, unconditional error bounds for clamped bi-linear ($p_1 = p_2 = 1$) and superconvergent midpoint degree-$0$ ($p_1 = p_2 = 0, r_1 = r_2 = 1$) rules, sharp $\max$ convergence bounds, and smooth polynomial counterexamples refuting the displayed $\min$ formulas.
  - *Section 4.4*: singular quadrature matrix evaluation, exact degree-$0$ shift and $16$-term Cox–de Boor bivariate moment recurrence, singular quadrature error decomposition wired to Proposition 2 and $m = 1$ cancellation, and asymptotic error bounds in $H$ and $\nu$.
  - *Section 4.5*: near-singularity threshold $\eta_{\mathbf{j}}$ and patch threshold $\delta_k$, proving that $\tilde{r}_{\min,\mathbf{j}} \ge \eta_{\mathbf{j}}$ preserves regular quadrature convergence order at least $\frac{5}{2} + \min\{p_1 + r_1, p_2 + r_2\}$.
- **Section 5 (Analytical benchmark models & error metrics)**: relative $L^2(\Gamma)$ and pointwise modulus errors, the pulsating sphere solution (Helmholtz PDE, Sommerfeld condition, Neumann flux), incident plane wave and rigid-scattering CBIE reduction, exact outward/inward sphere chord-normal identities (with counterexample for the inward-normal sign discrepancy), and the interior torus Helmholtz eigenmode. (Empirical numerical-experiment plots and simulation tables in Section 5 and prose-only remarks in Section 6 are not theorems and carry no formal proof obligation.)
- **Appendix (Analytical properties of singular kernels)**: Proposition 1 directional limits, non-continuity witness on `curvedWitnessPatch`, Corollary 1 uniform boundedness of $g_{1,\mathbf{s}}, g_{2,\mathbf{s}}$ on $D \setminus \{\mathbf{s}\}$, diagonal vanishing of $\mathrm{Im}\,\partial_{\mathbf{n}}\mathcal{G}_\kappa$, and Proposition 2 integrability and $O(\max\{H_1, H_2\})$ bound.

Three minor source discrepancies in `arXiv:2204.03940v2` (Sections 4.1, 4.3, and 5.2) are documented with verified counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Section | Key Contents |
|---|---|---|
| `Defs.lean` | §§2–4, App. | Shared parametric patch, fundamental form, kernel, Helmholtz PDE, and CBIE definitions |
| `HelmholtzBIE.lean` | §2 | Wave-to-Helmholtz equivalence, $\mathcal{G}_\kappa$ calculus/PDE/Sommerfeld, CBIEs, far-field limit |
| `Benchmarks.lean` | §5 | Pulsating sphere, plane wave, rigid-scattering BIE, sphere normal identities, torus eigenmode |
| `MultiPatchGeometry.lean` | §3 | `MultiPatchSurface`, NURBS patches, `curvedArchSurface`, Greville & improved Greville nodes |
| `MultiPatchIgA.lean` | §3 | Discontinuous & $C^0$ spline spaces, collocation pullbacks, conformal scaling identities |
| `KernelAsymptotics.lean` | Appendix | Proposition 1 directional limits, first/second fundamental form calculus, `curvedWitnessPatch` |
| `SingularKernels.lean` | Appendix | Corollary uniform bounds for $g_1, g_2$, $\mathrm{Im}\,\partial_{\mathbf{n}}\mathcal{G}_\kappa \to 0$, Proposition 2 integral bound |
| `SingularitySubtraction.lean` | §4.1 | Remarks 1–2, singularity extraction, $m=1$ cancellation & $\frac{1}{4\pi}$ counterexample, inter-patch $\mathbf{s}_e$ |
| `QuasiInterpolation.lean` | §4.2 | Kronecker QI factorization, separability, clamped bi-linear Eq. (29) bound, $H/\nu$ decay |
| `RegularQuadrature.lean` | §4.3 | Bivariate B-spline integral, product-space matrix rule, bi-linear & midpoint superconvergence bounds |
| `QuadratureConvergence.lean` | §4.3 | Sharp $\max$ convergence orders in $H$ and $\nu$, three smooth counterexamples to displayed $\min$ bounds |
| `SingularQuadrature.lean` | §4.4 | Singular matrix rule, $16$-term Cox–de Boor moment recurrence, Eqs. (35)–(37), $H/\nu$ bounds |
| `NearSingularityThreshold.lean` | §4.5 | Thresholds $\eta_{\mathbf{j}}$ and $\delta_k$, convergence order $\ge \frac{5}{2} + \min\{p_1+r_1, p_2+r_2\}$ |
| `Papers/arxiv_2204_03940.lean` | All | Public umbrella exporting all 13 modules |
