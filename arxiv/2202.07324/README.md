# Formalization of `arXiv:2202.07324v2`: Asymptotic Characterisation of Localised Defect Modes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard V. Craster and Bryn Davies, *Asymptotic characterisation of
localised defect modes: Su-Schrieffer-Heeger and related models* (`arXiv:2202.07324v2`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: Richard V. Craster and Bryn Davies, *Asymptotic characterisation of localised defect
modes: Su-Schrieffer-Heeger and related models*, `arXiv:2202.07324v2`
(`SSH_HFH-arXiv.tex`).

1. **Unrestricted inline spectrum definition in Lemma 1 (`SSH_HFH-arXiv.tex`, Section 2.1,
   lines 117, 125, 127–135).**
   - *Source statement*: Lines 127–130 state the Helmholtz ODE `\eqref{eq:helmholtz}` for
     $(u, \omega) \in C^2(\mathbb{R}^2) \times \mathbb{C}$ with $u \not\equiv 0$. Line 131
     introduces propagating Bloch-quasiperiodic modes in $L^2_\alpha(\mathbb{R})$ and decaying
     localised modes in $L^2(\mathbb{R})$, and in the next sentence defines $\sigma(c)$ in
     inline prose as the set of $\omega$ admitting a solution $(u, \omega)$ to
     `\eqref{eq:helmholtz}`, followed by Lemma 1 (lines 133–135) asserting
     $\sigma(c) \subset \mathbb{R}$ for strictly positive real-valued $c(x)$.
   - *Mathematical discrepancy*: Taken literally without repeating the $L^2_\alpha(\mathbb{R})$ or
     $L^2(\mathbb{R})$ (or decay / quasiperiodic) condition in the definition of $\sigma(c)$ on
     line 131, every $\omega \in \mathbb{C}$ admits a nonzero entire solution on $\mathbb{R}$.
     For $c(x) \equiv 1$ and $\omega = \mathrm{i}$, $u(x) = e^x \in C^\infty(\mathbb{R})$ is
     nonzero and satisfies $u'' + (\mathrm{i}^2 / 1^2) u = e^x - e^x = 0$, so
     $\mathrm{i} \in \mathrm{rawOdeSpectrum}(\mathbf{1})$ with
     $\operatorname{Im}(\mathrm{i}) = 1 \neq 0$.
   - *Formalization and counterexample*:
     `Papers.arxiv_2202_07324.not_real_of_rawOdeSpectrum_const_one` exhibits
     $\mathrm{i} \in \mathrm{rawOdeSpectrum}(\mathbf{1})$. Under the intended mode classes
     from line 131, `Papers.arxiv_2202_07324.im_eq_zero_of_bloch_shift_helmholtzSol`
     ($L^2_\alpha(\mathbb{R})$ Bloch-quasiperiodic modes),
     `Papers.arxiv_2202_07324.im_eq_zero_of_sq_integrable_helmholtzSol` and
     `Papers.arxiv_2202_07324.im_eq_zero_of_sq_integrable_u_helmholtzSol` (square-integrable
     $L^2(\mathbb{R})$ modes), `Papers.arxiv_2202_07324.im_eq_zero_of_decaying_helmholtzSol`
     (spatial decay along sequences tending to $\pm\infty$), and
     `Papers.arxiv_2202_07324.im_eq_zero_of_quasiperiodic_helmholtzSol` (quasiperiodic cell
     boundary conditions $u(0) = e^{\mathrm{i} h \alpha} u(h)$, $u'(0) = e^{\mathrm{i} h \alpha} u'(h)$)
     all establish $\operatorname{Im}(\omega) = 0$.

2. **Swapped boundary values $f(0)$ and $g(0)$ in the proof of Theorem 4 (`SSH_HFH-arXiv.tex`,
   Section 3.3, lines 731–738).**
   - *Source statement*: In the proof of , the displayed formulas
     solving `\eqref{eq:general_f_half}` write
     $$f(\eta) = \frac{(P_0)_{12}(P_0)_{21} g(0)}{4 \mathcal{T}_f^2} e^{-\mathcal{T}_f |\eta|} \quad \text{and} \quad g(\eta) = \frac{(P_0)_{12}(P_0)_{21} f(0)}{4 \mathcal{T}_f^2} e^{-\mathcal{T}_f |\eta|},$$
     swapping $f(0)$ and $g(0)$ on the right-hand sides.
   - *Mathematical discrepancy*: From Lemma 4, the two decoupled
     point-source equations in `\eqref{eq:general_f_half}` have solutions
     $f(\eta) = \frac{(P_0)_{12} g(0)}{2 \mathcal{T}_f} e^{-\mathcal{T}_f |\eta|}$ and
     $g(\eta) = \frac{(P_0)_{21} f(0)}{2 \mathcal{T}_f} e^{-\mathcal{T}_f |\eta|}$.
     Substituting the second equation at $\eta = 0$ into the first gives $f(0)$ (not $g(0)$) in
     the numerator of $f(\eta)$, and vice versa for $g(\eta)$. For valid parameters
     $(\mathcal{T}_f, (P_0)_{12}, (P_0)_{21}, f(0), g(0)) = (1, 4, 1, 2, 1)$ satisfying
     $(P_0)_{12}(P_0)_{21} = 4\mathcal{T}_f^2$, the printed formula evaluates at $\eta = 0$ to
     $1 \neq 2 = f(0)$ and $2 \neq 1 = g(0)$.
   - *Formalization and counterexample*:
     `Papers.arxiv_2202_07324.coupledPointSource_printed_swap_ne` proves the inequality at
     $\eta = 0$ for $(\mathcal{T}_f, (P_0)_{12}, (P_0)_{21}, f(0), g(0)) = (1, 4, 1, 2, 1)$,
     while `Papers.arxiv_2202_07324.coupledPointSource_distributional_system`,
     `Papers.arxiv_2202_07324.coupledPointSource_consistency`, and
     `Papers.arxiv_2202_07324.thm_HFH_envelope_half_of_coupled_ode` formalize the corrected
     coupled solution and deduce the unaffected consistency law
     $\mathcal{T}_f = \tfrac{1}{2}\sqrt{(P_0)_{12}(P_0)_{21}}$ and Theorem 4.

## Source & Attribution

- **Title**: *Asymptotic characterisation of localised defect modes: Su-Schrieffer-Heeger and related models*
- **Author(s)**: Richard V Craster, Bryn Davies
- **Copyright**: Copyright © 2022–2023 Richard V Craster, Bryn Davies (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07324 (`arXiv:2202.07324v2`, updated 2023-02-21); arXiv math.AP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All numbered lemmas, theorems, corollaries, and concrete piecewise-constant wave-speed models in
`SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`) are formalized under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in the namespace
`Papers.arxiv_2202_07324`:

- **Carathéodory Helmholtz ODE & Transfer Matrices** (`HelmholtzODE.lean`, `TransferMatrix.lean`):
  local `L¹` admissibility of `c(x)⁻²`, Carathéodory integral solutions to
  `u'' + (ω² / c²(x)) u = 0`, Cauchy uniqueness, global IVP existence, Wronskian constancy,
  unimodularity `det T(ω) = 1` (Lemma 2), cocycle, and reflection symmetry `S T(ω) S = T(ω)⁻¹`.
- **Floquet–Bloch Spectrum & Decay** (`FloquetBloch.lean`, `BlochDecay.lean`):
  reality of eigenfrequencies under `L²_α(ℝ)`, `L²(ℝ)`, spatial decay, or quasiperiodic boundary
  conditions (Lemma 1), Floquet–Bloch dispersion relation on the Brillouin zone `[0, 2π / h)`
  (and `exists_not_abs_lt_one_of_alpha_in_Ico_two_pi` confirming `[0, 2π / h)` rather than
  `[0, 2π)` is required when `h < 1`), trace criterion `|trace T(ω)| ≤ 2`, hyperbolic eigenpairs
  `|λ₁| < 1 < |λ₂|` outside the Bloch spectrum (Lemma 3), non-decay of unimodular matrix powers
  inside the spectrum, and uniform cellwise Carathéodory Grönwall propagation from lattice decay
  to continuum decay as `x → ±∞`.
- **Distributional Point-Source ODEs & Envelope Bounds** (`DistributionalODE.lean`):
  exact distributional solution `f'' - α² f + g(k) δ_k = 0` in `𝓓'(⊤, ℝ)` for two-sided
  exponential kernels (Lemma 4), two-point-source superposition, coupled interface system
  consistency, and uniform exponential-envelope approximation bounds for hyperbolic eigenvalue
  powers.
- **Bounded & Semi-Infinite Defect Modes** (`BoundedDefect.lean`, `BoundedDefectEnvelope.lean`,
  `SemiInfiniteDefect.lean`):
  dispersion relations (Theorems 1 and 3), exact modal representations and uniform geometric decay
  rates `O(|λ₁|^{|n|})` and `O(|λ₁^A|^{-n})`, `O(|λ₁^B|^n)` (Corollaries 1 and 2), and uniform
  high-frequency homogenisation exponential-envelope and signed `(-1)^n` anti-periodic
  standing-wave bounds for normalized `IsHelmholtzLocalizedSol` eigenmodes (Theorems 2 and 4).
- **Piecewise-Constant Models, SSH Band-Gap Opening, Zak Phase & End-to-End Instantiations**
  (`PiecewiseMedia.lean`, `ZakPhase.lean`, `Examples.lean`):
  closed-form layer transfer matrices `T_c(r, l, ω)`, locally perturbed periodic media, periodic and dislocated Su–Schrieffer–Heeger media, symmetric half-cell factorization `sshHalfCellMat`, band-gap opening
  for `d ≠ 1 / 2` and first band-edge parity dichotomy (`1 < r` and `0 < r < 1`, Section 2.6),
  Zak phase `φ_z` evaluation and `0` vs. `π` (mod `2π`) quantization in inversion-symmetric
  periodic gauge with non-vacuous witnesses, Su–Schrieffer–Heeger interface media with
  equal-diagonal and zero-diagonal perturbation lemmas (Lemmas 5 and 6), double-defect rainbow
  filtering transfer matrices, and concrete normalized localized eigenmode
  witnesses.

Numerical plots and root-finding figures in Sections 2.5, 2.6, 3.4, and 4 are outside the scope
of the formal theorem statements; all analytical formulas and transfer-matrix identities underlying
those sections are formalized. Two minor source statement/proof discrepancies identified during
formalization are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2202_07324.lean`: root umbrella module exporting all submodules.
- `Papers/arxiv_2202_07324/HelmholtzODE.lean`: Carathéodory Helmholtz ODE well-posedness.
- `Papers/arxiv_2202_07324/TransferMatrix.lean`: `2 × 2` transfer matrices, Wronskian, and Lemma 2.
- `Papers/arxiv_2202_07324/FloquetBloch.lean`: Lemma 1, Floquet–Bloch spectrum, and Lemma 3.
- `Papers/arxiv_2202_07324/BlochDecay.lean`: quasiperiodic Bloch states and cellwise Grönwall decay.
- `Papers/arxiv_2202_07324/DistributionalODE.lean`: Lemma 4 distributional ODE and envelope bounds.
- `Papers/arxiv_2202_07324/BoundedDefect.lean`: Theorem 1 and Corollary 1.
- `Papers/arxiv_2202_07324/BoundedDefectEnvelope.lean`: symmetric-defect modal parity and Theorem 2.
- `Papers/arxiv_2202_07324/SemiInfiniteDefect.lean`: Theorem 3, Corollary 2, and Theorem 4.
- `Papers/arxiv_2202_07324/PiecewiseMedia.lean`: piecewise-constant, SSH, Lemmas 5–6, and rainbow matrices.
- `Papers/arxiv_2202_07324/ZakPhase.lean`: SSH half-cell factorization, band-gap opening, band-edge parity, and Zak phase quantization.
- `Papers/arxiv_2202_07324/Examples.lean`: end-to-end instantiations and localized-mode witnesses.
