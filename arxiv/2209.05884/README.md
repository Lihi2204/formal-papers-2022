# On the Thermodynamics of the $q$-Particles (`arXiv:2209.05884v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all sections, definitions, propositions, theorems, thermodynamic formulas, continuum equations of state, and Boolean Fock space results in Fabio Ciolli and Francesco Fidaleo, *On the Thermodynamics of the $q$-Particles* (`arXiv:2209.05884v1`, Entropy 2022, 24(2), 159), inside `namespace Papers.arxiv_2209_05884` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems. Four local statement discrepancies in `main.tex` are formally disproved on genuine Hilbert-space carriers and replaced with their sharp amended versions in [Formalization Notes](#formalization-notes).

## Formalization Notes

Four local formulas/remarks in `main.tex` have formal disproofs and adjusted formulations recorded in [Formalization Notes](#formalization-notes):

1. **Theorem 4.1 (`\label{Qgp}`, `main.tex:655`)**: spurious $q$ factor in the Bose-like upper bound exponent (`thm4_1_paper_bound_false`, repaired by `grandPartition_le_bose`).
2. **Fugacity derivative `\eqref{pivu}` (`main.tex:742, 748`)**: omitted $\beta$ factor in $N = -z \partial_z \Omega_q$ (`eq_pivu_paper_false`, repaired by `totalNum_eq_neg_beta_mul_z_deriv_landauPotential`).
3. **Thermal wavelength (`main.tex:789`)**: $2\pi$ placed in numerator rather than denominator (`eq_PcontFERMI_paper_wavelength_false`, `eq_1_vcontFERMI_paper_wavelength_false`, repaired via `thermalWavelength`).
4. **Boolean occupation strictness (`main.tex:882`)**: strictness $n(\varepsilon) < N$ fails on $\mathbb{C}^2$ with $H = I$ (`boolean_strict_ineq_dim_gt_one_false`, sharply characterized by `booleanOccNum_lt_booleanTotalNum_iff`).

During the formalization of Fabio Ciolli and Francesco Fidaleo, *On the Thermodynamics of the $q$-Particles* (`arXiv:2209.05884v1`, Entropy 2022, 24(2), 159), four local statement discrepancies were identified in the source LaTeX (`main.tex`). For each item below, the formalization provides both a counterexample under all standing hypotheses of Sections 1–2 (separable complex Hilbert space $\mathcal{H}$, nonnegative self-adjoint Hamiltonian $H$ with compact resolvent and Gibbs trace-class $e^{-\beta H}$) and the corresponding sharp amended statement, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 4.1 (`\label{Qgp}`, `main.tex:649–658`, `arXiv:2209.05884v1`)

- **Compiled statement**: For $q \in (0, 1]$, $\beta > 0$, and $0 < z < e^{\beta \min \sigma(H)} / q$, the second line of `\label{Qgp}` (`main.tex:655`) states
  $$Z_q \le \exp\!\left(\frac{\zeta z q}{1 - z q e^{-\beta \min \sigma(H)}}\right).$$
- **Note**: Substituting Proposition 2.1 (`\label{BFgp}`, $Z_1(\beta, w) \le \exp(\frac{\zeta w}{1 - w e^{-\beta \min \sigma(H)}})$) at $w = zq$ into $Z_q(z) = (Z_1(zq))^{1/q}$ cancels the $q$ factor in the numerator. Keeping $q$ in the numerator makes the bound fail for $q \in (0, 1)$, because $\ln Z_q \ge z \zeta$ by $-\ln(1 - u) \ge u$ whereas $z q / (1 - z q e^{-\beta \min \sigma(H)}) < z$ whenever $0 < z < \frac{1 - q}{q} e^{\beta \min \sigma(H)}$.
- **Formal disproof and adjusted formulation** (`Papers/arxiv_2209_05884/GrandPartition.lean`):
  - Disproved on $\ell^2(\mathbb{N}, \mathbb{C})$ with $H = \mathrm{diag}(n)$ at $(q, \beta, z) = (1/2, 1, 1/2)$ by `Papers.arxiv_2209_05884.thm4_1_paper_bound_false` and `Papers.arxiv_2209_05884.not_forall_thm4_1_paper_bound`.
  - Amended by `Papers.arxiv_2209_05884.grandPartition_le_bose`:
    $$Z_q(\beta, z) \le \exp\!\left(\frac{z \zeta(\beta)}{1 - z q e^{-\beta \min \sigma(H)}}\right).$$

### 2. Fugacity Derivative Relation `\eqref{pivu}` (`main.tex:741–752`, `arXiv:2209.05884v1`)

- **Compiled statement**: With $\Omega_q := -\beta^{-1} \ln Z_q$ (`main.tex:728`), lines `main.tex:742` and `main.tex:748` write
  $$N = -z \frac{\partial \Omega_q}{\partial z}.$$
- **Note**: Since $\ln Z_q = -\beta \Omega_q$, one has $z \frac{\partial \ln Z_q}{\partial z} = -\beta z \frac{\partial \Omega_q}{\partial z}$. Omitting the inverse-temperature factor $\beta = (k_B T)^{-1}$ yields $N / \beta$ instead of $N$, which disagrees with $N$ whenever $\beta \ne 1$ and $N > 0$ (including the classical case $q = 0$, where $-\Omega_0 = z \zeta(\beta)/\beta$ satisfies $PV = -\Omega_0 = N/\beta = N k_B T$).
- **Formal disproof and adjusted formulation** (`Papers/arxiv_2209_05884/GrandPartition.lean`):
  - Disproved generally for $\beta \ne 1$ by `Papers.arxiv_2209_05884.totalNum_ne_neg_z_deriv_landauPotential`, instantiated on $\ell^2(\mathbb{N}, \mathbb{C})$ with $H = \mathrm{diag}(n)$ at $\beta = 2, z = 1/2$ for both $q = 1/2$ and $q = 0$ in `Papers.arxiv_2209_05884.eq_pivu_paper_false` and `Papers.arxiv_2209_05884.not_forall_eq_pivu_paper`.
  - Amended by `Papers.arxiv_2209_05884.hasDerivAt_landauPotential_fugacity`, `Papers.arxiv_2209_05884.totalNum_eq_neg_beta_mul_z_deriv_landauPotential`, and `Papers.arxiv_2209_05884.boltzmann_ideal_gas_law`:
    $$N = -\beta z \frac{\partial \Omega_q}{\partial z} = z \frac{\partial \ln Z_q}{\partial z}.$$

### 3. Section 5 Thermal Wavelength (`main.tex:789`, `arXiv:2209.05884v1`)

- **Compiled statement**: Line `main.tex:789` defines the thermal wavelength as $\lambda = \sqrt{2\pi h^2 / (m k_B T)}$, and uses $\lambda^{-3}$ in `\eqref{PcontFERMI}` (`main.tex:786`), `\eqref{1/vcontFERMI}` (`main.tex:797`), `\eqref{PcontBOSE}` (`main.tex:816`), `\eqref{1/vcontBOSE}` (`main.tex:822`), and `\eqref{denscrit}` (`main.tex:839`).
- **Note**: In `\eqref{PcontFERMI}`–`\eqref{1/vcontBOSE}`, the momentum integral has prefactor $4\pi / h^3$, and substituting $t = \frac{p^2}{2 m k_B T}$ produces
  $$\frac{4\pi}{h^3} \left(\frac{2 m k_B T}{1}\right)^{3/2} \frac{\Gamma(3/2)}{2} = \left(\frac{2\pi m k_B T}{h^2}\right)^{3/2} = \lambda_{\mathrm{true}}^{-3}, \qquad \lambda_{\mathrm{true}} = \sqrt{\frac{h^2}{2\pi m k_B T}}.$$
  Because $\lambda_{\mathrm{paper}} = \sqrt{2\pi h^2 / (m k_B T)} = 2\pi \lambda_{\mathrm{true}}$, the paper's prefactor $\lambda_{\mathrm{paper}}^{-3}$ differs from the integral by a factor of $(2\pi)^3$ at every positive tuple $(h, m, k_B, T)$.
- **Formal disproof and adjusted formulation** (`Papers/arxiv_2209_05884/FreeQuonGas.lean`):
  - Disproved for `\eqref{PcontFERMI}` and `\eqref{1/vcontFERMI}` using `thermalWavelengthPaper` by `Papers.arxiv_2209_05884.eq_PcontFERMI_paper_wavelength_false`, `Papers.arxiv_2209_05884.not_forall_PcontFERMI_paper_wavelength`, `Papers.arxiv_2209_05884.eq_1_vcontFERMI_paper_wavelength_false`, and `Papers.arxiv_2209_05884.not_forall_1_vcontFERMI_paper_wavelength`.
  - All continuum equations (`fermiContinuumDensity_eq`, `fermiContinuumPressure_eq`, `boseContinuumDensity_eq`, `boseContinuumPressure_eq`, `tendsto_boseContinuumDensity_integral_critical`, and `criticalDensity`) are proved verbatim with `thermalWavelength h m kB T` ($= h / \sqrt{2\pi m k_B T}$).

### 4. Section 6 Boolean Occupation Strictness (`main.tex:880–882`, `arXiv:2209.05884v1`)

- **Compiled statement**: Following
  $$n(\varepsilon) = g(\varepsilon)\frac{z e^{-\beta \varepsilon}}{1 + z \mathrm{Tr}(e^{-\beta H})} \le N = \frac{z \mathrm{Tr}(e^{-\beta H})}{1 + z \mathrm{Tr}(e^{-\beta H})} < 1,$$
  `main.tex:882` remarks: *"where the 1st inequality is always sharp, but in the trivial case $\dim(\mathcal{H}) = 1$."*
- **Note**: Equality $n(\varepsilon) = N$ occurs whenever the spectrum $\sigma(H)$ consists of a single eigenvalue $\varepsilon$ with multiplicity $g(\varepsilon) = \dim(\mathcal{H})$, including higher-dimensional degenerate Hamiltonians such as $H = I$ on $\mathcal{H} = \mathbb{C}^2$ ($\dim(\mathcal{H}) = 2 > 1$, compact resolvent, trace class $e^{-\beta H}$).
- **Formal disproof and adjusted formulation** (`Papers/arxiv_2209_05884/BooleanFock.lean`):
  - Disproved for $\mathcal{H} = \mathbb{C}^2$, $H = I$ ($\dim = 2 > 1$) by `Papers.arxiv_2209_05884.boolean_strict_ineq_dim_gt_one_false` and `Papers.arxiv_2209_05884.not_forall_booleanOccNum_lt_booleanTotalNum_of_dim_ne_one`.
  - Exact necessary and sufficient condition proved by `Papers.arxiv_2209_05884.booleanOccNum_lt_booleanTotalNum_iff`:
    $$n(\varepsilon) < N \iff (\mathrm{realSpectrum}\ H).\mathrm{Nontrivial}.$$

## Source & Attribution

- **Title**: *On the Thermodynamics of the q-Particles*
- **Author(s)**: Fabio Ciolli, Francesco Fidaleo
- **Copyright**: Copyright © 2022 Fabio Ciolli, Francesco Fidaleo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05884 (`arXiv:2209.05884v1`); DOI: https://doi.org/10.3390/e24020159; Entropy 2022, 24(2), 159
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All modules declare `Papers.arxiv_2209_05884` and are exported together by [`../arxiv-2209.05884.lean`](Papers/arxiv_2209_05884/):

- [`Spectral.lean`](Papers/arxiv_2209_05884/Spectral.lean) — Real spectrum, spectral projections `spectralProj`, finite eigenvalue multiplicities `multiplicity`, countable compact-resolvent eigenbasis extraction, isolating spectral balls (`exists_isolating_ball_realSpectrum`), and single-eigenvalue perturbation `perturbEigenvalue`.
- [`Defs.lean`](Papers/arxiv_2209_05884/Defs.lean) — Bounded-below spectral theory, Gibbs semigroup `expNegBeta`, trace-class predicate `IsGibbsTraceClass`, partition function `partitionFunc`, quon logarithm/number operators (`logOneSubOp`, `quonNumOp`), grand partition functions (`grandPartitionBose`, `grandPartitionFermi`, `grandPartitionBoltzmann`, `grandPartition`), Landau potential `landauPotential`, occupation numbers `occNum`, and total particle number `totalNum`.
- [`FullFockOneMode.lean`](Papers/arxiv_2209_05884/FullFockOneMode.lean) — Diagonal self-adjoint operators (`diagPMap`, `natSeqOp`), Section 2 Proposition 2.1 bounds, $C^\infty$ smoothness in $\beta$, $\varepsilon$, and $z$, the completed full Fock space `FullFockHilbert` and second-quantized Hamiltonian `fullGrandCanonicalHam` (`\eqref{gfip0}`–`\eqref{gfipp}`), low-density limits $z \to 0^+$, and the Section 3 one-mode model (`oneModeHamiltonian`, `\eqref{occq}`–`\eqref{occq1}`).
- [`GrandPartition.lean`](Papers/arxiv_2209_05884/GrandPartition.lean) — Section 4 multi-mode quon grand partition bounds (Theorem 4.1 / `\label{Qgp}`, repaired and counterexampled), eigenvalue derivative (Proposition 4.2 / `\label{PropN}`), uniform convergence $Z_q(\beta, z) \to Z_0(\beta, z)$ as $q \to 0$ (Proposition 4.3), Landau potential, and fugacity derivative relation `\eqref{pivu}` (repaired and counterexampled).
- [`Smoothness.lean`](Papers/arxiv_2209_05884/Smoothness.lean) — Joint $(\beta, \mu)$, one-variable ($\beta$, $\mu$), and higher-order ($C^\infty$) single-eigenvalue perturbation smoothness of $Z_{-1}, Z_1, Z_0, Z_q$ (`main.tex:526–528`).
- [`FreeQuonGas.lean`](Papers/arxiv_2209_05884/FreeQuonGas.lean) — Section 5 free 3D Schrödinger operator $H = -\Delta/(2m)$ on $L^2(\mathbb{R}^3)$ with purely absolutely continuous spectrum $[0, \infty)$, Fermi–Dirac and Bose–Einstein functions (`fermiDiracFunc`, `boseEinsteinFunc`), thermal wavelength `thermalWavelength`, continuum pressure/density equations (`\eqref{PcontFERMI}`, `\eqref{1/vcontFERMI}`, `\eqref{PcontBOSE}`, `\eqref{1/vcontBOSE}`), equations of state (`\eqref{eosFERMI}` and zero-condensate Bose), small-fugacity classical recovery, and Bose–Einstein critical density (`\eqref{denscrit}`).
- [`BooleanFock.lean`](Papers/arxiv_2209_05884/BooleanFock.lean) — Section 6 Boolean Fock space `InnerProductSpace.BooleanFock`, Boolean commutation relations (`boolean_ccr`, `\eqref{boole}`), bounded Boolean Gibbs operator `booleanExpNegBetaK` and canonical trace `Z_boole = 1 + z ζ`, occupation bounds and exact strictness criterion (`booleanOccNum_lt_booleanTotalNum_iff`), counterexample on $\mathbb{C}^2$ (`dim = 2 > 1`), and infinite-dimensional (`ℓ²(ℕ, ℂ)` with `natSeqOp Nat.cast`), two-level, and one-mode non-vacuity witnesses.
