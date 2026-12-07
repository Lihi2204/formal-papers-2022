# Formalization of `arXiv:2206.01033v3`: Quasi-Exactly Solvable Extensions of the Kepler–Coulomb Potential on the Sphere

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical discrepancies found while formalizing C. Quesne, *Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*, Annals of Physics **451** (2023), 169265 (`arXiv:2206.01033v3`, `QES-KC-3.tex`). All counterexamples and amended statements below compile in Lean 4 under standard Lean axioms.

### 1. Missing $1/r$ Factor in Radial Quantized Hamiltonian (Section 2, Eq. `(2.4)`)

- **Source location**: `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 2, line 114 (second display line of Eq. `(2.4)`).
- **Note**: The radial first-derivative term is printed as $(d - 1 + d\lambda r^2)\frac{\partial}{\partial r}$, omitting the factor $1/r$ (which is correctly included in the radial Schrödinger equation Eq. `(2.5)` on line 126).
- **Lean 4 counterexample & repair** (`Papers/arxiv_2206_01033/QuantizedCurvedHamiltonian.lean`):
  - `quantizedCurvedHamiltonian_ne_unrepaired_radialAngular` exhibits $d = 3$, $\lambda = -1$, $V = \mathrm{curvedKCPotential}(-1)(1)$, the $C^2$ radial function $u(y) = \sum_i y_i^2$, and $x = (1/2, 0, 0)$ ($r = 1/2 \in (0, 1)$), where the literal printed expression strictly disagrees with `quantizedCurvedHamiltonian (-1) V u x`.
  - `quantizedCurvedHamiltonian_eq_radialAngular` proves the exact identity with $((d - 1 + d\lambda r^2)/r) \frac{\partial u}{\partial r}$.

### 2. Argument Typo in `m = 2` Ground-State Wavefunction (Section 3.2, Eq. `(3.34)`)

- **Source location**: `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 3.2, line 601 (Eq. `(3.34)`).
- **Note**: The printed exponential factor contains $\arcsin(\sqrt{\kappa r})$ instead of $\arcsin(\sqrt{\kappa}\, r)$. Because $\int f(r)^{-1}\,dr = \kappa^{-1/2}\arcsin(\sqrt{\kappa}\,r)$, the literal formula fails $\hat{A}^- \psi_0 = 0$ whenever $\kappa \neq 1$ and $\eta \neq 0$.
- **Lean 4 counterexample & repair** (`Papers/arxiv_2206_01033/ConditionalShapeInvarianceTwo.lean`):
  - `dsusyOpNeg_extTwoCDSIGroundState_literal_ne_zero` proves that at $\kappa = 4$, $L = 1$, $Q = 24$, $B_3 = 0$, $B_4 = 1$ ($\xi = -2, \eta = 4, \zeta = 4, \sigma = 2$) and $r = 1/8 \in (0, 1/\sqrt{4})$, the literal $\arcsin(\sqrt{\kappa r})$ expression is not annihilated by `dsusyOpNeg`.
  - `extTwoCDSIGroundState` uses $\arcsin(\sqrt{\kappa}\, r)$, and `dsusyOpNeg_extTwoCDSIGroundState` proves $\hat{A}^- \psi_0 = 0$ on $(0, 1/\sqrt{\kappa})$.

### 3. Exponent Placement Typo in Constant-Term Identity (Section 4.2, Eq. `(4.27)`)

- **Source location**: `QES-KC-3.tex` (`arXiv:2206.01033v3`), Section 4.2, line 949 (Eq. `(4.27)`).
- **Note**: In the evaluation of the constant term of $W^2 - f W'$, the third term is printed as $-[(2L+3)a_1 - m^2]\kappa$ instead of $-[(2L+3)a_1 - m]^2 \kappa$. With the literal $-m^2$ inside the bracket, the expression fails to simplify to $-E_0$ in Eq. `(4.28)`.
- **Lean 4 counterexample & repair** (`Papers/arxiv_2206_01033/GeneratingFunctionEigenstates.lean`):
  - `kcGenEnergy₀_line949_literal_ne` verifies at $m = 2$, $\kappa = 1$, $L = 1$, $\mathcal{Q} = 1$ with the valid coefficient solution `a = kcGenCoeffTwo 1 1` that the literal expression does not equal `kcGenEnergy₀ 1 1 1 2 (a 0)`.
  - `kcGenEnergy₀_eq_constantTerm` proves the exact algebraic identity with $((2L + 3) a_1 - m)^2 \kappa$.

### 4. Omitted $\arcsin(\sqrt{\kappa}\, r)$ Factor in `m = 3` Wavefunctions (Appendix A, Eq. `(A.5)`)

- **Source location**: `QES-KC-3.tex` (`arXiv:2206.01033v3`), Appendix A, lines 1100 and 1104 (Eq. `(A.5)`).
- **Note**: Both printed wavefunctions $\psi_0(r)$ and $\psi_1(r)$ for $m = 3$ omit the factor $\arcsin(\sqrt{\kappa}\, r)$ inside the first exponential factor, leaving a constant factor instead of the antiderivative of the constant term in $W(r)/f(r)$ and $W'(r)/f(r)$.
- **Lean 4 counterexamples & repair** (`Papers/arxiv_2206_01033/ConditionalShapeInvarianceThree.lean`):
  - `deformedSchrodingerOp_extThreeGroundState_literal_ne` and `deformedSchrodingerOp_extThreeExcitedState_literal_ne` prove at $\kappa = 1$, $L = 1$, $\mathcal{Q} = 1$ ($Q = 12$) and $r = 1/2 \in (0, 1)$ that both literal printed formulas fail the deformed Schrödinger eigenvalue equation.
  - `extThreeGroundState` and `extThreeExcitedState` restore $\arcsin(\sqrt{\kappa}\, r)$, and `deformedSchrodingerOp_extThreeGroundState` / `deformedSchrodingerOp_extThreeExcitedState` prove the exact eigenvalue equations on $(0, 1/\sqrt{\kappa})$.

### 5. Trailing $\kappa^2$ Coefficients in `m = 5` Eigenvalues (Appendix B, Eq. `(B.6)`)

- **Source location**: `QES-KC-3.tex` (`arXiv:2206.01033v3`), Appendix B, lines 1200–1207 (Eq. `(B.6)`).
- **Note**: For $m = 5$, substituting $a_0 = (\mathcal{Q}^2 + 4\kappa)(\mathcal{Q}^2 + 16\kappa)/(\mathcal{Q}^4 + 40\kappa\mathcal{Q}^2 + 264\kappa^2)$ from `(B.2)` into $E_0$ and $E_1$ from Section 4.2 yields trailing $\kappa^2$ numerator terms $4\kappa^2(16L - 9)$ and $4\kappa^2(16L + 57)$, whereas `(B.6)` prints $32\kappa^2(2L - 1)$ and $32\kappa^2(2L + 7)$ (replacing $-36\kappa^2 \mapsto -32\kappa^2$ and $+228\kappa^2 \mapsto +224\kappa^2$).
- **Lean 4 counterexamples & repair** (`Papers/arxiv_2206_01033/GeneratingSystemSolution.lean`):
  - `extFiveEnergy₀_literal_ne` and `extFiveEnergy₁_literal_ne` verify at $\kappa = 1$, $L = 1$, $\mathcal{Q} = 1$ that both literal printed `(B.6)` expressions strictly disagree with `kcGenEnergy₀` and `kcGenEnergy₁` (by $4152/18605$ and $-21008/18605$, respectively).
  - `extFiveEnergy₀` and `extFiveEnergy₁` implement the exact expressions with $4\kappa^2(16L - 9)$ and $4\kappa^2(16L + 57)$, proved equal to `kcGenEnergy₀` and `kcGenEnergy₁` in `extFiveEnergy₀_eq_kcGenEnergy₀` and `extFiveEnergy₁_eq_kcGenEnergy₁`.

### 6. Denominator Coefficient Typo in `m = 6` Eigenvalues (Appendix B, Eq. `(B.7)`)

- **Source location**: `QES-KC-3.tex` (`arXiv:2206.01033v3`), Appendix B, lines 1213–1221 (Eq. `(B.7)`).
- **Note**: In the $m = 6$ eigenvalues $E_0$ and $E_1$, the denominators print the middle coefficient $912\kappa^2\mathcal{Q}^2$ instead of $919\kappa^2\mathcal{Q}^2$ (from `(B.3)`).
- **Lean 4 counterexamples & repair** (`Papers/arxiv_2206_01033/GeneratingSystemSolution.lean`):
  - `extSixEnergy₀_literal_ne` and `extSixEnergy₁_literal_ne` prove at $\kappa = 1$, $L = 1$, $\mathcal{Q} = 1$ that both literal `(B.7)` expressions with $912$ disagree with `kcGenEnergy₀` and `kcGenEnergy₁`.
  - `extSixEnergy₀` and `extSixEnergy₁` use $919\kappa^2\mathcal{Q}^2$ and match `kcGenEnergy₀` and `kcGenEnergy₁` (`extSixEnergy₀_eq_kcGenEnergy₀`, `extSixEnergy₁_eq_kcGenEnergy₁`).

## Source & Attribution

- **Title**: *Quasi-exactly solvable extensions of the Kepler-Coulomb potential on the sphere*
- **Author(s)**: C. Quesne
- **Copyright**: Copyright © 2022 C. Quesne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01033 (`arXiv:2206.01033`, staged version `arXiv:2206.01033v3`); DOI: https://doi.org/10.1016/j.aop.2023.169265; Ann. Phys., NY 451 (2023) 169265
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical constructions, calculations, and theorems of C. Quesne, *Quasi-exactly solvable extensions of the Kepler–Coulomb potential on the sphere*, Annals of Physics **451** (2023), 169265 (`arXiv:2206.01033v3`, `QES-KC-3.tex`), together with the supporting Romanovski (pseudo-Jacobi) orthogonal polynomial API in `PaperLib/Analysis/OrthogonalPolynomials/Romanovski.lean`.

- **Open Section 4.2 Conjecture**: The general-$m$ rational-ansatz conjecture for $m = 2\mu + 1$ and $m = 2\mu$ in Section 4.2 is defined as the named predicate `kcGeneratingSystemConjecture` (`∀ m ≥ 2, IsKCGeneratingConjectureAt m`) in `GeneratingSystemSolution.lean` (not assumed as an axiom) and proved unconditionally for all cases $m = 2, 3, 4, 5, 6, 7$ (`isKCGeneratingConjectureAt_two` through `isKCGeneratingConjectureAt_seven`). Cases $m \ge 8$ remain open in the paper.
- **Numerical Figures 1–2**: The illustrative plots at $\kappa = L = Q = 1$ in Figures 1–2 (`Quesne-Fig1.eps`, `Quesne-Fig2.eps`) are verified mathematically via the positivity, interior-node uniqueness, and exact benchmark eigenvalue theorems in `ConditionalShapeInvarianceOne.lean` (`extOneGroundState_pos`, `extOneExcitedNode_mem_Ioo_and_eq_zero_iff`, and `extOneEnergy_benchmark_one_one_one`: $E_0 = 255/16$, $E_1 = 1295/36$).

## Module Map

### Supporting Orthogonal Polynomial Foundation (`PaperLib/`)

- `PaperLib/Analysis/OrthogonalPolynomials/Romanovski.lean`: Paper-independent Romanovski (pseudo-Jacobi) polynomials `Polynomial.romanovskiPoly α β n`, complex Jacobi pullback bridge, exact degree/symmetry/ODE characterization, skewed Cauchy–Pearson weight `Polynomial.romanovskiWeight α β x`, finite-moment integrability criteria, and finite orthogonality.

### Paper Formalization (`Papers/arxiv_2206_01033/`, `namespace Papers.arxiv_2206_01033`)

- `Papers/arxiv_2206_01033.lean`: Root export umbrella importing all 10 paper modules.
- `DeformedSupersymmetry.lean`: Metric factor `sphereFactor`, pure and extended spherical Kepler–Coulomb potentials, deformed and Mustafa–Mazharimousavi PDM kinetic operators (`pdmKineticOp_eq_deformedKineticOp`), DSUSY intertwining (`dsusyOpNeg_dsusyHamiltonian₁`, `dsusyOpPos_dsusyHamiltonian₂`), pure KC shape invariance, generating-function master theorem (`generatingFunction_eigenstates`), and `L²(0, 1/√κ)` normalizability criteria.
- `KeplerCoulombSpectrum.lean`: Section 2 classical curved Lagrangian/Hamiltonian Legendre transform `(2.1)`–`(2.3)`, radial operator `kcRadialSphereOp` `(2.5)` with Sturm–Liouville / Lagrange–Green symmetry and gauge equivalence `(2.6)`–`(2.7)`, and complete pure KC bound-state spectrum, Romanovski/Jacobi eigenfunctions `(2.9)`–`(2.11)`, and `L²(0, 1/√κ)` normalizability.
- `QuantizedCurvedHamiltonian.lean`: Section 2 coordinate quantization `(2.4)`, angular momentum Casimir–Laplacian decomposition, repaired radial–angular decomposition (`quantizedCurvedHamiltonian_eq_radialAngular`), hyperspherical separation (`quantizedCurvedHamiltonian_mul_angularEigenfunction`), and counterexample to the omitted `1/r` factor.
- `ConditionalShapeInvarianceOne.lean`: Section 3.1 ($m = 1$) Riccati resolution, CDSI constraints and partner translation, compatibility, QES two-level superpotentials, eigenvalues, wavefunctions, `L²(0, 1/√κ)` normalizability, excited-state node uniqueness, and Figures 1–2 benchmark values.
- `ConditionalShapeInvarianceTwo.lean`: Shared five-term DSUSY calculus, Section 3.2 ($m = 2$) CDSI derivation and QES bound-state pair (`(3.28)`–`(3.46)`), Section 4.1 bridge for $m = 2$, and counterexample to the literal `(3.34)` $\arcsin(\sqrt{\kappa r})$ typo.
- `ConditionalShapeInvarianceThree.lean`: Appendix A ($m = 3$) QES superpotentials, eigenvalues, repaired wavefunctions (`(A.1)`–`(A.5)`), Section 4.1 bridge for $m = 3$, and counterexamples to the omitted $\arcsin(\sqrt{\kappa}\, r)$ factor in `(A.5)`.
- `GeneratingFunctionHierarchy.lean`: Section 4.1–4.2 general-$m$ generating ansatz `(kcGenWPos, kcGenWNeg, kcGenEnergyGap)`, linear independence of the rational `sphereFactor` basis, equivalence between the generating ODE and the `(m + 1) × (m + 1)` algebraic system (`kcGenWPos_ode_iff_isKCGeneratingCoeffSystem`), low-$m$ solutions ($m = 1, 2, 3$), and general eigenvalues `kcGenEnergy₀`, `kcGenEnergy₁`.
- `GeneratingFunctionEigenstates.lean`: Section 4.1–4.2 $m = 1$ bridge, general-$m$ superpotentials `(4.25)`, constant-term energy derivation `(4.27)`–`(4.29)` (with Eq. `(4.27)` typo counterexample), and exact general-$m$ Riccati potential verification `dsusyPartnerPot₁_kcGenSuperpotential₁_eq`.
- `GeneratingFunctionWavefunctions.lean`: Section 4.2 general-$m$ two-level eigenstates `(4.30)`–`(4.31)` with double-factorial phase integrals, $m = 1$ specialization bridges, DSUSY intertwining, deformed Schrödinger eigenvalue proofs, and `L²(0, 1/√κ)` normalizability when `0 < a m` and `-3 / 2 < L`.
- `GeneratingSystemSolution.lean`: Appendix B explicit rational solutions `(B.1)`–`(B.4)` and repaired eigenvalues `(B.5)`–`(B.8)` for $m = 4, 5, 6, 7$ (with counterexamples for the printed `(B.6)` and `(B.7)` typos), together with `kcGeneratingSystemConjecture` and proofs for $m = 2, 3, 4, 5, 6, 7$.
