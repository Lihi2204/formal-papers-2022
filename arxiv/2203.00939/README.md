# Formalization of `arXiv:2203.00939v1`

Lean 4 formalization of Rahul Ghosh, *"Non-hermitian Dirac Hamiltonian in the presence of local
Fermi velocity"* (`arXiv:2203.00939v1`).

**Important scope note (refuted normalizability claim):** All sound definitions, derivations,
symmetries, Nikiforov--Uvarov reductions, repaired closed-form Dirac eigenspinors, and errata
counterexamples in Sections 1--4 and Appendix A are proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). However, Section 4.1's claim that the resulting
Dirac spinor $\Psi(x)$ is $L^2(\mathbb{R})$-normalizable (`main.tex:293`) is **formally refuted**
under all standing hypotheses (see [Refuted Key Results](#refuted-key-results) and
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Non-hermitian Dirac Hamiltonian in the presence of local Fermi velocity*
- **Author(s)**: Rahul Ghosh
- **Copyright**: Copyright © 2022 Rahul Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00939 (`arXiv:2203.00939v1`); DOI: https://doi.org/10.1142/S0217751X22502220; arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- Section 4.1 normalizability claim (main.tex:293) (`arXiv:2203.00939v1`, unnumbered assertion at the end of Section 4.1): refuted by `Papers.arxiv_2203_00939.ptModel_spinorRepaired_not_memLp`,
  `Papers.arxiv_2203_00939.ptModel_psi2Repaired_not_memLp`, and
  `Papers.arxiv_2203_00939.ptModel_spinorLiteral_not_memLp` (standing-hypothesis
  non-vacuity witness: `Papers.arxiv_2203_00939.ptModel_standing_nonvacuity`; see
  [Formalization Notes](#formalization-notes)): for every $n \in \mathbb{N}$ and all nonzero $a, \gamma, B_n$ (even
  under $b = a\gamma > 0$, $\omega \neq 0$, and $\omega^2 \le (n+1)^2\gamma^2$),
  $|\psi_{2n}(x)| \sim C |x|^{n/2 + \omega^2 / (2(n+1)\gamma^2)}$ as $|x| \to \infty$, so both
  repaired and literal Dirac spinors fail to lie in $L^2(\mathbb{R})$.

Downstream results not formalized (depend on refuted Section 4.1 normalizability claim): None
(Section 4.2 and Appendix A are independent of Section 4.1 normalizability, and every other
equation and eigenspinor identity of Section 4.1 is formalized).

## Module Map

- [Papers/arxiv_2203_00939.lean](Papers/arxiv_2203_00939/): top-level module export.
- [Papers/arxiv_2203_00939/DiracEquation.lean](Papers/arxiv_2203_00939/DiracEquation.lean): Section 1 $\mathcal{PT}_0 / \mathcal{PT}_3$
  symmetries and exact commutator characterizations, Section 2 LFV/PDM Dirac Hamiltonian
  (built on `TauCeti.pauli`) and formal Hermiticity on compactly supported $C^1$ spinors,
  Section 3 forward/converse decoupling in $x$ and $z = -ix$, and the Appendix A Eq. (A.6) erratum.
- [Papers/arxiv_2203_00939/PTSymmetricModel.lean](Papers/arxiv_2203_00939/PTSymmetricModel.lean): Section 4.1 ($\mathcal{PT}$-symmetric linear
  LFV with linear vector potential), including repairs for Eq. (4.3), omitted $b = a\gamma$ and
  branch conditions, Eqs. (4.13)--(4.18), exact Dirac verification, the Section 4.1
  $L^2(\mathbb{R})$ disproofs, and `ptModel_standing_nonvacuity`.
- [Papers/arxiv_2203_00939/NonPTSymmetricModel.lean](Papers/arxiv_2203_00939/NonPTSymmetricModel.lean): Section 4.2 (non-$\mathcal{PT}_3$-symmetric
  linear LFV with linear effective scalar potential), including omitted $\beta = \alpha\gamma$
  (Eq. (4.24)), real spectrum $E_n = (n + 1/2)\gamma - \alpha$, Rodrigues/Laguerre eigenspinor
  verification, the Eq. (4.37) refutation/repair, and `nonPtModel_nonvacuity`.
- Supporting reusable theory:
  `PaperLib.Analysis.OrthogonalPolynomials.NikiforovUvarov` (polynomial and analytic
  Nikiforov--Uvarov gauge identities, general analytic Rodrigues theorem, and complex slit-plane
  Laguerre Rodrigues formulas).
- [Formalization Notes](#formalization-notes): detailed mathematical notes on the refuted normalizability claim and repaired formula discrepancies.

## Verification Scope and Source Notes

- **Axioms**: Every theorem in `Papers.arxiv_2203_00939` and
  `PaperLib.Analysis.OrthogonalPolynomials.NikiforovUvarov` relies exclusively on standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Repaired discrepancies**: In addition to the refuted normalizability claim at `main.tex:293`,
  seven local discrepancies in Eqs. (4.3), (4.11)--(4.14), (4.18), (4.24), (4.37), and (A.6) are
  documented with counterexamples and repairs in [Formalization Notes](#formalization-notes).
- **Prose sections**: Section 5 (`Summary`), Section 6 (`Acknowledgment`), and Section `Data
  availability statement` summarize Sections 1--4 and contain no additional mathematical claims.

## Formalization Notes

This document records mathematical discrepancies identified while formalizing Rahul Ghosh,
*Non-hermitian Dirac Hamiltonian in the presence of local Fermi velocity*,
`main.tex` (`arXiv:2203.00939v1`, DOI
`10.1142/S0217751X22502220`), all verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### Summary of Refuted Key Result

### Section 4.1 spinor normalizability claim (`main.tex:293`, `arXiv:2203.00939v1`)

At `main.tex:293`, after writing the explicit solutions $\psi_{1n}(x)$ (Eq. (4.17)) and
$\psi_{2n}(x)$ (Eq. (4.18)), Section 4.1 states that *"with the above forms for $\psi_{1n}(x)$ and
$\psi_{2n}(x)$ it can be shown that the Dirac spinor $\Psi(x)$ is normalizable."*

This claim does not hold for any $n \in \mathbb{N}$ when $a \neq 0$, $\gamma \neq 0$, and the
normalization coefficient $B_n \neq 0$ (including when all Section 4.1 coupling and branch
conditions $b = a\gamma > 0$, $\omega \neq 0$, and $\omega^2 \le (n+1)^2\gamma^2$ are satisfied).
Because the repaired exponent in Eq. (4.18) satisfies
\[
  \frac{2\delta_0 + \gamma}{2\gamma}
  = -\frac{n}{2} + \frac{\omega^2}{2(n+1)\gamma^2}
  \ge -\frac{n}{2}
\]
and the degree-$n$ Laguerre bracket in $\psi_{2n}(x)$ grows like $c_n |x|^n$ ($c_n \neq 0$) as
$|x| \to \infty$, we have
\[
  |\psi_{2n}(x)| \sim C\, |x|^{\frac{n}{2} + \frac{\omega^2}{2(n+1)\gamma^2}} \quad (|x| \to \infty),
\]
which does not decay to zero (for $n = 0, \omega = 0$ it approaches a nonzero constant, and
otherwise diverges polynomially). Hence neither the repaired lower component
`ptModelPsi2Repaired` nor the repaired or literal Dirac spinors lie in $L^2(\mathbb{R})$:

- Disproofs: `Papers.arxiv_2203_00939.ptModel_psi2Repaired_not_memLp`,
  `Papers.arxiv_2203_00939.ptModel_spinorRepaired_not_memLp`,
  `Papers.arxiv_2203_00939.ptModel_spinorLiteral_not_memLp`.
- Standing-hypothesis non-vacuity witness ($n = a = \gamma = b = \omega = B_1 = 1$, satisfying
  $b = a\gamma > 0$, $\omega^2 \le (n+1)^2\gamma^2$, $k_+ = (2n+1)b$, $\tau' < 0$,
  $H_D \Psi_1 = E_1 \Psi_1$, and $[H_D, \mathcal{PT}_0] = 0$ while both repaired and literal
  spinors fail $L^2(\mathbb{R})$): `Papers.arxiv_2203_00939.ptModel_standing_nonvacuity`.
- Downstream results omitted: None. Section 4.2 and Appendix A are independent of Section 4.1's
  normalizability assertion, and every remaining equation and eigenspinor identity in Section 4.1
  is formalized.

### Repaired Formula Discrepancies

1. **Section 4.1 (`main.tex:196`, Eq. (4.3)): $\mathcal{PT}_3$ vs. $\mathcal{PT}_0$ condition.**
   Eq. (4.3) prints $W^*(x) = -W(-x)$ as the $\mathcal{PT}$ constraint on the pseudoscalar
   potential alongside $W(z) = \omega \in \mathbb{R}$ (Eq. (4.1)) and $R = 0$.
   - *Counterexample*: For $\mathcal{PT}_3 \Psi(x) = \sigma_3 \overline{\Psi(-x)}$, commutation
     $[H_D, \mathcal{PT}_3] = 0$ is equivalent to $V^*(-x) = V(x)$, $R^*(-x) = R(x)$, and
     $W^*(-x) = -W(x)$ (`Papers.arxiv_2203_00939.diracHamiltonian_pt3_comm_iff`), which fails
     whenever $\omega \neq 0$ (`Papers.arxiv_2203_00939.ptModel_not_pt3_symmetric`).
   - *Repair*: Under the scalar parity-time operator $\mathcal{PT}_0 \Psi(x) = \overline{\Psi(-x)}$,
     $[H_D, \mathcal{PT}_0] = 0$ requires $V^*(-x) = V(x)$, $W^*(-x) = W(x)$, and
     $R^*(-x) = -R(x)$ (`Papers.arxiv_2203_00939.diracHamiltonian_pt0_comm_iff`), which holds
     for all real $(\omega, a, b, \gamma)$ (`Papers.arxiv_2203_00939.ptModel_pt0_symmetric`).

2. **Section 4.1 (`main.tex:188--259`, Eqs. (4.1)--(4.12)): omitted coupling $b = a\gamma$ and branch condition.**
   The compiled text of Section 4.1 introduces independent real parameters $a, b, \gamma, \omega$
   without specifying $b = a\gamma$ in Eqs. (4.1)--(4.11).
   - *Counterexamples*: For general $b, \gamma \neq 0$, the Nikiforov--Uvarov eigenvalue is
     `ptModelEigenvalueGeneral` $E_n^{\mathrm{gen}} = a - b/\gamma + (n+1)\gamma/2 + \omega^2/(2(n+1)\gamma)$
     (`Papers.arxiv_2203_00939.ptModel_eigenvalue_general_iff`), so printed Eq. (4.11)
     (`main.tex:253`) fails whenever $b \neq a\gamma$
     (`Papers.arxiv_2203_00939.ptModel_eigenvalue_literal_ne`). Likewise, $\sigma\theta' = \pi\theta$
     in Eq. (4.12) (`main.tex:259`) holds if and only if $b = a\gamma$
     (`Papers.arxiv_2203_00939.ptModel_theta_logDeriv_iff`), and choosing the $k_+$ root in
     Eq. (4.10) (`main.tex:246--248`) requires $\omega^2 \le (n+1)^2\gamma^2$ alongside $b > 0$
     (`Papers.arxiv_2203_00939.ptModel_kPlus_eq_iff`).
   - *Repair*: Imposing $b = a\gamma$ (and $\omega^2 \le (n+1)^2\gamma^2$ for $k_+$) makes
     Eqs. (4.10)--(4.12) hold cleanly.

3. **Section 4.1 (`main.tex:263, 271`, Eqs. (4.13)--(4.14)): missing factor $\gamma$ in Rodrigues exponent.**
   Eqs. (4.13) and (4.14) print the integrand factor $(1 + \gamma z)^{(2\delta_0 + n)/\gamma}$
   instead of $(1 + \gamma z)^{(2\delta_0 + n\gamma)/\gamma}$.
   - *Counterexample*: For $n = 1$, $z = 0$, $\gamma \notin \{0, 1\}$, and $B_1 \neq 0$, literal
     Eqs. (4.13)--(4.14) (`ptModelY1Literal`, `ptModelXi1Literal`) disagree with the true solutions
     (`Papers.arxiv_2203_00939.ptModel_y1_literal_ne_repaired`).
   - *Repair*: Using exponent $(2\delta_0 + n\gamma)/\gamma$ (`ptModelY1Repaired`,
     `ptModelXi1Repaired`) yields the generalized Laguerre expression Eq. (4.15)
     (`Papers.arxiv_2203_00939.ptModel_xi1_repaired_eq_genLaguerre`) and solves the complex ODE
     Eq. (4.5) (`Papers.arxiv_2203_00939.ptModel_xi1Repaired_solves_ode_z`).

4. **Section 4.1 (`main.tex:288--291`, Eq. (4.18)): printed lower spinor component $\psi_{2n}(x)$.**
   Printed Eq. (4.18) includes a second factor $n!$, prints $(1+n)^2\gamma^2 + \omega^2$ instead of
   $2\omega^2$ in the rational numerator, and omits the $n = 0$ truncation guard on $L_{n-1}$.
   - *Counterexample*: At $n = 2$ for any nonzero $a, \gamma, \omega, B_2$ with $b = a\gamma$,
     `ptModelPsi2Literal` differs from the reconstructed lower component and
     `ptModelSpinorLiteral` fails $H_D \Psi = E_2 \Psi$
     (`Papers.arxiv_2203_00939.ptModel_psi2_literal_ne_repaired`,
     `Papers.arxiv_2203_00939.ptModel_spinorLiteral_not_solves_dirac`).
   - *Repair*: Removing the extra $n!$, replacing $(1+n)^2\gamma^2 + \omega^2$ with $2\omega^2$, and
     guarding $n = 0$ (`Papers.arxiv_2203_00939.ptModelPsi2Repaired`) gives an exact solution
     to $H_D \Psi_n = E_n \Psi_n$ everywhere on $\mathbb{R}$
     (`Papers.arxiv_2203_00939.ptModel_spinorRepaired_solves_dirac`).

5. **Section 4.2 (`main.tex:327`, Eq. (4.24)): omitted coupling $\beta = \alpha\gamma$.**
   The compiled text of Section 4.2 asserts $f(z) = \gamma = 2V(z)$ without specifying
   $\beta = \alpha\gamma$ in the model setup (`main.tex:298--308`).
   - *Counterexample*: Whenever $\alpha \neq 0$ and $\beta \neq \alpha\gamma$, both
     $V(0) \neq \gamma/2$ and $f(0) \neq \gamma$ (`Papers.arxiv_2203_00939.nonPtModel_f_ne_gamma_of_ne`),
     and $V \equiv \gamma/2$ everywhere on $\mathbb{R}$ if and only if $\beta = \alpha\gamma$
     (`Papers.arxiv_2203_00939.nonPtModel_f_eq_gamma_iff`). Note also that $\tau'(z) = -2\beta < 0$
     in Eq. (4.29) (`main.tex:354`) holds iff $\beta > 0$
     (`Papers.arxiv_2203_00939.nonPtModel_tau_deriv_neg_iff`).
   - *Repair*: Imposing $\beta = \alpha\gamma$ validates Eqs. (4.24)--(4.36).

6. **Section 4.2 (`main.tex:391--395`, Eq. (4.37)): printed lower spinor component $\psi_{2n}(x)$.**
   Printed Eq. (4.37) includes an extraneous factor $n!$, prints the power-law exponent as
   $(\delta_1 - \gamma)/(2\gamma)$ instead of $(2\delta_1 - \gamma)/(2\gamma)$, and omits the
   $n = 0$ guard on $L_{n-1}$.
   - *Counterexample*: Whenever $\alpha, \gamma, A_n \neq 0$, $\beta = \alpha\gamma$, and
     $n \ge 2 \vee \delta_1 \neq 0$, `nonPtPsi2Literal` differs from the reconstructed lower
     component (`Papers.arxiv_2203_00939.nonPtModel_psi2_literal_ne_repaired_zero`,
     `Papers.arxiv_2203_00939.nonPtModel_psi2_literal_ne_repaired`) and `nonPtSpinorLiteral`
     fails $H_D \Psi_n = E_n \Psi_n$
     (`Papers.arxiv_2203_00939.nonPtModel_spinorLiteral_not_solves_dirac`).
   - *Repair*: Removing the extra $n!$, fixing the exponent to $(2\delta_1 - \gamma)/(2\gamma)$, and
     guarding $n = 0$ (`Papers.arxiv_2203_00939.nonPtPsi2Repaired`) yields an exact Dirac
     eigenspinor solving $H_D \Psi_n = E_n \Psi_n$ everywhere on $\mathbb{R}$
     (`Papers.arxiv_2203_00939.nonPtModel_spinorRepaired_solves_dirac`).

7. **Appendix A (`main.tex:440`, Eq. (A.6)): $\tau(z)$ printed instead of $\tilde{\tau}(z)$.**
   Eq. (A.6) prints $\bar{\sigma}(z) = \tilde{\sigma}(z) + \pi^2(z) + \pi(z)(\tau(z) - \sigma'(z)) + \pi'(z)\sigma(z)$
   using $\tau = \tilde{\tau} + 2\pi$ rather than $\tilde{\tau}(z)$ (whereas Eq. (A.9) at
   `main.tex:455` uses $\tilde{\tau}(z)$).
   - *Counterexample*: Literal Eq. (A.6) (`appendixASigmaBarLiteral`) exceeds the true
     Nikiforov--Uvarov polynomial `Polynomial.nikiforovUvarovSigmaBar` by $2\pi^2$
     (`Papers.arxiv_2203_00939.appendixA_sigmaBar_literal_sub`) and disagrees whenever $\pi \neq 0$
     over any field of characteristic zero (`Papers.arxiv_2203_00939.appendixA_sigmaBar_literal_ne`).
   - *Repair*: Using $\tilde{\tau}(z)$ in `Polynomial.nikiforovUvarovSigmaBar` restores the exact
     polynomial and analytic gauge reductions (`Polynomial.nikiforovUvarov_polynomial_gauge`,
     `NikiforovUvarov.hasDerivAt_gauge`).
