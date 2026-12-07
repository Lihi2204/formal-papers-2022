# Tailgating quantum circuits for high-order energy derivatives

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, equations, lemmas, corollaries, and main
theorem of *Tailgating quantum circuits for high-order energy derivatives* (`arXiv:2207.11274`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Tailgating quantum circuits for high-order energy derivatives*
- **Author(s)**: Jack Ceroni, Alain Delgado, Soran Jahangiri, Juan Miguel Arrazola
- **Copyright**: Copyright © 2022 Jack Ceroni, Alain Delgado, Soran Jahangiri, Juan Miguel Arrazola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11274 (`arXiv:2207.11274v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the complete analytical core of `arXiv:2207.11274` over general complex
Hilbert spaces (`[NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]`) and real
normed parameter spaces (`E`, specialized to `EuclideanSpace ℝ (Fin N)` for coordinate partial
derivatives):

- **Sections II & II.A**: expectation-value functionals $E(R)$ and $\tilde{E}(\theta, R)$ (Eqs. 1–2),
  the second-order energy derivative formula (Eq. 5), the gate-gradient derivative identity with
  respect to Hamiltonian derivatives (Eqs. 8–9), the $n$-th order Taylor Hamiltonian $H_n(R)$ and
  its coordinate expansion (Eq. 10), and **Theorem 1** (Eq. 11) in both 2-norm comparison form and
  variational energy-minimization form.
- **Section III**: linearity of the tailgating gate-selection gradient for the first-order Taylor
  Hamiltonian $H_1(R)$ (Eqs. 12–13), and the tailgated circuit construction
  $U_{\mathrm{tailgated}}(\theta, \theta') = Q(\theta) U(\theta')$ together with preservation of
  unitarity, state preparation, and energy expectation at $\theta = 0$ (Eq. 15).
- **Section IV (analytical identities)**: the first-order variational Feynman–Hellmann derivative
  (Eq. 21), the variational parameter response equation (Eq. 20 / `eq:mit2`), and the analytic
  second-order variational energy derivative formula (Eq. 19 / `eq:mit1`). The numerical STO-3G
  molecular vibrational frequency simulations for $\mathrm{BeH}_2$, $\mathrm{H}_2\mathrm{O}$, and
  $\mathrm{H}_3^+$ (Table I, Figs. 1 and 3, and Eqs. 16–18 setting up the molecular electronic
  integrals) are empirical computations performed with PennyLane/GAMESS and are outside the scope
  of the Lean formalization.
- **Appendix A**: **Lemma 1** (`lem:1`), **Corollary 1** (`cor:a`), **Lemma 2** (in both
  phase-gauge-fixed and gauge-invariant eigenprojector forms), and the full proof of **Theorem 1**
  (`thm:a`).
- **Appendix B**: differentiated eigenvalue equations, off-diagonal eigenvector-derivative overlaps,
  the Feynman–Hellmann theorem (Eq. A10), normalization-derivative orthogonality, general and
  parallel-transport eigenvector derivative expansions (Eqs. B1–B6), and Implicit Function Theorem
  existence of smooth simple eigenstate branches.

Four small discrepancies in intermediate statements or proof steps of `main.tex` are documented in
[Formalization Notes](#formalization-notes), each accompanied by a compiling counterexample theorem
and its sharpened formalization.

## Module Structure

- [`Papers/arxiv_2207_11274.lean`](Papers/arxiv_2207_11274/): public re-export module.
- [`Papers/arxiv_2207_11274/Defs.lean`](Papers/arxiv_2207_11274/Defs.lean): core definitions (`energyExpectation`,
  `IsEigenstateAt`, `IsSimpleEigenvalueAt`, `IsGroundStateAt`, `rankOneProj`, `coordPartialDeriv`,
  `taylorHamiltonian`, `circuitState`, `tailgatedCircuit`) and their basic API.
- [`Papers/arxiv_2207_11274/CalculusHelpers.lean`](Papers/arxiv_2207_11274/CalculusHelpers.lean): multivariate bilinear
  Leibniz rules on direction lists, Schwarz symmetry and local `ContDiffAt` calculus for
  `TauCeti.iteratedFDerivAlong`, algebraic polarization for symmetric multilinear maps, asymptotic
  flatness and punctured norm-comparison transfer, and `taylorHamiltonian` smoothness,
  self-adjointness, derivative matching, and coordinate expansion.
- [`Papers/arxiv_2207_11274/EigenstateDerivatives.lean`](Papers/arxiv_2207_11274/EigenstateDerivatives.lean): Appendix B
  eigenvector derivative identities, Feynman–Hellmann, Section II Eq. 5, Section II–III gate
  gradient identities, Section IV variational derivative and response equations, and smooth simple
  eigenstate existence via the Implicit Function Theorem.
- [`Papers/arxiv_2207_11274/MainTheorems.lean`](Papers/arxiv_2207_11274/MainTheorems.lean): Lemma 1, Corollary 1, Lemma 2
  (real-overlap gauge, parallel-transport gauge, and eigenprojector form), smooth real-overlap
  gauge existence, and Theorem 1 (general Banach-space, coordinate, $n = 1$, and variational
  energy-minimization forms).
- [`Papers/arxiv_2207_11274/WitnessesAndNotes.lean`](Papers/arxiv_2207_11274/WitnessesAndNotes.lean): concrete
  non-degenerate 2D qubit witnesses for `theorem_1_coord` and `theorem_1_variational_energy`, plus
  the four compiling counterexample theorems for `## Formalization Notes`.

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2207_11274`.

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Sec. II, Eqs. (1)–(2) (`158–166`) | `energyExpectation`, `circuitState`, `IsEigenstateAt`, `IsSimpleEigenvalueAt`, `IsGroundStateAt` | General complex Hilbert space `ℋ` |
| Sec. II, Eq. (5) / `eqn:s` (`183–187`) | `second_order_energy_deriv`, `second_order_energy_deriv_coord` | General directions and `Fin N` coordinates |
| Sec. II, Eqs. (8)–(9) (`216–224`) | `gate_gradient_hamiltonian_deriv` | Differentiating $\Delta_a(R)$ in direction $w$ |
| Sec. II.A, Eq. (10) / `eqn:taylor` (`234–238`) | `taylorHamiltonian`, `taylorHamiltonian_eq_coord_sum`, `iteratedFDeriv_taylorHamiltonian_eq` | Coordinate-free and coordinate sums |
| Sec. II.A & App. A, **Theorem 1** / `thm:a` (`242–250`, `525–542`) | `theorem_1`, `theorem_1_coord`, `theorem_1_first_order`, `theorem_1_variational_energy` | Both 2-norm comparison and VQE energy-minimization forms |
| Sec. III, Eqs. (12)–(13) (`268–277`) | `tailgating_cost_gradient_taylor_two` | Linearity of $H_1(R)$ gate gradient |
| Sec. III, Step 3 & Eq. (15) (`291–297`) | `tailgatedCircuit`, `tailgatedCircuit_zero_state`, `tailgatedCircuit_mem_unitary`, `tailgatedCircuit_zero_energy` | Preserves unitarity, state, and energy at $\theta = 0$ |
| Sec. IV, Eq. (19) / `eq:mit1` (`362–365`) | `variational_second_order_energy_deriv` | Analytic second-order VQE energy derivative |
| Sec. IV, Eq. (20) / `eq:mit2` (`368–371`) | `variational_response_equation` | Linear response equation for $\partial_w \theta^*(R_0)$ |
| Sec. IV, Eq. (21) (`374–376`) | `variational_first_order_energy_deriv` | Stationary VQE first-order derivative |
| App. A, **Lemma 1** / `lem:1` (`431–472`) | `reducedEnergyDerivExpr`, `lemma_1` | Exact lower-order representation (see Note 4) |
| App. A, **Corollary 1** / `cor:a` (`474–488`) | `corollary_1`, `corollary_1_coord` | Matching $(n-1)$-jets gives matching $n$-th energy derivatives |
| App. A, **Lemma 2** (`490–520`) | `lemma_2_real_overlap_gauge`, `lemma_2_parallel_transport_gauge`, `lemma_2_eigenprojector`, `exists_smooth_real_overlap_phase` | Phase-gauge-fixed and projector-level forms (see Note 1) |
| App. A, Eq. (A10) / `eqn:per2` (`510`) | `feynman_hellmann_complex`, `feynman_hellmann` | Complex and real Feynman–Hellmann |
| App. B, Eqs. (B1)–(B6) (`549–584`) | `eigenvalue_eq_differentiated`, `inner_eigenvalue_diff_deriv`, `off_diagonal_eigenvector_deriv`, `two_mul_re_inner_self_deriv_eq_zero`, `re_inner_self_deriv_eq_zero`, `eigenvector_deriv_expansion_general`, `eigenvector_deriv_expansion` | Includes exact diagonal phase term (see Notes 2–3) |
| Standing smooth eigenstate existence (`167`, `554`) | `exists_contDiffAt_simple_eigenstate` | Proved via Implicit Function Theorem |
| Non-degenerate witnesses | `witness_theorem_1_coord_nondegenerate`, `witness_theorem_1_variational_nondegenerate` | 2D real & complex Pauli Hamiltonians with nonzero Hessian |

## Axioms

Upstream library declarations reused include `TauCeti.iteratedFDerivAlong`
(`TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList`),
`TauCeti.norm_sub_le_pow_of_iteratedFDeriv_eq_zero`
(`TauCeti.Analysis.Calculus.IteratedFDeriv.Flat`),
`ContDiffAt.iteratedDeriv_comp_add_smul` (`TauCeti.Analysis.Calculus.Taylor.Integral`),
`ContDiffAt.implicitFunction` (`Mathlib.Analysis.Calculus.ImplicitContDiff`), `taylor_isLittleO`
(`Mathlib.Analysis.Calculus.Taylor`), and inner-product/adjoint APIs from
`Mathlib.Analysis.InnerProductSpace`.

## Formalization Notes

The four notes below document minor statement or proof discrepancies identified in the compiled
source (`main.tex`, `arXiv:2207.11274`), together with compiling
counterexample theorems and the repaired formulations proved in Lean. None of these affect the
validity of Theorem 1 or the tailgating method.

1. **Phase-gauge specification in Appendix A, Lemma 2 (`main.tex:490-492`, `arXiv:2207.11274`)**:
   As stated, Lemma 2 asserts that the derivatives of a ground state $|\psi_0(R)\rangle$ of $H(R)$
   and a ground state $|\phi(R)\rangle$ of $H_{n-1}(R)$ agree to order $n - 1$ at $R_0$, without
   specifying a common $R$-dependent global phase convention. Even for the constant 1D Hamiltonian
   $H(R) = H_1(R) = -\sigma_z$, the two smooth normalized ground states $|\psi_0(R)\rangle = |0\rangle$
   and $|\phi(R)\rangle = e^{iR}|0\rangle$ agree at $R_0 = 0$ yet have distinct first derivatives at
   $0$.
   - Counterexample: `Papers.arxiv_2207_11274.counterexample_lemma_2_phase_ambiguity`.
   - Formalized statements: we prove Lemma 2 under the always-existing real-overlap gauge
     (`Papers.arxiv_2207_11274.lemma_2_real_overlap_gauge`, paired with smooth existence
     `Papers.arxiv_2207_11274.exists_smooth_real_overlap_phase`), under the parallel-transport
     gauge (`Papers.arxiv_2207_11274.lemma_2_parallel_transport_gauge`), and unconditionally for
     the gauge-invariant rank-one eigenprojectors $|\psi_0(R)\rangle\langle\psi_0(R)|$ and
     $|\phi(R)\rangle\langle\phi(R)|$ (`Papers.arxiv_2207_11274.lemma_2_eigenprojector`).
     Accordingly, the 2-norm comparison forms of Theorem 1 (`Papers.arxiv_2207_11274.theorem_1`
     and `theorem_1_coord`, matching `main.tex:539`) assume the always-existing real-overlap gauge
     so that $\|\phi_0(R) - \psi_0(R)\|$ measures genuine state error rather than relative phase,
     while the VQE energy-minimization form (`Papers.arxiv_2207_11274.theorem_1_variational_energy`)
     requires no phase-gauge restriction on either $|\psi_0\rangle$ or $|\phi_0\rangle$.

2. **Parallel-transport gauge and Berry-curvature obstruction in Appendix B (`main.tex:579-583`,
   `arXiv:2207.11274`)**:
   Appendix B asserts that, after multiplying $|v_i(R)\rangle$ by a smooth global phase, one may
   assume $\langle v_i(R) | \partial_{R_k} v_i(R)\rangle$ is real (hence zero) across coordinates
   $R_k$ simultaneously, yielding Eq. (B6) (`main.tex:583`). When $\dim R \ge 2$ and the Berry
   curvature is nonzero, no smooth local phase transformation can annihilate the Berry connection
   along all coordinate directions on a neighborhood of $R_0$. For
   $H(x, y) = \sigma_z + x \sigma_x + y \sigma_y$ near $(0, 0)$, the Berry curvature at the origin
   is $1/2 \ne 0$, ruling out any $C^2$ normalized eigenstate branch satisfying
   $\operatorname{Im}\langle v(R) | \partial_x v(R)\rangle = \operatorname{Im}\langle v(R) | \partial_y v(R)\rangle = 0$
   near $(0, 0)$.
   - Counterexample: `Papers.arxiv_2207_11274.counterexample_appendix_b_berry_curvature`.
   - Formalized statements: `Papers.arxiv_2207_11274.eigenvector_deriv_expansion_general` retains
     the exact diagonal phase term $\langle v_i(R) | \partial_w v_i(R)\rangle |v_i(R)\rangle$,
     `Papers.arxiv_2207_11274.eigenvector_deriv_expansion` recovers Eq. (B6) at any point and
     direction where $\operatorname{Im}\langle v_i(R) | \partial_w v_i(R)\rangle = 0$, and the
     proof of Lemma 2 avoids parallel transport in favor of the obstruction-free real-overlap gauge
     $\operatorname{Im}\langle \psi_0(R_0) | \psi_0(R)\rangle = 0$
     (`Papers.arxiv_2207_11274.exists_smooth_real_overlap_phase`).

3. **Bra-ket order in Appendix A, Eq. (A9) / `eqn:per` (`main.tex:505` vs. `main.tex:583`,
   `arXiv:2207.11274`)**:
   In Appendix A (`main.tex:505`), the numerator matrix element in the expansion
   of $\partial_{R_k}|v_j(R)\rangle$ is printed as
   $\langle v_j(R) | \partial_{R_k} H(R) | v_i(R)\rangle$ rather than
   $\langle v_i(R) | \partial_{R_k} H(R) | v_j(R)\rangle$ as derived in Appendix B Eq. (B6)
   (`main.tex:583`). For real Hamiltonians the two coincide, whereas for complex Hermitian
   Hamiltonians such as $H(y) = \sigma_z + y \sigma_y$ they are complex conjugates with opposite
   signs.
   - Counterexample: `Papers.arxiv_2207_11274.counterexample_appendix_a_braket_order`.
   - Formalized statements: `Papers.arxiv_2207_11274.off_diagonal_eigenvector_deriv` and
     `Papers.arxiv_2207_11274.eigenvector_deriv_expansion` formalize the exact Appendix B order
     $\langle v_j(R) | \partial_w H(R) | v_i(R)\rangle / (\lambda_i(R) - \lambda_j(R))$.

4. **Extra factor of 2 in the final step of the proof of Appendix A, Lemma 1 (`main.tex:471`,
   `arXiv:2207.11274`)**:
   Combining Eq. (A5) (`main.tex:457-458`),
   $2 \operatorname{Re}\langle \partial^n \phi(R_0) | H(R_0) | \phi(R_0)\rangle = 2 C(R_0) \operatorname{Re}\langle \partial^n \phi(R_0) | \phi(R_0)\rangle$,
   with Eq. (A6) (`main.tex:466`),
   $2 \operatorname{Re}\langle \partial^n \phi(R_0) | \phi(R_0)\rangle + S_{n-1}(\phi(R_0)) = 0$,
   yields $-C(R_0)\operatorname{Re}(S_{n-1}(\phi(R_0)))$, whereas the prose at `main.tex:471`
   writes $-2\operatorname{Re}[C(R_0) S_{n-1}(\phi(R_0))]$ (an extra factor of $2$, alongside a
   typographical $|\psi(R_0)\rangle$ for $|\phi(R_0)\rangle$ in Eq. (A5) at `main.tex:458`). For
   $H(t) = \operatorname{diag}(1, 2)$ and $|\phi(t)\rangle = (\cos t, \sin t)$ at $t = 0$ ($n = 2$),
   the left-hand side equals $-2 = -C(0)\operatorname{Re}(S_1)$, whereas
   $-2\operatorname{Re}[C(0) S_1] = -4$.
   - Counterexample: `Papers.arxiv_2207_11274.counterexample_lemma_1_proof_factor_two`.
   - Formalized statement: the statement of Lemma 1 (`main.tex:431-439`) holds as stated and is
     proved with the exact coefficient in `Papers.arxiv_2207_11274.lemma_1`.
