# Formalization of `arXiv:2212.14804v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milan Šindelka, Pavel Stránský, and Pavel Cejnar, *Equations of motion
governing the dynamics of the exceptional points of parameterically dependent nonhermitian
Hamiltonians*, `arXiv:2212.14804v2` (`doi:10.1088/1751-8121/acc0ea`).

## Overview & Scope

This package formalizes all analytical definitions, derivations, algebraic symmetries, initial
conditions, and exact crossing locations of `arXiv:2212.14804v2` inside
`namespace Papers.arxiv_2212_14804`:

- **Sections 1–2.1 (`Papers/arxiv_2212_14804/Defs.lean`)**: the switching-parameter Hamiltonian
  $\hat{H}(\lambda, \delta) = \hat{H}_0 + \lambda \hat{V}_0 + \lambda \delta \hat{V}_1$
  (`augmentedHamiltonian`), joint differentiability (`HasPartialsAt`) and chain rule, the
  $c$-biorthogonal binary exceptional-point spectral basis (`BinaryEPBasis`) encoding eigenvalue
  equations, complementary Jordan-chain equations, all six $c$-orthonormality relations, closure
  expansion (`BinaryEPBasis.closure_mulVec`), and rescaling invariance (`BinaryEPBasis.rescale`).
- **Section 2.2 (`Papers/arxiv_2212_14804/EquationsOfMotion.lean`)**: the differentiable
  trajectory structure (`DifferentiableEPFamily`), the perturbation derivative
  $\hat{V}(\delta) = \partial_\lambda \hat{H} \dot{\lambda} + \partial_\delta \hat{H}$,
  all overlap identities (Eqs. (23), (25), (27)–(29), (32)–(35), (38)–(42)), pointwise and global
  gauge-fixing existence via `BinaryEPBasis.rescale` (`exists_gauge_fixing_at`,
  `exists_global_gauge_fixing`), and the complete system of seven coupled equations of motion
  (`dot_lambda_eom`, `dot_eigsEP_eom`, `dot_eigsOrd_eom`, `dot_fEP_eom`, `dot_cEP_eom`,
  `dot_cOrd_eom`, `dot_bEP_eom`, bundled in `ep_equations_of_motion`).
- **Section 3.1 (`Papers/arxiv_2212_14804/SpinModel.lean`)**: single-spin angular-momentum
  operators in the Condon–Shortley basis (`spinZ`, `spinPlus`, `spinMinus`, `spinX`, `spinY`),
  $\mathfrak{su}(2)$ commutation relations and Casimir identity (`spin_casimir`), $\pi$-rotation
  matrix exponentials (`rotX`, `rotY`), the coupled two-spin Hamiltonian `toyHamiltonian`,
  explicit Condon–Shortley matrix elements, complex symmetry, parity conservation (`toyParityOp`),
  unitary reflection symmetries $\hat{U}^\dagger \hat{H} \hat{U} = -\hat{H}$ (`toyU`, `toyU'`)
  and spectral reflection $E \mapsto -E$ (`toyHamiltonian_neg_eigenvector`), commutation
  $[\hat{H}_0, \hat{V}_0] = 0$ and $[K, \hat{H}(\lambda, 0)] = 0$, and exact $\delta = 0$
  eigenvalues and eigenvectors for $J_T = 1/2$.
- **Appendix A (`Papers/arxiv_2212_14804/InitialConditions.lean`)**: exact $2 \times 2$ complex
  symmetric diagonalization criterion (`exists_cOrthonormal_eigenbasis_symm2x2`), initial
  conditions at a Hermitian binary crossing multiplet (`InitialCrossingData`, `initialEPBasis`,
  `initialEPBasis_decoupled`, `exists_initialEPBasis_decoupled`), sign-flip complex conjugation
  and $m$-independence of $\dot{\lambda}(\delta_{\mathrm{in}})$ (`initialVelocity_conj`,
  `initialVelocity_consistency_iff`), unconditional non-vacuity witness
  (`exists_initialCrossingData_nondegenerate`), and a formal disproof + sharp repair of a minor
  subscript shift in Appendix A (`erratum_appendixA_deg_lhs_out_of_bounds`,
  `erratum_appendixA_deg_lhs_collision`, `erratum_appendixA_deg_lhs_iff_eq`; see
  `## Formalization Notes` below).
- **Section 3.2 & Non-Vacuity (`Papers/arxiv_2212_14804/Examples.lean`)**: unconditional
  $5 \times 5$ ($M = 2, N - 2M = 1$) non-degenerate witness inhabiting `DifferentiableEPFamily`
  and all seven coupled EOMs (`exists_differentiableEPFamily_nondegenerate`), plus exact
  $\delta = 0$ straight-line crossing locations for the $J_T = 1/2$ toy model at $N = 3$
  (`toy_N3_crossing`) and $N = 19$ in both odd parity (`toy_N19_odd_zero_crossings`,
  `toy_N19_odd_twofold_crossings`) and even parity
  (`toy_N19_even_fourfold_crossing_at_one_third`, `toy_N19_even_zero_crossings`). The
  first-order Euler numerical propagation ($G = 10^7$ grid points) and plotted curves in
  Section 3.2 (Figs. 1–9) are empirical numerical illustrations and carry no separate analytical
  theorems beyond these exact symmetries and $\delta = 0$ crossings.

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| `Papers.arxiv_2212_14804.Defs` | §§1–2.1 | `augmentedHamiltonian`, `HasPartialsAt`, `BinaryEPBasis`, `BinaryEPBasis.closure_mulVec`, `BinaryEPBasis.rescale` |
| `Papers.arxiv_2212_14804.EquationsOfMotion` | §2.2 | `DifferentiableEPFamily`, `dot_lambda_eom`, `dot_eigsEP_eom`, `dot_eigsOrd_eom`, `dot_fEP_eom`, `dot_cEP_eom`, `dot_cOrd_eom`, `dot_bEP_eom`, `exists_global_gauge_fixing`, `ep_equations_of_motion` |
| `Papers.arxiv_2212_14804.SpinModel` | §3.1 | `spinX`, `spinY`, `spinZ`, `spin_casimir`, `toyHamiltonian`, `toyU_conj_toyHamiltonian`, `toyU'_conj_toyHamiltonian`, `toyHamiltonian_neg_eigenvector`, `comm_toyH0_toyV0`, `toyHamiltonian_zero_pair_eigenvector` |
| `Papers.arxiv_2212_14804.InitialConditions` | Appendix A | `exists_cOrthonormal_eigenbasis_symm2x2`, `InitialCrossingData`, `initialEPBasis`, `exists_initialEPBasis_decoupled`, `initialVelocity_conj`, `initialVelocity_consistency_iff`, `erratum_appendixA_deg_lhs_iff_eq` |
| `Papers.arxiv_2212_14804.Examples` | §2.2, §3.2 | `exists_differentiableEPFamily_nondegenerate`, `toy_N3_crossing`, `toy_N19_odd_zero_crossings`, `toy_N19_odd_twofold_crossings`, `toy_N19_even_fourfold_crossing_at_one_third`, `toy_N19_even_zero_crossings` |
| `Papers.arxiv_2212_14804` | Umbrella | Re-exports all five modules |

## Formalization Notes

1. **Left-hand-side subscript shift for excluded doubly degenerate ordinary states (Appendix A)**:
   - **Location**: Appendix A (*Initial conditions for the EOM*), `arXiv:2212.14804v2` — the
     initial-condition equations defining the excluded doubly degenerate ordinary-state energies
     $E^{\delta_{\mathrm{in}}}_j$, listed ket pairs, linear-combination ansatz, and decoupled basis
     vectors $|c^{\delta_{\mathrm{in}}}_j)$.
   - **Observation**: In Appendix A, the $N - 2M_{\mathrm{in}}$ non-degenerate ordinary eigenstates are
     assigned initial-condition indices $1 \le j \le N - 2M_{\mathrm{in}}$ in the non-degenerate
     ordinary-state initial-condition equations, mapping index $j$ to source eigenstate
     $j + 2M_{\mathrm{in}}$. For the remaining $2(M_{\mathrm{in}} - M)$ ordinary eigenstates arising
     from the doubly degenerate crossings excluded from the $M$-EP cluster, the text introduces $j$
     in the range $N - 2M_{\mathrm{in}} + 1 \le j \le N - 2M - 1$ and pairs each $j$ with the source
     indices $r = 2M + j - N + 2M_{\mathrm{in}}$ and $r + 1$ in $[2M + 1, 2M_{\mathrm{in}}]$.
     However, the five displayed equations in Appendix A defining the excluded doubly degenerate
     ordinary energies, the listed ket pairs, their linear-combination ansatz, and the two decoupled
     basis vectors also print the shifted expression $2M + j - N + 2M_{\mathrm{in}}$ (and
     $2M + j - N + 2M_{\mathrm{in}} + 1$) as the subscript of $E^{\delta_{\mathrm{in}}}$ and
     $|c^{\delta_{\mathrm{in}}})$ on the left-hand side instead of $j$ (and $j + 1$).
     - When $N < 2(M + M_{\mathrm{in}})$, the printed left-hand-side subscript can exceed
       $N - 2M$ (e.g., $N = 4, M = 1, M_{\mathrm{in}} = 2, j = 1$ gives $3 > 2$;
       `Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_out_of_bounds`).
     - When $N > 2(M + M_{\mathrm{in}})$, the printed left-hand-side subscript falls into $[1, N - 2M_{\mathrm{in}}]$
       already occupied by the non-degenerate ordinary states (e.g., $N = 8, M = 1, M_{\mathrm{in}} = 2, j = 5$
       gives $3 \le 4$; `Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_collision`).
     - In general, $2M + j - N + 2M_{\mathrm{in}} = j$ holds iff $N = 2(M + M_{\mathrm{in}})$
       (`Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_iff_eq`).
   - **Repair**: Keep the unshifted ordinary-state indices $j$ and $j + 1$
     ($N - 2M_{\mathrm{in}} + 1 \le j \le N - 2M - 1$, stepping by $2$) on the left-hand side of
     the excluded doubly degenerate ordinary-state initial-condition equations in Appendix A, while
     keeping the source-eigenstate indices $2M + j - N + 2M_{\mathrm{in}}$ and
     $2M + j - N + 2M_{\mathrm{in}} + 1$ on the right-hand side. The map
     $k \mapsto 2M + k - N + 2M_{\mathrm{in}}$ bijects $[N - 2M_{\mathrm{in}} + 1, N - 2M]$ onto
     $[2M + 1, 2M_{\mathrm{in}}]$ for all $1 \le M \le M_{\mathrm{in}}$ with $2M_{\mathrm{in}} \le N$
     (`Papers.arxiv_2212_14804.erratum_appendixA_deg_lhs_iff_eq`). This repaired indexing is
     implemented in `Papers.arxiv_2212_14804.initialEPBasis`, and all downstream consistency,
     closure, decoupling, and existence results are proved in `Papers/arxiv_2212_14804/InitialConditions.lean`
     (`initialEPBasis_eigsOrd_deg`, `initialEPBasis_cOrd_deg_even`, `initialEPBasis_cOrd_deg_odd`,
     `initialEPBasis_decoupled`, `exists_initialEPBasis_decoupled`).

## Source & Attribution

- **Title**: *Equations of motion governing the dynamics of the exceptional points of parameterically dependent nonhermitian Hamiltonians*
- **Author(s)**: Milan Šindelka, Pavel Stránský, Pavel Cejnar
- **Copyright**: Copyright © 2022 Milan Šindelka, Pavel Stránský, Pavel Cejnar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14804 (`arXiv:2212.14804v2`); DOI: https://doi.org/10.1088/1751-8121/acc0ea; arXiv quant-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
