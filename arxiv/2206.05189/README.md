# Alternative Computation of the Seidel Aberration Coefficients Using the Lie Algebraic Method

Lean 4 formalization of the mathematical derivations and theorems of A. Barion, M. J. H. Anthonissen, J. H. M. ten Thije Boonkkamp, and W. L. IJzerman, *Alternative computation of the Seidel aberration coefficients using the Lie algebraic method* (`arXiv:2206.05189v1`).

## Formalization Notes

1. **Duplicate $-s_{\mathrm{o}}$ prefactor in Eq. (67)**:
   - In Section 5, Eq. (66) writes
     $$\mathcal{M} = \mathcal{M}_{\mathrm{G}}\exp(-s_{\mathrm{o}}[\widetilde{h}_4, \cdot])\exp([\widetilde{g}_4, \cdot])\exp(-s_{\mathrm{i}}[h'_4, \cdot]),$$
     and Eq. (68) writes
     $$t_4 = -s_{\mathrm{o}}\widetilde{h}_4 + \widetilde{g}_4 - s_{\mathrm{i}}h'_4.$$
     In Eq. (67), $\widetilde{h}_4$ is printed with an extra factor $-s_{\mathrm{o}}$ as $\widetilde{h}_4 = -s_{\mathrm{o}}\exp(s_{\mathrm{i}}[h'_2, \cdot])\exp(-[g_2, \cdot])h_4$, which would square $-s_{\mathrm{o}}$ when substituted into Eqs. (66) and (68).
   - **Resolution & counterexample**: In `FundamentalRefractor.h4Tilde` (`Papers/arxiv_2206_05189/FundamentalElement.lean`), $\widetilde{h}_4$ is defined without the duplicate factor as $\exp(s_{\mathrm{i}}[h'_2, \cdot])\exp(-[g_2, \cdot])h_4$, so that $t_4 = -s_{\mathrm{o}}\widetilde{h}_4 + \widetilde{g}_4 - s_{\mathrm{i}}h'_4$ holds verbatim (`FundamentalRefractor.t4Poly_eq_rotQuarticPoly`) and reproduces all six closed-form coefficients $(A^\ast, B^\ast, C^\ast, D^\ast, E^\ast, F^\ast)$ in Eq. (69). Theorem `FundamentalRefractor.printed_h4Tilde_counterexample` (`Papers/arxiv_2206_05189/FundamentalElement.lean`) formally verifies on a concrete non-degenerate refractive element ($n = 1$, $n' = 3/2$, $s_{\mathrm{o}} = 20$, $s_{\mathrm{i}} = 10$, $\beta = 1/5$, $\delta = 1/7$) that retaining the duplicate $-s_{\mathrm{o}}$ factor in Eq. (67) violates Eq. (69).

## Source & Attribution

- **Title**: *Alternative computation of the Seidel aberration coefficients using the Lie algebraic method*
- **Author(s)**: A. Barion, M. J. H. Anthonissen, J. H. M. ten Thije Boonkkamp, W. L. IJzerman
- **Copyright**: Copyright © 2022 A. Barion, M. J. H. Anthonissen, J. H. M. ten Thije Boonkkamp, W. L. IJzerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.05189 (`arXiv:2206.05189v1`); DOI: https://doi.org/10.1364/JOSAA.465900; arXiv physics.optics (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or placeholders:

- **Classical phase-space formulation (Section 2)**: Optical Lagrangian $\mathcal{L}(\mathbf{q}, \dot{\mathbf{q}}, z) = n(\mathbf{q}, z)\sqrt{1 + \lvert\dot{\mathbf{q}}\rvert^2}$, canonical momentum $\mathbf{p}$, Legendre transformation to $H(\mathbf{q}, \mathbf{p}, z) = -p_z$, straight-line free propagation, root transformations $\mathcal{R}_{n;\zeta}$ and $\mathcal{R}^{-1}_{n';\zeta}$, reflection symmetry $n' = -n$, and the third-order Taylor jet expansion of refraction at a rotationally symmetric surface $\zeta(\mathbf{q}) = \beta\lvert\mathbf{q}\rvert^2 + \delta(\lvert\mathbf{q}\rvert^2)^2$.
- **Lie-algebraic optics (Sections 3–4)**: Canonical 4D symplectic Poisson bracket, free-propagation generators $h_0, h_2, h_4$ and commutativity $[h_2, h_4] = 0$, Gaussian propagation and refraction symplectic matrices in $\mathrm{Sp}(2, \mathbb{R})$, Poisson brackets of general rotationally symmetric quartic polynomials, and unique determination of the fourth-order refraction generator coefficients $(A, B, C, D, E, F)$.
- **Fundamental refractor element (Section 5)**: Gaussian interface matrix factorization under the Gaussian imaging condition $n / s_{\mathrm{o}} + n' / s_{\mathrm{i}} = (n' - n) / R$, conjugation of quartic generators through Gaussian operators, and closed-form expressions for the six reordered aberration coefficients $(A^\ast, B^\ast, C^\ast, D^\ast, E^\ast, F^\ast)$ of $t_4$.
- **Optical systems and Seidel sums (Sections 6–8)**: Concatenation of $k$ optical interfaces, inverse-Gaussian pullback generators $\sigma_j^\ast$, third-order truncated Baker–Campbell–Hausdorff additivity $\tau = \sum_{j=1}^{k-1} \sigma_j^\ast + \sigma_k$, exact linear equivalence between $(A_\tau, \ldots, E_\tau)$ and the five classical Seidel sums $(S_{\mathrm{I}}, \ldots, S_{\mathrm{V}})$, surface-by-surface Seidel sum additivity, and concrete algebraic instantiations of refractive, reflective, and catadioptric optical systems.

## Module Map

- [`Papers/arxiv_2206_05189.lean`](Papers/arxiv_2206_05189/): Public umbrella module re-exporting all formalization components.
- [`Papers/arxiv_2206_05189/ClassicalOptics.lean`](Papers/arxiv_2206_05189/ClassicalOptics.lean): Section 2 Lagrangian, Hamiltonian, root transformations, and third-order surface expansion.
- [`Papers/arxiv_2206_05189/LieOptics.lean`](Papers/arxiv_2206_05189/LieOptics.lean): Sections 3–4 Poisson brackets, Gaussian symplectic matrices, and quartic refraction generator.
- [`Papers/arxiv_2206_05189/FundamentalElement.lean`](Papers/arxiv_2206_05189/FundamentalElement.lean): Section 5 fundamental refractor element, Gaussian matrix identity, and closed-form coefficients of $t_4$.
- [`Papers/arxiv_2206_05189/OpticalSystemAndSeidel.lean`](Papers/arxiv_2206_05189/OpticalSystemAndSeidel.lean): Sections 6–8 multi-surface concatenation, Seidel sum correspondence, surface-contribution additivity, and domain examples.
- [`PaperLib/Algebra/Lie/CanonicalPoissonPolynomial.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Lie/CanonicalPoissonPolynomial.lean): Reusable canonical symplectic Poisson bracket, homogeneous degree grading, and truncated Lie exponential theory on `MvPolynomial (ι ⊕ ι) R`.
