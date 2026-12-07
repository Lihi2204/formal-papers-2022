# Formalization of `arXiv:2204.12842v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roger Plymen, *"$2$-Spinors via Linear Algebra"* (`arXiv:2204.12842v1`, `math-ph`).

## Source & Attribution

- **Title**: *$2$-Spinors via Linear Algebra*
- **Author(s)**: Roger Plymen
- **Copyright**: Copyright © 2022 Roger Plymen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12842 (`arXiv:2204.12842v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Source Correspondence

The paper develops $2$-spinors, $4$-spinors, the Clifford algebra representation, the Dirac bundle over the mass shell $X_m$ as an associated $\mathrm{SU}_2$-bundle, the momentum-space Dirac equation, and spinor fields on curved $4$-dimensional spacetime purely via linear algebra (without fixing an auxiliary Hermitian inner product on the $2$-spinor space $S$).

- **Section 2 ($2$-spinors and $4$-spinors, `main.tex:270-758`)**:
  - Conjugate vector space $\overline{W}$, duality $\overline{\overline{W}} \simeq_{\mathbb{C}} W$, conjugate basis, $\overline{A} \in \mathrm{GL}(\overline{W})$, $S \otimes_{\mathbb{C}} \overline{S}$, conjugation involution $J$, and real world-vector subspace $V = \mathrm{Fix}(J)$ (`ConjugateSpace.lean`).
  - Exterior square $\bigwedge^2 S \simeq \mathbb{C}$, symplectic form $\varepsilon$, $\mathrm{SL}(S) \simeq \mathrm{SL}_2(\mathbb{C})$ acting freely and transitively on symplectic dyads, and conjugate counterparts $\overline{\varepsilon}$, $\overline{A}$ (`SymplecticForm.lean`).
  - Symmetric bilinear form $h = \varepsilon \otimes \overline{\varepsilon}$ (Definition 2.1, Eq. (5)), restriction $g = h|_V$, orthonormal tetrad $\{u_0, u_1, u_2, u_3\}$ (Eq. (6)), and Lorentz signature $+ - - -$ (Theorem 2.2, `WorldMetric.lean`).
  - $4$-spinor space $\mathfrak{S} = S \oplus \overline{S}$, $\mathbb{Z}/2\mathbb{Z}$-grading, cyclic identity (Lemma 2.3, Eq. (7)), Clifford map $\phi$, sharp anticommutation identity and counterexample to literal Lemma 2.4 (`CliffordSpinors.lean`).
  - Clifford algebra lift $\mathcal{C}\ell(V, Q) \otimes_{\mathbb{R}} \mathbb{C} \simeq \mathrm{End}_{\mathbb{C}}(\mathfrak{S})$, $\mathbb{Z}/2\mathbb{Z}$-graded Clifford module structure, and irreducibility (`IsSimpleModule`) (`CliffordAlgebra.lean`).
  - Pontryagin duality $V \simeq \widehat{V} = \mathbb{P}^4$ (Eq. (8), Lemma 2.5), Clifford representation on $\mathbb{P}^4$ (Corollary 2.6), and canonical representations $\pi, \tau$ (Definition 2.7) (`MomentumSpace.lean`).
  - Clifford equivariance $\phi(\pi(A)X) = \tau(A)\phi(X)\tau(A^{-1})$ (Theorem 2.8), $Q$-invariance of $\pi|_V$ (Lemma 2.9), and the commutative diagram `V ↪ S ⊗ S̄` (`MassShell.lean`).
- **Section 3 (The Dirac Equation, `main.tex:761-1015`)**:
  - Mass shell $X_m = \mathrm{SL}_2(\mathbb{C}) \cdot p_0 \subset \mathbb{P}^4$, smooth boost section $L(p)$, $\mathrm{SU}_2$-isotropy at $p_0$, eigenspaces $\mathfrak{S}_\pm$ of $\gamma_0$, spin-$1/2$ character $e^{it} + e^{-it}$, and $\mathrm{SU}_2$-intertwiners $\mathfrak{S}_+ \simeq S \simeq \overline{S}$ (`MassShell.lean`).
  - Trivial $\mathrm{SL}_2(\mathbb{C})$-bundle $X_m \times \mathfrak{S}$ and rank-$2$ $\mathrm{SL}_2(\mathbb{C})$-equivariant Dirac subbundle $\mathfrak{B}_m \to X_m$ (`DiracBundle.lean`).
  - Principal $\mathrm{SU}_2$-bundle $P_m \to X_m$, $\mathrm{SL}_2(\mathbb{C})/\mathrm{SU}_2 \simeq_t X_m$, and smooth associated $\mathrm{SU}_2$-bundle structures (`PrincipalSU2.lean`).
  - Theorem 3.1 ($\mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \mathfrak{S}_+ \simeq \mathfrak{B}_m$) and Corollary 3.2 ($\mathfrak{B}_m \simeq \mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} S$ and $\mathrm{SL}_2(\mathbb{C}) \times_{\mathrm{SU}_2} \overline{S}$) (`AssociatedDiracBundle.lean`).
  - Slashed Dirac equation $\slashed{p}\Psi = m\Psi$ (Eq. (9)), $\gamma$-matrix relations, and tempered-distribution Fourier transform equivalence with explicit nonzero plane-wave / delta solutions (`DiracFourier.lean`, `MomentumSpace.lean`).
  - Sections of $\mathfrak{B}_m$ determining pairs of conjugate $2$-spinor fields on $X_m$ (§3.4), Clifford algebra survival, and comparison between $\tau(A) = A \oplus \overline{A}$ and $A \oplus (A^*)^{-1}$ when an auxiliary inner product is introduced (§3.5) (`SpinorFieldPair.lean`).
- **Section 4 (Spacetime spinor fields, `main.tex:1016-1035`)**:
  - Smooth complex rank-$2$ spinor bundle $E_S \to \mathfrak{M}$, conjugate bundle $\overline{E_S}$, tensor bundle $E_S \otimes \overline{E_S}$, real rank-$4$ subbundle $V = \mathrm{Fix}(J)$ with smooth Lorentz metric $g = \varepsilon \otimes \overline{\varepsilon}$, soldering $T\mathfrak{M} \simeq V$, smooth $2$-spinor / $4$-spinor fields, fiberwise graded simple Clifford module structure, and flat Minkowski witness (`SpacetimeSpinors.lean`).

## Modules

- `Papers/arxiv_2204_12842.lean`: umbrella re-export module (`Papers.arxiv_2204_12842`).
- `Papers/arxiv_2204_12842/ConjugateSpace.lean`: conjugate complex vector spaces, $S \otimes \overline{S}$, $J$, and $V = \mathrm{Fix}(J)$.
- `Papers/arxiv_2204_12842/SymplecticForm.lean`: $\bigwedge^2 S \simeq \mathbb{C}$, $\varepsilon$, $\mathrm{SL}(S) \simeq \mathrm{SL}_2(\mathbb{C})$, and conjugate counterparts.
- `Papers/arxiv_2204_12842/WorldMetric.lean`: $h = \varepsilon \otimes \overline{\varepsilon}$, $g = h|_V$, $Q$, orthonormal tetrad, and signature $+ - - -$.
- `Papers/arxiv_2204_12842/CliffordSpinors.lean`: $\mathfrak{S} = S \oplus \overline{S}$, cyclic identity (Lemma 2.3), Clifford map $\phi$, sharp anticommutation, and counterexample to literal Lemma 2.4.
- `Papers/arxiv_2204_12842/CliffordAlgebra.lean`: Clifford algebra morphisms, $\mathcal{C}\ell(V, Q) \otimes_{\mathbb{R}} \mathbb{C} \simeq \mathrm{End}_{\mathbb{C}}(\mathfrak{S})$, and simple graded Clifford module.
- `Papers/arxiv_2204_12842/DiracFourier.lean`: Schwartz-space and tempered-distribution physics Fourier transforms on $\mathbb{R}^4$ with values in $\mathfrak{S}$, tempered-distribution Fourier equivalence for the Dirac equation, and explicit nonzero plane-wave / delta solutions.
- `Papers/arxiv_2204_12842/MomentumSpace.lean`: $\pi$, $\tau$, Pontryagin duality $V \simeq \widehat{V} = \mathbb{P}^4$, Clifford map on $\mathbb{P}^4$, $\gamma$-matrices, and slashed Dirac operator $\slashed{p}$.
- `Papers/arxiv_2204_12842/MassShell.lean`: Clifford equivariance (Theorem 2.8), mass shell $X_m$, smooth boost section, $\mathrm{SU}_2$-isotropy, $\mathfrak{S}_\pm$, and spin-$1/2$ character.
- `Papers/arxiv_2204_12842/DiracBundle.lean`: trivial $\mathrm{SL}_2(\mathbb{C})$-bundle $X_m \times \mathfrak{S}$ and rank-$2$ Dirac subbundle $\mathfrak{B}_m \to X_m$.
- `Papers/arxiv_2204_12842/PrincipalSU2.lean`: principal $\mathrm{SU}_2$-bundle $P_m \to X_m$, $\mathrm{SL}_2(\mathbb{C})/\mathrm{SU}_2 \simeq_t X_m$, and `SU2RepFiber`.
- `Papers/arxiv_2204_12842/AssociatedDiracBundle.lean`: `SmoothEquivariantBundleEquiv`, Theorem 3.1, and Corollary 3.2.
- `Papers/arxiv_2204_12842/SpinorFieldPair.lean`: conjugate $2$-spinor field pairs (§3.4), inner-product comparison with $(A^*)^{-1}$ (§3.5), and joint non-vacuity check.
- `Papers/arxiv_2204_12842/SpacetimeSpinors.lean`: spacetime spinor bundles, Lorentz metric, soldering, spinor fields, and flat Minkowski witness (§4).

## Formalization Notes

- **Lemma 2.4 (`main.tex:549`, `arXiv:2204.12842v1`)**: The displayed statement writes $\phi(X)\phi(Y) + \phi(Y)\phi(X) = h(X, Y) I_{\mathfrak{S}}$, omitting a factor of $2$ on the right-hand side, whereas the paper's proof (`main.tex:581`) derives $\frac{1}{2}(\phi(X)\phi(Y) + \phi(Y)\phi(X)) = h(X, Y) I_{\mathfrak{S}}$ and Corollary 2.6 (`main.tex:669`) states $\phi(x)\phi(y) + \phi(y)\phi(x) = 2 g(x, y)$. This is a minor repairable discrepancy: we commit the general refutation `Papers.arxiv_2204_12842.cliffordMapComplex_literal_quadratic_false` and explicit counterexample `Papers.arxiv_2204_12842.literal_quadratic_lemma_counterexample` on $\mathbb{C}^2$ under standard Lean axioms, prove the sharp identity `Papers.arxiv_2204_12842.cliffordMapComplex_anticomm` ($\phi(X)\phi(Y) + \phi(Y)\phi(X) = 2 h(X, Y) I_{\mathfrak{S}}$), and formalize all downstream Clifford algebra, momentum space, mass shell, and Dirac bundle results. (In the intermediate algebra of that proof at `main.tex:570,576`, $-\overline{\varepsilon}(\overline{q}, \overline{b})\overline{s}$ is also written in place of $-\overline{\varepsilon}(\overline{b}, \overline{q})\overline{s}$.)
- **Orthonormal tetrad display (Eq. (6), `main.tex:477,479`, `arXiv:2204.12842v1`)**: Outer parentheses around $(e_1 \cdot \overline{e_2} + e_2 \cdot \overline{e_1})$ in $u_1$ and $(e_1 \cdot \overline{e_1} - e_2 \cdot \overline{e_2})$ in $u_3$ are omitted before $/\sqrt{2}$ in the display, whereas the proof (`main.tex:491,498`) and cited Penrose–Rindler formula `[PR, 3.1.20]` include them; `Papers.arxiv_2204_12842.worldTetrad` formalizes the intended parenthesized expressions.
- **Minor intermediate-proof typographical slips**: `main.tex:355` writes $-\varepsilon(x, y)$ for $-\varepsilon(y, x)$, `main.tex:704` omits $\sqrt{2}$ in the intermediate expansion of $\phi(Ap \otimes \overline{A}\overline{q})$, and `main.tex:711` omits $\varepsilon$ in $(p, A^{-1}a)$; none affect any theorem statement.
