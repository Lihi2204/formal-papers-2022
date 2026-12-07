# Brauer's Group Equivariant Neural Networks (`arXiv:2212.08630v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Edward Pearce-Crump, *"Brauer's Group Equivariant Neural Networks"* (`arXiv:2212.08630v2`).

## Source & Attribution

- **Title**: *Brauer's Group Equivariant Neural Networks*
- **Author(s)**: Edward Pearce-Crump
- **Copyright**: Copyright © 2022 Edward Pearce-Crump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.08630 (`arXiv:2212.08630v2`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

### Paper Modules (`Papers/arxiv_2212_08630`)

- [`Papers/arxiv_2212_08630.lean`](Papers/arxiv_2212_08630/): public umbrella exporting all 12 submodules.
- [`Defs.lean`](Papers/arxiv_2212_08630/Defs.lean): equivariant/invariant maps, equivariant neural networks, $O(n)$, $SO(n)$, $Sp(2m)$, bilinear forms, and tensor-power representations (Sections 3–5).
- [`Diagrams.lean`](Papers/arxiv_2212_08630/Diagrams.lean): $(k, l)$-Brauer diagrams, $(l+k)\backslash n$-diagrams (Brauer–Grood diagrams), $B_k^l(n)$, $D_k^l(n)$, dimension formulas, and matrix units (Section 6).
- [`BrauerArgument.lean`](Papers/arxiv_2212_08630/BrauerArgument.lean): Brauer's invariant argument identifying $\mathrm{Hom}_G(V^{\otimes k}, V^{\otimes l})$ with mixed multilinear/tensor invariants (Appendix A).
- [`SpanningOrthogonal.lean`](Papers/arxiv_2212_08630/SpanningOrthogonal.lean): $O(n)$ FFT, spanning sets, Lehrer–Zhang basis for $l + k \le 2n$, and $n = 1$ injectivity counterexample (Section 6, Theorem 6.6; Appendices B.1, C.1, Theorems B.1 and C.1).
- [`SpanningSymplectic.lean`](Papers/arxiv_2212_08630/SpanningSymplectic.lean): $Sp(2m)$ mixed and cogredient FFTs, same-row orientation witness and canonical $F_\beta$, spanning sets, and Lehrer–Zhang basis for $l + k \le 2m$ (Section 6, Theorem 6.7; Appendices B.2, C.2, Theorems B.2 and C.2).
- [`SpanningSpecialOrthogonal.lean`](Papers/arxiv_2212_08630/SpanningSpecialOrthogonal.lean): $SO(n)$ FFT, determinantal-pairing spanning sets, promotion to $O(n)$, injectivity for $n \ge 2$, and $n = 1$ counterexample (Section 6, Theorem 6.8; Appendices B.3, C.3, Theorems B.3 and C.3).
- [`Features.lean`](Papers/arxiv_2212_08630/Features.lean): feature-augmented representations and hom-space factorization $\mathrm{Hom}_G(V_1 \otimes \mathbb{R}^{d_k}, V_2 \otimes \mathbb{R}^{d_l}) \simeq \mathrm{Hom}_G(V_1, V_2) \otimes \mathrm{Hom}(\mathbb{R}^{d_k}, \mathbb{R}^{d_l})$ (Section 7.1).
- [`ExternalTensor.lean`](Papers/arxiv_2212_08630/ExternalTensor.lean): $p$-fold external tensor product intertwining isomorphism (Section 8).
- [`FeatureSpanning.lean`](Papers/arxiv_2212_08630/FeatureSpanning.lean): feature-augmented diagram matrices and bases for $O(n)$, $Sp(2m)$, and $SO(n)$ (Section 7.1).
- [`Biases.lean`](Papers/arxiv_2212_08630/Biases.lean): equivariant constant biases and $k = 0$ diagram spanning/basis theorems (Section 7.2).
- [`LocalSymmetries.lean`](Papers/arxiv_2212_08630/LocalSymmetries.lean): direct-product local-symmetry spanning maps, $p$-fold Kronecker products, and feature/bias extensions (Section 8).
- [`Examples.lean`](Papers/arxiv_2212_08630/Examples.lean): Appendix D worked examples and matrix tables ($\mathrm{End}_{O(2)}((\mathbb{R}^2)^{\otimes 2})$, $\mathrm{End}_{O(3)}((\mathbb{R}^3)^{\otimes 3})$, $\mathrm{Hom}_{Sp(2)}((\mathbb{R}^2)^{\otimes 3}, \mathbb{R}^2)$, $\mathrm{End}_{SO(3)}((\mathbb{R}^3)^{\otimes 3})$, $\mathrm{Hom}_{SO(2)}((\mathbb{R}^2)^{\otimes 3}, \mathbb{R}^2)$, and $\mathrm{Hom}_{SO(3) \times SO(3)}$).

### Reusable `PaperLib` Modules

- [`SpecialOrthogonal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/InvariantTheory/SpecialOrthogonal.lean): First Fundamental Theorem and multilinear pairing/determinant classification for $SO(m, \mathbb{R})$.
- [`Symplectic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/InvariantTheory/Symplectic.lean): First Fundamental Theorem for $\mathrm{Sp}(2m, \mathbb{R})$.
- [`SymplecticPairing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/InvariantTheory/SymplecticPairing.lean): pure cogredient and mixed contragredient–cogredient symplectic multilinear pairing theorems.

## Formalization Notes

This section documents minor mathematical discrepancies identified while formalizing Edward Pearce-Crump, *"Brauer's Group Equivariant Neural Networks"* (`arXiv:2212.08630v2`). Each item is paired with a formalized counterexample theorem under standard Lean axioms and its sharp repair in the Lean modules.

### 1. Unspecified orientation of same-row blocks in $F_\beta$ (Section 6, Theorem 6.7)

- **Source statement**: Theorem 6.7 (Eqs. (27)–(28)) defines $F_\beta$ as a sum over products $\gamma_{r_1, u_1} \cdots \gamma_{r_{(l+k)/2}, u_{(l+k)/2}} E_{I,J}$ where $(r_1, u_1, \dots)$ is described as "any permutation of the indices $i_1, \dots, i_l, j_1, \dots, j_k$ such that the vertices corresponding to $r_p, u_p$ are in the same block of $\beta$".
- **Discrepancy**: When a block connects two vertices in the same row, $\gamma_{r_p, u_p} = \epsilon_{r_p, u_p}$ is skew-symmetric ($\epsilon_{u, r} = -\epsilon_{r, u}$). Swapping $(r_p, u_p) \leftrightarrow (u_p, r_p)$ negates a nonzero matrix $F_\beta$, so the expression depends on the chosen ordering of vertices within each same-row block.
- **Formal witness & repair (`SpanningSymplectic.lean`)**:
  - At $m = 1$ ($n = 2$), $k = 2$, $l = 0$, `Papers.arxiv_2212_08630.symplecticDiagramMatrix_reversed_eq_neg` and `Papers.arxiv_2212_08630.exists_symplectic_sameRow_swap_neg` establish that reversing the same-row pair orientation negates the nonzero matrix `symplecticDiagramMatrix 1 2 0 brauerDiagramTwoZero`.
  - Fixing the canonical left-to-right ordering `finSumFinEquiv r_p < finSumFinEquiv u_p` defines a single-valued matrix `Papers.arxiv_2212_08630.symplecticDiagramMatrix` matching the signs in Appendix D.2.1 (Figure 3), while `Papers.arxiv_2212_08630.span_symplecticDiagramMatrix_orientation_eq` proves that every choice of per-block orientations spans the exact same subspace.

### 2. Mixed contragredient–cogredient vs. pure cogredient action for $Sp(2m)$ (Theorems B.2 and C.2)

- **Source statement**: Appendix B.2 (Theorem B.2, *First Fundamental Theorem for $Sp(n)$*) states that an $Sp(n)$-invariant polynomial on $u(1) \otimes \dots \otimes u(l) \otimes v(1) \otimes \dots \otimes v(k)$ is generated by Euclidean inner products $(u(i), v(j))$ together with skew products $\langle u(i), u(j) \rangle$ and $\langle v(i), v(j) \rangle$, and Appendix C.2 (Theorem C.2) builds multilinear invariants from the mixed bracket $[z(i), z(i+1)]$ combining $(u(j), v(m))$ and $\langle \cdot, \cdot \rangle$.
- **Discrepancy**: Under the pure cogredient tensor action $\rho_1^{\otimes (l+k)}$ ($g \cdot (u(1) \otimes \dots \otimes v(k)) = (g u(1)) \otimes \dots \otimes (g v(k))$), Euclidean inner products $(u(i), v(j))$ are not $Sp(2m)$-invariant; the mixed generators $(u(i), v(j))$ and same-row skew products characterize invariants of the **mixed contragredient–cogredient** action $((\rho_1^{-1})^{\mathsf{T}})^{\otimes l} \otimes \rho_1^{\otimes k}$ that arises from Brauer's invariant argument (Appendix A.2), whereas pure cogredient invariants are polynomials/pairings purely in $\langle z(a), z(b) \rangle$.
- **Formal witness & repair (`SpanningSymplectic.lean`, `SymplecticPairing.lean`)**:
  - `Papers.arxiv_2212_08630.not_symplecticCogredient_invariant_dotProduct` (using $\mathrm{diag}(2, 1/2) \in Sp(2)$ on $e_1 \otimes e_1$) and `Matrix.exists_mixedSymplectic_not_cogredient_invariant` prove that $(u(1), v(1))$ is mixed $Sp(2)$-invariant but not pure cogredient $Sp(2)$-invariant.
  - Both forms are formalized cleanly: `Papers.arxiv_2212_08630.exists_mvPolynomial_symplecticMixed_lt_iff` and `Papers.arxiv_2212_08630.span_mixedSymplecticDiagramInvariant_eq` treat the mixed action needed for $\mathrm{Hom}_{Sp(2m)}((\mathbb{R}^{2m})^{\otimes k}, (\mathbb{R}^{2m})^{\otimes l})$, while `Papers.arxiv_2212_08630.exists_mvPolynomial_symplecticCogredient_lt_iff` and `Papers.arxiv_2212_08630.span_symplecticCogredientLinearInvariant_eq` treat the pure cogredient action.

### 3. Diagram-to-matrix injectivity and spanning-set cardinality at $n = 1$ (Section 6, Theorems 6.6 and 6.8)

- **Source statement**: Theorem 6.6 (Eq. (25)) states for any $n \ge 1$ that $d_\beta \mapsto E_\beta$ defines a bijective correspondence between $(k, l)$-Brauer diagrams and a spanning set of $\mathrm{Hom}_{O(n)}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$ of size $(l+k-1)!!$ when $l+k$ is even. Theorem 6.8 makes the corresponding bijective-correspondence statement between $(k, l)$-Brauer diagrams together with $(l+k)\backslash n$-diagrams and $\{E_\beta, H_\alpha\}$ for all $n \ge 1$.
- **Discrepancy**: Spanning surjectivity of $\Phi_{k,n}^l$ and $\Psi_{k,n}^l$ holds for all $n \ge 1$, but when $n = 1$ and $l + k \ge 4$, distinct diagrams collapse to the same $1 \times 1$ scalar matrix $(1)$, so the diagram-to-matrix map is not injective and the image set has size $1 < (l+k-1)!!$ (and $1 < \binom{l+k}{1}(l+k-2)!!$ for $D_k^l(1)$). (For $Sp(2m)$ in Theorem 6.7, $n = 2m \ge 2$ automatically for all $m \ge 1$, so injectivity always holds.)
- **Formal witness & repair (`SpanningOrthogonal.lean`, `SpanningSpecialOrthogonal.lean`)**:
  - For $O(1)$ at $k = 2, l = 2$, `Papers.arxiv_2212_08630.card_range_orthogonalDiagramMatrix_one_two_two` proves that `Fintype.card (BrauerDiagramKL 2 2) = 3` while `(Set.range (orthogonalDiagramMatrix 1 2 2)).ncard = 1`.
  - For $SO(1)$ at $k = 2, l = 1$, `Papers.arxiv_2212_08630.card_image_groodDiagramMatrix_one_two_one` and `Papers.arxiv_2212_08630.card_range_groodDiagramMatrix_one_two_one` prove that `Fintype.card (BrauerGroodDiagram 2 1 1) = 3` while `(Set.range (groodDiagramMatrix 1 2 1)).ncard = 1`.
  - Under the sharp hypothesis $n \ge 2$ (or $l + k \le 2$ for $O(n)$), injectivity and exact set cardinalities hold and are proved in `Papers.arxiv_2212_08630.orthogonalDiagramMatrix_injective`, `Papers.arxiv_2212_08630.card_range_orthogonalDiagramMatrix_of_even`, `Papers.arxiv_2212_08630.sumElim_orthogonal_groodDiagramMatrix_injective`, and `Papers.arxiv_2212_08630.card_range_specialOrthogonalDiagramMatrix`.
