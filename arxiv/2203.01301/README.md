# Frames of iterations and vector-valued model spaces

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Frames of iterations and vector-valued model spaces* by Carlos
Cabrelli, Ursula Molter, and Daniel Suárez (`arXiv:2203.01301v3`).

## Source & Attribution

- **Title**: *Frames of iterations and vector-valued model spaces*
- **Author(s)**: Carlos Cabrelli, Ursula Molter, Daniel Suárez
- **Copyright**: Copyright © 2022 Carlos Cabrelli, Ursula Molter, Daniel Suárez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01301 (`arXiv:2203.01301v3`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples,
remarks, and the proved partial results on Conjecture 2.14 in `arXiv:2203.01301v3` (`main.tex`),
including densely defined matrix Toeplitz and multiplication operators ($T_G$ on $D_G$ and $M_G$ on
$(L^\infty)^k$), unconditional proofs of the cited Sz.-Nagy–Foiaș vector-to-scalar commutant lifting
step on $K_\Theta$, the Fuhrmann–Vasyunin Matrix Corona Theorem (derived from Carleson's scalar
Corona theorem), Helson's measurable range-function bijection and projection representation of doubly
invariant subspaces in $(L^2)^m$, and Kadison's measurable unitary diagonalization of $L^\infty$
projection matrices. Conjecture 2.14 (`UnilateralFrameNumberConjecture` /
`UnilateralFrameNumberConjectureFor`) is stated as a named `Prop` definition, with its proved
lower bound (Proposition 2.13), block-diagonal reduction repair (Remark 2.15), interpolating
Blaschke determinant case (Example 2.16), and finite Blaschke $\times$ interpolating Blaschke
determinant case formalized as theorems, together with joint non-vacuity witnesses for all custom
predicates. A supplementary sharp characterization for the $\langle f, g \rangle = 0$ case of
Example 2.11 and a mathematical clarification (with compiling counterexample and sharp repair) for
Remark 2.15 are recorded below under [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** None assumed as hypotheses; the
  paper's own open Conjecture 2.14 (`Papers.arxiv_2203_01301.UnilateralFrameNumberConjecture` and
  `Papers.arxiv_2203_01301.UnilateralFrameNumberConjectureFor` in
  `Papers/arxiv_2203_01301/Defs.lean`) is formalized as a named `Prop` definition with unconditional
  proofs of its lower bound (Proposition 2.13), interpolating Blaschke determinant case
  (Example 2.16), and finite-times-interpolating Blaschke determinant case.

## Formalization Notes

1. **Example 2.11 (`exx3`, `main.tex:733–734`, `arXiv:2203.01301v3`) — supplementary sharp
   characterization for rank-1 operators with $\langle f, g \rangle = 0$**:
   - *Context in `arXiv:2203.01301v3`*: In the staged v3 manuscript (`main.tex:733–734`), the
     authors already commented out an earlier draft remark stating that if $|\langle f, g \rangle| = 0$,
     then $\{T^n x_j : n \in \mathbb{N}_0, j \in J\}$ is a frame if and only if
     $\{x_j : j \in J\}$ is a frame. All active claims of Example 2.11 in v3
     ($|\langle f, g \rangle| \ge 1$ yields no orbit frame, and $|\langle f, g \rangle| < 1$
     preserves frames with $\vartheta_+(T) \le \# J$) are formalized directly.
   - *Supplementary characterization*: Because $T^1 x = \langle x, g \rangle f$ (the $n = 1$ term
     $|\langle f, g \rangle|^0 = 1$ in the displayed series on `main.tex:729–730`), the orbit sum
     when $\langle f, g \rangle = 0$ is
     $\sum_{n \ge 0} |\langle h, T^n x \rangle|^2 = |\langle h, x \rangle|^2 + |\langle x, g \rangle|^2 |\langle h, f \rangle|^2$.
     When some generator satisfies $\langle x_j, g \rangle \ne 0$, the extra term contributes along
     $f$; for instance, on $\mathbb{C}^2$ with $f = e_0$, $g = e_1$, and $x_0 = e_1$,
     $\{T^n x_0 : n \ge 0\} = \{e_1, e_0, 0, \dots\}$ is a Parseval frame with $\vartheta_+(T) = 1$,
     whereas $\{x_0\} = \{e_1\}$ is not a frame
     (`Papers.arxiv_2203_01301.rankOneCLM_inner_eq_zero_orbit_frame_not_generator_frame`).
   - *Formalized results*: As supplementary results for the $\langle f, g \rangle = 0$ case,
     `Papers.arxiv_2203_01301.unilateralOrbit_rankOneCLM_isHilbertFrame_iff_of_inner_eq_zero`
     proves the exact characterization with the additional $(\sum_j |\langle g, x_j \rangle|^2)|\langle f, h \rangle|^2$
     lower-bound term, `Papers.arxiv_2203_01301.unilateralOrbit_rankOneCLM_isHilbertFrame_iff_of_forall_inner_eq_zero`
     recovers the literal equivalence whenever $x_j \perp g$ for all $j$, and
     `Papers.arxiv_2203_01301.unilateralFrameNumber_rankOneCLM_eq_some_top` confirms
     $\vartheta_+(T) = \infty$ on any infinite-dimensional separable Hilbert space when
     $|\langle f, g \rangle| < 1$.

2. **Remark 2.15 (`main.tex:836–864`, `arXiv:2203.01301v3`) — block-diagonal reduction of rigid
   matrices**:
   - *Compiled statement*: For a rigid matrix $\Theta \in (H^\infty)^{m \times m}$ with common
     initial space $E \subset \mathbb{C}^m$ of dimension $m_1 < m$, the paper chooses a constant
     unitary $V \in \mathbb{C}^{m \times m}$ mapping $\mathbb{C}^{m_1} \times \{0\}^{m-m_1}$ onto
     $E$ and $\{0\}^{m_1} \times \mathbb{C}^{m-m_1}$ onto $E^\perp$, and concludes that
     $\Theta V = \mathrm{diag}(\Theta_1, 0)$ with $\Theta_1 \in (H^\infty)^{m_1 \times m_1}$ inner.
   - *Clarification and counterexample*: Right-multiplication by $V$ annihilates the last $m - m_1$
     columns, producing an $m \times m_1$ isometric (rectangular inner) block
     $[\widetilde{\Theta}_1 \;\; 0]$, while the final space $\mathrm{Ran}\,\Theta(e^{it}) \subset \mathbb{C}^m$
     can vary with $e^{it} \in \mathbb{T}$. Taking $m = 2$ and
     $\Theta(z) = \begin{bmatrix} z/\sqrt{2} & 0 \\ 1/\sqrt{2} & 0 \end{bmatrix}$ gives a rigid
     matrix with $K_\Theta \ne \{0\}$ admitting no constant invertible $W, V \in \mathbb{C}^{2 \times 2}$
     and $\Theta_1 \in (H^\infty)^{1 \times 1}$ such that $W \Theta V = \mathrm{diag}(\Theta_1, 0)$
     (`Papers.arxiv_2203_01301.isRigidMatrix_counterexampleRigidMatrix`,
     `Papers.arxiv_2203_01301.vecModelSpace_counterexampleRigidMatrix_ne_bot`,
     `Papers.arxiv_2203_01301.not_exists_two_sided_invertible_counterexampleRigidMatrix_eq_blockDiag`).
   - *Sharp repair*: `Papers.arxiv_2203_01301.exists_unitary_mul_rigidMatrix_eq_isometric_cols`
     proves the general isometric-column reduction $\Theta V = [\widetilde{\Theta}_1 \;\; 0]$ for
     every rigid matrix, and `Papers.arxiv_2203_01301.char_pos_block_extension` proves the
     paper's block-diagonal extension $F = \mathrm{diag}(F_1, I_{m - m_1})$ whenever $\Theta$ has
     the block-diagonal form $\mathrm{diag}(\Theta_1, 0) V$.

## Module Map

All declarations live in `namespace Papers.arxiv_2203_01301` and are re-exported by
`Papers/arxiv_2203_01301.lean`:

| Module | Paper Section | Main Results Formalized |
| --- | --- | --- |
| `Papers/arxiv_2203_01301/Defs.lean` | Sections 2–3 | Canonical carriers ($H^2(\mathbb{T}, \ell^2(J))$, $L^2(\mathbb{T}, \ell^2(J))$, $(H^\infty)^{m \times k}$, $\mathcal{M}(H^\infty)$, Toeplitz & multiplication operators, rigid/inner matrices, $K_\Theta$, $\vartheta_\pm$, Conjecture 2.14, measurable range functions) |
| `Papers/arxiv_2203_01301/UnilateralOrbits.lean` | Section 2 | Theorem 2.1 (`thebeginnig`), Proposition 2.2 (`prop`), Corollary 2.3 (`coro1`) |
| `Papers/arxiv_2203_01301/ModelSpaceToeplitz.lean` | Subsection 2.1 (Part 1) | Rigid matrix Toeplitz algebra, density of $(H^\infty)^m \cap K_\Theta$, commutant lifting on $K_\Theta$, Lemma 2.4 (`Don`, `sarasony`), equation `(2.5)` (`bess2-frame`), Lemma 2.5 (`tujess`) |
| `Papers/arxiv_2203_01301/MatrixCoronaFrame.lean` | Subsection 2.1 (Part 2) | Theorem 2.6 (`matrixcorona`, Fuhrmann–Vasyunin), Proposition 2.7 (`manyy`), Theorem 2.8 (`coronaframe`), Example 2.9 (`exx1`), Example 2.10 (`exx2`) |
| `Papers/arxiv_2203_01301/UnilateralFrameNumber.lean` | Subsection 2.2 | Frame-number invariance, Example 2.11 (`exx3`), Remark 2.12, Gelfand criterion `(2.7)` (`maxcoro`), Proposition 2.13 (`postt`), Conjecture 2.14 (`unifn`, `(2.8)` / `framechu`), Remark 2.15 block-diagonal extension, Example 2.16 (interpolating Blaschke determinant) |
| `Papers/arxiv_2203_01301/FrameNumberErrata.lean` | Subsection 2.2 | Full `Option ℕ∞` frame-number invariance, supplementary $\langle f, g \rangle = 0$ characterization for Example 2.11, and compiling counterexample and sharp isometric-column repair for Remark 2.15 |
| `Papers/arxiv_2203_01301/OperatorDomains.lean` | Subsections 2.1 & 3.1 | Densely defined matrix Toeplitz ($T_G$ on $D_G$) and multiplication ($M_G$ on $(L^\infty)^k$) operators, formal adjoints, boundedness iff $L^\infty$, domain bridges, Example 2.10 generator formula, and Example 2.9 uniqueness/minimality equivalences |
| `Papers/arxiv_2203_01301/ConjectureExtensions.lean` | Subsections 2.2 & 3 | Finite Blaschke $\times$ interpolating Blaschke determinant case of Conjecture 2.14 / Example 2.16, infinite-dimensional rank-1 frame number $\vartheta_+(T) = \infty$, Remark 2.12 necessity for Example 2.10, full `Option ℕ∞` companions, and joint non-vacuity witnesses |
| `Papers/arxiv_2203_01301/BilateralOrbits.lean` | Section 3 (Part 1) | Theorem 3.1 (`genedoubly`), range functions & Helson's projection representation, equations `(3.1)`–`(3.2)`, Lemma 3.2 (`biDon`, `bisarasony`) |
| `Papers/arxiv_2203_01301/BilateralFrameNumber.lean` | Section 3 (Part 2) | Proposition 3.3 (`bimanyy`), Theorem 3.4 (`2coronaframe`), single-orbit Bessel corollary, Kadison's measurable unitary diagonalization, Theorem 3.5 (`minimum-double`, bilateral frame number) |
| `Papers/arxiv_2203_01301/BilateralRangeFunctions.lean` | Section 3 | Helson's measurable range-function bijection and a.e. uniqueness, pointwise projection formula $(P_{\mathfrak{M}_{\mathcal{J}}} f)(t) = P_{\mathcal{J}(t)} f(t)$, and full `Option ℕ∞` Theorem 3.5 (`minimum-double`) |
