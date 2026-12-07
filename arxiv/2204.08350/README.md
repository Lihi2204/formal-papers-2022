# Dynamical Systems Defined on Simplicial Complexes (`arXiv:2204.08350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Eddie Nijholt and Lee DeVille, *"Dynamical systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces"* (`arXiv:2204.08350v1`), built on Mathlib, TauCeti, and PaperLib (`AbstractSimplicialComplex`, Hodge decomposition `K.HilbertChain d` / `K.harmonicSubspace`, `K.oneSkeleton`, and Moore–Penrose pseudoinverses).

## Formalization Notes

The notes below record statement discrepancies found in the compiled LaTeX source (`dssc.tex`, `arXiv:2204.08350v1`) while formalizing Nijholt and DeVille, *"Dynamical systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces"*, together with compiling counterexamples on genuine carriers and the amended theorems proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Down-coupling bijection formula in  (`dssc.tex:355`)

- **Printed claim (`dssc.tex:355`)**:
  > Similarly, there is a one-to-one correspondence between the equivalence classes of $\sim^\downarrow_{d-1}$ and distinct maps of the form $G^\downarrow_d = B_d^\intercal F^\downarrow_d B_d^\intercal$, and the bijection is realized by the map $[F^\downarrow_d] \mapsto B_d^\intercal F^\downarrow_d B_d^\intercal$.
- **Note**:
  Both the domain/codomain types and the equivalence relation fail when the rightmost factor is written as $B_d^\intercal$ instead of $B_d$. First, $B_d \colon C_d(X) \to C_{d-1}(X)$ and $B_d^\intercal \colon C_{d-1}(X) \to C_d(X)$, so $B_d^\intercal F^\downarrow_d B_d^\intercal$ is only composable as a map on $C_d(X)$ when $C_d(X)$ and $C_{d-1}(X)$ are artificially identified (which already fails whenever $|X_d| \neq |X_{d-1}|$). Even on a complex with $|X_d| = |X_{d-1}|$, replacing $B_d$ by $B_d^\intercal$ makes the assignment non-well-defined on $\sim^\downarrow_{d-1}$ equivalence classes, because $Q_{d-1} A Q_{d-1} = Q_{d-1} B Q_{d-1}$ ensures $B_d^\intercal A B_d = B_d^\intercal B B_d$ (since $\mathrm{im}(B_d) = \mathrm{im}(Q_{d-1})$) rather than invariance when pre-composing with $B_d^\intercal \colon C_{d-1}(X) \to C_d(X)$.
- **Counterexample (`Papers/arxiv_2204_08350/Equivalences.lean`)**:
  - `cycleThreeChainEquiv` identifies $\mathscr{H}_1(C_3) \simeq_{\mathrm{li}} \mathscr{H}_0(C_3)$ on the 3-cycle $C_3 = \mathrm{standardSuccSimplexBoundary}\,1$ (3 vertices, 3 edges).
  - `lem_one_to_one_typo_counterexample` constructs smooth (`ContDiff ℝ ⊤`) operators $A = 0$ and $B = \langle s, \cdot \rangle\,e_{v_0}$ (where $s = e_{v_0} + e_{v_1} + e_{v_2} \in \ker B_1^\intercal = \mathrm{im}(Q_0)^\perp$) satisfying `DownEquiv C₃ 0 A B` and `downCoupling C₃ 1 A = downCoupling C₃ 1 B`, yet `(adjoint (boundaryDown C₃ 1)) ∘ A ∘ cycleThreeChainEquiv ∘ (adjoint (boundaryDown C₃ 1)) ≠ (adjoint (boundaryDown C₃ 1)) ∘ B ∘ cycleThreeChainEquiv ∘ (adjoint (boundaryDown C₃ 1))`.
- **Amended formalization (`Papers/arxiv_2204_08350/Equivalences.lean`)**:
  - Using the paper's actual definition $G^\downarrow_d = B_d^\intercal \circ F^\downarrow_d \circ B_d$ (`dssc.tex:274, 282`), `downCoupling_eq_iff`, `downCoupling_succ_eq_iff`, `downCouplingEquiv`, and `smoothDownCouplingEquiv` prove the exact bijection between $\sim^\downarrow_{d-1}$ equivalence classes on `PrevHilbertChain d` and realized down-coupling operators `Set.range (downCoupling K d)`.

### 2. Row-vs-column orientation of $M^{-1}$ in Appendix B Lorenz–Sel'kov realization (`dssc.tex:1807–1826`)

- **Printed claim (`dssc.tex:1807–1826`)**:
  On the diamond complex (`diamondComplex`, 4 vertices, 5 edges, 2 triangles), `dssc.tex:1807–1826` defines $M^{-1}$ by stacking the first three rows of $B_1$ (forming a basis of $\mathrm{im}(B_1^\intercal)$) and the two columns of $B_2$ (forming a basis of $\mathrm{im}(B_2)$) as the **rows** of $M^{-1}$ (`lsPrintedMinv`), and defines $M$ as its inverse (`lsPrintedM`) and $G(x) = M^{-1} H(Mx)$ for the $(3,2,5)$ Lorenz–Sel'kov block vector field $H$ (`dssc.tex:1803`).
- **Note**:
  Because `dssc.tex:1807` states that "$M^{-1}$ [is] the $5 \times 5$ matrix that sends the standard basis to these five vectors", those five basis vectors must form the **columns** of $M^{-1}$, not its rows. With the printed row-stacked matrix $M^{-1}$ (`lsPrintedMinv`), $B_1 G(x) = B_1 M^{-1} H(Mx)$ depends on coordinates $(\xi, \eta)$ in the $B_2$-block (or fails to annihilate $\mathrm{im}(B_2)$ variations of $x$), so $G(x) = M^{-1} H(Mx)$ cannot equal `simplicialCoupling diamondComplex 1 fDown fUp` $= B_1^\intercal F_1^\downarrow(B_1 x) + B_2 F_1^\uparrow(B_2^\intercal x)$ for *any* maps $F_1^\downarrow, F_1^\uparrow$.
- **Counterexamples (`Papers/arxiv_2204_08350/Examples.lean`)**:
  - `lorenzSelkov_printed_not_simplicialCoupling` proves at the plotted parameters $(\sigma, \rho, \beta, a, b) = (10, 28, 8/3, 1/10, 3/2)$ that the printed map `lsPrintedVectorField` satisfies `¬ ∃ fDown fUp, lsPrintedVectorField 10 28 (8 / 3) (1 / 10) (3 / 2) = simplicialCoupling diamondComplex 1 fDown fUp` (by testing along $x \in \mathrm{im}(B_2) \subseteq \ker(B_1)$, where any genuine simplicial coupling must preserve $B_1 G$).
  - `lorenzClassicalSelkov_printed_not_simplicialCoupling` proves the same non-realizability for the classical Lorenz third component $xy - \beta z$ (`lsPrintedClassicalVectorField`).
- **Amended formalization (`Papers/arxiv_2204_08350/Examples.lean`)**:
  - Transposing both matrices (`lsTransposedMinv := lsPrintedMinv.transpose`, `lsTransposedM := lsPrintedM.transpose`) places the three rows of $B_1$ and two columns of $B_2$ into the columns of $M^{-1}$ (`lsTransposedMinv_basis_spec`).
  - `lsTransposedGeneral_realization`, `lorenzSelkov_transposed_realization`, and `lorenzClassicalSelkov_transposed_realization` prove for **all** parameters $(\sigma, \rho, \beta, a, b) \in \mathbb{R}^5$ that the conjugated vector field is realized identically by `simplicialCoupling diamondComplex 1 fDown fUp` with explicit $C^\infty$ Moore–Penrose coupling maps `fDown` and `fUp`.

## Source & Attribution

- **Title**: *Dynamical systems defined on simplicial complexes: symmetries, conjugacies, and invariant subspaces*
- **Author(s)**: Eddie Nijholt, Lee DeVille
- **Copyright**: Copyright © 2022 Eddie Nijholt, Lee DeVille (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.08350 (`arXiv:2204.08350v1`); DOI: https://doi.org/10.1063/5.0093842; Published (math.DS, DOI 10.1063/5.0093842)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and concrete simplicial complex examples from `dssc.tex` (`arXiv:2204.08350v1`, Sections 1–7 and Appendices A–B, including the TikZ vertex-labelling diagram ) are formalized inside `namespace Papers.arxiv_2204_08350`. Numerical ODE trajectory plots ( and , whose figure files are absent from the preprint source archive) are outside scope as numerical simulations, whereas both Appendix B ODE vector fields (for Lorenz–Sel'kov, covering both the printed `xy - \beta x` and classical `xy - \beta z` third components) and their simplicial coupling realizations are formalized.
- **Statement discrepancies**: Two printed formula/matrix discrepancies in `arXiv:2204.08350v1` ( and the Appendix B Lorenz–Sel'kov matrix $M^{-1}$) are shown not to hold as stated via counterexample and proved in amended form; see `## Formalization Notes`.

## Module Map

Root umbrella: [`Papers.arxiv_2204_08350`](Papers/arxiv_2204_08350/).

1. [`Model.lean`](Papers/arxiv_2204_08350/Model.lean) — Simplicial complexes, upper/lower adjacency, incidence signs, boundary operators `boundaryUp`/`boundaryDown`, componentwise/odd maps, coupling operators `upCoupling`/`downCoupling`/`simplicialCoupling`, ODE flows, and the orthogonal triple decomposition.
2. [`Equivalences.lean`](Papers/arxiv_2204_08350/Equivalences.lean) — Equivalence relations `UpEquiv`/`DownEquiv`/`DownEquivPrev`, canonical representatives, quotient bijections (`upCouplingEquiv`, `downCouplingEquiv`, `smoothUpCouplingEquiv`, `smoothDownCouplingEquiv`), subspace reductions, `diamondComplex` and `C₃`, and the  counterexample (`lem_one_to_one_typo_counterexample`).
3. [`Realization.lean`](Papers/arxiv_2204_08350/Realization.lean) — Moore–Penrose pseudoinverses, subspace-independent realizations, direct-sum realization, `(α, β, n)`-vector fields, and conjugacy classification.
4. [`LaplacianConjugacy.lean`](Papers/arxiv_2204_08350/LaplacianConjugacy.lean) — Semiconjugacies and ODE trajectory transport between simplicial couplings and Hodge-Laplacian systems, plus positivity and invertibility of restricted Hodge Laplacians.
5. [`SpectralStability.lean`](Papers/arxiv_2204_08350/SpectralStability.lean) — Sylvester's law of inertia, preservation of equilibria and eigenvalue signatures under positive-definite symmetric pre-/post-multiplication, diagonal Jacobian symmetry for componentwise couplings, acyclic stability equivalence, and `diamondComplex` stability witnesses.
6. [`Exactness.lean`](Papers/arxiv_2204_08350/Exactness.lean) — Coordinate Jacobian matrices (`JF`), Poincaré's lemma relating `HasGradientAt` to symmetric Fréchet derivatives, and exactness equivalence for `simplicialCoupling` and its canonical representatives (`Section 4c`).
7. [`Orientations.lean`](Papers/arxiv_2204_08350/Orientations.lean) — Vertex relabellings, simplex sorting permutations and signs (`simplexSign`, ), diagonal sign operators, coordinate parity characterizations, relabelled coupling conjugacy, vertex-coupling invariance, and `diamondComplex` / `Fin 8` computations.
8. [`Symmetries.lean`](Papers/arxiv_2204_08350/Symmetries.lean) — Simplicial symmetry group `symmGroup`, orientation-sign cocycle identity, unsigned and signed chain representations, boundary/adjoint commutation, coupling equivariance, and `diamondComplex` symmetry examples.
9. [`Colorings.lean`](Papers/arxiv_2204_08350/Colorings.lean) — Partitioned odd componentwise maps, conjugate invariant subspaces, anti-colorings (`ColorBasis`, `IsAntiColoring`), induced up/down colorings, color boundary/coboundary operators, up/down-balanced colorings, and filtered color vectors.
10. [`AntiSynchrony.lean`](Papers/arxiv_2204_08350/AntiSynchrony.lean) — Anti-synchrony subspaces `antiSynchronySubspace` (`Δ_{K_d}`), converse coordinate realization, balancedness criteria, and the invariance classification theorem.
11. [`AntiSynchronyExamples.lean`](Papers/arxiv_2204_08350/AntiSynchronyExamples.lean) — Concrete anti-synchrony classifications on `diamondComplex` and graph node synchrony on `K.oneSkeleton`.
12. [`Examples.lean`](Papers/arxiv_2204_08350/Examples.lean) — Appendix B concrete realizations: the Guckenheimer–Holmes `(3, 0, 4)`-cycle on `tetrahedronComplex` (`(⊤ : AbstractSimplicialComplex (Fin 4))`) and the Lorenz–Sel'kov `(3, 2, 5)`-system on `diamondComplex`, together with the `lsPrintedMinv` counterexamples and transposed repair.
