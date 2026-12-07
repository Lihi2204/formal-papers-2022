# `Papers/arxiv_2210_05761`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas,
propositions, theorems, corollaries, examples, and proofs of Beard, Stefan, Viator Jr., and
Welters (2022), *"Effective operators and their variational principles for discrete electrical
network problems"* (`arXiv:2210.05761v1`; published in *Journal of Mathematical Physics* **64**,
073501, 2023).

## Source & Attribution

- **Title**: *Effective operators and their variational principles for discrete electrical network problems*
- **Author(s)**: K. Beard, A. Stefan, R. Viator Jr., A. Welters
- **Copyright**: Copyright © 2022 K. Beard, A. Stefan, R. Viator Jr., A. Welters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.05761 (`arXiv:2210.05761v1`, 2022); DOI: https://doi.org/10.1063/5.0130429; *Journal of Mathematical Physics* **64**, 073501 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Carriers

- **Namespace**: Every declaration in `Papers/arxiv_2210_05761/` lives strictly inside
  `namespace Papers.arxiv_2210_05761` and is exported through
  [`Papers/arxiv_2210_05761.lean`](Papers/arxiv_2210_05761/).
- **Carriers**: Built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including
  `LinearMap.IsProj`, `ContinuousLinearMap`, `IsPositive`/`IsStrictlyPositive`,
  `UnitAddTorus (Fin d)`, `Graph α β`, `Graph.Orientation`, `Graph.Orientation.incidenceMatrix`,
  `EuclideanSpace 𝕜 T`, `WithLp 2 (H₀ × H₁)` `2 × 2` block operators (`PaperLib`), and
  finite-dimensional Moore–Penrose pseudoinverses (`PaperLib`).
- **Source notes**: Six minor printed discrepancies in `aipsamp.tex`
  (`arXiv:2210.05761v1`) are documented in [Formalization Notes](#formalization-notes) below, each
  paired with a compiling counterexample and a sharp repaired theorem.

## Formalization Notes

All six items below document minor printed discrepancies verified in
`aipsamp.tex` (`arXiv:2210.05761v1`) under the paper's stated
standing hypotheses, together with their compiling formal counterexamples and sharp repaired
theorems in `Papers/arxiv_2210_05761/`:

1. **Thomson Minimization Principle Minimizer (Theorem 9, `aipsamp.tex:356`)**
   - **Printed statement**: Given $\sigma \in \mathcal{L}(\mathcal{H})$ with $\sigma^* = \sigma \ge 0$
     and $\sigma$ invertible, the unique minimizer in
     $(J_0, (\sigma_*)^{-1} J_0) = \min_{J \in \mathcal{J}} (J_0 + J, \sigma^{-1}(J_0 + J))$
     is printed as $J = -\sigma_{22}^{-1} \sigma_{20} J_0$ using blocks of $\sigma$ rather than
     $\sigma^{-1}$.
   - **Counterexample**: [`Papers.arxiv_2210_05761.exists_thomson_printedMinimizer_counterexample`](Papers/arxiv_2210_05761/ClassicalDualZProblem.lean)
     constructs $\mathcal{H} = \mathbb{K}^3$ with coordinate triple
     $\mathcal{U} = \mathrm{span}\{e_0\}$, $\mathcal{E} = \mathrm{span}\{e_1\}$,
     $\mathcal{J} = \mathrm{span}\{e_2\}$ and invertible positive operator
     $\sigma = [[2, 1, 0], [1, 2, 1], [0, 1, 2]]$, where $\sigma_{20} = 0$ so
     $-\sigma_{22}^{-1}\sigma_{20} J_0 = 0$, yet $(\sigma^{-1})_{20} \ne 0$ and evaluation at
     $J = 0$ strictly exceeds the true minimum.
   - **Sharp repair**: Applying duality to $(\mathcal{H}, \mathcal{U}, \mathcal{J}, \mathcal{E},
     \sigma^{-1})$ yields the unique minimizer
     $J = -((\sigma^{-1})_{22})^{-1} (\sigma^{-1})_{20} J_0$
     ([`Papers.arxiv_2210_05761.inner_add_ringInverse_eq_iff`](Papers/arxiv_2210_05761/ClassicalDualZProblem.lean) and
     [`Papers.arxiv_2210_05761.re_inner_add_ringInverse_eq_iff`](Papers/arxiv_2210_05761/ClassicalDualZProblem.lean)).

2. **Loewner Positivity Kernel Inclusion Direction (Lemma 39(d), `aipsamp.tex:1594, 1600`)**
   - **Printed statement**: For finite-dimensional self-adjoint operators $X, Y$, part (d) prints
     "If $0 \le X \le Y$, then $\ker X \subseteq \ker Y$," and the proof of part (f) at line 1600
     uses this inclusion.
   - **Counterexample**: [`Papers.arxiv_2210_05761.exists_nonneg_le_not_ker_le_ker`](Papers/arxiv_2210_05761/GeneralizedBanachiewiczHodge.lean)
     constructs nonzero self-adjoint operators $X = \Gamma_K$ (orthogonal projection onto
     $\mathbb{K} e_0$) and $Y = I$ on $\mathbb{K}^2$ satisfying $0 \le X \le Y$, where
     $e_1 \in \ker X \setminus \ker Y$.
   - **Sharp repair**: Loewner order reverses kernel inclusion:
     $0 \le X \le Y \implies \ker Y \le \ker X$
     ([`Papers.arxiv_2210_05761.ker_le_ker_of_nonneg_of_le`](Papers/arxiv_2210_05761/BlockSchurVariational.lean)), and
     the finite-dimensional pseudoinverse monotonicity equivalence
     `pinv Y ≤ pinv X ↔ LinearMap.ker Y.toLinearMap = LinearMap.ker X.toLinearMap` holds cleanly
     ([`Papers.arxiv_2210_05761.pinv_le_pinv_iff_ker_eq_of_nonneg_of_le`](Papers/arxiv_2210_05761/GeneralizedBanachiewiczHodge.lean)).

3. **Upper Bound $\sigma_* \le \sigma_{00}$ in the Generalized Thomson Principle (Theorem 40, `aipsamp.tex:1626`)**
   - **Printed statement**: Under $(\sigma^+)_{22} \ge 0$, hypotheses `(a)`–`(e)` of
     Proposition 38, and $\sigma_* \ge 0$, the printed inequality states
     $0 \le [\Gamma_{\mathrm{ran}\,\sigma_*}(\sigma^+)_{00}\Gamma_{\mathrm{ran}\,\sigma_*}]^+ \le \sigma_* \le \sigma_{00}$
     without requiring $\sigma_{11} \ge 0$.
   - **Counterexample**: [`Papers.arxiv_2210_05761.exists_genThomMinPrin_upperBound_counterexample`](Papers/arxiv_2210_05761/RelaxedDualZProblem.lean)
     exhibits on $\mathbb{R}^3$ ($\mathcal{U} = \mathrm{span}\{e_0\}$,
     $\mathcal{E} = \mathrm{span}\{e_1\}$, $\mathcal{J} = \mathrm{span}\{e_2\}$) the invertible
     self-adjoint matrix $\sigma = [[0, 1, 0], [1, -1, 0], [0, 0, 1]]$, which satisfies
     $(\sigma^+)_{22} = 1 \ge 0$, `(a)`–`(e)`, and $\sigma_* = 1 \ge 0$, yet $\sigma_{00} = 0$ so
     $\neg(\sigma_* \le \sigma_{00})$.
   - **Sharp repair**: The lower bound
     `0 ≤ pinv (Γ ∘L zBlock00 hH (pinv σ) ∘L Γ) ≤ σ_*` holds unconditionally
     ([`Papers.arxiv_2210_05761.pinv_conj_zBlock00_pinv_nonneg_and_le`](Papers/arxiv_2210_05761/RelaxedDualZProblem.lean)),
     adding $0 \le \sigma_{11}$ yields the full two-sided bound
     [`Papers.arxiv_2210_05761.genThomMinPrin_twoSided_bounds`](Papers/arxiv_2210_05761/RelaxedDualZProblem.lean),
     and in Corollary 41 (`0 ≤ σ`, `aipsamp.tex:1641–1654`,
     [`Papers.arxiv_2210_05761.genThomMinPrin_of_nonneg`](Papers/arxiv_2210_05761/RelaxedDualZProblem.lean))
     $0 \le \sigma_{11}$ holds automatically.

4. **Matrix Signs of $D$ and $D^\bullet$ (Section VI.A, `aipsamp.tex:1733, 1782`)**
   - **Printed statement**: With $(Df)(e) = f(e_+) - f(e_-)$,
     $(D^\bullet f)(p) = \sum_{e_- = p} f(e) - \sum_{e_+ = p} f(e)$, and incidence matrix entries
     $a_{ij} = +1$ when $(e_j)_- = p_i$ and $-1$ when $(e_j)_+ = p_i$, the matrix equations are
     printed as $[D]_{\alpha_{P_G}}^{\alpha_{E_G}} = A_a^T$ and
     $[D^\bullet]_{\alpha_{E_G}}^{\alpha_{P_G}} = -A_a$.
   - **Counterexample**: [`Papers.arxiv_2210_05761.toMatrix_netGrad_twoNodeOrientation_ne`](Papers/arxiv_2210_05761/FiniteNetwork.lean) and
     [`Papers.arxiv_2210_05761.toMatrix_netDiv_twoNodeOrientation_ne`](Papers/arxiv_2210_05761/FiniteNetwork.lean) disprove both printed signs on
     the two-node, one-edge connected loopless network `twoNodeOrientation` (and on every loopless
     finite graph with nonempty edge set).
   - **Sharp repair**: Evaluating on the standard orthonormal bases gives
     `[D] = -A_a^T` ([`Papers.arxiv_2210_05761.toMatrix_netGrad`](Papers/arxiv_2210_05761/FiniteNetwork.lean)) and
     `[D^\bullet] = A_a` ([`Papers.arxiv_2210_05761.toMatrix_netDiv`](Papers/arxiv_2210_05761/FiniteNetwork.lean)). Because the two signs cancel,
     $D^* = -D^\bullet$ ([`Papers.arxiv_2210_05761.adjoint_netGrad`](Papers/arxiv_2210_05761/FiniteNetwork.lean)) and
     $[K_\sigma] = A_a [\sigma] A_a^T$ ([`Papers.arxiv_2210_05761.toMatrix_kirchhoffOp`](Papers/arxiv_2210_05761/FiniteNetwork.lean)) remain true.

5. **Unnormalized Component Indicators in $\ker D$ (Lemma 48, `aipsamp.tex:1828`)**
   - **Printed statement**: Lemma 48 states that the indicator functions
     $\{\chi_{P_{G_1}}, \dots, \chi_{P_{G_k}}\}$ of the connected components form an *orthonormal*
     basis of $\ker D$.
   - **Counterexample**: Since $\|\chi_{P_{G_i}}\|^2 = |P_{G_i}|$, any connected component with at
     least two vertices (hence every loopless finite graph with nonempty edge set) has
     $\|\chi_{P_{G_i}}\| > 1$, disproved generally by
     [`Papers.arxiv_2210_05761.not_orthonormal_compIndicator_of_nonempty_edgeSet`](Papers/arxiv_2210_05761/FiniteNetwork.lean) and concretely by
     [`Papers.arxiv_2210_05761.not_orthonormal_compIndicator_twoNodeGraph`](Papers/arxiv_2210_05761/FiniteNetwork.lean).
   - **Sharp repair**: $\{\chi_{P_{G_i}}\}$ forms an orthogonal basis [`Papers.arxiv_2210_05761.kerNetGradBasis`](Papers/arxiv_2210_05761/FiniteNetwork.lean),
     while the normalized vectors $|P_{G_i}|^{-1/2} \chi_{P_{G_i}}$ form an `OrthonormalBasis` of
     $\ker D$ ([`Papers.arxiv_2210_05761.kerNetGradOrthonormalBasis`](Papers/arxiv_2210_05761/FiniteNetwork.lean)).

6. **Two-Edge Counterexample Graph Definition (Section VI.C, `aipsamp.tex:2341`)**
   - **Printed statement**: In the counterexample to the converse of part (a) of the corollary on
     effective conductivity and connectedness in Section VI.C on $P_G = \{p_1, p_2, p_3\}$ and
     $E_G = \{e_1, e_2\}$, the printed endpoints are $(e_1)_- = p_1$, $(e_1)_+ = p_2$,
     $(e_2)_- = p_2$, $(e_2)_+ = p_2$, while asserting $G$ is connected ($k = 1$).
   - **Counterexample**: On those printed endpoints ([`Papers.arxiv_2210_05761.printedExampleGraph`](Papers/arxiv_2210_05761/EffectiveConductivity.lean)), $e_2$ is a self-loop
     at $p_2$ and $p_3$ is isolated, so $G$ is neither loopless
     ([`Papers.arxiv_2210_05761.not_loopless_printedExampleGraph`](Papers/arxiv_2210_05761/EffectiveConductivity.lean)) nor connected
     ([`Papers.arxiv_2210_05761.not_connected_printedExampleGraph`](Papers/arxiv_2210_05761/EffectiveConductivity.lean),
     [`Papers.arxiv_2210_05761.componentCount_printedExampleGraph_ne_one`](Papers/arxiv_2210_05761/EffectiveConductivity.lean)).
   - **Sharp repair**: Replacing $(e_2)_+ = p_2$ with $(e_2)_+ = p_3$ produces the loopless
     connected path [`Papers.arxiv_2210_05761.repairedExampleGraph`](Papers/arxiv_2210_05761/EffectiveConductivity.lean) ($0 \to 1 \to 2$), where $\sigma = \chi_{e_2} I \ge 0$
     achieves $\sigma_{\mathrm{eff}}(p_1, p_2) = 0$
     ([`Papers.arxiv_2210_05761.repairedExample_effectiveConductivity_eq_zero`](Papers/arxiv_2210_05761/EffectiveConductivity.lean)).

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| [`VectorSpaceZProblem.lean`](Papers/arxiv_2210_05761/VectorSpaceZProblem.lean) | Appendix A | Abstract vector-space `Z`-problem, ternary direct-sum blocks, `D_*(σ)`, Schur-complement formula, and TFAE existence/uniqueness/automatic linearity |
| [`HilbertZProblem.lean`](Papers/arxiv_2210_05761/HilbertZProblem.lean) | Sec. I & App. A | Orthogonal triples `H = U ⊕⊥ E ⊕⊥ J`, `3 × 3` and `2 × 2` Hilbert blocks, upper-left compression, finite-dim TFAE characterization, and witnesses |
| [`BlockSchurVariational.lean`](Papers/arxiv_2210_05761/BlockSchurVariational.lean) | Sec. II–IV | Aitken & Banachiewicz formulas, Schur minimization, block-positivity kernel/range inclusions, Moore–Penrose API, UDL framework, and `genSchurComp11` |
| [`GeneralizedBanachiewiczHodge.lean`](Papers/arxiv_2210_05761/GeneralizedBanachiewiczHodge.lean) | Sec. V.B & App. B | Generalized Banachiewicz formula + sharpness witnesses, Loewner pseudoinverse monotonicity + Lemma 39(d) counterexample, abstract Hodge decompositions |
| [`ContinuumPeriodicL2.lean`](Papers/arxiv_2210_05761/ContinuumPeriodicL2.lean) | Sec. I & I.A (pt. 1) | Periodic `L²` vector-field space `[L²_#(Ω)]^d` on `UnitAddTorus (Fin d)`, `RCLike`-to-`ℂ` Fourier bridge, Parseval identity, and real-symmetric mode reconstruction |
| [`ContinuumPeriodicConductivity.lean`](Papers/arxiv_2210_05761/ContinuumPeriodicConductivity.lean) | Sec. I & I.A (pt. 2) | Cell average `continuumVecAvg`, Fourier-Helmholtz Hodge triple `U ⊕⊥ E ⊕⊥ J`, infinite-dimensionality, and effective conductivity equivalence |
| [`ClassicalZProblem.lean`](Papers/arxiv_2210_05761/ClassicalZProblem.lean) | Sec. II–III | Direct classical Hilbert `Z`-problem, Schur effective operator, Dirichlet minimization principle, positivity/invertibility transfer, and `(H1) → (H2) → (H3)` |
| [`RelaxedZProblem.lean`](Papers/arxiv_2210_05761/RelaxedZProblem.lean) | Sec. V.A | Finite-dimensional relaxed `Z`-problem, `relaxedEffectiveOp`, complete solvability/uniqueness criteria, and generalized Dirichlet minimization |
| [`ClassicalDualZProblem.lean`](Papers/arxiv_2210_05761/ClassicalDualZProblem.lean) | Sec. II | Dual classical `Z`-problem, Thomson minimization principle (+ `aipsamp.tex:356` minimizer disproof & repair), Voigt–Reuss bounds, and `L²` specialization |
| [`RelaxedDualZProblem.lean`](Papers/arxiv_2210_05761/RelaxedDualZProblem.lean) | Sec. V.B | Generalized dual `Z`-problem, `(σ⁺)_{*'} = (σ_*)⁺` + sharpness witness, generalized Thomson principle (+ `aipsamp.tex:1626` upper-bound counterexample & repair) |
| [`FiniteNetwork.lean`](Papers/arxiv_2210_05761/FiniteNetwork.lean) | Sec. VI & VI.A | Finite multigraph `EuclideanSpace` spaces, `netGrad`/`netDiv`, adjoints, Kirchhoff operator `K_σ`, Lemma 48 and $D$/$D^\bullet$ matrix-sign disproofs & repairs |
| [`DirichletToNeumann.lean`](Papers/arxiv_2210_05761/DirichletToNeumann.lean) | Sec. VI.B | Boundary/interior partitions, restriction & zero-extension, discrete Dirichlet problem, DtN map `Λ_σ`, Dirichlet Hodge decomposition, and lift `Λ_σ = Π^* σ_* Π` |
| [`EffectiveConductivity.lean`](Papers/arxiv_2210_05761/EffectiveConductivity.lean) | Sec. VI.C | Effective conductivity `σ_eff` & resistance `r_eff`, dipole Hodge triple, connectedness criteria, `aipsamp.tex:2341` counterexample & repair, rank-one DtN formula |
| [`PeriodicLattice.lean`](Papers/arxiv_2210_05761/PeriodicLattice.lean) | Sec. VI.D (pt. 1) | Period lattice `τℤᵈ`, Cartesian digraph, primitive unit cells, periodic node/edge Hilbert spaces, unitary extension/restriction equivalences, delta bases |
| [`PeriodicLatticeHodge.lean`](Papers/arxiv_2210_05761/PeriodicLatticeHodge.lean) | Sec. VI.D (pt. 2) | Full & periodic lattice `D`/`D^•`, adjointness, edge cell average `perEdgeAvg`, Hodge triple `U ⊕⊥ E ⊕⊥ J`, and `(2, 2)` witness |
| [`PeriodicConductivity.lean`](Papers/arxiv_2210_05761/PeriodicConductivity.lean) | Sec. VI.D (pt. 3) | Lattice `Z`-problem, `σ_eff = σ_*`, kernel existence criterion (`V`, `W`), and `2 × 2` strictness/non-existence witnesses |
| [`PeriodicDirichletZProblem.lean`](Papers/arxiv_2210_05761/PeriodicDirichletZProblem.lean) | Sec. VI.D (pt. 4) | Periodic Dirichlet Hodge decomposition `U_# ⊕⊥ E_# ⊕⊥ J_#` and effective-operator compression `σ_* = Γ₀ σ_{*_#} Γ₀|_{U}` |
