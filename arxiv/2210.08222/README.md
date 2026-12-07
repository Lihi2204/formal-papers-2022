# Formalization of *The role of shape operator in gauge theories* (`arXiv:2210.08222`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies identified while formalizing Zatloukal and Vedl, *The role of shape operator in gauge theories* (`arXiv:2210.08222`, DOI `10.1142/S0219887824502712`, `ShapeOp.tex`, dated `2022-10-15`), together with compiling counterexamples and amended statements proved under standard Lean axioms.

### 1. Uniqueness conditions for the Cartan-type unitary factorization (Section 3, Eqs. (15)–(16))

- **Source location**: `ShapeOp.tex`, Section 3, lines 273–275 (p. 4).
- **Source statement**: The text cites the Cartan decomposition to assert that any unitary matrix $U \in U(N)$ can be uniquely decomposed as a product of unitaries $U = U_1 U_2$ satisfying $U_2 R_0 = R_0 U_2$ and $U_1 R_0 = R_0 U_1^\dagger$, where $R_0 = \mathrm{diag}(I_n, -I_{N-n})$.
- **Note**: As purely algebraic unitary conditions without positivity or regularity hypotheses, uniqueness fails in two respects:
  1. Without a positivity condition on the $n \times n$ and $(N-n) \times (N-n)$ diagonal blocks of $U_1$, uniqueness already fails at $U = I$ whenever $n \ge 1$ or $N - n \ge 1$, since both $(U_1, U_2) = (I, I)$ and $(U_1, U_2) = (-I, -I)$ satisfy all stated relations.
  2. Even when both diagonal blocks of $U_1$ are required to be positive semidefinite, uniqueness still fails when the upper-left $n \times n$ block of $U$ is singular: for $n = 1$ and $N = 2$, the matrix $U = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in U(2)$ admits the continuum of distinct factorizations
     $$U_1(\theta) = \begin{pmatrix} 0 & e^{i\theta} \\ -e^{-i\theta} & 0 \end{pmatrix}, \qquad U_2(\theta) = \begin{pmatrix} e^{i\theta} & 0 \\ 0 & e^{-i\theta} \end{pmatrix} \qquad (\theta \in \mathbb{R}),$$
     whose diagonal blocks in $U_1(\theta)$ are $0$ (hence positive semidefinite).
- **Sharp formulation and formal verification (`Papers/arxiv_2210_08222/ShapeGauge.lean`)**:
  - Counterexamples: `Papers.arxiv_2210_08222.YangMills.cartan_unitary_not_unique` (for $U = I$) and `Papers.arxiv_2210_08222.YangMills.cartan_unitary_posSemidef_not_unique` (for $U = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$).
  - Amended theorem: `Papers.arxiv_2210_08222.YangMills.cartan_decomposition_existsUnique` proves that whenever $U \in U(n + m)$ has an invertible upper-left $n \times n$ block (which implies invertibility of its lower-right $m \times m$ block), there exists a unique factorization $U = U_1 U_2$ in $U(n+m)$ with $U_2 R_0 = R_0 U_2$, $U_1 R_0 = R_0 U_1^\dagger$, and positive-semidefinite (in fact positive-definite) $n \times n$ and $m \times m$ diagonal blocks of $U_1$, constructed via polar decomposition.

### 2. Missing $(r + 1)$ phase scaling in the Appendix A stacked Darboux frame (Appendix A, Eqs. (A3)–(A6))

- **Source location**: `ShapeOp.tex`, Appendix A, lines 564–593 (Eqs. (A3)–(A6)).
- **Source statement**: For a local Darboux representation $A = \sum_{k=0}^r \pi_k\,d\phi_k$ with $|\pi_k| \le 1$, the appendix defines the $2(r+1)$-component frame
  $$V = \frac{1}{\sqrt{r + 1}} \begin{pmatrix} V_0 \\ \vdots \\ V_r \end{pmatrix}, \qquad V_k = \begin{pmatrix} e^{i\alpha_k}\cos\rho_k \\ e^{i\beta_k}\sin\rho_k \end{pmatrix},$$
  and asks each two-component block to satisfy $\cos^2\rho_k\,d\alpha_k + \sin^2\rho_k\,d\beta_k = \pi_k\,d\phi_k$ (solved, for instance, by $\alpha_k = -\beta_k = \phi_k$, $\rho_k = \frac{1}{2}\arccos\pi_k$).
- **Note**: Because $V$ includes the normalization prefactor $\frac{1}{\sqrt{r+1}}$, its induced gauge potential averages the contributions of the $r + 1$ blocks:
  $$-i V^\dagger \partial_\mu V = \frac{1}{r + 1} \sum_{k=0}^r \left(\cos^2\rho_k\,\partial_\mu\alpha_k + \sin^2\rho_k\,\partial_\mu\beta_k\right).$$
  Hence, whenever $r \ge 1$ (including $r = 1$, $N = 4$ in four-dimensional spacetime), the unscaled Eq. (A5)–(A6) choice produces $\frac{1}{r+1} A_\mu$ instead of $A_\mu$. For instance, in 4D with $A = \frac{1}{2}x_0\,dx_1 + \frac{1}{2}x_2\,dx_3$ at $x = (1, 0, 1, 0)$, the unscaled construction yields $-i V^\dagger \partial_1 V = \frac{1}{4} \ne \frac{1}{2} = A_1(x)$.
- **Amended formulation and formal verification (`Papers/arxiv_2210_08222/MonopoleDarboux.lean`, `Papers/arxiv_2210_08222/UniversalConnection.lean`)**:
  - Exact stacked potential identity and counterexample: `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_potOfFrame` and `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_unscaled_counterexample`.
  - Repaired construction: scaling $\alpha_k = -\beta_k = (r + 1)\phi_k$ (and, for arbitrary $C^3$ nondegenerate $1$-forms in local Darboux–Poincaré form $A_\mu = \sum_{k=0}^r q_k \partial_\mu p_k + \partial_\mu\chi$ with $|q_k| < 1$, setting $\alpha_k = (r+1)p_k + \chi$ and $\beta_k = -(r+1)p_k + \chi$) restores $-i V^\dagger \partial_\mu V = A_\mu$ exactly while realizing non-decomposable 4D fields with $F \wedge F \ne 0$: see `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_potOfFrame_repaired`, `Papers.arxiv_2210_08222.Examples.darbouxStackedFrame_four_nondecomposable_witness`, `Papers.arxiv_2210_08222.UniversalConnection.exists_local_darboux_frame_of_nondegenerate`, and `Papers.arxiv_2210_08222.UniversalConnection.exists_local_four_frame_on_spacetime`.

## Source & Attribution

- **Title**: *The role of shape operator in gauge theories*
- **Author(s)**: Vaclav Zatloukal, Simon Vedl
- **Copyright**: Copyright © 2022 Vaclav Zatloukal, Simon Vedl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.08222 (`arXiv:2210.08222v1`, publication date 2022-10-15ShapeOp.tex`); DOI: https://doi.org/10.1142/S0219887824502712; Published (math-ph, DOI 10.1142/S0219887824502712)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, constructions, equations, and proofs of Zatloukal and Vedl (`ShapeOp.tex`, `arXiv:2210.08222`, Sections 1–4 and Appendix A) in Lean 4 inside `namespace Papers.arxiv_2210_08222`.

- **Scope**:
  - All compiled coordinate, embedded-manifold, Yang-Mills, shape-gauge, Grassmannian Gauss map, variational dynamics, nonlinear Grassmannian $\sigma$-model, electromagnetic ($N = 2$ and $N = 4$), plane-wave, Dirac magnetic monopole, and Appendix A Darboux results in `ShapeOp.tex` are formalized.
  - Both local frame-existence statements discussed in the paper—local existence of an $N \times n$ ($N \ge n$) isometric frame solving $V^\dagger \partial_\mu V = i A_\mu$ for an arbitrary differentiable $U(n)$ Hermitian potential (`exists_local_frame_of_hermitian_pot`), and local existence of an $N = 2(r+1)$ normalized Darboux frame ($N = 4$ in 4D spacetime) for a $C^3$ electromagnetic $1$-form with nondegenerate curvature (`exists_local_darboux_frame_of_nondegenerate`, `exists_local_four_frame_on_spacetime`, plus the closed $N = 2$ case `exists_local_two_frame_of_closed`)—are proved unconditionally under standard Lean axioms. Global principal-bundle universal connection theorems of Narasimhan–Ramanan (1961, 1963) cited in Section 1 for arbitrary global principal bundles, as well as uncompiled `%`-commented draft material in `ShapeOp.tex`, are outside this local coordinate formalization.
  - The illustrative schematic diagrams `Riem.eps` and `YM.eps` referenced in Sections 2 and 3 (not included in the source archive) correspond geometrically to the real and complex Grassmannian Gauss map identifications formalized in `GaussMap.lean`.
  - Two minor statement discrepancies in `ShapeOp.tex` (Section 3 Cartan uniqueness conditions and Appendix A stacking normalization) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2210_08222.lean` — Root umbrella module exporting all twelve submodules.
- `Papers/arxiv_2210_08222/CoordCalculus.lean` — Coordinate partial derivatives $\partial_\mu$, matrix commutator $[\cdot, \cdot]$, Leibniz rules, transpose/adjoint commutation, trace rules, and Schwarz symmetry.
- `Papers/arxiv_2210_08222/EmbeddedManifold.lean` — Section 2 (Eqs. (4)–(7), footnote 2): embedded covariant derivative $\mathcal{D}_\mu$, rotating blade $R = 2P - I$, shape operator $S_\mu = \tfrac{1}{2} R \partial_\mu R$, curvature $\Omega_{\mu\nu}$, Weingarten identity, canonical immersion projector $P = J(J^T J)^{-1} J^T$ bridged to `TauCeti.secondFundamentalForm` and `TauCeti.shapeOperator`, Gauss equation, and curved $S^2 \subset \mathbb{R}^3$ witness.
- `Papers/arxiv_2210_08222/YangMills.lean` — Section 1 (Eqs. (1)–(3)) & Section 3 (Eqs. (8)–(14), footnote 6): $U(n)$ gauge theory, $\mathfrak{u}(n)$ skew-Hermiticity of $i A_\mu$, lifted covariant derivative $\mathcal{D}_\mu$, Yang-Mills shape operator, ambient curvature identities, and small $U(n)$ gauge invariance.
- `Papers/arxiv_2210_08222/ShapeGauge.lean` — Section 3 (Eqs. (15)–(16)) & Section 3.1 (Eqs. (17)–(18)): sharp Cartan-decomposition gauge-fixing via polar decomposition (with counterexamples for omitted hypotheses), extended $U(N)$ shape gauge, block-diagonal curvature $\Omega_{\mu\nu} = U \mathrm{diag}(F_{\mu\nu}, G_{\mu\nu}) U^\dagger$, and shape-gauge non-uniqueness witness.
- `Papers/arxiv_2210_08222/GaussMap.lean` — Real and complex Grassmannian maps into `TauCeti.finiteGrassmannian ℝ d N` and `TauCeti.finiteGrassmannian ℂ n N`, subspace/projector/blade equivalences, local diffeomorphism and `[IsManifold (𝓡 d) ∞ M]` chart invariance, and $U(n)$ gauge invariance.
- `Papers/arxiv_2210_08222/Dynamics.lean` — Section 3.2 (Eqs. (19)–(21)): Yang-Mills and Maxwell divergences, Lagrangian density $\mathcal{L}_{YM}$, Hermiticity/real-valuedness, and constraint-preserving exponential frame variation $V(\varepsilon) = e^{i\varepsilon B} V$ yielding $\delta A_\mu = V^\dagger (\partial_\mu B) V$.
- `Papers/arxiv_2210_08222/FrameVariational.lean` — Section 3.2 (Eqs. (19)–(23)): pointwise `HasDerivAt` of $F_{\mu\nu}$ and $\mathcal{L}_{YM}$, Euler-Lagrange divergence identities, Abelian reduction $(\partial^\mu F_{\mu\nu})\partial^\nu R = 0$, and calculus-of-variations localization lemmas.
- `Papers/arxiv_2210_08222/VariationalAction.lean` — Section 3.2 (Eqs. (19)–(23)): action and relative action integrals $\mathcal{S}_{YM}[A]$, $\Delta\mathcal{S}_{YM}$, dominated differentiation under the integral, and bidirectional stationary-action Euler-Lagrange characterizations for both $A$ and $V$.
- `Papers/arxiv_2210_08222/SigmaModel.lean` — Section 3.2 (Eqs. (24)–(26)): shape-gauge Yang-Mills equivalence $P \mathcal{D}^\mu \Omega_{\mu\nu} = 0 \iff D^\mu F_{\mu\nu} = 0$ and nonlinear Grassmannian $\sigma$-model action $\mathcal{S}_\sigma[R]$ with stationary-action characterization $\partial_\mu S^\mu = 0$.
- `Papers/arxiv_2210_08222/Examples.lean` — Section 4 (Eqs. (27)–(31)) & Section 4.1 (Eqs. (32)–(33)): $n=1, N=2$ electromagnetic frame parameterization, `extDeriv` realization of $F = dA$, canonical Pfaffian vanishing $F \wedge F = 0$, complementary connection $C_\mu = -A_\mu$, and plane-wave Maxwell vs. modified Maxwell characterization with a 4D Minkowski non-Maxwell witness.
- `Papers/arxiv_2210_08222/MonopoleDarboux.lean` — Section 4.2 (Eqs. (34)–(36), footnote 7) & Appendix A (Eqs. (A1)–(A6)): Dirac magnetic monopole flux pullback, $4\pi g$ spherical flux and Stokes obstruction to a global potential, quantized single-valued Cartesian blade on $\mathbb{R}^3 \setminus \{0\}$, Darboux rescaling, repaired $N = 2(r+1)$ stacked frame, 4D non-decomposable ($F \wedge F \ne 0$) witness, and unscaled Appendix A counterexample.
- `Papers/arxiv_2210_08222/UniversalConnection.lean` — Section 1 Eq. (3) & Appendix A: rank-1 Hermitian projection decomposition proving `exists_local_frame_of_hermitian_pot` for $U(n)$ connections, plus symplectic Darboux + Poincaré proof of `exists_local_darboux_frame_of_nondegenerate`, `exists_local_four_frame_on_spacetime`, and `exists_local_two_frame_of_closed`.
- `## Formalization Notes` — Formalization notes and compiling counterexamples for the two minor statement discrepancies in `ShapeOp.tex`.
