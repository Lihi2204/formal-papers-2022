# Deformations of Dispersionless Lax Systems (`arXiv:2212.11013v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wojciech Kryński**, *Deformations of dispersionless Lax systems*,
`arXiv:2212.11013v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Deformations of dispersionless Lax systems*
- **Author(s)**: Wojciech Kryński
- **Copyright**: Copyright © 2022 Wojciech Kryński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.11013 (`arXiv:2212.11013v1`); arXiv nlin.SI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  file are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, proposition, theorem, construction, and example calculation in the compiled
source (`deformations.tex`, `arXiv:2212.11013v1`) is formalized
inside `namespace Papers.arxiv_2212_11013` under standard Lean axioms:

1. **General twistor deformation theory (Section 2)**:
   - Pullback bundle sections $\hat u$ on $\hat U = \pi_{\mathcal{M}}^* U$, germ-local Lax
     operators $L_i$, Lax distributions $D_u = \mathrm{span}\{L_i(\hat u)\}$, and involutivity
     characterizing Lax solutions.
   - Twistor double fibrations $\mathcal{M} \leftarrow \mathcal{B} \rightarrow \mathcal{T}_u$
     modeled by smooth submersions with 1-dimensional vertical fibers disjoint from $D_u$,
     establishing the incidence correspondence between twistor curves $\gamma_{x,u} \in \Gamma_u$
     and projected integral leaves $F_p \subseteq \mathcal{M}$.
   - Transversal families $(T_1, \ldots, T_m)$ of codimension-1 smooth embedded submanifolds in
     $\mathcal{T}_u$ and their induced coordinate diffeomorphisms $\phi_u$.
   - Both set-theoretic and tangent-space forms of the foliation tangency proposition
     (Proposition 2.1) for $x^i = \mathrm{const}$ level sets of induced coordinates.
   - Weak deformations, mutual involutive deformations, the explicit bijection between solution
     spaces (Theorem 2.2), two-transversal-system transition involutions, Bäcklund transformations
     ($D_u = \tilde D_{\tilde u}$), and a global smooth 3-dimensional manifold non-vacuity
     realization.
2. **Dispersionless Hirota equation & higher-dimensional Veronese webs (Sections 3.1–3.2)**:
   - Equivalence of the dispersionless Hirota equation $a u_1 u_{23} + b u_2 u_{13} + c u_3 u_{12}
     = 0$ ($a + b + c = 0$) with Lie-bracket involutivity of both Lax pairs (3) and
     (4), connected via the repaired Möbius transformation
     $\lambda \mapsto \frac{1}{\lambda - \lambda_1}$, together with $x^i = \mathrm{const}$
     tangency at $\lambda = \lambda_i$.
   - Deformed Hirota equation (5) with arbitrary smooth single-variable functions
     $\lambda_i(x^i)$ (admitting singular Nijenhuis points $\lambda_i'(x^i) = 0$) and point
     transformation reduction when $\lambda_i'(x^i) \neq 0$.
   - General $n$-dimensional Veronese 1-form $\omega_\lambda = \sum_{i=1}^n \prod_{j \neq i}
     (\lambda - \lambda_j(x^j)) u_i\,dx^i$, three-way equivalence between $d\omega_\lambda \wedge
     \omega_\lambda = 0$, the cyclic Veronese web PDE system, and the Lax system (8),
     twistor coordinate deformation invariance, and fiber-Möbius Bäcklund transformations.
   - See `## Formalization Notes` below for three algebraic/index transcription notes in
     Sections 3.1–3.2 (each paired with a compiling counterexample and proved repair).
3. **Plebański & deformed general heavenly equations (Section 3.3)**:
   - First Plebański equation $u_{13} u_{24} - u_{14} u_{23} = 1$, exact Lax Lie-bracket identity,
     and spectral eigenfunctions (10).
   - General and deformed general heavenly equations with two-variable spectral functions
     $\lambda_i(x^i, u_i)$, characterization via the eigenfunction system (13) on
     $(x^i, u_i)$ (see `## Formalization Notes` item 4 for the printed $x^1$ index note),
     Lax pair reconstruction, Lie-bracket involutivity of the deformed Lax pair, and
     the Kruglikov–Morozov (`Q`) and Panasyuk–Szereszewski ($\lambda_i(x^i)$) specializations.

## Formalization Notes

All items in Section 2 (`deformations.tex`, lines 80–198) formalize directly under standard
standing regularity and domain hypotheses. Four minor algebraic or index transcription discrepancies
in the Section 3 example formulas (`deformations.tex`, `arXiv:2212.11013v1`) are recorded below,
each paired with a standard-Lean-axioms counterexample theorem and proved repair:

1. **Möbius transformation sign in Section 3.1 (`deformations.tex:213`, `arXiv:2212.11013v1`)**:
   - **Compiled statement (`deformations.tex`, lines 213–216)**: For $a = \lambda_2 - \lambda_3$,
     $b = \lambda_3 - \lambda_1$, and $c = \lambda_1 - \lambda_2$, performing $\lambda \mapsto
     \frac{1}{\lambda_1 - \lambda}$ puts (3) into the form (4).
   - **Counterexample (`Papers.arxiv_2212_11013.printed_moebius_span_ne` in `Hirota.lean`)**:
     Substituting $\mu = \frac{1}{\lambda_1 - \lambda}$ into (3) yields $1 - \mu b =
     \frac{2\lambda_1 - \lambda - \lambda_3}{\lambda_1 - \lambda}$ rather than
     $\frac{\lambda - \lambda_3}{\lambda - \lambda_1}$. At $(\lambda_1, \lambda_2, \lambda_3) =
     (0, -1, 1)$, $u(x) = x^1 + x^2 + x^3$, and $\lambda = 2$, evaluating (3) at
     $\frac{1}{\lambda_1 - \lambda} = -\frac{1}{2}$ produces vector fields whose span does not
     contain (4) at $\lambda = 2$.
   - **Repair (`Papers.arxiv_2212_11013.hirotaLaxPair2_eq_smul`,
     `Papers.arxiv_2212_11013.hirotaLaxPair2_span_eq`)**: Using $\mu = \frac{1}{\lambda -
     \lambda_1}$ ($\lambda \neq \lambda_1$), $L_i^{(2)}(\lambda) = -(\lambda - \lambda_1)\,
     L_i^{(1)}\!\left(\frac{1}{\lambda - \lambda_1}\right)$ holds identically and preserves the
     Lax distribution.

2. **Index transcription in the higher-dimensional Veronese web system (`deformations.tex:250, 273`, `arXiv:2212.11013v1`)**:
   - **Compiled statement (`deformations.tex`, equation (6) at line 250 and display at
     line 273)**: Writes $(\lambda_i - \lambda_j) u_k u_{ij} + (\lambda_k - \lambda_i) u_j u_{jk}
     + (\lambda_j - \lambda_k) u_k u_{ij} = 0$ (and the analogous equation with $\lambda_i(x^i)$ at
     line 273).
   - **Counterexample (`Papers.arxiv_2212_11013.printedVeroneseResidual_counterexample` in
     `VeroneseWeb.lean`)**: With $u_{jk}$ in the second term and $u_k u_{ij}$ repeated in the third,
     the printed sum simplifies to $(\lambda_i - \lambda_k)(u_k u_{ij} - u_j u_{jk})$. For $n = 3$,
     $(\lambda_1, \lambda_2, \lambda_3) = (1, 2, 3)$, and $u(x) = \exp(x^1 + 2 x^2 + x^3)$,
     $d\omega_\lambda \wedge \omega_\lambda = 0$ and (8) involutivity hold everywhere,
     whereas at $x = 0$ for $(i, j, k) = (1, 2, 3)$ the printed expression evaluates to $4 \neq 0$.
   - **Repair (`Papers.arxiv_2212_11013.veroneseWebResidual`,
     `Papers.arxiv_2212_11013.veroneseOneForm_integrable_iff`)**: The cyclic Veronese web system
     $(\lambda_i(x^i) - \lambda_j(x^j)) u_k u_{ij} + (\lambda_j(x^j) - \lambda_k(x^k)) u_i u_{jk}
     + (\lambda_k(x^k) - \lambda_i(x^i)) u_j u_{ik} = 0$ is proved equivalent both to
     $d\omega_\lambda \wedge \omega_\lambda = 0$ and to the involutivity of (8).

3. **Spectral-factor pairing in the Bäcklund relation (`deformations.tex:241, 279`, `arXiv:2212.11013v1`)**:
   - **Compiled statement (`deformations.tex`, lines 241 and 279)**: Writes
     $\lambda_i \tilde\lambda_j u_i \tilde u_j = \lambda_j \tilde\lambda_i u_j \tilde u_i$ for
     $i, j = 1, \ldots, n$.
   - **Counterexample (`Papers.arxiv_2212_11013.printed_backlund_no_c2_solution` in
     `Backlund.lean`)**: Under a fiber Möbius transformation $\tilde\lambda = \frac{p\lambda + q}
     {r\lambda + s}$ ($ps - qr \neq 0$) relating $\tilde\lambda_i = \frac{p\lambda_i + q}{r\lambda_i
     + s}$, coincidence of $\ker \omega_\lambda$ and $\ker \tilde\omega_{\tilde\lambda}$ is
     equivalent to $(r\lambda_i + s)\tilde u_i u_j = (r\lambda_j + s)\tilde u_j u_i$, which for
     $q = 0$ becomes $\lambda_j \tilde\lambda_i u_i \tilde u_j = \lambda_i \tilde\lambda_j u_j
     \tilde u_i$. For $(\lambda_1, \lambda_2, \lambda_3) = (1, 2, 3)$, $(\tilde\lambda_1,
     \tilde\lambda_2, \tilde\lambda_3) = (3, 4, \frac{9}{2})$, and $u(x) = x^2 e^{2 x^1} + x^3
     e^{x^1}$ on $\{x^2 > 0, x^3 > 0\}$, no $C^2$ function $\tilde u$ with $\tilde u_1(0, 1, 1)
     \neq 0$ near $(0, 1, 1)$ satisfies the printed relation.
   - **Repair (`Papers.arxiv_2212_11013.veronese_backlund_zero_fixed_iff`,
     `Papers.arxiv_2212_11013.backlund_repaired_solution_pair`)**: $\tilde u(x) = \frac{1}{3}
     x^2 e^{3 x^1} + \frac{1}{4} x^3 e^{2 x^1}$ solves (5) for $\tilde\lambda$ and
     satisfies the repaired Bäcklund system.

4. **Spectral coordinate index in the deformed heavenly eigenfunction equation (`deformations.tex:337, 343`, `arXiv:2212.11013v1`)**:
   - **Compiled statement (`deformations.tex`, equation (13) at line 337 and display at line
     343)**: Evaluates $\tilde L_a|_{\lambda = \lambda_i(x^1, \phi^i)} \psi = 0$ and writes
     $\lambda_4(x^1_4, u_4)$ at line 343.
   - **Counterexample (`Papers.arxiv_2212_11013.printed_deformedHeavenly_eigen_counterexample` in
     `GeneralHeavenly.lean`)**: For $\lambda_1 = -1$, $\lambda_2(x^2, u_2) = x^2$, $\lambda_3 = 1$,
     $\lambda_4 = 2$, and $u(x) = x^1 x^2 + x^1 x^3 + x^2 x^3$, $u$ solves the deformed general
     heavenly equation and the repaired (13) at $\lambda_i(x^i, u_i)$ for all $i$,
     whereas at $x = (0, 1, 0, 0)$ and $i = 2$, evaluating $\tilde L_0$ at $\lambda_2(x^1, \phi^2)$
     gives $\tilde L_0(u_2) = 2 \neq 0$ and $\tilde L_0(x^2) = -2 \neq 0$.
   - **Repair (`Papers.arxiv_2212_11013.eigenfunction_partials_iff_deformedHeavenly`,
     `Papers.arxiv_2212_11013.deformedHeavenlyLaxPair_unique_of_eigenfunctions`,
     `Papers.arxiv_2212_11013.deformedHeavenlyResidual`)**: Replacing $\lambda_i(x^1, \phi^i)$
     with $\lambda_i(x^i, \phi^i)$ (and $x^1_4$ with $x^4$) makes $\phi^i = u_i$ and $\phi^i = x^i$
     exact spectral eigenfunctions iff the deformed general heavenly equation holds.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2212_11013.lean` | Umbrella module re-exporting all paper modules |
| `Papers/arxiv_2212_11013/Defs.lean` | Section 2 Lax, twistor, transversal-submanifold, induced-coordinate, deformation, Bäcklund, and coordinate-derivative definitions |
| `Papers/arxiv_2212_11013/CoordCalculus.lean` | Shared Euclidean partial-derivative calculus, spatial Lie-bracket formulas, and Frobenius involutivity reductions |
| `Papers/arxiv_2212_11013/TwistorDeformation.lean` | Section 2 double-fibration, foliation-tangency proposition, deformation solution-space bijection, and manifold non-vacuity theorems |
| `Papers/arxiv_2212_11013/Hirota.lean` | Section 3.1 dispersionless Hirota equation, both Lax pairs, Lie-bracket integrability, and Möbius counterexample/repair |
| `Papers/arxiv_2212_11013/VeroneseWeb.lean` | Section 3.2 $n$-dimensional Veronese 1-form, Frobenius integrability $d\omega_\lambda \wedge \omega_\lambda = 0$, Lax system, span/kernel equality, and Veronese PDE transcription counterexample/repair |
| `Papers/arxiv_2212_11013/VeroneseDeformation.lean` | Sections 3.1–3.2 deformed Hirota equation (including $\lambda_i' = 0$), twistor coordinate deformation theorems, `IsInducedCoordinates` bridge, and global 3D witnesses |
| `Papers/arxiv_2212_11013/Backlund.lean` | Fiber-Möbius Bäcklund equivalence (`IsBacklundTransformOn`), repaired solution pair, and printed Bäcklund counterexample |
| `Papers/arxiv_2212_11013/Plebanski.lean` | Section 3.3 first Plebański equation, Lax pair, spectral eigenfunctions, twistor slices, and 4D two-slice witness |
| `Papers/arxiv_2212_11013/GeneralHeavenly.lean` | Section 3.3 general and deformed general heavenly PDEs, spectral eigenfunctions, Lax reconstruction, KM/PS reductions, and spectral-index counterexample |
| `Papers/arxiv_2212_11013/HeavenlyPoly0.lean` | Bilinear polynomial identity eliminating the `0`-th deformed general heavenly Lax bracket component |
| `Papers/arxiv_2212_11013/HeavenlyPoly1.lean` | Bilinear polynomial identity eliminating the `1`-st deformed general heavenly Lax bracket component |
| `Papers/arxiv_2212_11013/HeavenlyIntegrability.lean` | Section 3.3 Lie-bracket and bundle-level Lax integrability (`IsLaxSolutionOn`) for the deformed general heavenly hierarchy and smooth singular-Nijenhuis witness |
