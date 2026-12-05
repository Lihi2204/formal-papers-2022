# Locally Product-like Statistical Manifolds and Their Hypersurfaces (`arXiv:2212.02862`)

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
of *Locally Product-like Statistical Manifolds and Their Hypersurfaces* by Esra Erkan, Kazuhiko
Takano, and Mehmet Gülbahar (`arXiv:2212.02862`). Every sound definition, construction, lemma,
proposition, theorem, corollary, and coordinate example in `main.tex`
is proved, while the irreparable converse of `Takano:thm:1` (`main.tex:321–324`) is formally
refuted under all standing hypotheses (see [Refuted Key Results](#refuted-key-results) and
[Formalization Notes](#formalization-notes)); six additional statement discrepancies are documented in
[Formalization Notes](#formalization-notes) together with explicit counterexamples and sharp repairs.

## Source & Attribution

- **Title**: *Locally Product-like Statistical Manifolds and Their Hypersurfaces*
- **Author(s)**: Esra Erkan, Kazuhiko Takano, Mehmet Gülbahar
- **Copyright**: Copyright © 2022 Esra Erkan, Kazuhiko Takano, Mehmet Gülbahar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.02862v1 (`arXiv:2212.02862v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 3.11 / Takano:thm:1 (main.tex:321, arXiv:2212.02862)**: Asserts that an immersed submanifold `(M, g)` of an almost product-like Riemannian manifold `(N, g~, F)` is `F`-invariant or `F*`-invariant if and only if `(M, g, f)` is an almost product-like Riemannian manifold. While the forward implication holds (`Papers.arxiv_2212_02862.thm_1_forward`, `Papers.arxiv_2212_02862.submF_almostProductLikeStructure`), the literal converse is false even when `2 ≤ dim M`, `M` and `N` are connected and nonempty, `(N, g~, ∇~, F)` is a flat locally product-like statistical manifold with `F_x ≠ ±I` everywhere, and `f_p ≠ ±I` everywhere; formally disproved under standard Lean axioms by `Papers.arxiv_2212_02862.thm_1_literal_disproof` (via `Papers.arxiv_2212_02862.thm_1_counterexample` and joint standing-hypothesis witness `Papers.arxiv_2212_02862.standing_submanifold_witness`), with sharp repairs `Papers.arxiv_2212_02862.isAlmostProductLike_submF_iff_submT_submH_eq_zero`, `Papers.arxiv_2212_02862.isAlmostProductLike_submF_iff_of_FStar_eq_F`, and `Papers.arxiv_2212_02862.submH_eq_zero_or_submT_normal_eq_zero_of_codimOne` (see [Formalization Notes](#formalization-notes)). Downstream results not formalized (depend on refuted Theorem 3.11 / `Takano:thm:1`): None.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2212_02862` on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (including
`PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection` and
`PaperLib.Geometry.Riemannian.PullbackConnection`):

- [Papers/arxiv_2212_02862.lean](Papers/arxiv_2212_02862/): root entrypoint module exporting all
  submodules below.
- [Defs.lean](Papers/arxiv_2212_02862/Defs.lean): constant-curvature statistical manifolds (`IsConstantCurvature`),
  almost product and almost product-like structures (`AlmostProductStructure`,
  `AlmostProductLikeStructure`), eigen-projections `P, Q`, `Takano:lemma:1`, locally product-like
  statistical manifolds (`IsLocallyProductLike`), `Takano:lemma:2`, product space form condition
  `(o)` (`SatisfiesProductSpaceForm`), and Section 6 para contact-like structures
  (`AlmostParaContactLikeStructure`, `AlmostParaContactLikeStructure.IsMetric`).
- [AmbientCurvature.lean](Papers/arxiv_2212_02862/AmbientCurvature.lean): tensor `R_o` of condition `(o)`, algebraic first
  and differential second Bianchi identities, `F R_o = R_o F`, duality for `(o)`, sharp repairs of
  `Takano:lemma:3`, and the disconnected `S²` counterexample `not_lemma_3_literal_disconnected`.
- [SubmanifoldDefs.lean](Papers/arxiv_2212_02862/SubmanifoldDefs.lean): induced metric `gM`, tangential/normal projections
  `tanProj` / `normalProj`, normal vector predicates, and pullback smoothness.
- [SubmanifoldConn.lean](Papers/arxiv_2212_02862/SubmanifoldConn.lean): induced connection `∇` (`inducedCov`), torsion-free
  heredity, conjugate connection heredity `(∇*) = (∇)^*`, and statistical submanifold heredity.
- [SubmanifoldGauss.lean](Papers/arxiv_2212_02862/SubmanifoldGauss.lean): second fundamental form `σ`, shape operator `A`,
  normal connection `D`, Gauss and Weingarten formulas, `Takano:lemma:4`, `Takano:cor:1`, normal
  duality, and total geodesicity.
- [SubmanifoldDecomp.lean](Papers/arxiv_2212_02862/SubmanifoldDecomp.lean): `(f, h, t, s)` decomposition, `Takano:lemma:5`,
  `F`- and `F*`-invariance/anti-invariance, mixed covariant derivatives `(∇ f, D̄ h, ∇̄ t, D s)`, and
  pairing identities.
- [SubmanifoldProductIdentities.lean](Papers/arxiv_2212_02862/SubmanifoldProductIdentities.lean): `Takano:thm:1` forward
  proof, counterexample `thm_1_counterexample`, standing witness `standing_submanifold_witness`,
  literal disproof `thm_1_literal_disproof`, sharp repairs, `Takano:lemma:6`, `Takano:lemma:7`, and
  `Takano:cor:2`.
- [SubmanifoldCurvatureEqs.lean](Papers/arxiv_2212_02862/SubmanifoldCurvatureEqs.lean): curvature splits, Gauss/Codazzi/Ricci
  (`Takano:prop:1a`–`1d`), `Takano:prop:1e` and dual `Corollary`, condition `(o)` submanifold
  equations, and sharp classification theorems `thm_646_sharp`, `cor_655_sharp`, `cor_663_sharp`,
  `cor_672_sharp`.
- [SubmanifoldCurvatureCounterexamples.lean](Papers/arxiv_2212_02862/SubmanifoldCurvatureCounterexamples.lean): explicit
  `S² × S²` dimension-one and disconnected counterexamples (`thm_646_dim_one_counterexample`,
  `thm_646_disconnected_counterexample`, `thm_646_missing_hypotheses_disproof`).
- [HypersurfaceDecomp.lean](Papers/arxiv_2212_02862/HypersurfaceDecomp.lean): Section 4 normal decomposition (`μ, ξ, η`,
  `lem2`, `def4`, `lemm:3`, `lemm:2`), Section 5 Weingarten `κ`, `prop:5a`, `prop:8a`, and Section 6
  `Corollary` (`hypParaContactLike`, `hypParaContactLike_isMetric`).
- [HypersurfaceCurvature.lean](Papers/arxiv_2212_02862/HypersurfaceCurvature.lean): Section 5 curvature propositions
  (`main.tex:918–974`, including `prop.new:Takano`), condition `(o)` equations
  (`tk_1_repaired`, `tk_2`–`tk_4`), and sharp flatness theorems `thm_1006_sharp` /
  `thm_1006_sharp_flat`.
- [HypersurfaceCurvatureCounterexamples.lean](Papers/arxiv_2212_02862/HypersurfaceCurvatureCounterexamples.lean): explicit
  coordinate counterexamples refuting literal `(Tk:1)` (`tk_1_counterexample`,
  `tk_1_literal_disproof`) and literal `Thm 1006–1010` in dimension `1`
  (`thm_1006_dim_one_counterexample`, `thm_1006_literal_disproof`).
- [ExamplesAmbient.lean](Papers/arxiv_2212_02862/ExamplesAmbient.lean): 4-dimensional coordinate examples `ex1` and `exx2`.
- [ExamplesSubmanifolds.lean](Papers/arxiv_2212_02862/ExamplesSubmanifolds.lean): submanifold and hypersurface coordinate
  examples `exx3`, `exx4`, `exx5`, `exx6`, and Section 5 `main.tex:894–914` (with disproofs and
  sharp repairs at `main.tex:482, 899, 911`).

## Formalization Notes

Notes on statement discrepancies and minor typographical slips encountered while formalizing
Esra Erkan, Kazuhiko Takano, and Mehmet Gülbahar, *Locally Product-like Statistical Manifolds and
Their Hypersurfaces* (`arXiv:2212.02862`, `main.tex`). All
counterexamples, disproofs, and sharp repairs below are formalized under standard Lean axioms.

---

### 1. Refuted Literal Equivalence (`Takano:thm:1`)

- **Source (`main.tex:321–324`, `arXiv:2212.02862`)**:
  > *A necessary and sufficient condition for $M$ to be $F$-invariant or $F^\ast$-invariant is that
  > the triple $(M, g, f)$ is an almost product-like Riemannian manifold.*
- **Discrepancy**: The forward implication holds (`Papers.arxiv_2212_02862.thm_1_forward`,
  `Papers.arxiv_2212_02862.submF_almostProductLikeStructure`). However, the converse does not
  hold in general, because $f^2 = I - t \circ h$ equals $I$ whenever $t \circ h = 0$, without
  requiring $h = 0$ ($F$-invariance) or $t|_{(TM)^\perp} = 0$ ($F^\ast$-invariance). Indeed, on
  $\mathbb{R}^2 \hookrightarrow \mathbb{R}^4$ (`(x₀, x₁) ↦ (x₀, x₁, 0, 0)` with standard Euclidean
  metric and Levi-Civita connection) with
  $F(u_0, u_1, u_2, u_3) = (u_0, -u_1 + u_3, u_0 - u_2, u_3)$, we have $F^2 = I$, $F_x \neq \pm I$
  everywhere, $\nabla F = 0$, $f(u_0, u_1) = (u_0, -u_1)$ (so $f^2 = I$ and $(M, g, f)$ is almost
  product-like with $f \neq \pm I$), yet $h(e_0) = e_2 \neq 0$ and $h^\ast(e_1) = e_3 \neq 0$, so
  $M$ is neither $F$-invariant nor $F^\ast$-invariant.
- **Formal disproof and witnesses**:
  - `Papers.arxiv_2212_02862.thm_1_literal_disproof`: refutes the literal equivalence even under
    $2 \le \dim M$, connected nonempty $M$ and $N$, `IsLocallyProductLike S covN`, and pointwise
    non-triviality $F_x \neq \pm I$.
  - `Papers.arxiv_2212_02862.thm_1_counterexample`: constructs the explicit $\mathbb{R}^2 \hookrightarrow \mathbb{R}^4$ counterexample.
  - `Papers.arxiv_2212_02862.standing_submanifold_witness`: inhabits the standing submanifold
    hypotheses jointly on a genuine carrier.
- **Sharp repairs proved**:
  - `Papers.arxiv_2212_02862.isAlmostProductLike_submF_iff_submT_submH_eq_zero`: $(M, g, f)$ is
    almost product-like iff $t \circ h = 0$.
  - `Papers.arxiv_2212_02862.isAlmostProductLike_submF_iff_of_FStar_eq_F`: in the self-adjoint
    case $F^\ast = F$, $(M, g, f)$ is almost product-like iff $M$ is $F$-invariant.
  - `Papers.arxiv_2212_02862.submH_eq_zero_or_submT_normal_eq_zero_of_codimOne`: when
    $\operatorname{codim}(M) \le 1$, almost product-likeness of $(M, g, f)$ implies pointwise
    either $h_p = 0$ or $t_p|_{(T_p M)^\perp} = 0$.
- **Downstream results not formalized (depend on refuted `Takano:thm:1`)**: None.

---

### 2. Statement Discrepancies with Counterexamples and Sharp Repairs

### 2.1 `Takano:lemma:3` (`main.tex:214–224`)
- **Discrepancy**: Asserts that any locally product-like statistical manifold of constant curvature
  $\tilde{c}$ is flat ($\tilde{c} = 0$). Section 3 sets $F \neq \pm I$ globally as a standing
  assumption (`main.tex:119`), which on a disconnected manifold allows $F = +I$ on one component
  and $F = -I$ on another, where $F$ is parallel and $\operatorname{tr}(F_x) = \pm m$ at each
  point.
- **Counterexample**: `Papers.arxiv_2212_02862.not_lemma_3_literal_disconnected` constructs
  $U = \{p \in S^2 \mid p_0 \neq 0\}$ with the round metric, Levi-Civita connection, $c = 1 \neq 0$,
  and $F = +I$ on $\{p_0 > 0\}$, $F = -I$ on $\{p_0 < 0\}$.
- **Sharp repairs**: `Papers.arxiv_2212_02862.lemma_3_eq_zero_of_nontrivial_at`,
  `Papers.arxiv_2212_02862.lemma_3_flat_of_isPointwiseNontrivial` (assuming $F_x \neq \pm I$
  everywhere), and `Papers.arxiv_2212_02862.lemma_3_flat_of_connected` (assuming connectedness
  plus global $F \neq \pm I$).

### 2.2 `exx5` Shape Operator / Normal Connection (`main.tex:482`)
- **Discrepancy**: In `exx5` (`main.tex:482`, 1-based indices $\partial_1,\dots,\partial_4$), the
  normal connection value $D_{\partial_1}\partial_4$ is written as
  $e^{-x_1+x_3}\partial_4$, omitting the minus sign from
  $\tilde{\nabla}_{\partial_1}\partial_4 = -(1+e^{-x_1+x_3})\partial_2 - e^{-x_1+x_3}\partial_4$.
- **Disproof & repair**: `Papers.arxiv_2212_02862.exx5_L482_disproof` refutes the positive
  sign (in 0-based indexing `coordField3 0`, `coordField4 3`), and
  `Papers.arxiv_2212_02862.exx5_shapeOp_and_normalCov` proves the exact value
  $-e^{-x_0+x_2}\partial_3$.

### 2.3 Parallel / Totally Geodesic Submanifolds in Condition `(o)` (`main.tex:646–678`)
- **Discrepancy**: The theorem (`main.tex:646–653`) and three corollaries (`main.tex:655–678`)
  omit both the dimension hypothesis ($2 \le \dim M$, though `main.tex:644` even writes
  $\dim M > 2$) and connectedness of $M$. Without connectedness, $M$ can be $F$-invariant on one
  component and $F$-anti-invariant on another; without $2 \le \dim M$, a $1$-dimensional geodesic
  need not be either $F$-invariant or $F$-anti-invariant.
- **Counterexamples & disproof**: In $S^2 \times S^2$ with product metric and
  $F(u, v) = (u, -v)$ ($c = 1/2 \neq 0$),
  `Papers.arxiv_2212_02862.thm_646_dim_one_counterexample` ($\iota(t) = (\gamma(2t), \gamma(t))$
  from $\mathbb{R}$) and `Papers.arxiv_2212_02862.thm_646_disconnected_counterexample` (a
  disconnected totally geodesic $2$-dimensional submanifold) combine in
  `Papers.arxiv_2212_02862.thm_646_missing_hypotheses_disproof` to show both hypotheses are
  necessary.
- **Sharp repairs**: `Papers.arxiv_2212_02862.thm_646_sharp`,
  `Papers.arxiv_2212_02862.cor_655_sharp`, `Papers.arxiv_2212_02862.cor_663_sharp`, and
  `Papers.arxiv_2212_02862.cor_672_sharp` prove all four statements under `2 ≤ dim M` and
  `[ConnectedSpace M]`.

### 2.4 Section 5 Tangential Hypersurface Example (`main.tex:899, 911`)
- **Discrepancies** (written in 1-based indices $\partial_1,\partial_2,\partial_3$ in `main.tex`,
  corresponding to 0-based `coordField3 0`, `coordField3 1`, `coordField3 2`):
  1. `main.tex:899` prints $\nabla_{\partial_2}\xi = -e^{\frac{1}{2}(x_1-x_3)}(\partial_2+\partial_3)+\xi$,
     whereas the first basis vector inside the parenthesis is $\partial_1$ rather than $\partial_2$:
     $\nabla_{\partial_2}\xi = -e^{\frac{1}{2}(x_1-x_3)}(\partial_1+\partial_3)+\xi$.
  2. `main.tex:911` prints $\kappa(\partial_3) = -\frac{1}{2}(1+2e^{x_1-x_3})$, whereas the
     exponent has the opposite sign: $\kappa(\partial_3) = -\frac{1}{2}(1+2e^{-x_1+x_3})$.
- **Disproofs & repairs**: `Papers.arxiv_2212_02862.exx6_L899_disproof` and
  `Papers.arxiv_2212_02862.exx6_L911_disproof` refute the two literal formulas, and
  `Papers.arxiv_2212_02862.exx6_inducedCov_hypXi` and
  `Papers.arxiv_2212_02862.exx6_shapeOp_and_kappaForm` prove the sharp values.

### 2.5 Condition `(o)` Tangential Hypersurface Equation `(Tk:1)` (`main.tex:979`)
- **Discrepancy**: Equation `(Tk:1)` (`main.tex:979`) writes $R(X, Y)\varphi Z$ on the left-hand
  side while keeping the right-hand side for $R(X, Y) Z$ (`main.tex:979–982`).
- **Counterexample & disproof**: `Papers.arxiv_2212_02862.tk_1_counterexample` exhibits a
  $3$-dimensional tangential hypersurface in flat Euclidean $\mathbb{R}^4$ with
  $F = \operatorname{diag}(1,1,-1,-1)$ and $c = 0$ (satisfying all standing hypotheses,
  $2 \le \dim M$, connected nonempty $M, N$, and $F_x \neq \pm I$) on which the literal left-hand
  side vs right-hand side yields $+3 \neq -3$, packaged in
  `Papers.arxiv_2212_02862.tk_1_literal_disproof`.
- **Sharp repair**: `Papers.arxiv_2212_02862.tk_1_repaired` proves the exact equation with
  $R(X, Y) Z$ on the left-hand side.

### 2.6 Totally Geodesic Tangential Hypersurface Flatness Theorem (`main.tex:1006–1010`)
- **Discrepancy**: The theorem statement (`main.tex:1006–1010`) omits the dimension hypothesis
  $2 \le \dim M$ (note also `main.tex:1005` writes $\dim M > 2$ in the preceding text, whereas
  $2 \le \dim M$ is sharp). In dimension $1$, every tangent vector is collinear with $\xi$, so the
  linear-independence contradiction at `main.tex:1004` does not arise.
- **Counterexample & disproof**: `Papers.arxiv_2212_02862.thm_1006_dim_one_counterexample`
  constructs a global $1$-dimensional totally geodesic tangential hypersurface $\mathbb{R} \hookrightarrow \mathbb{R}^2$ in a locally product-like statistical manifold with $c = 1/2 \neq 0$, refuting the dimension-free statement in `Papers.arxiv_2212_02862.thm_1006_literal_disproof`.
- **Sharp repairs**: `Papers.arxiv_2212_02862.thm_1006_sharp` and
  `Papers.arxiv_2212_02862.thm_1006_sharp_flat` prove $c = 0$ and flatness under
  `2 ≤ Module.finrank ℝ E_M` and `[Nonempty M]`.

---

### 3. Minor Proof and Notation Typos in `main.tex`

These are typographical slips in proofs or intermediate displays whose corresponding formal
theorem statements are exact as formalized:

- `main.tex:414` (`Takano:lemma:7` proof): $(\widetilde{\nabla}_X F)V$ prints $-f(A_V X)$, whereas
  the sign matching the statement at `main.tex:398` is $+f(A_V X)$.
- `main.tex:604` (`Corollary` to `Takano:prop:1e`, eq. 3): prints $(R^\perp)^\ast$ for
  $(R^\ast)^\perp$.
- `main.tex:606` (`Corollary` to `Takano:prop:1e`, eq. 4): prints an extraneous comma in
  $s^\ast((R^\ast)^\perp(X,Y), V)$.
- `main.tex:632` (Condition `(o)` submanifold equation 4): omits the minus sign between
  $R^\perp(X, Y) V$ and $\sigma(X, A_V Y)$ (formalized with the subtraction in `subm_o_eq_4`).
- `main.tex:869` (`prop:5a` proof): $(\widetilde{\nabla}^\ast_X F^\ast)N$ prints $-\kappa(X)\xi^\ast$,
  whereas $+\kappa(X)\xi^\ast$ gives `eq34` at `main.tex:856`.
- `main.tex:994` (derivation of the `1006–1010` theorem): cites `(Tk:3)` where `(Tk:2)`
  (`main.tex:984–986`) yields the displayed identity.
