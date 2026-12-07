# Duality Theory and Characterizations of Optimal Solutions for a Class of Conic Linear Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2211.02522v2` by Nick Dimou, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2211_02522`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Nick Dimou,
*Duality theory and characterizations of optimal solutions for a class of conic linear problems*,
`arXiv:2211.02522v2` (`main.tex`), together with the corresponding
compiling counterexamples and amended theorems in `namespace Papers.arxiv_2211_02522`.

### 1. Section 1 Cone Restriction in `(D^*)` and Dual Slater Attainment (`main.tex`, lines 99–118)

- **Compiled statement**: Section 1 states `(P^*)` with equality constraint $A x = b, x \in S$
  (`main.tex`, line 102) paired with `(D^*)` maximizing $\langle y, b \rangle_Y$ subject to
  $-A^T y + c \in S^*$ and $y \in T$ for a polyhedral convex cone $T$ (`main.tex`, lines 110, 114),
  and quotes the textbook Slater theorem (`main.tex`, lines 116–117):
  *"Suppose that there exists $y^* \in T^*$ such that $-A^T y^* + c \in \mathrm{int}(S^*)$. Then
  $\mathrm{val}(P^*) = \mathrm{val}(D^*)$ and there exists optimal feasible $x^* \in S$ such that
  $A x^* = b$."*
- **Discrepancies**:
  1. Specializing `(P')` ($A x - b \in T^*$) to the equality constraint $A x = b$ in `(P^*)`
     corresponds to $T^* = \{0\}$ and $(T^*)^* = Y$ (unconstrained $y \in Y$ in `(D^*)`, as in the
     cited textbooks Gärtner–Matoušek 2012 and Shapiro–Scheinberg 2000). Restricting $y \in T$ for a
     proper polyhedral cone $T \subset Y$ breaks $\mathrm{val}(P^*) = \mathrm{val}(D^*)$ even when
     `(P^*)` is feasible and $\exists y^* \in T \cap T^*$ with $-A^T y^* + c \in \mathrm{int}(S^*)$.
  2. For unconstrained $y \in Y$, dual strict feasibility guarantees the extended-real value equality
     $\mathrm{val}(P^*) = \mathrm{val}(D^*)$ unconditionally (including $+\infty = +\infty$ when
     `(P^*)` is infeasible), whereas existence of a primal optimal solution $x^* \in S$ with
     $A x^* = b$ requires `(P^*)` to be feasible (equivalently $\mathrm{val}(D^*) < +\infty$).
- **Counterexamples & repairs** (`MainDuality.lean`):
  - Cone-restricted `(D^*)` counterexample: `errata_section1_cone_restricted_dual_counterexample`
    ($E = F = \mathbb{R}^1$, $S = T = \mathbb{R}_+$, $A = -\mathrm{id}$, $b = -1$, $c = 1$,
    $y^* = 1 \in T \cap T^*$, giving $\mathrm{val}(P^*) = 1$ while the $T$-restricted dual supremum
    is $0$).
  - Primal-infeasible attainment counterexample: `errata_section1_slater_attainment_counterexample`
    ($E = F = \mathbb{R}^1$, $S = T = \mathbb{R}_+$, $A = 0$, $b = 1$, $c = 1$, $y^* = 1$).
  - Amended theorems (unconstrained $y : F$): `sdp_slater_optVal_eq` (unconditional value equality
    in `EReal`) and `sdp_slater_strong_duality` (primal attainment under
    `(S.primalFeasible A b).Nonempty`).

### 2. Converse Direction `(ii) ⇒ (i)` of Lemma 3.3 (`main.tex`, lines 213–232)

- **Compiled statement**: `Lemma 3.3` assumes that the symmetric bilinear form $\langle \cdot,
  \cdot \rangle$ is positive-definite on $(C - b) \times (C - b)$ for a convex set $C \subset X$
  and $b \in X \setminus C$, and asserts for $c \in C$ the equivalence between
  `(i)` $\langle c - b, c - b \rangle \le \langle x, x \rangle$ for all $x \in C - b$ and
  `(ii)` $\langle c - b, x - c \rangle \ge 0$ for all $x \in C$.
- **Note**: The forward implication `(i) ⇒ (ii)` holds for any symmetric bilinear form on a
  convex set $C$ and is the sole direction used downstream (`Proposition 3.4`, `Theorem 3.5`). The
  proof of `(ii) ⇒ (i)` (`main.tex`, lines 227–231) expands
  $\langle x - b, x - b \rangle - \langle c - b, c - b \rangle = \langle x - c, x - c \rangle +
  2 \langle c - b, x - c \rangle$ and invokes $\langle x - c, x - c \rangle \ge 0$. Because
  $x - c \in C - C$ need not lie in $C - b$, positive-definiteness on $C - b$ alone does not force
  $\langle x - c, x - c \rangle \ge 0$ when $\langle \cdot, \cdot \rangle$ is indefinite on $X$.
- **Counterexample & repair** (`GeneralizedFarkas.lean`):
  - Counterexample: `errata_lemma33_converse_counterexample` on $\mathbb{R}^2$ with
    $\langle u, v \rangle = u_0 v_0 - u_1 v_1$, $C = \{(1, t) : t \in [0, 1/2]\}$, $b = (0, 0)$,
    and $c = (1, 0)$.
  - Amended theorems: `min_bilin_imp_variational` (`(i) ⇒ (ii)` unconditionally) and
    `variational_imp_min_bilin` / `min_bilin_iff_variational` (adding nonnegativity on $C - C$).

### 3. Quantifier Exchange in Theorem 3.8, Theorem 3.9, and Theorem 2.2 / Corollary 3.11 (`main.tex`, lines 197–199, 302–307, 329–361)

- **Compiled statement**: Under `(F1)`–`(F4)`, `Theorem 3.8` asserts that if
  $\hat{\mathcal{S}}(D) \ne \emptyset$,
  $\tilde{\mathcal{S}}(D) \setminus \hat{\mathcal{S}}(D) \ne \emptyset$, and $v(D) < +\infty$, then
  there exists $\hat{x} \in \mathcal{S}(P)$ with $A \hat{x} = b$; `Theorem 3.9` states the dual
  claim, and `Theorem 2.2` / `Corollary 3.11` combines both.
- **Note**: In the proof of `Theorem 3.8` (`main.tex`, lines 351–355), negating the existence
  of a single separating ray $\hat{y}$ yields for each $n \in \mathbb{N}$ a dual feasible $y^*_n$
  that may depend on $n$, so $\langle n \hat{y} + y^*_n, b \rangle$ need not diverge to $+\infty$
  when $\langle y^*_n, b \rangle \to -\infty$. Conversely, for a fixed $y^* \in
  \hat{\mathcal{S}}(D)$, scaling $n y^* \in \tilde{\mathcal{S}}(D)$ ensures
  $\langle \hat{y} + n y^*, b \rangle$ is bounded below across scaling when $\langle y^*, b \rangle
  \ge 0$ (for example when $b \in T^*$).
- **Counterexample & repair** (`MainDuality.lean`):
  - Counterexample: `errata_theorem38_theorem39_theorem22_counterexample` ($X = Y = \mathbb{R}^1$,
    $S = T = \mathbb{R}_+$, standard inner product, $A = 0$, $b = -1$, $c = 1$), where all printed
    hypotheses hold with $v(P) = v(D) = 0$, yet neither $A x = b$ nor $A^T y = c$ has a solution.
  - Amended theorems: `exists_primal_eq_of_strictRecessionDual` /
    `exists_primal_eq_of_strictRecessionDual_of_mem_posDualCone` ($\exists y^* \in
    \hat{\mathcal{S}}(D)$ with $\langle y^*, b \rangle \ge 0$, e.g. $b \in T^*$),
    `exists_dual_eq_of_strictRecessionPrimal` /
    `exists_dual_eq_of_strictRecessionPrimal_of_neg_mem_posDualCone` ($\exists x^* \in
    \hat{\mathcal{S}}(P)$ with $\langle c, x^* \rangle \le 0$, e.g. $-c \in S^*$), and
    `strong_duality_of_strictRecession` (without needing `(F4)` or
    $\tilde{\mathcal{S}} \setminus \hat{\mathcal{S}} \ne \emptyset$).

### 4. Section 4 Coordinatewise Boundary Quantifiers and $\ell^2(\mathbb{C})$ Norm Interior (`main.tex`, lines 430–431, 440–447)

- **Compiled statements**:
  1. In the finite-dimensional one-sided sector example $S = \{z \in \mathbb{C}^m: 0 \le \arg z \le
     \alpha\}$ (`main.tex`, lines 430–431), the text writes *"if $0 < \arg z < \alpha$ and
     $0 > \arg w > -\beta$ (for at least one coordinate)"* for `Theorem 2.1` and writes
     $\arg \hat{z} \equiv \alpha$, $\arg \hat{w} \equiv -\beta$ (when non-real) for the boundary.
  2. In the infinite-dimensional sequence-space example (`main.tex`, lines 440–447), the text
     states that `(F1)` holds by definition for $S = \{z \in \ell^2(\mathbb{C}): |\arg z_i| \le
     \alpha_i\}$ with $\alpha_i \in (0, \pi / 2)$.
- **Discrepancies**:
  1. For the product cone $S \subset \mathbb{C}^m$, membership in $\mathrm{int}(S)$ requires
     $0 < \arg z_j < \alpha_j$ in *every* coordinate $j$, and membership in $\partial S$ means
     $z \in S$ with *at least one* coordinate satisfying $\arg z_j = 0$ or $\arg z_j = \alpha_j$.
  2. In $\ell^2(\mathbb{C})$ equipped with its norm topology, every open $\ell^2$-ball around any
     $z \in \ell^2(\mathbb{C})$ contains a sequence perturbed at a sufficiently large coordinate
     $N$ to a negative real number (argument $\pi > \alpha_N$), so $\mathrm{int}(S) = \emptyset$
     and `(F1)` does not hold in the $\ell^2(\mathbb{C})$ norm topology.
- **Formalized characterizations & disproof** (`ComplexLP.lean`):
  - Finite-dimensional interior and frontier characterizations:
    `mem_interior_posArgSectorCone_iff`, `mem_frontier_posArgSectorCone_iff`,
    `mem_interior_negArgSectorCone_iff`, `mem_frontier_negArgSectorCone_iff`,
    `complex_primalOptimalSet_subset_frontier`, `complex_dualOptimalSet_subset_frontier`.
  - Infinite-dimensional $\ell^2(\mathbb{C})$ norm-interior emptiness:
    `interior_lp2_sectorCone_eq_empty`.

### 5. Section 5 Volterra Dual Kernel Transpose, Support Convention, and One-Sided Branches in Theorem 5.2 (`main.tex`, lines 468, 474, 496, 500, 506–514)

- **Compiled statements**:
  1. Problem `(D^*)` (`main.tex`, line 468), the standing kernel hypothesis *"equal to $0$ for
     $s > t$"* (`main.tex`, line 474), the dual operator formula (`main.tex`, line 496), the
     displayed Fubini identity (`main.tex`, line 500), and `Theorem 5.2` (`main.tex`, line 510)
     write the dual Volterra integral as $\int_0^t K(s, t) y(s)\,ds$.
  2. `Theorem 5.2` asserts that if either `(i)` $B(t) \le 0$, $K(s, t) \ge 0$, $b \in T^*$ or
     `(ii)` $B(t) \ge 0$, $K(s, t) \le 0$, $-c \in S^*$ holds, then optimal solutions $x^*, y^*$
     exist satisfying *both* $A x^* = b$ and $A^T y^* = c$ almost everywhere on $[0, T]$, with
     $v(P^*) = v(D^*)$.
- **Discrepancies**:
  1. Applying Fubini's theorem to $\int_0^T (\int_t^T x(s) K(s, t)\,ds) y(t)\,dt$ over
     $0 \le t \le s \le T$ yields $\int_0^T x(t) (\int_0^t K(t, s) y(s)\,ds)\,dt$ (with transposed
     kernel arguments $K(t, s)$ and convention $K(t, s) = 0$ for $s > t$, i.e. $K(s, t) = 0$ for
     $s < t$, as in Grinold 1970 p. 84 and Levinson 1966 p. 78). Under the literal printed
     convention $K(s, t) = 0$ for $s > t$, the primal integral $\int_t^T x(s) K(s, t)\,ds$ vanishes
     almost everywhere while $\int_0^t K(s, t) y(s)\,ds$ need not vanish, violating `main.tex`
     line 500.
  2. In `Theorem 5.2`, branch `(i)` establishes $-A^T y \in S^*$ for $y \in T$ together with
     $b \in T^*$, which gives $A x^* = b$ and $v(P^*) = v(D^*)$ (indeed $b = 0$ a.e. whenever
     `(P^*)` is feasible), but places no sign condition on $c$ and does not imply $A^T y^* = c$.
     Symmetrically, branch `(ii)` gives $A^T y^* = c$ and $v(P^*) = v(D^*)$, but does not imply
     $A x^* = b$. Both operator equations hold simultaneously when `(i)` and `(ii)` both hold.
- **Counterexamples & repairs** (`ContinuousLPOps.lean`, `ContinuousLP.lean`):
  - Untransposed-kernel counterexample: `continuousLP_errata_untransposed_adjoint` ($B = 0$,
    $K(s, t) = \mathbf{1}_{s \le t}$ satisfying $K(s, t) = 0$ for $s > t$ and $0 \le K \le 1$, and
    $x = y = 1$ on $[0, 1]$, giving $0 \ne -1/2$); repaired operator and Fubini adjoint theorem
    (restricting integration directly to $t \le s$ and $s \le t$ for arbitrary bounded measurable
    $K$): `continuousLPDualOp`, `continuousLP_adjoint`.
  - Branch `(i)` and `(ii)` counterexamples: `continuousLP_errata_branch_i_not_dual_eq` ($B = 0,
    K = 0, b = 0, c = 1$) and `continuousLP_errata_branch_ii_not_primal_eq` ($B = 0, K = 0, b = -1,
    c = 0$).
  - Amended theorems: `continuousLP_repaired_strong_duality_i`,
    `continuousLP_repaired_strong_duality_ii`, and `continuousLP_repaired_strong_duality`.

### 6. Everywhere Continuity of $B(t)$ in Theorem 5.1 (`main.tex`, lines 484–485)

- **Compiled statement**: `Theorem 5.1` (citing Grinold 1970 Theorem 3.4 and Levinson 1966
  Theorem 3) states that if `(5.1)` and `(5.2)` hold and $B(t), b(t), c(t), K(s, t)$ are continuous
  at almost all $t \in [0, T]$ and almost all $(s, t) \in [0, T]^2$, then $v(P^*) = v(D^*)$.
- **Note**: Both cited papers (Levinson 1966 Theorem 3, p. 79; Grinold 1970 Theorem 3.4,
  p. 91) assume $B(t)$ is continuous *everywhere* on $[0, T]$ (while $b, c, K$ may be bounded
  measurable and almost-everywhere continuous), so that `(5.1)` on compact $[0, T]$ yields a
  uniform positive lower bound on the columns of $B(t)$. If $B(t)$ is allowed a discontinuity on a
  null set (such as $t = 0$), `(5.1)` at every $t \in [0, T]$ no longer prevents $B(t) \to 0$ as
  $t \to 0^+$, which can make `(P^*)` infeasible in $L^\infty([0, T])$ while `(D^*)` has finite
  optimal value.
- **Counterexample & repair** (`ContinuousLPDuality.lean`, `ContinuousLPExamples.lean`):
  - Counterexample: `continuousLP_errata_ae_continuous_B_duality_gap` on $[0, 1]$ with
    $B(0) = 1$, $B(t) = t$ for $t \in (0, 1]$, $K = 0$, $b(t) = \sqrt{t}$, and $c(t) = 1$: `(5.1)`,
    `(5.2)`, almost-everywhere continuity of $B$, and everywhere continuity of $b, c, K$ all hold,
    yet `primalFeasible = ∅` (`primalVal = ⊤`) while $0 \le \mathrm{dualVal} \le 3 < \top$.
  - Amended theorems: `continuousLP_strong_duality_ae_continuous` ($B$ continuous everywhere on
    $[0, T]$; $b, c, K$ bounded measurable and almost-everywhere continuous) and
    `continuousLP_strong_duality_of_continuous` ($B, b, c, K$ continuous everywhere).

## Source & Attribution

- **Title**: *Duality theory and characterizations of optimal solutions for a class of conic linear problems*
- **Author(s)**: Nick Dimou
- **Copyright**: Copyright © 2022 Nick Dimou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02522 (`arXiv:2211.02522v2`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, lemmas, propositions, theorems, corollaries, and examples in Sections
1–5 of `arXiv:2211.02522v2` are formalized under standard Lean axioms without external axiom
extensions or open-conjecture hypotheses:

- **Section 1 & Section 2 (`ConicSetup.lean`, `MainDuality.lean`)**: Conic linear primal–dual pair
  `(P)` and `(D)` over arbitrary real modules equipped with symmetric bilinear pairings (bridged to
  `ProperCone.ineqPrimalFeasible`, `ProperCone.ineqDualFeasible`, `ProperCone.ineqPrimalOptVal`, and
  `ProperCone.ineqDualOptVal` in `PaperLib.Optimization.Conic.BanachDuality`), weak duality
  `(1.3)`, structural hypotheses `(F1)`–`(F4)`, and dual Slater conic duality in complete real
  Hilbert spaces (`PaperLib.Optimization.Conic.Duality`).
- **Section 3 (`GeneralizedFarkas.lean`, `MainDuality.lean`)**: Variational characterization of
  minimum-norm attainment (`Lemma 3.3`), strict hyperplane separation without cone closure
  (`Proposition 3.4`), first and second generalized Farkas alternatives (`Theorem 3.5`,
  `Theorem 3.6`), maximum-attainment variants `(1.2)a–c`, interior-optimal solvability and strong
  duality (`Theorem 3.1`, `Theorem 3.2`, `Theorem 2.1` / `Corollary 3.7`), geometric boundary
  characterizations, the cone-complement alternative (`Lemma 3.10`), and repaired strict-recession
  duality (`Theorem 3.8`, `Theorem 3.9`, `Theorem 2.2` / `Corollary 3.11`).
- **Section 4 (`ComplexLP.lean`)**: Complex linear programming over `Fin m → ℂ` and `Fin n → ℂ`
  with the real-part Hermitian pairing, two-ray polyhedral wedge/sector cones and their exact
  positive dual cone $S_\alpha^* = S_{(\pi/2)e - \alpha}$, Levinson's complex linear programming
  strong duality (`Theorem 4.1`), one-sided sector cones with coordinatewise interior and frontier
  characterizations, complex matrix-game cones, and emptiness of the $\ell^2(\mathbb{C})$-norm
  interior of infinite-dimensional coordinatewise sector cones.
- **Section 5 (`ContinuousLPOps.lean`, `ContinuousLP.lean`, `ContinuousLPDiscretization.lean`,
  `ContinuousLPDuality.lean`, `ContinuousLPExamples.lean`)**: Continuous linear programming on
  $(L^\infty_+[0, T])^m$ and $(L^\infty_+[0, T])^n$, Volterra integral operators and their Fubini
  adjoint identity, Grinold–Levinson strong duality (`Theorem 5.1`) proved via finite-horizon
  linear programming discretization, discrete Gronwall bounds, and weak $L^2([0, T])$ compactness
  (`PaperLib.Optimization.Conic.ReflexiveCone`), plus repaired `Theorem 5.2` and compiling
  counterexamples for all statement discrepancies documented in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2211_02522.lean` | Top-level export module |
| `Papers/arxiv_2211_02522/ConicSetup.lean` | Section 2 setup, cones, `(F1)`–`(F4)`, weak duality, non-closed solid cone witness |
| `Papers/arxiv_2211_02522/GeneralizedFarkas.lean` | `Lemma 3.3`, `Proposition 3.4`, `Theorem 3.5`, `Theorem 3.6`, `(1.2)a–c` |
| `Papers/arxiv_2211_02522/MainDuality.lean` | Section 1 Slater duality, `Theorem 3.1`, `Theorem 3.2`, `Theorem 2.1`, boundary lemmas, `Lemma 3.10`, repaired `Theorem 3.8`/`3.9`/`2.2` |
| `Papers/arxiv_2211_02522/ComplexLP.lean` | Section 4 complex pairing, sector/wedge cones, `Theorem 4.1`, one-sided boundary characterizations, `complexGameCone`, $\ell^2(\mathbb{C})$ norm-interior emptiness |
| `Papers/arxiv_2211_02522/ContinuousLPOps.lean` | Section 5 $L^\infty([0, T])$ cones, pairing, `(F1)`/`(F2)`/`(F4)`, Volterra operators, Fubini adjoint |
| `Papers/arxiv_2211_02522/ContinuousLP.lean` | Repaired `Theorem 5.2`, Volterra kernel and branch counterexamples, nontrivial witness |
| `Papers/arxiv_2211_02522/ContinuousLPDiscretization.lean` | Uniform time-grid Darboux convergence, discrete LP approximations, discrete Gronwall bound |
| `Papers/arxiv_2211_02522/ContinuousLPDuality.lean` | Weak $L^2([0, T])$ compactness and continuous LP strong duality (`Theorem 5.1`) |
| `Papers/arxiv_2211_02522/ContinuousLPExamples.lean` | Counterexample for a.e.-continuous $B(t)$ in `Theorem 5.1` and non-degenerate Volterra witness |
