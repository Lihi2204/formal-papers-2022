# Duality for Composite Optimization Problem within the Framework of Abstract Convexity (`arXiv:2209.02177`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of The Hung Tran and Ewa Bednarczuk, *Duality for Composite Optimization
Problem within the Framework of Abstract Convexity* (`arXiv:2209.02177`, submitted 2022-09-05).

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing The Hung
Tran and Ewa Bednarczuk, *Duality for Composite Optimization Problem within the Framework of
Abstract Convexity* (`arXiv:2209.02177`, `paper3_main.tex`,
submitted 2022-09-05). Each item below is accompanied by a compiling sharp amended theorem (and,
for substantive gaps/refutations, a compiling Lean counterexample on proper extended-real functions
satisfying all stated assumptions of the paper) inside `namespace Papers.arxiv_2209_02177`.

### 1. Theorem 4.4 (Section 4, `paper3_main.tex` L736--781): Domain and sign typos

* **Note**: Theorem 4.4 contains two typographical errors in its statement:
  1. The hypothesis writes $x \in \mathrm{dom}\, g \cap L(\mathrm{dom}\, f)$ (a subset of $Y$),
     whereas $x \in X$ and the proof requires $x \in \mathrm{dom}\, f$ and $Lx \in \mathrm{dom}\, g$
     (`x ∈ Convex.effectiveDomain f ∧ L x ∈ Convex.effectiveDomain g`).
  2. Condition `(ii)` writes
     $-\mathrm{val}(\mathrm{CP}) = (f + g \circ L)^*_\Phi(0) = \inf_{\psi \in \Psi}((f + \psi \circ L)^*_\Phi(0) + g^*_\Psi(\psi)) = \mathrm{val}(\mathrm{DCP}) < +\infty$,
     omitting the minus sign on $\mathrm{val}(\mathrm{DCP})$; the intended equality (as in
     Theorems 4.2 and 4.3) is $= -\mathrm{val}(\mathrm{DCP})$.
* **Lean amended theorems**: `Papers.arxiv_2209_02177.zeroDualityGap_and_isMin_of_exists_epsSubdiff_pair`,
  `Papers.arxiv_2209_02177.zeroDualityGap_and_isMin_iff_exists_epsSubdiff_pair`, and
  `Papers.arxiv_2209_02177.zeroDualityGap_and_isMin_of_exact_cancellation` (`ConjugateDuality.lean`).

### 2. Corollary 4.6 (Section 4.1, `paper3_main.tex` L830--871): Converse `(ii) ⇒ (i)` for `a > 0`

* **Note**: Corollary 4.6 states an equivalence `(i) ⇔ (ii)` for all `a ≥ 0` and `b ∈ ℝ`
  on the homogeneous quadratic classes $\Phi_{Q,a}$ and $\Psi_{Q,b}$. While the forward direction
  `(i) ⇒ (ii)` holds for all `a ≥ 0` (noting that in the proof at L860--862,
  $a\|x\|^2 + \langle u_\varepsilon + L^* v_\varepsilon, x\rangle + \varepsilon \ge 0$ for all $x$
  yields $\|u_\varepsilon + L^* v_\varepsilon\|^2 \le 4 a \varepsilon$ rather than
  $u_\varepsilon = -L^* v_\varepsilon$, which is still sufficient for `(i) ⇒ (ii)`), the converse
  `(ii) ⇒ (i)` does not hold when `a > 0`. Taking $X = Y = \mathbb{R}$, $L = \mathrm{id}$,
  $a = 1$, $b = 0$, $f(x) = 2(x - 1)^2$, and $g(y) = 0$, condition `(ii)` holds (both sides equal
  $0 < +\infty$), whereas for small $\varepsilon > 0$ no $x_\varepsilon, u_\varepsilon, v_\varepsilon$
  can satisfy condition `(i)`: $g \equiv 0$ forces $v_\varepsilon = 0$, while
  $\phi_\varepsilon \in \partial_{\varepsilon, \Phi_{Q,1}} f(x_\varepsilon)$ forces
  $a x_\varepsilon^2 + u_\varepsilon x_\varepsilon$ to be bounded away from $0$ when combined with
  $x^2 + u_\varepsilon x \ge -\varepsilon$.
* **Lean counterexample**: `Papers.arxiv_2209_02177.cor_quad_converse_counterexample`
  (`ConjugateDuality.lean`).
* **Lean amended theorems**: `Papers.arxiv_2209_02177.cor_quad_forward` (`(i) ⇒ (ii)` for all
  `a ≥ 0`, `b ∈ ℝ`) and `Papers.arxiv_2209_02177.cor_quad_iff_of_zero` (full equivalence
  `(i) ⇔ (ii)` when `a = 0`).

### 3. Corollary 5.3(c) (Section 5, `paper3_main.tex` L1203, L1278--1298): Missing sum equality `φ₁ + φ₂ = φ`

* **Note**: In Corollary 5.3, condition (c) assumes that for $(\phi, r) \in
  \mathrm{epi}(f + g \circ L)^*_\Phi$ and $\bar\psi \in \Psi$, there exist $\phi_1, \phi_2 \in \Phi$
  such that $\phi - \bar\psi \circ L \ge \phi_1$ and $\bar\psi \circ L \ge \phi_2$. At L1292, the
  proof adds $(\phi_2, (g \circ L)^*_\Phi(\phi_2))$ and
  $(\phi_1, r - (g \circ L)^*_\Phi(\phi_2))$ to obtain $(\phi, r)$, which requires
  $\phi_1 + \phi_2 = \phi$ rather than merely $\phi_1 + \phi_2 \le \phi$. Without
  $\phi_1 + \phi_2 = \phi$, taking $X = Y = \mathbb{R}$, $L = \mathrm{id}$,
  $\Phi = \{c \mid c \in \mathbb{R}\}$ (constant functions),
  $\Psi = \{a \sin(\cdot) + c \mid a, c \in \mathbb{R}\}$, $f = \sin$, and $g = -\sin$, strong
  duality (ii) and condition (c) both hold, yet $(0, 0) \in \mathrm{epi}(f + g)^*_\Phi$ does not
  belong to $\mathrm{epi}\, f^*_\Phi + \mathrm{epi}\, g^*_\Phi$ (every element in the latter sum
  has second coordinate at least $2$).
* **Lean counterexample**: `Papers.arxiv_2209_02177.cor_epi_converse_cond_c_counterexample`
  (`StrongDuality.lean`).
* **Lean amended theorem**: `Papers.arxiv_2209_02177.cor_epi_converse_of_cond_c_repaired`
  (adding $\phi_1 + \phi_2 = \phi$, plus $\Phi + \Phi \subseteq \Phi$ for the reverse inclusion).

### 4. Corollary 5.3(d) (Section 5, `paper3_main.tex` L1204--1209, L1300--1326): Missing vertical closure

* **Note**: Under condition (d), the proof at L1324 shows that for every
  $\varepsilon_1, \varepsilon_2 > 0$,
  $(\phi, r + \varepsilon_1 + \varepsilon_2) \in \mathrm{epi}\, f^*_\Phi + \mathrm{epi}(g \circ L)^*_\Phi$.
  Concluding $(\phi, r) \in \mathrm{epi}\, f^*_\Phi + \mathrm{epi}(g \circ L)^*_\Phi$ requires
  the sum set to be closed from above in the vertical ($r$) coordinate. Taking
  $X = Y = \mathbb{R}$, $L = \mathrm{id}$,
  $\Phi = \{q \arctan(\cdot) + c \mid q \in \mathbb{Q},\, c \in \mathbb{R}\}$,
  $\Psi = \{a \arctan(\cdot) + c \mid a, c \in \mathbb{R}\}$, $f = -\sqrt{2}\arctan$, and
  $g = \sqrt{2}\arctan$, both (ii) and condition (d) hold, yet
  $(0, 0) \in \mathrm{epi}(f + g)^*_\Phi$ is not in
  $\mathrm{epi}\, f^*_\Phi + \mathrm{epi}\, g^*_\Phi$ because $\sqrt{2} \notin \mathbb{Q}$ makes
  every rational approximation strictly positive in height.
* **Lean counterexample**: `Papers.arxiv_2209_02177.cor_epi_converse_cond_d_counterexample`
  (`StrongDuality.lean`).
* **Lean amended theorems**: `Papers.arxiv_2209_02177.cor_epi_converse_of_cond_d_repaired`
  (showing $(\phi, r + \varepsilon) \in \mathrm{epi}\, f^*_\Phi + \mathrm{epi}(g \circ L)^*_\Phi$
  for all $\varepsilon > 0$) and `Papers.arxiv_2209_02177.cor_epi_converse_of_cond_d_eq` (full
  epigraph equality when $\mathrm{epi}\, f^*_\Phi + \mathrm{epi}(g \circ L)^*_\Phi$ is vertically
  closed and $\Phi$ is closed under addition).

### 5. Proposition 6.2 (Section 6.1, `paper3_main.tex` L1430--1450): Missing finiteness hypothesis `f(x₀) < +∞`

* **Note**: Proposition 6.2 assumes $\inf_{x \in X}(f(x) + g^{**}_\Psi(Lx)) =
  \inf_{x \in X}(f(x) + g(Lx))$ and $\inf_{x \in X}(f(x) + g(Lx)) \ge f(x_0) + g(Lx_0)$, and in
  L1444--1446 cancels $f(x_0)$ from $f(x_0) + g(Lx_0) \le f(x_0) + g^{**}_\Psi(Lx_0)$ to deduce
  $g(Lx_0) \le g^{**}_\Psi(Lx_0)$. If $f(x_0) = +\infty$ (which can occur when
  $\mathrm{dom}\, g \cap L(\mathrm{dom}\, f) = \emptyset$, since Proposition 6.2 does not assume
  feasibility or $x_0 \in \mathrm{dom}\, f$), the cancellation is invalid: for proper
  $f, g : \mathbb{R} \to (-\infty, +\infty]$ with disjoint effective domains and a non-convex $g$
  on $\Psi = \Phi_{\mathrm{conv}}$, the hypotheses hold at a point $x_0$ where $f(x_0) = +\infty$
  and $g(x_0) \ne g^{**}_\Psi(x_0)$.
* **Lean counterexample**: `Papers.arxiv_2209_02177.prop_lagrangePrimal_isPhiConvexAt_counterexample`
  (`LagrangeDuality.lean`).
* **Lean amended theorem**: `Papers.arxiv_2209_02177.isPhiConvexAt_of_primal_eq_lagrangePrimal_of_isMin`
  (adding `f x₀ ≠ ⊤`).

### 6. Theorem 6.5 (Section 6.2, `paper3_main.tex` L1518--1715): Three missing hypotheses in `(ii) ⇒ (i)`, `(ii) ⇒ (iii)`, and `(iii) ⇒ (ii)`

Theorem 6.5 states relationships among (i) the $(\varepsilon, \Phi)/(\varepsilon, \Psi)$-subdifferential
condition, (ii) the Bednarczuk--Syga intersection property, and (iii) lower semicontinuity of the
optimal value function $V(y) = \inf_{x \in X}(f(x) + g(Lx + y))$ at $y = 0$. Three implications
require additional hypotheses beyond those stated at L1520--1536:

1. **`(ii) ⇒ (i)` requires `val(CP) > -∞`**: The statement only assumes
   $\inf_{x \in X}(f(x) + g(Lx)) < +\infty$. When $X = Y = \mathbb{R}$, $L = \mathrm{id}$,
   $f(x) = x$, $g = 0$, and $\Phi = \Psi = \Phi_{\mathrm{conv}}$, we have
   $\mathrm{val}(\mathrm{CP}) = \mathrm{val}(\mathrm{LP}) = -\infty$, so `(ii)` holds vacuously
   while `(i)` fails (as `0` is not in the $\varepsilon$-subdifferential of $x \mapsto x$ at any
   point).
   * **Lean counterexample**: `Papers.arxiv_2209_02177.thm_lagrangeIntersection_ii_to_i_counterexample`
     (`LagrangeDuality.lean`).
   * **Lean amended theorem**: `Papers.arxiv_2209_02177.epsSubdiff_of_intersectionProperty`
     (adding `primalVal f g L ≠ ⊥`).

2. **`(ii) ⇒ (iii)` requires uniform lower semicontinuity of `Ψ` at `0`**: Assuming only that each
   $\psi \in \Psi$ is individually lower semicontinuous (or even continuous) does not control
   $\psi(Lx + y) - \psi(Lx)$ uniformly over $x \in X$. For $X = Y = \mathbb{R}$, $L = \mathrm{id}$,
   $f(x) = x^2$, $g(y) = -y^2$, and $\Phi = \Psi = \Phi_{Q,\le 0}$ (continuous concave quadratics),
   every hypothesis of Theorem 6.5 and `(ii)` hold, yet $V(0) = 0$ while $V(y) = -\infty$ for all
   $y \ne 0$, so $V$ is not lower semicontinuous at $0$.
   * **Lean counterexample**: `Papers.arxiv_2209_02177.thm_lagrangeIntersection_ii_to_iii_counterexample`
     (`LagrangeDuality.lean`).
   * **Lean amended theorem**: `Papers.arxiv_2209_02177.lowerSemicontinuousAt_optValFun_of_intersectionProperty`
     (assuming uniform lower semicontinuity of each $\psi \in \Psi$ at $0$:
     $\forall \psi \in \Psi,\, \forall \varepsilon > 0,\, \exists W \in \mathcal{N}(0),\, \forall y \in W,\, \forall u \in Y,\, \psi(u + y) \ge \psi(u) - \varepsilon$).

3. **`(iii) ⇒ (ii)` requires `Ψ`-convexity of `V` at `0`**: Continuity of $V$ at $0$ and
   continuity of $\Psi$ do not guarantee zero duality gap (hence `(ii)`) when $f$ is nonconvex.
   Taking $X = Y = \mathbb{R}$, $L = \mathrm{id}$, $f(x) = (x^2 - 1)^2$, $g(y) = 2y^2$, and
   $\Phi = \Psi = \Phi_{\mathrm{conv}}$, we have $f(x) + g(x) = x^4 + 1$ and $g^{**}_\Psi = g$
   everywhere (so the perturbed biconjugate identity $\inf_{x \in X}(f(x) + g^{**}_\Psi(Lx + y)) = V(y)$ holds for all $y \in \mathbb{R}$), and $V$ is
   continuous everywhere with $V(0) = \mathrm{val}(\mathrm{CP}) = \mathrm{val}(\mathrm{LP}) = 1$,
   yet $\mathrm{val}(\mathrm{LD}) = 0 < 1 = \mathrm{val}(\mathrm{LP})$, so `(ii)` fails.
   * **Lean counterexample**: `Papers.arxiv_2209_02177.thm_lagrangeIntersection_iii_to_ii_counterexample`
     (`LagrangeDuality.lean`).
   * **Lean amended theorem**: `Papers.arxiv_2209_02177.intersectionProperty_of_optValFun_phiConvexAt_zero`
     (assuming $V$ is $\Psi$-convex at $0$ for translation-additive $\Psi$ with constants in $\Phi$).

### 7. Lemma 6.7 (Section 6.2, `paper3_main.tex` L1751--1787): `ε ≥ 0` instead of `ε > 0` and missing `val(CP) > -∞`

* **Note**: Lemma 6.7 states that $\inf_{x \in X}(f(x) + g(Lx)) =
  \inf_{x \in X}(f(x) + g^{**}_\Psi(Lx))$ holds if and only if for every $\varepsilon \ge 0$ there
  exists $x_\varepsilon \in X$ with
  $\inf_{x \in X} \sup_{\psi \in \Psi} \mathcal{L}(x, \psi) > f(x_\varepsilon) + g(Lx_\varepsilon) - \varepsilon$.
  At $\varepsilon = 0$, this strict inequality is impossible because
  $\inf_x \sup_\psi \mathcal{L}(x, \psi) \le \inf_x (f(x) + g(Lx)) \le f(x_0) + g(Lx_0)$ for every
  $x_0$ (the proof at L1767 uses $\varepsilon > 0$). Even after restricting to $\varepsilon > 0$,
  the forward implication fails when $\mathrm{val}(\mathrm{CP}) = -\infty$ (e.g. $f(x) = x$,
  $g = 0$), since $-\infty > f(x_\varepsilon) + g(Lx_\varepsilon) - \varepsilon$ has no solution.
* **Lean counterexamples**: `Papers.arxiv_2209_02177.lemma_cpEqLp_zero_eps_counterexample`
  (failure at $\varepsilon = 0$) and `Papers.arxiv_2209_02177.lemma_cpEqLp_bot_counterexample`
  (failure when `val(CP) = -∞`) (`LagrangeDuality.lean`).
* **Lean amended theorem**: `Papers.arxiv_2209_02177.cpEqLp_iff_forall_eps_exists_lt`
  (using `ε > 0` and `primalVal f g L ≠ ⊥`).

### 8. Corollary 6.8 (Section 6.2, `paper3_main.tex` L1790--1849): `inf sup` vs. `sup inf` in condition (i)

* **Note**: Corollary 6.8 states a three-way equivalence among:
  (i) $\forall \varepsilon > 0,\, \exists x_\varepsilon \in X,\, \inf_{x \in X} \sup_{\psi \in \Psi} \mathcal{L}(x, \psi) \ge f(x_\varepsilon) + g(Lx_\varepsilon) - \varepsilon$,
  (ii) the $(\varepsilon, \Phi)/(\varepsilon, \Psi)$-subdifferential condition, and
  (iii) $\mathrm{val}(\mathrm{CP}) = \mathrm{val}(\mathrm{LP}) = \mathrm{val}(\mathrm{LD}) < +\infty$.
  Condition (i) only encodes $\mathrm{val}(\mathrm{CP}) = \mathrm{val}(\mathrm{LP})$ (with finite
  primal value) and does not imply $\mathrm{val}(\mathrm{LP}) = \mathrm{val}(\mathrm{LD})$; in the
  proof at L1810--1814, the choice of $\psi_\varepsilon \in \Psi$ depends on $x$ rather than holding
  uniformly for all $x \in X$. On $X = Y = \mathbb{R}$, $L = \mathrm{id}$, $f(x) = (x^2 - 1)^2$,
  $g(y) = 2y^2$, and $\Phi = \Psi = \Phi_{\mathrm{conv}}$, we have $f(x) + g(x) = x^4 + 1$ so
  condition (i) holds with $\mathrm{val}(\mathrm{CP}) = \mathrm{val}(\mathrm{LP}) = 1$, while
  $\mathrm{val}(\mathrm{LD}) = 0 < 1$, so both `(i) ⇒ (iii)` and `(i) ⇒ (ii)` fail. In addition,
  as in Item 6.1 and Item 7, `(iii) ⇒ (ii)` requires `val(CP) > -∞` (since for $f(x) = x, g = 0$,
  all three values in `(iii)` equal $-\infty < +\infty$ while `(ii)` fails).
* **Lean counterexample**: `Papers.arxiv_2209_02177.cor_lagrangeBest_i_to_iii_counterexample`
  (`LagrangeDuality.lean`).
* **Lean amended theorems**: `Papers.arxiv_2209_02177.cor_lagrangeBest_ii_iff_iii` and
  `Papers.arxiv_2209_02177.cor_lagrangeBest_ii_to_i` (valid implications of the original
  statement, with `primalVal f g L ≠ ⊥`), and
  `Papers.arxiv_2209_02177.cor_lagrangeBest_repaired_tfae` (full three-way equivalence obtained
  by replacing $\inf_{x \in X} \sup_{\psi \in \Psi} \mathcal{L}(x, \psi)$ with
  $\sup_{\psi \in \Psi} \inf_{x \in X} \mathcal{L}(x, \psi)$ in condition (i), with
  `primalVal f g L ≠ ⊥`).

## Source & Attribution

- **Title**: *Duality for Composite Optimization Problem within the Framework of Abstract Convexity*
- **Author(s)**: The Hung Tran, Ewa Bednarczuk
- **Copyright**: Copyright © 2022 The Hung Tran, Ewa Bednarczuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.02177v1 (`arXiv:2209.02177v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers Sections 2--6 of `arXiv:2209.02177`, including all definitions,
theorems, propositions, lemmas, corollaries, remarks, and concrete worked examples
(Examples 2.4, 2.5, 3.1, 3.2, 4.7, 4.8, 5.4, 6.10, and 6.11).

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms. Where an original statement in
`arXiv:2209.02177` requires sharpened hypotheses or a corrected quantifier/order, the
formalization provides both a compiling counterexample on proper extended-real functions
satisfying the stated assumptions and a compiling sharp amended theorem; see
`## Formalization Notes` for the complete list.

## Canonical Representation

Extended-real functions $f : X \to (-\infty, +\infty]$ are represented as `f : X → EReal` with
`∀ x, f x ≠ ⊥`, built on top of the shared abstract-convexity infrastructure in
`PaperLib.Analysis.AbstractConvexity.Basic`,
`PaperLib.Analysis.AbstractConvexity.Variational`, and
`PaperLib.Analysis.AbstractConvexity.Conjugate`.

## Module Map

### Shared Abstract Convexity Infrastructure

| Module | Contents |
|---|---|
| `PaperLib.Analysis.AbstractConvexity.Conjugate` | $\Phi$-support sets, $\Phi$-convexity at a point and globally, $\Phi$-conjugates and $\Phi$-biconjugates, Generalized Moreau Theorem, $(\varepsilon, \Phi)$-subdifferentials, Fenchel--Young characterization, Bednarczuk--Syga intersection property and convex-combination characterization. |

### Paper Formalization (`namespace Papers.arxiv_2209_02177`)

| Module | Paper Section(s) | Main Formalized Results |
|---|---|---|
| `Papers/arxiv-2209.02177/Preliminaries.lean` | Sections 2--3 | Theorem 2.3 (`moreau_phiConvex_iff`), Proposition 2.8 (`effectiveDomain_phiConjugate_eq_iInter_phiEpsSubdiff`), Examples 2.4 & 2.5 (`phiConv`, `phiQuad`, `isWeaklyConvex_of_isPhiConvex_phiQuad`), Definition 2.6 (`IsWeaklyConvex`, `isWeaklyConvex_iff_secant_hilbert`), composite problem `(CP)`, perturbation $\beta$, coupling $c$, conjugate dual `(DCP)` (`primalVal`, `dualVal`, `couplingConjugate_eq_add`), Examples 3.1 & 3.2. |
| `Papers/arxiv-2209.02177/ConjugateDuality.lean` | Section 4 | Weak duality Theorem 4.1 (`phiConjugate_add_comp_le_iInf`, `dualVal_le_primalVal`), zero duality gap Theorems 4.2--4.4 (`zeroDualityGap_iff_exists_epsSubdiff`, `zeroDualityGap_iff_exists_epsSubdiff_pair`, `zeroDualityGap_and_isMin_iff_exists_epsSubdiff_pair`), Remark L783, weak convexity stability Proposition 4.5 (`isWeaklyConvex_sub_mul_norm_comp_sq`), and quadratic classes Corollary 4.6 (`cor_quad_forward`, `cor_quad_iff_of_zero`, `cor_quad_converse_counterexample`). |
| `Papers/arxiv-2209.02177/StrongDuality.lean` | Section 5 | Conjugate epigraphs Definition 5.1 (`phiConjugateEpi`, `epiSum`), epigraphical strong duality Theorem 5.2 (`strongDuality_of_epi_decomp`, `epi_decomp_of_strongDuality`, `strongDuality_iff_epi_decomp`, `strongDuality_at_zero_of_epi_decomp`), Corollary 5.3 parts (a)--(d) with adjusted formulations and counterexamples for (c) and (d), and Remark L1332--1333. |
| `Papers/arxiv-2209.02177/LagrangeDuality.lean` | Section 6 | Lagrangian weak duality Theorem 6.1 (`lagrangeDualVal_le_lagrangePrimalVal`), Proposition 6.2 (repaired & counterexample), Bednarczuk--Syga Theorem 6.3 (`lagrangeZeroGap_iff_intersectionProperty`, `thm_intersection_id`) & Lemma 6.4, optimal value function and Theorem 6.5 (forward implications, adjusted formulations, and counterexamples), Proposition 6.6, Lemma 6.7 (repaired & counterexamples), Corollary 6.8 (repaired three-way equivalence & counterexample), Proposition 6.9, and Remark L1882. |
| `Papers/arxiv-2209.02177/Examples.lean` | Sections 4--6 | Concrete worked examples: Example 4.7 (`example_4_7_part1`, `example_4_7_part2`), Example 4.8 (`example_4_8`), Example 5.4 (`example_5_4`), Example 6.10 (`example_6_10`), and Example 6.11 (`example_6_11`). |
| `Papers/arxiv-2209.02177.lean` | All | Public umbrella module re-exporting all five paper modules. |
