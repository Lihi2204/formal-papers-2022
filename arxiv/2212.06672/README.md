# Existence of an attractor and Horseshoe in multidimensional Hénon map

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `ms.tex` (`arXiv:2212.06672v1`).

### 1. Corollary 1, Eq. (8) (Section 2)

- **Compiled statement**: For $(x, y) \in D_\alpha$ ($\alpha^- < x < \alpha^+$, $\|y\|_1 < \gamma$), the image $(\bar{x}, \bar{y}) = T(x, y)$ is stated in Eq. (8) to satisfy the strict inequalities
  $$f(x) - \|y\|_1 < \bar{x} < f(x) + \|y\|_1.$$
- **Note**: Because $\bar{x} = f(x) + \sum_{i=1}^n y_i$ and $|\sum_{i=1}^n y_i| \le \|y\|_1$, equality holds whenever $y = 0$ (and more generally whenever all coordinates $y_i$ have the same sign).
- **Counterexample**: [`erratum_corollary_1_counterexample`](Papers/arxiv_2212_06672/WitnessesAndErrata.lean) exhibits $n = 2$, $f(x) = 0$, $b = 1/4$, $a_0 = 1/4$, $a_{\mathrm{bd}} = 1/2$, $(\alpha^-, \alpha^+) = (-1, 1)$, and $(0, 0) \in D_\alpha$, where all standing and local hypotheses hold while $f(0) - \|0\|_1 < \bar{x}$ fails.
- **Amended formalization**: [`corollary_1_bounds`](Papers/arxiv_2212_06672/MapAndAuxiliary.lean) establishes the sharp non-strict inequalities $f(x) - \|y\|_1 \le \bar{x} \le f(x) + \|y\|_1$ together with $\|y\|_1 < \gamma$ and $\|\bar{y}\|_1 < \gamma$.

### 2. Theorem 1, Eq. (11) (Section 3)

- **Compiled statement**: Assuming $\alpha^- + \gamma \le f(x) \le \alpha^+ - \gamma$ on the open interval $D_x = (\alpha^-, \alpha^+)$ (Eq. (11)), Theorem 1 concludes that $T$ has an attractor $A \subset D_\alpha$.
- **Note**: Under non-strict inequalities on $f$, the closed-box trapping attractor $A = \bigcap_{k \ge 0} T^k(\overline{D_\alpha})$ can meet the boundary $\partial D_\alpha$, and $\bigcap_{k \ge 0} T^k(D_\alpha)$ can be empty.
- **Counterexample**: [`erratum_theorem_1_boundary_attractor_counterexample`](Papers/arxiv_2212_06672/WitnessesAndErrata.lean) takes $n = 1$, $b = 1/2$, $a_{\mathrm{bd}} = 0$, $(\alpha^-, \alpha^+) = (-1, 1)$, $\gamma = 1/2$, and $f(x) = -1/2$. All standing and trapping hypotheses hold and $T(D_\alpha) \subseteq D_\alpha$, yet $p^* = (-1, -1/2) \in \partial D_\alpha$ is a fixed point in `trappingAttractor T (closedDomainAlpha ...)` and $\bigcap_{k \ge 0} T^k(D_\alpha) = \emptyset$.
- **Amended formalization**: [`theorem_1_mapsTo_domainAlpha`](Papers/arxiv_2212_06672/Attractors.lean) proves $T(D_\alpha) \subseteq D_\alpha$, [`theorem_1_closedDomain_attractor`](Papers/arxiv_2212_06672/Attractors.lean) establishes the compact invariant attractor inside `closedDomainAlpha`, and [`lemma_2_attractor_domainAlpha`](Papers/arxiv_2212_06672/Attractors.lean) recovers strict interior containment $A \subseteq D_\alpha$ under strict clearance and $b \neq 0$.

### 3. Theorem 2, Eqs. (15)–(16) (Section 4.1)

#### 3(a). Missing parameter constraint $|b| < 1 - a$

- **Compiled statement**: Under the standing conditions $|b| < 1$ and $|a_i| < a < 1$ (Eq. (3)), Theorem 2 assumes only $0 < \mu < 2(1 - |b|/(1 - a))^2$ (Eq. (15)) and defines $D$ (Eq. (16)) with bounds $\alpha = \mu(1 - a)/(1 - a - |b|)$ and $\gamma = \mu|b|/(1 - a - |b|)$.
- **Note**: When $|b| > 1 - a$ (which is consistent with $|b| < 1$ whenever $a > 0$), one has $1 - a - |b| < 0$ while $2(1 - |b|/(1 - a))^2 > 0$, yielding $\alpha < 0$, $\gamma < 0$, and an empty domain $D = \emptyset$.
- **Counterexample**: [`erratum_theorem_2_missing_bound_counterexample`](Papers/arxiv_2212_06672/WitnessesAndErrata.lean) verifies this at $n = 1$, $a_{\mathrm{bd}} = 1/2$, $b = 3/4$, and $\mu = 1/8$.
- **Amended formalization**: [`theorem_2_quadratic_attractor`](Papers/arxiv_2212_06672/Attractors.lean) explicitly includes $|b| < 1 - a_{\mathrm{bd}}$.

#### 3(b). Boundary period-2 orbit on $\partial D$

- **Compiled statement**: Theorem 2 asserts that $D$ is an invariant domain containing an attractor $A$.
- **Note**: Even when $|b| < 1 - a$ and $0 < \mu < 2(1 - |b|/(1 - a))^2$ hold, $D$ is forward-invariant ($T(D) \subseteq D$), but the compact attractor $A = \bigcap_{k \ge 0} T^k(\overline{D})$ can meet $\partial D$.
- **Counterexample**: [`erratum_theorem_2_boundary_period2_counterexample`](Papers/arxiv_2212_06672/WitnessesAndErrata.lean) exhibits $n = 1$, $a_{\mathrm{bd}} = 0$, $b = 1/3$, and $\mu = 4/9$ ($\alpha = 2/3$, $\gamma = 2/9$), where $p_0 = (0, 2/9)$ and $p_1 = (2/3, 0)$ form a period-2 orbit in $\partial D \cap \mathrm{trappingAttractor}\ T\ \overline{D}$.
- **Amended formalization**: [`theorem_2_quadratic_attractor`](Papers/arxiv_2212_06672/Attractors.lean) establishes invariance of both $D$ and $\overline{D}$ together with existence of the compact invariant attractor $A \subseteq \overline{D}$.

### 4. Section 5 proof-sketch inequalities

- **Discrepancy (a)**: In solving $f(x) - \gamma < \alpha^-$ for $f(x) = \mu - x^2$ and $\alpha^- = -(\mu - \gamma)$, Section 5 writes $|x| > \sqrt{2(\mu + \gamma)}$ (and later writes $\bar{x}(\alpha^-) < -(\mu - 1)$). The inequality $f(x) - \gamma < -(\mu - \gamma)$ is $|x| > \sqrt{2(\mu - \gamma)}$, whereas $|x| > \sqrt{2(\mu + \gamma)}$ is the stronger condition (when $\gamma \ge 0$) ensuring $f(x) + \gamma < -(\mu - \gamma)$ and thus $\bar{x} < -(\mu - \gamma)$ for all $\|y\|_1 \le \gamma$.
- **Discrepancy (b)**: The proof sketch states $\bar{x} > \mu - \gamma$ on $x \in (-\sqrt{2\gamma}, \sqrt{2\gamma})$ for any fixed $y \in D_y$. When $\sum_{i=1}^n y_i < 0$, points near $\pm\sqrt{2\gamma}$ satisfy $\bar{x} < \mu - \gamma$ (witnessed by [`exists_mem_domainY_sqrt_gamma_fst_lt`](Papers/arxiv_2212_06672/Horseshoe.lean)). Uniform crossing $\bar{x} > \mu - \gamma$ holds on $|x| < \sqrt{\gamma - \|y\|_1}$ (and at $x = 0$), which suffices for [`theorem_4_smale_horseshoe`](Papers/arxiv_2212_06672/Horseshoe.lean).

### 5. Section 6.2 limiting $b = 0$ iteration count

- **Compiled statement**: For the limiting map $L(0, y) = A y$ at $b = 0$ (Eq. (44)), Section 6.2 states that in $(n - 1)$ iterations the vector $y$ reaches the zero fixed point.
- **Note**: For $y \in \mathbb{R}^n$, $A^n y = 0$ in general ([`lowerShiftMulVec_iterate_n_eq_zero`](Papers/arxiv_2212_06672/SmallBPersistence.lean)), whereas $(n - 1)$ iterations can still leave the last coordinate $y_{n-1}$ nonzero when $n \ge 2$ and $a_i, y_0 \neq 0$ (and $0$ iterations leave $y \neq 0$ unchanged when $n = 1$).
- **Counterexample**: [`exists_lowerShiftMulVec_iterate_pred_ne_zero`](Papers/arxiv_2212_06672/SmallBPersistence.lean) exhibits $n = 2$, $a_0 = 1/2$, and $y = (1, 0)$, where $(A^{2 - 1} y)_1 = 1/2 \neq 0$.
- **Amended formalization**: [`lowerShiftMulVec_iterate_eq_zero_of_le`](Papers/arxiv_2212_06672/SmallBPersistence.lean) and [`lowerShiftMulVec_iterate_n_eq_zero`](Papers/arxiv_2212_06672/SmallBPersistence.lean) establish $A^k y = 0$ for all $k \ge n$.

### 6. Section 6.2 $b = 0$ characteristic determinant sign

- **Compiled statement**: At $b = 0$, Eq. (45) writes $\Delta_{n+1} = s^n(s - f'_x)$.
- **Note**: With $\Delta_{n+1}(s) = \det(J - sE)$ (Eq. (38)), the closed-form identity Eq. (42) gives $(-1)^{n+1} \Delta_{n+1}(s) = s^n(s - f'_x)$, so $\Delta_{n+1}(s) = (-1)^{n+1} s^n(s - f'_x)$, differing by a factor of $-1$ when $n$ is even.
- **Counterexample**: [`erratum_charpoly_b_zero_sign_counterexample`](Papers/arxiv_2212_06672/WitnessesAndErrata.lean) verifies at $n = 2$, $f'_x = 0$, $a_0 = 1/4$ that $\Delta_3(1) = -1 \neq 1$.
- **Amended formalization**: [`deltaPoly_b_zero`](Papers/arxiv_2212_06672/CharacteristicMultipliers.lean) establishes $\Delta_{n+1}(s) = (-1)^{n+1} s^n(s - f'_x)$ and [`charpoly_henonJacobianMatrix_b_zero`](Papers/arxiv_2212_06672/CharacteristicMultipliers.lean) establishes $\chi_J(s) = s^n(s - f'_x)$.

## Source & Attribution

- **Title**: *Existence of an attractor and Horseshoe in multidimensional Hénon map*
- **Author(s)**: Dina A. Grechko, Vladimir N. Belykh, Nikita V. Barabash
- **Copyright**: Copyright © 2022 Dina A. Grechko, Vladimir N. Belykh, Nikita V. Barabash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.06672 (`arXiv:2212.06672v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, lemmas, corollaries, remarks, and theorems in Sections 1–6 of `arXiv:2212.06672v1`, together with concrete 3-D ($n = 2$) parameter witnesses and compiling counterexamples for minor statement discrepancies recorded in `## Formalization Notes`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms or external theorem assumptions.

## Module Structure

| Paper Section | Module | Main Mathematical Content |
|:--- |:--- |:--- |
| Sections 1–2 | [`MapAndAuxiliary.lean`](Papers/arxiv_2212_06672/MapAndAuxiliary.lean) | $(n+1)$-D Hénon-like map `henonMap`, normalized lower shift matrix $A$, generalized delay-shift conjugacy, inverse homeomorphism, domains $D_x, D_y, D_\alpha, D$, auxiliary 1-D maps $f^\pm$, Lemma 1, Corollaries 1–2 |
| Sections 3–4 | [`Attractors.lean`](Papers/arxiv_2212_06672/Attractors.lean) | Closed trapping box `closedDomainAlpha`, compact invariant Hausdorff-limit attractor `trappingAttractor`, Theorem 1, Lemma 2, Theorem 2 (quadratic), Theorem 3 (cubic), cubic saddle-node remark |
| Section 5 | [`Horseshoe.lean`](Papers/arxiv_2212_06672/Horseshoe.lean) | Balanced horseshoe parameters, arc-crossing lemmas, Tychonoff delay-coordinate lift, Theorem 4 (topological Smale horseshoe semiconjugacy to the two-sided full shift) |
| Section 6.1 | [`CharacteristicMultipliers.lean`](Papers/arxiv_2212_06672/CharacteristicMultipliers.lean) | Jacobi matrix `henonJacobianMatrix`, characteristic polynomial $\Delta_{n+1}(s)$, difference recurrence, closed form, $b = 0$ characteristic polynomial and complexified spectrum |
| Section 6.2 | [`SmallBPersistence.lean`](Papers/arxiv_2212_06672/SmallBPersistence.lean) | Limiting $b = 0$ nilpotent shift dynamics, cycle-shift linearization, Theorem 5 (implicit-function persistence of $p$-periodic orbits, multiplier convergence, hyperbolicity/attracting/saddle transfer) |
| Benchmarks & Formalization notes | [`WitnessesAndErrata.lean`](Papers/arxiv_2212_06672/WitnessesAndErrata.lean) | Joint 3-D ($n = 2$) non-vacuity witnesses for Theorems 1–5 and Lemma 2, plus compiling counterexamples for `## Formalization Notes` |

## Theorem Map

- **Sections 1–2**:
  - Map $T$ (Eq. (1)), lower shift matrix $A$, and generalized Hénon-like conjugacy (Section 1): `henonMap`, `lowerShiftMatrix_mulVec`, `henonCoordsEquiv`, `henonMap_conj_generalizedHenonMap`, `henonMapHomeomorph`
  - Lemma 1 (Eq. (5)): `lemma_1_mapsTo_domainStrip`
  - Corollary 1 (Eq. (8)): `corollary_1_bounds` (sharp non-strict $\bar{x}$ bounds)
  - Corollary 2 (Eq. (10)): `corollary_2_aux_bounds`
- **Section 3**:
  - Theorem 1 (Eq. (11)): `theorem_1_mapsTo_domainAlpha`, `theorem_1_mapsTo_closedDomainAlpha`, `theorem_1_closedDomain_attractor`
  - Lemma 2 (Eqs. (12)–(13)): `lemma_2_attractor_domainAlpha` (strict interior inclusion $A \subseteq D_\alpha$ under strict clearance and $b \neq 0$)
- **Section 4**:
  - Theorem 2 (Eqs. (15)–(16)): `theorem_2_quadratic_attractor` (with explicit $|b| < 1 - a$ and closed-box attractor)
  - Theorem 3 (Eqs. (24)–(25)): `theorem_3_cubic_attractor`, `theorem_3_cubic_outer_attractor`
  - Cubic saddle-node remark (Eq. (34)): `cubic_saddle_node_outside_region`, `cubic_saddle_node_outside_region_strict`
- **Section 5**:
  - Theorem 4 (Eq. (36)): `horseshoe_arc_crossing`, `theorem_4_smale_horseshoe`
- **Section 6.1**:
  - Jacobi matrix & characteristic polynomial (Eqs. (37), (39), (42)): `jacobianMatrix_henonMapFin`, `deltaPoly_recurrence`, `deltaPoly_closed_form`, `charpoly_henonJacobianMatrix_eq`, `charpoly_henonJacobianMatrix_b_zero`
- **Section 6.2**:
  - Limiting $b = 0$ dynamics (Eq. (44)): `lowerShiftMulVec_iterate_n_eq_zero`, `tendsto_l1Norm_lowerShiftMulVec_iterate`
  - Theorem 5: `theorem_5_small_b_persistence`, `theorem_5_small_b_persistence_fin`, `theorem_5_small_b_persistence_contDiff`
