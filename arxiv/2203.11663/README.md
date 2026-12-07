# Classification of Global Solutions of a Free Boundary Problem in the Plane (`arXiv:2203.11663`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Serena Dipierro, Aram Karakhanyan, and Enrico Valdinoci, *Classification of global solutions of a free boundary problem in the plane* (`arXiv:2203.11663v2`, 2022; *Interfaces and Free Boundaries*, 2023, DOI `10.4171/ifb/494`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled LaTeX source `AP_negative_powers_FINAL.tex` (`arXiv:2203.11663v2`; DOI `10.4171/ifb/494`) and our Lean 4 formalization in `namespace Papers.arxiv_2203_11663`. Every item below is accompanied by a compiling counterexample satisfying all stated assumptions in the source text and a sharp amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Summary of Statement Discrepancies

### 1. Corollary 5.3 (`AP_negative_powers_FINAL.tex:874-882`)

* **Source claim**: States that for $m \in \mathcal{M}$ there exist $t_* \in (0, \pi]$ and $\Upsilon \in C^2((0, 2 t_*)) \cap C([0, 2 t_*])$ such that for all $t \in [0, 2 t_*]$, $\Upsilon(2 t_* - t) = \Upsilon(t)$ and
  $$t = \int_0^{\Upsilon(t)} \frac{dY}{\sqrt{1 + m Y^{2(1-a)} - Y^2}}.$$
* **Note**: Because $\Upsilon(2 t_*) = \Upsilon(0) = 0$ and $t_* > 0$, the integral on the right-hand side vanishes at $t = 2 t_* > 0$. More generally, by the symmetry $\Upsilon(2 t_* - t) = \Upsilon(t)$ and monotonicity on $[0, t_*]$, the integral equals $t$ on $[0, t_*]$ and $2 t_* - t$ on $[t_*, 2 t_*]$.
* **Counterexample and formalization**:
  - Disproof: `not_forall_Icc_two_tStar_eq_bigPsi` in `Papers/arxiv_2203_11663/SpecialFunctions.lean`.
  - Adjusted formulation: `exists_admissible_m_upsilon` (with `bigPsi_upsilon` on $[0, t_*]$ and `bigPsi_upsilon_of_ge_tStar` on $[t_*, 2 t_*]$) in `Papers/arxiv_2203_11663/SpecialFunctions.lean`.

### 2. Lemma 7.1 (`AP_negative_powers_FINAL.tex:1139-1161`, Eq. (7.3))

* **Source claim**: States that if $y \in C([0, T_0]) \cap C^2((0, T_0))$ solves Eq. (7.1) and does not equal the explicit trigonometric branch Eq. (7.2), then $y(t)$ is implicitly defined on $(0, T_0)$ by
  $$t = \int_0^{y(t)} \frac{dY}{\sqrt{1 + m Y^{2(1-a)} - Y^2}}$$
  for some $m \in \mathbb{R}$ (with $m \ge 0$ if $a > 1$).
* **Note**: The ODE proof establishes $t = \Psi(y(t))$ only on a right neighborhood $[0, \eta)$ (`AP_negative_powers_FINAL.tex:1373-1394`). Whenever $T_0 > t_*$ (for example, $y(t) = \Upsilon(2, 1, t)$ on $[0, 2 t_*(2, 1)]$), the symmetry $\Upsilon(2 t_* - t) = \Upsilon(t)$ implies $y(3 t_* / 2) = y(t_* / 2)$, so no single-valued formula $t = \Psi(m', y(t))$ can hold across $(0, T_0)$; instead, one has $t = \Psi(y(t))$ for $t \in [0, \min(T_0, t_*)]$ and $2 t_* - t = \Psi(y(t))$ for $t \in [t_*, T_0]$. (Also, for $a > 1$ in the non-trigonometric branch $m \ne 0$, the proof yields strict positivity $m > 0$.)
* **Counterexample and formalization**:
  - Disproof: `not_lemma_7_1_literal_unreflected` in `Papers/arxiv_2203_11663/ODEAnalysis.lean`.
  - Adjusted formulation: `lemma_7_1_repaired` in `Papers/arxiv_2203_11663/ODEAnalysis.lean`, recording $T_0 \le 2 t_*$ and the piecewise reflected integral relation at $t_*$.

### 3. Lemma 7.3 (`AP_negative_powers_FINAL.tex:1452-1470`)

* **Source claim**: States that every periodic solution $y \in C^2(\mathbb{R})$ of Eq. (7.24) with $\min_{\mathbb{R}} y > 0$ satisfies $a > 1$ and is constantly equal to $\sqrt{(a - 1) / a}$ (Eqs. (7.25)–(7.26)).
* **Note**: At the minimum $t_0$ (`AP_negative_powers_FINAL.tex:1503-1534`), one has $y(t_0)^2 \le (a - 1) / a$ and $W(t_0) = 1 - y(t_0)^2 \ge 1 / a > 0$. Because $x \mapsto (1 - x) x^{a - 1}$ is strictly increasing on $(0, (a - 1)/a]$ for $a > 1$, the conserved constant $\kappa = (1 - y(t_0)^2)(y(t_0)^2)^{a - 1}$ satisfies the *upper* bound $\kappa \le \frac{1}{a} \left(\frac{a - 1}{a}\right)^{a - 1}$ rather than the reverse inequality written at `AP_negative_powers_FINAL.tex:1533-1537`. Consequently, non-constant strictly positive $2\pi$-periodic $C^2(\mathbb{R})$ solutions exist for $a > 1$: for $a = 2$, $y(t) = \sqrt{\frac{1}{2} + \frac{1}{4}\cos(2t)}$ is $C^2(\mathbb{R})$, $2\pi$-periodic, bounded below by $\frac{1}{2} > 0$, solves $y^2 + y y'' + (y^2 + (y')^2 - 1) = 0$ everywhere, and has $y(0) = \frac{\sqrt{3}}{2} \ne \frac{1}{\sqrt{2}}$.
* **Counterexample and formalization**:
  - Disproof: `not_lemma_7_3_literal` in `Papers/arxiv_2203_11663/ODEAnalysis.lean`.
  - Adjusted formulations: `lemma_7_3_repaired` (proving $a > 1$, straddling of $\sqrt{(a-1)/a}$, the global first integral $(y')^2 = 1 - y^2 - \kappa y^{2(1-a)}$ with $0 < \kappa \le \frac{1}{a}\left(\frac{a-1}{a}\right)^{a-1}$, and constancy when $y$ meets $(\sqrt{(a-1)/a}, 0)$) and `lemma_7_3_eq_const_of_kappa_eq` (constancy when $\kappa$ attains its upper bound) in `Papers/arxiv_2203_11663/ODEAnalysis.lean`.

### 4. Theorems 1.1 (`AP_negative_powers_FINAL.tex:284-354`) and 1.2 (`AP_negative_powers_FINAL.tex:450-471`)

Three literal aspects of the global classification statements require refinement:

1. **Single-component PDE hypothesis (Eq. (1.4))**:
   - *Source claim*: Assumes $\Delta u = \gamma u^{\gamma - 1}$ "in a connected component of $\mathbb{R}^2 \cap \{u > 0\}$".
   - *Discrepancy*: Requiring the PDE in only one connected component leaves other components unconstrained unless they solve the same equation. For example, for $a = 2, \gamma = 1$, the function `solAsymmetricHalfPlanes 2`, equal to $\frac{1}{2} x_2^2$ on $\{x_2 > 0\}$ and $2 x_2^2$ on $\{x_2 < 0\}$, is continuous, nonnegative, positively $2$-homogeneous, $C^2$ on $\{u > 0\} = \{x_2 \ne 0\}$, solves $\Delta u = 1$ on the component $\{x_2 > 0\}$, and satisfies Eq. (1.6) for every $\xi > 1/a$, while matching none of `[i]`–`[iv]`.
   - *Counterexample*: `not_theorem_1_1_literal_single_component` in `Papers/arxiv_2203_11663/ClassificationErrata.lean`.
   - *Repair*: Either assume $\Delta u = \gamma u^{\gamma - 1}$ on all of $\{u > 0\}$ (global Theorems 1.1 and 1.2) or state the classification per connected component (`classification_component` and `classification_component_without_reg`).

2. **Punctured-plane non-radial $2\pi$-periodic solutions**:
   - *Source claim*: Under Eq. (1.6), scenario `[i]` of Theorem 1.1 (and hence the non-implicit alternative in Theorem 1.2) concludes $u(x) = C_a |x|^a$.
   - *Discrepancy*: Due to Lemma 7.3 above, even when $\Delta u = \gamma u^{\gamma - 1}$ holds on all of $\{u > 0\}$ and Eq. (1.6) holds for every $\xi > 1/a$, the case $\{u > 0\} = \mathbb{R}^2 \setminus \{0\}$ admits non-radial homogeneous solutions for $a > 1$. Specifically, for $a = 2, \gamma = 1$, `solEllipticExample` given by $u(x_1, x_2) = \frac{1}{2}\left(\frac{3}{4} x_1^2 + \frac{1}{4} x_2^2\right)$ is $C^\infty$ on $\mathbb{R}^2 \setminus \{0\}$ (so Eq. (1.6) holds for all $\xi > 1/2$), solves $\Delta u = 1$ everywhere, has $\{u > 0\} = \mathbb{R}^2 \setminus \{0\}$, and belongs to none of `[i]`–`[iv]` (nor does it vanish along any ray for Theorem 1.2's implicit sector branch).
   - *Counterexamples*: `not_theorem_1_1_literal_radial` and `not_theorem_1_2_literal_elliptic` in `Papers/arxiv_2203_11663/ClassificationErrata.lean`.
   - *Repairs*: `theorem_1_1_repaired` and `theorem_1_2_repaired` in `Papers/arxiv_2203_11663/Classification.lean` classify the punctured-plane branch as the $2\pi$-periodic strictly positive angular ODE family (reducing to `solRadial a` when $\kappa = \frac{1}{a}\left(\frac{a-1}{a}\right)^{a-1}$); `theorem_1_1_repaired_radial` recovers `solRadial a` directly under radial invariance.

3. **Reflected implicit integral relation in Theorem 1.2**:
   - *Source claim*: States that in the implicit branch of Theorem 1.2, $y(\theta)$ is defined by $\theta = \int_0^{y(\theta)} (1 + m Y^{2(1-a)} - Y^2)^{-1/2}\,dY$.
   - *Discrepancy*: As in Corollary 5.3 and Lemma 7.1, on a positivity sector of opening $2 t_*(a, m)$ the relation is $\theta = \Psi(a, m, y(\theta))$ for $\theta \in [0, t_*]$ and $2 t_* - \theta = \Psi(a, m, y(\theta))$ for $\theta \in [t_*, 2 t_*]$. The explicit quadratic sector `solExample111Sector` ($a = 2, \gamma = 1$, Eq. (1.14) restricted to its first positive sector) satisfies all Theorem 1.2 hypotheses on $\{u > 0\}$ and violates the unreflected integral relation on $(t_*(2, 1), 2 t_*(2, 1))$.
   - *Counterexample*: `not_theorem_1_2_literal_unreflected` in `Papers/arxiv_2203_11663/ClassificationErrata.lean`.
   - *Repair*: `theorem_1_2_repaired` in `Papers/arxiv_2203_11663/Classification.lean` uses the piecewise reflected relation across `tStar a m`.

## Source & Attribution

- **Title**: *Classification of global solutions of a free boundary problem in the plane*
- **Author(s)**: Serena Dipierro, Aram Karakhanyan, Enrico Valdinoci
- **Copyright**: Copyright © 2022 Serena Dipierro, Aram Karakhanyan, Enrico Valdinoci (arXiv preprint, 2022; published in *Interfaces and Free Boundaries*, 2023; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.11663v2 (`arXiv:2203.11663v2`, 2022); DOI: https://doi.org/10.4171/ifb/494 (*Interfaces and Free Boundaries*, 2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Namespace**: All formalized definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2203_11663` and are exported via `Papers/arxiv_2203_11663.lean`.
* **Mathematical coverage**: Formalizes all compiled definitions, ODE/PDE reductions, special-function constructions, boundary regularity theorems and sharpness counterexamples, explicit/multi-flap/countable-flap solutions, weak/distributional solution analyses, topological sector decompositions, and global/per-component classification theorems from `AP_negative_powers_FINAL.tex`. Four literal statement discrepancies identified during formalization (see `## Formalization Notes`) are accompanied by compiling counterexamples on canonical carriers and sharp amended formulations. Numerical figure plots are not reproduced as numerical computations, while the explicit solutions and multi-flap examples depicted in the figures are formalized mathematically.

## Module Map

1. `Papers/arxiv_2203_11663/SpecialFunctions.lean`
   - Sections 4–6: auxiliary potential `psi`, unique root `yStar` (`deriv_psi_yStar_lt_zero`, Lemma 4.1), improper integral `bigPsi`, finite half-period `tStar` (`tendsto_bigPsi_yStar`, Lemma 4.2), `C^2` inverse profile `upsilon` and its ODE (`contDiffOn_upsilon`, `upsilon_ode`, Proposition 5.1), base values `yStar_zero`/`tStar_zero` (Lemma 5.2), `exists_admissible_m_upsilon` and `not_forall_Icc_two_tStar_eq_bigPsi` (Corollary 5.3 + formalization note witness), and closed-form profiles `upsilon_zero_eq_sin` (`m = 0`) and `upsilon_one_half` (`a = 1 / 2`, Proposition 6.1).
2. `Papers/arxiv_2203_11663/PolarLaplacian.lean`
   - Section 3: planar coordinates `vec2` and `polarPoint` on `EuclideanSpace ℝ (Fin 2)`, polar cones and sectors (`polarCone`, `polarSector`), rotations `rot2D` and reflections `refl2D`, Laplacian invariance (`laplacian_comp_rot2D`, `laplacian_comp_refl2D`), `polar_laplacian_formula`, regularity equivalences (`contDiffOn_polarCone_iff_of_homogeneous`, `contDiffOn_angular_iff`), and Lemma 3.1 (`lemma_3_1_forward`, `lemma_3_1_backward`, `lemma_3_1_iff`).
3. `Papers/arxiv_2203_11663/BoundaryRegularity.lean`
   - Section 1 (Eq. (1.6)) and Section 6 (Proposition 6.1): `C^{k,α}` and fractional `C^ξ` Hölder regularity predicates (`IsCkHolderOn`, `IsCkHolderOn1D`, `IsFracContDiffOn`), smooth-curve pullback lemmas, `C^1` boundary behavior (`a ∈ (0, 1)`), and sharp Hölder regularity and non-regularity theorems across `a ∈ (0, 1 / 2)` (`isCkHolderOn_upsilon_of_lt_half`, `not_isFracContDiffOn_upsilon_of_lt_half`), `a ∈ (1 / 2, 1)` (`isCkHolderOn_upsilon_of_half_lt_lt_one`, `not_isFracContDiffOn_upsilon_of_half_lt_lt_one`), and `a > 1` (`isCkHolderOn_upsilon_of_one_lt`, `not_isFracContDiffOn_upsilon_of_one_lt`).
4. `Papers/arxiv_2203_11663/ODEAnalysis.lean`
   - Section 7: autonomous ODE system `odeField`, closed-interval Cauchy uniqueness (`altPhillips_ode_eqOn_Icc`), interior real-analyticity (`altPhillips_ode_analyticOnNhd`), amended Lemma 7.1 and literal counterexample (`lemma_7_1_repaired`, `not_lemma_7_1_literal_unreflected`), Remark 7.2 closed forms for `a = 2, m > 0` (`bigPsi_two_eq`, `tStar_two_eq`, `upsilon_two_eq`), and Lemma 7.3 counterexample and adjusted formulations (`not_lemma_7_3_literal`, `lemma_7_3_repaired`, `lemma_7_3_eq_const_of_kappa_eq`).
5. `Papers/arxiv_2203_11663/ExplicitSolutions.lean`
   - Section 1 (`[i]`–`[iv]`): resonance cone openings `coneOpening` (Eq. (1.12)), cones `coneC` (Eq. (1.11)), explicit radial, half-plane, two-half-plane, and cone solutions (`solRadial`, `solHalfPlane`, `solTwoHalfPlane`, `solCone`), boundary vanishing, PDE satisfaction, and Eq. (1.6) verification.
6. `Papers/arxiv_2203_11663/MultiFlapSolutions.lean`
   - Sections 1 and 7: explicit quadratic solution `solExample111` (Eq. (1.14)), positive-sector restriction `solExample111Sector` and violation of Eq. (1.6) (`not_isFracContDiffOn_solExample111Sector`), rotated resonance cones `rotSolCone`, two-flap solution `solTwoFlap`, countable-flap superposition `solCountableFlap`, non-radial punctured-plane counterexample `solEllipticExample`, and asymmetric two-half-plane profile `solAsymmetricHalfPlanes`.
7. `Papers/arxiv_2203_11663/WeakSolutions.lean`
   - Sections 1 (Eq. (1.3)) and 9: weak (`W^{1,1}_{\mathrm{loc}}` via `TauCeti.HasWeakFDerivOn`) and distributional solution predicates `IsWeakAltPhillipsSolOn` and `IsDistributionalAltPhillipsSolOn`, structural properties (`IsWeakAltPhillipsSolOn.locallyIntegrableOn`, `IsWeakAltPhillipsSolOn.locallyIntegrableOn_rhs`, `IsWeakAltPhillipsSolOn.isDistributionalAltPhillipsSolOn`, `IsWeakAltPhillipsSolOn.congr_ae`, `isWeakAltPhillipsSolOn_iff_isDistributionalAltPhillipsSolOn`), flat half-plane weak solution `weakHalfPlaneSol` (`isWeakAltPhillipsSolOn_weakHalfPlaneSol`), and Fubini / rectangle integration-by-parts infrastructure.
8. `Papers/arxiv_2203_11663/PolarDecomposition.lean`
   - Section 8: topological decomposition of `{x | 0 < u x}` for continuous positively homogeneous functions (`connectedComponentIn_pos_set_dichotomy`), annulus component `annulusComponent` characterizations for Eq. (1.6), and disjoint half-plane geometry.
9. `Papers/arxiv_2203_11663/ImplicitConeNonWeak.lean`
   - Section 9: zero-extended implicit cone solution `implicitConeSol`, continuity/regularity/PDE verification on the sector, and proofs that `implicitConeSol` is neither a weak nor a distributional solution for `a ∈ (0, 1)` or `a > 1, m > 0` (`not_isWeakAltPhillipsSolOn_implicitConeSol`, `not_isDistributionalAltPhillipsSolOn_implicitConeSol`).
10. `Papers/arxiv_2203_11663/Classification.lean`
    - Sections 1 and 8 (Theorems 1.1 and 1.2): repaired per-component classification (`classification_component_without_reg`, `classification_component`), repaired global Theorems 1.1 and 1.2 (`theorem_1_1_repaired`, `theorem_1_1_repaired_radial`, `theorem_1_2_repaired`), and non-exclusivity theorems (`non_exclusivity_one_half`, `non_exclusivity_gamma_mem_Ioo_zero_two`).
11. `Papers/arxiv_2203_11663/ClassificationErrata.lean`
    - Compiling genuine-carrier counterexamples to the literal statements of Theorems 1.1 and 1.2 (`not_theorem_1_1_literal_radial`, `not_theorem_1_1_literal_single_component`, `not_theorem_1_2_literal_elliptic`, `not_theorem_1_2_literal_unreflected`).
12. `Papers/arxiv_2203_11663.lean`
    - Root export module importing all 11 leaf modules.

## Verification

Verified on `HEAD` using:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2203_11663`
