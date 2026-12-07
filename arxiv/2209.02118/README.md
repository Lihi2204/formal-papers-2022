# Formalization of `arXiv:2209.02118v1`: On Radially Epidifferentiable Functions and Regularity Conditions in Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On radially epidifferentiable functions and regularity conditions in nonconvex optimization*
- **Authors / Creators**: Gulcin Dinc Yalcin, Refail Kasimbeyli
- **Source**: [arXiv:2209.02118](https://arxiv.org/abs/2209.02118) (`arXiv:2209.02118v1`, 2022-09-05; compiled LaTeX source at `gdy_rk_radial_epiderivatives_05_09_2022.tex`)
- **Copyright**: Copyright © 2022 Gulcin Dinc Yalcin and Refail Kasimbeyli (retained under the source license; no separate custom copyright notice is embedded in the compiled `.tex`).
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Per Section 5 of `CC BY 4.0` (see `/legalcode`), the original work is provided without warranties of any kind.
- **Adaptation / Modification Notice**: This Lean 4 formalization (`Papers/arxiv_2209_02118.lean`, `Papers/arxiv_2209_02118/*.lean`, accompanying library modules under `PaperLib/Optimization/VariationalAnalysis/`, and `README.md`) is an AI-generated adapted work licensed under Apache-2.0 that translates the definitions, theorems, proofs, and worked examples of `arXiv:2209.02118v1` into Lean 4 and adds explicit counterexamples and sharp repaired hypotheses documented under `## Formalization Notes` below.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or their institutions is implied.

## Scope & Completeness

- **Compiled-Source Coverage**: Covers all mathematical definitions, propositions, theorems, corollaries, and illustrative examples in Sections 1–6 ( through ) of `gdy_rk_radial_epiderivatives_05_09_2022.tex` (`arXiv:2209.02118v1`), proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 7 is narrative summary prose with no formal mathematical statements.
- **Discrepancies & Repairs**: Where a compiled preprint statement omits needed regularity, dimension, normalization, or face-minimality hypotheses or contains sign/slope discrepancies in worked examples, the formalization provides both compiling counterexamples on genuine carriers and sharp repaired theorems; see `## Formalization Notes` below.
- **Figure Assets**: The `.png` plot files referenced via `\includegraphics` in `arXiv:2209.02118` (`f_1_RE`, `f_1_sub_Clarke`, `f_2_RE`, `f_2_sub_Clarke`, `f_1_RE_x_0`, `f_1_RE_x_1`, `f_3_RE_x_*`, `f_4_RE_sub`, `f_5_1`, `f_5_2`, `f_6`, `f_7`) were inspected directly, and every mathematical formula illustrated in those figures ($f_1, f_3, f_4, f_5, f_6, f_7, f_8, f_9$) is stated and proved analytically across all cases in Lean. Plot/caption discrepancies (`f_1_RE_x_0.png`/`f_1_RE_x_1.png`, `f_6.png`, `f_5_1.png`/`f_5_2.png`, `f_1_sub_Clarke.png`) are noted under `## Formalization Notes`.

## Architecture & Module Map

### Reusable Variational Infrastructure (`PaperLib/Optimization/VariationalAnalysis/`)

| Module | Contents |
| :--- | :--- |
| [RadialCone.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/RadialCone.lean) | `VariationalAnalysis.closedRadialCone`, sequential characterization, cone laws, Bouligand tangent cone comparison |
| [Subderivative.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/Subderivative.lean) | `VariationalAnalysis.rockafellarSubderiv`, `VariationalAnalysis.HasDirDerivAt`, `VariationalAnalysis.dirDeriv`, convex Clarke regularity, Rockafellar–Wets Thm 9.16 |
| [RadialEpiderivative.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/RadialEpiderivative.lean) | `VariationalAnalysis.radialEpideriv`, `VariationalAnalysis.IsRadiallyEpidifferentiableAt`, `VariationalAnalysis.IsLowerLipschitzAt`, epigraph & homogeneity calculus |
| [WeakSubdifferential.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/WeakSubdifferential.lean) | `VariationalAnalysis.weakSubdiff`, `VariationalAnalysis.innerWeakSubdiff`, `VariationalAnalysis.conicSupportFun`, `VariationalAnalysis.innerConicSupportFun`, existence & optimality |

### Paper Modules (`Papers/arxiv-2209.02118`, `namespace Papers.arxiv_2209_02118`)

| Paper Section | Compiled TeX Scope | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Umbrella | Sections 1–6 | [Papers/arxiv_2209_02118.lean](Papers/arxiv_2209_02118/) | Re-exports all 12 paper modules |
| Sections 1–2 | , , `\eqref{gradineq}`– | [Preliminaries.lean](Papers/arxiv_2209_02118/Preliminaries.lean) | `convexOn_gradient_sub_le`, `pshenichnyi_rockafellar_opt_cond`, `subdifferential_inner_coe_eq_dirDeriv`, `isGreatest_inner_subdifferential_eq_dirDeriv`, `closedRadialCone_eq_seq`, `kasimbeyli_radialEpideriv_existence`, `mem_innerWeakSubdiff_iff_epigraph_subset`, `weakly_subdifferentiable_of_posHom_bddBelow` |
| Section 3 (Theory) | , – | [RadialProperties.lean](Papers/arxiv_2209_02118/RadialProperties.lean) | `lowerSemicontinuousAt_of_isRadiallyEpidifferentiableAt`, `radialEpideriv_eq_iInf_liminf_of_real`, `disproof_prop_rews_euclidean_two`, `isRadiallyEpidifferentiableAt_iff_isLowerLipschitzAt` |
| Section 3 (Examples 1–2) | ,  | [RadialExamples12.lean](Papers/arxiv_2209_02118/RadialExamples12.lean) | `ex1Fun`, `radialEpideriv_ex1Fun`, `ex2Fun`, `radialEpideriv_ex2Fun_ne_one`, `radialEpideriv_ex2Fun_one_zero`, `not_isRadiallyEpidifferentiableAt_ex2Fun_one` |
| Section 3 (Example 3) | , `\eqref{radepiderex3}` | [RadialExample3.lean](Papers/arxiv_2209_02118/RadialExample3.lean) | `ex3Fun`, `lipschitzWith_ex3Fun`, `isRadiallyEpidifferentiableAt_ex3Fun`, `radialEpideriv_ex3Fun` |
| Section 4 (Theory) | , – | [Regularity.lean](Papers/arxiv_2209_02118/Regularity.lean) | `rockafellar_wets_regularity_iff`, `radialEpideriv_le_chain`, `disproof_raddirclarkederdir_mismatched_h`, `radialEpideriv_eq_clarkeDirDeriv_iff`, `radialEpideriv_eq_dirDeriv_iff_real`, `radialEpideriv_eq_rockafellarSubderiv_iff` |
| Section 4 (Counterexamples) |  sharpness witnesses | [RegularityCounterexamples.lean](Papers/arxiv_2209_02118/RegularityCounterexamples.lean) | `cuspFun`, `disproof_radepidereqdirder_dim_two`, `disproof_radepidereqclarkeder_infiniteDim` |
| Section 4 (Piecewise) |  ($f_1$ at $1$),  ($f_3$) | [RegularityPiecewiseExamples.lean](Papers/arxiv_2209_02118/RegularityPiecewiseExamples.lean) | `ex1Fun_rockafellarSubderiv_one`, `ex1Fun_clarkeDirDeriv_one`, `ex3Fun_regularity_lt_neg_one`, `ex3Fun_regularity_neg_one`, `ex3Fun_dirDeriv_rockafellarSubderiv_zero`, `ex3Fun_clarkeDirDeriv_zero`, `ex3Fun_regularity_zero_discrepancies` |
| Section 4 (Oscillatory) | , , ,  | [RegularityExamples.lean](Papers/arxiv_2209_02118/RegularityExamples.lean) | `ex4Fun`, `ex5Fun`, `clarkeDirDeriv_ex5Fun_zero`, `ex6Fun`, `ex6NegAlpha`, `radialEpideriv_ex6Fun_zero`, `disproof_ex6Fun_sq_formula`, `ex7Fun`, `clarkeDirDeriv_ex7Fun_zero`, `not_isClarkeRegularAt_ex7Fun_zero` |
| Section 5 (Theory) | , – | [WeakSubgradients.lean](Papers/arxiv_2209_02118/WeakSubgradients.lean) | `weakSubdiff_radialEpideriv_eq`, `computing_weak_subgradients_l2`, `computing_weak_subgradients_l1_fin_one`, `computing_weak_subgradients_l1_face_min` |
| Section 5 (Examples) |  counterexamples,  | [WeakSubgradientExamples.lean](Papers/arxiv_2209_02118/WeakSubgradientExamples.lean) | `computing_weak_subgradients_l1_face_min_norm_witness`, `disproof_computing_weak_subgradients_l1_fin_two`, `innerWeakSubdiff_ex3Fun_one`, `ex3Fun_weakSubdiff_discrepancy_zero` |
| Section 6 (Theory & Ex. 6.1) | , – | [Optimality.lean](Papers/arxiv_2209_02118/Optimality.lean) | `radialEpideriv_lt_zero_of_isDescentDirection`, `isDescentDirection_iff_radialEpideriv_lt_zero_real`, `radialEpideriv_lt_zero_iff_asymptotic_descent`, `disproof_radepiderdescent_euclidean_two`, `isMinOn_univ_iff_isMinOn_radialEpideriv`, `ex3Fun_globalMin_neg_one`, `ex3Fun_localMin_not_globalMin_one` |
| Section 6 (Example 6.2) |  ($f_8$ and $f_9$) | [OptimalityExamples.lean](Papers/arxiv_2209_02118/OptimalityExamples.lean) | `ex8Fun`, `ex9Fun`, `clarkeDirDeriv_ex8Fun_zero_neg_one`, `radialEpideriv_ex9Fun_zero` |

## Formalization Notes

All notes below are anchored to the compiled LaTeX source `gdy_rk_radial_epiderivatives_05_09_2022.tex` (`arXiv:2209.02118v1`, prior to `\end{document}`). Every mathematical discrepancy is paired with a compiling Lean 4 counterexample on canonical spaces satisfying all standing and local paper assumptions, alongside the sharp repaired theorem in `Papers.arxiv_2209_02118`.

1. **Proposition  (`\eqref{radepilimdef}`, `gdy_rk_radial_epiderivatives_05_09_2022.tex:455–462`, cited in Theorem , line 533)**:
   - The upper bound $f^r(\overline{x}; h) \le \inf_{t > 0} \liminf_{u \to h} \frac{f(\overline{x} + tu) - f(\overline{x})}{t}$ holds in every real seminormed space (`Papers.arxiv_2209_02118.radialEpideriv_le_iInf_liminf`), and equality holds in dimension one (`Papers.arxiv_2209_02118.radialEpideriv_eq_iInf_liminf_of_real`) and for globally Lipschitz functions (`Papers.arxiv_2209_02118.radialEpideriv_eq_iInf_liminf_of_lipschitz`). In dimension $\ge 2$, fixing $t_n = 1/\lambda_n$ inside $\liminf_{u \to h}$ omits sequences $(u_n, t_n) \to (h, t)$ approaching along a curved ridge as $t_n \to 0^+$.
   - Disproof (`RadialProperties.lean`): `Papers.arxiv_2209_02118.disproof_prop_rews_euclidean_two` using `Papers.arxiv_2209_02118.smoothRidgeFun` on `EuclideanSpace ℝ (Fin 2)` at $x_0 = 0$, $e_0 = (1, 0)$, where $f^r(0; e_0) = -1$ while $\inf_{t > 0} \liminf_{u \to e_0} (f(tu) - f(0))/t = 0$. (Theorem  itself holds unconditionally by direct epigraph estimates.)

2. **Example  (`gdy_rk_radial_epiderivatives_05_09_2022.tex:609–632`) at $\overline{x} = 1$, $h = 0$**:
   - The displayed `-h` branch evaluates to `0` at $h = 0$, whereas taking $x_n = 1 + 1/(n+1)$ yields $f_2(x_n) \to 1 < 2 = f_2(1)$ and hence $f_2^r(1; 0) = -\infty$ (`⊥`).
   - Disproof and repairs (`RadialExamples12.lean`): `Papers.arxiv_2209_02118.radialEpideriv_ex2Fun_one_zero` (`⊥ ≠ 0`), `Papers.arxiv_2209_02118.radialEpideriv_ex2Fun_one_neg` ($h < 0$), `Papers.arxiv_2209_02118.radialEpideriv_ex2Fun_one_pos` ($h > 0$), `Papers.arxiv_2209_02118.not_isRadiallyEpidifferentiableAt_ex2Fun_one`.

3. **Equation `\eqref{raddirclarkederdir}` (`gdy_rk_radial_epiderivatives_05_09_2022.tex:731`)**:
   - Prints $\mathrm{d}f(\overline{x}; h)$ instead of $\mathrm{d}f(\overline{x}; x - \overline{x})$.
   - Disproof and repairs (`Regularity.lean`): `Papers.arxiv_2209_02118.disproof_raddirclarkederdir_mismatched_h` ($f = \mathrm{id}$, $x_0 = 0$, $x = -1$, $h = 1$), repaired in `Papers.arxiv_2209_02118.radialEpideriv_le_chain` and `Papers.arxiv_2209_02118.radialEpideriv_sub_le_chain`.

4. **Theorem  (`gdy_rk_radial_epiderivatives_05_09_2022.tex:741–754`)**:
   - Line 762 invokes Clarke (1983, Prop. 2.1.1(b)) assuming finiteness of $f^\circ(\overline{x}; \cdot)$ forces Lipschitz continuity of $f^\circ(\overline{x}; \cdot)$; this holds in finite dimensions, whereas in infinite-dimensional normed/Hilbert spaces even a convex function can satisfy all finiteness assumptions and $f(x) - f(\overline{x}) \ge f^\circ(\overline{x}; x - \overline{x})$ while failing $\mathrm{d}f = f'$.
   - Disproof (`RegularityCounterexamples.lean`): `Papers.arxiv_2209_02118.disproof_radepidereqclarkeder_infiniteDim` on `lp (fun _ : ℕ ↦ ℝ) 2`.
   - Repairs (`Regularity.lean`): `Papers.arxiv_2209_02118.radialEpideriv_eq_clarkeDirDeriv_iff`, `Papers.arxiv_2209_02118.radialEpideriv_eq_clarkeDirDeriv_euclidean_iff`, `Papers.arxiv_2209_02118.radialEpideriv_eq_clarkeDirDeriv_iff_of_isLocallyLipschitzAt`, `Papers.arxiv_2209_02118.radialEpideriv_eq_clarkeDirDeriv_iff_of_lowerSemicontinuous`.

5. **Corollary  (`gdy_rk_radial_epiderivatives_05_09_2022.tex:786–799`)**:
   - Holds unconditionally on $\mathbb{R}$; in dimension $\ge 2$, domination implies $f^r = \mathrm{d}f$, while $\mathrm{d}f = f'$ requires lower semicontinuity of $f'(\overline{x}; \cdot)$ (or local Lipschitzness).
   - Disproof (`RegularityCounterexamples.lean`): `Papers.arxiv_2209_02118.disproof_radepidereqdirder_dim_two` using `Papers.arxiv_2209_02118.cuspFun` on `EuclideanSpace ℝ (Fin 2)`.
   - Repairs (`Regularity.lean`): `Papers.arxiv_2209_02118.radialEpideriv_eq_dirDeriv_iff_real`, `Papers.arxiv_2209_02118.radialEpideriv_eq_rockafellarSubderiv_of_dirDeriv_le_sub`, `Papers.arxiv_2209_02118.radialEpideriv_eq_dirDeriv_iff`, `Papers.arxiv_2209_02118.radialEpideriv_eq_dirDeriv_iff_of_isLocallyLipschitzAt`.

6. **Example  ($f_5$, `gdy_rk_radial_epiderivatives_05_09_2022.tex:936`)**:
   - States $f_5^\circ(0; h) = |h|$, whereas $f_5'(x) = \sqrt{2}\sin(\ln |x| + \pi/4)$ attains $\pm\sqrt{2}$ near $0$, giving $f_5^\circ(0; h) = \sqrt{2}|h|$.
   - Disproof and repair (`RegularityExamples.lean`): `Papers.arxiv_2209_02118.clarkeDirDeriv_ex5Fun_zero_discrepancy` and `Papers.arxiv_2209_02118.clarkeDirDeriv_ex5Fun_zero`.

7. **Example  ($f_6$, `gdy_rk_radial_epiderivatives_05_09_2022.tex:965–973`)**:
   - States $-\alpha = x_0^2 \sin(1/x_0)$ with $0.2 < x_0 < 0.3$ for the slope on $h \ge 0$, whereas the exact infimum slope is $-\alpha = \inf_{s > 0} s\sin(1/s) = x_0 \sin(1/x_0) \in (-1/4, -1/9) \approx -0.217$ (without the square on $x_0$).
   - Disproof and repairs (`RegularityExamples.lean`): `Papers.arxiv_2209_02118.disproof_ex6Fun_sq_formula`, `Papers.arxiv_2209_02118.ex6NegAlpha`, `Papers.arxiv_2209_02118.ex6NegAlpha_exists_min_Ioo`, `Papers.arxiv_2209_02118.radialEpideriv_ex6Fun_zero`.

8. **Example  ($f_7$, `gdy_rk_radial_epiderivatives_05_09_2022.tex:1019`)**:
   - States $f_7$ is not Clarke directionally differentiable at $0$, whereas $|f_7'(x)| \le 2|x| + 1$ so $f_7$ is locally Lipschitz at $0$ with $f_7^\circ(0; h) = |h|$ (and instead fails Clarke regularity at $0$).
   - Verified declarations (`RegularityExamples.lean`): `Papers.arxiv_2209_02118.isLocallyLipschitzAt_ex7Fun_zero`, `Papers.arxiv_2209_02118.clarkeDirDeriv_ex7Fun_zero`, `Papers.arxiv_2209_02118.not_isClarkeRegularAt_ex7Fun_zero`.

9. **Example  ($f_3$ at $\overline{x} = 0$, `gdy_rk_radial_epiderivatives_05_09_2022.tex:1050–1066`)**:
   - Displays negated signs: $4h$ (`h ≤ 0`) and `-h` (`h > 0`) for $f_3^r(0; h) = \mathrm{d}f_3(0; h) = f_3'(0; h)$ rather than $-4h$ and $h$, and $-h$ (`h ≤ 0`), $4h$ (`h > 0`) for $f_3^\circ(0; h)$ rather than $h$ and $4h$; also all four derivatives equal $0$ at $h = 0$ (where `≠` fails).
   - Disproof and repairs (`RegularityPiecewiseExamples.lean`): `Papers.arxiv_2209_02118.ex3Fun_regularity_zero_discrepancies`, `Papers.arxiv_2209_02118.ex3Fun_dirDeriv_rockafellarSubderiv_zero`, `Papers.arxiv_2209_02118.ex3Fun_clarkeDirDeriv_zero`.

10. **Theorem  ($\ell_1$ weak subgradients, `gdy_rk_radial_epiderivatives_05_09_2022.tex:1298–1310`)**:
    - Requires unit normalization $\|h\|_1 = 1$, nonvanishing coordinates $\forall i, h_i \ne 0$, and (for $n \ge 2$) face minimality of $h$ on the $\ell_1$-sphere face $\{x : \|x\|_1 = 1 \wedge \langle \mathrm{Sgn}(h), x \rangle = 1\}$.
    - Disproofs (`WeakSubgradientExamples.lean`): `Papers.arxiv_2209_02118.disproof_computing_weak_subgradients_l1_unnormalized_fin_one` ($n=1$), `Papers.arxiv_2209_02118.disproof_computing_weak_subgradients_l1_fin_two` ($n=2$).
    - Repairs (`WeakSubgradients.lean` & `WeakSubgradientExamples.lean`): `Papers.arxiv_2209_02118.computing_weak_subgradients_l1_fin_one`, `Papers.arxiv_2209_02118.computing_weak_subgradients_l1_face_min`, `Papers.arxiv_2209_02118.computing_weak_subgradients_l1_face_min_norm_witness`.

11. **Example  (`\eqref{wsubdiff3at1}`, `gdy_rk_radial_epiderivatives_05_09_2022.tex:1334–1338`)**:
    - Displays `-c - 3/2 ≤ v ≤ c + 1` instead of `-c + 3/2 ≤ v ≤ c + 1`.
    - Disproof and repairs (`WeakSubgradientExamples.lean`): `Papers.arxiv_2209_02118.ex3Fun_weakSubdiff_discrepancy_zero`, `Papers.arxiv_2209_02118.innerWeakSubdiff_ex3Fun_one`, `Papers.arxiv_2209_02118.ex3Fun_weakSubdiff_neg_one_half`.

12. **Theorem  ("if" direction, `gdy_rk_radial_epiderivatives_05_09_2022.tex:1370–1391`)**:
    - Necessity holds in all normed spaces and the equivalence holds in dimension one; in dimension $\ge 2$, $f^r(\overline{x}; h) < 0$ characterizes asymptotic conical descent rather than exact ray descent along $h$.
    - Disproof and repairs (`Optimality.lean`): `Papers.arxiv_2209_02118.disproof_radepiderdescent_euclidean_two` using `Papers.arxiv_2209_02118.smoothRidgeFun`, repaired in `Papers.arxiv_2209_02118.radialEpideriv_lt_zero_of_isDescentDirection`, `Papers.arxiv_2209_02118.isDescentDirection_iff_radialEpideriv_lt_zero_real`, `Papers.arxiv_2209_02118.radialEpideriv_lt_zero_iff_asymptotic_descent`.

13. **Example  ($f_8$, `gdy_rk_radial_epiderivatives_05_09_2022.tex:1502–1542`)**:
    - Line 1510 states $f_8^\circ(0; h) = \mathrm{d}f_8(0; h)$, whereas for $h < 0$ approaching $0$ from $y > 0$ gives $f_8^\circ(0; h) = -h > 0 = \mathrm{d}f_8(0; h)$ (while $0 \in \partial^\circ f_8(0)$ still holds).
    - Disproof and companion declarations (`OptimalityExamples.lean`): `Papers.arxiv_2209_02118.clarkeDirDeriv_ex8Fun_zero_neg_one`, `Papers.arxiv_2209_02118.rockafellarSubderiv_ex8Fun_zero`, `Papers.arxiv_2209_02118.clarkeDirDeriv_ex8Fun_zero_pos`, `Papers.arxiv_2209_02118.zero_mem_clarkeSubdiff_ex8Fun_zero`.

### Minor Typographical & Plot Notes (`gdy_rk_radial_epiderivatives_05_09_2022.tex`, `arXiv:2209.02118v1`)

- **Lines 742 & 816**: Theorem  and Corollary  write $f : \mathbb{S} \to \mathbb{R}$ while quantifying $x \in \mathbb{X}$; formalized for $f : E \to \mathbb{R}$.
- **Line 787**: Corollary  writes $f : \mathbb{R} \to \mathbb{R}$ inside a statement over an arbitrary real normed space $\mathbb{X}$.
- **Lines 857 & 898**: Subscript slips $f_3^\circ(1; h)$ for $f_1^\circ(1; h)$ (line 857) and $f_5^\circ(0; h)$ for $f_4^\circ(0; h)$ (line 898).
- **Line 963**: Cites undefined label `\eqref{mainconddirder}` for `\eqref{condradepidereqdirder}`.
- **Lines 1505–1506 & 1535–1536**: Branch conditions for $\mathrm{d}f_8(0; h)$ and $f_9^r(0; h)$ print $x \le 0$ / $x > 0$ for $h \le 0$ / $h > 0$.
- **Figure plot notes**: `f_1_RE_x_0.png` and `f_1_RE_x_1.png` have swapped filenames relative to their captions; `f_6.png` plots slope `-0.26` for $x > 0$ (vs. exact $-\alpha \approx -0.217$) and mislabels the subderivative ($df_6(0; \cdot) = 0$) as coinciding with $f_6^r$; `f_5_1.png`/`f_5_2.png` plot $|x|$ instead of $\sqrt{2}|x|$ for $f_5^\circ$; and `f_1_sub_Clarke.png` plots $\mathrm{d}f_8(0; h)$ rather than $f_8^\circ(0; h)$ for $h < 0$.

## Verification Commands

From the repository root, the full formalization builds and passes all mechanical and static checks with zero warnings and standard Lean axioms only:

```bash
lake build --no-ansi -q PaperLib.Optimization.VariationalAnalysis.RadialCone \
  PaperLib.Optimization.VariationalAnalysis.RadialEpiderivative \
  PaperLib.Optimization.VariationalAnalysis.Subderivative \
  PaperLib.Optimization.VariationalAnalysis.WeakSubdifferential \
  'Papers.arxiv_2209_02118'
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2209_02118'
```
