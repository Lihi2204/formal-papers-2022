# Formalization of *On the Relationship Between Lozi Maps and Max-Type Difference Equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Linero_Nieves_Lozi_max_eq.tex` of Antonio Linero Bas and Daniel Nieves Roldán, *On the relationship between Lozi maps and max-type difference equations* (`arXiv:2209.03582v1`). Each entry cites the exact location, provides a compiling Lean counterexample satisfying all standing and local hypotheses of the paper, and notes the amended theorem formalized in `Papers/arxiv_2209_03582/`.

### 1. Missing parameter $b$ in Equation (2.4)

- **Location**: Section 2, Equation (2.4) (`Linero_Nieves_Lozi_max_eq.tex`, lines 156–163, `arXiv:2209.03582v1`).
- **Note**: Equation (2.4) is printed as $x_{n+1} = y_n$, $y_{n+1} = 1 - a|y_n| + x_n$, omitting the coefficient $b$ before $x_n$, while the immediately following paragraph claims that this map $F_3$ satisfies $F_3 = \tau^{-1} \circ F_2 \circ \tau$ with $\tau(x, y) = (y, x)$ and $F_2(x, y) = (1 - a|x| + b y, x)$ for $a, b > 0$. Without the factor $b$, $F_2$ and the printed map are not topologically conjugate in general.
- **Counterexample**: At $(a, b) = (1, 2)$ (satisfying the Section 2 assumption $a, b > 0$), $F_2(x, y) = (1 - |x| + 2y, x)$ has the unique fixed point $(-1/2, -1/2)$, whereas $(x, y) \mapsto (y, 1 - |y| + x)$ has two distinct fixed points $(1, 1)$ and $(-1, -1)$. Formalized in `Papers.arxiv_2209_03582.not_isTopologicallyConjugate_loziSystem2_loziSystem3Printed` (`Transformation.lean`).
- **Formalization**: Restoring the coefficient $b$ yields $F_3(x, y) = (y, 1 - a|y| + b x)$ (`loziSystem3`), for which $F_1$, $F_2$, and $F_3$ are topologically conjugate for all $a \in \mathbb{R}$ and $b \neq 0$ (`loziSystem1_conjugate_loziSystem2`, `loziSystem2_conjugate_loziSystem3`, `loziSystem1_conjugate_loziSystem3`).

### 2. Missing parameter relation $k - 1 - l - m = 0$ in Corollary 1 ($\delta = 0$ case)

- **Location**: Section 2, Corollary 1, first bullet (`Linero_Nieves_Lozi_max_eq.tex`, lines 307–310, `arXiv:2209.03582v1`).
- **Note**: The first item of Corollary 1 states that for $\delta = 0$, the generalized Lozi map $y_{n+1} = \frac{k}{2}|y_n| + (\frac{k}{2} - l)y_n - m y_{n-1}$ is topologically conjugate to the unscaled max-type equation $x_{n+1} = \max\{x_n^k, A\} / (x_n^l x_{n-1}^m)$ for all $A > 0$, without requiring $k - 1 - l - m = 0$. By Proposition 1 (with $\alpha = k/2$, $\beta = k/2 - l$, $\gamma = -m$, so $\alpha + \beta + \gamma - 1 = k - 1 - l - m$), the conjugate max-type equation carries an additional multiplicative factor $A^{(k - 1 - l - m)/(-k)}$, which equals $1$ for all $A > 0$ only when $k - 1 - l - m = 0$.
- **Counterexample**: For $k = 2, l = 0, m = 0, \delta = 0, A = 2$ (satisfying $\alpha = k/2 = 1 \neq 0$ and $A > 0$), the generalized Lozi map $y_{n+1} = |y_n| + y_n$ has the fixed point $(0, 0)$, whereas $x_{n+1} = \max\{x_n^2, 2\}$ has no fixed point in $(0, \infty)^2$ (a fixed point $y$ would satisfy $2 \le y$ and $y^2 \le y$). Formalized in `Papers.arxiv_2209_03582.not_cor_grove_ladas_delta_zero_unconditioned` (`Transformation.lean`).
- **Formalization**: Adding $k - 1 - l - m = 0$ yields the unscaled conjugacy (`cor_grove_ladas_delta_zero_repaired`), while dropping it yields conjugacy to the scaled equation with factor $A^{(k - 1 - l - m)/(-k)}$ (`cor_grove_ladas_delta_zero_scaled`). The remaining two bullets of Corollary 1 hold as stated for all $k \neq 0$ (`cor_grove_ladas_delta_pos`, `cor_grove_ladas_delta_neg`).

### 3. Non-entering eigenrays in Proposition 6 and Proposition 7 ($m = 1$)

- **Location**: Subsection 4.1, Proposition 6 (`Linero_Nieves_Lozi_max_eq.tex`, lines 586–588) and Proposition 7 at $m = 1$ (lines 675–677, `arXiv:2209.03582v1`).
- **Note**: Proposition 6 asserts that every point $(x, y) \in R_1 = [-2, 4]^2$ has an orbit under $F(x, y) = (y, 1 - \frac{1}{2}|y| + \frac{1}{2}x)$ that eventually enters $C_{0,0} = [0, 2]^2$, and Proposition 7 includes $m = 1$ (where $R_{m-1} = R_0 = C_{0,0}$). However, the two open eigenrays $E_1 = \{(2 + 2t, t) : t > 0\}$ and $E_2 = \{(t, 2 + t/2) : t > 0\}$ lie in the upper half-plane, alternate under $F$ as $F(2 + 2t, t) = (t, 2 + t/2)$ and $F(t, 2 + t/2) = (2 + t/2, t/4)$, and therefore approach the 2-periodic orbit $\{(2, 0), (0, 2)\}$ strictly from outside $C_{0,0}$ without ever entering $C_{0,0}$.
- **Counterexample**: The point $(3, 1/2) \in C_{1,0} \subseteq R_1$ (also in the $m = 1$ boundary shell `gridShell 1`) satisfies $F^{2k}(3, 1/2) = (2 + 4^{-k}, \frac{1}{2} \cdot 4^{-k})$ and $F^{2k+1}(3, 1/2) = (\frac{1}{2} \cdot 4^{-k}, 2 + \frac{1}{4} \cdot 4^{-k})$, so $F^n(3, 1/2) \notin C_{0,0} = R_0$ for every $n \in \mathbb{N}$. Formalized in `Papers.arxiv_2209_03582.counterexample_prop_inicio` (`HalfDynamics.lean`).
- **Formalization**: Every point of $R_1$ either eventually enters $C_{0,0}$ or lies on $E_1 \cup E_2$ (`prop_inicio_repaired`), and in every case is asymptotically 2-periodic to a 2-periodic point in $C_{0,0}$ (`prop_inicio_asymptoticallyTwoPeriodic`). Proposition 7 holds verbatim for all $m \ge 2$ (`prop_shell_descent`). Consequently, Theorem 2 (`theorem_loziHalf_dynamics`) and Corollary 4 (`corollary_emax_dynamics`) remain true verbatim as stated.

### 4. Boundary index $j = 0$ in Lemmas 14 and 17

- **Location**: Subsection 4.1, Lemma 14 (`Linero_Nieves_Lozi_max_eq.tex`, lines 637–639) and Lemma 17 (lines 655–657, `arXiv:2209.03582v1`).
- **Note**: Lemmas 14 and 17 state lower-half-plane image inclusions for $C_{m, -j}$ and $C_{-m, -j}$ over $j \in \{0, 1, \dots, m\}$ ($m \ge 2$). For $j = 0$, the squares $C_{m, 0} = [2m, 2m + 2] \times [0, 2]$ and $C_{-m, 0} = [-2m, -2m + 2] \times [0, 2]$ lie in the upper half-plane $H_u$ rather than $H_\ell$, so the lower-half-plane formulas fail when $m$ is odd.
- **Counterexamples**: For $m = 3, j = 0$ ($m \ge 2$, $m \pm j = 3$ odd):
  - $(6, 2) \in C_{3, 0}$, while $F(6, 2) = (2, 3) \notin C_{0, 2} = [0, 2] \times [4, 6]$ (`Papers.arxiv_2209_03582.counterexample_lemmaB`, `HalfDynamics.lean`).
  - $(-6, 2) \in C_{-3, 0}$, while $F(-6, 2) = (2, -3) \notin C_{0, -1} = [0, 2] \times [-2, 0]$ (`Papers.arxiv_2209_03582.counterexample_lemmaE`, `HalfDynamics.lean`).
- **Formalization**: Restricting $j$ to $\{1, \dots, m\}$ (i.e., $1 \le j$, so $-j \le -1$ and the square lies in $H_\ell$) yields valid inclusions (`lemmaB_repaired`, `lemmaE_repaired`). The $j = 0$ squares $C_{m, 0}$ and $C_{-m, 0}$ are already covered by the upper-half-plane formulas in Lemma 12(b) (`lemmaA_b`) and Lemma 16 (`lemmaD`).

## Source & Attribution

- **Title**: *On the relationship between Lozi maps and max-type difference equations*
- **Author(s)**: Antonio Linero Bas, Daniel Nieves Roldán
- **Copyright**: Copyright © 2022 Antonio Linero Bas, Daniel Nieves Roldán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03582 (`arXiv:2209.03582v1`); DOI: https://doi.org/10.1080/10236198.2022.2120393; arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and analytical dynamical claims in Sections 2–5 of `arXiv:2209.03582v1`, proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero extra axioms and zero `sorry`s.

- **Namespace**: `Papers.arxiv_2209_03582`, exported via `Papers/arxiv_2209_03582.lean`.
- **State spaces and canonical carriers**:
  - Lozi and generalized Lozi companion maps on `ℝ × ℝ`, and max-type companion maps on `Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)`.
  - Topological conjugacy via `Homeomorph.IsTopologicalConjugacy` and `Dynamics.IsTopologicallyConjugate` (`PaperLib.Topology.Homeomorph.Conjugacy`).
  - Discrete Lyapunov, local asymptotic, and global asymptotic stability via `Dynamics.IsDiscreteLocallyAsymptoticallyStable` and `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn` (`PaperLib.Dynamics.DifferenceEquation.Stability`).
  - Periodic points and minimal periods via `Function.IsFixedPt`, `Function.IsPeriodicPt`, and `Function.minimalPeriod`.
  - Affine convex-hull preservation and Lebesgue measure scaling via `Set.EqOn.image_convexHull` and `MeasureTheory.Measure.addHaar_image_affineEquiv`.
- **Verified formalization notes**: Four discrepancies in intermediate statements of `arXiv:2209.03582v1` (Equation (2.4), Corollary 1 bullet 1, Proposition 6 / Proposition 7 at $m = 1$, and Lemmas 14 and 17 at $j = 0$) are formalized with both compiling counterexamples and amended theorems; see `## Formalization Notes`. Both main theorems (Theorem 1 and Theorem 2) and Corollary 4 hold verbatim as stated.
- **Outside formal scope**: Section 1 historical survey, empirical numerical simulation plots in Section 5 (Figures 4–11), and open problems in Section 6 are informal commentary rather than proved theorems; the analytical claims embedded in Section 5 (Abu-Saris–Allan topological conjugacies in Subsection 5.1 and the exact minimal periods $6$ and $12$ of $(0, 0)$ at $a = b = \pm 1$ in Subsection 5.2) are formalized.

## Module Map

| Source section (`arXiv:2209.03582v1`) | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sections 2–4 (definitions & geometry) | `Papers/arxiv_2209_03582/Defs.lean` | `loziSystem1`–`loziSystem3`, `genLoziMap`, `maxTypeMap`, `loziDiagMap`, `loziHalfMap`, `loziNegHalfMap`, `IsSecondOrderSol`, `IsAsymptoticallyTwoPeriodic`, `lowerTri`, `upperTri`, `gridSquare`, `gridRegion`, `gridShell`, `eigenRay1`, `eigenRay2` |
| Section 2 & Subsection 5.1 | `Papers/arxiv_2209_03582/Transformation.lean` | Conjugacy of $F_1, F_2, F_3$ (+ Note 1 counterexample), `logAffineHomeomorph`, Lemma 1 (`lemma_initial_logb_eq`), Remark 1 (`isTopologicalConjugacy_maxTypeMap_genLoziMap`), Proposition 1 (`prop_delta_eq_zero`, `prop_delta_eq_zero_sum_one`), Example 1, Proposition 2 (`prop_delta_ne_zero_*`), Example 2, Corollary 1 (`cor_grove_ladas_*` + Note 2 counterexample), Abu-Saris–Allan family conjugacies (`abuSaris_*`) |
| Section 3 | `Papers/arxiv_2209_03582/MaxFamily.lean` | `eqLexMap`, Proposition 3 (`eqLexMap_isFixedPt_iff`), Theorem 1 (`eqLexMap_tendsto_atTop_of_not_isFixedPt`, `eqLexMap_tendsto_atTop_pair_of_not_isFixedPt`), Corollary 2 (`maxCubicMap_isFixedPt_iff`, `maxCubicMap_tendsto_atTop_of_not_isFixedPt`, `cor_max_cubic_dichotomy`) |
| Section 4 intro, Subsection 4.2, Subsection 5.2 | `Papers/arxiv_2209_03582/DiagonalLozi.lean` | Lemma 2 (`loziDiagMap_isFixedPt_iff_*`), Proposition 4 (`loziDiagMap_globallyAsymptoticallyStable_of_abs_lt_half`), Lemma 3 (`loziDiagMap_minimalPeriod_two_iff`), local asymptotic stability & Fréchet derivatives of 2-periodic points for $a \in (1/2, 1)$, Subsection 4.2 ($a = -1/2$: `solNegHalf`, `loziNegHalfMap_iterate_on_gridSquare_zero`, `lyapNegHalf`, `loziNegHalfMap_globallyAsymptoticallyStable`, `loziNegHalfMap_gridSquare_eventually_subset`), Subsection 5.2 (`loziDiagMap_neg_one_minimalPeriod_zero`, `loziDiagMap_one_minimalPeriod_zero`) |
| Subsection 4.1 (part 1) | `Papers/arxiv_2209_03582/HalfGeometry.lean` | Lemma 4 (`loziHalfMap_isFixedPt_iff`), Lemma 5 (`loziHalfMap_minimalPeriod_two_iff`), orbit of $(0, 0)$ (`loziHalfMap_iterate_zero`), Lemma 6 (`loziHalfMap_mapsTo_lowerTri`, `loziHalfMap_mapsTo_upperTri`), Proposition 5 (`prop_triangles_asymptoticallyTwoPeriodic`), Lemma 7 (`loziHalfMap_image_gridSquare_eq_convexHull`), Lemma 8 (`volume_loziHalfMap_image_gridSquare`), Lemmas 9–11 (`lemma_S1`, `lemma_S2`, `lemma_S3`) |
| Subsection 4.1 (part 2) | `Papers/arxiv_2209_03582/HalfDynamics.lean` | Corollary 3 (`emax_minimalPeriod_two_iff`), invariance of $R_1$, eigenrays $E_1, E_2$ & Note 3 counterexample (`counterexample_prop_inicio`), amended Proposition 6 (`prop_inicio_repaired`, `prop_inicio_asymptoticallyTwoPeriodic`), Lemmas 12–18 (`lemmaA_a`–`lemmaF_d_subset`, + Note 4 counterexamples `counterexample_lemmaB`, `counterexample_lemmaE`), amended Proposition 7 (`prop_shell_descent`), Theorem 2 (`theorem_loziHalf_dynamics`), Corollary 4 (`corollary_emax_dynamics`) |
| Umbrella export | `Papers/arxiv_2209_03582.lean` | Exports all six modules |
