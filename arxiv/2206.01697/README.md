# Formalization of *On the Koebe quarter theorem for trinomials with fold symmetry* (`arXiv:2206.01697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record typographical and statement discrepancies noted in `koebe.tex` (`arXiv:2206.01697v1`, submitted 2022-06-03) during formalization, together with the exact formalized statements and compiling Lean witnesses.

### 1. Odd-Polynomial Candidate Formula in Section 1 (Eq. (1.5), `koebe.tex` lines 155–158)

- **Printed statement**:
  $$
  F^{(0)}(z) = \sum_{j=1}^n \frac{U'_{N+2-j}\!\left(\cos\frac{\pi}{N+3}\right)}{U'_{N+1}\!\left(\cos\frac{\pi}{N+3}\right)} z^{2j-1}, \qquad N = 2n - 1.
  $$
- **Note**: For the $T = 2$ specialization of the general $T$-fold candidate Eq. (1.6) (claimed on line 182) to agree with $F^{(0)}$, the numerator index must be $T(n - j + 1) = 2(n - j + 1) = N + 3 - 2j$ rather than $N + 2 - j$.
- **Witness**: `Papers.arxiv_2206_01697.oddExtremalPolyF0_three_ne_literal` (`Papers/arxiv_2206_01697/Section1.lean`) verifies at $n = 3$ ($N = 5$) that the literal index $N + 2 - j$ gives a different degree-$5$ coefficient than `oddExtremalPolyF0 3 = foldExtremalPolyBT 2 3`.

### 2. Cosine Denominator in the Section 1 Trinomial Coefficient Display (`koebe.tex` lines 191, 196)

- **Printed statement**: The intermediate Chebyshev-derivative formulas for $a_0$ and $b_0$ print $\cos\frac{\pi}{2 + 2T}$ in the arguments of $U'_{2T}$, $U'_T$, and $U'_{3T}$.
- **Note**: Specializing Eq. (1.6) at $n = 3$ gives $\frac{\pi}{Tn + 2} = \frac{\pi}{2 + 3T}$, which agrees with the closed-form right-hand sides on lines 193 and 198.
- **Witnesses**: `Papers.arxiv_2206_01697.extremalCoeffA_two_ne_literal_two_add_two_T` and `Papers.arxiv_2206_01697.extremalCoeffB_two_ne_literal_two_add_two_T` (`Papers/arxiv_2206_01697/Defs.lean`) verify at $T = 2$ that evaluating $U'_{2T}, U'_T, U'_{3T}$ at $\cos(\pi / (2 + 2T)) = \cos(\pi/6)$ yields $1$ and $1/3$, distinct from $a_0 = (-1 + 3\sqrt{2}/2)/2$ and $b_0 = (2 - \sqrt{2})/4$.

### 3. Sine Argument and Missing Exponent in Section 3.5.3 and Appendix Lemma 5.6 (`koebe.tex` lines 513, 517, 742)

- **Printed statement**: Line 513 and Lemma 5.6 (line 742) write $\sin(\pi\alpha)/2$ in place of $\sin(\pi\alpha/2)$, and line 517 omits the square on $(2 - \alpha - \sin(\pi\alpha/2))^2$ in the numerator.
- **Note**: Substituting $A(\pi/2) = \frac{2}{2-\alpha}\sin\frac{\pi\alpha}{2}$ into $(2 - A(\pi/2))^2 / (4 - A(\pi/2))$ produces $\frac{2(2 - \alpha - \sin(\pi\alpha/2))^2}{(2 - \alpha)(4 - 2\alpha - \sin(\pi\alpha/2))}$, and the proof of Lemma 5.6 (line 750) indeed bounds $\sin\frac{\pi\alpha}{2} < G_2(\alpha)$.
- **Formalization**: Because $\sin(\pi\alpha)/2 < \sin(\pi\alpha/2)$ on $(0, 1/8]$ and the rational expression decreases in its sine argument, both the intended $\sin(\pi\alpha/2)$ inequality (`lemma_5_6_large_T_bound_halfArg`, `lemma_5_6_large_T_bound_halfArg_sq`) and the literal $\sin(\pi\alpha)/2$ inequality (`lemma_5_6_large_T_bound`, `lemma_5_6_large_T_bound_sq`) hold and are proved in `Papers/arxiv_2206_01697/BudanBounds.lean`.

### 4. Minimization Domain in Section 4 Theorem 4.1 (`koebe.tex` line 573)

- **Printed statement**: $\min_{F \in \mathcal{S}^T} \min_{z \in \bar{\mathbb{D}}} \{|F(z)|\} = |B^{(T)}(e^{i\pi/T})| = 4\cos^2\bigl(\frac{\pi(1+T)}{2+3T}\bigr)$.
- **Note**: Every normalized trinomial $F \in \mathcal{S}^T$ satisfies $F(0) = 0$ with $0 \in \bar{\mathbb{D}}$, so the minimum of $|F(z)|$ over the closed unit disk $\bar{\mathbb{D}}$ is $0$. As established in Section 3.1 (lines 290–296), the Koebe radius is the minimum of $|F(z)|$ over the unit circle $\partial\mathbb{D} = \{z \in \mathbb{C} : |z| = 1\}$.
- **Witness**: `Papers.arxiv_2206_01697.inf_norm_extremalTrinomial_closedBall_eq_zero` (`Papers/arxiv_2206_01697/MainTheorem.lean`) verifies $0 \in \bar{\mathbb{D}}$, $|B^{(T)}(0)| = 0$, and $0 < 4\cos^2(\frac{\pi(1+T)}{2+3T})$. Theorem 4.1 (`theorem_4_1_main`) is stated on `Metric.sphere (0 : ℂ) 1` together with the exact Koebe radius of the family.

### 5. Uniqueness of the Extremizer up to Axial Symmetry $a \mapsto -a$ (`koebe.tex` lines 75, 163, 247–248, 573–585)

- **Printed statement**: The abstract (line 75) and Section 1 (line 163) state that $B^{(T)}$ is the unique extremizer of the Koebe problem, following Section 2's symmetry reduction to $a \ge 0$ (lines 247–248).
- **Note**: Because $U_T$ is symmetric under $(a, b) \mapsto (-a, b)$ and $F_{-a, b}(z) = e^{-i\pi/T} F_{a, b}(e^{i\pi/T} z)$, the reflected trinomial $z - a_0 z^{1+T} + b_0 z^{1+2T}$ also belongs to $\mathcal{S}^T$, is distinct from $B^{(T)}$ (as $a_0 > 0$), and attains the same minimal Koebe radius at $z = 1$.
- **Witnesses**: `Papers.arxiv_2206_01697.neg_extremalTrinomial_distinct_extremizer` (`Papers/arxiv_2206_01697/MainTheorem.lean`) certifies that `foldTrinomial T (-extremalCoeffA T) (extremalCoeffB T)` is a second distinct extremizer; `koebeRadius_foldTrinomial_eq_iff_of_nonneg` proves uniqueness of $B^{(T)}$ among $a \ge 0$, and `koebeRadius_foldTrinomial_eq_iff` classifies all extremizers in $U_T$ as precisely $\{(a_0, b_0), (-a_0, b_0)\}$.

### 6. Section 4 Proof-Summary Bullets (`koebe.tex` lines 580–582)

- **Printed statement**: The summary bullets compare $\Phi(a, b, \varphi) = |F(e^{i\varphi})|^2$ to $4\cos^2(\frac{\pi}{3-\alpha})$ without squaring the right-hand side, and line 582 states that $(a_0, b_0)$ admits a special direction $\hat{\varphi}$.
- **Note**: Since $\Phi = |F|^2$, the threshold is $[4\cos^2(\frac{\pi}{3-\alpha})]^2$; and by Appendix Lemma 5.4, $\mu(a_0, b_0) > 1$, so $(a_0, b_0)$ admits no special direction and attains its minimum in the main direction $e^{i\pi/T}$ (as stated at the end of line 582).
- **Witness**: `Papers.arxiv_2206_01697.extremalCoeffs_no_specialDirection` (`Papers/arxiv_2206_01697/MainTheorem.lean`).

### 7. Extraneous $\alpha^2$ Denominator in Appendix Lemma 5.1 (`koebe.tex` lines 598–599)

- **Printed statement**: $A'(t) = \frac{2(1-\alpha)G(t,\alpha)}{\alpha^2 (W(t))^2}\sin((2-\alpha)t)$ and $B'(t) = \frac{2(1-\alpha)G(t,\alpha)}{\alpha^2 (W(t))^2}\sin t$.
- **Note**: Direct differentiation of $U(t)/W(t)$ and $V(t)/W(t)$ yields $\frac{2(1-\alpha)G(t,\alpha)}{(W(t))^2}\sin((2-\alpha)t)$ and $\frac{2(1-\alpha)G(t,\alpha)}{(W(t))^2}\sin t$ without the $\alpha^2$ factor in the denominator. Since $\alpha^2 > 0$ cancels in $A'(t)/B'(t)$ and preserves signs, all downstream proofs are unaffected.
- **Witness**: `Papers.arxiv_2206_01697.curveU_div_curveW_deriv_ne_alphaSq_at_pi_div_three` (`Papers/arxiv_2206_01697/CurveLemmas.lean`) verifies at $\alpha = 1/2$, $t = \pi/3 \in (0, \pi/2)$ that the exact derivative $A'(\pi/3) = 1/8$ disagrees with the printed $\alpha^2$-denominator value $1/2$.

### 8. Minor Typographical Notes in Appendix Lemmas 5.3 and 5.4 (`koebe.tex` lines 661, 729)

- **Lemma 5.3 (line 661)**: Prints $\mu(t) = A(t)(1 + B(t))/B(t)$ without the factor $4$ in the denominator used in Section 3.5 (line 373) and Lemma 5.4 (line 683). Both functions are strictly decreasing on $[0, \pi/2]$, and both forms are proved (`curveACont_mul_one_add_curveBCont_div_curveBCont_strictAntiOn` and `curveMu_strictAntiOn` in `Papers/arxiv_2206_01697/CurveLemmas.lean`).
- **Lemma 5.4 (lines 696, 701, 715, 729)**: The intermediate display replaces the factor $8$ from line 696 by $1$ on lines 701 and 715 (writing $100\alpha R(\alpha)/(3-\alpha)^6$ instead of $800\alpha R(\alpha)/(3-\alpha)^6$, leaving the sign and $\hat{R}(\alpha)$ unchanged), and the closing sentence on line 729 cites Eq. (5.1) (the inequality of Lemma 5.2) in place of Lemma 5.4's own inequality $\mu(t^*) > 1$.

## Source & Attribution

- **Title**: *Koebe's theorem for trinomials with fold symmetry* (compiled TeX title: *On the Koebe quarter theorem for trinomials with fold symmetry*)
- **Author(s)**: Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos
- **Copyright**: Copyright © 2022 Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.01697 (`arXiv:2206.01697v1`, submitted 2022-06-03); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, parametric boundary characterizations, auxiliary analytic and Budan–Fourier lemmas (Appendix Lemmas 5.1–5.6), the exact characterization of the univalence domain $U_T$ (Section 2), the directional and boundary-curve reductions (Sections 3.1–3.5), and the main Koebe theorem for real $T$-fold symmetric univalent trinomials (Section 4, Theorem 4.1) for all integers $T \ge 1$.

All declarations are proved **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Reusable Budan–Fourier root-counting and interval-positivity machinery is provided in `PaperLib.Algebra.Polynomial.Budan`, and canonical univalent-function and Koebe-radius carriers (`Complex.IsSchlicht`, `Complex.koebeRadius`, `Complex.koebeFun`) are reused from `PaperLib.Analysis.Complex.UnivalentDistortion`.

## Main Result

In `Papers.arxiv_2206_01697.theorem_4_1_main`, for every integer $T \ge 1$, the trinomial
$$
B^{(T)}(z) = z + a_0 z^{1+T} + b_0 z^{1+2T},
$$
with
$$
a_0 = \frac{2}{2 + 3T}\left(-T + (2 + 2T)\cos\frac{\pi T}{2 + 3T}\right),
\qquad
b_0 = \frac{1}{2 + 3T}\left(2 + T - 2T\cos\frac{\pi T}{2 + 3T}\right),
$$
belongs to the class `foldSchlichtTrinomialSet T` of normalized real $T$-fold symmetric schlicht trinomials on the open unit disk $\mathbb{D}$, achieves the minimum boundary modulus
$$
\min_{F \in \mathcal{S}^T} \min_{|z| = 1} |F(z)|
= \bigl|B^{(T)}(e^{i\pi/T})\bigr|
= 4\cos^2\frac{\pi(1 + T)}{2 + 3T},
$$
determines the exact family Koebe radius `familyKoebeRadius (foldSchlichtTrinomialSet T) = trinomialKoebeRadius T`, and is the unique extremizer among trinomials with $a \ge 0$ (`koebeRadius_foldTrinomial_eq_iff_of_nonneg`) and unique up to the axial reflection $a \mapsto -a$ (rotation $z \mapsto e^{-i\pi/T} B^{(T)}(e^{i\pi/T} z)$) over all real coefficients (`koebeRadius_foldTrinomial_eq_iff`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2206_01697` (`Papers/arxiv_2206_01697.lean`) | Public umbrella re-exporting all formalization modules. |
| `Papers.arxiv_2206_01697.Section1` | Section 1 preliminaries: $T$-fold symmetry, Koebe domain and family Koebe radius, $T$-fold Koebe functions $K^{(T)}$, real schlicht polynomial classes, Chebyshev derivative identity, and candidate polynomials $Q_N$, $F^{(0)}$, $B^{(T)}$. |
| `Papers.arxiv_2206_01697.Defs` | Sections 2–3.3 carriers: `foldTrinomial`, `univalenceDomain`, boundary curves $\Gamma_1, \Gamma_2^{\pm}, \Gamma_3^{\pm}$ in $T$ and $\alpha = 1/(1+T)$ parameterizations, generalized Suffridge trinomial, and objective functions $\Phi, H, \mu$. |
| `Papers.arxiv_2206_01697.CurveLemmas` | Appendix Lemmas 5.1, 5.3, and 5.5; positivity and derivatives of $U, V, W, G$; monotonicity of $A, B, \mu$; unique minimum of $-A(t) + B(t)$ at $t^* = \pi/(3-\alpha)$; algebraic curve identities for $T = 1, 2$. |
| `Papers.arxiv_2206_01697.BudanBounds` | Appendix Lemmas 5.2, 5.4, and 5.6 via Budan–Fourier sign-variation certificates (`PaperLib.Algebra.Polynomial.Budan`), plus interval-certified Section 3.5.3 split-point bounds for $T \in \{3, 4, 5, 6\}$. |
| `Papers.arxiv_2206_01697.UnivalenceDomain` | Complete characterization `isSchlicht_trinomial_iff_mem_univalenceRegion` ($U_T = \mathrm{region}_T$), axial symmetry, compactness, interior/frontier decomposition, and $(-2\cos(T\varphi), 1) \notin U_T$. |
| `Papers.arxiv_2206_01697.BoundaryAnalysis` | Sections 3.1–3.5.2: boundary-extremum reduction, special-direction characterization and uniqueness, main-direction contraction $\min_{(a,b)\in U_T} H(a,b) = H(a_0,b_0)$, and strict bounds on $\Gamma_2^+$ and $\Gamma_1$. |
| `Papers.arxiv_2206_01697.MainTheorem` | Sections 3.5.3 and 4: threshold $\tilde{t}$ on $\Gamma_3^+$, unified treatment of $T = 1, 2, \{3,4,5,6\}, T \ge 7$, main theorem `theorem_4_1_main`, extremizer uniqueness, and Section 4 formalization notes witnesses. |
