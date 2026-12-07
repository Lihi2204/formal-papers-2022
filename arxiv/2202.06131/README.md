# Rotational $K^\alpha$-Translators in Minkowski Space (`arXiv:2202.06131`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the classification of spacelike and timelike rotational $K^\alpha$-translators in three-dimensional Lorentz–Minkowski space $\mathbb{R}_1^3 = (\mathbb{R}^3, dx^2 + dy^2 - dz^2)$. All definitions, theorems, propositions, corollaries, gluing properties, and formalization notes repairs are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of Muhittin Evren Aydin and Rafael López, *Rotational $K^\alpha$-Translators in Minkowski space* (`arXiv:2202.06131`, `main.tex`), two Gauss-curvature sign discrepancies for the hyperbolic spacelike-axis parametrization Eq. (4) and three parameter/domain discrepancies in the explicit $\alpha = 1/4$ corollaries (Corollaries 3.3, 4.4, and 4.9) were identified. All discrepancies, compiling counterexamples/witnesses, and sharp repaired classifications are formalized in `Papers/arxiv_2202_06131/ErrataCounterexamples.lean` and the corresponding classification modules under standard Lean axioms.

---

### 1. Gauss Curvature Sign and Complete $\alpha = 1/4$ Classification in Section 3.2 (Eq. (4), Spacelike Regime $f'(r)^2 > 1$)

- **Compiled location**: `main.tex`, Section 3.2, lines 297, 322, 344–361 (Theorem 3.7), and 382–386 (Corollary 3.9).
- **Source statement**: For Eq. (4), $X(r, \theta) = (f(r),\, r \sinh \theta,\, r \cosh \theta)$ with $f'(r)^2 > 1$ and unit normal
  $$N = -\frac{1}{\sqrt{f'^2 - 1}}(1,\, f' \sinh \theta,\, f' \cosh \theta),$$
  `main.tex` line 297 writes $K = -\frac{f' f''}{r (f'^2 - 1)^2}$, leading to $h^{(\alpha - 1)/\alpha} h' = +r$ for $h = (f'^2 - 1)^{-1/2}$, exponent base $m + \frac{2\alpha - 1}{2\alpha} r^2$ in Theorem 3.7, and the $\alpha = 1/4$ antiderivative
  $$f(r) = \pm \frac{1}{2} \left(r\sqrt{1 + m - r^2} + (1 + m) \arctan\!\left(\frac{r}{\sqrt{1 + m - r^2}}\right)\right), \quad r \in (0, \sqrt{1 + m}), \; m > -1.$$
- **Discrepancy and counterexample**: Direct computation from the first and second fundamental forms of Eq. (4) yields
  $$K = +\frac{f' f''}{r (f'^2 - 1)^2}$$
  (`rotSpacelikeAxisHyperbolic_gaussCurv_spacelike` in `SpacelikeAxisGeometry.lean`). For any $m > 0$ and $r \in (0, \sqrt{m})$, the un-repaired $\alpha = 1/4$ profile above satisfies $f'(r)^2 = 1 + m - r^2 > 1$ (genuinely spacelike) yet has strictly negative Gauss curvature
  $$K = -\frac{1}{(m - r^2)^2} < 0,$$
  violating $K > 0$ in Definition 1.1 (`erratum1_spacelike_spacelikeAxis_quarter_neg_gaussCurv`, `erratum1_counterexample_m4_r1`, and `erratum1_counterexample_m3_r1` in `ErrataCounterexamples.lean`).
- **Formalization**: With $K = +f' f'' / (r (f'^2 - 1)^2)$, $h$ satisfies $h^{(\alpha - 1)/\alpha} h' = -r$, so the exponent base in Theorem 3.7 becomes $m - \frac{2\alpha - 1}{2\alpha} r^2$ (`spacelike_spacelikeAxis_classification` in `SpacelikeSpacelikeAxis.lean`, with maximal domains $(0, \infty)$ for $\alpha = 1/2, m > 0$; $(0, \infty)$ for $\alpha \in (0, 1/2), m \ge 0$ or $(\sqrt{\frac{2\alpha}{2\alpha - 1} m}, \infty)$ for $\alpha \in (0, 1/2), m < 0$; and $(0, \sqrt{\frac{2\alpha}{2\alpha - 1} m})$ for $\alpha \notin [0, 1/2], m > 0$). For $\alpha = 1/4$ (Corollary 3.9), $f'(r)^2 = 1 + m + r^2 > 1$ (`m + r^2 > 0`) yields a genuine spacelike rotational $K^{1/4}$-translator on $(\max(0, \sqrt{-m}), \infty)$ for **every** $m \in \mathbb{R}$ (`spacelikeAxisQuarterLogClosedForm`, `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_all`, `spacelike_spacelikeAxis_quarter_classification`, and `spacelike_spacelikeAxis_quarter_classification_branches` in `SpacelikeSpacelikeAxisExamples.lean`):
  1. **$m > -1$**: $f(r) = c_0 \pm \frac{1}{2}\left(r\sqrt{1 + m + r^2} + (1 + m)\operatorname{arsinh}\!\left(\frac{r}{\sqrt{1 + m}}\right)\right)$ on $(0, \infty)$ (for $m \ge 0$) or $(\sqrt{-m}, \infty)$ (for $-1 < m < 0$) (`spacelikeAxisQuarterAntideriv`, `isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter`).
  2. **$m = -1$**: the parabola $f(r) = c_0 \pm \frac{1}{2} r^2$ on $(1, \infty)$ (`isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_parabola`).
  3. **$m < -1$**: $f(r) = c_0 \pm \frac{1}{2}\left(r\sqrt{1 + m + r^2} + (1 + m)\log\!\left(r + \sqrt{1 + m + r^2}\right)\right)$ on $(\sqrt{-m}, \infty)$ (`isSpacelikeKAlphaTranslatorOn_spacelikeAxis_quarter_lt_neg_one`).

---

### 2. Gauss Curvature Sign and Complete $\alpha = 1/4$ Classification in Section 4.2 (Eq. (4), Timelike Regime $f'(r)^2 < 1$)

- **Compiled location**: `main.tex`, Section 4.2, lines 542, 546–573 (Theorem 4.5), 575–577, 579–590 (Corollary 4.6), and 592–596 (Corollary 4.7).
- **Source statement**: For Eq. (4) with $f'(r)^2 < 1$, `main.tex` line 542 writes $K = -\frac{f' f''}{r (1 - f'^2)^2}$, leading to exponent base $m - \frac{2\alpha - 1}{2\alpha} r^2$ in Theorem 4.5, non-existence of orthogonal axis intersections in Corollary 4.6, and the $\alpha = 1/4$ antiderivative
  $$f(r) = \pm \frac{1}{2}\left(r\sqrt{1 - m - r^2} + (1 - m)\arctan\!\left(\frac{r}{\sqrt{1 - m - r^2}}\right)\right), \quad r \in (0, \sqrt{1 - m}), \; m < 1.$$
- **Discrepancy and counterexample**: Direct computation gives
  $$K = +\frac{f' f''}{r (1 - f'^2)^2}$$
  (`rotSpacelikeAxisHyperbolic_gaussCurv_timelike` in `SpacelikeAxisGeometry.lean`). For any $m < 1$ and $r \in (0, \sqrt{1 - m})$ with $m + r^2 > 0$, the un-repaired $\alpha = 1/4$ profile above satisfies $f'(r)^2 = 1 - m - r^2 < 1$ (genuinely timelike) yet has strictly negative Gauss curvature
  $$K = -\frac{1}{(m + r^2)^2} < 0,$$
  violating $K > 0$ (`erratum2_timelike_spacelikeAxis_quarter_neg_gaussCurv` and `erratum2_counterexample_m_half_r_half` in `ErrataCounterexamples.lean`).
- **Formalization**: With $K = +f' f'' / (r (1 - f'^2)^2)$, $h = (1 - f'^2)^{-1/2}$ satisfies $h^{(\alpha - 1)/\alpha} h' = +r$, so the exponent base in Theorem 4.5 becomes $m + \frac{2\alpha - 1}{2\alpha} r^2$ (`timelike_spacelikeAxis_hyperbolic_classification` in `TimelikeSpacelikeAxisHyperbolic.lean`). Consequently:
  1. For $\alpha \in (0, 1/2)$, lightlike-degeneration gluing at $r_0 = \sqrt{\frac{2\alpha}{1 - 2\alpha} m}$ connects the timelike Eq. (4) branch on $(0, r_0)$ with $m > 0$ to the spacelike Eq. (4) branch on $(r_0, \infty)$ with parameter $-m < 0$ (`spacelikeAxis_hyperbolic_spacelike_timelike_gluing`).
  2. In Corollary 4.6, taking $m = 1$ yields a timelike rotational $K^\alpha$-translator parametrized by Eq. (4) intersecting the rotation axis orthogonally ($\lim_{r \to 0^+} f'(r) = 0$) for every $\alpha \neq 0$, whereas $m = 0$ leaves the real domain for $\alpha \in (0, 1/2)$ (`exists_orthogonal_axis_timelike_spacelikeAxis_hyperbolic`).
  3. In Corollary 4.7 ($\alpha = 1/4$), $f'(r)^2 = 1 - m + r^2 \in (0, 1)$ yields a genuine timelike rotational $K^{1/4}$-translator for **every** $m > 0$ (`spacelikeAxisHyperbolicTimelikeQuarterLogClosedForm`, `timelike_spacelikeAxis_hyperbolic_quarter_all`, `timelike_spacelikeAxis_hyperbolic_quarter_classification`, and `timelike_spacelikeAxis_hyperbolic_quarter_classification_branches` in `TimelikeSpacelikeAxisHyperbolic.lean`):
     - **$0 < m < 1$**: $f(r) = c_0 \pm \frac{1}{2}\left(r\sqrt{1 - m + r^2} + (1 - m)\operatorname{arsinh}\!\left(\frac{r}{\sqrt{1 - m}}\right)\right)$ on $(0, \sqrt{m})$ (`spacelikeAxisHyperbolicTimelikeQuarterClosedForm`, `timelike_spacelikeAxis_hyperbolic_quarter`).
     - **$m = 1$**: the parabola $f(r) = c_0 \pm \frac{1}{2} r^2$ on $(0, 1)$ (`timelike_spacelikeAxis_hyperbolic_quarter_parabola`).
     - **$m > 1$**: $f(r) = c_0 \pm \frac{1}{2}\left(r\sqrt{1 - m + r^2} + (1 - m)\log\!\left(r + \sqrt{1 - m + r^2}\right)\right)$ on $(\sqrt{m - 1}, \sqrt{m})$ (`timelike_spacelikeAxis_hyperbolic_quarter_gt_one`).

---

### 3. Maximal Spacelike Domain in Corollary 3.3 (Eq. (3), $\alpha = 1/4$)

- **Compiled location**: `main.tex`, Section 3.1, lines 244–248 (Corollary 3.3).
- **Source statement**: Corollary 3.3 writes $r \in (0, \sqrt{1 - m})$ and $m < 1$ for the explicit $\alpha = 1/4$ spacelike translator profile with timelike axis Eq. (3).
- **Discrepancy and counterexample**: On $(0, \sqrt{1 - m})$, the closed-form profile has $f'(r)^2 = 1 - m - r^2$, so $EG - F^2 = r^2(1 - f'(r)^2) = r^2(m + r^2)$. When $m < 0$ and $r \in (0, \sqrt{-m}] \subset (0, \sqrt{1 - m})$, $1 - f'(r)^2 \le 0$: the surface is timelike for $r \in (0, \sqrt{-m})$ and metric-degenerate at $r = \sqrt{-m}$, so $(0, \sqrt{1 - m})$ is never a spacelike translator domain when $m < 0$ (`erratum3_cor33_not_spacelike_le_sqrt_neg_m`, `erratum3_cor33_not_translator_full_domain`, and `erratum3_counterexample_m_neg3_r1` at $m = -3, r = 1$ in `ErrataCounterexamples.lean`).
- **Formalization**: Consistent with Theorem 3.2 (line 231), the maximal spacelike domain is $(\sqrt{-m}, \sqrt{1 - m})$ for $m < 0$ and $(0, \sqrt{1 - m})$ for $0 \le m < 1$ (`spacelike_timelikeAxis_quarter` and `spacelike_timelikeAxis_quarter_classification` in `SpacelikeTimelikeAxisCorollaries.lean`).

---

### 4. Parameter Range and Maximal Timelike Domain in Corollary 4.4 (Eq. (3), $\alpha = 1/4$)

- **Compiled location**: `main.tex`, Section 4.1, lines 530–534 (Corollary 4.4).
- **Source statement**: Corollary 4.4 writes $r \in (0, \sqrt{1 + m})$ and $m > -1$ for the explicit $\alpha = 1/4$ timelike translator profile with timelike axis Eq. (3).
- **Discrepancy and counterexample**: On $(0, \sqrt{1 + m})$, $f'(r)^2 = 1 + m - r^2$, so the timelike condition $f'(r)^2 > 1$ is equivalent to $m - r^2 > 0$:
  1. For $-1 < m \le 0$, $f'(r)^2 < 1$ for every $r \in (0, \sqrt{1 + m})$, so `rotTimelikeAxisParam f` is spacelike everywhere and never timelike (`erratum4_cor44_nonpos_m_spacelike_everywhere` and `erratum4_counterexample_m0_r_half`).
  2. For $m > 0$ and $r \in [\sqrt{m}, \sqrt{1 + m})$, `rotTimelikeAxisParam f` is metric-degenerate at $r = \sqrt{m}$ and spacelike on $(\sqrt{m}, \sqrt{1 + m})$ (`erratum4_cor44_pos_m_not_timelike_ge_sqrt_m` and `erratum4_counterexample_m1_r_six_fifths`).
  Consequently, for every $m > -1$, the full source interval $(0, \sqrt{1 + m})$ fails `IsTimelikeKAlphaTranslatorOn` (`erratum4_cor44_not_translator_full_domain` in `ErrataCounterexamples.lean`).
- **Formalization**: Consistent with Theorem 4.2 (line 517), timelike $K^{1/4}$-translators with timelike axis exist if and only if $m > 0$, with maximal domain $(0, \sqrt{m})$ (`timelike_timelikeAxis_quarter` and `timelike_timelikeAxis_quarter_classification` in `TimelikeTimelikeAxis.lean`).

---

### 5. Parameter Range in Corollary 4.9 (Eq. (5), $\alpha = 1/4$)

- **Compiled location**: `main.tex`, Section 4.2, lines 640–643 (Corollary 4.9).
- **Source statement**: Corollary 4.9 states the logarithmic closed form on $(\sqrt{1 - m}, \infty)$ with $m \le 1$ (and $(0, \infty)$ at $m = 1$).
- **Discrepancy and witness**: By Theorem 4.8 (`main.tex` line 630), for $\alpha \in (0, 1/2)$ solutions also exist for every $m > 1$ on $(0, \infty)$; at $\alpha = 1/4$, $-1 + m + r^2 > 0$ on $(0, \infty)$ whenever $m \ge 1$, so the same closed form defines a genuine timelike rotational $K^{1/4}$-translator for every $m > 1$ as well (`erratum5_cor49_gt_one_witness` at $m = 2$ in `ErrataCounterexamples.lean`).
- **Formalization**: Both sufficiency and necessity hold across all $m \in \mathbb{R}$ on $((\text{if } m < 1 \text{ then } \sqrt{1 - m} \text{ else } 0), \infty)$ (`timelike_spacelikeAxis_cosine_quarter_all` and `timelike_spacelikeAxis_cosine_quarter_classification` in `TimelikeSpacelikeAxisCosine.lean`).

## Source & Attribution

- **Title**: *Rotational $K^\alpha$-translators in Minkowski space*
- **Author(s)**: Muhittin Evren Aydin, Rafael López
- **Copyright**: Copyright © 2022 Muhittin Evren Aydin, Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06131 (`arXiv:2202.06131v1`); arXiv math.DG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Structure

A non-degenerate (spacelike or timelike) surface $\Sigma \subset \mathbb{R}_1^3$ with Gauss curvature $K > 0$ and unit normal $N$ is a $K^\alpha$-translator ($\alpha \neq 0$) with speed $\vec{v} \in \mathbb{R}_1^3$ if $K^\alpha = \langle N, \vec{v} \rangle$ (Definition 1.1). Rotational surfaces in $\mathbb{R}_1^3$ fall into three causal families according to the rotation axis:

1. **Timelike axis $\mathbb{R} e_3$** (Eq. (3)): $X(r, \theta) = (r \cos \theta, r \sin \theta, f(r))$, spacelike when $f'^2 < 1$ and timelike when $f'^2 > 1$.
2. **Spacelike axis $\mathbb{R} e_1$**:
   - Hyperbolic parametrization Eq. (4): $X(r, \theta) = (f(r), r \sinh \theta, r \cosh \theta)$, spacelike when $f'^2 > 1$ and timelike when $f'^2 < 1$.
   - Hyperbolic-cosine parametrization Eq. (5): $X(r, \theta) = (f(r), r \cosh \theta, r \sinh \theta)$, always timelike.
3. **Lightlike axis $\mathbb{R}(e_2 + e_3)$** (Eq. (6)): $X(r, t) = (2rt, f(r) + r - rt^2, f(r) - r - rt^2)$, spacelike when $f' > 0$ and timelike when $f' < 0$.

In every case, the speed $\vec{v}$ must be parallel to the rotation axis, reducing the $K^\alpha$-translator PDE to a first-order separable ODE whose maximal domains, complete closed-form $\alpha = 1/4$ classifications (both sufficiency and necessity), axis-intersection behavior, and lightlike-degeneration extensions across causal types are completely classified. See `## Formalization Notes` for two Gauss-curvature sign corrections in Sections 3.2 and 4.2 (Eq. (4), including the full $m \in \mathbb{R}$ and $m > 0$ parameter branches of Corollaries 3.9 and 4.7) and three $\alpha = 1/4$ domain/parameter corrections in Corollaries 3.3, 4.4, and 4.9.

## Module Map

| Module | Source correspondence (`main.tex`) | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2202_06131.Basic` | Section 1 (Definition 1.1), Section 2 | Minkowski metric `minkowski3Sign`/`minkowski3Inner`, `IsKAlphaTranslatorAt`, parametrizations Eqs. (3)–(6), ODE integration lemmas |
| `Papers.arxiv_2202_06131.DifferentialGeometry` | Section 2, Section 3.1 (Eq. (7)), Section 4.1 | First/second fundamental forms, unit normals, and Gauss curvature for Eq. (3) |
| `Papers.arxiv_2202_06131.SpacelikeAxisGeometry` | Section 2, Section 3.2 (Eq. (10)), Section 4.2 | First/second fundamental forms, unit normals, and Gauss curvature for Eqs. (4) and (5) |
| `Papers.arxiv_2202_06131.LightlikeAxisGeometry` | Section 2, Section 3.3, Section 4.3 | First/second fundamental forms, unit normals, and Gauss curvature for Eq. (6) |
| `Papers.arxiv_2202_06131.SpacelikeTimelikeAxis` | Section 3.1 (Proposition 3.1, Theorem 3.2) | Speed parallelism (Proposition 3.1) and necessity classification (Theorem 3.2) for spacelike Eq. (3) |
| `Papers.arxiv_2202_06131.SpacelikeTimelikeAxisExamples` | Section 3.1 (Theorem 3.2, lines 216–249) | Constructive maximal-domain existence and endpoint derivative limits for spacelike Eq. (3) |
| `Papers.arxiv_2202_06131.SpacelikeTimelikeAxisCorollaries` | Section 3.1 (Corollaries 3.3–3.4) | Sharp $\alpha = 1/4$ closed-form sufficiency & necessity (Corollary 3.3) and axis non-orthogonality / conical points (Corollary 3.4) |
| `Papers.arxiv_2202_06131.SpacelikeSpacelikeAxis` | Section 3.2 (Proposition 3.6, Theorem 3.7) | Speed parallelism (Proposition 3.6) and necessity classification (amended Theorem 3.7) for spacelike Eq. (4) |
| `Papers.arxiv_2202_06131.SpacelikeSpacelikeAxisExamples` | Section 3.2 (Theorem 3.7, Corollaries 3.8–3.9) | Maximal-domain existence (Theorem 3.7), axis non-orthogonality (Corollary 3.8), and full $m \in \mathbb{R}$ repaired $\alpha = 1/4$ classification (Corollary 3.9) |
| `Papers.arxiv_2202_06131.LightlikeAxisTranslators` | Section 3.3 (Proposition 3.10, Theorem 3.11, Corollary 3.12), Section 4 (Proposition 4.1) | Speed parallelism (Propositions 3.10 and 4.1) and classification for spacelike Eq. (6) (Theorem 3.11, Corollary 3.12 sufficiency & necessity, $m = 0$ family) |
| `Papers.arxiv_2202_06131.TimelikeTimelikeAxis` | Section 4.1 (Proposition 4.1, Theorem 4.2, Corollaries 4.3–4.4) | Classification of timelike Eq. (3) translators (Theorem 4.2), gluing to spacelike Eq. (3), Corollary 4.3, and sharp $\alpha = 1/4$ sufficiency & necessity (Corollary 4.4) |
| `Papers.arxiv_2202_06131.TimelikeSpacelikeAxisHyperbolic` | Section 4.2 (Theorem 4.5, Corollaries 4.6–4.7) | Classification of timelike Eq. (4) translators (amended Theorem 4.5), gluing, amended Corollary 4.6, and full $m > 0$ repaired $\alpha = 1/4$ classification (Corollary 4.7) |
| `Papers.arxiv_2202_06131.TimelikeSpacelikeAxisCosine` | Section 4.2 (Theorem 4.8, Corollaries 4.9–4.10) | Classification of timelike Eq. (5) translators (Theorem 4.8), full $m \in \mathbb{R}$ $\alpha = 1/4$ sufficiency & necessity (Corollary 4.9), orthogonal axis intersection (Corollary 4.10) |
| `Papers.arxiv_2202_06131.LightlikeAxisTimelikeTranslators` | Section 4.3 (Theorem 4.11, Corollary 4.12) | Classification of timelike Eq. (6) translators (Theorem 4.11), gluing to spacelike Eq. (6), and $\alpha = 1/4$ sufficiency & necessity (Corollary 4.12) |
| `Papers.arxiv_2202_06131.ErrataCounterexamples` | Sections 3.1, 3.2, 4.1, 4.2 | Compiling counterexamples and witnesses for the curvature-sign discrepancies on Eq. (4) and the domain/parameter discrepancies in Corollaries 3.3, 4.4, and 4.9 |
