# The Hardy–Littlewood–Pólya Inequality of Majorization in the Context of $\omega$-$m$-Star-Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2207.08058v1` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom or external axioms.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
`main.tex` (`arXiv:2207.08058v1`, Geanina Maria Lăchescu and
Ionel Rovența, *"The Hardy-Littlewood-Pólya inequality of majorization in the context of
$\omega$-$m$-star-convex functions"*), together with the amended Lean statements and compiling
counterexamples verified under standard Lean axioms.

---

### 0. Modulus scaling for nonnegative linear combinations $\alpha \Phi + \beta \Psi$ and product sums $\Phi \times \Psi$ (`main.tex`, Section 2, lines 205–216)

- **Source statement**: Lines 205–216 remark that if $\Phi, \Psi : C \to \mathbb{R}$ are
  $\omega$-$m$-star-convex and $\alpha, \beta \in \mathbb{R}_+$, then $\alpha\Phi + \beta\Psi$,
  $\sup\{\Phi, \Psi\}$, and $\Phi \times \Psi$ on $C \times C$ are functions "of the same nature".
- **Mathematical analysis**:
  1. Under multiplication by $\alpha, \beta \ge 0$, the modulus scales to $(\alpha + \beta)\omega$;
     retaining the fixed modulus $\omega \ge 0$ holds when $\alpha + \beta \ge 1$, whereas for
     $\alpha + \beta < 1$ a fixed positive modulus shrinks: e.g. $\Phi(x) = x^2$ is
     $r^2$-$1$-star-convex on $\mathbb{R}$, while $\frac{1}{2} x^2$ fails $r^2$-$1$-star-convexity
     at $x = 0, y = 1, \lambda = 1/2$.
  2. For the direct sum $(x, y) \mapsto \Phi(x) + \Psi(y)$ on $C_1 \times C_2$ under the product
     `max` norm, retaining the same modulus $\omega$ requires $\omega \ge 0$ (since
     $\omega(\max\{\Vert x_1 - x_2\Vert, \Vert y_1 - y_2\Vert\}) \le \omega(\Vert x_1 - x_2\Vert) + \omega(\Vert y_1 - y_2\Vert)$
     fails for negative $\omega$): e.g. $\Phi(x) = -x^2$ is $(-r^2)$-$1$-star-convex on
     $\mathbb{R}$, yet $(x, y) \mapsto -x^2 - y^2$ fails $(-r^2)$-$1$-star-convexity on
     $\mathbb{R} \times \mathbb{R}$ at $(0, 0), (1, 1), \lambda = 1/2$.
- **Lean formalization (`Papers/arxiv_2207_08058/StarConvexity.lean`)**:
  - `OmegaMStarConvexOn.add_const_smul`: proves $((\alpha + \beta)\omega)$-$m$-star-convexity for all
    $\alpha, \beta \ge 0$.
  - `OmegaMStarConvexOn.add_const_smul_of_one_le`: proves retention of $\omega$ when
    $\alpha + \beta \ge 1$ and $\omega \ge 0$.
  - `not_omegaMStarConvexOn_half_sq`: compiling sharpness witness for $\alpha + \beta = 1/2 < 1$.
  - `OmegaMStarConvexOn.prod_add` and `not_omegaMStarConvexOn_prod_add_neg_sq`: direct-sum closure
    under $\omega \ge 0$ and compiling counterexample for signed $\omega(r) = -r^2$.

---

### 1. Perspective preservation of $m$-star-convexity (`main.tex`, Section 2, lines 235–245)

- **Source statement**: Lines 235–238 state that if $f : C \to \mathbb{R}$ is $m$-star-convex on a
  cone $C$, then its perspective $\widetilde{f}(\mathbf{x}, t) = t f(\mathbf{x} / t)$ is
  $m$-star-convex on $C \times (0, \infty)$; lines 239–245 apply this to Mocanu's polynomial
  $f(x) = x^4 - 5x^3 + 9x^2 - 5x$ on $[0, \infty)$ ($m = 16/17$) to assert $(16/17)$-star-convexity
  of $(x, t) \mapsto (x^4 - 5x^3 t + 9x^2 t^2 - 5x t^3) / t^3$ on $[0, \infty) \times (0, \infty)$.
- **Mathematical analysis**: Because $\widetilde{f}$ is positively $1$-homogeneous
  ($\widetilde{f}(m(\mathbf{y}, s)) = m \widetilde{f}(\mathbf{y}, s)$), evaluating the
  $m$-star-convexity inequality at $(\mathbf{x}, 1)$ and $(m^{-1} \mathbf{y}, m^{-1})$ yields
  $f((1 - \lambda)\mathbf{x} + \lambda \mathbf{y}) \le (1 - \lambda) f(\mathbf{x}) + \lambda f(\mathbf{y})$.
  Thus $\widetilde{f}$ is $m$-star-convex on $C \times (0, \infty)$ ($m > 0$) **if and only if**
  $f$ is convex in the usual sense ($m = 1$) on $C$. Since Mocanu's polynomial has $f''(1) = -6 < 0$,
  its perspective fails $m$-star-convexity for every $m > 0$ (for example at $(1, 1)$ and $(3/2, 1)$
  with $\lambda = 1/10$ and $m = 16/17$).
- **Lean formalization (`Papers/arxiv_2207_08058/StarConvexity.lean`)**:
  - `mStarConvexOn_realPerspective_iff` and `mStarConcaveOn_realPerspective_iff`: exact equivalence
    between $m$-star-convexity of `TauCeti.realPerspective f` on `C ×ˢ Ioi 0` and `ConvexOn ℝ C f`.
  - `not_mStarConvexOn_realPerspective_mocanuPoly`: explicit counterexample disproving
    $(16/17)$-star-convexity (and $m$-star-convexity for all $m > 0$) of Mocanu's perspective on
    `[0, ∞) × (0, ∞)`.

---

### 2. Domain closure, $(27/28)$-star-convexity, and differential isotonicity of $\Upsilon$ (`main.tex`, Section 2, lines 375–408)

- **Source statement**: For $\gamma(x) = -2x^3 + 5x^2 + 6x$ on $(-\infty, 1]$, lines 375–408 consider
  its perspective $\Upsilon(x, y) = -2\frac{x^3}{y^2} + 5\frac{x^2}{y} + 6x$ on
  $D = (-\infty, 1] \times [1, \infty)$ and state that $\Upsilon$ is $(27/28)$-star-convex on $D$
  with isotone differential $d\Upsilon$ (citing positivity of the diagonal entries of $\nabla^2 \Upsilon$
  when $6x - 5y \le 0$).
- **Mathematical analysis**:
  1. $D = (-\infty, 1] \times [1, \infty)$ is not $(27/28)$-star-closed: for $p = (0, 1) \in D$,
     $q = (0, 1) \in D$, and $\lambda = 1/2$, the second coordinate of
     $(1 - \lambda) p + \lambda \cdot \frac{27}{28} q$ is $\frac{55}{56} < 1$.
  2. Even at pairs whose $(27/28)$-star combination lies strictly inside $D$, $\Upsilon$ violates
     the $(27/28)$-star-convexity inequality: at $p_1 = (1, 6/5) \in D$, $p_2 = (1, 21/20) \in D$,
     and $\lambda = 1/2$, we have
     $(1 - \lambda) p_1 + \lambda \cdot \frac{27}{28} p_2 = (\frac{55}{56}, \frac{177}{160}) \in D$,
     while $\Upsilon(\frac{55}{56}, \frac{177}{160}) > \frac{1}{2} \Upsilon(1, 6/5) + \frac{27}{56} \Upsilon(1, 21/20)$.
  3. Operator isotonicity of $d\Upsilon$ on $\mathbb{R}^2_+$ requires all four entries of
     $\nabla^2 \Upsilon$ to be nonnegative, whereas
     $\partial_y \Upsilon(x, y) = \frac{x^2}{y^3}(4x - 5y)$ decreases in $x$ on $[0, 1]$: for
     $(0, 1) \le (1/2, 1)$ in $D$ and $v = (0, 1) \ge 0$,
     $d\Upsilon(1/2, 1)(0, 1) = -\frac{3}{4} < 0 = d\Upsilon(0, 1)(0, 1)$ (moreover, at
     $(1, 1) \in D$ we have $6x - 5y = 1 > 0$ and $\partial_{xx}\Upsilon(1, 1) = -2 < 0$).
- **Lean formalization (`Papers/arxiv_2207_08058/Majorization.lean`)**:
  - `mStarConvexOn_gammaPoly`: verifies $(27/28)$-star-convexity of $\gamma$ on $(-\infty, 1]$.
  - `not_mStarClosed_upsilonDomain`, `not_mStarConvexOn_upsilonFun`, and
    `not_isotone_gateauxDeriv_upsilonFun`: explicit counterexamples to all three claims on
    $(-\infty, 1] \times [1, \infty)$.
  - `convexOn_upsilonFun_sublevel`: proves genuine convexity of $\Upsilon$ on the sublevel wedge
    $\{(x, y) \mid y > 0 \text{ and } 6x - 5y \le 0\}$ where $\gamma(x / y)$ is convex.

---

### 3. Omitted factor $m$ on the modulus sum in Theorem 1 (`\ref{thmHLPgen}`, `\eqref{Cons1}`, lines 515–517) and Section 5 perturbation (`main.tex`, lines 591–597)

- **Source statement**: Equation `\eqref{Cons1}` in Theorem `\ref{thmHLPgen}` states
  $$m \sum_{k=1}^N \lambda_k \Phi(\mathbf{y}_k) \ge \sum_{k=1}^N \lambda_k \Phi(\mathbf{x}_k) + \sum_{k=1}^N \lambda_k \omega(\Vert \mathbf{x}_k - \mathbf{y}_k \Vert),$$
  and lines 591–597 write
  $$m \sum_{k=1}^N \lambda_k \Phi(\mathbf{y}_k) \ge \sum_{k=1}^N \lambda_k \Phi(\mathbf{x}_k) + \sum_{k=1}^N \lambda_k \omega(\Vert \mathbf{x}_k - \mathbf{y}_k \Vert) - (1 + m)\delta$$
  for the perturbed function $\Psi = \Phi + \Pi$ ($|\Pi| \le \delta$).
  Lines 577–579 also leave the right-majorization (`\prec_{wmR^\uparrow}` / `\prec_{mR^\uparrow}`)
  variant of Theorem `\ref{thmHLPgen}` as an exercise.
- **Mathematical analysis**: Lemma `\ref{lem1}` (`\eqref{grad_ineq}`, line 277) proves
  $m \Phi(\mathbf{y}_k) - \Phi(\mathbf{x}_k) \ge d\Phi(\mathbf{x}_k)(m\mathbf{y}_k - \mathbf{x}_k) + m \omega(\Vert \mathbf{x}_k - \mathbf{y}_k \Vert)$,
  with the factor $m$ multiplying $\omega(\Vert \mathbf{x}_k - \mathbf{y}_k \Vert)$. Summing with
  weights $\lambda_k$ yields $m \sum_{k=1}^N \lambda_k \omega(\Vert \mathbf{x}_k - \mathbf{y}_k \Vert)$
  rather than $\sum_{k=1}^N \lambda_k \omega(\Vert \mathbf{x}_k - \mathbf{y}_k \Vert)$. Without the
  factor $m$, `\eqref{Cons1}` fails for $N = 1$, $\lambda_1 = 1$, $m = 1/4$, $\Phi(x) = x^2$,
  $\omega(r) = r^2$ on $\mathbb{R}$ at $x_1 = 1/4$, $y_1 = 1$: $\Phi$ is $\omega$-$(1/4)$-star-convex
  with isotone derivative $2x$ and $x_1 = m y_1$, yet
  $m \Phi(y_1) = \frac{1}{4} < \frac{5}{8} = \Phi(x_1) + \omega(|x_1 - y_1|)$.
  In addition, lines 594–595 write $\Phi$ instead of $\Psi = \Phi + \Pi$ in the perturbed display.
  For the right-increasing exercise (`\prec_{mR^\uparrow}`), at $m = 1$ the inequality reverses
  ($\sum \lambda_k \Phi(\mathbf{y}_k) + \sum \lambda_k \omega(\Vert \mathbf{y}_k - \mathbf{x}_k \Vert) \le \sum \lambda_k \Phi(\mathbf{x}_k)$),
  whereas for $0 < m < 1$ no HLP inequality holds in either direction (even for $\Phi(t) = t^2$ at
  $m = 1/2$, witnessed by $(x_1, y_1) = ((1/2, 1/2), (1, 1))$ vs $(x_2, y_2) = ((-4, 5), (0, 2))$).
- **Lean formalization (`Papers/arxiv_2207_08058/HLPMajorization.lean`, `FurtherResults.lean`)**:
  - `hlp_mLeftMaj`, `hlp_weakMLeftMaj`, `hlp_mLeftMaj_integral`, `hlp_weakMLeftMaj_integral`:
    repaired Hardy–Littlewood–Pólya inequalities with `m • ∑ k, w k • ω ‖x k - y k‖`.
  - `not_hlp_mLeftMaj_without_m_factor`: compiling counterexample disproving `\eqref{Cons1}` without
    the factor $m$.
  - `hlp_mRightMaj_convex_rev`, `hlp_weakMRightMaj_convex_rev`, `not_hlp_mRightMaj_cons1`,
    `not_hlp_mRightMaj_lt_one`: $m = 1$ reversed-direction right-majorization theorems and compiling
    counterexamples for unreversed $m = 1$ and both directions when $0 < m < 1$.
  - `hlp_mLeftMaj_bounded_perturb`, `hlp_weakMLeftMaj_bounded_perturb`: repaired perturbation bounds
    stated for `Φ + P` with the factor $m$ on the modulus sum.

---

### 4. Minor variable typo in local approximate $m$-star-convexity (`main.tex`, Section 5, lines 639–642)

- **Source statement**: The definition of locally approximately $m$-star-convex functions quantifies
  over $\lambda \in (0, 1)$ on line 638, then writes $\varepsilon t (1 - t) \Vert x - y \Vert$ with
  an unbound variable $t$ on line 641.
- **Lean formalization (`Papers/arxiv_2207_08058/FurtherResults.lean`)**:
  - `LocallyApproxMStarConvexOn` uses the bound $\lambda \in (0, 1)$ (`t` in Lean) consistently in
    both the combination and the error term `ε * t * (1 - t) * ‖x - y‖`.

---

### 5. Vacuity of $\omega$-$m$-$M_p$-star-convexity for $p > 0, m < 1$, sign reversal in $M_p$-convexity for $p < 0$, and Lemma 4 (`\ref{lem4}`, lines 665–715)

- **Source statements**:
  1. Definition (, lines 670–674) defines $\omega$-$m$-$M_p$-star-convexity via
     $\Phi((1 - \lambda)\mathbf{x} + \lambda \mathbf{y}) \le ((1 - \lambda)\Phi(\mathbf{x})^p + m\lambda \Phi(\mathbf{y})^p)^{1/p} - m\lambda(1 - \lambda)\omega(\Vert \mathbf{x} - \mathbf{y} \Vert)$,
     and lines 677–678 define $\omega$-$m$-$M_p$-star-concavity by reversing the inequality.
  2. Lines 684–686 state that for $p \neq 0$, $M_p$-convex ($M_p$-concave) functions are precisely
     the functions $\Phi$ such that $\Phi^p$ is convex (concave).
  3. Lemma `\ref{lem4}` (lines 694–714) states that if $C \subseteq E$ is open and convex,
     $\Phi : C \to \mathbb{R}_+$ is Gâteaux differentiable and $\omega$-$m$-$M_p$-star-convex, and
     $p \neq 0$, then
     $$\Phi^p(\mathbf{y}) \ge \Phi^p(\mathbf{x}) + p \Phi(\mathbf{x})^{p-1} d\Phi(\mathbf{x})(\mathbf{y} - \mathbf{x}) + m \omega(\Vert \mathbf{x} - \mathbf{y} \Vert),$$
     and remarks on lines 713–714 that for $\omega$-$m$-$M_p$-star-concave functions the same
     inequality works "in the reverse direction".
- **Mathematical analysis**:
  1. In `\eqref{whm}`, the left-hand argument is $(1 - \lambda)\mathbf{x} + \lambda\mathbf{y}$
     (unscaled $\mathbf{y}$). Setting $\mathbf{x} = \mathbf{y}$ with $p > 0$, $0 < m < 1$,
     $\omega(0) \ge 0$, and $\Phi(\mathbf{x}) > 0$ gives
     $\Phi(\mathbf{x}) \le (1 - \lambda + m\lambda)^{1/p} \Phi(\mathbf{x}) < \Phi(\mathbf{x})$, a
     contradiction. Thus no strictly positive function satisfies `\eqref{whm}` for $p > 0$,
     $0 < m < 1$, and $\omega(0) \ge 0$ on a nonempty domain.
  2. When $p < 0$, the map $u \mapsto u^{1/p}$ on $(0, \infty)$ is strictly **decreasing**, so
     $\Phi((1 - \lambda)\mathbf{x} + \lambda\mathbf{y}) \le ((1 - \lambda)\Phi(\mathbf{x})^p + \lambda \Phi(\mathbf{y})^p)^{1/p}$
     is equivalent to $\Phi^p((1 - \lambda)\mathbf{x} + \lambda\mathbf{y}) \ge (1 - \lambda)\Phi(\mathbf{x})^p + \lambda \Phi(\mathbf{y})^p$,
     i.e., **concavity** (not convexity) of $\Phi^p$. Explicitly, for $p = -1$ on $(0, \infty)$,
     $\Phi(z) = z^{-1/2} > 0$ is $M_{-1}$-convex yet $\Phi^{-1}(z) = \sqrt{z}$ is not convex
     ($\sqrt{5} > (1 + 3)/2 = 2$).
  3. Differentiating the right-hand side of `\eqref{whm}` at $\lambda = 0^+$ when $\Phi(\mathbf{x}) > 0$
     yields
     $$d\Phi(\mathbf{x})(\mathbf{y} - \mathbf{x}) \le \frac{1}{p} \Phi(\mathbf{x})^{1-p}\bigl(m \Phi(\mathbf{y})^p - \Phi(\mathbf{x})^p\bigr) - m \omega(\Vert \mathbf{x} - \mathbf{y} \Vert).$$
     Multiplying by $p \Phi(\mathbf{x})^{p-1}$ gives:
     - for $p > 0$:
       $m \Phi(\mathbf{y})^p \ge \Phi(\mathbf{x})^p + p \Phi(\mathbf{x})^{p-1} d\Phi(\mathbf{x})(\mathbf{y} - \mathbf{x}) + p m \Phi(\mathbf{x})^{p-1} \omega(\Vert \mathbf{x} - \mathbf{y} \Vert)$;
     - for $p < 0$: the reversed inequality
       $m \Phi(\mathbf{y})^p \le \Phi(\mathbf{x})^p + p \Phi(\mathbf{x})^{p-1} d\Phi(\mathbf{x})(\mathbf{y} - \mathbf{x}) + p m \Phi(\mathbf{x})^{p-1} \omega(\Vert \mathbf{x} - \mathbf{y} \Vert)$.
     Strict positivity $\Phi(\mathbf{x}) > 0$ (and $\Phi(\mathbf{y}) > 0$ for $p < 0$) is genuinely
     required whenever $p < 1$ because $p - 1 < 0$ makes $\Phi(\mathbf{x})^{p-1}$ singular at
     $\Phi(\mathbf{x}) = 0$, whereas for $p \ge 1$ and $m \ge 0$ the amended inequality extends to
     all of $\Phi : C \to [0, \infty)$ including zeros $\Phi(\mathbf{x}) = 0$.
     The literal formula in Lemma `\ref{lem4}` omits $m$ on $\Phi(\mathbf{y})^p$, omits
     $p \Phi(\mathbf{x})^{p-1}$ on $m \omega(\Vert \mathbf{x} - \mathbf{y} \Vert)$ (failing at
     $p = 2, m = 1, \Phi(z) = z, \omega(r) = 2r^2$ on $(0, 1/4)$ at $x = 1/8, y = 3/16$), and has
     the opposite direction when $p < 0$ (failing even for $m = 1, \omega = 0$ with $p = -1$ and
     $\Phi(z) = z^{-1/2}$ on $(0, \infty)$ at $x = 1, y = 4$).
  4. In the concave case (consistent with `UniformConcaveOn` at $p = 1, m = 1$), the defining
     inequality carries $+ m\lambda(1 - \lambda)\omega(\Vert \mathbf{x} - \mathbf{y}\Vert)$ on the
     lower bound, so the gradient inequality carries the negated modulus term
     $- p m \Phi(\mathbf{x})^{p-1} \omega(\Vert \mathbf{x} - \mathbf{y} \Vert)$ (rather than
     $+ m \omega$; keeping $+ m \omega$ in the reversed inequality fails at $p = 1, m = 1$,
     $\omega(r) = -r^2$, $\Phi(z) = z^2 + 1$ on $(0, \infty)$ at $x = 1, y = 2$, where $3 < 5$).
- **Lean formalization (`Papers/arxiv_2207_08058/FurtherResults.lean`)**:
  - `not_exists_pos_omegaMMpStarConvexOn_of_lt_one`: proves vacuity of strictly positive solutions
    to `\eqref{whm}` for $p > 0, 0 < m < 1, \omega(0) \ge 0$.
  - `mpConvexOn_iff_convexOn_rpow_of_pos`, `mpConcaveOn_iff_concaveOn_rpow_of_pos`,
    `mpConvexOn_iff_concaveOn_rpow_of_neg`, `mpConcaveOn_iff_convexOn_rpow_of_neg`,
    `exists_mpConvexOn_not_convexOn_rpow_of_neg`: exact power characterizations for both $p > 0$
    and $p < 0$, plus compiling $p = -1$ counterexample.
  - `omegaMMpStarConcaveOn_one_one_iff`, `OmegaMMpStarConvexOn.gateauxDeriv_le_of_pos`,
    `OmegaMMpStarConvexOn.gateauxDeriv_le_of_one_le`, `OmegaMMpStarConvexOn.gateauxDeriv_ge_of_neg`,
    `OmegaMMpStarConcaveOn.gateauxDeriv_ge_of_pos`, `OmegaMMpStarConcaveOn.gateauxDeriv_le_of_neg`:
    amended Lemma `\ref{lem4}` across $p > 0$, $p \ge 1$ on $[0, \infty)$, and $p < 0$ (convex
    and concave).
  - `not_lem4_literal_pos`, `not_lem4_literal_neg`, `not_lem4_concave_plus_omega`: compiling
    counterexamples to the literal statement of Lemma `\ref{lem4}` for $p > 0$, $p < 0$, and the
    concave modulus sign.

## Source & Attribution

- **Title**: *The Hardy-Littlewood-Polya inequality of majorization in the context of w-m-star-convex functions*
- **Author(s)**: Geanina Maria Lachescu, Ionel Roventa
- **Copyright**: Copyright © 2022 Geanina Maria Lachescu, Ionel Roventa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.08058 (`arXiv:2207.08058v1`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

This directory (`namespace Papers.arxiv_2207_08058`, exported via `Papers/arxiv_2207_08058.lean`)
formalizes every definition, lemma, proposition, theorem, remark, example, exercise, and open
problem of `arXiv:2207.08058v1` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

1. **Reusable prerequisite (`PaperLib/Analysis/Normed/BanachLattice/ConeMonotonicity.lean`)**:
   - Vector-valued Amann monotonicity criterion on ordered normed spaces with closed positive cone
     (`ConvexOn.isPositiveLinearMap_gateauxDeriv_iff_monotoneOn`,
     `MonotoneOn.isPositiveLinearMap_gateauxDeriv`) and its intrinsic-interior variant
     (`ConvexOn.gateauxDeriv_nonneg_intrinsicInterior_iff_monotoneOn`), with sharpness witnesses.
2. **Section 2 — $\omega$-$m$-star-convexity and the Gâteaux gradient inequality
   (`Papers/arxiv_2207_08058/StarConvexity.lean`)**:
   - $m$-star-closed sets (`MStarClosed`), vector-valued $\omega$-$m$-star-convex/concave maps
     (`OmegaMStarConvexOn`, `OmegaMStarConcaveOn`, `MStarConvexOn`, `UniformMStarConvexOn`), and
     equivalence at $m = 1$ with `UniformConvexOn` and `ConvexOn`.
   - Cone, sum, pointwise supremum, direct-sum, and pointwise limit closure properties, together
     with the sharpness witnesses `not_omegaMStarConvexOn_half_sq` (showing $\frac{1}{2} x^2$ fails
     $r^2$-$1$-star-convexity on $\mathbb{R}$ when $\alpha + \beta = 1/2 < 1$) and
     `not_omegaMStarConvexOn_prod_add_neg_sq` (showing $\omega \ge 0$ is required for direct-sum
     closure).
   - Mocanu's non-convex quartic $f(x) = x^4 - 5x^3 + 9x^2 - 5x$ (`mStarConvexOn_mocanuPoly`,
     $m = 16/17$) and the exact perspective characterization `mStarConvexOn_realPerspective_iff` on
     `TauCeti.realPerspective` (plus disproof `not_mStarConvexOn_realPerspective_mocanuPoly`).
   - First-order Gâteaux gradient inequality (`OmegaMStarConvexOn.gateauxDeriv_le_sub`) on ordered
     normed spaces and critical-point bound (`OmegaMStarConvexOn.critical_le_mul`).
3. **Sections 2–3 — Ordered Banach space examples and discrete probability majorization
   (`Papers/arxiv_2207_08058/Majorization.lean`)**:
   - Specializations of Amann's criterion (`lemAmann_orderedBanach`, `rem2_amann_intrinsicInterior`)
     and complete analysis of $\gamma(x) = -2x^3 + 5x^2 + 6x$ (`mStarConvexOn_gammaPoly`) and its
     perspective $\Upsilon(x, y)$ (`upsilonFun`, `convexOn_upsilonFun_sublevel`, plus counterexamples
     `not_mStarClosed_upsilonDomain`, `not_mStarConvexOn_upsilonFun`,
     `not_isotone_gateauxDeriv_upsilonFun`).
   - Discrete Borel probability measures $\sum_k \lambda_k \delta_{\mathbf{x}_k}$
     (`discreteProbMeasure`, `isProbabilityMeasure_discreteProbMeasure`,
     `integral_discreteProbMeasure`) and the four majorization preorders `WeakMLeftMaj`,
     `MLeftMaj`, `WeakMRightMaj`, `MRightMaj`, with endpoint chain (`MLeftMaj.endpoint_bounds`),
     non-antitone $N = 3$ witness (`exists_mLeftMaj_not_antitone_right`), and $(N + 1)$-point
     augmentations (`WeakMLeftMaj.exists_augment`, `WeakMRightMaj.exists_augment`, plus
     generating-cone support-bounding variants `WeakMLeftMaj.exists_augment_le_all`,
     `WeakMRightMaj.exists_augment_ge_all`).
4. **Section 4 — Hardy–Littlewood–Pólya majorization theorem
   (`Papers/arxiv_2207_08058/HLPMajorization.lean`)**:
   - Operator cone monotonicity (`IsOperatorMonotoneOn`), Abel summation by parts (`abel_sum_clm`),
     repaired main Theorem 1 (`hlp_mLeftMaj`, `hlp_weakMLeftMaj`) with the required factor $m$ on
     the modulus sum, Bochner-integral corollaries (`hlp_mLeftMaj_integral`,
     `hlp_weakMLeftMaj_integral`), continuous-convex classical scalar specializations on arbitrary
     convex `C : Set ℝ` including `[a, b]` (`hlp_classical_real`, `hlp_weak_classical_real`),
     counterexample `not_hlp_mLeftMaj_without_m_factor`, and a joint non-vacuity witness on
     `Fin 2 → ℝ` (`hlp_mLeftMaj_nonvacuous_witness`).
   - Remark 3 necessity of operator isotonicity of $d\Phi$
     (`hlp_mLeftMaj_implies_isOperatorMonotoneOn_gateauxDeriv`, `exists_convex_not_hlp_mLeftMaj`)
     and the right-increasing `mR↑` / `wmR↑` exercise (`hlp_mRightMaj_convex_rev`,
     `hlp_weakMRightMaj_convex_rev`, `not_hlp_mRightMaj_cons1`, `not_hlp_mRightMaj_lt_one`).
5. **Section 5 — Perturbations, approximate star-convexity, and $M_p$-star-convexity
   (`Papers/arxiv_2207_08058/FurtherResults.lean`)**:
   - Bounded-perturbation HLP inequalities (`hlp_mLeftMaj_bounded_perturb`,
     `hlp_weakMLeftMaj_bounded_perturb`), $\delta$-$\omega$-$m$-star-convexity
     (`ApproxOmegaMStarConvexOn`, `OmegaMStarConvexOn.add_bounded_approx`), the open Hyers–Ulam
     stability problem predicate `HyersUlamOmegaMStarConvexProblem` on `EuclideanSpace ℝ (Fin N)`
     (defined as a `Prop`, never assumed as an axiom), and locally approximately $m$-star-convex
     functions (`LocallyApproxMStarConvexOn`).
   - Weighted power means (`weightedMpMean`, `weightedMpMeanTop`, `weightedMpMeanBot`),
     `OmegaMMpStarConvexOn` / `OmegaMMpStarConcaveOn` (with `omegaMMpStarConcaveOn_one_one_iff`),
     $M_p$-convexity characterizations for $p > 0$, $p < 0$ (concave $\Phi^p$, plus counterexample
     `exists_mpConvexOn_not_convexOn_rpow_of_neg`), $p = 0$ ($\log$-convex), and $p = \pm\infty$
     (`QuasiconvexOn` / `QuasiconcaveOn`), vacuity diagnosis for $p > 0, 0 < m < 1$
     (`not_exists_pos_omegaMMpStarConvexOn_of_lt_one`), amended Lemma 4
     (`OmegaMMpStarConvexOn.gateauxDeriv_le_of_pos`,
     `OmegaMMpStarConvexOn.gateauxDeriv_le_of_one_le`,
     `OmegaMMpStarConvexOn.gateauxDeriv_ge_of_neg`, and dual concave variants) with counterexamples
     `not_lem4_literal_pos`, `not_lem4_literal_neg`, and `not_lem4_concave_plus_omega`, and the
     $p = 0$ log-convex/log-concave gradient inequalities (`mpConvexOn_zero_gateauxDeriv_le`,
     `mpConcaveOn_zero_le_gateauxDeriv`).

See `## Formalization Notes` for detailed formalization notes on statement discrepancies and their
compiling counterexamples.
