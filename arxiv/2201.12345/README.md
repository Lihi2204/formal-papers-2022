# Semi-Discrete Ball Integro-Differential Scheme (`arxiv-2201.12345`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the numerical analysis and operator theory in Jemal Rogava, Mikheil
Tsiklauri, and Zurab Vashakidze, *On stability and convergence of a three-layer semi-discrete scheme
for an abstract analogue of the Ball integro-differential equation* (`arXiv:2201.12345v3`).

All declarations across every module in `Papers/arxiv_2201_12345/` and the two supporting reusable
library leaves in `PaperLib/` are proved with zero `sorry`s under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Statement discrepancies found during formalization
(Notes 1–5) are formally counterexemplified on genuine infinite-dimensional or scalar witnesses
under standard Lean axioms and repaired in sharp form across Sections 2–7; see
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On stability and convergence of a three-layer semi-discrete scheme for an abstract analogue of the Ball integro-differential equation*
- **Author(s)**: Jemal Rogava, Mikheil Tsiklauri, Zurab Vashakidze
- **Copyright**: Copyright © 2023 Jemal Rogava, Mikheil Tsiklauri, Zurab Vashakidze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12345 (`arXiv:2201.12345v3`); DOI: https://doi.org/10.1016/j.jmaa.2022.126664; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Given coercive self-adjoint (generally unbounded) linear operators $A, B$ on a real Hilbert space
$H$ with $D(B) \subseteq D(A)$ and $\lVert A u\rVert^2 \le b_0^2 \langle u, B u\rangle$, a linear
operator $C$ with $\lVert C u\rVert \le a_0 \lVert A u\rVert$ on $D(A) \subseteq D(C)$, a bounded
linear operator $N \in \mathcal{B}(H)$, a globally Lipschitz map $M : H \to H$, positive constants
$a_1, a_2, \bar{t} > 0$, and nonnegative smooth scalar nonlinearities $\psi_1, \psi_2, \psi_3$ with
monotone $\psi_2$, the paper analyzes a three-layer symmetric semi-discrete scheme on uniform grid
steps $\tau = \bar{t} / n$ ($n > 1$), where nonlinear arguments are evaluated via integral means
$\widetilde{\psi}_j$.

The formalization covers every section of the paper:

1. **Unbounded Fractional Powers and Bivariate Chebyshev Theory** (reusable `PaperLib/` leaves):
   * `PaperLib/Analysis/UnboundedOperator/PosRpow.lean`: Bounded positive inverse
     `LinearPMap.posInv`, real-exponent fractional powers `LinearPMap.posRpow s` ($s \in \mathbb{R}$)
     via continuous functional calculus (`TauCeti.Analysis.InnerProductSpace`), energy identities,
     Kato core property, form-to-operator domination, Closed-Graph reverse bounds, and the
     infinite-dimensional model operator `LinearPMap.natSqShiftDiag` on $\ell^2(\mathbb{N},
     \mathbb{R})$.
   * `PaperLib/Analysis/OrthogonalPolynomials/BivariateChebyshev.lean`: Noncommutative-ring
     bivariate Chebyshev polynomials `Polynomial.Chebyshev.bivariateU`, exact Green's operator
     formulas for three-term recurrences, classical Chebyshev scaling, sharp parabolic and diamond
     estimates (Section 3, `(CH1)`–`(CH17)`), and the Note 1 counterexample refuting `(CH3.1)`
     for $y < 0$.
2. **Problem Formulation & Difference Calculus (`Defs.lean`, `IntegralMean.lean`)**:
   * `integralMean`, Taylor remainder bounds on $[0, \bar{t}]$, finite-difference operators
     (`forwardDiff`, `centralDiff`, `symAvg`, `secondDiff`, `taylorStepOne`), continuous Cauchy
     problem `IsBallCauchySolution`, discrete scheme `IsBallDiscreteSolution`, Remarks 1.1 and
     2.1–2.2 (`remark2.2`–`remark2.3`), Bochner differentiability along self-adjoint operators, and
     `natLinShiftDiag` realizing $D(A) = D(B^{1/2})$ in $\ell^2(\mathbb{N}, \mathbb{R})$.
3. **Uniform Boundedness & Step-Size Damping Guard (`UniformBounds.lean`)**:
   * Discrete Lyapunov energy `discreteLyapunov`, discrete energy identity (`E2.1`), quadratic
     Bihari/Grönwall bound `ball_discrete_gronwall_bound`, repaired Theorem 2.1
     `ball_discrete_uniform_bound` under $0 < 1 - \tau \lVert N\rVert$, Remarks 2.1–2.3
     (`remark2.2`–`remark2.4`), and Note 3a counterexample
     `exists_unbounded_ballDiscreteSolution_of_step_damping_violated`.
4. **High-Order Linear Scheme Estimates (`LinearScheme.lean`)**:
   * Linear scheme `IsLinearThreeLayerSolution` (`uklin`), functional-calculus Chebyshev
     representation (`rek`, `uk+1`, `uk.1`), sharp repaired Lemma 4.1 estimates
     `linear_scheme_apriori_posRpow` and `linear_scheme_apriori_forwardDiff`, nonnegative-damping
     specializations (`_of_nonneg`), Remark 4.3 (`remark4.4`, `u2.1`), Note 2 counterexamples
     (`linear_scheme_literal_posRpow_counterexample`, `linear_scheme_literal_forwardDiff_counterexample`),
     and asymptotic sharpness on `natSqShiftDiag` (`linear_scheme_*_constant_sharp_on_natSqShiftDiag`).
5. **Perturbation Stability (`Stability.lean`)**:
   * Lemma 5.1 (`lemma5.2`) central-difference bound `exists_abs_centralDiff_comp_posRpow_half_le`,
     exact linearized perturbation equation `isLinearThreeLayerSolution_sub` (incorporating Note 5
     corrections), repaired Theorem 5.1 `ball_discrete_perturbation_bound` for $\tau \le \tau_0$,
     and Note 3b counterexample `not_perturbation_bound_without_small_step`.
6. **Truncation Error, Lacunary Counterexample, and $O(\tau^2)$ Convergence (`TruncationError.lean`,
   `TruncationCounterexample.lean`, `Convergence.lean`)**:
   * Seven-term consistency identity `isBallDiscreteSolution_grid_of_cauchy` (Note 5 corrections),
     $O(\tau^2)$ truncation residual `exists_norm_truncationResidual_le` and convergence
     `ball_discrete_convergence_order_two` under locally Lipschitz $\psi_2''$ (with $C^3$
     specializations and joint $\ell^2(\mathbb{N}, \mathbb{R})$ instantiation
     `natSqShiftDiag_ball_convergence_order_two`), plus Note 4 disproofs
     (`not_truncation_residual_order_two_of_contDiffOn_two`,
     `not_convergence_order_two_of_contDiffOn_two`) on `lacunaryPsi2` and `lacunaryBeamTrajectory`.
7. **Midpoint Picard Iteration, Convergence, and Solvability (`MidpointOperators.lean`,
   `PicardIteration.lean`, `IterativeMethod.lean`, `DiscreteSolvability.lean`)**:
   * Midpoint operator resolvers (`abInvHalf`, `baInvHalf`, `picardStepOp`, `picardStepInv`,
     `picardP`, `picardCInv`) implementing Remarks 7.1–7.3, Picard sequence well-posedness and
     Step 1 uniform $B^{1/2}$-bounds (`picard_iter_step_one_bound`), Step 2 contraction and repaired
     Theorem 7.1 (`theorem7.4`) geometric convergence (`picard_iter_step_two_contraction`,
     `picard_iter_geometric_convergence`), single-step Banach fixed-point solvability/uniqueness in
     $D(B)$ (`exists_unique_step_solution_of_small_step`), global multi-step existence
     (`exists_isBallDiscreteSolution_of_small_step`), and Note 3c divergence counterexample
     `exists_divergent_picardIter_of_large_step`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `PaperLib/Analysis/UnboundedOperator/PosRpow.lean` | Coercive `posInv`, real-exponent `posRpow`, Kato core, domination, `natSqShiftDiag` |
| `PaperLib/Analysis/OrthogonalPolynomials/BivariateChebyshev.lean` | Bivariate Chebyshev `bivariateU`, recurrence formulas, Section 3 bounds, Note 1 disproof |
| `Papers/arxiv_2201_12345/IntegralMean.lean` | Parametric integral means, Taylor remainder lemmas, `lacunaryPsi2` |
| `Papers/arxiv_2201_12345/Defs.lean` | Difference operators, Cauchy/discrete predicates, Bochner regularity, `natLinShiftDiag` |
| `Papers/arxiv_2201_12345/UniformBounds.lean` | Discrete Lyapunov energy, Theorem 2.1 repair, Remarks 2.1–2.3, Note 3a disproof |
| `Papers/arxiv_2201_12345/LinearScheme.lean` | Section 4 Chebyshev operator bounds, Note 2 disproofs, Remark 4.2 sharpness |
| `Papers/arxiv_2201_12345/Stability.lean` | Lemma 5.1, perturbation equation, Theorem 5.1 repair, Note 3b disproof |
| `Papers/arxiv_2201_12345/TruncationError.lean` | Consistency equation `(eq14)` with `r_{0,\tau}..r_{6,\tau}`, $O(\tau^2)$ residual bound |
| `Papers/arxiv_2201_12345/TruncationCounterexample.lean` | Note 4 disproofs of `eq_R` and `Th` under mere $\psi_2 \in C^2([0, \infty))$ |
| `Papers/arxiv_2201_12345/Convergence.lean` | Theorem 6.1 sharp $O(\tau^2)$ convergence and $\ell^2(\mathbb{N}, \mathbb{R})$ instantiation |
| `Papers/arxiv_2201_12345/MidpointOperators.lean` | Midpoint resolvers (`picardStepOp`, `picardStepInv`, `picardP`, `abInvHalf`, `baInvHalf`) |
| `Papers/arxiv_2201_12345/PicardIteration.lean` | Midpoint equivalence, `picardIterSeq`, Step 1 uniform bounds |
| `Papers/arxiv_2201_12345/IterativeMethod.lean` | Step 2 contraction and Theorem 7.1 geometric convergence |
| `Papers/arxiv_2201_12345/DiscreteSolvability.lean` | Single-step uniqueness, global multi-step existence, Note 3c disproof |
| [Formalization Notes](#formalization-notes) | Formal documentation of Notes 1–5, counterexamples, and sharp repairs |

## Verification

Every leaf module builds cleanly with `--Werror` (`lake build`), passes `lake exe runLinter --no-build`, passes scoped `lake exe module-system`, and depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization target: Jemal Rogava, Mikheil Tsiklauri, and Zurab Vashakidze,
*On stability and convergence of a three-layer semi-discrete scheme for an abstract analogue of the
Ball integro-differential equation*, `arXiv:2201.12345v3`
(`Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex`),
DOI: `10.1016/j.jmaa.2022.126664` (`CC BY 4.0`).

All five discrepancies below occur in the compiled LaTeX source of `arXiv:2201.12345v3`. Every
affected claim has been both counterexemplified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on genuine infinite-dimensional or scalar witnesses satisfying all
stated hypotheses, and formally proved in sharp repaired form across `Papers/arxiv_2201_12345/` and
its supporting `PaperLib/` modules.

---

### Note 1: Bivariate Chebyshev bound `(CH3.1)` on the diamond `Δ`

* **Source location:** Section 3 (`sec:section3`), inequality `(CH3.1)` at
  `Rogava_Tsiklauri_Vashakidze_-_Article_Ball_Eq._2022-Updt.tex:335`, applied in Section 4 (`u17`,
  lines 490–495).
* **Discrepancy:** Inequality `(CH3.1)` states $\lvert U_k(x, y)(1 - y)\rvert \le 1$ for all
  $(x, y) \in \Delta = \{(x, y) : \lvert y\rvert < 1 \text{ and } \lvert x\rvert < y + 1\}$.
  This fails whenever $y < 0$ and $k$ is even: the sharp closed identity $(1 - y) U_k(1 + y, y) =
  1 - y^{k + 1}$ shows that $\lvert U_k(x, y)(1 - y)\rvert$ can reach $1 - y > 1$ near $x = 1 + y$
  and already equals $1 - y$ at $k = 0$ (since $U_0(x, y) = 1$).
* **Formal counterexample:** `Polynomial.Chebyshev.bivariateU_zero_mul_one_sub_neg_half` and
  `Polynomial.Chebyshev.abs_bivariateU_zero_mul_one_sub_neg_half_gt_one` in
  `PaperLib/Analysis/OrthogonalPolynomials/BivariateChebyshev.lean` prove at
  $(k, x, y) = (0, 0, -1/2) \in \Delta$ that
  $\lvert U_0(0, -1/2)(1 - (-1/2))\rvert = 3/2 > 1$.
* **Sharp repair:**
  * `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_one_sub_pow` proves the sharp bound
    $\lvert U_k(x, y)(1 - y)\rvert \le 1 - y^{k+1}$ for $y \le 1$, $\lvert x\rvert \le 1 + y$.
  * `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_two` and
    `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_lt_two` give uniform bounds $\le 2$ (for
    $\lvert y\rvert \le 1$) and $< 2$ (for $\lvert y\rvert < 1$).
  * `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_sub_lower` bounds by $1 - y_{\min}$ for
    $y_{\min} \le y \le 1$ ($y_{\min} \le 0$).
  * `Polynomial.Chebyshev.abs_bivariateU_mul_one_sub_le_one` recovers the literal bound $\le 1$ under
    the nonnegativity hypothesis $0 \le y \le 1$.

---

### Note 2: Constants in Lemma 4.1 (`u1`, `u2`) and Remark 4.2 (`remark4.3`) for unbounded coercive `B`

* **Source location:** Section 4 (`sec:section4`), Lemma 4.1 (`lemma4.1`, inequalities `(u1)` and
  `(u2)` at lines 412–418) and Remark 4.2 (`remark4.3`, lines 423–426).
* **Discrepancy:** Lemma 4.1 asserts that whenever $B$ is self-adjoint and positively defined and
  $1 - \tau a > 0$ ($a = a_2 / a_1$), solutions of the linear three-layer scheme `(uklin)` satisfy
  `(u1)` with forcing constant $\tau / a_1$ and initial-difference constants $1 / a_1$ and
  $(\tau/2)(1 + \tau a)$, and satisfy `(u2)` with leading constant $a$. The proof invokes `(CH3.1)`
  across $\sigma(S) \subset [-1, 1]$ (`u15.1`–`u17`, lines 486–496). However, for any unbounded
  coercive self-adjoint operator $B$, the damping operator
  $S = (I + \frac{\tau}{2} a_1 B + \frac{\tau^2}{2} a_2 B)^{-1}(I - \frac{\tau}{2} a_1 B +
  \frac{\tau^2}{2} a_2 B)$ has spectrum accumulating at $-\frac{1 - \tau a}{1 + \tau a} < 0$
  as the spectral parameter $\lambda \to +\infty$, so $\lVert I - S\rVert = 2 / (1 + \tau a) > 1$
  whenever $1 - \tau a > 0$. Consequently, both literal leading constants fail already at $k = 1$
  even in the high-damping regime $1 - \tau a > 0$.
* **Formal counterexamples:** On $H = \ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) with
  unbounded coercive self-adjoint $B = \mathrm{diag}((m + 1)^2)$ (`natSqShiftDiag`),
  $a_1 = 2$, $a_2 = 1$, $\tau = 1$ ($1 - \tau a = 1/2 > 0$), $n = 2$, $k = 1$
  (`Papers/arxiv_2201_12345/LinearScheme.lean`):
  * `Papers.arxiv_2201_12345.linear_scheme_literal_posRpow_counterexample` constructs $u, f$ with
    $u_0 = u_1 = 0$ and $\lVert f_1\rVert = 1$ such that
    $\lVert B^1 u_2\rVert = 18/29 > 1/2 = (\tau / a_1)\lVert f_1\rVert$.
  * `Papers.arxiv_2201_12345.linear_scheme_literal_forwardDiff_counterexample` constructs $u$ with
    $\lVert u_0\rVert = 1$, $\Delta u_0 / \tau = 0$, and $f = 0$ such that
    $\lVert \Delta u_1 / \tau\rVert = 18/29 > 1/2 = (a_2 / a_1)\lVert u_0\rVert$.
* **Sharp repair and optimality:**
  * `Papers.arxiv_2201_12345.linear_scheme_apriori_posRpow` and
    `Papers.arxiv_2201_12345.linear_scheme_apriori_posRpow_forwardDiff` (together with
    `linear_scheme_apriori_forwardDiff`, `linear_scheme_apriori_posRpow_le`,
    `linear_scheme_apriori_forwardDiff_le`, `linear_scheme_apriori_posRpow_half`) prove the sharp
    universal bounds using $\lVert U_j(L, S)(I - S)\rVert \le 2 / (1 + \tau a) < 2$, replacing the
    coefficients in `(u1)` by $2 / (a_1(1 + \tau a))$, $\tau$, and $2\tau / (a_1(1 + \tau a))$, and
    the leading coefficient in `(u2)` by $2a / (1 + \tau a)$.
  * `Papers.arxiv_2201_12345.linear_scheme_posRpow_constant_sharp_on_natSqShiftDiag` and
    `Papers.arxiv_2201_12345.linear_scheme_forwardDiff_constant_sharp_on_natSqShiftDiag` prove
    that these sharp constants are asymptotically attained on `natSqShiftDiag` as eigenmode index
    $m \to \infty$ (verifying the sharp form of Remark 4.2, source label `remark4.3`).
  * `Papers.arxiv_2201_12345.linear_scheme_apriori_posRpow_of_nonneg`,
    `Papers.arxiv_2201_12345.linear_scheme_apriori_posRpow_forwardDiff_of_nonneg`, and
    `Papers.arxiv_2201_12345.linear_scheme_apriori_forwardDiff_of_nonneg` recover the literal
    constants under the additional nonnegative-damping hypothesis $0 \le S$.

---

### Note 3: Omitted step-size smallness hypotheses in Theorems 2.1, 5.1, and 7.1

The three main discrete well-posedness, stability, and solver theorems omit from their displayed
theorem statements the step-size smallness hypotheses that are explicitly assumed inside their
proofs:

### 3a. Theorem 2.1 (`theorem2.1`, lines 198–202 vs. line 277)

* **Discrepancy:** Theorem 2.1 claims uniform boundedness of $(u_k - u_{k-1})/\tau$ and
  $B^{1/2} u_k$ without imposing a step-size restriction on $\tau$, whereas the proof at line 277
  explicitly assumes $1 - \tau \lVert N\rVert > 0$ to absorb $2 c_0 \tau \delta_{k+1}$ from
  the left-hand side of `(E2.6)`.
* **Formal counterexample:** `Papers.arxiv_2201_12345.exists_unbounded_ballDiscreteSolution_of_step_damping_violated`
  (`Papers/arxiv_2201_12345/UniformBounds.lean`) constructs on $H = \ell^2(\mathbb{N}, \mathbb{R})$
  with $A = \mathrm{natLinShiftDiag}$, $B = \mathrm{natSqShiftDiag}$, $C = A$, $N = -4 I$,
  $M = 0$, $\psi_1 = \psi_2 = \psi_3 = 0$, $a_1 = a_2 = 1$, $\bar{t} = 2$, $n = 2$ ($\tau = 1$,
  $1 - \tau\lVert N\rVert \le 0$) an unbounded family of discrete solutions with $u_0 = u_1 = 0$ and
  $f = 0$ exceeding any $K \in \mathbb{R}$ in both $\lVert \Delta u_1 / \tau\rVert$ and
  $\lVert B^{1/2} u_2\rVert$.
* **Sharp repair:** `Papers.arxiv_2201_12345.ball_discrete_uniform_bound` (and
  `ball_discrete_gronwall_bound`, `ball_discrete_uniform_bound_of_continuousOn`) establishes the
  uniform bounds under the explicit hypothesis $0 < 1 - \tau \lVert N\rVert$.

### 3b. Theorem 5.1 (`theorem5.1`, lines 557–563 vs. line 745)

* **Discrepancy:** Theorem 5.1 (`T2_2`) omits any smallness hypothesis on $\tau$, whereas its proof
  at lines 653 and 745 requires $1 - \tau \lVert N\rVert > 0$ (from Theorem 2.1),
  $1 - \tau (a_2/a_1) > 0$ (from Lemma 4.1), and $\tau \le q / c$ ($0 < q < 1$) to absorb the
  right-hand side $\varepsilon_{k+1}$ term in `(eq1_zk2)`.
* **Formal counterexample:** `Papers.arxiv_2201_12345.not_perturbation_bound_without_small_step`
  (`Papers/arxiv_2201_12345/Stability.lean`) constructs on $\ell^2(\mathbb{N}, \mathbb{R})$ with
  $A = \mathrm{natLinShiftDiag}$, $B = \mathrm{natSqShiftDiag}$, $C = \frac{1}{2} A$, $N = -4 I$,
  $M = 0$, $\psi_1 = \psi_2 = \psi_3 = 0$, $a_1 = a_2 = 1$, $\bar{t} = 2$, $n = 2$ ($\tau = 1$) two
  discrete solutions $u = 0$ and $\overline{u} = (0, 0, e_0)$ sharing identical initial data
  $u_0 = \overline{u}_0 = 0$, $u_1 = \overline{u}_1 = 0$, and forcing $f = \overline{f} = 0$, for
  which the right-hand side of `(T2_2)` vanishes for every $c \in \mathbb{R}$ while
  $\lVert B^{1/2} z_2\rVert + \lVert \Delta z_1 / \tau\rVert = 2 > 0$.
* **Sharp repair:** `Papers.arxiv_2201_12345.ball_discrete_perturbation_bound` establishes
  `(T2_2)` uniformly for all $\tau = \bar{t} / n \le \tau_0$ ($\tau_0 > 0$ independent of $n$,
  initial data, and forcing).

### 3c. Theorem 7.1 (`theorem7.4`, lines 1079–1082 vs. lines 960 and 1075)

* **Discrepancy:** Theorem 7.1 (`theorem7.4`) asserts geometric convergence of the Picard iteration
  `(i1.3)` assuming only the Section 1 hypotheses and $D(A) = D(B^{1/2})$, omitting from its
  displayed statement the step-size smallness requirements $\sqrt{\tau} M_3 \le q_0 < 1$ (line 960),
  $\sqrt{\tau} K_0 \le q < 1$ (line 1075), and $1 - \tau \lVert N\rVert > 0$ (from Theorem 2.1).
* **Formal counterexample:** `Papers.arxiv_2201_12345.exists_divergent_picardIter_of_large_step`
  (`Papers/arxiv_2201_12345/DiscreteSolvability.lean`) exhibits on $\ell^2(\mathbb{N}, \mathbb{R})$
  with $A = C = \mathrm{natLinShiftDiag}$, $B = \mathrm{natSqShiftDiag}$ (so $D(A) = D(B^{1/2})$),
  $N = 8 I$, $M = 0$, $\psi_1 = \psi_2 = \psi_3 = 0$, $a_1 = a_2 = 1$, $\bar{t} = 2$, $n = 2$
  ($\tau = 1$), $f = 6 e_0$, and discrete solution $u = (0, 0, e_0)$ a Picard iteration sequence
  satisfying $\lVert B^{1/2}(v_2 - v_2^{(m)})\rVert = 2^m / 2 \to +\infty$ as $m \to \infty$.
* **Sharp repair:** `Papers.arxiv_2201_12345.picard_iter_geometric_convergence` proves geometric
  convergence under $0 < 1 - \tau\lVert N\rVert$, $\sqrt{\tau} M_3 \le 1/2$, and
  $\sqrt{\tau} K_0 \le q < 1$; `Papers.arxiv_2201_12345.exists_unique_step_solution_of_small_step`
  and `Papers.arxiv_2201_12345.exists_isBallDiscreteSolution_of_small_step` additionally establish
  single-step Banach solvability/uniqueness in $D(B)$ and global multi-step existence for
  $\tau \le \tau_0$.

---

### Note 4: Regularity of `ψ₂` for second-order truncation error and convergence in Theorem 6.1

* **Source location:** Section 1 (`sec:section1`, line 150) and Section 6 (`sec:section6`,
  Theorem 6.1 `theorem6.1`, lines 782–798, `(Th)` line 795, `(eq_R)` line 831).
* **Discrepancy:** Section 1 requires only $\psi_1, \psi_2, \psi_3 \in C^2([0, \infty))$ with
  $\psi_2$ nonnegative and increasing. Theorem 6.1 imposes hypotheses `(a)`–`(c)` on
  $\varphi_0, \varphi_1, \varphi_2$ and $u$ ($u \in C^3$ with Lipschitz $u'''$, $u''(t) \in D(B)$
  with Lipschitz $B u''$) without strengthening the $C^2$ regularity of $\psi_2$. However,
  truncation term $r_{4,\tau}(t_k)$ compares the central difference
  $\delta\psi_2(\zeta_k) = (\psi_2(\zeta(t_{k+1})) - \psi_2(\zeta(t_{k-1}))) / (2\tau)$ against
  $\frac{d}{dt}\psi_2(\zeta(t_k)) = \psi_2'(\zeta(t_k)) \zeta'(t_k)$. When $\psi_2 \in C^2$ only
  (with continuous but non-Lipschitz $\psi_2''$), the second-order Taylor remainder of
  $\psi_2 \circ \zeta$ can oscillate at scale $O(\tau^{3/2})$ rather than $O(\tau^2)$, invalidating
  both the $O(\tau^2)$ truncation residual bound `(eq_R)` and the $O(\tau^2)$ convergence estimate
  `(Th)`.
* **Formal counterexamples:** Using the explicit $C^2([0, \infty))$, nonnegative, strictly increasing
  lacunary spline `lacunaryPsi2` (`Papers/arxiv_2201_12345/IntegralMean.lean`) and the smooth
  ground-mode solution `lacunaryBeamTrajectory` ($u(t) = \sqrt{1 + t}\,e_0$ with
  $\lVert A^{1/2} u(t)\rVert^2 = 1 + t$ on $[0, 1]$) on $H = \ell^2(\mathbb{N}, \mathbb{R})$ with
  $A = \mathrm{natLinShiftDiag}$, $B = \mathrm{natSqShiftDiag}$, $C = I$, $N = 0$, $M = 0$,
  $\psi_1 = \psi_3 = 0$, $a_1 = a_2 = 1$, $\bar{t} = 1$
  (`Papers/arxiv_2201_12345/TruncationCounterexample.lean`):
  * `Papers.arxiv_2201_12345.isBallCauchySolution_lacunaryBeam` verifies every Section 1 and
    Theorem 6.1 `(a)`–`(c)` hypothesis, and
    `Papers.arxiv_2201_12345.exists_isBallDiscreteSolution_lacunaryBeam` proves exact discrete
    solutions with Taylor starting step `(eq1_1)` exist for all $n > 1$.
  * `Papers.arxiv_2201_12345.not_truncation_residual_order_two_of_contDiffOn_two` disproves
    `(eq_R)` along $n = 400^M$ ($\lVert r_\tau(t_1)\rVert \ge \Omega(\tau^{3/2})$).
  * `Papers.arxiv_2201_12345.not_convergence_order_two_of_contDiffOn_two` disproves the headline
    $O(\tau^2)$ convergence estimate `(Th)` for every constant $c > 0$ along $n = 400^M$.
* **Sharp repair:**
  * `Papers.arxiv_2201_12345.exists_norm_truncationResidual_le` (`TruncationError.lean`) and
    `Papers.arxiv_2201_12345.ball_discrete_convergence_order_two` (`Convergence.lean`) prove the
    exact $O(\tau^2)$ truncation-residual and convergence estimates when $\psi_2''$ is locally
    Lipschitz on compact intervals $[0, R] \subset [0, \infty)$ (alongside the step-size threshold
    $\tau \le \tau_0$ from Note 3b).
  * `Papers.arxiv_2201_12345.exists_norm_truncationResidual_le_of_contDiffOn_three` and
    `Papers.arxiv_2201_12345.ball_discrete_convergence_order_two_of_contDiffOn_three` specialize
    this sharp repair to $\psi_2 \in C^3([0, \infty))$, instantiated on $\ell^2(\mathbb{N},
    \mathbb{R})$ in `Papers.arxiv_2201_12345.natSqShiftDiag_ball_convergence_order_two`.

---

### Note 5: Display equation discrepancies in Section 5 (`zk1`, `g_{3,k}`) and Section 6 (`rtau_B1`, `r_{5,τ}`)

* **Source locations:**
  1. Section 5, equation `(zk1)` (line 641) and definition of $g_{3,k}$ (line 648).
  2. Section 6, equation `(rtau_B1)` (line 812) and formula for $r_{5,\tau}(t_k)$ (line 820).
* **Discrepancies:**
  1. Equation `(zk1)` prints $a_1 B\frac{z_{k+1} + z_{k-1}}{2}$ instead of the centered damping
     difference $a_1 B\frac{z_{k+1} - z_{k-1}}{2\tau} = a_1 B(\delta z_k)$ obtained by subtracting
     `(eq1)` at $u$ and $\overline{u}$; similarly, line 648 writes
     $g_{3,k} = a_{3,k} A(u_{k+1} + u_{k-1}) - \overline{a}_{3,k} A(\overline{u}_{k+1} +
     \overline{u}_{k-1})$ with an extraneous operator $A$, whereas line 168 has no $A$ in the
     $a_{3,k}$ term and the paper's own estimate at line 703 drops $A$ (`u_{k+1} + u_{k-1}`).
  2. Equation `(rtau_B1)` prints $r_\tau(t_k) = \sum_{j=0}^5 r_{j,\tau}(t_k)$, omitting the seventh
     term $r_{6,\tau}(t_k) = N(\delta u(t_k) - u'(t_k))$ defined on line 816; and the first summand
     of $r_{5,\tau}(t_k)$ on line 820 prints $\widetilde{\psi}_3(\dots)\Delta^2 u(t_{k-1})$ without
     the factor $\frac{1}{2}$ from $\hat{u}(t_k) - u(t_k) = \frac{1}{2}\Delta^2 u(t_{k-1})$.
* **Formalization:** `perturbationForcing` and `isLinearThreeLayerSolution_sub` (`Stability.lean`)
  and `truncationTerm5`, `truncationResidual`, and `isBallDiscreteSolution_grid_of_cauchy`
  (`TruncationError.lean`) prove exact algebraic identities using the mathematically consistent
  formulas.

### Additional proof-internal typographical notes (for reference)

* Section 2 `(E2.1)`–`(E2.2)` (lines 206, 228): drops the scalar weight $a_2$ on
  $\frac{1}{2}(\beta_{k+1} - \beta_{k-1})$; `discreteLyapunov` (`UniformBounds.lean`) carries the
  exact $(a_2 / 2)(\beta_k + \beta_{k-1})$ weight.
* Section 4 proof (line 513 prints an extraneous `1` in $U_k(x, y) 1 - y U_{k-1}(x, y)$; line 532
  writes $U_{k-1}$ on the left-hand side and $U_k$ on the right-hand side); Section 6 `(Azk)` (line
  827 writes $r_\tau(t_k)$ inside $\sum_{i=1}^k$); and Section 7 proof (line 968 indexes
  $Z_{k+1}^{(m)}$ with $v_{k+1}^{(m+1)}$ rather than $v_{k+1}^{(m)}$, and line 1002 writes
  $P_{k,m}$ where `(i45.3)`–`(i45.9.7)` use $P_k$). None of these proof-internal misprints affect
  the formal proofs, which establish the exact identities.
