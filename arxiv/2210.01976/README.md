# An Extended Version of the Cayley–Hamilton–Ziebur Theorem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Flank D. M. Bezerra** and **Lucas A. Santos**, *"An extended version of the Cayley-Hamilton-Ziebur Theorem"*, `arXiv:2210.01976v2` (`arXiv math.CA`, submitted October 2022, revised June 2023).

## Formalization Notes

The notes below record localized statement and calculation discrepancies observed while formalizing Flank D. M. Bezerra and Lucas A. Santos, *"An extended version of the Cayley-Hamilton-Ziebur Theorem"* (`arXiv:2210.01976v2`). Every item below is accompanied in `namespace Papers.arxiv_2210_01976` by a compiling counterexample satisfying the standing assumptions of the paper together with the corresponding amended theorem.

---

### 1. Higher-Order Regularity of $F$ for $n \ge 3$ (Theorem 2.2, Eq. (2.1); Corollary 2.6, Eq. (2.7))

- **Compiled source statement**: Theorem 2.2 and Corollary 2.6 assume that $F$ is continuously differentiable ($C^1$), whereas Section 1 describes $F$ as "sufficiently smooth" and the proof of Theorem 2.2 differentiates $t \mapsto F(t, X(t))$ up to order $n - 1$ and $X(t)$ up to order $n$.
- **Note**: For $1 \le n \le 2$, $C^1$ regularity of $F$ suffices (`extended_cayley_hamilton_ziebur_of_le_two`). The dimension guard $1 \le n$ reflects that $p_{n-1, A}$ in Definition 2.1 ($0 \le j \le n$) and Eq. (2.1) requires $n - 1 \ge 0$. For $n \ge 3$, $C^1$ regularity of $F$ does not guarantee classical existence of the $(n - 1)$-th derivative of $t \mapsto F(t, X(t))$ or the $n$-th derivative of $X$: for $n = 3$, $A = 0$, $\tau = -1$, $X_0 = [\tfrac{1}{3}, 0, 0]^\top$, and $F(t, X) = [t\lvert t\rvert, 0, 0]^\top \in C^1(\mathbb{R} \times \mathbb{C}^3; \mathbb{C}^3)$, the unique global trajectory $X(t) = [\tfrac{1}{3} t^2 \lvert t\rvert, 0, 0]^\top \in C^1(\mathbb{R}; \mathbb{C}^3)$ satisfies neither differentiability of $X''$ nor differentiability of $t \mapsto \frac{\mathrm{d}}{\mathrm{d}t} F(t, X(t))$ at $t = 0 > \tau$.
- **Counterexample & amended statements**:
  - Counterexample: `Papers.arxiv_2210_01976.exists_contDiff_one_not_differentiableAt_fin_three` (`Papers/arxiv_2210_01976/ExtendedZiebur.lean`).
  - Amended theorems: `Papers.arxiv_2210_01976.extended_cayley_hamilton_ziebur` (`1 ≤ n` and `ContDiff ℝ (n - 1 : ℕ) F`, `Papers/arxiv_2210_01976/ExtendedZiebur.lean`), `Papers.arxiv_2210_01976.corol2_vector_fin_three` and `Papers.arxiv_2210_01976.corol2_scalar_first_component` (`ContDiff ℝ 2 f`, `Papers/arxiv_2210_01976/LowOrderCorollaries.lean`).

---

### 2. Coefficient $p_{1, A}(A)$ and Initial Value $x''(\tau)$ in Corollary 2.6 (Eq. (2.7))

- **Compiled source statement**: For $n = 3$ and $F(t, X) = [0, 0, f(t, x_1)]^\top$ (Eq. (2.6)), Corollary 2.6 writes $p_{1, A}(A) = A + \tfrac{1}{2}[\mathrm{tr}(A)^2 - \mathrm{tr}(A^2)] I$ in the vector third-order equation and in its proof, and writes in Eq. (2.7)
  $$x''(\tau) = (\alpha_{11}^2 + \alpha_{12}\alpha_{21} + \alpha_{13}\alpha_{31}) x_{01} + (\alpha_{11}\alpha_{22} + \alpha_{12}\alpha_{22} + \alpha_{13}\alpha_{32}) x_{02} + (\alpha_{11}\alpha_{13} + \alpha_{12}\alpha_{23} + \alpha_{13}\alpha_{33}) x_{03} + \alpha_{13} f(0, x_{01}).$$
- **Note**:
  1. By Definition 2.1, for $n = 3$, $p_{1, A}(\lambda) = \lambda + a_2 = \lambda - \mathrm{tr}(A)$, so $p_{1, A}(A) = A - \mathrm{tr}(A) I$ rather than $A + a_1 I = A + \tfrac{1}{2}[\mathrm{tr}(A)^2 - \mathrm{tr}(A^2)] I$. (Because these two matrices share the same off-diagonal $(1, 3)$-entry $\alpha_{13}$, the first-component scalar differential equation in Eq. (2.7) is unaffected, whereas the third coordinate of the vector display in Corollary 2.6 fails when $a_2 \ne a_1$.)
  2. In $(A^2 X_0)_1 + \alpha_{13} f(\tau, x_{01})$, the $(1, 2)$-entry of $A^2$ has leading term $\alpha_{11}\alpha_{12}$ rather than $\alpha_{11}\alpha_{22}$, and the forcing term is evaluated at the initial time $\tau$ ($f(\tau, x_{01})$) rather than $0$ ($f(0, x_{01})$).
- **Counterexamples & amended statements**:
  - Counterexamples: `Papers.arxiv_2210_01976.corol2_printed_p1_vector_counterexample`, `Papers.arxiv_2210_01976.corol2_printed_init_x02_coeff_counterexample`, and `Papers.arxiv_2210_01976.corol2_printed_init_tau_zero_counterexample` (`Papers/arxiv_2210_01976/LowOrderCorollaries.lean`).
  - Amended theorems: `Papers.arxiv_2210_01976.corol2_vector_fin_three`, `Papers.arxiv_2210_01976.corol2_scalar_first_component`, and `Papers.arxiv_2210_01976.corol2_real_vector_and_scalar` (`Papers/arxiv_2210_01976/LowOrderCorollaries.lean`).

*(Note: in Remark 2.7, the source prose also writes $G(t, X(t)) = F(t, X(t)) - B(t)$ with the state factor $X(t)$ omitted after $B(t)$; `Papers.arxiv_2210_01976.singular_nonautonomous_perturbation_iff` and `Papers.arxiv_2210_01976.extended_cayley_hamilton_ziebur_singular_nonautonomous` in `Papers/arxiv_2210_01976/ExtendedZiebur.lean` formalize the dimensionally consistent perturbation $F(t, X(t)) - B(t) X(t)$.)*

---

### 3. Trace Sign and Determinant Exponent in the Fractional Harmonic Oscillator (Example 3.1, Eq. (3.6))

- **Compiled source statement**: Applying Corollary 2.5 to Eq. (3.5), $X_\alpha'(t) = \Lambda_{(\omega)}^\alpha X_\alpha(t) + F(t, X_\alpha(t))$ ($\omega > 0$, $\alpha \in (0, 1)$), Eq. (3.6) writes
  $$x_\alpha''(t) + 2\omega^\alpha \cos\!\left(\frac{\alpha\pi}{2}\right) x_\alpha'(t) + \omega^{\alpha + 1} x_\alpha(t) = \omega^{\alpha - 1} \sin\!\left(\frac{\alpha\pi}{2}\right) f(t, x_\alpha(t)).$$
- **Note**: From the explicit formula for $\Lambda_{(\omega)}^\alpha$ in Example 3.1 (via Eq. (3.2)), $\mathrm{tr}(\Lambda_{(\omega)}^\alpha) = +2\omega^\alpha \cos(\tfrac{\alpha\pi}{2})$ and $\det(\Lambda_{(\omega)}^\alpha) = \omega^{2\alpha}$. Substituting into $x_\alpha'' - \mathrm{tr}(\Lambda_{(\omega)}^\alpha) x_\alpha' + \det(\Lambda_{(\omega)}^\alpha) x_\alpha = (\Lambda_{(\omega)}^\alpha)_{12} f(t, x_\alpha)$ gives $-2\omega^\alpha \cos(\tfrac{\alpha\pi}{2}) x_\alpha'(t)$ and $+\omega^{2\alpha} x_\alpha(t)$.
- **Counterexamples & amended statement**:
  - Counterexamples: `Papers.arxiv_2210_01976.harmonicFrac_printed_ode_counterexample` ($\omega = 4, \alpha = \tfrac{1}{2}, f = 0$) and `Papers.arxiv_2210_01976.harmonicFrac_printed_ode_unit_freq_counterexample` ($\omega = 1, \alpha = \tfrac{1}{2}, f = 0$) in `Papers/arxiv_2210_01976/OdeApplications.lean`.
  - Amended theorem: `Papers.arxiv_2210_01976.harmonicFrac_scalar_ode_and_unique` (`Papers/arxiv_2210_01976/OdeApplications.lean`).

---

### 4. Determinant Sign, Off-Diagonal $\beta$-Exponents, and Scalar Equation in the Third-Order Fractional Example (Example 3.2, Eq. (3.10))

- **Compiled source statements**:
  1. The unnumbered determinant display in Example 3.2 states that the $3 \times 3$ signed circulant matrix of coefficients $k_{\alpha, j} = \tfrac{1}{3}(2\cos\tfrac{2\pi(\alpha + j)}{3} + 1)$ has determinant $+1$.
  2. The displayed matrix for $\Lambda_{(\beta)}^\alpha$ in Example 3.2 uses off-diagonal exponents $\beta^{(\alpha - 2)/3}, \beta^{(\alpha + 1)/3}, \beta^{(\alpha + 4)/3}, \beta^{(\alpha + 1)/3}$.
  3. Eq. (3.10) writes the scalar fractional differential equation as
     $$x_\alpha'''(t) - \left[2\cos\!\left(\frac{2\pi\alpha}{3}\right) + 1\right]\beta^{\alpha/3} x_\alpha''(t) - \left[2\cos\!\left(\frac{2\pi\alpha}{3}\right) + 1\right]\beta^{2\alpha/3} x_\alpha'(t) + \beta^\alpha x_\alpha(t) = f(t, x_1(t)).$$
- **Note**:
  1. Conjugating the unsigned circulant matrix of $(k_{\alpha, 0}, k_{\alpha, 2}, k_{\alpha, 1})$ (whose determinant is $+1$) by $\mathrm{diag}(1, -1, 1)$ and negating multiplies the determinant by $(-1)^3 = -1$, so that determinant equals $-1$ for every $\alpha \in \mathbb{R}$.
  2. Similarity conjugation of $\Lambda_{(1)}$ by $\mathrm{diag}(1, \beta^{1/3}, \beta^{2/3})$ scales the $(i, j)$-entry ($i, j \in \{0, 1, 2\}$) by $\beta^{(\alpha + i - j)/3}$, giving off-diagonal exponents $(\alpha - 1)/3, (\alpha - 2)/3, (\alpha + 1)/3, (\alpha + 2)/3$; at $\beta = 8$ and $\alpha = \tfrac{1}{3}$, the cube of the printed display does not equal $\Lambda_{(8)}$.
  3. For the real cube-root branch $B_\beta(\alpha)$ (`thirdOrderFracMatrix β α`, which coincides with the printed matrix at $\beta = 1$), $\mathrm{tr}(B_\beta(\alpha)) = -(2\cos\tfrac{2\pi\alpha}{3} + 1)\beta^{\alpha/3}$ and $\tfrac{1}{2}(\mathrm{tr}^2 - \mathrm{tr}(\cdot^2)) = +(2\cos\tfrac{2\pi\alpha}{3} + 1)\beta^{2\alpha/3}$, so both $x_\alpha''$ and $x_\alpha'$ carry $+$ signs on the left-hand side; moreover, since $(B_\beta(\alpha))_{13} = -k_{\alpha, 1}\beta^{(\alpha - 2)/3}$ and $(B_\beta(\alpha))_{12}(B_\beta(\alpha))_{23} - (B_\beta(\alpha))_{22}(B_\beta(\alpha))_{13} = k_{\alpha, 2}\beta^{(2\alpha - 2)/3}$, Corollary 2.6 retains the derivative forcing term $k_{\alpha, 1}\beta^{(\alpha - 2)/3} \frac{\mathrm{d}}{\mathrm{d}t}[f(t, x_\alpha(t))]$ and scales $f(t, x_\alpha(t))$ by $k_{\alpha, 2}\beta^{(2\alpha - 2)/3}$ for $\alpha \in (0, 1)$.
- **Counterexamples & amended statements**:
  - Counterexamples: `Papers.arxiv_2210_01976.det_signedCirculantKCoeff_ne_one` and `Papers.arxiv_2210_01976.printedThirdOrderFracMatrix_cube_ne` (`Papers/arxiv_2210_01976/FractionalPowers.lean`), together with `Papers.arxiv_2210_01976.thirdOrderFrac_printed_ode_unforced_counterexample` and `Papers.arxiv_2210_01976.thirdOrderFrac_printed_ode_forced_counterexample` (`Papers/arxiv_2210_01976/OdeApplications.lean`).
  - Amended theorems: `Papers.arxiv_2210_01976.det_signedCirculantKCoeff_eq_neg_one`, `Papers.arxiv_2210_01976.thirdOrderFracMatrix_one_third_cubed` (`Papers/arxiv_2210_01976/FractionalPowers.lean`), and `Papers.arxiv_2210_01976.thirdOrderFrac_scalar_ode_and_unique` (`Papers/arxiv_2210_01976/OdeApplications.lean`).

---

### 5. Additional Note: Brine Tank Cascade Third-Order Equation (Commented Out in `arXiv:2210.01976v2`)

- **Manuscript status**: The three-tank brine cascade example is commented out in the pinned `arXiv:2210.01976v2` LaTeX source (`main.tex`, lines 510–551) and does not appear in the compiled PDF. For completeness, `Papers/arxiv_2210_01976/OdeApplications.lean` retains the formalization of this linear cascade system together with a note on the signs in the commented-out display.
- **Note**: For the lower-triangular cascade matrix $C$ with diagonal entries $-\frac{r_0}{v_1}, -\frac{r_0}{v_2}, -\frac{r_0}{v_3}$ ($r_0 > 0$, $0 < v_1 \le v_2 \le v_3$), the commented-out display wrote
  $$X'''(t) - r_0\!\left(\frac{1}{v_1} + \frac{1}{v_2} + \frac{1}{v_3}\right) X''(t) + \frac{r_0^2}{2}\!\left[\left(\frac{1}{v_1} + \frac{1}{v_2} + \frac{1}{v_3}\right)^2 - \left(\frac{1}{v_1^2} + \frac{1}{v_2^2} + \frac{1}{v_3^2}\right)\right] X'(t) - \frac{r_0^3}{v_1 v_2 v_3} X(t) = 0.$$
  Because $\mathrm{tr}(C) = -r_0(\tfrac{1}{v_1} + \tfrac{1}{v_2} + \tfrac{1}{v_3}) < 0$ and $\det(C) = -\frac{r_0^3}{v_1 v_2 v_3} < 0$, substituting into $X''' - \mathrm{tr}(C) X'' + \tfrac{1}{2}[\mathrm{tr}(C)^2 - \mathrm{tr}(C^2)] X' - \det(C) X = 0$ yields $+$ signs on both the $X''(t)$ and $X(t)$ terms.
- **Counterexample & amended statements**:
  - Counterexample: `Papers.arxiv_2210_01976.brineCascade_printed_ode_counterexample` (`Papers/arxiv_2210_01976/OdeApplications.lean`).
  - Amended theorems: `Papers.arxiv_2210_01976.brineCascade_third_order_vector` and `Papers.arxiv_2210_01976.brineCascade_third_order_component` (`Papers/arxiv_2210_01976/OdeApplications.lean`).

## Source & Attribution

- **Title**: *An extended version of the Cayley-Hamilton-Ziebur Theorem*
- **Author(s)**: Flank D. M. Bezerra, Lucas A. Santos
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.01976 (`arXiv:2210.01976v2`); arXiv math.CA (submitted October 2022, revised June 2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, corollaries, remarks, and worked differential-equation examples of `arXiv:2210.01976v2` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external axioms. All paper-specific declarations reside inside `namespace Papers.arxiv_2210_01976` across the modules in `Papers/arxiv_2210_01976/`.

Throughout the paper, $\partial_t^{(m)} F(t, X(t))$ denotes the $m$-th total time derivative $\frac{\mathrm{d}^m}{\mathrm{d}t^m}[F(t, X(t))]$ of the composite forcing trajectory (as made explicit in the inductive differentiation of Section 2 and the Faà di Bruno discussion of Remark 2.4). Several localized algebraic and regularity discrepancies in `arXiv:2210.01976v2` (most notably $C^{n-1}$ versus $C^1$ regularity when $n \ge 3$, the $p_{1, A}(A)$ and $x''(\tau)$ formulas in Corollary 2.6, and sign/exponent slips in the worked examples of Section 3) are documented in `## Formalization Notes` together with compiling counterexamples and sharp amended statements.

## Section-to-Module Mapping

| Paper Section (`arXiv:2210.01976v2`) | Lean 4 Module | Formalized Content |
|:--- |:--- |:--- |
| Section 1 (Eq. (1.1), Theorem 1.1, Eq. (1.2), and $n = 2, 3$ specializations) | `Papers/arxiv_2210_01976/ExtendedZiebur.lean` | Linear and semilinear Cauchy problems on `Fin n → ℂ`, column-matrix equivalence `colVecEquiv`, local-Lipschitz Grönwall uniqueness on $[\tau, \infty)$, matrix-exponential homogeneous solutions, classical Cayley–Hamilton–Ziebur vector and component theorems, unrestricted polynomial-exponential modal atom decomposition (`cayley_hamilton_ziebur_modal_atoms_general`) and separable specialization (`cayley_hamilton_ziebur_modal_atoms`), and $2 \times 2$ and $3 \times 3$ trace-determinant specializations. |
| Section 2, Definition 2.1, Theorem 2.2 (Eqs. (2.1)–(2.4)), Remarks 2.7 & 2.8 | `Papers/arxiv_2210_01976/ExtendedZiebur.lean` | Truncated Horner polynomials `hornerCharpoly` ($p_{j, A}(\lambda)$) and their identification at $A$ with Faddeev–Le Verrier matrices, $C^m \to C^{m+1}$ semilinear ODE bootstrap, higher-order variation-of-constants derivative expansion, the extended Cayley–Hamilton–Ziebur theorem under $1 \le n$ and $C^{n-1}$ regularity (plus exact $C^1$ sufficiency for $1 \le n \le 2$ and a $3 \times 3$ $C^1$ sharpness counterexample), singularly non-autonomous perturbation reduction, and Vieta eigenvalue symmetric-function formulas. |
| Section 2, Remarks 2.3 & 2.4 | `Papers/arxiv_2210_01976/CombinatorialIdentities.lean` | Newton–Girard lower-Hessenberg trace matrices `newtonGirardMatrix`, universal determinant identity over arbitrary commutative rings, exterior-power trace expansion of `Matrix.charpoly`, and Bell-tuple and ordered-partition Faà di Bruno formulas over $\mathbb{R}$, $\mathbb{C}$, and $\mathbb{C}^n$. |
| Section 2, Corollaries 2.5 (Eq. (2.5)) & 2.6 (Eqs. (2.6)–(2.7)) | `Papers/arxiv_2210_01976/LowOrderCorollaries.lean` | Complex and real $2 \times 2$ and $3 \times 3$ structured-forcing vector and first-component scalar Cauchy reductions, companion and Liénard-variable Grönwall uniqueness on $[\tau, \infty)$, and compiling counterexamples to the printed $p_{1, A}(A)$ and $x''(\tau)$ expressions in Corollary 2.6. |
| Section 3 (principal logarithm $A^\alpha = e^{\alpha \log A}$ for general nonsingular matrices) | `Papers/arxiv_2210_01976/PrincipalLog.lean` | General principal matrix logarithm `principalMatrixLog` and fractional powers `matrixRpow` for arbitrary nonsingular matrices $A \in M_k(\mathbb{C})$ ($\det A \ne 0$), spectral strip $-\pi < \mathrm{Im}\, z \le \pi$, $\exp(\log A) = A$, and agreement with `posDefLog` and `skewSymmTwoLog`. |
| Section 3 (Eq. (3.1), Eq. (3.2), and Example 3.2 coefficient identities) | `Papers/arxiv_2210_01976/FractionalPowers.lean` | Positive-definite principal matrix logarithm `posDefLog` and fractional power `posDefRpow`, Bochner integrability and Balakrishnan integral formula on $(0, \infty)$ for $\alpha \in (0, 1)$, explicit $2 \times 2$ fractional power formula for $b c < 0$, harmonic-oscillator fractional matrix $\Lambda_{(\omega)}^\alpha$, trigonometric circulant weights $k_{\alpha, j}$ and identities, signed-circulant determinant (`= -1`), and similarity-consistent third-order branch matrix `thirdOrderFracMatrix`. |
| Section 3, Examples 3.1 & 3.2 (Eqs. (3.3)–(3.10)), plus commented-out brine tank cascade | `Papers/arxiv_2210_01976/OdeApplications.lean` | Forced spring-mass system equivalence, unforced mechanical energy conservation, fractional harmonic-oscillator scalar ODE and uniqueness, third-order semilinear fractional scalar ODE and uniqueness, three-tank brine cascade third-order ODE and Lyapunov asymptotic salt washout $\lim_{t \to \infty} X(t) = 0$ (commented out in `main.tex`), counterexamples for printed signs/exponents, and non-degenerate nonlinear joint benchmarks. |
