# Jensen-Type Inequalities for Convex and $m$-Convex Functions via Fractional Calculus

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2202.03145v2` (`arXiv:2202.03145`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and routine regularity clarifications identified while formalizing Yamilet Quintana, José M. Rodríguez, and José M. Sigarreta Almira, *Jensen-type inequalities for convex and $m$-convex functions via fractional calculus*, `arXiv:2202.03145v2` (`arXiv:2202.03145`, submitted 21 January 2022). None of these affect any of the paper's main discrete, integral, or fractional Jensen and Jensen–Mercer theorems (Theorems 7, 8, 9, 11, 13, 14, and 15, Corollary 16, and Propositions 17, 18, and 19), all of which hold unconditionally as stated.

---

### 1. Typographical Factor $t$ vs. $s$ in Specialization `(B)` (`main.tex`, Section 3, line 331)

- **Compiled source location (`arXiv:2202.03145v2`)**: Section 3, Specialization `(B)`, `main.tex` lines 327–335.
- **Note**: Definition 4 (`main.tex` line 282) defines the generalized fractional kernel by
  $$T(t, s, \alpha) = \frac{G(\lvert g(t) - g(s)\rvert, \alpha)}{g'(s)}.$$
  For the Hadamard choice $g(s) = \log s$ ($g'(s) = 1 / s$ for $s > 0$) and $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$, Definition 4 yields
  $$T(t, s, \alpha) = \Gamma(\alpha)\, s\, \Big\lvert \log \frac{t}{s}\Big\rvert^{1 - \alpha},$$
  so that $\int_a^t \frac{f(s)}{T(t, s, \alpha)}\,\mathrm{d}s = \frac{1}{\Gamma(\alpha)} \int_a^t \big(\log \frac{t}{s}\big)^{\alpha - 1} \frac{f(s)}{s}\,\mathrm{d}s = H_{a^+}^\alpha f(t)$ matches Definition 2 (`main.tex` lines 165 and 169). In `main.tex` line 331, the displayed kernel instead prints the outer variable $t$ in place of the integration variable $s$:
  $$T_{\mathrm{printed}}(t, s, \alpha) = \Gamma(\alpha)\, t\, \Big\lvert \log \frac{t}{s}\Big\rvert^{1 - \alpha}.$$
- **Lean counterexample**: In `Papers/arxiv_2202_03145/FractionalOperators.lean`, `hadamardPrintedKernel_ne_genKernel` and `genFractionalIntegralLeft_hadamardPrintedKernel_ne_hadamardIntegralLeft` verify on $[a, b] = [1, e^2]$ at $t = e \in (1, e^2)$, $\alpha = 1$, and $f \equiv 1$ (satisfying all standing positivity and regularity assumptions of Definitions 2 and 4) that the printed $t$-factor kernel gives $\int_1^e \frac{1}{e}\,\mathrm{d}s = \frac{e - 1}{e}$, whereas $H_{1^+}^1 1(e) = \int_1^e \frac{1}{s}\,\mathrm{d}s = 1 \neq \frac{e - 1}{e}$.
- **Formalization**: `genKernel_log`, `genFractionalIntegralLeft_log_eq_hadamardIntegralLeft`, `genFractionalIntegralRight_log_eq_hadamardIntegralRight`, `genFractionalDerivLeft_log_eq_hadamardDerivLeft`, and `genFractionalDerivRight_log_eq_hadamardDerivRight` prove that `genKernel Real.log (fun x α ↦ Real.Gamma α * x ^ (1 - α)) t s α = Real.Gamma α * s * |Real.log (t / s)| ^ (1 - α)` and that the resulting generalized integral and derivative operators coincide with the Hadamard fractional integrals and derivatives.

---

### 2. Ordering Condition $x_1 \le m x_k$ in Lemma 10 (`main.tex`, Section 4, lines 550–588)

- **Compiled source location (`arXiv:2202.03145v2`)**: Section 4, Lemma 10 (Equation (14)), `main.tex` lines 550–588.
- **Note**: For an interval $I \subseteq \mathbb{R}$ with $0 \in I$, an $m$-convex function $\varphi : I \to \mathbb{R}$ with $m \in (0, 1]$, and sorted points $x_1 \le x_2 \le \dots \le x_n$ in $I$, Lemma 10 claims that
  $$\varphi(x_1 + m x_n - m x_k) \le \varphi(x_1) + m \varphi(x_n) - \varphi(m x_k), \qquad 1 \le k \le n.$$
  In `main.tex` lines 564–572, the proof sets $y_k = x_1 + m x_n - m x_k$ and concludes from $x_1 \le y_k$ and $m x_k \le m x_n$ that $x_1 \le y_k, m x_k \le m x_n$, so that $m x_k = \lambda x_1 + m (1 - \lambda) x_n$ for some $\lambda \in [0, 1]$. When $m \in (0, 1)$ and $0 < m x_k < x_1 \le x_k \le x_n$, however, $m x_k$ lies strictly below $x_1$ (and $y_k$ lies strictly above $m x_n$), so $\lambda \notin [0, 1]$ and the unscaled inequality (14) can fail even for a continuous $m$-convex function on a compact interval containing $0$.
- **Lean counterexamples**: In `Papers/arxiv_2202_03145/MConvexDiscrete.lean`:
  1. `lemma1_counterexample_of_gt` constructs the continuous $(1/2)$-convex piecewise-linear function
     $$\varphi(z) = \begin{cases} -z & \text{if } z \le 2, \\ \tfrac{23}{2} z - 25 & \text{if } 2 < z \le \tfrac{9}{4}, \\ \tfrac{3}{2} z - \tfrac{5}{2} & \text{if } z > \tfrac{9}{4} \end{cases}$$
     on $I = [0, 3]$ ($0 \in I$, $m = 1/2$). For $x_1 = 2 \le 3 = x_2$ in $[0, 3]$ and $k = 1$, $x_1 + m x_2 - m x_1 = \frac{5}{2}$ gives $\varphi(\frac{5}{2}) = \frac{5}{4} > 0 = \varphi(2) + \frac{1}{2}\varphi(3) - \varphi(1)$.
  2. `lemma1_counterexample_of_le_mul_last` constructs an analogous continuous $(1/2)$-convex function on $I = [0, 3]$ showing that even when $x_1 \le m x_2$ holds ($x_1 = 1 \le \frac{3}{2} = \frac{1}{2} x_2$ with $x_2 = 3$), Equation (14) still fails at $k = 1$ because $m x_1 = \frac{1}{2} < 1 = x_1$.
- **Adjusted formulation and unconditional downstream theorems**:
  1. `mConvexOn_add_mul_sub_le_of_le_mul` proves that adding the sharp condition $x_1 \le m x_k$ (which holds for all $k$ whenever $x_1 \le 0$, recorded in `mConvexOn_add_mul_sub_le_of_nonpos`, or whenever $m = 1$) validates the midpoint argument and yields Equation (14).
  2. `mConvexOn_mul_add_sq_mul_sub_le` proves that the $m$-scaled three-point inequality
     $$\varphi(m x_1 + m^2 x_n - m^2 x_k) \le m \varphi(x_1) + m^2 \varphi(x_n) - m \varphi(m x_k)$$
     holds **unconditionally** for all $x_1 \le x_k \le x_n$ in $I$ without assuming $x_1 \le m x_k$.
  3. By direct two-anchor $m$-convex interpolation between $m x_1 \in I$ and $x_n \in I$, Theorem 11 (`mConvexOn_jensen_mercer_sorted_fin`) and all subsequent results (Theorems 13, 14, and 15, Corollary 16, and Propositions 17, 18, and 19) hold **unconditionally** with their exact hypotheses from the preprint.

---

### 3. Routine Analytic Regularity and Totalization Guards (`main.tex`, Sections 2–4)

- **Bochner integrability on open and arbitrary intervals (`main.tex` lines 461–464, 518–526)**: Because Mathlib's Bochner integral assigns `0` to non-integrable functions rather than $+\infty$, `jensen_integral_Ioo_ae`, `jensen_integral_Ioo`, and Theorem 8 (`MConvexOn.map_mul_integral_le_ae`, `MConvexOn.map_mul_integral_le`, `continuousOn_mConvexOn_map_mul_integral_le_ae`, `continuousOn_mConvexOn_map_mul_integral_le`) make `Integrable (φ ∘ f) μ` explicit on arbitrary/open intervals $I$. On compact intervals $[a, b]$, both `Integrable f μ` and `Integrable (φ ∘ f) μ` are automatically proved (`mConvexOn_map_mul_integral_le_Icc_ae`, `mConvexOn_map_mul_integral_le_Icc`, and all subsequent Theorems 14–15 and Propositions 17–19).
- **Endpoint continuity and fixed-order kernel regularity (Definition 4, `main.tex` lines 274–295; Propositions 18–19, `main.tex` lines 1041–1074)**: `IsGenFractionalKernel` and `IsGenFractionalKernelOrder` (`Papers/arxiv_2202_03145/FractionalOperators.lean`) include `ContinuousOn g (Icc a b)` so the one-dimensional Jacobian change-of-variables identity $\mathbb{T}(\alpha) = \int_c^d \frac{\mathrm{d}s}{T(d, s, \alpha)} = \int_0^{g(d) - g(c)} \frac{\mathrm{d}x}{G(x, \alpha)}$ (`genKernelNorm_eq_integral_one_div_G`) holds on $[c, d]$ without endpoint jumps; `IsGenFractionalKernelOrder` captures fixed-order regularity for $\alpha \in (0, 1]$ on $G(x, \alpha) = \Gamma(\alpha) x^{1 - \alpha}$, while `integrableOn_and_genKernelNorm_rlPower` and the Riemann–Liouville and Hadamard specializations hold for all $\alpha > 0$.
- **Lower-bound positivity for real-valued Hadamard kernels (Definition 2, `main.tex` lines 161–195; Propositions 18–19, `main.tex` lines 1041–1074)**: Real-valued Hadamard kernel reductions require `0 ≤ a` (or `0 < t` on right-endpoint integrals), `convexOn_jensen_mercer_hadamardIntegralLeft` / `mConvexOn_jensen_mercer_hadamardIntegralLeft` assume `0 < c`, and `isGenFractionalKernel_log_rpow` / `isGenFractionalKernelOrder_log` assume `1 ≤ a` so that $\log > 0$ on $(a, b]$.

## Source & Attribution

- **Title**: *Jensen-type inequalities for convex and $m$-convex functions via fractional calculus*
- **Author(s)**: Yamilet Quintana, José M. Rodríguez, José M. Sigarreta Almira
- **Copyright**: Copyright © 2022 Yamilet Quintana, José M. Rodríguez, José M. Sigarreta Almira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.03145 (`arXiv:2202.03145v2`, `arXiv:2202.03145`); arXiv math.CA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, lemma, proposition, theorem, and corollary in the compiled preprint (`arXiv:2202.03145v2`) is formalized under standard Lean axioms inside `namespace Papers.arxiv_2202_03145`, with zero custom axioms or external pillar assumptions:

- **Fractional calculus operators (Sections 2 and 3)**: complex- and real-order Riemann–Liouville fractional integrals and derivatives, Hadamard fractional integrals and derivatives, monotone-scale $g$-fractional integrals, and Bosch–Carmenate–Rodríguez–Sigarreta generalized Riemann–Liouville-type kernel operators $J_{T, a^+}^\alpha$ and $J_{T, b^-}^\alpha$ with $T(t, s, \alpha) = G(\lvert g(t) - g(s)\rvert, \alpha) / g'(s)$, $L_T^1[a, b]$ spaces, generalized fractional derivatives $D_{T, a^+}^\alpha$ and $D_{T, b^-}^\alpha$, specializations `(A)`, `(B)`, and `(C)`, and the one-dimensional Jacobian identity $\mathbb{T}(\alpha) = \int_c^d \frac{\mathrm{d}s}{T(d, s, \alpha)} = \int_0^{g(d) - g(c)} \frac{\mathrm{d}x}{G(x, \alpha)}$ inducing the normalized probability measure on $(c, d)$.
- **Discrete Jensen and Jensen–Mercer inequalities for $m$-convex functions (Section 4)**: Toader $m$-convexity on real intervals, discrete $m$-convex Jensen's inequality, Mercer's discrete inequality for convex functions, sharp analysis of the three-point $m$-convex midpoint inequality (see `## Formalization Notes`), and unconditional discrete Jensen–Mercer inequalities for sorted tuples in $I$ and arbitrary tuples in $[a, b]$.
- **Probability-measure and fractional Jensen–Mercer inequalities (Section 4)**: continuous $m$-convex integral Jensen–Mercer inequality on $[a, b]$ ($a \le 0 \le b$), unconditional convex integral Jensen–Mercer inequality on $[a, b]$ ($a \le b$) without endpoint continuity assumptions, two-sided Jensen–Mercer sandwich bounds, and fractional Jensen–Mercer inequalities for generalized Riemann–Liouville, classical Riemann–Liouville, and Hadamard fractional integrals.

Routine analytic regularity and totalization conventions (explicit Bochner integrability `Integrable (φ ∘ f) μ` on open/general intervals, `ContinuousOn g (Icc a b)` for the 1D Jacobian identity, and lower-bound positivity `0 ≤ a` / `0 < c` / `1 ≤ a` for real-valued Hadamard kernels) and the two compiled-source discrepancies (the $t$-vs.-$s$ typographical factor in Specialization `(B)` and the $x_1 \le m x_k$ ordering hypothesis in the intermediate Lemma 10) are documented with Lean counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Layout

| File | Preprint Coverage | Key Declarations (`namespace Papers.arxiv_2202_03145`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2202_03145/FractionalOperators.lean` | Sections 2–3; Section 4 kernel normalization | `rlIntegralLeft`, `rlIntegralRight`, `rlDerivLeft`, `rlDerivRight`, `hadamardIntegralLeft`, `hadamardIntegralRight`, `hadamardDerivLeft`, `hadamardDerivRight`, `kmsIntegralLeft`, `kmsIntegralRight`, `genKernel`, `genFractionalIntegralLeft`, `genFractionalIntegralRight`, `MemGenFractionalL1`, `IsGenFractionalKernel`, `genFractionalDerivLeft`, `genFractionalDerivRight`, `genKernelNorm`, `genKernelNorm_eq_integral_one_div_G`, `genKernelProbMeasure` |
| `Papers/arxiv_2202_03145/MConvexDiscrete.lean` | Section 4 (discrete theory) | `MConvexOn`, `mConvexOn_one_iff_convexOn`, `mConvexOn_iff_symm`, `MConvexOn.map_mul_sum_le`, `mConvexOn_jensen_fin`, `mercer_jensen_fin`, `lemma1_counterexample_of_gt`, `lemma1_counterexample_of_le_mul_last`, `mConvexOn_add_mul_sub_le_of_le_mul`, `mConvexOn_mul_add_sq_mul_sub_le`, `mConvexOn_jensen_mercer_sorted_fin`, `mConvexOn_jensen_mercer_Icc_fin`, `convexOn_jensen_mercer_Icc_fin` |
| `Papers/arxiv_2202_03145/JensenIntegral.lean` | Section 4 (integral & fractional theory) | `jensen_integral_Ioo`, `MConvexOn.map_mul_integral_le`, `continuousOn_mConvexOn_map_mul_integral_le`, `mConvexOn_jensen_mercer_integral_Icc`, `mConvexOn_one_jensen_mercer_integral_Icc`, `convexOn_jensen_mercer_integral_Icc`, `convexOn_jensen_and_mercer_integral_Icc`, `convexOn_jensen_mercer_genKernel`, `convexOn_jensen_mercer_isGenFractionalKernelOrder`, `mConvexOn_jensen_mercer_genKernel`, `mConvexOn_jensen_mercer_isGenFractionalKernelOrder` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2202_03145.FractionalOperators Papers.arxiv_2202_03145.MConvexDiscrete Papers.arxiv_2202_03145.JensenIntegral
lake exe axioms --module Papers.arxiv_2202_03145.JensenIntegral
```
