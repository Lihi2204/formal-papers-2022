# A Note on the Ramanujan Machine

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the continued-fraction framework, denominator-clearing reductions, all 50 displayed Section 3 closed-form identities, and the Section 4 five-parameter symbolic summation in **Éric Brier, David Naccache, and Ofer Yifrach-Stav**, *A Note on the Ramanujan Machine* (`arXiv:2211.01058v2`).

## Formalization Notes

The following five minor statement discrepancies were noted while formalizing the compiled LaTeX source (`main.tex`) of Éric Brier, David Naccache, and Ofer Yifrach-Stav, *A Note on the Ramanujan Machine* (`arXiv:2211.01058v2`, 2022-11-02). None affects the core algebraic continued-fraction mechanism or the validity of the printed Section 3 closed-form series values.

### 1. Normalization of the Initial Term `b₀` in Section 2 (`g(0) ≠ 1`)

- **Source location**: `arXiv:2211.01058v2`, Section 2 (`main.tex`, lines 180–191 and 233).
- **Note**: Section 2 specifies the initial condition $b_0 = f(1) g(1)$ alongside $p_{-1} = 1$, $p_0 = b_0$, and $p_n = \mathbf{F}_n g(n + 1)$ for all $n \ge -1$, and concludes $q_n / p_n = \sum_{i=0}^{n} \frac{1}{f(i+1) g(i) g(i+1)}$. At $n = -1$, however, $\mathbf{F}_{-1} g(0) = g(0)$ equals $p_{-1} = 1$ only when $g(0) = 1$. Whenever $g(0) \neq 1$, both $p_n = \mathbf{F}_n g(n + 1)$ for $n \ge 1$ and the unscaled telescoping identity fail under $b_0 = f(1) g(1)$. Normalizing $b_0 = \frac{f(1) g(1) + f(0) g(-1)}{g(0)}$ with $f(0) = 0$ (as done in Step 1 on line 257 and Section 3 on lines 314–320) yields $p_n = \mathbf{F}_n g(n + 1) / g(0)$ and introduces the $g(0)^2$ numerator factor.
- **Lean witness**: `errata_preamble_nums_counterexample` (`Papers/arxiv-2211.01058/Preamble.lean`) instantiates $f(z) = z^2$, $g(z) = z + 2$ over $\mathbb{Q}$ (nonzero at all positive integers), showing that `((ramanujanPreambleGCF f g).contsAux 0).a ≠ prefixProdInt f (-1) * g 0`, `(ramanujanPreambleGCF f g).nums 1 ≠ prefixProd f 1 * g 2`, and the ratio `dens 1 / nums 1` disagrees with the unscaled partial sum.
- **Amended statements**: `nums_ramanujanPreambleGCF` and `dens_div_nums_ramanujanPreambleGCF` under $g(0) = 1$, and `nums_ramanujanGCF` and `dens_div_nums_ramanujanGCF` under $f(0) = 0$ and $g(n) \neq 0$ (`Papers/arxiv-2211.01058/Preamble.lean`).

### 2. Example 2.1 Header Expression vs. Series Limit for `(v⁴, 2v + 1)`

- **Source location**: `arXiv:2211.01058v2`, Section 2, Example 2.1 (`main.tex`, line 241 vs. line 351).
- **Note**: Example 2.1's box title prints the Ramanujan Machine identity label $\zeta(4) + 4\zeta(3) - 8$ while solving $b_n = n^4 + (n+1)^4 + 2(n^2 + (n+1)^2)$ for $g(v) = 2v + 1$ and $f(v) = v^4$. (Footnote 2 notes that the paper reverses $a_n$ and $b_n$ relative to the Ramanujan Machine Project's convention, while using the same $a_n, b_n$ definitions as Section 2 and Section 3.) As printed in Section 3 (line 351), the resulting series limit for $\{v^4, 2v + 1\}$ is $8 - \frac{2\pi^2}{3} - \frac{\pi^4}{90} = -(\zeta(4) + 4\zeta(2) - 8) \approx 0.33794 > 0$, whereas $\zeta(4) + 4\zeta(3) - 8 < \frac{\pi^4}{90} + 5 - 8 < 0$ (numerically $\approx -2.10945$).
- **Lean witness**: `realZeta_three_le_five_fourths`, `realZeta_four_add_four_mul_realZeta_three_sub_eight_lt_zero`, and `realZeta_four_add_four_mul_realZeta_three_sub_eight_ne_v4_limit` (`Papers/arxiv-2211.01058/ZetaRationalExamples.lean`).
- **Amended statements**: `hasSum_v4_two_v_add_one`, `cf_v4_two_v_add_one`, and `tendsto_preambleGCF_v4_two_v_add_one` (`Papers/arxiv-2211.01058/ZetaRationalExamples.lean`).

### 3. Constant Term of `g(n₁)` in Step 5 vs. Step 7 of the Quartic Reduction

- **Source location**: `arXiv:2211.01058v2`, Section 2, Steps 5 and 7 (`main.tex`, lines 289–300).
- **Note**: Line 289 declares $g(n_1) = n_1 (\gamma_1 - \beta_1) + \beta_1$, whereas line 295 (Step 7) evaluates $g(n_1 - 1) = (n_1 - 1)(\gamma_1 - \beta_1) + \gamma_1 = (\gamma_1 - \beta_1) n_1 + \beta_1$. With the constant term $+\beta_1$ on line 289, $g(n_1 - 1)$ instead evaluates to $(\gamma_1 - \beta_1) n_1 + 2\beta_1 - \gamma_1$, so $Q' = f(n_1)^2 g(n_1) g(n_1 - 1)$ on line 300 does not hold whenever $\gamma_1 \neq \beta_1$. Using $g(n_1) = n_1 (\gamma_1 - \beta_1) + \gamma_1$ makes both Step 5's factored product (with $g(n_1)$ and $g(n_1 - 1)$ swapped) and Step 7's evaluation exact.
- **Lean witness**: `errata_step5_quartic_counterexample` (`Papers/arxiv-2211.01058/Preamble.lean`) refutes both lines 295 and 300 for `step5GLiteral` at $\alpha = 0, \beta = 1, \gamma = 3, n_1 = 2$ over $\mathbb{Q}$.
- **Amended statements**: `step5G`, `step5G_sub_one`, `step5G_factor_eq`, and `quarticNum_div_eq_step5G` (`Papers/arxiv-2211.01058/Preamble.lean`).

### 4. Nonzero `f(0)` Shift in Three Exponential Entries of Section 3

- **Source location**: `arXiv:2211.01058v2`, Section 3 (`main.tex`, lines 314, 330, 336–345, and displayed lines 385, 397, 399).
- **Note**: Line 314 explicitly states that the implementation assumes $f(0) = 0$ to enforce the initial conditions while evaluating `b_0` via line 336 (`(F[1] G[1] + F[0] G[-1]) / G[0]`). Three entries in `Ex` on line 330 (`{(2 z^2 + 3 z + 1) / E^z, E^z}`, `{(2 z + 1) / E^z, E^z}`, and `{(2 z + 3) / E^z, E^z}`) have $f(0) \in \{1, 3\} \neq 0$ and $g(-1) = e^{-1} \neq 0$. Consequently, the printed closed-form constants $L$ on lines 385, 397, and 399 match `ramanujanLimit f g` and the reciprocal of the Section 2 continued fraction `ramanujanPreambleGCF` (with $b_0 = f(1) g(1)$, which is exact because $g(0) = e^0 = 1$), whereas the unadjusted Section 3 continued fraction `ramanujanRealGCF f g` shifts every convergent by $f(0) g(-1) / g(0) = f(0) e^{-1}$ and therefore converges to $L^{-1} + f(0) e^{-1}$ (with `dens n / nums n → (L⁻¹ + f(0) e⁻¹)⁻¹ ≠ L`).
- **Lean witnesses and amended statements**: `ramanujan_exp_neg_quad_two_three_one`, `ramanujan_exp_neg_linear_two_add_one`, and `ramanujan_exp_neg_linear_two_add_three` (`Papers/arxiv-2211.01058/TrigExpExamples.lean`), each proving (i) `HasSum` and `ramanujanLimit = L`, (ii) `ramanujanPreambleGCF` convergence to `L⁻¹` (`dens / nums → L`), (iii) exact shifted convergence of `ramanujanRealGCF` to `L⁻¹ + f(0) e⁻¹`, and (iv) explicit non-convergence of `ramanujanRealGCF` to `L⁻¹` (and `dens / nums` to `L`).

### 5. Detached Multiplicative Factor `(2 b c³ - a⁴ d)` in the Section 4 Display

- **Source location**: `arXiv:2211.01058v2`, Section 4 (`main.tex`, lines 483–505).
- **Note**: When splitting the Mathematica output into lines $\ell_1, \dots, \ell_7$, line 488 printed
  $$\ell_2 = +6 a^{16} d^3 (2 b + d)^4 \psi^{(0)}\!\left(\frac{c^3}{a^4} + 1\right) + (2 b c^3 - a^4 d)$$
  and line 483 printed the numerator as $\ell_1 + \ell_2 + \ell_3 + \ell_4 + \ell_5 + \ell_7 + \ell_6$. The factor $(2 b c^3 - a^4 d)$ on line 488 should instead multiply the sum $\ell_3 + \ell_4 + \ell_5 + \ell_7 + \ell_6$, i.e.,
  $$\mathrm{result} = \frac{\ell_1 + 6 a^{16} d^3 (2 b + d)^4 \psi^{(0)}(c^3 / a^4 + 1) + (2 b c^3 - a^4 d)(\ell_3 + \ell_4 + \ell_5 + \ell_7 + \ell_6)}{6 c^9 d^3 u (2 b + d)^2 (2 b c^3 - a^4 d)(2 b c^3 - a^4(2 b + d))}.$$
- **Lean witnesses**: `errata_parametric_literal_counterexample` at $(a, b, c, d, u) = (1, 1, 1, 1, 1)$ (where $2 b c^3 - a^4 d = 1$, isolating the spurious $+ 1$ term and giving `paramLiteralForm - paramClosedForm = -1 / 54`) and `errata_parametric_literal_nonunit_factor_counterexample` at $(a, b, c, d, u) = (2, 1, 1, 1, 1)$ (where $2 b c^3 - a^4 d = -14 \neq 1$), both in `Papers/arxiv-2211.01058/ParametricSum.lean`.
- **Amended statements**: `paramClosedForm`, `hasSum_ramanujanTerm_param`, `ramanujanLimit_param`, `tendsto_dens_div_nums_ramanujanRealGCF_param`, `tendsto_convs_ramanujanRealGCF_param`, and `tendsto_convs_ramanujanRealGCF_param_of_pos` (`Papers/arxiv-2211.01058/ParametricSum.lean`).

## Source & Attribution

- **Title**: *A Note on the Ramanujan Machine*
- **Author(s)**: Éric Brier, David Naccache, Ofer Yifrach-Stav
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.01058 (`arXiv:2211.01058v2`, posted 2022-11-02); arXiv math.NT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions:

- **Theoretical preamble, clearing transformations, quartic reduction, and matrix recurrence (`Preamble.lean`)**:
  - Generalized continued-fraction sequences `partNumCoeff`, `partDenCoeff`, `ramanujanBaseGCF`, `ramanujanPreambleGCF`, `ramanujanGCF`, and prefix products `prefixProd`, `prefixProdInt`.
  - Exact closed-form numerator continuants (`nums_ramanujanPreambleGCF` under `g(0) = 1`; `nums_ramanujanGCF` under `f(0) = 0`), determinant identity `q_{n+1} p_n - q_n p_{n+1} = F_n²` (`det_ramanujanBaseGCF`), finite telescoping convergent formulas (`dens_div_nums_ramanujanPreambleGCF`, `dens_div_nums_ramanujanGCF`), unconditional `convs = convs'` equality under nonvanishing tail denominators (`convs_eq_convs'_of_tail_ne_zero`), and infinite-series convergence bridges (`hasSum_ramanujanTerm_bridge`, `tendsto_convs_ramanujanRealGCF`, `tendsto_convs'_ramanujanRealGCF`, `tendsto_convs_ramanujanPreambleGCF`).
  - Example 2.1 polynomial identification `b_n = n⁴ + (n + 1)⁴ + 2(n² + (n + 1)²)` (`pythagoras_ident`, `forall_pythagoras_ident_eq_zero_iff`, `pythagorasB_solution_two_one`).
  - Step 1 denominator-clearing equivalence transformations (`ramanujanTailClearedGCF`, `ramanujanClearedGCF`, `convs_ramanujanClearedGCF`, `convs'_ramanujanClearedGCF`) and Steps 2–9 quartic change-of-variable reduction (`quarticNum`, `step5G`, `quarticNum_div_eq_step5G`).
  - Exact match with the Section 3 `4 × 4` transfer-matrix loop (`cfStateStep`, `cfStateVec`, `cfStateVec_eq`, `cfStateVec_div_eq_ramanujanGCF`).
- **Partial-fraction and special-series summation engine (`SeriesEngine.lean`)**:
  - Real Riemann zeta values `realZeta`, even Bernoulli zeta formulas `ζ(2)` through `ζ(12)`, strict `ζ(3)` bounds, Catalan's constant `catalanConstant` and quarter-shift square series, the real Gauss digamma series and general zero-residue simple/linear-pole partial-fraction theorems, exact rational digamma values at `1/2`, `3/2`, `k/4`, `k/3`, quadratic Mittag-Leffler series (`cot`, `coth`, `tanh`, `tan`), and exponential-logarithmic / `artanh` power series.
- **Section 3 rational, zeta, logarithm, and digamma identities (`ZetaRationalExamples.lean`)**:
  - All 23 pure rational, Riemann zeta, logarithmic, and rational-shift digamma identities displayed in Section 3 (`main.tex` lines 351–363, 375–383, 387–391, 405, 439–458), including both `HasSum` evaluations and continued-fraction limit theorems (`cf_*`), plus the quartic odd-denominator limit `(v⁴, 2v + 1)` and its sign separation from `ζ(4) + 4ζ(3) - 8`.
- **Section 3 trigonometric, hyperbolic, and exponential identities (`TrigExpExamples.lean`)**:
  - All 27 trigonometric/hyperbolic (`cot`, `coth`, `tan`, `tanh`), exponential-logarithmic / `artanh`, and exponential-cancellation zeta/Catalan identities displayed in Section 3 (`main.tex` lines 365–373, 385, 393–403, 407–437), covering both `HasSum` and continued-fraction convergence (`ramanujanRealGCF`, and `ramanujanPreambleGCF` together with the `L⁻¹ + f(0) e⁻¹` shift for the three entries with `f(0) ∈ {1, 3} ≠ 0`).
- **Section 4 five-parameter symbolic summation (`ParametricSum.lean`)**:
  - Full non-degenerate evaluation and continued-fraction convergence for `f(z) = ((a z)⁴ + (c z)³) u` and `g(z) = d + b (2 + 2 z)` (`hasSum_ramanujanTerm_param`, `ramanujanLimit_param`, `tendsto_convs_ramanujanRealGCF_param`), unconditional strictly positive parameter specializations (`tendsto_convs_ramanujanRealGCF_param_of_pos`), exact benchmark evaluation at `(1, 1, 1, 1, 1)`, and counterexamples to the literal printed split of `ℓ₂`.

All formal mathematical content of Sections 2–4 is formalized completely. In Section 5, the authors state an open inverse challenge (constructing continued-fraction coefficients `a_n, b_n` for a prescribed limit such as `1 / L = ∑_{i=2}^{100} ζ(i)`) as an informal direction for future research.

## Section-to-Module Mapping

| Paper Section (`arXiv:2211.01058v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2211.01058.lean` | Re-exports all five modules below |
| §2 Theoretical Preamble (`main.tex` lines 143–311) & §3 recurrence (`lines 312–348`) | `Papers/arxiv-2211.01058/Preamble.lean` | `partNumCoeff`, `partDenCoeff`, `ramanujanPreambleGCF`, `ramanujanGCF`, `nums_ramanujanPreambleGCF`, `nums_ramanujanGCF`, `det_ramanujanBaseGCF`, `dens_div_nums_ramanujanGCF`, `hasSum_ramanujanTerm_bridge`, `pythagoras_ident`, `ramanujanClearedGCF`, `convs_ramanujanClearedGCF`, `quarticNum_div_eq_step5G`, `cfStateVec_eq`, `cfStateVec_div_eq_ramanujanGCF` |
| Analytical & special-series infrastructure | `Papers/arxiv-2211.01058/SeriesEngine.lean` | `realZeta`, `realZeta_two`–`realZeta_twelve`, `catalanConstant`, `hasSum_inv_four_mul_add_one_sq`, `hasSum_zero_residue_simple_poles`, `hasSum_zero_residue_linear_poles`, `hasSum_half_shift_linear_quad_sub`, `hasSum_inv_nat_add_one_sq_sub_sq`, `hasSum_inv_nat_add_one_sq_add_sq`, `hasSum_inv_nat_add_half_sq_add_sq`, `hasSum_inv_nat_add_half_sq_sub_sq`, `hasSum_exp_neg_div_nat_add_one`, `hasSum_exp_neg_div_two_mul_add_one` |
| §3 Pure zeta, rational, log & digamma identities (23 identities, `lines 351–363, 375–383, 387–391, 405, 439–458`) | `Papers/arxiv-2211.01058/ZetaRationalExamples.lean` | `hasSum_v4_two_v_add_one`, `cf_v4_two_v_add_one`, `tendsto_preambleGCF_v4_two_v_add_one`, `realZeta_four_add_four_mul_realZeta_three_sub_eight_ne_v4_limit`, plus all 22 remaining `hasSum_*` / `cf_*` pairs |
| §3 Trigonometric, hyperbolic, exponential/`artanh` & exp-cancellation identities (27 identities, `lines 365–373, 385, 393–403, 407–437`) | `Papers/arxiv-2211.01058/TrigExpExamples.lean` | `ramanujan_tanh_pow_two_sqrt_two_quad_add_one` through `ramanujan_exp_two_neg_quad_four_three_sq` (all 27 theorems) |
| §4 Using Formal Manipulations (`lines 461–507`) | `Papers/arxiv-2211.01058/ParametricSum.lean` | `paramF`, `paramG`, `paramClosedForm`, `paramLiteralForm`, `ramanujanTerm_param_eq_partial_fractions`, `hasSum_ramanujanTerm_param`, `ramanujanLimit_param`, `tendsto_convs_ramanujanRealGCF_param`, `tendsto_convs_ramanujanRealGCF_param_of_pos`, `paramClosedForm_ones` |

See `## Formalization Notes` for five statement discrepancies identified in `arXiv:2211.01058v2`, together with compiling Lean counterexamples and amended theorems.
