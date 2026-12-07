# Lecture Notes on Legendre Polynomials: Their Origin and Main Properties (`arXiv:2210.10942v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of F. M. S. Lima, *Lecture notes on Legendre polynomials: their origin and main properties* (`arXiv:2210.10942v2`).

## Source & Attribution

- **Title**: *Lecture notes on Legendre polynomials: their origin and main properties*
- **Author(s)**: F. M. S. Lima
- **Copyright**: Copyright © 2022 F. M. S. Lima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10942 (`arXiv:2210.10942v2`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 declarations in `Papers/arxiv_2210_10942.lean` and `Papers/arxiv_2210_10942/` reside strictly inside `namespace Papers.arxiv_2210_10942` and reuse canonical upstream definitions (`Polynomial.legendre`, `Polynomial.shiftedLegendre`, `InnerProductSpace.laplacian`, `EuclideanSpace ℝ (Fin 3)`, `ContDiffOn`, `iteratedDerivWithin`, `intervalIntegral`, and `padicValNat`).

This formalization covers every compiled mathematical definition, explicit equation derivation, Lemmas 1–3, Theorems 1–7, and Appendix A–B result in `PnLegendre2.tex` (`arXiv:2210.10942v2`). Five literal statement discrepancies in the preprint are refuted by explicit counterexamples in `Papers/arxiv_2210_10942/Errata.lean` and proved in their sharp repaired form (see [Formalization Notes](#formalization-notes)). The lecture notes also mention external Fourier convergence theory (`PnLegendre2.tex:311-318, 437-444`), an explicitly unproved uniqueness remark for non-eigenvalues in footnote 4 (`PnLegendre2.tex:149`), and informal numerical quadrature approximation displays (`≈`, whose exact polynomial theorem for degree at most `2n - 1` is formalized in `gaussLegendre_quadrature_exact` and `gaussLegendre_quadrature_Icc`).

## Module Map

- [Papers/arxiv_2210_10942.lean](Papers/arxiv_2210_10942/) — Root umbrella publicly importing all eight submodules below.
- [SphericalLaplacian.lean](Papers/arxiv_2210_10942/SphericalLaplacian.lean) — Spherical coordinates `(r, θ, φ)` on `ℝ³` (`sphericalToCartesian`), norms, inverses, injectivity/bijectivity/surjectivity, coordinate Cartesian Laplacian (`laplacian_eq_sum_iteratedDeriv_basisFun`, `laplacian_eq_sum_iteratedDeriv_coords`), spherical Laplacian (`laplacian_sphericalToCartesian`), and axisymmetric reduction (`inv_sq_mul_deriv_sq_mul_deriv`, `laplacian_sphericalToCartesian_axisymmetric`).
- [SeparationOfVariables.lean](Papers/arxiv_2210_10942/SeparationOfVariables.lean) — Separation of variables for axisymmetric harmonic functions (`laplacian_mul_sep`, `separation_quotient_eq`, `separation_of_variables`), radial Cauchy ODE (`radialCauchyODE`), exact vs. literal exponential substitution (`radialCauchyODE_exp_iff`, `radial_exp_true_solution`, `radial_exp_literal_solution`), power-law solutions and boundedness at infinity (`radialCauchyODE_rpow_solution`, `radialCauchyODE_nat_eigenvalue_solution`, `radial_true_bounded_atTop_eq_zero`, `radial_zero_eigenvalue_bounded_witness`), trigonometric substitution `x = cos θ` into `legendreODE` (`angularLegendreODE_comp_cos_iff`), and pole reductions (`legendreODE_at_one_iff`, `legendreODE_at_neg_one_iff`, `exp_pole_pos_sol`, `exp_pole_neg_sol`).
- [LegendreFrobenius.lean](Papers/arxiv_2210_10942/LegendreFrobenius.lean) — Frobenius power series recurrence (`frobenius_recurrence`, `frobenius_recurrence_eq`), even/odd parity separation, series termination (`frobenius_termination_iff`, `frobenius_termination`, `frobenius_poly_coeff_zero`), repaired downward Frobenius step (`frobenius_downward_step`, `frobenius_downward_repaired`, `frobenius_cnk`), ODE uniqueness (`legendre_unique_of_ode`, `legendre_eq_of_ode_of_eval_one`), explicit decreasing-power sum (`legendre_eq_explicit_sum`, `leadingCoeff_legendre`), explicit `P_0` through `P_5`, 2-adic integrality (`legendre_padicVal_two_integral`), and Legendre's `p`-adic valuation formula for `n!` (`padicValNat_factorial_eq_sum_log`, `hasSum_div_pow_padicValNat_factorial`).
- [LegendreOrthogonality.lean](Papers/arxiv_2210_10942/LegendreOrthogonality.lean) — Lemma 1: Rodrigues' formula (`legendre_eq_rodrigues`), parity and endpoint/origin values (`legendre_eval_neg`, `legendre_eval_one`, `legendre_eval_neg_one`, `legendre_two_mul_add_one_eval_zero`, `legendre_two_mul_eval_zero_doubleFactorial`), second explicit binomial representation (`legendre_eval_eq_sum_sub_one_div_two`), Lemma 2 (`integral_legendre_mul_ne`), Lemma 3 and `hatLegendre` (`integral_sq_sub_one_pow`, `integral_legendre_sq`, `integral_hatLegendre_mul`), Theorem 1 (`integral_legendre_mul`), moments on `[-1, 1]`, and the repaired Bonnet three-term recurrence (`bonnet_recurrence`, `bonnet_recurrence_of_one_le`, `bonnet_recurrence_eval`).
- [GeneratingFunction.lean](Papers/arxiv_2210_10942/GeneratingFunction.lean) — Generating function for `Polynomial.legendre` on `[-1, 1] × (-1, 1)` (`hasSum_legendre_generating`, `summable_legendre_generating`, `tsum_legendre_generating`) and Newtonian potential multipole expansions in polar coordinates and `EuclideanSpace ℝ (Fin 3)` (`hasSum_multipole_polar`, `hasSum_multipole_euclidean`, `hasSum_multipole_euclidean_of_norm_lt`).
- [ShiftedLegendre.lean](Papers/arxiv_2210_10942/ShiftedLegendre.lean) — Shifted Legendre polynomials `Polynomial.shiftedLegendre` (`shiftedLegendre_aeval_eq_legendre_eval`, endpoint/midpoint/reflection identities), double sum (`shiftedLegendre_aeval_eq_double_sum`), Theorem 2 (`shiftedLegendre_aeval_eq_sum`, explicit `P̃_0`–`P̃_5`, nonzero alternating integer coefficients), Theorem 3 (`shiftedLegendre_map_eq_rodrigues`, `shiftedLegendre_aeval_eq_rodrigues`), Theorem 4 (`shiftedLegendre_aeval_eq_sum_choose_sq_mul`, `shiftedLegendre_aeval_eq_double_sum_leibniz`), `[0, 1]` orthonormality and moments (`integral_shiftedLegendre_mul`, `hatShiftedLegendre`, `integral_pow_mul_shiftedLegendre_self`), Theorem 5 (`integral_shiftedLegendre_mul_eq_iteratedDerivWithin`, `integral_shiftedLegendre_mul_eq_iteratedDeriv`), and sharp Beukers integral bounds (`beukers_integral_bound_abs`, `beukers_integral_bound_quarter_abs`, `beukers_integral_bound_nonneg`).
- [RootsAndIntervals.lean](Papers/arxiv_2210_10942/RootsAndIntervals.lean) — Appendix A: existence and uniqueness of `n` strictly increasing real roots of `P_n` in `(-1, 1)` (`exists_strictMono_roots_legendre`, `existsUnique_strictMono_roots_legendre`), root symmetry (`legendre_root_symm`), zero-root parity (`legendre_eval_zero_eq_zero_iff_odd`), derivative identities and interlacing (`derivative_legendre_succ`, `one_sub_sq_mul_derivative_legendre`, `legendre_roots_interlacing`), Christoffel–Darboux identity and Gauss–Legendre quadrature exactness (`christoffel_darboux_legendre`, `gaussLegendre_quadrature_exact`), and Appendix B: arbitrary-interval shifted Legendre polynomials (`shiftedLegendreOn`), Theorem 6 (`integral_shiftedLegendreOn_mul`), transported quadrature (`gaussLegendre_quadrature_Icc`), and sharp repaired Theorem 7 (`integral_iteratedDerivWithin_mul_eq_boundary_sum`, `integral_iteratedDerivWithin_mul_eq_of_boundary_eq_zero`, `integral_iteratedDerivWithin_mul_eq_iff`).
- [Errata.lean](Papers/arxiv_2210_10942/Errata.lean) — Real-carrier counterexamples and non-vacuity witnesses for the five statement discrepancies recorded in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records the mathematical statement discrepancies found while formalizing F. M. S. Lima, *Lecture notes on Legendre polynomials: their origin and main properties* (`arXiv:2210.10942v2`, `PnLegendre2.tex`), together with the corresponding Lean 4 counterexamples in [Errata.lean](Papers/arxiv_2210_10942/Errata.lean) and sharp repaired theorems proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Radial Cauchy ODE Exponential Substitution (`PnLegendre2.tex:103-110`)

- **Compiled source claim (Section 1)**: Substituting $r = e^\rho$ and $S(\rho) = R(r)$ into the radial Cauchy ODE $r(rR)'' - \lambda R = 0$ (Eq.~\eqref{eq:radial}, `PnLegendre2.tex:94-96`) is stated to yield $S'' + 2S' - \lambda S = 0$, with characteristic exponents $-1 \pm \sqrt{1 + \lambda}$ and external radial decay $R(r) = B / r^{1 + \sqrt{1+\lambda}}$.
- **Discrepancy**: By the chain rule, $S'(\rho) = r R'(r)$ and $S''(\rho) = r R'(r) + r^2 R''(r)$, whereas $r(rR)''(r) = 2 r R'(r) + r^2 R''(r) = S''(\rho) + S'(\rho)$. Thus the exact transformed equation is $S'' + S' - \lambda S = 0$, whose characteristic exponents are $(-1 \pm \sqrt{1 + 4\lambda})/2$ (matching the standard spherical-harmonic exponents $n$ and $-(n+1)$ at $\lambda = n(n+1)$).
- **Counterexample**: `Papers.arxiv_2210_10942.radial_cauchy_ode_literal_counterexample` (`Errata.lean`) proves at $\lambda = 2$ and $r = 1$ that $S_{\mathrm{lit}}(\rho) = e^{(-1-\sqrt{3})\rho}$ satisfies $S'' + 2S' - 2S = 0$ whereas $R_{\mathrm{lit}}(r) = r^{-1-\sqrt{3}}$ violates $r(rR)''(r) - 2R(r) = 0$ (leaving residual $1 + \sqrt{3}$), while $R_{\mathrm{true}}(r) = r^{(-1-\sqrt{9})/2} = r^{-2}$ solves the radial Cauchy ODE for all $r > 0$.
- **Repaired formalization**: `radialCauchyODE_exp_eq`, `radialCauchyODE_exp_iff`, `radial_exp_true_solution`, `radialCauchyODE_rpow_solution`, `radialCauchyODE_nat_eigenvalue_solution`, and `radial_true_bounded_atTop_eq_zero` (`SeparationOfVariables.lean`).

### 2. Downward Frobenius Recurrence Prefactor (`PnLegendre2.tex:161`)

- **Compiled source claim (Section 2, Eq.~\eqref{eq:InvRecorrencia})**:
  $$c_{n-2k} = \frac{(-1)^k}{2^n\, k!} \frac{n(n-1)(n-2)\cdots(n-(2k-1))}{(2n-1)(2n-3)\cdots(2n-(2k-1))} c_n, \quad \forall\, k > 0.$$
- **Discrepancy**: Iterating $2(2m-1)c_{m-2} = -m(m-1)c_m$ ($k$ times) introduces a denominator factor $2^k$, not $2^n$. The factor $2^n$ appears later in Eq.~\eqref{eq:cnk} (`PnLegendre2.tex:166`) only after substituting the normalization $c_n = \binom{2n}{n}/2^n = (2n-1)!!/n!$ (since $(2n-1)!!/(2n-2k-1)!!$ absorbs $2^{n-k}$).
- **Counterexample**: `Papers.arxiv_2210_10942.inv_recurrence_frobenius_forces_ne` and `inv_recurrence_literal_counterexample` (`Errata.lean`) exhibit the $\lambda = 2 \cdot 3$ Frobenius sequence with $c_2 = 1$: the Frobenius recurrence forces $c_0 = -1/3$, whereas the literal Eq.~\eqref{eq:InvRecorrencia} prefactor with $2^n = 2^2$ gives $-1/6$, and the repaired prefactor $2^k = 2^1$ gives $-1/3$.
- **Repaired formalization**: `frobenius_downward_repaired` (with $2^k$ for arbitrary $c_n$) and `frobenius_cnk` (matching Eq.~\eqref{eq:cnk} with $2^n$ when $c_n = \binom{2n}{n}/2^n$) in `LegendreFrobenius.lean`.

### 3. Bonnet's Three-Term Recurrence (`PnLegendre2.tex:328`)

- **Compiled source claim (Section 2)**:
  $$P_{n+1}(x) = \frac{2n+1}{n+1} P_n(x) - \frac{n}{n+1} P_{n-1}(x).$$
- **Discrepancy**: The factor $x$ multiplying $P_n(x)$ is omitted.
- **Counterexample**: `Papers.arxiv_2210_10942.bonnet_recurrence_literal_counterexample` (`Errata.lean`) refutes the literal equation at $n = 1$ and $x = 1/2$, where $P_2(1/2) = -1/8$ while $\frac{3}{2}P_1(1/2) - \frac{1}{2}P_0(1/2) = 1/4$; `bonnet_recurrence_repaired_n1` verifies the restored identity at the same point.
- **Repaired formalization**: `bonnet_recurrence`, `bonnet_recurrence_of_one_le`, and `bonnet_recurrence_eval` (`LegendreOrthogonality.lean`).

### 4. Beukers Integral Bound Without Nonnegativity (`PnLegendre2.tex:502-505`)

- **Compiled source claim (Section 3)**: For $M = \max_{x \in [0,1]} g(x)$,
  $$\left|\int_0^1 g^n(x) h(x)\,dx\right| \le M^n \left|\int_0^1 h(x)\,dx\right|.$$
- **Discrepancy**: Placing the absolute value outside $\int_0^1 h(x)\,dx$ fails when $h$ changes sign on $[0, 1]$ (because $\int_0^1 h(x)\,dx$ can vanish or cancel while $\int_0^1 g^n(x) h(x)\,dx \ne 0$). More generally, bounding $g^n$ by $M^n$ requires $|g(x)| \le M$ (e.g. $0 \le g(x) \le M$).
- **Counterexample**: `Papers.arxiv_2210_10942.beukers_bound_signed_counterexample` (`Errata.lean`) takes $n = 1$, $g(x) = x$, and $h(x) = x - 1/2$ on $[0, 1]$, yielding $M = 1$ and $\left|\int_0^1 g(x) h(x)\,dx\right| = 1/12 > 0 = M \left|\int_0^1 h(x)\,dx\right|$.
- **Repaired formalization**: `beukers_integral_bound_abs_of_prod`, `beukers_integral_bound_quarter_abs`, and `beukers_integral_bound_abs` (bounding by $\int_0^1 |h(x)|\,dx$ under $|g(x)| \le M$), plus `beukers_integral_bound_of_prod_nonneg` and `beukers_integral_bound_nonneg` (retaining $\left|\int_0^1 h(x)\,dx\right|$ under $0 \le g(x) \le M$ and $0 \le h(x)$) in `ShiftedLegendre.lean`.

### 5. Iterated Integration by Parts Boundary Condition (`PnLegendre2.tex:584-591`)

- **Compiled source claim (Appendix B, Theorem 7 / `teo:intPnxab`)**: Given $n \ge 0$ and $f, g : [a, b] \to \mathds{R}$ of class $\mathcal{C}^n$, if $\left[g(x) f^{(k)}(x)\right]_a^b = 0$ for all $1 \le k < n$, then
  $$\int_a^b \frac{d^n f}{dx^n} g(x)\,dx = (-1)^n \int_a^b f(x) \frac{d^n g}{dx^n}\,dx.$$
- **Discrepancy**:
  1. The lower bound $1 \le k < n$ omits $k = 0$, leaving $\left[g(x) f(x)\right]_a^b$ unconstrained at $n = 1$ (even though the proof at `PnLegendre2.tex:595` sets $\left[f(x)g(x)\right]_a^b = 0$).
  2. For $n \ge 2$, transferring $n$ derivatives from $f$ to $g$ produces boundary terms involving derivatives $g^{(j)}$ of $g$, namely $\left[g^{(j)}(x) f^{(n-1-j)}(x)\right]_a^b$ for $0 \le j < n$. Even strengthening the source hypothesis to $\left[g(x) f^{(k)}(x)\right]_a^b = 0$ for all $0 \le k < n$ (with undifferentiated $g$) fails when $g' \ne 0$.
- **Counterexamples**:
  - `Papers.arxiv_2210_10942.theorem7_literal_n1_counterexample` and `not_theorem7_literal` (`Errata.lean`) refute the literal $1 \le k < n$ hypothesis at $n = 1$ on $[0, 1]$ with $f(x) = x$ and $g(x) = 1$ (the boundary condition holds vacuously while the integrals are $1$ and $0$).
  - `Papers.arxiv_2210_10942.theorem7_extended_n2_counterexample` and `not_theorem7_extended` (`Errata.lean`) refute the extended undifferentiated-$g$ condition $0 \le k < n$ at $n = 2$ on $[0, 1]$ with $f(x) = \frac{1}{3} x^2 - \frac{4}{3} x + 2$ and $g(x) = x + 1$ (both $[g f]_0^1 = 0$ and $[g f']_0^1 = 0$ hold, while the integrals are $1$ and $0$).
- **Repaired formalization**: `integral_iteratedDerivWithin_mul_eq_boundary_sum` (exact alternating boundary sum), `integral_iteratedDerivWithin_mul_eq_of_boundary_eq_zero` (assuming $\left[g^{(j)} f^{(n-1-j)}\right]_a^b = 0$ for all $j < n$), and `integral_iteratedDerivWithin_mul_eq_iff` (necessary and sufficient vanishing of the alternating boundary sum) in `RootsAndIntervals.lean`, with non-vacuity witness `repaired_ibp_n2_witness` (`Errata.lean`).

### Minor Notation and Proof-Display Notes

- **Footnote 9 root/subinterval count (`PnLegendre2.tex:210`)**: Writes "each one of the $n+1$ subintervals of $(-1,1)$ formed by the $n$ roots of $P_{n-1}(x)$ contain exactly one root of $P_n(x)$". Since $P_{n-1}$ has $n-1$ distinct roots in $(-1, 1)$, they partition $(-1, 1)$ into $n$ subintervals each containing one root of $P_n$ (equivalently, the $n$ roots of $P_n$ form $n+1$ subintervals each containing one root of $P_{n+1}$, formalized in `legendre_roots_interlacing` in `RootsAndIntervals.lean`).
- **Proof of Lemma 3 (`PnLegendre2.tex:277, 293`)**: At line 277, the vanishing integration-by-parts boundary term is printed as $\int_0^1 x(x^2-1)^n\,dx$ rather than $\left[x(x^2-1)^n\right]_0^1 = 0$ (line 278 drops it correctly); at line 293, the third denominator reads $(2n+1)$ instead of $(2n+1)!$ (line 294 has the exact simplified result $2/(2n+1)$).
- **Proof of Theorem 5 (`PnLegendre2.tex:491`)**: Inside the Leibniz sum for $\frac{d^{n-1}}{dx^{n-1}}[x^n(1-x)^n]$, the alternating sign on $\left[(1-x)^n\right]^{(n-1-k)}$ is printed as $(-1)^k$ instead of $(-1)^{n-1-k}$; every term still contains positive powers of $x$ and $1 - x$ and vanishes at $x = 0, 1$ (line 493).
