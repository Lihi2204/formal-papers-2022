# Irreducibility of Chebyshev-Lissajous Polynomials (`arXiv:2204.00083v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hanxiong Zhang, *"Irreducibility of Chebyshev-Lissajous polynomials"*, `arXiv:2204.00083v1` (2022). Every theorem, proposition, lemma, corollary, and resolved conjecture in the preprint is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical `Polynomial.Chebyshev.T` and `MvPolynomial (Fin 2) ℝ` / `MvPolynomial (Fin 2) ℂ` carriers inside `namespace Papers.arxiv_2204_00083`.

## Formalization Notes

The notes below record two minor statement/proof-step discrepancies encountered while formalizing Hanxiong Zhang, *"Irreducibility of Chebyshev-Lissajous polynomials"*, `arXiv:2204.00083v1` (2022), together with their verified Lean counterexamples and amended statements.

### 1. Domain Restriction to $[-1, 1] \times [-1, 1]$ for Degenerate Curve Decompositions (Section 9, Theorem 7, lines 379–381)

- **Source location**: `Irreducibility_of_Chebyshev-Lissajous_polynomials.tex` (`arXiv:2204.00083v1`), Section 9, Theorem 7 (unlabelled, lines 379–381) (together with the parametric definition of a Lissajous curve in Section 1, lines 61–62).
- **Observation**: Section 1 (lines 61–62) defines a Lissajous curve as a plane curve parameterized by $x = \cos(mt + a),\, y = \cos(nt + b)$ ($t \in \mathbb{R}$) for coprime positive integers $m, n$ and $a, b \in \mathbb{R}$, so every Lissajous curve — and every finite union of Lissajous curves — is contained in $[-1, 1] \times [-1, 1]$. In the non-degenerate case $\sin\delta \neq 0$ (Conjecture 1, Section 7), completing the square forces every real zero of $T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta = 0$ in $\mathbb{R}^2$ to lie in $[-1, 1] \times [-1, 1]$, so the unrestricted real zero locus in $\mathbb{R}^2$ equals a finite union of Lissajous curves (`exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous`). In the degenerate limit $T_n(x) \pm T_m(y) = 0$ (Section 9, Theorem 7, lines 379–381), however, irreducibility of $T_n(x) \pm T_m(y)$ does not confine the unrestricted real algebraic zero set in $\mathbb{R}^2$ to $[-1, 1] \times [-1, 1]$:
  - For $T_n(x) - T_m(y) = 0$ and **every** pair of positive integers $m, n$, the hyperbolic point $(\cosh m, \cosh n)$ satisfies $T_n(\cosh m) = \cosh(nm) = T_m(\cosh n)$ with $\cosh m > 1$ and $\cosh n > 1$ (for $m = n = 1$, $(2, 2)$ satisfies $x - y = 0$), so the unrestricted real zero set in $\mathbb{R}^2$ is never a union of Lissajous curves.
  - For $T_n(x) + T_m(y) = 0$, the unrestricted real zero set in $\mathbb{R}^2$ equals a finite union of Lissajous curves **if and only if** both $m$ and $n$ are even (when $m$ is odd, $(\cosh m, -\cosh n)$ lies in the zero set outside $[-1, 1]^2$; when $n$ is odd, $(-\cosh m, \cosh n)$ lies in the zero set outside $[-1, 1]^2$; for $m = n = 1$, $(2, -2)$ satisfies $x + y = 0$).
- **Verified Lean counterexamples**:
  - `Papers.arxiv_2204_00083.not_exists_finset_isLissajousCurve_realZeroLocus_T_sub_T` and `Papers.arxiv_2204_00083.two_two_mem_realZeroLocus_T_one_sub_T_one` in `Papers/arxiv_2204_00083/CurveDecomposition.lean`.
  - `Papers.arxiv_2204_00083.two_neg_two_mem_realZeroLocus_T_one_add_T_one` and the forward direction of `Papers.arxiv_2204_00083.exists_finset_isLissajousCurve_realZeroLocus_T_add_T_iff` in `Papers/arxiv_2204_00083/CurveDecomposition.lean`.
- **Amended statements proved**:
  - Restricted to $[-1, 1] \times [-1, 1]$, the zero sets of both $T_n(x) - T_m(y) = 0$ and $T_n(x) + T_m(y) = 0$ equal finite unions of Lissajous curves for all positive integers $m, n$ (`exists_finset_isLissajousCurve_realZeroLocus_T_sub_T_inter_Icc`, `exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc`).
  - On unrestricted $\mathbb{R}^2$, the zero set of $T_n(x) + T_m(y) = 0$ equals a finite union of Lissajous curves if and only if `Even m ∧ Even n` (`exists_finset_isLissajousCurve_realZeroLocus_T_add_T_iff`).
  - Algebraically in `MvPolynomial (Fin 2) ℝ`, all parity-dependent factorizations in Section 9 hold verbatim on all of $\mathbb{R}[x, y]$ and factor $T_n(x) \mp T_m(y)$ into $\mathbb{C}$-irreducible Chebyshev-Lissajous factors (`T_sub_T_eq_prod_of_gcd_odd`, `T_add_T_eq_prod_of_gcd_odd`, `T_add_T_eq_prod_of_gcd_even`, `T_two_mul_sub_T_two_mul`, `exists_prod_irreducible_complex_T_sub_T`, `exists_prod_irreducible_complex_T_add_T`).

### 2. Chebyshev-Root Evaluation Point in the Proof of Complex Irreducibility (Section 5, Theorem 4, line 306)

- **Source location**: `Irreducibility_of_Chebyshev-Lissajous_polynomials.tex` (`arXiv:2204.00083v1`), Section 5, final sentence of the proof of Theorem 4 (unlabelled complex irreducibility theorem, line 306).
- **Observation**: To refute $T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta = f_1(x, y) \overline{f_1(x, y)}$, line 306 substitutes $x = \frac{\pi}{2n}$ and $y = \frac{\pi}{2m}$ and states that the left-hand side equals $-\sin^2\delta < 0$. Because $T_k(\cos\theta) = \cos(k\theta)$, the zeros of $T_n$ and $T_m$ are $x = \cos\frac{\pi}{2n}$ and $y = \cos\frac{\pi}{2m}$ rather than $\frac{\pi}{2n}$ and $\frac{\pi}{2m}$; for instance, for $m = n = 1$ and $\delta = \frac{\pi}{2}$, evaluating $x^2 + y^2 - 1$ at $(\frac{\pi}{2}, \frac{\pi}{2})$ yields $\frac{\pi^2}{2} - 1 > 0$ rather than $-1$.
- **Verified Lean counterexample**: `Papers.arxiv_2204_00083.eval_chebyshevLissajous_pi_div_two_point_pos` in `Papers/arxiv_2204_00083/CoprimeIrreducibility.lean`.
- **Amended proof step and unchanged theorem**: Evaluating at $(x, y) = (\cos\frac{\pi}{2n}, \cos\frac{\pi}{2m})$ gives $-\sin^2\delta < 0$ (`eval_chebyshevLissajous_cos_pi_div_two`), establishing the theorem statement without modification (`irreducible_chebyshevLissajousComplex_of_coprime`).

## Source & Attribution

- **Title**: *Irreducibility of Chebyshev-Lissajous polynomials*
- **Author(s)**: Hanxiong Zhang
- **Copyright**: Copyright © 2022 Hanxiong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.00083 (`arXiv:2204.00083v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For positive integers $m, n$ and real phase parameter $\delta \in \mathbb{R}$, eliminating the time parameter $t$ from the Lissajous curve $x = \cos(mt + a),\, y = \cos(nt + b)$ ($\delta = mb - na$) yields either the non-degenerate Chebyshev-Lissajous polynomial

$$T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta = 0 \qquad (\sin\delta \neq 0)$$

or the degenerate equations $T_n(x) \mp T_m(y) = 0$ ($\sin\delta = 0$). This formalization proves all results of `arXiv:2204.00083v1` under standard Lean axioms:

1. **Diagonal and odd Chebyshev factorizations (Sections 1–4)**:
   - Factorization of $T_n(x) - \cos\delta$ and $\cos(n\theta) - \cos\delta$ into $n$ linear/cosine factors (`T_sub_cos_eq_prod`, `cos_nat_mul_sub_cos_eq_prod`) and open-square vanishing/identity principles (`mvPolynomial_eq_zero_of_eval_eq_zero_on_Ioo`, `mvPolynomial_eq_of_eval_eq_on_Ioo`).
   - Theorem 1 (`chebyshevLissajous_diag_eq_prod`, `chebyshevLissajous_diag_eq_prod_ellipseFactor`) and Corollary 1 (`T_sq_add_T_sq_sub_one_eq_prod`): factorization of $T_n(x)^2 - 2\cos\delta\, T_n(x) T_n(y) + T_n(y)^2 - \sin^2\delta$ into $n$ quadratic ellipse factors, negative-discriminant verification (`ellipseFactor_discriminant_neg`), and the explicit $n = 3$ unit-circle-and-two-ellipses factorization (`T_three_sq_add_T_three_sq_sub_one_eq`).
   - Theorem 2 (`T_odd_sub_T_odd_eq_prod`, `T_odd_add_T_odd_eq_prod`): factorization of $T_{2n+1}(x) \mp T_{2n+1}(y)$ into a linear factor and $n$ quadratic ellipse factors.
2. **Coprime irreducibility and resolution of Merino's second conjecture (Sections 5, 6 & 8)**:
   - Tverberg's bivariate irreducibility theorem over any field $K$ (`irreducible_aeval_add_aeval_of_coprime`, `irreducible_aeval_sub_aeval_of_coprime`) and over $\mathbb{C}$ (`irreducible_aeval_add_aeval_complex`).
   - Irreducibility of $T_n(x)^2 - 2\cos\delta\, T_n(x) T_m(y) + T_m(y)^2 - \sin^2\delta$ over $\mathbb{R}$ (`irreducible_chebyshevLissajous_of_coprime`) and over $\mathbb{C}$ (`irreducible_chebyshevLissajousComplex_of_coprime`) when $\gcd(m, n) = 1$ and $\sin\delta \neq 0$, including the $\delta = \pi / 2$ specialization $T_n(x)^2 + T_m(y)^2 - 1$ (`irreducible_T_sq_add_T_sq_sub_one_complex`).
   - Full equivalence for Conjecture 2 over both $\mathbb{R}$ and $\mathbb{C}$ (`irreducible_chebyshevLissajous_iff_coprime`, `irreducible_chebyshevLissajousComplex_iff_coprime`, and unconditional `irreducible_chebyshevLissajous_iff`, `irreducible_chebyshevLissajousComplex_iff`).
   - Degenerate irreducibility criteria over both $\mathbb{R}$ and $\mathbb{C}$ (`degenerate_chebyshevLissajous_irreducible_real_iff`, `degenerate_chebyshevLissajous_irreducible_complex_iff`): $T_n(x) - T_m(y)$ is irreducible iff $\gcd(m, n) = 1$, whereas $T_n(x) + T_m(y)$ is irreducible iff $\gcd(m, n) \le 2$.
3. **Lissajous curve decompositions and resolution of Merino's first conjecture (Sections 7 & 9)**:
   - Bézout cosine parameterization showing that for coprime $m, n > 0$ and $\sin\delta \neq 0$, the unrestricted real zero locus in $\mathbb{R}^2$ equals a single parametric Lissajous curve (`realZeroLocus_chebyshevLissajous_eq_lissajousCurve`), and for general $m, n > 0$ with $d = \gcd(m, n)$ splits into $d$ $\mathbb{C}$-irreducible factors and $d$ Lissajous curves (`chebyshevLissajous_eq_prod_gcd`, `realZeroLocus_chebyshevLissajous_eq_biUnion`, `exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous`).
   - Degenerate factorizations into $\mathbb{C}$-irreducible factors (`exists_prod_irreducible_complex_T_sub_T`, `exists_prod_irreducible_complex_T_add_T`), decomposition of the $[-1, 1] \times [-1, 1]$ zero locus of $T_n(x) \mp T_m(y) = 0$ into finitely many Lissajous curves for all $m, n > 0$ (`exists_finset_isLissajousCurve_realZeroLocus_T_sub_T_inter_Icc`, `exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc`), and characterization of unbounded hyperbolic branches outside $[-1, 1] \times [-1, 1]$ on unrestricted $\mathbb{R}^2$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section (`arXiv:2204.00083v1`) | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, definitions & examples) | `Papers/arxiv_2204_00083/Defs.lean` | `chebyshevLissajous`, `chebyshevLissajousComplex`, `ellipseFactor`, `lissajousCurve`, `IsLissajousCurve`, `realZeroLocus`, `lissajousCurve_subset_realZeroLocus_chebyshevLissajous`, `realZeroLocus_chebyshevLissajous_subset_Icc_prod` |
| Sections 1–4 (Preliminary, Theorem 1, Corollary 1, Figure 2, Theorem 2) | `Papers/arxiv_2204_00083/Factorization.lean` | `T_sub_cos_eq_prod`, `cos_nat_mul_sub_cos_eq_prod`, `mvPolynomial_eq_zero_of_eval_eq_zero_on_Ioo`, `mvPolynomial_eq_of_eval_eq_on_Ioo`, `chebyshevLissajous_diag_eq_prod`, `T_sq_add_T_sq_sub_one_eq_prod`, `T_three_sq_add_T_three_sq_sub_one_eq`, `T_odd_sub_T_odd_eq_prod` |
| Section 5 (Tverberg's theorem, real & complex coprime irreducibility) | `Papers/arxiv_2204_00083/CoprimeIrreducibility.lean` | `irreducible_aeval_add_aeval_of_coprime`, `irreducible_chebyshevLissajous_of_coprime`, `irreducible_chebyshevLissajousComplex_of_coprime`, `irreducible_T_sq_add_T_sq_sub_one_complex` |
| Sections 6 & 8 (Conjecture 2 & degenerate irreducibility over `ℝ` and `ℂ`) | `Papers/arxiv_2204_00083/IrreducibilityCriteria.lean` | `coprime_of_irreducible_chebyshevLissajous`, `irreducible_chebyshevLissajous_iff_coprime`, `irreducible_chebyshevLissajousComplex_iff_coprime`, `degenerate_chebyshevLissajous_irreducible_real_iff`, `degenerate_chebyshevLissajous_irreducible_complex_iff` |
| Sections 7 & 9 (Conjecture 1 & degenerate curve decompositions) | `Papers/arxiv_2204_00083/CurveDecomposition.lean` | `chebyshevLissajous_eq_prod_gcd`, `exists_finset_isLissajousCurve_realZeroLocus_chebyshevLissajous`, `exists_prod_irreducible_complex_T_sub_T`, `exists_prod_irreducible_complex_T_add_T`, `exists_finset_isLissajousCurve_realZeroLocus_T_sub_T_inter_Icc`, `exists_finset_isLissajousCurve_realZeroLocus_T_add_T_inter_Icc` |
| Paper umbrella | `Papers/arxiv_2204_00083.lean` | Re-exports all five modules |
