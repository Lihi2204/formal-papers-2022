# A Lower Bound for the Area of the Fundamental Region of a Binary Form

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jason Fang and Anton Mosunov, *A Lower Bound for the Area of the
Fundamental Region of a Binary Form* (`arXiv:2212.08752`).

## Source & Attribution

- **Title**: *A Lower Bound for the Area of the Fundamental Region of a Binary Form*
- **Author(s)**: Jason Fang, Anton Mosunov
- **Copyright**: Copyright © 2022 Jason Fang, Anton Mosunov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.08752 (`arXiv:2212.08752v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every proved theorem, lemma, formula, example, and asymptotic limit in `arXiv:2212.08752` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axiomatic assumptions:

- **Binary forms, height, projective real roots, and polar area (`Defs.lean`)**: Complex binary
  forms of degree $n$ are represented as homogeneous bivariate polynomials
  `F : MvPolynomial (Fin 2) ℂ` (`F.IsHomogeneous n`). Their intrinsic height `formHeight F` ($h_F$)
  agrees with $\prod_{k = 0}^{n - 1} \sqrt{|\gamma_k|^2 + |\delta_k|^2}$ on every linear
  factorization $F(x, y) = \prod_{k = 0}^{n - 1} (\delta_k x - \gamma_k y)$
  (`exists_linearForm_prod`, `formHeight_eq_prod_sqrt`). Projective roots on
  $\mathbb{R}\mathbb{P}^1 = \mathbb{P}_{\mathbb{R}}(\mathbb{R}^2)$ are counted with multiplicity via
  `realProjRootMult` and `realProjRootCount`, yielding the canonical unit-sphere trigonometric
  factorization `exists_trig_decomposition`. Both the $\mathbb{R}_{\ge 0}^\infty$-valued Lebesgue
  measure `fundamentalAreaENNReal F` and the real-valued area `fundamentalArea F` of
  $\mathcal{D}_F = \{(x, y) \in \mathbb{R}^2 : |F(x, y)| \le 1\}$ are developed alongside their
  polar integral representations on $(0, 2\pi)$ and $(0, \pi)$, complex scaling laws,
  $\mathrm{GL}_2(\mathbb{R})$ Jacobian transformations, and discriminant `binaryFormDiscr`.
- **Analytic and trigonometric prerequisites (`Auxiliary.lean`)**: Formalizes the complex and real
  trigonometric Beta functions (`trigBeta`, `realTrigBeta`, `trigBeta_eq_betaIntegral`,
  `realTrigBeta_eq_gamma`), interval-average Jensen inequalities (`concaveOn_le_map_interval_average`,
  `integral_log_le_log_integral_average`, `integral_log_eq_log_integral_average_iff`), Lemma 2.1
  (`integral_log_sin_pi_div_two`, `integral_log_inv_sin_sq_sub`), Lemma 2.2 including the strict
  equality characterization $\beta = \frac{\pi}{4} + \frac{\pi}{2} k$
  (`integral_log_sin_cos_sq_le`, `integral_log_sin_cos_sq_eq_iff`), the Section 3 unit-norm complex
  factor bound (`pi_mul_log_two_le_integral_log_inv_norm_sq`), and the Section 4 cyclotomic sine
  product identity (`sin_nat_mul_eq_pow_mul_prod`, `abs_prod_sin_sub_pi_div_eq`).
- **Main lower bound (`MainTheorem.lean`)**: Proves Theorem 1.1
  $$h_F^{2/n} A_F \ge 2^{1 + r/n} \pi$$
  unconditionally in $\mathbb{R}_{\ge 0}^\infty$
  (`two_rpow_mul_pi_le_formHeight_mul_fundamentalAreaENNReal`) and in $\mathbb{R}$ whenever
  $A_F < \infty$ (`two_rpow_mul_pi_le_formHeight_mul_fundamentalArea`), via the Section 3
  logarithmic bound `log_formHeight_rpow_mul_fundamentalArea_div_pi_ge`. Also establishes finite
  area automatically whenever $r = 0$ (`fundamentalAreaENNReal_ne_top_of_realProjRootCount_eq_zero`)
  or whenever $n \ge 3$ and $D_F \ne 0$
  (`fundamentalAreaENNReal_ne_top_of_binaryFormDiscr_ne_zero`), as well as divergence $A_F = \infty$
  whenever $1 \le n \le 2$ and $r \ge 1$ (`fundamentalAreaENNReal_eq_top_of_le_two_of_pos`).
- **The model family $F_{n, r}$, asymptotics, and open conjectures (`Family.lean`)**: Defines
  `familyForm n r` ($F_{n, r}$) and proves $h_{F_{n, r}} = 2^{(n - r)/2}$, the global attainment of
  the $2\pi$ minimum by $c F_{n, 0}$ and $c (x^2 + y^2)^m$, the Section 4 divergence for
  $n \in \{1, 2\}$ ($r \ge 1$), the exact Beta formula
  $A_{F_{n, r}} = 2^{2(r - 1)/n} B(\frac{1}{2} - \frac{1}{n}, \frac{1}{2})$ for $n \ge 3$
  ($1 \le r \le n$), the unified three-branch formula for $h_{F_{n, r}}^{2/n} A_{F_{n, r}}$, and the
  asymptotic limit $\lim_{n \to \infty} h_{F_{n, n}} A_{F_{n, n}} = 4\pi$. The two open conjectures
  stated in Section 1 — Conjecture 1.2 (`FangMosunovConjecture`) and Bean's Conjecture 1.3
  (`BeanMaximalAreaConjecture`) — are formalized as `Prop` predicates, accompanied by unconditional
  proofs of Conjecture 1.2 for $r = 0$ and for $n \in \{1, 2\}$, positivity of $D_{F_{n, n}}$, and
  the $\mathbb{C}^\times \times \mathrm{GL}_2(\mathbb{R})$ invariance of $|D_F|^{1/(n(n - 1))} A_F$.
  Introductory historical remarks citing Mahler (1933), Stewart–Xiao (2019), and Bean's upper bound
  (1994) serve only as narrative motivation in Section 1 and are not used in any proof in the paper.

## Module Layout

| File | Paper Coverage |
|:--- |:--- |
| `Papers/arxiv_2212_08752/Auxiliary.lean` | Section 1 Equations (2)–(3) (`B(x, y)` and Jensen's inequality), Section 2 Lemmas 2.1 and 2.2, Section 3 complex linear factor integral bound, and Section 4 cyclotomic sine product identity |
| `Papers/arxiv_2212_08752/Defs.lean` | Section 1 binary forms, factorizations, height $h_F$, $\mathbb{R}\mathbb{P}^1$ root multiplicity and count, fundamental region $\mathcal{D}_F$, area $A_F$, polar integral formulas (Equation (4)), scaling laws, $\mathrm{GL}_2(\mathbb{R})$ action, and discriminant $D_F$ |
| `Papers/arxiv_2212_08752/MainTheorem.lean` | Section 3 proof of Theorem 1.1 (Equation (1)), logarithmic lower bound, universal $2\pi$ bound, and sharp area finiteness and divergence criteria |
| `Papers/arxiv_2212_08752/Family.lean` | Section 1 examples ($F_{n, n}$, $F_{n, 0}$, $c(x^2 + y^2)^m$, asymptotic $4\pi$ limit), Section 4 height and Beta area evaluation of $F_{n, r}$ (Equation (5)), Conjecture 1.2, Bean's Conjecture 1.3, and proved special cases |
| `Papers/arxiv_2212_08752.lean` | Paper umbrella module re-exporting all four modules under `namespace Papers.arxiv_2212_08752` |

## Formalization Notes

None.
