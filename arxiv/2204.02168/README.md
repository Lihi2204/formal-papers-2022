# Formalization of `arXiv:2204.02168v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lionel Ponton, *"A direct proof of the irrationality of $\tan^2(r \pi)$"* (`arXiv:2204.02168v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A direct proof of the irrationality of $\tan^2(r \pi)$*
- **Author(s)**: Lionel Ponton
- **Copyright**: Copyright © 2022 Lionel Ponton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.02168 (`arXiv:2204.02168v1`); arXiv math.HO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization proves every claim and proof step in `main.tex` inside `namespace Papers.arxiv_2204_02168` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Double-angle recursion & 2-adic reduction** ([`DoubleAngle.lean`](Papers/arxiv_2204_02168/DoubleAngle.lean)):
  - `tan_two_mul_sq`: double-angle identity $\tan^2(2\theta) = \frac{4\tan^2\theta}{(1 - \tan^2\theta)^2}$ (equation (1), lines 125–128).
  - `exists_rat_tan_two_pow_mul_sq`: closure of $\mathbb{Q} \setminus \{0, 1\}$ under $x \mapsto \frac{4x}{(1-x)^2}$ (using the irrationality of $\sqrt{2}$).
  - `exists_two_pow_mul_odd_den`: 2-adic reduction $r \mapsto r' = 2^k r$ to an odd denominator $r'.\mathrm{den} = 2m + 1$ with $m \ge 1$ (line 129).
  - `tan_sq_mem_third_three_of_two_pow_mul`: backward preimage induction showing $\tan^2(2^k\theta) \in \{1/3, 3\}$ and $\tan^2\theta \in \mathbb{Q} \setminus \{0, 1\}$ imply $\tan^2\theta \in \{1/3, 3\}$ (using the irrationality of $\sqrt{3}$, line 146).
- **Root-of-unity polynomial & Rational Root Theorem** ([`Polynomial.lean`](Papers/arxiv_2204_02168/Polynomial.lean)):
  - `one_add_I_tan_pow_eq_one_sub`: $(1 + i\tan(2r'\pi))^n = (1 - i\tan(2r'\pi))^n$ (line 132).
  - `oddBinomPoly`, `oddBinomPoly_monic`, `oddBinomPoly_coeff_zero`: monic integer polynomial $Q(X) = \sum_{j=0}^m (-1)^{m+j}\binom{2m+1}{2j+1} X^j \in \mathbb{Z}[X]$ (lines 135–136).
  - `exists_odd_int_tan_two_mul_sq`: Rational Root Theorem deduction that $s = \tan^2(2r'\pi)$ is an odd integer dividing $(-1)^m(2m + 1)$ (line 137).
  - `quad_eq_of_double_sq`, `tan_two_mul_sq_eq_sqrt_expr`, `tan_sq_mem_third_three_of_odd_den`: quadratic equation $(E_u)$, radical formula $s = \frac{u + 2 + 2\sqrt{u+1}}{u}$ (equation (2)), Rational Root Theorem on $X^2 - (u+1)$, and parity/divisibility deduction $k = 2$, $s = 3$, and $\tan^2(r'\pi) \in \{1/3, 3\}$ (lines 139–146).
- **Main irrationality theorems & corollaries** ([`Main.lean`](Papers/arxiv_2204_02168/Main.lean)):
  - `tan_zero_sq`, `tan_pi_div_four_sq`, `tan_pi_div_six_sq`, `tan_pi_div_three_sq`: exceptional rational values $0, 1, 1/3, 3$ (line 148).
  - `irrational_tan_rat_mul_pi_sq` and `irrational_tan_rat_mul_pi_sq_of_not_int_two_mul`: irrationality of $\tan^2(r\pi)$ for $r \in \mathbb{Q}$ ($r.\mathrm{den} \neq 2$) outside $\{0, 1, 1/3, 3\}$ (lines 110 and 148).
  - `irrational_tan_rat_mul_pi`: corollary for $\tan(r\pi)$ outside $\{-1, 0, 1\}$ (line 150).
  - `irrational_cos_rat_mul_pi_sq` and `irrational_cos_rat_mul_pi`: corollaries for $\cos^2(r\pi)$ outside $\{0, 1, 1/2, 1/4, 3/4\}$ and $\cos(r\pi)$ outside $\{0, \pm 1, \pm 1/2\}$ for all $r \in \mathbb{Q}$ (line 150).
  - `irrational_tan_pi_div_eight_sq`: explicit non-vacuity witness at $r = 1/8$.
- **Umbrella export** ([`../arxiv-2204.02168.lean`](Papers/arxiv_2204_02168/)): re-exports all three modules.
