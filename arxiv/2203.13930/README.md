# Formalization of `arXiv:2203.13930v2`: Elementary Proof of the Rationality of $\zeta(2n)/\pi^{2n}$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

All formalizable definitions, formulas, and theorem statements in Tom Moshaiov, *"An elementary proof of the rationality of $\zeta(2n)/\pi^{2n}$"* (`arXiv:2203.13930v2`, `main.tex`), hold as stated and have been formalized without modification in `Papers.arxiv_2203_13930`.

## Source & Attribution

- **Paper**: Tom Moshaiov, *"An elementary proof of the rationality of $\zeta(2n)/\pi^{2n}$"*
- **arXiv E-print**: `arXiv:2203.13930v2` (<https://arxiv.org/abs/2203.13930>, `math.GM`, submitted 2022-03-25)
- **Copyright**: Copyright © 2022 Tom Moshaiov (the original author)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; full legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>). The source material is provided without warranties; see the CC BY 4.0 legal code for terms and disclaimers.
- **Modifications & Non-Endorsement**: This Lean 4 formalization is an AI-generated adapted work translating the mathematical definitions, lemmas, and proofs of `arXiv:2203.13930v2` into Lean 4. No endorsement by the original author is implied.

## Scope

All results in `Papers.arxiv_2203_13930` are formalized completely and unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. The formalization uses canonical `Mathlib` carriers directly (`riemannZeta`, `Real.cot`, `Real.sin`, `Real.pi`, `MvPolynomial.esymm`, `MvPolynomial.psum`, `descPochhammer`, `Polynomial`).

## Structure & Source Correspondence

| Source item (`main.tex`) | Lean 4 declaration (`Papers.arxiv_2203_13930`) | Module |
|:--- |:--- |:--- |
| Definition of power sums $f_r$ and elementary symmetric polynomials $e_r$ (lines 46–47) | `psumEval`, `esymmEval`, `esymmEval_eq_prod_X_add_C_coeff`, `prod_X_add_C_eq_sum_esymmEval` | `SymmetricPolynomials.lean` |
| Newton–Girard formula (line 50) | `psumEval_eq_newtonGirard` | `SymmetricPolynomials.lean` |
| Binomial shift identity $e_k(t_1+1,\dots,t_n+1) = \sum_{\ell=0}^k \binom{n-\ell}{k-\ell} e_\ell(t_1,\dots,t_n)$ (line 64) | `esymmEval_add_one` | `SymmetricPolynomials.lean` |
| Factorization $f(z) = \frac{1}{2}((z+1)^{2n}+(z-1)^{2n}) = \prod_{\ell=1}^n (z^2 + \cot^2(\frac{2\ell-1}{4n}\pi))$ (lines 53–55) | `evenBinomPoly`, `two_mul_evenBinomPoly_eval`, `evenBinomPoly_eq_prod_quadratic` | `CotangentFactorization.lean` |
| Evaluation $\tilde{P}_k(n) = e_k(\cot^2(\frac{1}{4n}\pi), \dots, \cot^2(\frac{2n-1}{4n}\pi)) = \binom{2n}{2k}$ (line 56) | `esymmEval_cotNodeSq` | `CotangentFactorization.lean` |
| Definition of $(a_k)_{k \ge 1}$ with $a_1 = 2$ (lines 33–35) | `zetaCoeffRat`, `zetaCoeff`, `zetaCoeff_eq`, `zetaCoeffRat_one`, `zetaCoeff_pos` | `PolynomialAsymptotics.lean` |
| **Theorem (i)**: $P_k(n) = \sum_{\ell=1}^n \cot^{2k}(\frac{2\ell-1}{4n}\pi)$ is a polynomial of degree $2k$ with leading coefficient $a_k$ (line 37) | `cotPowerSum`, `cotPowerSumPoly`, `cotPowerSum_eq_poly`, `tendsto_cotPowerSum_div_pow` | `PolynomialAsymptotics.lean` |
| **Theorem (ii)**: $Q_k(n) = \sum_{\ell=1}^n \sin^{-2k}(\frac{2\ell-1}{4n}\pi)$ is a polynomial of degree $2k$ with leading coefficient $a_k$ (line 38) | `sinInvPowerSum`, `sinInvPowerSumPoly`, `sinInvPowerSum_eq_poly`, `tendsto_sinInvPowerSum_div_pow` | `PolynomialAsymptotics.lean` |
| Trigonometric squeeze $P_k(n) < \sum_{\ell=1}^n (\frac{4n}{(2\ell-1)\pi})^{2k} < Q_k(n)$ and odd zeta sum (lines 69–74) | `cot_pow_lt_inv_pow_lt_sin_inv_pow`, `cotPowerSum_lt_odd_sum_lt_sinInvPowerSum`, `tsum_odd_inv_pow` | `ZetaEvenValues.lean` |
| **Theorem (iii)**: $\zeta(2k) = \frac{\pi^{2k}}{4^{2k} - 4^k} a_k$ for all $k \ge 1$ (line 39) | `riemannZeta_two_mul_eq`, `riemannZeta_two_mul_eq'` | `ZetaEvenValues.lean` |
| Rationality of $\zeta(2k)/\pi^{2k}$ (Introduction, lines 24–25) | `riemannZeta_two_mul_div_pi_pow_rational` | `ZetaEvenValues.lean` |
| Recursive formula for $\zeta(2k)$ (Introduction, line 28) | `riemannZeta_two_mul_recurrence` | `ZetaEvenValues.lean` |
| Special evaluations $\zeta(2) = \pi^2/6$ and $\zeta(4) = \pi^4/90$ | `riemannZeta_two_eq`, `riemannZeta_four_eq` | `ZetaEvenValues.lean` |
