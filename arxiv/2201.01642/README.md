# Formalization of `arXiv:2201.01642` (`arXiv:2201.01642v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dazhao Tang, *"A conjecture of Baruah and Begum on the smallest parts function of restricted overpartitions"* (`arXiv:2201.01642v1`, *The Ramanujan Journal* **59** (2022), 1169–1188, DOI `10.1007/s11139-022-00600-5`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the minor typographical discrepancies identified during the Lean 4 formalization of Dazhao Tang, *"A conjecture of Baruah and Begum on the smallest parts function of restricted overpartitions"*, `arXiv:2201.01642v1` (`main.tex`), together with verified counterexamples in [Errata.lean](Papers/arxiv_2201_01642/Errata.lean) and [FiveAdicOrders.lean](Papers/arxiv_2201_01642/FiveAdicOrders.lean) and the amended statements proved in the formalization.

---

### 1. Index $q^n$ vs. $q^{2n+1}$ in Wang's Generating Function (Section 1, line 129)

- **Source location**: `main.tex`, Section 1, line 129 (`arXiv:2201.01642v1`).
- **Note**: The paper quotes Wang's generating function (Wang, 2017) as
  $$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(n)\, q^n = \frac{E(q^2)^9}{E(q)^6},$$
  omitting the odd-index progression $2n+1$ in the argument of $\overline{\mathrm{spt}}_\omega$. At $n = 0$, $\overline{\mathrm{spt}}_\omega(0) = 0$ whereas $[q^0]\, E(q^2)^9 E(q)^{-6} = 1$.
- **Verified Lean counterexample**: `Papers.arxiv_2201_01642.wang_printed_generating_function_counterexample` in [Errata.lean](Papers/arxiv_2201_01642/Errata.lean) proves `coeff 0 (sptOmegaSeries ℤ) ≠ coeff 0 (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 9 * Ring.inverse (pentagonalSeries ℤ) ^ 6)`.
- **Formalized statement**: `Papers.arxiv_2201_01642.dissect_two_one_sptOmegaSeries` in [ModularRelations.lean](Papers/arxiv_2201_01642/ModularRelations.lean) proves the odd-index generating function
  $$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2n+1)\, X^n = E(X^2)^9 E(X)^{-6}$$
  over every commutative ring `R`.

---

### 2. Exponents in Eq. (2.1) (Section 2, lines 245–246)

- **Source location**: `main.tex`, Section 2, Eq. (2.1), lines 245–246 (`arXiv:2201.01642v1`).
- **Note**: In Eq. (2.1), the $\xi^4$ coefficient is printed as
  $$\left(205X + 4300X^2 + 34000X^3 + 120000X^4 + 160000X^6\right)\xi^4$$
  (with $X^6$ instead of $X^5$) and the $\xi^3$ coefficient is printed as
  $$\left(215X + 4475X + 35000X^3 + 122000X^4 + 160000X^5\right)\xi^3$$
  (with $4475X$ instead of $4475X^2$). The intended exponents $160000\xi^5$ and $4475\xi^2$ appear immediately afterward in Eq. (2.2) (lines 254–255) and in Eq. (1.8) (lines 216–217). Substituting $\xi(X) = X + O(X^2)$ and $Y = \xi(X^5) = X^5 + O(X^{10})$ into the printed left-hand side of Eq. (2.1) leaves a nonzero coefficient $-4475$ at $[X^8]$.
- **Verified Lean counterexample**: `Papers.arxiv_2201_01642.modular_eq_ch_printed_counterexample` in [Errata.lean](Papers/arxiv_2201_01642/Errata.lean) proves on `ℤ⟦X⟧` that the $[X^8]$ coefficient of the printed left-hand side of Eq. (2.1) is nonzero (`-4475 ≠ 0`).
- **Formalized statement**: `Papers.arxiv_2201_01642.tangXi_modular_eq` in [ModularEquationCH.lean](Papers/arxiv_2201_01642/ModularEquationCH.lean) proves the Chern–Hirschhorn modular equation (with `160000 * Y ^ 5` in the $\xi^4$ coefficient and `4475 * Y ^ 2` in the $\xi^3$ coefficient) over every commutative ring `R`, and `Papers.arxiv_2201_01642.dissect_five_two_mul_tangXi_pow_rec` derives the recurrence Eqs. (2.2)/(2.8) from it.

---

### 3. Printed $-C x^5$ vs. $-E x^5$ in Proof of Theorem 1.2 (Section 3, line 390)

- **Source location**: `main.tex`, Section 3, line 390 (`arXiv:2201.01642v1`).
- **Note**: On line 390, the display begins with $\left(1 - A x - B x^2 - C x^3 - D x^4 - C x^5\right) G$, printing $-C x^5$ instead of $-E x^5$ (whereas the very next line 393 expands the $x^{i+5}$ sum correctly with $-E$). With $-C x^5$, the coefficient of $x^6 y^2$ in $\left(1 - A x - B x^2 - C x^3 - D x^4 - C x^5\right) \sum_{i,j \ge 1} \alpha_{i,j} x^i y^j$ equals $84 \ne 0$, whereas $N_\alpha(x, y)$ has $x$-degree $5$.
- **Verified Lean counterexample**: `Papers.arxiv_2201_01642.tangDenom_typo_mul_tangAlphaGenFun_ne_tangNumAlpha` in [FiveAdicOrders.lean](Papers/arxiv_2201_01642/FiveAdicOrders.lean) proves on `MvPowerSeries (Fin 2) ℤ` that the $x^6 y^2$ coefficient is $84$ and the product differs from `tangNumAlpha`.
- **Formalized statement**: `Papers.arxiv_2201_01642.tangAlphaGenFun_mul_tangDenom` and `Papers.arxiv_2201_01642.tangAlphaGenFun_eq_tangNumAlpha_mul_inverse` in [FiveAdicOrders.lean](Papers/arxiv_2201_01642/FiveAdicOrders.lean) prove the numerator and rational generating-function identities with `-E * x ^ 5` (`tangDenom`).

---

### 4. Printed $+ 3$ vs. $+ 4$ in Proof of Lemma 4.1 (Section 4, line 432)

- **Source location**: `main.tex`, Section 4, line 432 (`arXiv:2201.01642v1`).
- **Note**: In the inductive check for the $(r, k) = (2, 5)$ term $c_{2,5} \alpha_{i-2, j-5}$ ($c_{2,5} = 160000$, $\nu(160000) = 4$), line 432 writes
  $$\nu(\alpha_{i-2, j-5}) + 4 \ge \left\lfloor \frac{5(j-5) - (i-2) - 1}{6} \right\rfloor + 3 \ge \left\lfloor \frac{5j - i - 1}{6} \right\rfloor,$$
  replacing $+ 4$ by $+ 3$ in the middle expression. At $(i, j) = (6, 7)$, $\lfloor (5(7-5) - (6-2) - 1)/6 \rfloor + 3 = 3 < 4 = \lfloor (35 - 6 - 1)/6 \rfloor$.
- **Verified Lean counterexample**: `Papers.arxiv_2201_01642.exists_ediv_six_gt_sub_five_sub_two_add_three` in [FiveAdicOrders.lean](Papers/arxiv_2201_01642/FiveAdicOrders.lean) exhibits $(i, j) = (6, 7)$ violating the middle inequality with $+ 3$.
- **Formalized statement**: `Papers.arxiv_2201_01642.ediv_six_le_sub_five_sub_two_add_four` and `Papers.arxiv_2201_01642.le_padicValFive_tangAlpha` in [FiveAdicOrders.lean](Papers/arxiv_2201_01642/FiveAdicOrders.lean) prove the inequality with $+ 4 = \nu(c_{2,5})$ and complete Lemma 4.1 (Eqs. (4.1) and (4.2)).

## Source & Attribution

- **Title**: *A conjecture of Baruah and Begum on the smallest parts function of restricted overpartitions*
- **Author(s)**: Dazhao Tang
- **Copyright**: Copyright © 2022 Dazhao Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01642 (`arXiv:2201.01642v1`); DOI: https://doi.org/10.1007/s11139-022-00600-5; The Ramanujan Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, lemmas, theorems, corollaries, and proofs of `arXiv:2201.01642v1` in `namespace Papers.arxiv_2201_01642`:
  - The Andrews–Dixit–Schultz–Yee (ADSY) restricted overpartition smallest-parts function $\overline{\mathrm{spt}}_\omega(n)$ and its generating function.
  - Wang's odd-index generating function $\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2n+1)\, q^n = E(q^2)^9 / E(q)^6$.
  - Tang's modular eta-quotients $\gamma, \delta, \xi$, the Chern–Hirschhorn modular equation Eq. (2.1) and linear recurrence Eqs. (2.2)/(2.8) for $\mathrm{dissect}\; 5\; r\; (f \cdot \xi^i)$, and the initial dissection relations Eqs. (3.2) and (3.4) together with Baruah and Begum's generating functions Eqs. (1.1) and (1.2).
  - **Theorem 1.2**: the inductive generating-function families Eqs. (1.3) and (1.4) for $\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2 \cdot 5^m n + 5^m)\, q^n$ together with the rational transition generating functions Eqs. (1.6), (1.7), and (1.8), and the $5$-adic valuation bounds of Section 4 (Lemma 4.1, Eqs. (4.1)–(4.2), and Theorem 4.2, Eqs. (4.3)–(4.6)).
  - **Corollary 1.3** establishing **Conjecture 1.1**: both the internal congruence family Eq. (1.9) modulo $5^\ell$ and the vanishing congruence families Eq. (1.10) modulo $5^{2\ell}$ for $5^{2\ell}(10n+3)$ and $5^{2\ell}(10n+7)$.
- **Formalization notes**: Four minor typographical discrepancies in the compiled source `arXiv:2201.01642v1` (line 129, Eq. (2.1) at lines 245–246, line 390, and line 432) are documented with verified Lean counterexamples in `## Formalization Notes`.

## Module Map

| Module | Paper Section / Equations | Key Declarations |
|:--- |:--- |:--- |
| [SptOmega.lean](Papers/arxiv_2201_01642/SptOmega.lean) | Section 1 (ADSY restricted overpartitions & $\overline{\mathrm{spt}}_\omega(n)$) | `spt`, `IsOmegaOverpartition`, `omegaOverpartitions`, `sptOmega`, `sptOmegaSeries`, `hasSum_adsyTerm_sptOmegaSeries` |
| [JacobiOddDivisor.lean](Papers/arxiv_2201_01642/JacobiOddDivisor.lean) | Section 1 (Jacobi odd-divisor series & theta identities) | `oddDivisorSeries`, `ramanujanPsi_pow_four_eq_oddDivisorSeries`, `oddDivisorSeries_mul_expand_two_div_pentagonal_sq` |
| [BaileySpt.lean](Papers/arxiv_2201_01642/BaileySpt.lean) | Section 1 (Bailey pair & $2$-dissection of the ADSY series) | `baileySptSeries`, `dissect_two_one_baileySptSeries` |
| [PentagonalDissection.lean](Papers/arxiv_2201_01642/PentagonalDissection.lean) | Section 2 & Section 5 (Euler pentagonal $5$-dissection & Rogers–Ramanujan $R(X)$) | `rogersRamanujan`, `rogersRamanujanFive`, `pentagonalSeries_eq_expand_twentyFive_mul` |
| [FiveAdicOrders.lean](Papers/arxiv_2201_01642/FiveAdicOrders.lean) | Section 3 & Section 4 (Eqs. (1.6)–(1.8), Lemma 4.1 & Theorem 4.2) | `tangAlpha`, `tangBeta`, `tangCoeffVec`, `tangAlphaGenFun_eq_tangNumAlpha_mul_inverse`, `tangBetaGenFun_eq_tangNumBeta_mul_inverse`, `le_padicValFive_tangAlpha`, `le_padicValFive_tangBeta`, `five_pow_dvd_tangCoeffVec_odd`, `five_pow_dvd_tangCoeffVec_even` |
| [ModularRelations.lean](Papers/arxiv_2201_01642/ModularRelations.lean) | Section 1 & Section 2 (Wang's generating function, Eq. (1.5), $5$-norm of $E(X)$) | `dissect_two_one_sptOmegaSeries`, `tangGamma`, `tangDelta`, `tangXi`, `pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six`, `tangGamma_eq_expand_five_mul`, `tangDelta_eq_expand_five_mul` |
| [ModularEquations.lean](Papers/arxiv_2201_01642/ModularEquations.lean) | Section 2 (Rogers–Ramanujan modular equations & $\psi(X)^2 - X\psi(X^5)^2$) | `rogersRamanujan_two_sub_sq`, `ramanujanPsi_sq_sub_X_mul_expand_five` |
| [BerndtThetaIdentities.lean](Papers/arxiv_2201_01642/BerndtThetaIdentities.lean) | Section 2 (Berndt's theta-function identities for $1 + 4\xi$ and $1 + 5\xi$) | `rescale_neg_one_ramanujanPhi_sq_sub_expand_five`, `one_add_four_mul_tangXi`, `one_add_five_mul_tangXi` |
| [ModularPolynomials.lean](Papers/arxiv_2201_01642/ModularPolynomials.lean) | Section 2 (Bivariate polynomial dissection bridge & rational formula for $\xi$) | `Poly1`, `Poly2`, `dissectPoly2`, `dissect_five_poly_mul_eval`, `tangXi_eq_rogersRamanujan_quot` |
| [KroneckerBounds.lean](Papers/arxiv_2201_01642/KroneckerBounds.lean) | Section 2 (Coefficient $\ell^1$-norm bounds & Kronecker uniqueness principle) | `intPow`, `Poly1.eval_eq_zero_of_eval_pos`, `Poly2.eval_eq_zero_of_kronecker` |
| [KroneckerPoly.lean](Papers/arxiv_2201_01642/KroneckerPoly.lean) | Section 2 (Weighted $5$-tuple dissection evaluator & `kroneckerCheck`) | `WTup5`, `UniExpr`, `BivExpr`, `evalHomRing`, `kroneckerCheck`, `BivExpr.eval_eq_of_kroneckerCheck` |
| [ModularEquationPoly.lean](Papers/arxiv_2201_01642/ModularEquationPoly.lean) | Section 2 (Newton power-sum polynomial identities & Vieta relation) | `poly2_id_m1`, `poly2_id_m2`, `poly2_id_m3`, `poly2_id_m4`, `vieta_fifth_from_power_sums` |
| [ModularEquationCH.lean](Papers/arxiv_2201_01642/ModularEquationCH.lean) | Section 2 (Eqs. (2.1), (2.2), (2.8)) | `tangXi_modular_eq`, `dissect_five_mul_tangXi_pow_rec`, `dissect_five_zero_mul_tangXi_pow_rec`, `dissect_five_two_mul_tangXi_pow_rec` |
| [InitialRelationsPoly.lean](Papers/arxiv_2201_01642/InitialRelationsPoly.lean) | Section 1 & Section 2 (Kronecker certificates for initial dissections & Eq. (1.1)) | `polyAlphaInit`, `polyBetaInit`, `polyBB1`, `polyBB2`, `alpha_init_poly_id`, `beta_init_poly_id`, `bb1_poly_id` |
| [InitialRelations.lean](Papers/arxiv_2201_01642/InitialRelations.lean) | Section 1, Section 2 & Section 3 (Eqs. (3.2), (3.4), (1.1), (1.2)) | `dissect_five_two_tangGamma_mul_tangXi_pow_lt_five`, `dissect_five_two_tangDelta_mul_tangXi_pow_lt_five`, `dissect_five_two_tangGamma_mul_tangXi_pow`, `dissect_five_two_tangDelta_mul_tangXi_pow`, `dissect_ten_five_sptOmegaSeries`, `dissect_fifty_twentyFive_sptOmegaSeries` |
| [MainTheorems.lean](Papers/arxiv_2201_01642/MainTheorems.lean) | Section 1, Section 3, Section 4 & Section 5 (Theorem 1.2, Conjecture 1.1, Corollary 1.3) | `tang_generating_function_odd`, `tang_generating_function_even`, `tang_main_theorem`, `BaruahBegumConjecture`, `sptOmega_mod_five_pow_two_mul_three`, `sptOmega_mod_five_pow_two_mul_seven`, `sptOmega_internal_congruence`, `baruah_begum_conjecture_holds` |
| [Errata.lean](Papers/arxiv_2201_01642/Errata.lean) | Section 1 (line 129) & Section 2 (Eq. (2.1), lines 245–246) | `wang_printed_generating_function_counterexample`, `modular_eq_ch_printed_counterexample` |
| [../arxiv_2201_01642.lean](Papers/arxiv_2201_01642/) | Top-level barrel export | Re-exports all seventeen leaf modules above |
