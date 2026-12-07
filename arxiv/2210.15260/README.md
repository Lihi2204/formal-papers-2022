# An Algebraic Treatment of the Pastro Polynomials on the Real Line

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2210.15260v1` inside `namespace Papers.arxiv_2210_15260` (`Papers/arxiv_2210_15260.lean`).

## Formalization Notes

**Source**: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi, and Alexei Zhedanov, *An algebraic treatment of the Pastro polynomials on the real line*, `arXiv:2210.15260v1` (<https://arxiv.org/abs/2210.15260>; DOI: <https://doi.org/10.1090/proc/16458>, *Proceedings of the American Mathematical Society*), compiled from `main.tex`.

All counterexamples and joint non-vacuity witnesses below compile over `ℝ` under standard Lean axioms in `Papers/arxiv_2210_15260/Counterexamples.lean` (`namespace Papers.arxiv_2210_15260`) while respecting the paper's standing conventions ($q$ generic and real, $a \ne 0$, $b \ne 0$).

---

### Note 1 — Parameter Non-Degeneracy in the GEVP Characterization and Three-Term Recurrence

- **Compiled location**: Section 3, Proposition 3.1 and Eqs. (3.1)–(3.3), and Section 4.2, Eqs. (4.2)–(4.3) and (4.5)–(4.6), in `arXiv:2210.15260v1`.
- **Note**: Section 2 assumes that $q$ is generic and real and introduces $a, b$ as arbitrary nonzero real parameters. Proposition 3.1 states that for all $n \ge 0$, the monic polynomial solutions of the generalized eigenvalue problem $Y P_n(x) = \lambda_n X P_n(x)$ (Eq. (3.1)) are given by the ${}_2\phi_1$ formula in Eq. (3.2) with $\lambda_n = -b^{-1} q^n$ (Eq. (3.3)), and Section 4.2 states the three-term recurrence in Eq. (4.5) with coefficients in Eq. (4.6). Even when $q$ is generic real (for example $q = 2$, where $(2; 2)_m \ne 0$ for every $m \in \mathbb{N}$) and $a, b \in \mathbb{R} \setminus \{0\}$, discrete resonant loci in $(a, b)$ obstruct existence or uniqueness of monic GEVP solutions and produce vanishing denominators in Eqs. (3.2) and (4.6):
  1. **Non-existence when $(b; q)_n = 0$ and $(a^{-1} b q^{1-n}; q)_n \ne 0$**: At $(q, a, b) = (2, 3, 1)$, no monic degree-$1$ polynomial $p \in \mathbb{R}[X]$ satisfies $Y p = \lambda X p$ for any $\lambda \in \mathbb{R}$. Likewise, at $(q, a, b) = (2, 3, 1/2)$ (where $b \ne 1$ and $b \ne a$ also hold), no monic degree-$2$ polynomial $p \in \mathbb{R}[X]$ satisfies $Y p = \lambda X p$ for any $\lambda \in \mathbb{R}$, and the factor $1 - b q$ in the denominator of $\mu_1^{(1)}, \mu_1^{(2)}$ vanishes while $(b; q)_2 = 0$.
  2. **Non-uniqueness at the resonant locus $(b; q)_n = (a^{-1} b q^{1-n}; q)_n = 0$**: At $(q, a, b) = (2, 1, 1)$, every monic linear polynomial $X + c$ ($c \in \mathbb{R}$) satisfies $Y(X + c) = \lambda_1 X(X + c)$ with $\lambda_1 = -2$, so monic degree-$1$ GEVP solutions are not unique.
- **Compiling real-line counterexamples (`Counterexamples.lean`)**:
  - `qPochhammer_two_self_ne_zero` (verifies $(2; 2)_m \ne 0$ for all $m \in \mathbb{N}$),
  - `not_exists_monic_deg_one_gevp_at_b_eq_one`,
  - `not_exists_monic_deg_two_gevp_at_bq_eq_one`, `qPochhammer_half_two_two_eq_zero`, `three_term_rec_denom_zero_at_bq_eq_one`,
  - `monic_deg_one_gevp_at_a_eq_one_b_eq_one`, `exists_ne_monic_deg_one_gevp_at_a_eq_one_b_eq_one`.
- **Formalization**: `eval_pastroPoly_eq_phi21`, `pastroPoly_gevp`, `pastroPoly_gevp_iff`, `eq_pastroPoly_of_gevp_of_monic`, `opZPoly_pastroPoly`, `opXPoly_pastroPoly`, `opYPoly_pastroPoly` (`PastroPolynomials.lean`), and `pastroPoly_qDifference_eq`, `eval_pastroPoly_qDifference_eq`, `opXPoly_pastroPoly_eq_rec`, `opZPoly_pastroPoly_eq_rec`, `opYPoly_pastroPoly_eq_rec`, `pastroPoly_three_term_rec` (`Bispectrality.lean`) state the exact nonzero parameter and finite-degree $q$-Pochhammer nonvanishing conditions required at degree $n$.

---

### Note 2 — Finite-Grid $b$-Parameter Non-Degeneracy under $a = q^{1-N}$ in Proposition 5.1

- **Compiled location**: Section 5, Proposition 5.1 and Eqs. (5.1)–(5.6), and Subsection 5.2, in `arXiv:2210.15260v1`.
- **Note**: Proposition 5.1 specializes $a = q^{1-N}$ ($N \ge 1$) at generic real $q$ without restricting the nonzero real parameter $b$. At generic real $q = 2$ with $a = q^{1-N} \ne 0$ and $b \ne 0$:
  1. When $(b; q)_{N-1} = 0$ — for instance $(N, q, a, b) = (2, 2, 1/2, 1)$ or $(N, q, a, b) = (3, 2, 1/4, 1/2)$ (with $b \ne 1$ and $b \ne a$) — no monic GEVP polynomial $P_{N-1} \in \mathbb{R}[X]$ exists, and the weight denominator $(b; q)_{N-1}$ in Eq. (5.4) vanishes.
  2. When $b = q$ — for instance $(N, q, a, b) = (2, 2, 1/2, 2)$, where $(b; q)_N = (2; 2)_2 \ne 0$ holds — the explicit degree-$1$ partner formula in Eq. (5.6) has both a vanishing prefactor numerator $(b q^{-1}; q)_1 = 0$ and a vanishing ${}_2\phi_1$ denominator $(b^{-1} q^{2-1}; q)_1 = 0$.
- **Compiling real-line counterexamples (`Counterexamples.lean`)**:
  - `not_exists_monic_deg_one_gevp_at_trunc_b_eq_one`, `qPochhammer_weight_denom_zero_at_b_eq_one`,
  - `not_exists_monic_deg_two_gevp_at_trunc_bq_eq_one`, `qPochhammer_weight_denom_zero_at_trunc_bq_eq_one`,
  - `qPochhammer_partner_denom_zero_at_b_eq_q`, `qPochhammer_partner_prefactor_zero_at_b_eq_q`.
- **Formalization**: `pastro_biorthogonality`, `pastro_biorthogonality_real`, `baxterWeight_pastro_eq_pastroWeight` (`Biorthogonality.lean`), and `gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent`, `gridInner_pastroPoly_pastroPartnerLaurent_eq_zero` (`AdjointOperators.lean`) include the sharp finite-level condition $(b q^{-1}; q)_{N+1} \ne 0$ (which simultaneously excludes $b = q$ and $b = q^{-k}$ for $0 \le k \le N - 1$) alongside $q \ne 0$, $(q; q)_N \ne 0$, and $b \ne 0$. Joint satisfiability on $\mathbb{R}$ is verified at $(N, q, a, b) = (3, 2, 1/4, 1/3)$ in `intended_domain_nonvacuity_witness`.

---

### Note 3 — Upper-Parameter Exponent Sign in the Terminating $q$-Binomial Identity

- **Compiled location**: Section 5.1, Eq. (5.21), in `arXiv:2210.15260v1`.
- **Note**: Eq. (5.21) displays the terminating $q$-binomial identity as ${}_1\phi_0(q^n; -; q, z) = (q^{-n} z; q)_n$ with upper parameter $q^n$ in place of $q^{-n}$ (compare Koekoek, Lesky, and Swarttouw [11, eq. (1.11.2)]). For generic real $q = 1/2$ (`(1/2; 1/2)_m ≠ 0` for all $m \in \mathbb{N}$), $z = 1/4$, and $n = 1$ inside the analytic convergence disk $|q| < 1, |z| < 1$, the convergent series ${}_1\phi_0(q^1; -; q, z) = \sum_{k=0}^\infty z^k = (1 - z)^{-1}$ evaluates to $4/3$, whereas $(q^{-1} z; q)_1 = (1/2; 1/2)_1 = 1/2 \ne 4/3$. With upper parameter $q^{-n}$, the series terminates at degree $n$ and equals $(q^{-n} z; q)_n$, which is the identity used in the paper's subsequent root factorization of $P_N(x)$ and weight normalization $\sum_{s=0}^{N-1} w_s = 1$.
- **Compiling real-line counterexamples (`Counterexamples.lean`)**:
  - `qPochhammer_half_self_ne_zero`,
  - `basicHypergeom_pow_one_eval`, `qPochhammer_inv_half_mul_quarter`, `basicHypergeom_pow_one_ne_qPochhammer`,
  - `basicHypergeom_zpow_neg_one_eval`, `basicHypergeom_zpow_neg_one_eq_qPochhammer`.
- **Formalization**: `sum_qBinomial_terminating` and `basicHypergeom_inv_pow_one_zero` (`Biorthogonality.lean`) formalize the terminating identity ${}_1\phi_0(q^{-n}; -; q, z) = (q^{-n} z; q)_n$, from which `pastroPoly_trunc_eq_prod_qGrid` and `sum_pastroWeight_eq_one` are derived.

## Source & Attribution

- **Title**: *An algebraic treatment of the Pastro polynomials on the real line*
- **Author(s)**: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi, Alexei Zhedanov
- **Copyright**: Copyright © 2023 Vutha Vichhea Chea, Luc Vinet, Meri Zaimi, Alexei Zhedanov (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2210.15260> (`arXiv:2210.15260v1`, `arXiv:2210.15260`); DOI: <https://doi.org/10.1090/proc/16458>; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, propositions, remarks, and algebraic embeddings in Sections 1–6 of `main.tex` (`arXiv:2210.15260v1`) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero external megatheorems** and **zero unproved conjecture hypotheses**.

- **Algebraic generality & real-line specialization**: Core operator, polynomial, Laurent-polynomial, Baxter-quadrature, finite-grid adjoint, and associative-algebra results are proved over an arbitrary field `K` (or commutative ring `R` for abstract algebra presentations and Baxter recurrences) and specialized to `ℝ` (`pastro_biorthogonality_real`, `intended_domain_nonvacuity_witness`).
- **Canonical shared carriers**: Polynomials, Laurent polynomials, $q$-Pochhammer symbols, ${}_r\phi_s$ basic hypergeometric series, Lagrange interpolation, and algebra quotients are stated on upstream `Mathlib`, `TauCeti`, and `PaperLib.Analysis.QCalculus` types (`Polynomial K`, `LaurentPolynomial K`, `TauCeti.qPochhammer`, `QCalculus.basicHypergeom`, `FreeAlgebra`, `RingQuot`).
- **Formalization notes (`## Formalization Notes`)**: Explicit finite-level $q$-Pochhammer non-degeneracy conditions on $(a, b)$ at generic real $q$ in Sections 3–5 and the upper-parameter sign $q^{-n}$ in the terminating $q$-binomial identity Eq. (5.21) are documented with compiling real-line counterexamples in `## Formalization Notes` and `Papers/arxiv_2210_15260/Counterexamples.lean`. In Subsection 6.1, the qualitative representation-theoretic discussion comparing finite-dimensional spectra of $q$-oscillator relations and generic Askey–Wilson algebras is contextual prose rather than a numbered claim; all algebraic definitions, the Askey–Wilson specialization isomorphism (`pastroAskeyWilsonAlgEquiv`), Casimir centrality identities, and $q$-Hahn embeddings of Section 6 are proved in `PastroAlgebra.lean`.

## Module Map

| Module | Paper Section(s) | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2210_15260/OperatorsBase.lean` | §2 | $q$-shift operators $T^\pm$ and $(X, Y, Z)$ on `K → K` and `LaurentPolynomial K`; `evalLaurent` intertwining and $Z = x^{-1} X$. |
| `Papers/arxiv_2210_15260/OperatorsPoly.lean` | §2 | Bidiagonal monomial actions of $(X, Y, Z)$, restriction to `Polynomial K`, and generalized Heun degree bounds. |
| `Papers/arxiv_2210_15260/OperatorCommutators.lean` | §6 | Concrete $q$-commutation relations of $(X, Y, Z)$ and standardized affine rescalings `opXScaled`, `opYScaled`, `opZScaled`. |
| `Papers/arxiv_2210_15260/PastroPolynomials.lean` | §3 | Monic Pastro polynomials $P_n(x; a, b; q)$, ${}_2\phi_1$ bridge (`eval_pastroPoly_eq_phi21`), two-term coefficient recurrence, Proposition 3.1 GEVP characterization (`pastroPoly_gevp_iff`), and $b$-shift contiguity relations via $\mathcal{S}$. |
| `Papers/arxiv_2210_15260/Bispectrality.lean` | §1, §4 | Second-order $q$-difference equation (`eval_pastroPoly_qDifference_eq`), bidiagonal degree-basis actions of $(X, Y, Z)$, three-term Laurent-biorthogonal recurrence (`pastroPoly_three_term_rec`), and degree-index recurrence GEVP (`degOpX_eval_pastroPoly_eq_mul_degOpZ`). |
| `Papers/arxiv_2210_15260/BaxterSystem.lean` | §5.1 | Baxter's polynomial recurrence system (`SatisfiesBaxterRecurrence`), degree-bounded polynomial reflection bridges, partner elimination, induced three-term recurrence, and converse partner construction. |
| `Papers/arxiv_2210_15260/BaxterQuadrature.lean` | §5.1 | Baxter normalization constants (`baxterNorm`), quadrature weights (`baxterWeight`), root simplicity, and Zhedanov's discrete biorthogonality theorem (`baxter_quadrature_biorthogonality`). |
| `Papers/arxiv_2210_15260/PastroPartners.lean` | §5, §5.1 | Finite $q$-grid $x_s = q^{s+1}$, weights $w_s$, norms $h_n$, Remark 5.2 $\mathcal{T}$-invariance (`pastroWeight_transformT`), Baxter coefficients $(\alpha_n, \beta_n)$, closed-form norm matching (`baxterNorm_pastro_eq_pastroNorm`), and ${}_2\phi_1$ Laurent partners $R_n(x)$. |
| `Papers/arxiv_2210_15260/Biorthogonality.lean` | §5, §5.1 (Prop. 5.1) | Baxter recurrence proof for $P_n$, partner identification $R_n(x) = Q_n(x^{-1})$, terminating $q$-binomial theorem (`basicHypergeom_inv_pow_one_zero`), linear factorization and simple roots of $P_N$, weight normalization $\sum_s w_s = 1$, Baxter weight matching, and Proposition 5.1 discrete biorthogonality (`pastro_biorthogonality`, `pastro_biorthogonality_real`). |
| `Papers/arxiv_2210_15260/AdjointOperators.lean` | §5.2 | Weighted grid inner product `gridInner`, adjoint shifts $(T^\pm)^*$ and operators $(X^*, Y^*)$, involution $\tau$, 1D characterization of adjoint GEVP solutions (`adjoint_gevp_iff_exists_smul_tauGrid_pastroPoly`), and operator derivation of $R_n(x_s) = X^* P_n^*(x_s)$ (`gridOpXAdj_scaled_tauGrid_eq_pastroPartnerLaurent`). |
| `Papers/arxiv_2210_15260/PastroAlgebra.lean` | §6, §6.2 | $\mathbb{Z}_3$-symmetric `AskeyWilsonAlgebra`, `PastroAlgebra`, specialization isomorphism `pastroAskeyWilsonAlgEquiv` (`pastroToAskeyWilson`, `askeyWilsonToPastro`), central Casimir element `pastroCasimir_mem_center`, `QHahnAlgebra`, pencil embedding `qHahnToPastroAlgHom`, and operator realization `pastroOperatorRealization`. |
| `Papers/arxiv_2210_15260/Counterexamples.lean` | §3–§6 | Compiling `ℝ` counterexamples for `## Formalization Notes` Notes 1–3 and joint intended-domain non-vacuity witness `intended_domain_nonvacuity_witness` at $(N, q, a, b) = (3, 2, 1/4, 1/3)$. |
