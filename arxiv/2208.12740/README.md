# Blending-Type Approximations by Kantorovich Variant of $\alpha$-Schurer Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the univariate and bivariate blending-type Kantorovich $\alpha$-Schurer operators and their approximation properties, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

All citations below refer to the compiled LaTeX source `Schurer_stancu_operators.tex` of `arXiv:2208.12740v1`. Each discrepancy is accompanied by compiling Lean 4 counterexamples on genuine carriers in `Papers/arxiv_2208_12740/Errata.lean` and the corresponding amended theorem in the main formalization modules.

### 1. Blending Parameter Range for Positivity (Section 1 vs. Abstract)

- **Source location**: `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`), Abstract (L159), Section 1 (L174), equation (1.4) (L179–182), and the unnumbered Schurer-shifted basis display following (1.7) (L205–209).
- **Note**: Whereas the abstract specifies the blending parameter range $\alpha \in [0, 1]$, Section 1 writes $\lambda \in [-1, 1]$ while stating that the operators built from the blending basis $p_{m,i}^\lambda$ ((1.4) and the shifted basis display following (1.7)) are linear positive operators. For negative $\lambda \in [-1, 0)$, the basis polynomials can take negative values on $(0, 1)$, so neither $T_{m,\lambda}$ nor $K_{m,q,\lambda}^\rho$ is positive on $[-1, 0)$.
- **Counterexamples (`Papers/arxiv_2208_12740/Errata.lean`)**:
  - `alphaSchurerBasis_neg_at_neg_one`: for $m = 2$, $q = 1$, $\lambda = -1 \in [-1, 1]$, and $y = 1/10 \in (0, 1)$, $p_{2,1,1}^{-1}(1/10) = -63/1000 < 0$.
  - `schurerKantorovichOp_not_positive_neg_lambda`: for the nonnegative continuous function $f(s) = \max(0, 1/6 - |s - 1/2|)$, $K_{2,1,-1}^1(f; 1/10) = -21/4000 < 0$.
  - `chenOp_not_positive_neg_lambda`: for the nonnegative continuous function $g(s) = \max(0, 1/2 - |s - 1/2|)$, $T_{2,-1}(g; 1/2) = -1/4 < 0$.
- **Amended statements**: `alphaSchurerBasis_nonneg`, `schurerKantorovichPosMap` (`Papers/arxiv_2208_12740/Defs.lean`), and `bivariateSchurerKantorovichPosMap` (`Papers/arxiv_2208_12740/BivariateMoments.lean`), stated for $\lambda, \lambda_1, \lambda_2 \in [0, 1]$.

### 2. Printed Raw Moment Formulas for $K_{n,\lambda}^\rho$ (Section 2, Lemma 2.3)

- **Source location**: `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`), Section 2, Lemma 2.3 (L237–249).
- **Note**: The printed expressions for $K_{n,\lambda}^\rho(e_1; u)$ and $K_{n,\lambda}^\rho(e_2; u)$ in Lemma 2.3 omit the Schurer shift $q$ and carry coefficients that do not match the operator (1.7) (for instance, at $n = 2$, $q = 1$, $\lambda = 1/2$, $\rho = 1$, $u = 1/2$, the operator evaluates to $K(e_1; 1/2) = 2/3$ and $K(e_2; 1/2) = 61/108$, whereas the printed formulas give $1/2$ and $115/108$).
- **Counterexamples (`Papers/arxiv_2208_12740/Errata.lean`)**: `printed_univariate_e1_ne`, `printed_univariate_e2_ne`.
- **Amended statements (`Papers/arxiv_2208_12740/Moments.lean`)**: `schurerKantorovichOp_e1` and `schurerKantorovichOp_e2`, which also specialize identically to Lemma 2.2 when $\rho = 1$ and $q = \nu$.

### 3. Printed Central Moment Formulas for $K_{n,\lambda}^\rho$ (Section 2, Lemma 2.4)

- **Source location**: `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`), Section 2, Lemma 2.4 (L250–262).
- **Note**: The printed first and second central moments in Lemma 2.4 inherit the Section 2 raw-moment discrepancies of Lemma 2.3 (and also omit the factor of $1/2$ in the constant term of the first central moment relative to Lemma 2.3). At $n = 2$, $q = 1$, $\lambda = 1/2$, $\rho = 1$, $u = 1/2$, the actual first central moment is $1/6$ while the printed formula in Lemma 2.4 gives $1/3$, and the second central moment likewise differs from the printed expression.
- **Counterexamples (`Papers/arxiv_2208_12740/Errata.lean`)**: `printed_univariate_central1_ne`, `printed_univariate_central2_ne`.
- **Amended statements (`Papers/arxiv_2208_12740/Moments.lean`)**: `schurerKantorovichOp_centralMoment_one`, `schurerKantorovichOp_centralMoment_two`, together with the sum-of-squares decomposition `schurerKantorovichOp_centralMoment_two_eq_sos`, strict positivity `schurerKantorovichOp_centralMoment_two_pos`, and uniform $O(n^{-1})$ bound `schurerKantorovichOp_centralMoment_two_le` on $[0, 1]$.

### 4. Evaluation Domain $[0, 1 + q]$ / $\mathcal{I}^2$ vs. $[0, 1]$ / $[0, 1]^2$ for Positivity and Convergence (Sections 3–5 & 7, Theorems 3.1, 3.3, 4.1, 5.1, 7.1)

- **Source location**: `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`), Section 3 (Theorem 3.1 at L278–288, Theorem 3.3 at L336–351), Section 4 (Theorem 4.1 at L361–391), Section 5 (Theorem 5.1 at L403–428), and Section 7 (Theorem 7.1 at L644–666).
- **Note**: While the sampling nodes $(i + t^\rho)/(n + 1)$ cover $[0, 1 + q]$ (so the input function $f$ or $g$ must be defined on $[0, 1 + q]$ or $[0, 1 + q_1] \times [0, 1 + q_2]$), the blending basis polynomials $p_{n,q,i}^\lambda(u)$ contain factors $(1 - u)^{n+q-i}$ that alternate in sign and grow exponentially for $u > 1$. Consequently, on $(1, 1 + q]$ and $\mathcal{I}^2 \setminus [0, 1]^2$:
  1. $K_{n,q,\lambda}^\rho$ and $K_{m_1,m_2,q_1,q_2}^{\rho,\lambda_1,\lambda_2}$ fail to be positive operators;
  2. the second central moments become strictly negative, so the modulus scale $\delta = \sqrt{K_{n,q,\lambda}^\rho(\psi_u^2; u)}$ in Theorem 3.3, the fractional power $(\eta_n^*(u)/(k_1 u + k_2 u^2))^{\gamma/2}$ in Theorem 4.1, and the partial-modulus / Lipschitz scales $\delta_{n_1,y_1}, \delta_{n_2,y_2}$ in Theorems 7.1 and 7.2 are not real-valued;
  3. for bounded continuous functions in $C[0, 1 + q] \cap C_{1+u^2}^0$ (and bounded continuous functions on $[0, 1 + q_1] \times [0, 1 + q_2]$), the operator values can diverge exponentially to $+\infty$ outside $[0, 1]$ / $[0, 1]^2$, violating uniform convergence (Theorem 3.1), weighted-norm convergence (Theorem 5.1), the univariate $2\omega$ estimate (Theorem 3.3), and the bivariate $2(\omega_1 + \omega_2)$ estimate (Theorem 7.1).
  (Figures 1–3 and Table 1 in the paper likewise evaluate the operators exclusively on $[0, 1]$ and $[0, 1]^2$.)
- **Counterexamples (`Papers/arxiv_2208_12740/Errata.lean`)**:
  - `schurerKantorovichOp_not_positive_above_one`: nonnegative continuous $f(s) = \max(0, 1/6 - |s - 5/6|)$ gives $K_{2,1,1}^1(f; 2) = -1 < 0$.
  - `schurerKantorovichOp_centralMoment_two_neg_above_one`: $K_{m,1,1}^1((s - 3/2)^2; 3/2) < 0$ for every $m \ge 1$.
  - `univariateDivWitness_admissible`, `schurerKantorovichOp_univariateDivWitness_at_two`, `not_tendsto_schurerKantorovichOp_at_two`, `not_tendsto_weightedNorm_on_Icc_add`, `schurerKantorovichOp_two_modulus_fails_at_two`: for the bounded continuous function $f(s) = \max(0, \min(s, 2) - 1)$ (satisfying $\lim_{u \to \infty} f(u)/(1 + u^2) = 0$), $K_{n,1,\lambda}^\rho(f; 2) = 2^n(1 + \lambda)/((\rho + 1)(n + 1)) \to +\infty$ for every $\lambda \in [0, 1]$ and $\rho > 0$, violating Theorems 3.1, 5.1, and 3.3 (for every $\delta \in \mathbb{R}$).
  - `bivariateSchurerKantorovichOp_two_partialModuli_fails_on_I2`: for the bounded continuous function $g(t, s) = \frac{\max(0, \min(t, 2) - 1)\max(0, \min(s, 2) - 1)}{(1 + t)(1 + s)}$ on $[0, 2]^2$, the error at $(3/2, 3/2) \in \mathcal{I}^2 = [0, 2)^2$ eventually exceeds $2(\omega_1(g; \delta_1) + \omega_2(g; \delta_2))$ for every $\delta_1, \delta_2 \in \mathbb{R}$, giving a counterexample to Theorem 7.1 on $\mathcal{I}^2$.
- **Amended statements (`Papers/arxiv_2208_12740/UnivariateApprox.lean`, `Papers/arxiv_2208_12740/BivariateApprox.lean`)**: `tendsto_schurerKantorovichPosMap`, `tendstoUniformlyOn_schurerKantorovichOp`, `schurerKantorovichPosMap_error_le_two_modulus`, `schurerKantorovichPosMap_ozarslanLip_bound`, `tendsto_weightedNorm_schurerKantorovichPosMap`, and `bivariateSchurerKantorovichPosMap_error_le_two_partialModuli` on the valid evaluation domains $[0, 1]$, $(0, 1]$ (for Theorem 4.1), and $[0, 1]^2$.

### 5. Printed Bivariate Raw and Central Moments (Section 6, Lemmas 6.1 and 6.2)

- **Source location**: `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`), Section 6, Lemma 6.1 (L489–518) and Lemma 6.2 (L519–549).
- **Note**: The printed bivariate raw and central moments in Lemmas 6.1 and 6.2 inherit the Section 2 univariate moment discrepancies, omit grouping parentheses around the two factors in $e_{1,1}$ (Lemma 6.1) and $\eta_{1,1}$ (Lemma 6.2), and mix first-coordinate indices ($m_1, \lambda_1$) into second-coordinate formulas ($e_{0,1}$, $\eta_{0,1}$, $\eta_{0,2}$).
- **Counterexamples (`Papers/arxiv_2208_12740/Errata.lean`)**: `printed_bivariate_raw_moments_ne`, `printed_bivariate_central_moments_ne` at $m_1 = 2$, $m_2 = 3$, $q_1 = q_2 = 1$, $\lambda_1 = 1/2$, $\lambda_2 = 1/3$, $\rho = 1$, $y_1 = y_2 = 1/2$.
- **Amended statements (`Papers/arxiv_2208_12740/BivariateMoments.lean`)**: `bivariateSchurerKantorovichOp_e00`, `e10`, `e01`, `e11`, `e20`, `e02` and `bivariateSchurerKantorovichOp_eta00`, `eta10`, `eta01`, `eta11`, `eta20`, `eta02`.

### 6. Exponent Range and Domain in the Bivariate Lipschitz Theorem (Section 7, Theorem 7.2)

- **Source location**: `Schurer_stancu_operators.tex` (`arXiv:2208.12740v1`), Section 7, Theorem 7.2 and its proof (L670–746).
- **Note**: The text states the bivariate weighted Lipschitz space $\mathcal{L}_{\tau,\tau}(E \times E)$ and Theorem 7.2 for $\tau \in [0, 1 + p]$ ($q > 0$) and $(y_1, y_2) \in \mathcal{I}^2 = [0, 1 + q_1) \times [0, 1 + q_2)$, invokes $(A + B)^\tau \le A^\tau + B^\tau$ in the proof, and applies Hölder's inequality with exponent $2/\tau$. While the theorem itself holds for $\tau \in [0, 1]$ and $(y_1, y_2) \in [0, 1]^2$ (with $\tau = 0$ holding directly from bounded oscillation and the Hölder step applying for $\tau \in (0, 1]$), it fails for $\tau > 1$ and on $\mathcal{I}^2 \setminus [0, 1]^2$:
  1. For $\tau > 1$, subadditivity $(A + B)^\tau \le A^\tau + B^\tau$ fails (e.g., at $A = B = 1$, $\tau = 2$), and the bound in Theorem 7.2 with the Lipschitz constant $M$ of $g \in \mathcal{L}_{\tau,\tau}(E \times E)$ can fail even at $(y_1, y_2) = (0, 0) \in [0, 1]^2$.
  2. On $\mathcal{I}^2 \setminus [0, 1]^2$, even for $\tau = 1$, the second central moments can be strictly negative and $|K_{m,m,q_1,q_2}^{\rho,\lambda_1,\lambda_2}(g; y_1, y_2) - g(y_1, y_2)|$ can diverge to $+\infty$ as $m \to \infty$.
- **Counterexamples (`Papers/arxiv_2208_12740/Errata.lean`)**:
  - `rpow_subadd_fails_gt_one`: $(1 + 1)^2 > 1^2 + 1^2$.
  - `bivariate_lip_bound_fails_tau_four`: $g(t, s) = t^4 s^4 / ((1 + t)^4 (1 + s)^4) \in \mathcal{L}_{4,4}(\{0\} \times \{0\})$ with $M = 1$ ($q_1 = q_2 = 3$, $\tau = 4 \in [0, 4]$) violates the stated bound at $(0, 0)$ for $m_1 = m_2 = 10$, $\lambda_1 = \lambda_2 = 1$, $\rho = 1$.
  - `bivariate_lip_diverges_on_I2`: $g(t, s) = \frac{\max(0, \min(t, 2) - 1)\max(0, \min(s, 2) - 1)}{(1 + t)(1 + s)} \in \mathcal{L}_{1,1}(\{1\} \times \{1\})$ with $M = 4$ ($q_1 = q_2 = 1$, $\tau = 1$) satisfies $K_{m,m,1,1}^{1,1,1}(g; 3/2, 3/2) \to +\infty$ while both bivariate second central moments at $(3/2, 3/2) \in \mathcal{I}^2$ are strictly negative for every $m \ge 1$.
- **Amended statement (`Papers/arxiv_2208_12740/BivariateApprox.lean`)**: `bivariateSchurerKantorovichPosMap_lip_bound` for $\tau \in [0, 1]$ and $y \in [0, 1]^2$ (with non-vacuity witness `isBivariateWeightedLip_nonconst_witness`).

## Source & Attribution

- **Title**: *Blending type Approximations by Kantorovich variant of $\alpha$-Schurer operators*
- **Author(s)**: Nadeem Rao, Mamta Rani, Adem Kiliçman, Pradeep Malik, Mohammad Ayman-Mursaleen
- **Copyright**: Copyright © 2022 Nadeem Rao, Mamta Rani, Adem Kiliçman, Pradeep Malik, Mohammad Ayman-Mursaleen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.12740 (`arXiv:2208.12740v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, theorems, remarks, and polynomial/numerical examples from Sections 1–7 of `arXiv:2208.12740v1` (`Schurer_stancu_operators.tex`) are formalized under standard Lean axioms on canonical `ContinuousMap`, `PositiveLinearMap`, `Metric.modulusOfContinuity`, `Metric.modulusOfContinuityOn`, `bernstein`, `intervalIntegral`, and `Metric.infDist` carriers.

Six compiled statement discrepancies in `arXiv:2208.12740v1` (concerning the positivity range of the blending parameter $\lambda$, the printed closed-form raw and central moment formulas in Sections 2 and 6, the evaluation domain $[0, 1]$ / $[0, 1]^2$ versus $[0, 1 + q]$ / $\mathcal{I}^2$ for positivity and convergence, and the exponent range $\tau \in [0, 1]$ in the bivariate Lipschitz theorem) are documented in `## Formalization Notes`, accompanied by compiling Lean counterexamples in `Papers/arxiv_2208_12740/Errata.lean` and sharp amended theorems throughout the main modules.

## Section-to-Module Map

| Paper section (`arXiv:2208.12740v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction, basis (1.4), Remark 1.1, operators (1.3)–(1.7), bivariate (6.1) | `Papers/arxiv_2208_12740/Defs.lean` | `alphaSchurerBasis`, `alphaSchurerBasis_nonneg`, `sum_alphaSchurerBasis`, `sum_mul_alphaSchurerBasis`, `sum_sq_mul_alphaSchurerBasis`, `chenOp`, `chenOp_one_eq_bernsteinApproximation`, `schurerOp`, `schurerKantorovichClassicOp`, `schurerKantorovichOp`, `schurerKantorovichPosMap`, `bivariateSchurerKantorovichOp`, `bivariateSchurerKantorovichOp_mul_sep` |
| Section 2: Basic Estimates (Lemmas 2.1, 2.2, 2.3, 2.4) | `Papers/arxiv_2208_12740/Moments.lean` | `schurerOp_e0`/`e1`/`e2`, `schurerKantorovichClassicOp_e0`/`e1`/`e2`, `schurerKantorovichOp_e0`/`e1`/`e2`, `schurerKantorovichPosMap_one`, `schurerKantorovichOp_centralMoment_one`/`two`, `schurerKantorovichOp_centralMoment_two_eq_sos`, `schurerKantorovichOp_centralMoment_two_pos`, `schurerKantorovichOp_centralMoment_two_le` |
| Sections 3–5: Modulus of continuity (Definition 3.1, (3.1)), Korovkin convergence (Theorem 3.1), unnumbered cubic example (Figures 1–2, Table 1), Shisha–Mond (Theorems 3.2, 3.3), Özarslan–Aktuğlu space (Theorem 4.1), Gadjiev weighted approximation (Theorem 5.1) | `Papers/arxiv_2208_12740/UnivariateApprox.lean` | `modulus_quad_ineq`, `shishaMond_positiveLinearMap`, `shishaMond_positiveLinearMap_subset`, `schurerKantorovichPosMap_error_le_two_modulus`, `tendsto_schurerKantorovichPosMap`, `tendstoUniformlyOn_schurerKantorovichOp`, `IsOzarslanLip`, `isOzarslanLip_id_witness`, `schurerKantorovichPosMap_ozarslanLip_bound`, `weightedNorm`, `InWeightedBoundedSpace`, `schurerKantorovichOp_mem_weightedBoundedSpace`, `tendsto_weightedNorm_schurerKantorovichPosMap`, `tendsto_exampleUnivariatePoly`, `exampleUnivariatePoly_error_at_one_n20`, `exampleUnivariatePoly_table1_x1_n20` |
| Section 6: Bivariate operator bundling and raw/central moments (Lemmas 6.1, 6.2) | `Papers/arxiv_2208_12740/BivariateMoments.lean` | `bivariateSchurerKantorovichPosMap`, `bivariateSchurerKantorovichPosMap_one`, `bivariateSchurerKantorovichOp_e00`–`e02`, `bivariateSchurerKantorovichOp_eta00`–`eta02` |
| Section 7: Degree of convergence, partial moduli (Theorem 7.1), bivariate weighted Lipschitz maximal space (Theorem 7.2), bivariate polynomial example (Figure 3) | `Papers/arxiv_2208_12740/BivariateApprox.lean` | `partialModulus₁`, `partialModulus₂`, `bivariateModulus`, `bivariateModulus_le_add_partialModuli`, `bivariateSchurerKantorovichPosMap_error_le_two_partialModuli`, `IsBivariateWeightedLip`, `isBivariateWeightedLip_nonconst_witness`, `bivariateSchurerKantorovichPosMap_lip_bound`, `tendsto_bivariateSchurerKantorovichPosMap_prod`, `tendsto_bivariateSchurerKantorovichPosMap`, `tendsto_exampleBivariatePoly` |
| Counterexamples for compiled statement discrepancies | `Papers/arxiv_2208_12740/Errata.lean` | `alphaSchurerBasis_neg_at_neg_one`, `schurerKantorovichOp_not_positive_neg_lambda`, `chenOp_not_positive_neg_lambda`, `printed_univariate_e1_ne`, `printed_univariate_e2_ne`, `printed_univariate_central1_ne`, `printed_univariate_central2_ne`, `schurerKantorovichOp_not_positive_above_one`, `schurerKantorovichOp_centralMoment_two_neg_above_one`, `not_tendsto_schurerKantorovichOp_at_two`, `not_tendsto_weightedNorm_on_Icc_add`, `schurerKantorovichOp_two_modulus_fails_at_two`, `bivariateSchurerKantorovichOp_two_partialModuli_fails_on_I2`, `printed_bivariate_raw_moments_ne`, `printed_bivariate_central_moments_ne`, `rpow_subadd_fails_gt_one`, `bivariate_lip_bound_fails_tau_four`, `bivariate_lip_diverges_on_I2` |

## Building

```bash
lake build
```
