# Inter-order relations between moments of a Student $t$ distribution, with an application to $L_p$-quantiles (`arXiv:2209.12855v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Valeria Bignozzi, Luca
Merlo, and Lea Petrella's paper *Inter-order relations between moments of a Student $t$
distribution, with an application to $L_p$-quantiles* (`arXiv:2209.12855v1`, 2022-09-26), verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered propositions, lemmas, theorems, and corollaries in `arXiv:2209.12855v1`
(`L_p-equality_arXiv.tex`) hold as stated without modification. We
record one minor geometric scope note regarding the prose commentary on Figure 1:

1. **Concavity domain of $(m^2 + n)^{(n - 2j + 1)/2}$ for negative exponents**
   (`L_p-equality_arXiv.tex`, Section 3, p. 7, line 500, `arXiv:2209.12855v1`):
   - **Source text**: Discussing Figure 1, the prose remarks that
     $g(m) = (m^2 + n)^{(n - 2j + 1)/2}$ *"is an even convex function of $m$ when the exponent
     $\frac{n - 2j + 1}{2}$ is positive and concave otherwise. We can also see that in both cases
     the global minimum (maximum) is at $m = 0$."*
   - **Mathematical note**: When $2j \le n$ (so $\alpha = \frac{n - 2j + 1}{2} \ge \frac{1}{2} > 0$),
     $g''(m) = 2\alpha(m^2 + n)^{\alpha - 2}\bigl(n + (2\alpha - 1)m^2\bigr) > 0$ on all of
     $\mathbb{R}$, so $g$ is globally strictly convex with strict global minimum at $m = 0$
     (`Papers.arxiv_2209_12855.strictConvexOn_momentScaleFactor`,
     `Papers.arxiv_2209_12855.momentScaleFactor_strictMin_at_zero`). When $n + 1 = 2j$ ($n$ odd,
     $j = \frac{n + 1}{2}$), the exponent is $0$ and $g \equiv 1$
     (`Papers.arxiv_2209_12855.momentScaleFactor_eq_one_of_two_mul_sub_one`). When $n + 1 < 2j$
     (so $\alpha \le -\frac{1}{2} < 0$), $g$ is positive, even, bell-shaped, and attains its strict
     global maximum at $m = 0$ (`Papers.arxiv_2209_12855.momentScaleFactor_strictMax_at_zero`),
     but its second derivative changes sign at $|m| = \sqrt{n / (2j - n)}$: $g$ is strictly concave
     on the central interval $\bigl(-\sqrt{n / (2j - n)}, \sqrt{n / (2j - n)}\bigr)$ and convex on
     the tails, rather than concave on all of $\mathbb{R}$ (as reflected visually by the inflection
     points in Figure 1).
   - **Counterexample & sharp statement in Lean**:
     `Papers.arxiv_2209_12855.not_concaveOn_momentScaleFactor_two_two` disproves global concavity
     on $\mathbb{R}$ for $(n, j) = (2, 2)$ ($g(m) = (m^2 + 2)^{-1/2}$, where
     $\frac{1}{2}g(0) + \frac{1}{2}g(4) = \frac{2}{3\sqrt{2}} > \frac{1}{\sqrt{6}} = g(2)$), and
     `Papers.arxiv_2209_12855.strictConcaveOn_momentScaleFactor_Ioo` establishes strict concavity
     on the exact central interval $\bigl(-\sqrt{n / (2j - n)}, \sqrt{n / (2j - n)}\bigr)$ for all
     $0 < n$ with $n + 1 < 2j$.

## Source & Attribution

- **Title**: *Inter-order relations between moments of a Student $t$ distribution, with an application to $L_p$-quantiles*
- **Author(s)**: Valeria Bignozzi, Luca Merlo, Lea Petrella
- **Copyright**: Copyright © 2022 Valeria Bignozzi, Luca Merlo, Lea Petrella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.12855 (`arXiv:2209.12855v1`); arXiv math.ST (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Let $Y$ be a real-valued random variable on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$
following a Student $t$ distribution (`TauCeti.Probability.studentTMeasure (n : ℝ)`) with
$n \in \mathbb{N}$ ($n \ge 1$) degrees of freedom. All results of `arXiv:2209.12855v1` are proved
under standard Lean axioms inside `namespace Papers.arxiv_2209_12855`:

1. **Complete and partial moments of the Student $t$ distribution (Sections 2–3)**:
   - Closed-form raw moments $\mathbb{E}[Y^j]$ for $0 \le j < n$ (`rawMoment_studentT`) and
     closed-form shifted complete moments $\mathbb{E}[(Y - m)^j]$ for all $m \in \mathbb{R}$ and
     $0 \le j < n$ in terms of terminating Gauss hypergeometric polynomials ${}_2 F_1$
     (`shiftedMoment_studentT`, Proposition 3.1; `shiftedMoment_studentT_zero`, Remark 3.2).
   - Inter-order identities linking order $n - j$ to order $j - 1$ for every $j \in \{1, \dots, n\}$
     and $m \in \mathbb{R}$ via the deterministic factor
     $\kappa_{n,j}(m) = (m^2 + n)^{(n - 2j + 1)/2}$ (`momentScaleFactor`):
     - Upper partial moments: $\mathbb{E}[((Y - m)_+)^{n - j}] = \kappa_{n,j}(m)\,\mathbb{E}[((Y - m)_+)^{j - 1}]$
       (`upperPartialMoment_studentT_sub`, Lemma 3.3(1) and Theorem 3.6).
     - Lower partial moments: $\mathbb{E}[((Y - m)_-)^{n - j}] = \kappa_{n,j}(m)\,\mathbb{E}[((Y - m)_-)^{j - 1}]$
       (`lowerPartialMoment_studentT_sub`, Lemma 3.3(2) and Corollary 3.7).
     - Shifted complete moments: for odd $n$,
       $\mathbb{E}[(Y - m)^{n - j}] = \kappa_{n,j}(m)\,\mathbb{E}[(Y - m)^{j - 1}]$
       (`shiftedMoment_studentT_sub_of_odd`, Theorem 3.4(1)); for even $n$,
       $\mathbb{E}[(Y - m)^{n - j}] = \kappa_{n,j}(m)\,[-\mathbb{E}[(Y - m)^{j - 1}] + 2\mathbb{E}[((Y - m)_+)^{j - 1}]]$
       (`shiftedMoment_studentT_sub_of_even`, Theorem 3.4(2)); together with the $m = 0$ raw-moment
       specialization (`rawMoment_studentT_sub`, Remark 3.5).
2. **Asymmetric power loss and $L_p$-quantiles (Section 4)**:
   - Asymmetric power loss $\ell_{p,\tau}(x) = \tau(x_+)^p + (1 - \tau)(x_-)^p$
     (`asymmetricPowerLoss`), its convexity ($p \ge 1$), strict convexity and differentiability
     ($p \ge 2$), and integrability equivalence (`integrable_asymmetricPowerLoss_iff`).
   - Generalized $L_p$-quantile functional $\rho_{p,\tau}(Y)$ (`lpQuantile`, `measureLpQuantile`),
     matching `MeasureTheory.Measure.quantile` at $p = 1$ (`lpQuantile_one_eq_quantile`), uniquely
     solving the first-order equation
     $\tau\mathbb{E}[((Y - m)_+)^{p - 1}] = (1 - \tau)\mathbb{E}[((Y - m)_-)^{p - 1}]$ for $p \ge 2$
     whenever $\mathbb{E}[|Y|^{p - 1}] < \infty$ (`existsUnique_foc_lpQuantile`,
     `lpQuantile_eq_iff_foc`), uniquely minimizing $\mathbb{E}[\ell_{p,\tau}(Y - m)]$ when
     $\mathbb{E}[|Y|^p] < \infty$ (`isMinOn_expected_asymmetricPowerLoss`,
     `expected_asymmetricPowerLoss_lt_of_ne`), recovering the median and mean at $\tau = 1/2$
     (`lpQuantile_one_half`, `lpQuantile_two_half`), and satisfying positive affine equivariance
     (`lpQuantile_affine`), strict monotonicity in $\tau \in (0, 1)$ (`strictMonoOn_lpQuantile`),
     and reflection symmetry (`lpQuantile_neg`).
3. **Symmetry of Student $t$ $L_p$-quantiles (Section 4)**:
   - Main identity $\rho_{n - j + 1, \tau}(Y) = \rho_{j, \tau}(Y)$ for all $n \ge 1$,
     $j \in \{1, \dots, n\}$, and $\tau \in (0, 1)$ (`lpQuantile_studentT_eq`, Theorem 4.1).
   - Extension to any positive affine transformation $X \overset{d}{=} a + b Y$ with
     $a \in \mathbb{R}$ and $b > 0$ (`lpQuantile_studentT_affine_eq`, Corollary 4.2), together with
     simultaneous expected-loss optimality (`lpQuantile_studentT_isMinOn_score`) and the special
     cases $j = 1$, $j = 2$, and $n \in \{2, 3, 4\}$ illustrated in Figure 2.

## Section-to-Module Mapping

| Paper Section / Result (`L_p-equality_arXiv.tex`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §2 Background (`eq:uppermom`, `eq:lowermom`) | [`Papers/arxiv_2209_12855/MomentRelations.lean`](Papers/arxiv_2209_12855/MomentRelations.lean) | `shiftedMoment`, `upperPartialMoment`, `lowerPartialMoment`, `shiftedMoment_eq_upper_add_lower` |
| §3 Raw & complete moments (`eq:rawmoments`, Prop. 3.1 `Moments`, Rem. 3.2) | [`Papers/arxiv_2209_12855/MomentRelations.lean`](Papers/arxiv_2209_12855/MomentRelations.lean) | `rawMoment_studentT`, `shiftedMoment_studentT`, `shiftedMoment_studentT_even`, `shiftedMoment_studentT_odd`, `shiftedMoment_studentT_zero` |
| §3 Inter-order moment relations (Lem. 3.3 `lemma`, Thm. 3.4 `th:moments`, Rem. 3.5, Thm. 3.6 `th:momentspp`, Cor. 3.7 `partial moments`, Fig. 1) | [`Papers/arxiv_2209_12855/MomentRelations.lean`](Papers/arxiv_2209_12855/MomentRelations.lean) | `momentScaleFactor`, `upperPartialMoment_studentT_sub`, `lowerPartialMoment_studentT_sub`, `shiftedMoment_studentT_sub_of_odd`, `shiftedMoment_studentT_sub_of_even`, `rawMoment_studentT_sub`, `strictConvexOn_momentScaleFactor`, `strictConcaveOn_momentScaleFactor_Ioo` |
| §4 Asymmetric power loss $\ell_{p,\tau}$ | [`Papers/arxiv_2209_12855/AsymmetricLoss.lean`](Papers/arxiv_2209_12855/AsymmetricLoss.lean) | `asymmetricPowerLoss`, `integrable_asymmetricPowerLoss_iff`, `hasDerivAt_asymmetricPowerLoss_sub`, `convexOn_asymmetricPowerLoss_sub`, `strictConvexOn_asymmetricPowerLoss_sub` |
| §4 $L_p$-quantile functional (`eq:Lpquantilescore`, `eq:Lpquantile`) | [`Papers/arxiv_2209_12855/LpQuantileDefs.lean`](Papers/arxiv_2209_12855/LpQuantileDefs.lean) | `measureLpQuantile`, `lpQuantile`, `lpQuantile_one_eq_quantile`, `existsUnique_foc_lpQuantile`, `lpQuantile_eq_iff_foc`, `isMinOn_expected_asymmetricPowerLoss`, `lpQuantile_one_half`, `lpQuantile_two_half`, `lpQuantile_affine` |
| §4 Student $t$ $L_p$-quantile equality (Thm. 4.1 `mainth`, Cor. 4.2 `affine transformation`, Fig. 2) | [`Papers/arxiv_2209_12855/LpQuantiles.lean`](Papers/arxiv_2209_12855/LpQuantiles.lean) | `lpQuantile_studentT_eq`, `lpQuantile_studentT_affine_eq`, `lpQuantile_studentT_one_eq`, `lpQuantile_studentT_two_eq`, `strictMonoOn_lpQuantile_studentT`, `lpQuantile_studentT_one_sub`, `lpQuantile_studentT_isMinOn_score` |
| Root umbrella | [`Papers/arxiv_2209_12855.lean`](Papers/arxiv_2209_12855/) | Re-exports all modules above |
