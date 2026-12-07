# Asymptotics of the Landau–Okhotin Function (`arXiv:2209.07362v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, unconditional Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of F. Petrov's paper *Asymptotics of Landau--Okhotin function* (`arXiv:2209.07362v1`).

## Source & Attribution

- **Title**: *Asymptotics of Landau--Okhotin function*
- **Author(s)**: F. Petrov
- **Copyright**: Copyright © 2022 F. Petrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.07362 (`arXiv:2209.07362`, version `arXiv:2209.07362v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, displayed asymptotic relation, and background statement in the compiled paper (`arXiv:2209.07362v1`) is formalized in Lean 4.

For a positive integer $n$, the **Landau–Okhotin function** $\tilde{g}(n)$ is the maximum possible least common multiple $\mathrm{lcm}(\pi_1, \dots, \pi_k)$ of positive integers satisfying:

1. $\pi_1 + \dots + \pi_k \le n$; and
2. there exist pairwise disjoint infinite arithmetic progressions $f_i + \pi_i \mathbb{Z} \subseteq \mathbb{Z}$ ($i = 1, \dots, k$).

Omitting condition (2) gives the classical **Landau function** $g(n)$ (`Equiv.Perm.landau` from `PaperLib.GroupTheory.Order.MinMax`), the maximal order of an element of the symmetric group $S_n$, which satisfies $\log g(n) \sim \sqrt{n \log n}$. Answering a question posed by A. Okhotin (2012), Petrov establishes the sharp logarithmic asymptotic

$$
\log^3 \tilde{g}(n) \sim \frac{1}{4}\, n \log^2 n \qquad (n \to \infty).
$$

## Module Guide (`namespace Papers.arxiv_2209_07362`)

| Module | Contents & Source Correspondence (`main.tex`) |
| :--- | :--- |
| `Papers/arxiv_2209_07362/Defs.lean` | Asymptotic preorder relations `AsymptoticallyLE` ($X \preccurlyeq Y$) and `AsymptoticallyGE` ($X \succcurlyeq Y$); two-sided arithmetic progressions `arithProg`, congruence criterion for disjointness, and integer density inequality `sum_inv_le_one_of_pairwise_disjoint_arithProg`; definition of `landauOkhotin` ($\tilde{g}(n)$) and abbreviation `landau` for canonical `Equiv.Perm.landau` ($g(n)$), attainability (`isGreatest_landauOkhotin`, `isGreatest_landau`), symmetric group element-order characterization `isGreatest_orderOf_perm_landau`, and small-value separation $\tilde{g}(5) = 5 < 6 = g(5)$; factorization $\pi_i = q_i w_i$ (`coprimeQuotient`, `sharedFactor`), equation `\eqref{lcm-above}` (`lcm_eq_prod_coprimeQuotient_mul_lcm_sharedFactor`), pairwise coprimality of $q_i$, and reduction to $q_i > 1$ (`exists_reduced_isLandauOkhotinTuple`). (Lines 30–63, 192–225.) |
| `Papers/arxiv_2209_07362/PrimeAsymptotics.lean` | Power-logarithmic asymptotic inversion `isEquivalent_rpow_of_isEquivalent_mul_rpow_log` and `isEquivalent_log_of_isEquivalent_mul_rpow_log` (Lemma 1); unconditional proofs of Prime Number Theorem forms (A) $p_k \sim k \log k$, (B) $\sum_{i=1}^k p_i^\theta \sim \frac{1}{\theta + 1} k^{\theta + 1} (\log k)^\theta$ ($\theta > -1$), (C) $\sum_{i=1}^k \log p_i \sim k \log k$, and (D) $\log \mathrm{lcm}(1, \dots, k) \sim k$; global prime-sum lower bound `exists_pos_mul_sq_log_le_sum_nthPrimeOne`; and monotone sum comparison `sum_mono_nthPrimeOne_le_of_pairwise_coprime`. (Lines 92–121, 224–258.) |
| `Papers/arxiv_2209_07362/LowerBound.lean` | Constructive residue-partition and prime-scaling family (`sqrtSum`, `blockRatio`, `blockLcm`, `lowerStep`, `lowerTuple`, `blockWeight`, `kappa`), explicit pairwise disjoint progressions `hasDisjointArithProgs_lowerStep`, block-sum asymptotic `isEquivalent_sum_lowerTuple`, fixed-$s$ lower bound `asymptoticallyGE_log_pow_three_landauOkhotin_kappa`, limit $\kappa(s) \to 9 / 8$ (`tendsto_kappa`), and the sharp lower bound `asymptoticallyGE_log_pow_three_landauOkhotin`. (Lines 123–190.) |
| `Papers/arxiv_2209_07362/UpperBound.lean` | Monotonicity of $x \mapsto x \log(y / x^2)$ on $[1, y^{1/3}]$; Cauchy–Schwarz and AM–GM bounds on $\prod_i q_i$ (`sq_sum_sqrt_coprimeQuotient_le`, `prod_coprimeQuotient_le_div_sq_pow`, `eventually_log_prod_coprimeQuotient_pow_three_le`); $n^{1/3}$ threshold splitting of $\mathrm{lcm}(w_1, \dots, w_k)$ (`eventually_log_lcm_sharedFactor_le`); sharp upper bound `asymptoticallyLE_log_pow_three_landauOkhotin`; and Landau's classical asymptotic `isEquivalent_log_landau` ($\log g(n) \sim \sqrt{n \log n}$). (Lines 71–78, 226–271.) |
| `Papers/arxiv_2209_07362/Theorem.lean` | Main sharp asymptotic `isEquivalent_log_pow_three_landauOkhotin` ($\log^3 \tilde{g}(n) \sim \frac{1}{4} n \log^2 n$), ratio-limit form `tendsto_log_pow_three_landauOkhotin_div`, and cube-root form `isEquivalent_log_landauOkhotin`; Okhotin's prior inequalities `okhotin_bounds_landauOkhotin` (`\eqref{1}`); asymptotic separation `isLittleO_log_landauOkhotin_log_landau` ($\log \tilde{g}(n) = o(\log g(n))$); and concrete evaluations `landauOkhotin_ten` ($\tilde{g}(10) = 12$), `landau_ten` ($g(10) = 30$), and $s = 2$ block parameters. (Lines 67–89.) |
| `Papers/arxiv_2209_07362.lean` | Top-level module re-exporting all modules of the formalization. |

## Formalization Notes

None. (Note: `main.tex` at line 96 contains a minor typographical slip `$x, \alpha > 0$` for `$c, \alpha > 0$` in the informal statement of Lemma 1; in Lean `c > 0` is deduced directly whenever the filter is nontrivial and $X, Y \to +\infty$, so no extra `c > 0` hypothesis is needed.)
