# Formalization of *"On the maximum of random assignment process"*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Missing Integer-Part Brackets in Section 3 Lower-Bound Display

- **Source location**: `main.tex` (arXiv:2201.11390), Section 3, line 384 (intermediate display
  deriving Eq. (7)).
- **Note**: Fixing $\delta \in (0, 1)$, the display writes
  $$\sum_{i=1}^{n} \mathbb{E} M_i \;\ge\; (n - [\delta n])\,\mathbb{E} M_{[\delta n]} + \delta n\,\mathbb{E} M_1.$$
  Using $[\delta n]$ instead of $\lfloor \delta n \rfloor$ is fine for integers, and the splitting
  argument groups the $n - [\delta n]$ summands $i \ge [\delta n]$ below $(n - [\delta n])\,\mathbb{E} M_{[\delta n]}$ and the remaining $[\delta n]$ summands $1 \le i \le [\delta n]$ below $[\delta n]\,\mathbb{E} M_1$. However, the second coefficient in the source display omits the integer-part brackets on $\delta n$: when $\mathbb{E} M_1 > 0$ and $[\delta n] < \delta n$, we have $\delta n\,\mathbb{E} M_1 > [\delta n]\,\mathbb{E} M_1$, which can invert the inequality at finite $n$.
- **Counterexample in Lean**: `Papers.arxiv_2201_11390.line384_shiftedExp_counterexample` in
  [`Greedy.lean`](Papers/arxiv_2201_11390/Greedy.lean) exhibits the probability law
  $\mu = \mathrm{Exp}(1) + 10$ (pushed forward by $x \mapsto x + 10$), verifies that $\mu$
  satisfies all standing hypotheses of Theorem 1 ($\mathbb{E}|X| < \infty$, $g(p) = 10 - \log p
  \to +\infty$, and $g$ is slowly varying at $0^+$), and proves at $n = 2$ and $\delta = 99/100$
  (where $k = \lfloor \delta n \rfloor = 1$, $\mathbb{E} M_1 = 11$, and $\mathbb{E} M_2 \le 12$) that
  $$\sum_{i=1}^2 \mathbb{E} M_i = \mathbb{E} M_1 + \mathbb{E} M_2 \le 23 < 32.78 = (2 - 1)\,\mathbb{E} M_1 + \frac{99}{100}\cdot 2\,\mathbb{E} M_1.$$
- **Formalized statement**: Writing the coefficient of $\mathbb{E} M_1$ with integer-part brackets
  $k = \lfloor \delta n \rfloor$ yields the valid finite-$n$ bound
  $$(n - k)\,\mathbb{E} M_k + k\,\mathbb{E} M_1 \le \mathbb{E}[\mathcal{M}_n]$$
  for all $1 \le k \le n$, formalized and proved in
  `Papers.arxiv_2201_11390.repaired_split_lower_bound` (`Greedy.lean`). Because
  $(\delta n - \lfloor \delta n \rfloor)\,\mathbb{E} M_1 = O(1) = o(n\,g(1/n))$, the main
  asymptotic conclusion Eq. (7) and Theorem 1 hold verbatim.

## Source & Attribution

- **Title**: *On the maximum of random assignment process*
- **Author(s)**: Mikhail Lifshits, Arman Tadevosian
- **Copyright**: Copyright © 2022 Mikhail Lifshits, Arman Tadevosian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11390 (`arXiv:2201.11390v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers every formalizable definition, proposition, theorem, and
distribution table entry in the compiled source (`main.tex`,
lines 1–529 ending at `\end{document}`) of Mikhail Lifshits and Arman Tadevosian's
`arXiv:2201.11390`. All declarations are `sorry`-free and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorem axioms,
and zero open-conjecture hypotheses.

An intermediate split-sum inequality appearing on line 384 of Section 3 in `main.tex` omits
integer-part brackets on $\delta n$ and fails for certain shifted distributions at small finite $n$;
this statement discrepancy, a concrete counterexample, and the bracketed repair (which preserves the
asymptotic theorem) are recorded in `## Formalization Notes`.

## Mathematical Overview & Section Mapping

For a real probability law $\mu$ on $\mathbb{R}$, define its tail quantile function by
$$g(p) := \inf \{r \in \mathbb{R} : \mu([r, \infty)) \le p\} \qquad (0 < p < 1),$$
the i.i.d. maximum $M_n := \max_{1 \le i \le n} X_i$, and the $n \times n$ random assignment
maximum $\mathcal{M}_n := \max_{\pi \in \mathfrak{S}_n} \sum_{i=1}^n X_{i,\pi(i)}$. Under the
hypotheses $\int |x|\,d\mu(x) < \infty$, $g(p) \to +\infty$ as $p \to 0^+$, and slow variation of
$g$ at $0^+$, Theorem 1 proves $\mathbb{E}[M_n] \sim g(1/n)$ and
$\mathbb{E}[\mathcal{M}_n] \sim n\,g(1/n)$ as $n \to \infty$.

| Source section / result | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex:89–174`): tail quantile, $M_n$, $\mathcal{M}_n$, layer-cake identity | [`TailQuantile.lean`](Papers/arxiv_2201_11390/TailQuantile.lean) | `tailQuantile`, `tailQuantile_eq_quantile_one_sub`, `iidMax`, `assignmentMax`, `expectedIIDMax`, `expectedAssignmentMax`, `integral_eq_setIntegral_Ioi_ge_sub_le` |
| Section 2, Subsections 2.1–2.2 (Propositions 2–3), Eq. (1) | [`IIDMax.lean`](Papers/arxiv_2201_11390/IIDMax.lean) | `eventually_mul_tailQuantile_le_expectedIIDMax`, `eventually_expectedIIDMax_le_mul_tailQuantile`, `isEquivalent_expectedIIDMax_tailQuantile`, `isEquivalent_integral_iidMax_tailQuantile` |
| Section 3: monotonicity, row-max upper bound, greedy permutation $\pi^*$, line-384 counterexample | [`Greedy.lean`](Papers/arxiv_2201_11390/Greedy.lean) | `expectedIIDMax_mono`, `expectedAssignmentMax_le_mul_expectedIIDMax`, `greedyPerm`, `cdf_greedyRowMax`, `hasLaw_greedyRowMax_pi`, `sum_expectedIIDMax_le_expectedAssignmentMax`, `repaired_split_lower_bound`, `line384_shiftedExp_counterexample` |
| Section 4 (`main.tex:404–420`): first moment, tail quantiles, and slow variation for five distributions | [`DistributionTails.lean`](Papers/arxiv_2201_11390/DistributionTails.lean) | `tailQuantile_gaussianReal_zero_one`, `isEquivalent_tailQuantile_gaussianReal_zero_one`, `tailQuantile_expMeasure_one`, `tailQuantile_gumbelMeasure_zero_one`, `tailQuantile_laplaceMeasure_zero_one`, `isEquivalent_tailQuantile_poissonMeasure` |
| Theorem 1 (Eqs. (1)–(2)), Eqs. (6)–(7), Section 4 table asymptotics, and witnesses | [`MainTheorem.lean`](Papers/arxiv_2201_11390/MainTheorem.lean) | `eventually_expectedAssignmentMax_le_mul_tailQuantile`, `eventually_mul_tailQuantile_le_expectedAssignmentMax`, `main_asymptotics`, `main_asymptotics_succ`, `main_asymptotics_ensemble`, `isEquivalent_expectedAssignmentMax_*`, `exists_main_asymptotics_witness` |
| Top-level export | [`../arxiv_2201_11390.lean`](Papers/arxiv_2201_11390/) | Re-exports all five modules under `Papers.arxiv_2201_11390` |
