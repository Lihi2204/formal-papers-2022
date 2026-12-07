# Asymptotically Periodic Points, Bifurcations, and Transition to Chaos in Fractional Difference Maps (`arXiv:2209.15462v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mark Edelman and Avigayil Helman, *"Asymptotically periodic points, bifurcations, and transition to chaos in fractional difference maps"* (`arXiv:2209.15462v2`, `PerPointLetCorr.tex`). All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

For a formal resolution of the Section 3 statement regarding fractional binomial multisection and $S_{2,4}(\alpha)$ (`PerPointLetCorr.tex:271`), see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Asymptotically periodic points, bifurcations, and transition to chaos in fractional difference maps*
- **Author(s)**: Mark Edelman, Avigayil Helman
- **Copyright**: Copyright © 2022 Mark Edelman, Avigayil Helman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15462 (`arXiv:2209.15462v2`); Applied Mathematics Letters
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

This formalization covers all analytical constructions and mathematical claims in Sections 1–5 of `arXiv:2209.15462v2`:

- **Section 2 (Preliminaries & Limiting Period-$l$ Equations)**: Forward difference operator $\Delta$, sequence spaces $\mathbb{D}^i(\mathbb{N}_1)$, falling factorials $t^{(\alpha)}$ and $h$-falling factorials $t^{(\alpha)}_h$, the Gamma-ratio power asymptotic $\lim_{t\to\infty} \Gamma(t+1)/(\Gamma(t+1-\alpha)t^\alpha) = 1$ for all $\alpha \in \mathbb{R}$, the Caputo falling-factorial kernel $U_\alpha(n)$ together with a complete proof that $U_\alpha \in \mathbb{D}^0(\mathbb{N}_1)$ for $0 < \alpha < 1$, the generalized universal $\alpha$-map orbit, and the equivalence with the Caputo $h$-difference initial value problem (`discrete_caputo_fundamental`, `caputoHDiff_eq_iff_univAlphaOrbit`). Also formalized are the limiting period-$l$ equations (`IsAsympPeriodCycleEq`), the cycle series coefficients $S_{p,l}$ (`coeffS`, `caputoS`), the vanishing sum $\sum_{p=1}^l S_{p,l} = 0$, and the full dominated-convergence / Abel-summation derivation of the limiting cycle equations from asymptotic periodicity (`isAsympPeriodCycleEq_of_tendsto_univAlphaOrbit`).
- **Section 3 (Closed-Form Cycle Series $S_{p,l}$)**: The 6-step transformation chain expressing $S_{p,l}$ in terms of generalized binomial coefficients $\binom{1-\alpha}{lk + p - 1}$, the unit-circle binomial multisection theorem for $\gamma > 0$ (`Real.hasSum_ringChoose_add_mul_of_pos`, in `PaperLib.Analysis.SpecialFunctions.BinomialMultisection`) together with sharpness counterexamples at $\gamma = -1$ and $t \ge s$, the exact closed-form trigonometric formulas for even periods $l = 2n$ (`caputoS_even`) and odd periods $l = 2n + 1$ (`caputoS_odd`), and the exact evaluation and numerical enclosure $1.029 < S_{2,4}(1/2) < 1.031$ refuting the reported mismatch $1.309697$ (`caputoS_four_two_half_ne_claimed`).
- **Sections 4–5 (Fractional Difference Logistic Map & Feigenbaum Conjecture)**: The logistic forcing function $G_K(x) = x - K x(1 - x)$, its classical $\alpha = 1, h = 1$ reduction to $x_{n+1} = K x_n(1 - x_n)$ and cycle coefficients (`caputoS_one`), period-1 fixed-point classification (`isAsympPeriodCycleEq_logisticMap_one_iff`, `isAsympPeriodCycleEq_logisticMap_one_at_two`), exact period-2 Caputo coefficients $S_{1,2} = -\Gamma(\alpha)2^{-\alpha}$ and $S_{2,2} = \Gamma(\alpha)2^{-\alpha}$, the exact period-1 to period-2 bifurcation threshold $K_\alpha(1) = 1 + 2^\alpha$ and explicit quadratic period-2 solution branches in $(0, 1)$ (`exists_nontrivial_periodTwo_logisticMap_iff`, `exists_nontrivial_periodTwo_logisticMap_one_iff`, `periodTwoBranches_satisfy_cycleEq`, `periodTwoBranchMinus_mem_Ioo`, `periodTwoBranchPlus_mem_Ioo`), specializations $K_{1/2}(1) = 1 + \sqrt{2} \in (2.4142135, 2.4142137)$ and $K_1(1) = 3$, the Feigenbaum ratio $\delta(n)$, attracting period-$l$ logistic cycles (`HasAttractingLogisticCycle`), the period-doubling cascade predicate (`HasPeriodDoublingCascade`, proved unique at all $n \ge 1$ via `hasPeriodDoublingCascade_unique` with $n = 1$ non-vacuity witnesses `not_hasAttractingLogisticCycle_two_of_le`, `hasAttractingLogisticCycle_one_two_witness`, and `exists_nontrivial_periodTwo_in_cascade_interval`), and the fractional difference logistic map Feigenbaum conjecture tied to the classical $\alpha = 1$ Feigenbaum constant (`FractionalLogisticFeigenbaumConjecture`, `fractionalLogisticFeigenbaumConjecture_iff_forall`).
- **Numerical diagrams and tables**: Figure 1 (`Fig1n.eps`) and Table 1 (`K(n)` for $n \ge 2$) report Mathematica root-finding computations and $10^5$-step trajectory experiments; the exact $n = 1$ analytical threshold and the Section 5 conjecture statement are formalized as theorems/definitions, while the numerical simulation plots and Mathematica runs themselves are empirical computations.

## Module Structure

- `Papers/arxiv_2209_15462.lean`: Public module entrypoint re-exporting all submodules below.
- `Papers/arxiv_2209_15462/Prelims.lean`: Section 2 operators, $\mathbb{D}^i(\mathbb{N}_1)$, falling factorials, Gamma-ratio limit, $U_\alpha \in \mathbb{D}^0(\mathbb{N}_1)$, and Caputo $h$-difference IVP equivalence.
- `Papers/arxiv_2209_15462/PeriodEqs.lean`: Section 2 cycle coefficients $S_{p,l}$, vanishing sum $\sum_{p=1}^l S_{p,l} = 0$, and derivation of `IsAsympPeriodCycleEq` from asymptotic periodicity.
- `Papers/arxiv_2209_15462/CycleSeries.lean`: Section 3 transformation chain for $S_{p,l}$, closed trigonometric formulas for $l = 2n$ and $l = 2n + 1$, and exact evaluation/bounds for $S_{2,4}(1/2)$.
- `Papers/arxiv_2209_15462/LogisticBifurcation.lean`: Sections 4–5 fractional difference logistic map, classical $\alpha = 1$ reduction, period-1 and period-2 exact solutions in $(0, 1)$, $K_\alpha(1) = 1 + 2^\alpha$, attracting cycles (`HasAttractingLogisticCycle`), unique period-doubling cascades (`HasPeriodDoublingCascade`), and `FractionalLogisticFeigenbaumConjecture`.
- `PaperLib.Analysis.SpecialFunctions.BinomialMultisection`: Paper-independent root-of-unity multisection of norm-summable Banach-space series and generalized binomial series on the closed unit disk for $\gamma > 0$, with sharpness counterexamples.

## Build & Verification

All targets build cleanly with zero `sorry`s, pass `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module`, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build PaperLib.Analysis.SpecialFunctions.BinomialMultisection
lake exe runLinter --no-build PaperLib.Analysis.SpecialFunctions.BinomialMultisection
lake exe module-system Papers.arxiv_2209_15462 PaperLib.Analysis.SpecialFunctions.BinomialMultisection
lake exe axioms --module Papers.arxiv_2209_15462 PaperLib.Analysis.SpecialFunctions.BinomialMultisection
```

## Formalization Notes

This note documents statement discrepancies identified during the formalization of Mark Edelman and Avigayil Helman, *Asymptotically periodic points, bifurcations, and transition to chaos in fractional difference maps* (`arXiv:2209.15462v2`, `PerPointLetCorr.tex`). All theorems cited below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Validity of Fractional Binomial Multisection (Eq. (15)) and Evaluation of $S_{2,4}(\alpha)$ (`PerPointLetCorr.tex:271`)

### Source claim

Immediately after Eq. (17) in Section 3 (`PerPointLetCorr.tex:271`, `arXiv:2209.15462v2`), the authors ask whether the evenly spaced binomial sum identity
$$\sum_{k=0}^\infty \binom{\gamma}{t + ks} = \frac{1}{s} \sum_{j=0}^{s-1} \omega^{-jt} (1 + \omega^j)^\gamma, \qquad \omega = e^{2\pi i / s}$$
(Eq. (15), proven in [MSS] for $\gamma \in \mathbb{N}_0$) extends to $\gamma \in \mathbb{R}$ and answer *"NO"*. As numerical evidence, they report that evaluating Eq. (16) for $S_{2,4}$ at $\alpha = 0.5$, $\alpha = 0.99$, and $\alpha = 0.999$ yields $1.309697$, $0.257228$, and $0.2507115$, whereas the exact expression (Eq. (35) of [ME14]) yields $1.029970$, $0.2571808$, and $0.2507111$.

### Resolution and formalized proofs

1. **Exact domain of validity of Eq. (15)**: The binomial multisection identity (Eq. (15)) holds for **all positive real exponents** $\gamma > 0$ and all residues $0 \le t < s$:
   - `Real.hasSum_ringChoose_add_mul_of_pos`, `Complex.hasSum_ringChoose_add_mul_of_pos`, and `Complex.hasSum_ringChoose_mul_pow_add_mul_of_pos` (in `PaperLib.Analysis.SpecialFunctions.BinomialMultisection`).
   - Both hypotheses $\gamma > 0$ and $t < s$ are sharp: the subseries diverges at $\gamma = -1$ (`Real.not_summable_ringChoose_neg_one_add_mul`), and the closed form fails when $t \ge s$ (`Real.tsum_ringChoose_half_two_add_two_ne`, at $\gamma = 1/2, s = 2, t = 2$).
2. **Exactness of Eqs. (16) and (17)**: Because $0 < \alpha < 1$ implies $\gamma = 1 - \alpha > 0$, every application of Eq. (15) in Section 3 lies strictly within the valid regime $\gamma > 0$, $0 \le t < s$. Consequently, both closed-form trigonometric series hold unconditionally for all $0 < \alpha < 1$ and $1 \le p \le l$:
   - `Papers.arxiv_2209_15462.caputoS_even` (Eq. (16))
   - `Papers.arxiv_2209_15462.caputoS_odd` (Eq. (17))
3. **Numerical evaluation of $S_{2,4}(1/2)$**: Evaluating Eq. (16) at $l = 4$, $p = 2$, $\alpha = 1/2$ yields
   $$S_{2,4}(1/2) = \frac{\sqrt{\pi}\, 2^{-1/2}}{2}\left(1 + 2\left(\cos \frac{\pi}{4}\right)^{1/2} \cos \frac{3\pi}{8}\right) \in (1.029, 1.031)$$
   (numerically $\approx 1.029970$, matching the exact reference value $1.029970$ and distinct from $1.309697$):
   - `Papers.arxiv_2209_15462.caputoS_four_two`
   - `Papers.arxiv_2209_15462.caputoS_four_two_half`
   - `Papers.arxiv_2209_15462.caputoS_four_two_half_bounds`
   - `Papers.arxiv_2209_15462.caputoS_four_two_half_ne_claimed` ($S_{2,4}(1/2) \ne 1.309697$)

   Evaluating `caputoS_four_two` at $\alpha = 0.99$ and $\alpha = 0.999$ likewise matches the paper's reference values $0.2571808$ and $0.2507111$ (approximately $0.25718082$ and $0.25071106$). Thus Eq. (16) itself agrees with Eq. (35) of [ME14], and the reported mismatch at `PerPointLetCorr.tex:271` reflects a numerical evaluation discrepancy rather than a failure of Eq. (15) for $0 < \gamma < 1$.
