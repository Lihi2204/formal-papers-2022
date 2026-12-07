# A Random Number Generator for the Kolmogorov Distribution (`arXiv:2208.13598v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Paolo Onorati and Brunero Liseo,
*A Random Number Generator for the Kolmogorov Distribution* (`arXiv:2208.13598v1`).

All declarations live in `namespace Papers.arxiv_2208_13598` and are verified with zero
`sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Random Number Generator for the Kolmogorov Distribution*
- **Author(s)**: Paolo Onorati, Brunero Liseo
- **Copyright**: Copyright © 2022 Paolo Onorati, Brunero Liseo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.13598 (`arXiv:2208.13598v1`); arXiv stat.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Formalized results**:
  - Equivalence of Kolmogorov's CDF (`ProbabilityTheory.kolmogorovSmirnovCdf`) and Smirnov's two
    series representations `kolmogorovCDF₁` ($\Lambda_1$) and `kolmogorovCDF₂` ($\Lambda_2$) via
    the Jacobi theta transformation (`kolmogorovCDF₁_eq_kolmogorovCDF₂`).
  - Termwise differentiation on $[x_0, \infty)$ and $(0, x_0]$ (Propositions 0.1–0.2), the domain
    boundary failure remarks at $0$ and $+\infty$, equality $\lambda_1 = \lambda_2$, positivity,
    continuity on $\mathbb{R}$, integrability, unit total mass, and `kolmogorovMeasure`.
  - Perman–Wellner (2014) Brownian bridge supremum law and Lebesgue density
    (`kolmogorovMeasure_eq_map_norm_stdBrownianBridgeMeasure`,
    `hasLaw_sSup_abs_brownianBridge_kolmogorovMeasure`, `hasPDF_sSup_abs_brownianBridge`).
  - Andrews–Mallows (1974) / Stefanski (1991) Gaussian-scale mixture representation of `Logis(0, 1)`
    (`kolmogorovMeasure_bind_gaussianReal_eq_logisticMeasure`).
  - Tail-ratio uniform convergence (Propositions 1.1, 1.2, 2.1, 2.2 / Appendix Propositions
    3.2.1–3.2.2), finite envelope existence, acceptance probability $1/M$, and rejection-sampling
    exactness for both Inverse-Gamma (`inverseGammaMeasure α β`) and Gamma (`gammaMeasure α β`)
    proposals across all $\alpha, \beta > 0$.
  - Series truncation indices $\bar{k}_1, \bar{k}_2, k^*$, approximate density `kolmogorovPDFApprox`,
    rigorous upper- and lower-tail truncation error bounds, minimax optimality of $k^* = 15$ at
    $\bar{x} = 745.13$, acceptance-rate decimal brackets for $M = 1.05$ and $M = 1.123$, and
    rigorous decimal brackets for Marsaglia et al. (2003) mean/variance formulas.
- **Discrepancies & typographical notes**:
  - Four proof-step / optimization discrepancies in the preprint are formally disproved under
    standard Lean axioms and sharply repaired in [Formalization Notes](#formalization-notes).
  - Minor typographical slips in the compiled TeX: `main.tex:274` prints $x$ in place of $x_0$ in
    the second $M_k$ branch of Proposition 0.2, and `main.tex:392` prints a stray
    `\sum_{k=1}^{+\infty}` inside the definition of the summand $h_k(x)$ in Proposition 1.2; the
    intended expressions are used in `isMaxOn_derivSeriesTerm₂_Ioc` and `invGammaLowerTerm`.
- **Non-theorem context & numerical experiments**:
  - Kolmogorov's (1933) empirical-process limit $\lim_{n \to \infty} \mathrm{P}(D_n \le x) = \Lambda(x)$
    is cited background exposition rather than proved in the paper.
  - Section 4's numerical minimization for $(\alpha^*, \beta^*)$ and the empirical simulation study
    ($100$ runs of $10^6$ draws, elapsed time, and sample mean/variance) are numerical procedures
    outside the theorem proofs; exact theoretical acceptance probabilities $1/M$ and decimal
    brackets for the reported $M$ and Marsaglia et al. (2003) moment formulas are proved.

## Module Map

| Module | Main Contents | Source Correspondence |
| :--- | :--- | :--- |
| [Papers/arxiv-2208.13598.lean](Papers/arxiv_2208_13598/) | Root umbrella re-exporting all modules | Full paper |
| [Basic.lean](Papers/arxiv_2208_13598/Basic.lean) | `kolmogorovCDF₁`, `kolmogorovCDF₂`, Jacobi theta identity, term defs, Leibniz/Moore–Osgood helpers | §1, §2 (Eqs. 1–2), §3 |
| [Density.lean](Papers/arxiv_2208_13598/Density.lean) | Props. 0.1–0.2, domain failure remarks, `HasDerivAt`, `kolmogorovPDF₁_eq_kolmogorovPDF₂`, positivity | §2 |
| [LawAndMixture.lean](Papers/arxiv_2208_13598/LawAndMixture.lean) | Integrability, `kolmogorovMeasure`, Brownian bridge law/PDF, Andrews–Mallows / Stefanski mixture | §1, §1.1, §2 |
| [InverseGammaProposal.lean](Papers/arxiv_2208_13598/InverseGammaProposal.lean) | Eqs. (6)–(7), Props. 1.1–1.2, Prop. 1.1/1.2 disproofs & repairs, Inverse-Gamma rejection exactness | §3.1 |
| [GammaProposal.lean](Papers/arxiv_2208_13598/GammaProposal.lean) | Eqs. (8)–(9), Props. 2.1–2.2 / 3.2.1–3.2.2, Prop. 2.1/2.2 disproofs & repairs, Gamma rejection exactness | §3.2, Appendix |
| [TruncationAndErrata.lean](Papers/arxiv_2208_13598/TruncationAndErrata.lean) | `kBar₁`, `kBar₂`, `kStar`, `kolmogorovPDFApprox`, truncation bounds, $k^* = 15$ optimality, errata | §2 (189), §4 (544–594) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2208_13598'
lake exe axioms --module 'Papers.arxiv_2208_13598'
```

## Formalization Notes

Formal discrepancy notes for Paolo Onorati and Brunero Liseo,
*A Random Number Generator for the Kolmogorov Distribution*
(`main.tex`, `arXiv:2208.13598v1`).

All proposition statements in the paper (compiled as Propositions 0.1, 0.2, 1.1, 1.2, 2.1, 2.2,
and Appendix Propositions 3.2.1–3.2.2) and the overall admissibility and minimax-$k^*$ claims hold;
the items below record statement discrepancies in intermediate proof steps and in the Section 4
infimum optimization, each backed by a formal disproof theorem and sharp repair under standard Lean
axioms inside `namespace Papers.arxiv_2208_13598`.

1. **Reversed term-monotonicity inequality for Leibniz's criterion (`main.tex:189`, `334`, `620`,
   `arXiv:2208.13598v1`)**:
   - *Source statement*: In the proofs of Proposition 0.1 (`main.tex:189`),
     Proposition 1.1 (`main.tex:334`), and Proposition 2.1 / Proposition 3.2.1 (`main.tex:620`),
     the paper defines positive magnitudes $a_k(x) > 0$ and states $a_k(x) < a_{k+1}(x)$ if
     $k > 1 / (x\sqrt{2})$.
   - *Disproofs*: `Papers.arxiv_2208_13598.not_derivSeriesTerm₁_abs_lt_succ`
     (`TruncationAndErrata.lean`), `Papers.arxiv_2208_13598.not_invGammaUpperTerm_abs_lt_succ`
     (`InverseGammaProposal.lean`), and `Papers.arxiv_2208_13598.not_gammaUpperTerm_abs_lt_succ`
     (`GammaProposal.lean`), each witnessed at $x = 1, k = 1$ (with $x_0 = \alpha = \beta = 1$),
     where $1 / (1 \cdot \sqrt{2}) < 1$ holds while $|h_2(1)| < |h_1(1)|$
     (`derivSeriesTerm₁_abs_witness_at_one`, `invGammaUpperTerm_abs_two_lt_one`,
     `gammaUpperTerm_abs_2_1_lt_1_1`).
   - *Sharp repair*: The inequality goes in the opposite direction: $a_{k+1}(x) < a_k(x)$ whenever
     $1 / (x\sqrt{2}) \le k$ (`abs_derivSeriesTerm₁_succ_lt`, `invGammaUpperTerm_abs_succ_lt`,
     `gammaUpperTerm_abs_succ_lt`), which is what Leibniz's alternating-series error bound requires.
     Propositions 0.1, 1.1, and 2.1 are proved in full using this corrected monotonicity direction.

2. **Sign/absolute-value omission and reversed M-test inequality in lower-tail uniform convergence
   (`main.tex:402, 430` and `main.tex:697, 721`, `arXiv:2208.13598v1`)**:
   - *Source statement*: In Proposition 1.2 (`main.tex:402, 430`) and Proposition 2.2 / Proposition
     3.2.2 (`main.tex:697, 721`), the paper writes $h_k(x) \le a_k(x)$ (without $|h_k(x)|$) and
     asserts $M_k = \max_{0 < x \le x_0} b_k(x) \le \max_{0 < x \le x_0} h_k(x)$ (Prop. 1.2) and
     $M_k = \max_{0 < x \le x_0} a_k(x) \le a_k(x) \le h_k(x)$ (Prop. 2.2 / Prop. 3.2.2).
   - *Disproofs*: `Papers.arxiv_2208_13598.not_invGammaLowerTerm_abs_le_paper_bound`
     (`InverseGammaProposal.lean`) and
     `Papers.arxiv_2208_13598.not_abs_gammaLowerTerm_le_gammaLowerDom` (`GammaProposal.lean`),
     witnessed at $k = 1, x = x_0 = 4$ (and any $x_0 \ge 4$ for `gammaLowerTerm`), where
     $(2 \cdot 1 - 1)^2 \pi^2 / (4 \cdot 4^2) - 1 < -3/4$, making $|h_1(4)|$ strictly larger than
     the paper's positive dominating term (`invGammaLowerTerm_abs_gt_paper_bound`,
     `gammaLowerTerm_abs_gt_paper_bound`, `gammaLowerTerm_abs_gt_paper_bound_at_four`).
   - *Sharp repair*: Uniform convergence holds by the Weierstrass M-test on tail indices $k$
     satisfying $2x_0 \le (2k + 1)\pi$ (in 0-based indexing for $k + 1$), where every factor
     $(2(k+1)-1)^2 \pi^2 / (4x^2) - 1$ is nonnegative on $(0, x_0]$, giving $|h_k(x)| = h_k(x) \le
     \text{majorant}(x) \le M_k$ (`abs_gammaLowerTerm_le_gammaLowerDom` and tail restriction in
     `prop4_tendstoUniformlyOn_invGammaLowerTerm` and `prop6_tendstoUniformlyOn_gammaLowerTerm`).

3. **Out-of-domain argmax in Case 3 of Proposition 1.2 (`main.tex:474`, `arXiv:2208.13598v1`)**:
   - *Source statement*: For $\alpha < 3$ and $\beta > (3 - \alpha) x_0$, Proposition 1.2's second
     branch ($x_0 > (2k-1)^2 \pi^2 / (8\beta)$) gives $\arg\max_{0 < x \le x_0} b_k(x) =
     \beta / (3 - \alpha)$.
   - *Disproof*: `Papers.arxiv_2208_13598.invGammaLowerDom_case3_argmax_outside_domain`
     (`InverseGammaProposal.lean`) proves that under $\alpha < 3$ and $(3 - \alpha) x_0 < \beta$,
     the point $\beta / (3 - \alpha)$ does not lie in $(0, x_0]$, and the true argmax of
     `invGammaLowerDom` on $(0, x_0]$ is $x_0$.
   - *Sharp repair*: `Papers.arxiv_2208_13598.isMaxOn_invGammaLowerDom_of_lt_three_of_lt`
     establishes $x_0$ as the exact argmax across both branches in Case 3, leaving the tail
     bound for $k \ge \tilde{k}$ intact.

4. **Rounded threshold $x_0^* = 1.207$ vs. $\inf \arg\min_{x_0 > 0} k^*(x_0)$ at $\bar{x} = 745.13$
   (`main.tex:558, 572`, `arXiv:2208.13598v1`)**:
   - *Source statement*: Section 4 defines $x_0^* = \inf \{ \arg\min_{x_0 > 0} k^*(x_0) \}$ and
     reports $x_0^* = 1.207, k^* = 15$ for $\bar{x} = 745.13$.
   - *Disproof*: `Papers.arxiv_2208_13598.not_sInf_argmin_kStar_745_13_eq_1207`
     (`TruncationAndErrata.lean`), witnessed by `kStar_745_13_at_12065`, proves that
     $x_0 = 1.2065 < 1.207$ also achieves $k^*(1.2065) = 15$, so the infimum of the minimizing
     set is strictly smaller than $1.207$.
   - *Sharp repair*: `Papers.arxiv_2208_13598.fifteen_le_kStar_745_13`,
     `sqrt_div_32_lt_of_kStar_745_13_eq_fifteen`, and `sInf_argmin_kStar_745_13` prove that the
     minimum value of $k^*$ is $15$, that every minimizer satisfies
     $\sqrt{2 \cdot 745.13} / 32 < x_0$, and that
     $\inf \{ \arg\min_{x_0 > 0} k^*(x_0) \} = \sqrt{2 \cdot 745.13} / 32 \approx 1.20635$.
