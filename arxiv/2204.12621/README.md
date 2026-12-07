# Formalization of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthieu Dolbeault, David Krieg, and Mario Ullrich, *"A sharp upper bound for sampling numbers in $L_{2}$"* (`arXiv:2204.12621v2`, DOI `10.1016/j.acha.2022.12.001`).

## Source & Attribution

- **Title**: *A sharp upper bound for sampling numbers in $L_{2}$*
- **Author(s)**: Matthieu Dolbeault, David Krieg, Mario Ullrich
- **Copyright**: Copyright © 2022 Matthieu Dolbeault, David Krieg, Mario Ullrich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12621 (`arXiv:2204.12621v2`); DOI: https://doi.org/10.1016/j.acha.2022.12.001; Appl. Comput. Harmon. Anal. 63 (2023), 113 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Non-Vacuity

All definitions, intermediate lemmas, propositions, main theorems, corollaries, and examples from `main.tex` (`arXiv:2204.12621v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2204_12621` and exported via `Papers/arxiv_2204_12621.lean`.

- **Non-vacuity**: Joint intended-domain non-vacuity witnesses (`Papers.arxiv_2204_12621.nonvacuity_main_theorem_and_local`, `Papers.arxiv_2204_12621.nonvacuity_thm_non_Hilbert_and_boundary`, `Papers.arxiv_2204_12621.nonvacuity_ex_tp`) verify all hypotheses simultaneously on infinite-rank Walsh RKHS and dyadic function classes.

## Formalization Notes

All items below concern the compiled LaTeX source `main.tex` (`arXiv:2204.12621v2`, DOI `10.1016/j.acha.2022.12.001`).

1. **Missing initial sample-size lower bound in `prop:subsampling` (`main.tex:846-869`, proof at `main.tex:1032-1033`)**:
   - *Source statement*: Proposition `\ref{prop:subsampling}` quantifies over arbitrary $n, m \in \mathbb{N}$ under $\|y_i\|_2^2 \le 2m$ and operator-norm proximity $\frac{1}{2}$ to $\mathrm{diag}(I_m, \Lambda)$ (`\eqref{eq:prop}`), without stating a lower bound on $n$ in terms of $m$. In the proof (`main.tex:1032-1033`), `lemma_subsample` is invoked with $\delta = 2m$ and $\alpha = n/2$, asserting $\alpha > 100\delta$ (equivalently $n > 400m$).
   - *Counterexample*: `Papers.arxiv_2204_12621.not_prop_subsampling_without_fourHundred_mul_lt` (`Papers/arxiv_2204_12621/Subsampling.lean`) proves under standard Lean axioms that taking $n = 1$, $m = 1$, $y_0 = e_0 \in \ell^2(\mathbb{N}_0)$, and $\Lambda = 0$ satisfies every literal hypothesis of `\ref{prop:subsampling}` with zero approximation discrepancy, yet any $J \subseteq \{0\}$ satisfies $(1^{-1}\sum_{i \in J} y_i y_i^*)_{<1} \le 1 < 50 \le c_2$.
   - *Sharp repair*: `Papers.arxiv_2204_12621.prop_subsampling` restores `1 ≤ m` and `400 * m < n` (as supplied by the concentration sample size $n = \lfloor 10000\, m \log(m+1) \rfloor$ in Section 5) and proves the full conclusion with $c_1 \le 43200$, $c_2 \ge 50$, and $c_3 \le 21600$. All downstream theorems (`main_theorem_local`, `main_theorem`, `cor_Hilbert`, `thm_non_Hilbert`, `thm_non_Hilbert_boundary`, `cor_non_Hilbert`, and `ex_tp`) follow unconditionally from the repaired proposition.

2. **Missing $L^2$-boundedness assumption in the `otherwise` branch of `cor:non-Hilbert` (`main.tex:407-424`, `\eqref{eq:UBg2}`)**:
   - *Source statement*: Corollary `\ref{cor:non-Hilbert}` defines $a_n \lesssim b_n$ to mean $a_n \le c b_n$ for all but finitely many $n \in \mathbb{N}$ (`main.tex:350-352`) and asserts $g_n(F) \lesssim 1$ in the `otherwise` regime ($0 < \alpha < 1/2$, or $\alpha = 1/2$ and $\beta \le 1$) assuming only Assumption A and $d_n(F) \lesssim n^{-\alpha} (\log n)^{-\beta}$. Because tail asymptotic control of $d_n(F)$ for $n \ge N_0$ leaves $d_0(F) = \sup_{f \in F} \|f\|_{L^2(\mu)}$ unconstrained, $F$ need not be $L^2$-bounded in the `otherwise` regime.
   - *Counterexample*: `Papers.arxiv_2204_12621.not_cor_non_Hilbert_without_bounded` (`Papers/arxiv_2204_12621/GeneralClasses.lean`) proves under standard Lean axioms that `unboundedLogLogDyadicClass` satisfies Assumption A on `[0, 1)` with Lebesgue measure and $d_n(F) \le C_0 n^{-\alpha} (\log n)^{-\beta}$ for all sufficiently large $n$ in every `otherwise` parameter regime, yet $g_n(F) = \top$ for every $n \in \mathbb{N}$.
   - *Sharp repair*: `Papers.arxiv_2204_12621.cor_non_Hilbert` includes the explicit $L^2(\mu)$-boundedness assumption `∀ f ∈ F, eLpNorm f 2 μ ≤ ENNReal.ofReal B` in the `otherwise` branch (producing $g_n(F) \le B$, and matching the sharpness examples in Section 7), while keeping the $\alpha > 1/2$ and $(\alpha = 1/2, \beta > 1)$ branches unchanged (`cor_non_Hilbert_gt`, `cor_non_Hilbert_eq`).

3. **Parameter range wording in `cor:Hilbert` (`main.tex:333-348`)**:
   - *Note*: `main.tex:339` writes "for some $\alpha \ge 1/2$, $\beta \in \mathbb{R}$ and $c > 0$", whereas `\eqref{eq:UBg}` (`main.tex:341-345`) covers only the two branches $\alpha > 1/2$ ($\beta \in \mathbb{R}$) and $\alpha = 1/2$ with $\beta > 1/2$, and $c$ is unused in the statement. `Papers.arxiv_2204_12621.cor_Hilbert` (`Papers/arxiv_2204_12621/HilbertCorollaries.lean`) takes the exact branch condition `1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < β)` matching `\eqref{eq:UBg}`.

## Module Structure

- `Papers/arxiv_2204_12621.lean`: top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2204_12621/RKHSSetting.lean`: Section 1–2 finite-trace RKHS embedding $H \to L^2(\mu)$, trace–energy equivalence, ordered SVD, null-excised subdomain, Fourier series, spectral projections $P_m$, and finite-rank lemma.
- `Papers/arxiv_2204_12621/Concentration.lean`: Section 3 importance sampling density $\rho_m$, feature vectors $y_x \in \ell^2(\mathbb{I})$, covariance operator, and `lemma_concentration`.
- `Papers/arxiv_2204_12621/SubsamplingOperators.lean`: Section 4 block operators $\mathrm{diag}(I_m, \Lambda)$, top-left submatrices, and `lemma_subsample`.
- `Papers/arxiv_2204_12621/Subsampling.lean`: Section 4 finite-dimensional reduction, identity padding, repaired `prop_subsampling`, and `not_prop_subsampling_without_fourHundred_mul_lt`.
- `Papers/arxiv_2204_12621/MainTheorem.lean`: Section 5 weighted least-squares recovery, `main_theorem_local`, `main_theorem`, and `main_theorem_sq`.
- `Papers/arxiv_2204_12621/GeneralClassesBase.lean`: Section 6.1 `lem_basis`, full-measure domain comap transfer, and `WeightedOrthoRKHS`.
- `Papers/arxiv_2204_12621/DyadicIntervals.lean`: dyadic subintervals, Haar indicators, and dyadic approximation helpers.
- `Papers/arxiv_2204_12621/DyadicExamples.lean`: Section 7 `Example \ref{ex1}` (`dyadicClass`) and `Example \ref{ex2}` (`logLogDyadicClass`).
- `Papers/arxiv_2204_12621/HilbertCorollaries.lean`: Section 5.1 dyadic-shell tail bound, `cor_Hilbert`, Walsh orthonormal system, and Walsh RKHS sharpness witnesses.
- `Papers/arxiv_2204_12621/NonHilbertTheorems.lean`: Section 6 `thm_non_Hilbert` and `thm_non_Hilbert_boundary`.
- `Papers/arxiv_2204_12621/TensorProducts.lean`: Section 8 tensor-product RKHS `FinTensorProdSpace` SVD and hyperbolic-cross counting.
- `Papers/arxiv_2204_12621/GeneralClasses.lean`: Section 6.3 repaired `cor_non_Hilbert`, sharpness across all three regimes, and `not_cor_non_Hilbert_without_bounded`.
- `Papers/arxiv_2204_12621/Examples.lean`: Section 8 `ex_tp`, `ex_tp_asymp`, and joint intended-domain non-vacuity theorems.

Supporting library modules added in `PaperLib/`:
- `PaperLib/Analysis/Approximation/ExtendedWidth.lean`: extended Kolmogorov, linear, and nonlinear approximation widths.
- `PaperLib/Analysis/Approximation/SamplingNumber.lean`: $L^2$ sampling numbers $g_n(F)$ and Assumption A (`Function.IsAssumptionA`).
- `PaperLib/Analysis/Fourier/RademacherMenchov/{Basic,Convergence,Witnesses}.lean`: Rademacher–Menshov orthogonal series maximal inequality (`MeasureTheory.lintegral_dyadicMax_sq_le`), $L^2$ and $\mu$-a.e. convergence (`MeasureTheory.rademacherMenchov_hasSum_Lp`, `MeasureTheory.rademacherMenchov_ae_tendsto_tsum`, `MeasureTheory.rademacherMenchov_ae_tendsto_of_hasSum_Lp_of_summable_nat_mul_sq`), and Menchov logarithmic sharpness (`MeasureTheory.not_exists_uniform_dyadicMax_sq_bound`).
- `PaperLib/Analysis/Matrix/KadisonSingerPartition.lean`: Marcus–Spielman–Srivastava two-partition theorem and iterated Nitzan–Olevskii–Ulanovskii subsampling corollaries.
- `PaperLib/Probability/Concentration/MendelsonPajorCovariance.lean`: Mendelson–Pajor empirical covariance operator-norm tail inequality.
