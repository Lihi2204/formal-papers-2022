# Representation of Weakly Maxitive Monetary Risk Measures and Their Rate Functions (`arXiv:2207.05982v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following three discrepancies appear in the compiled LaTeX source `submissionJMAA.tex` of José Miguel Zapata, *"On the representation of weakly maxitive monetary risk measures and their rate functions"* (`arXiv:2207.05982v2`).

### 1. Omitted Essential-Smoothness Hypothesis in Section 4, Examples 4.12(2)

- **Source location**: `submissionJMAA.tex`, Section 4, Examples 4.12(2), lines 892–896 (`arXiv:2207.05982v2`).
- **Note**: Line 892 lists four conditions `(a)`–`(d)` for a family $(\underline{\phi}, \overline{\phi})$ on $E = \mathbb{R}^d$ with $\mathcal{H} = (\mathbb{R}^d)^*$:
  - `(a)` $\underline{\phi}(y) = \overline{\phi}(y)$ for all $y \in (\mathbb{R}^d)^*$,
  - `(b)` $0 \in \mathrm{int}(D_\Lambda)$ where $\Lambda(y) := \overline{\phi}(y)$,
  - `(c)` $\Lambda$ is lower semicontinuous,
  - `(d)` $\Lambda$ is essentially smooth (Dembo–Zeitouni, Definition 2.3.5).
  Lines 894 and 896 then state that `(a)`–`(c)` imply (4.2) (`HasRichExposedPoints`) and can replace (4.2) in Theorem 4.7, omitting condition `(d)`. Without essential smoothness, exposed points can be confined to extreme points of the effective domain of $\Lambda^*$, so richness fails on open sets intersecting the relative interior.
- **Lean counterexample**: `Papers.arxiv_2207_05982.example49_missing_essential_smoothness_counterexample` in [`LinearExamples.lean`](Papers/arxiv_2207_05982/LinearExamples.lean) instantiates $E = \mathbb{R}^1$ (`Fin 1 → ℝ`) with the two-point maximum functional `twoPointMaxRisk` ($\underline{\phi}(g) = \overline{\phi}(g) = \max(g(0), g(e_0))$), verifies joint maxitivity (`SatisfiesJointMaxitivity`), tightness (`IsTightConcentration`), and all three conditions `(a)`–`(c)`, computes $\Lambda(y) = \max(0, y(e_0))$ and $\Lambda^*(x) = 0$ on $[0, 1]$ and $\infty$ outside $[0, 1]$, and shows that the exposed locus is contained in $\{0, e_0\}$, so `HasRichExposedPoints` fails on the open interval $(0, 1)$.
- **Formalized statement**: `Papers.arxiv_2207_05982.hasRichExposedPoints_of_isEssentiallySmooth` in [`LinearExamples.lean`](Papers/arxiv_2207_05982/LinearExamples.lean) restores condition `(d)` (`IsEssentiallySmooth (dualCumulant φ_up)`) and proves `HasRichExposedPoints` via the gradient map $\nabla \Lambda$ on $\mathrm{int}(D_\Lambda)$ (Dembo–Zeitouni, Theorem 2.3.6(c)).

### 2. Index Domain $a \ge 0$ vs. $a \in \mathbb{R}$ in Section 5, Example 5.5

- **Source location**: `submissionJMAA.tex`, Section 5, Example 5.5, line 1069 vs. lines 1074 and 1088 (`arXiv:2207.05982v2`).
- **Note**: Line 1069 defines the family $\mathcal{H}_2 := \{f_a : a \ge 0\}$ where $f_a(x) := |a| - 2|x - a|$, whereas lines 1074 and 1088 index $f_a$ over all $a \in \mathbb{R}$ and conclude $\overline{\psi}_{\mathcal{H}_2}^*(x) = \sup_{a \in \mathbb{R}} f_a(x) = |x|$ for all $x \in \mathbb{R}$. When $a$ is restricted to $a \ge 0$, for $x = -1$ one has $f_a(-1) = a - 2(a + 1) = -a - 2 \le -2$ for all $a \ge 0$, so $\sup_{a \ge 0} f_a(-1) = -2 \ne |-1| = 1$.
- **Lean counterexample**: `Papers.arxiv_2207_05982.example55_nonneg_index_erratum_witness` in [`SublinearLDP.lean`](Papers/arxiv_2207_05982/SublinearLDP.lean) (together with `iSup_invertedVFun_nonneg_neg_one` in [`LaplaceMeasure.lean`](Papers/arxiv_2207_05982/LaplaceMeasure.lean)) proves that $\sup_{a \ge 0} f_a(-1) = -2$, whereas $\sup_{a \in \mathbb{R}} f_a(-1) = |-1| = 1$.
- **Formalized statement**: `Papers.arxiv_2207_05982.iSup_invertedVFun_real` in [`LaplaceMeasure.lean`](Papers/arxiv_2207_05982/LaplaceMeasure.lean) and `Papers.arxiv_2207_05982.isExposingFamily_laplaceSublinearSeq_invertedVFun` in [`SublinearLDP.lean`](Papers/arxiv_2207_05982/SublinearLDP.lean) index `invertedVFun` over all $a \in \mathbb{R}$, recovering $\sup_{a \in \mathbb{R}} f_a(x) = |x|$ for all $x \in \mathbb{R}$.

### 3. Supremum vs. Infimum in the LDP Upper Bound of Section 5, Example 5.5

- **Source location**: `submissionJMAA.tex`, Section 5, Example 5.5, line 1101 (`arXiv:2207.05982v2`).
- **Note**: Line 1101 writes the large deviation upper bound for $X_n \sim \mathrm{Laplace}(0, 1/n)$ on a Borel set $A \subseteq \mathbb{R}$ as
  $$\limsup_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in A) \le -\sup_{y \in \mathrm{cl}(A)} |y|$$
  rather than $-\inf_{y \in \mathrm{cl}(A)} |y|$. On $A = [0, 1]$, $\mathbb{P}(X_n \in [0, 1]) = \frac{1}{2}(1 - e^{-n})$, so $\limsup_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in [0, 1]) = 0 = -\inf_{y \in [0, 1]} |y|$, whereas $-\sup_{y \in [0, 1]} |y| = -1 < 0$.
- **Lean counterexample**: `Papers.arxiv_2207_05982.example55_sup_vs_inf_upper_bound_erratum_witness` in [`SublinearLDP.lean`](Papers/arxiv_2207_05982/SublinearLDP.lean) proves on $A = [0, 1]$ that $\limsup_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in [0, 1]) = 0 = -\inf_{y \in \mathrm{cl}([0, 1])} |y|$ and refutes the inequality $\le -\sup_{y \in \mathrm{cl}([0, 1])} |y| = -1$.
- **Formalized statement**: `Papers.arxiv_2207_05982.laplaceSublinearSeq_hasSublinearLDP_and_LP` and `Papers.arxiv_2207_05982.laplaceScaleMeasure_hasLDP_and_isGoodRateFunction` in [`SublinearLDP.lean`](Papers/arxiv_2207_05982/SublinearLDP.lean) establish the LDP with the infimum upper bound $-\inf_{y \in \mathrm{cl}(A)} |y|$.

## Source & Attribution

- **Title**: *On the representation of weakly maxitive monetary risk measures and their rate functions*
- **Author**: José Miguel Zapata
- **Source**: [`arXiv:2207.05982v2`](https://arxiv.org/abs/2207.05982) (`submissionJMAA.tex`, submitted 13 July 2022)
- **License**: Original paper copyright (c) 2022 José Miguel Zapata, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This Lean 4 formalization is an adapted work provided without warranties (see Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)); no endorsement by the original author is implied.

## Overview & Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries, and examples across Sections 1–5 and Appendix A of `arXiv:2207.05982v2` in Lean 4 (`v4.36.0`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2207_05982`, and the large-deviation statements interoperate directly with `TauCeti.Probability.IsGoodRateFunction`, `TauCeti.Probability.IsExponentiallyTight`, and `TauCeti.Probability.HasLDP`.

Three localized discrepancies in `arXiv:2207.05982v2` (an omitted essential-smoothness hypothesis in Examples 4.12(2), an index-domain sign typo $a \ge 0$ vs. $a \in \mathbb{R}$ in Example 5.5, and a $\sup$ vs. $\inf$ typo in the LDP upper bound of Example 5.5) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Location (`submissionJMAA.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2207_05982.*`) |
| --- | --- | --- |
| Section 2: maxitive integration, concentrations, duality bounds, minimal rate function, Bryc's proposition (Theorem 2.1, Propositions 2.2, 2.3, 2.6) | [`MaxitiveIntegral.lean`](Papers/arxiv_2207_05982/MaxitiveIntegral.lean) | `BorelBotFun`, `IsConcentration`, `IsMaxitiveConcentration`, `IsWeaklyMaxitiveConcentration`, `IsTightConcentration`, `convexIntegral`, `duality_lower_iff`, `duality_upper_iff`, `minRateFunction`, `neg_coe_minRateFunction_eq_biInf_isOpen`, `minRateFunction_bounds_of_tight_weaklyMaxitive`, `isGoodRateFunction_minRateFunction` |
| Section 3 & Appendix A: integral representations of maxitive and weakly maxitive monetary risk measures (Theorems 3.1, 3.3, 3.5; Lemma 3.4), and Appendix A, Proposition A.1 | [`RiskRepresentation.lean`](Papers/arxiv_2207_05982/RiskRepresentation.lean) | `IsBorelMonetaryRiskMeasure`, `IsMaxitiveRiskMeasure`, `IsWeaklyMaxitiveRiskMeasure`, `riskConcentration`, `InExpDomain`, `InContExpDomain`, `IsMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAbove`, `IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_isBoundedAboveCont`, `IsMaxitiveRiskMeasure.eq_convexIntegral_of_inExpDomain`, `IsWeaklyMaxitiveRiskMeasure.eq_convexIntegral_of_inContExpDomain`, `HasRiskPairLDP`, `HasRiskPairLP`, `HasRiskPairLDP.hasRiskPairLP` |
| Section 4: joint maxitivity (Assumption 4.1, Remark 4.2), $\mathcal{H}$-conjugate, $\mathcal{H}$-exposed points (Lemmas 4.9–4.10, Proposition 4.11), and main representation theorem (Theorem 4.7) | [`MainResult.lean`](Papers/arxiv_2207_05982/MainResult.lean) | `SatisfiesJointMaxitivity`, `IsWeaklyMaxitiveRiskMeasure.satisfiesJointMaxitivity`, `conjugateOn`, `IsHExposingFun`, `IsHExposed`, `exposedLocus`, `HasRichExposedPoints`, `SatisfiesJointMaxitivity.minRateFunction_eq_conjugateOn_of_mem_exposedLocus`, `SatisfiesJointMaxitivity.riskConcentration_closed_le_neg_iInf_conjugateOn`, `SatisfiesJointMaxitivity.neg_iInf_exposedLocus_le_riskConcentration_open`, `SatisfiesJointMaxitivity.hasRiskPairLDP_and_LP_of_hasRichExposedPoints` |
| Section 4, Examples 4.12: Hausdorff TVS dual, finite-dimensional essential smoothness (Dembo–Zeitouni Theorem 2.3.6(c)), and exposing families | [`LinearExamples.lean`](Papers/arxiv_2207_05982/LinearExamples.lean) | `dualContinuousSet`, `dualCumulant`, `fenchelConjugateDual`, `conjugateOn_dualContinuousSet_eq_fenchelConjugateDual`, `SatisfiesJointMaxitivity.tvs_minRateFunction_and_bounds`, `twoPointMaxRisk`, `example49_missing_essential_smoothness_counterexample`, `IsEssentiallySmooth`, `hasRichExposedPoints_of_isEssentiallySmooth`, `IsExposingFamily`, `IsExposingFamily.minRateFunction_and_LDP_LP` |
| Section 5 (lines 949–987; Example 5.1, Lemma 5.2): $B_+(E)$, Borel sublinear expectations, credal upper expectations, and principle of the largest term | [`SublinearBase.lean`](Papers/arxiv_2207_05982/SublinearBase.lean) | `BorelNNRealFun`, `IsBorelSublinearExpectation`, `sublinearCapacity`, `credalBorelExpectation`, `probBorelExpectation`, `limsup_inv_nat_mul_log_fin_sum_le`, `liminf_inv_nat_mul_log_fin_sum_le` |
| Section 5, Example 5.5: centered Laplace($1/n$) densities, measures, tail asymptotics, linear MGF limits, and inverted-V exposing maps | [`LaplaceMeasure.lean`](Papers/arxiv_2207_05982/LaplaceMeasure.lean) | `laplaceScaleDensity`, `laplaceScaleMeasure`, `laplaceSublinearSeq`, `tendsto_inv_nat_mul_log_laplaceScaleMeasure_compl_Icc`, `tendsto_inv_nat_mul_log_lintegral_exp_mul_of_abs_lt_one`, `invertedVFun`, `iSup_invertedVFun_real`, `tendsto_inv_nat_mul_log_lintegral_exp_invertedVFun` |
| Section 5 (Lemma 5.3, Theorem 5.4, Example 5.5), Remark 4.8, and Section 1 (Theorem 1.1) | [`SublinearLDP.lean`](Papers/arxiv_2207_05982/SublinearLDP.lean) | `lowerAsymptoticEntropy`, `upperAsymptoticEntropy`, `satisfiesJointMaxitivity_asymptoticEntropy`, `IsSublinearExpTight`, `HasSublinearLDP`, `HasSublinearLP`, `theorem_5_4`, `theorem_1_1`, `theorem_1_1_tauCeti_hasLDP`, `exposedLocus_laplaceSublinearSeq_dualContinuousSet`, `laplaceSublinearSeq_hasSublinearLDP_and_LP`, `laplaceScaleMeasure_hasLDP_and_isGoodRateFunction`, `example55_nonneg_index_erratum_witness`, `example55_sup_vs_inf_upper_bound_erratum_witness` |
