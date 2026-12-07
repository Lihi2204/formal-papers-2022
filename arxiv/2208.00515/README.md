# Random Zeros Entire Functions (`arXiv:2208.00515`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuri Kondratiev, *Random zeros entire functions* (`arXiv:2208.00515`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

Every definition, lemma, equation, theorem, and remark in the compiled source (`main.tex`) is formalized using canonical shared carriers:

- **Weierstrass elementary factors and canonical products**: `Complex.weierstrassFactor` from `TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor` and `PaperLib.Complex.divisorCanonicalProduct` from `PaperLib.Analysis.Complex.HadamardFactorization.WeierstrassFactor`.
- **Configuration spaces and Poisson measures**: `ProbabilityTheory.PointConfig` and `ProbabilityTheory.poissonConfigMeasure` from `PaperLib.Probability.PointProcess.{PointConfiguration.Basic,PointConfiguration.MeasureBridge,PoissonConfigMeasure}` together with the Poisson random-measure and Campbell–Mecke API from `TauCeti.Probability.PointProcess.Poisson.*` and `PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic`.

### Minor Source Discrepancies & Explicit Hypotheses

- **Lemma 2.2 (`main.tex:280–287`)**: The compiled statement omits $p \ge 1$ and $z \ne 0$ for the strict inequality $\ln |E_p(z)| < A_p |z|^{p+1}/(1+|z|)$. Both boundary failures are formally disproved (`lemma_levin_strict_false_at_zero`, `lemma_levin_false_at_genus_zero`) and sharply repaired for $p \ge 1$ (`lemma_levin_bound_le`, `lemma_levin_bound_strict_of_ne_zero`, `lemma_levin_norm_bound`). All downstream theorems ($p \ge 2$) hold verbatim and are proved in full.
- **Remark 2.5 (`main.tex:354–358`)**: The informal generalization to another intensity measure $\sigma$ omits the mathematically necessary diffuse-measure hypothesis (`[NullSingletonClass σ]`) and exterior tail-integral finiteness (`htail`); both hypotheses are made explicit in `remark_general_intensity_entire`, and necessity counterexamples are formalized in `remark_general_intensity_counterexample_atomic` and `remark_general_intensity_counterexample_infinite_tail`.
- **Section 3 mark space (`main.tex:185, 371–399`)**: Following the paper's positive-integer convention $\mathbb{N} = \{1, 2, \dots\}$, `MarkedPoissonZeros.lean` uses `ℕ+` (`PNat`) as the mark space (`support_mark_eq_basePts`, `theorem_marked_poisson_zeros_entire`).

See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2208_00515/ElementaryFactors.lean`](Papers/arxiv_2208_00515/ElementaryFactors.lean) | §1 (Def. 1.1), §2 (Lemmas 2.1–2.2) | `elementaryFactor_zero`, `elementaryFactor_eq`, `lemma_rudin_bound`, `lemma_levin_strict_false_at_zero`, `lemma_levin_false_at_genus_zero`, `lemma_levin_bound_le`, `lemma_levin_bound_strict_of_ne_zero`, `lemma_levin_norm_bound`, `norm_clog_weierstrassFactor_le` |
| [`Papers/arxiv_2208_00515/PoissonZeros.lean`](Papers/arxiv_2208_00515/PoissonZeros.lean) | §2 (Eq. (2), Thm. 2.3, Rems. 2.4–2.6) | `liftedFun`, `laplaceFunctional_poissonConfigMeasure`, `integral_exp_liftedFun_poissonConfigMeasure`, `integral_liftedFun_poissonConfigMeasure`, `map_window_closedBall_compl_poissonConfigMeasure`, `poissonWeierstrassProduct`, `lintegral_inv_norm_pow_compl_closedBall_eq`, `theorem_poisson_zeros_entire`, `remark_log_series_tail_converges`, `remark_general_intensity_entire`, `remark_general_intensity_counterexample_atomic`, `remark_general_intensity_counterexample_infinite_tail`, `remark_simple_zeros_ae` |
| [`Papers/arxiv_2208_00515/MarkedPoissonZeros.lean`](Papers/arxiv_2208_00515/MarkedPoissonZeros.lean) | §3 (Marked space `Γ(ℂ, ℕ+)`, Thm. 3.1) | `IsMarkedConfig`, `MarkedConfig`, `MarkedConfig.support_mark_eq_basePts`, `measurableSet_isMarkedConfig`, `poissonConfigMeasure_prod_isMarkedConfig_eq_one`, `markedPoissonMeasure`, `markedPoissonWeierstrassProduct`, `lintegral_marked_tail_log_le`, `theorem_marked_poisson_zeros_entire`, `exists_marked_poisson_witness` |

## Source & Attribution

- **Title**: *Random zeros entire functions*
- **Author(s)**: Yuri Kondratiev
- **Copyright**: Copyright © 2022 Yuri Kondratiev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00515 (`arXiv:2208.00515v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Mathematical clarifications, boundary repairs, and notation conventions adopted when formalizing Yuri Kondratiev, *Random zeros entire functions* (`arXiv:2208.00515`, `main.tex`):

### 1. Lemma 2.2 (`main.tex:280–287`)

#### Literal compiled statement

> **Lemma 2.2 ([Levin]).** For all $z \in \mathbb{C}$,
> $$\ln |E_p(z)| < A_p \frac{|z|^{p+1}}{1 + |z|}.$$

#### Discrepancies

1. **Boundary equality at $z = 0$ (all $p \in \mathbb{N}$):** At $z = 0$, $E_p(0) = 1$, so both sides equal $0$ and the strict inequality $0 < 0$ is false for every genus $p \in \mathbb{N}$ and every real constant $A_p \in \mathbb{R}$.
   - Formal disproof (standard Lean axioms): `Papers.arxiv_2208_00515.lemma_levin_strict_false_at_zero` in `Papers/arxiv_2208_00515/ElementaryFactors.lean`.
2. **Failure at genus $p = 0$ (even in non-strict form):** For $p = 0$, $E_0(z) = 1 - z$, so $\ln |E_0(-R)| = \ln(1 + R) \to +\infty$ as $R \to +\infty$, whereas $A_0 \frac{R}{1 + R} \le \max(A_0, 0)$ remains bounded for every $A_0 \in \mathbb{R}$. Thus the bound requires $p \ge 1$ (matching Levin's textbook estimate for $p \ge 1$).
   - Formal disproof (standard Lean axioms): `Papers.arxiv_2208_00515.lemma_levin_false_at_genus_zero` in `Papers/arxiv_2208_00515/ElementaryFactors.lean`.

#### Sharp repair and downstream impact

For every genus $p \ge 1$, taking $A_p = 2(p + 1) > 0$:
- Non-strict inequality holds for all $z \in \mathbb{C}$:
  $$\ln |E_p(z)| \le A_p \frac{|z|^{p+1}}{1 + |z|}$$
  (`Papers.arxiv_2208_00515.lemma_levin_bound_le`), and in exponential form $|E_p(z)| \le \exp\bigl(A_p |z|^{p+1}/(1 + |z|)\bigr)$ without relying on totalized $\ln 0$ at $z = 1$ (`Papers.arxiv_2208_00515.norm_weierstrassFactor_le_exp_levin`).
- Strict inequality holds for all $z \ne 0$:
  $$\ln |E_p(z)| < A_p \frac{|z|^{p+1}}{1 + |z|}$$
  (`Papers.arxiv_2208_00515.lemma_levin_bound_strict_of_ne_zero`, `Papers.arxiv_2208_00515.norm_weierstrassFactor_lt_exp_levin`).

All downstream results in the paper (Theorem 2.3, Remarks 2.4–2.6, and Theorem 3.1) assume $p \ge 2$ and are unaffected by this discrepancy; they are proved in full.

### 2. Remark 2.5 (`main.tex:354–358`)

#### Tacit regularity and tail-integrability hypotheses

Remark 2.5 (`main.tex:354–358`) notes briefly that Theorem 2.3 generalizes from Lebesgue measure $m$ to "another intensity measure $\sigma$ for the Poisson random field." Earlier in §2 (`main.tex:227`), $\sigma$ is assumed to be a Radon measure on $\mathbb{C}$, which on the proper Polish space $\mathbb{C}$ is equivalent to `[IsLocallyFiniteMeasure σ]`. In addition, the formalization `remark_general_intensity_entire` explicitly includes two mathematically necessary hypotheses left tacit in the remark:

1. **Diffuse intensity (`[NullSingletonClass σ]`):** Simple point configurations $\gamma \in \Gamma(\mathbb{C})$ and the canonical product $\Pi_p(z, \gamma) = \prod_{x \in \gamma, x \neq 0} E_p(z/x)$ require $\sigma$ to be atomless (`NullSingletonClass σ`). Even for the finite Radon measure $\sigma = \delta_0$ (which trivially satisfies the exterior tail-integral bound), $(0 : \mathbb{C}) \in \gamma.\mathrm{pts}$ occurs with positive probability $e^{-1} > 0$, whereas $\Pi_p(0, \gamma) = 1 \ne 0$ everywhere (`Papers.arxiv_2208_00515.remark_general_intensity_counterexample_atomic`).
2. **Finite exterior tail integral (`htail`):** Convergence of the genus-$p$ Weierstrass product requires $\int_{B_{R_0}^c} |x|^{-(p+1)}\,d\sigma(x) < \infty$ for some $R_0 \in \mathbb{R}$. Without this hypothesis, even a locally finite atomless measure $\sigma$ can yield $\Pi_p(1, \gamma) = 0$ almost surely while $1 \notin \gamma.\mathrm{pts}$ (`Papers.arxiv_2208_00515.remark_general_intensity_counterexample_infinite_tail`).

### 3. Section 3 Mark Space Convention (`main.tex:185, 371–399`)

Throughout `main.tex`, $\mathbb{N}$ denotes the positive integers $\{1, 2, \dots\}$: Definition 1.1 (`main.tex:185`) defines $E_0$ separately from $E_p$ for $p \in \mathbb{N}$, and §3 (`main.tex:371–386`) introduces pairs $(x, n_x) \in \mathbb{C} \times \mathbb{N}$ where "$n_x$ [is] the multiplicity for each zero $x \in \gamma$." Accordingly, `Papers/arxiv_2208_00515/MarkedPoissonZeros.lean` uses Lean's positive integers `ℕ+` (`PNat`) as the mark space of `MarkedConfig`, ensuring every marked point $(x, n_x)$ has positive multiplicity $n_x \ge 1$ (`MarkedConfig.support_mark_eq_basePts`) and `theorem_marked_poisson_zeros_entire` matches the paper's domain 1-to-1.
