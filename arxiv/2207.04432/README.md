# Simple Weight Modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$ (`arXiv:2207.04432`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Simple weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$*
- **Author(s)**: Yikun Zhou, Yilan Tan, Limeng Xia
- **Copyright**: Copyright © 2023 Yikun Zhou, Yilan Tan, Limeng Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.04432 (`arXiv:2207.04432v2`); DOI: https://doi.org/10.1142/s0219498824502347; Journal of Algebra and Its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Reusable `PaperLib` Foundations
- [`PaperLib/Algebra/QuantumGroup/Yangian/Sl2Weight.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuantumGroup/Yangian/Sl2Weight.lean): $h_0$-weight spaces `Yangian.sl2WeightSpace`, weight-module predicate `Yangian.IsSl2WeightModule`, lowest-weight predicate `Yangian.IsSl2LowestWeightModule`, and raising/lowering/Cartan weight-shift lemmas on `Yangian.YangianSl2`.
- [`PaperLib/Algebra/QuantumGroup/Yangian/Sl2Eval.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuantumGroup/Yangian/Sl2Eval.lean): Chari–Pressley finite-dimensional evaluation modules `Yangian.Sl2EvalModule m a` ($W_m(a)$) and the canonical $\mathfrak{sl}_2$-triple `Yangian.isSl2Triple_sl2`.
- [`PaperLib/Algebra/QuantumGroup/Yangian/Sl2LowGenerators.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuantumGroup/Yangian/Sl2LowGenerators.lean): Levendorskii–Guay low-degree generator presentation `Yangian.liftSl2FromLow` from $\{e_0, f_0, h_0, t\}$ with $t = h_1 - \frac{1}{2} h_0^2$, recursive formulas, and low-generator extensionality `Yangian.sl2_hom_ext_lowGenerators`.
- [`PaperLib/Algebra/QuantumGroup/Yangian/Sl2Coproduct.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/QuantumGroup/Yangian/Sl2Coproduct.lean): Hopf-algebra coproduct `Yangian.sl2Coproduct`, coassociativity `Yangian.sl2Coproduct_coassoc`, and the bundled tensor-product module `Yangian.Sl2Tensor`.

### Paper Formalization (`namespace Papers.arxiv_2207_04432`)
- [`Papers/arxiv_2207_04432/Preliminary.lean`](Papers/arxiv_2207_04432/Preliminary.lean): Section 2 (`def2_1_relations`, `lemma2_2_coproduct`, `corollary2_3_sl2Triple`, `corollary23Sl2Equiv`, `lemma2_4_step_xPlus`, `lemma2_4_step_xMinus`, `lemma2_4_h_eq`, `lemma2_4_adjoin_lowGenerators`, `IsHighestWeightModule`, `IsLowestWeightModule`, `vermaGen_sl2_ne_zero`, `vermaModule_isHighestWeightModule`, `vermaHomSl2`, `vermaHom_sl2_surjective`, `lemma2_6_fundEvalModule`, `corollary2_7_w1a`, `lemma2_9_h_mem`, `lemma2_9_xPlus_mem`, `lemma2_9_xMinus_mem`, `aCoeff`, `sl2Casimir`, `IsSl2DenseBasis`).
- [`Papers/arxiv_2207_04432/Sl2WeightModules.lean`](Papers/arxiv_2207_04432/Sl2WeightModules.lean): Weight decomposition and 1-dimensionality of extreme weight spaces for highest-weight, lowest-weight, Verma, and finite-dimensional simple $\mathrm{Y}(\mathfrak{sl}_{2})$-modules.
- [`Papers/arxiv_2207_04432/MazorchukDenseSl2.lean`](Papers/arxiv_2207_04432/MazorchukDenseSl2.lean): Unconditional proof of **Lemma 2.10** (`lemma2_10_sl2_dense_basis`, Mazorchuk Theorem 3.4.1) via the $\mathfrak{sl}_2$ Casimir operator and resolvent uncountability.
- [`Papers/arxiv_2207_04432/WeightSubmodule.lean`](Papers/arxiv_2207_04432/WeightSubmodule.lean): Lagrange-interpolation weight-component projection for $\mathrm{Y}(\mathfrak{sl}_{2})$-submodules (`submodule_mem_weight_component`).
- [`Papers/arxiv_2207_04432/DenseRecurrences.lean`](Papers/arxiv_2207_04432/DenseRecurrences.lean): Section 3 — recurrences `(e17)` and `(e18)`, `denseCoeffB`, and **Proposition 3.1** (`proposition3_1_closed_form`, `proposition3_1_real_interval`).
- [`Papers/arxiv_2207_04432/DenseModules.lean`](Papers/arxiv_2207_04432/DenseModules.lean): Explicit dense modules `DenseModule μ τ bμ hμ` ($V(\mu, \tau, b_\mu)$), weight-space 1-dimensionality, irreducibility (`DenseModule.isSimpleModule`), infinite-dimensionality (`DenseModule.infinite_dimensional`), uniqueness (`DenseModule.isoOfDenseBasis`), and `DenseModule.nonvacuity`.
- [`Papers/arxiv_2207_04432/Section4Annihilation.lean`](Papers/arxiv_2207_04432/Section4Annihilation.lean): Section 4 non-annihilation lemmas (`exists_xPlus_annihilated_impossible`, `exists_xMinus_annihilated_impossible`).
- [`Papers/arxiv_2207_04432/Section4Chain.lean`](Papers/arxiv_2207_04432/Section4Chain.lean): Section 4 chain lemmas — **Lemma 4.1**, **Corollary 4.2**, both TikZ chain diagrams (`diagram1_chain_relations`, `diagram2_chain_relations`), **Lemma 4.3**, **Proposition 4.4**, **Proposition 4.5**, `chainVec`, **Lemma 4.6**, and **Proposition 4.7**.
- [`Papers/arxiv_2207_04432/Classification.lean`](Papers/arxiv_2207_04432/Classification.lean): Section 4 & Main **Theorem 1.1** (`theorem1_1_classification`), `theorem1_1_nonvacuity`, and `theorem1_1_real_interval_counterexample`.
- [`Papers/arxiv_2207_04432/TwoDimWeightModules.lean`](Papers/arxiv_2207_04432/TwoDimWeightModules.lean): Section 5 — tensor product $U = V(\mu, \tau, b_\mu) \otimes W_1(r)$ on `Sl2Tensor`, uniform 2-dimensionality (`twoDim_isWeightModule_and_finrank_two`), **Lemma 5.1** (`lemma5_1_submodule_eq_top`), `twoDim_h1_actions`, and `twoDim_nonvacuity`.
- [`Papers/arxiv_2207_04432/TwoDimSimplicity.lean`](Papers/arxiv_2207_04432/TwoDimSimplicity.lean): Section 5 — **Theorem 5.2** (`theorem5_2_simplicity_iff`, `theorem5_2_simplicity_iff_pm_sqrt`), `theorem5_2_nonvacuity`, and `real_coset_representative_counterexample`.

## Formalization Notes

Source inspected: `main.tex` (Yikun Zhou, Yilan Tan, Limeng Xia, *"Simple weight modules for Yangian $\mathrm{Y}(\mathfrak{sl}_{2})$"*, `arXiv:2207.04432`, J. Algebra Appl., 2023).

### 1. Complex Weight Cosets vs. Real Interval Representative $\mu \in (0, 2]$ (`main.tex`, lines 303, 366, 646)

- **Location**: Section 3 (Proposition 3.1, `main.tex:303`; Remark 3.2, `main.tex:366`) and Section 5 (`main.tex:646`).
- **Mathematical note**: The paper writes $\mu \in (0, 2]$ as a shorthand for choosing a nonzero base representative of a complex weight coset $\mu + 2\mathbb{Z} \subset \mathbb{C}$. When $\mu \in \mathbb{C} \setminus \mathbb{R}$ (for instance $\mu = 1 + i$), the coset $\mu + 2\mathbb{Z}$ contains no real numbers at all and therefore cannot intersect the real half-open interval $(0, 2] \subset \mathbb{R}$, whereas every $2\mathbb{Z}$-coset in $\mathbb{C}$ admits a nonzero complex representative $\mu \neq 0$ (and in fact intersects the complex strip $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z) \le 2\}$).
- **Formalization**:
  - `proposition3_1_closed_form` ([`DenseRecurrences.lean`](Papers/arxiv_2207_04432/DenseRecurrences.lean)), `theorem1_1_classification` ([`Classification.lean`](Papers/arxiv_2207_04432/Classification.lean)), and `theorem5_2_simplicity_iff` ([`TwoDimSimplicity.lean`](Papers/arxiv_2207_04432/TwoDimSimplicity.lean)) are proved under the sharp complex hypothesis $\mu \neq 0$.
  - `proposition3_1_real_interval` ([`DenseRecurrences.lean`](Papers/arxiv_2207_04432/DenseRecurrences.lean)) additionally records the exact statement on the real interval $\mu \in (0, 2] \subset \mathbb{R}$.
  - `real_coset_representative_counterexample` ([`TwoDimSimplicity.lean`](Papers/arxiv_2207_04432/TwoDimSimplicity.lean)) proves that $(1 + i) + 2\mathbb{Z}$ has empty intersection with $(0, 2] \subset \mathbb{R}$ while having a unique representative in $\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z) \le 2\}$, and `theorem1_1_real_interval_counterexample` ([`Classification.lean`](Papers/arxiv_2207_04432/Classification.lean)) proves directly on the module carrier $V(1 + i, 0, 0)$ that a simple weight $\mathrm{Y}(\mathfrak{sl}_2)$-module with a 1-dimensional weight space need not be isomorphic to any dense module with real parameter $\mu_0 \in (0, 2] \subset \mathbb{R}$.

### 2. Branch Sign Correspondence in Theorem 5.2 (`main.tex`, lines 668 & 714)

- **Location**: Section 5, Theorem 5.2 (`main.tex:668`) and its proof (`main.tex:712-717`).
- **Mathematical note**: In the proof of Theorem 5.2, the paper sets $t = \frac{a}{b} = r - 1 - \frac{b_\mu + a_\mu}{\mu}$ and derives the quadratic equation
  $$t^2 + (\mu + 1)t - a_\mu = 0,$$
  whose roots (using $a_\mu = \frac{1}{4}(\tau - (\mu + 1)^2)$) are
  $$t = \frac{-(\mu + 1) \pm \sqrt{\tau}}{2}.$$
  Substituting back into $b_\mu = \mu(r - 1 - t) - a_\mu$ gives
  $$b_\mu = \frac{\mu^2 + \mu \mp \mu \sqrt{\tau}}{2} - a_\mu + \mu(r - 1),$$
  so the sign $\mp \mu\sqrt{\tau}$ paired with a given root $t = \frac{-(\mu + 1) \pm \sqrt{\tau}}{2}$ is opposite to the sign $\pm\sqrt{\tau}$ in $t$. As an unordered two-element set $\{b_\mu^+, b_\mu^-\}$, the reducibility locus coincides with the formula $b_\mu \neq \frac{\mu^2 + \mu \pm \mu \sqrt{\tau}}{2} - a_\mu + \mu(r - 1)$ stated in Theorem 5.2.
- **Formalization**: [`TwoDimSimplicity.lean`](Papers/arxiv_2207_04432/TwoDimSimplicity.lean) proves both `theorem5_2_simplicity_iff` (the exact unordered two-branch characterization matching Theorem 5.2) and `theorem5_2_simplicity_iff_pm_sqrt` (making the individual branch sign explicit), and [`TwoDimWeightModules.lean`](Papers/arxiv_2207_04432/TwoDimWeightModules.lean) formalizes the full `twoDim_h1_actions` computation including the eigenvalue relation $H_1 \cdot (X_0^- \cdot v) = c_3 (X_0^- \cdot v)$ (`main.tex:717`).

### 3. Minor Typographical Notes in `main.tex`

- **Equation `(e14)` (`main.tex`, lines 304 & 357)**: Printed as $a_u$ instead of $a_\mu$; similarly `main.tex:316` prints $a_\mu$ and $b_{\mu+2} - b_\mu$ instead of $a_{\mu+2k}$ and $b_{\mu+2k+2} - b_{\mu+2k}$, and `main.tex:341` prints $b_{\mu+2k+2} - b_{\mu+2k} - 2\mu - 4k - 2$ instead of $b_{\mu+2k} - b_{\mu+2k-2} - 2\mu - 4k + 2$.
- **Line 353 (`main.tex`, line 353)**: Printed as $\mu - 2k \neq 0$ for all $k \in \mathbb{Z}$, which is equivalent to $\mu + 2k \neq 0$ for all $k \in \mathbb{Z}$.
- **Corollary 4.2 (`main.tex`, line 390)**: Printed with $k, m \in \mathbb{Z}$, whereas the Yangian generators $X_k^+, H_m$ are indexed by $\mathbb{N}$ (`main.tex:126,134`); formalized over $\mathbb{N}$ in [`Section4Chain.lean`](Papers/arxiv_2207_04432/Section4Chain.lean) (`corollary4_2_coeffs`).
