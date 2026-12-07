# Essential Norm of Composition Operators on Harmonic Bloch Spaces (`arXiv:2202.04326v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Y. Estaremi, S. Esmaeili, and A. Ebadian, *Essential norm of composition operators Harmonic Bloch spaces* (`arXiv:2202.04326v1`, `main.tex`), built directly on canonical harmonic $\alpha$-Bloch spaces, Calkin-algebra essential norms, and hyperbolic disc geometry.

## Formalization Notes

All references below are to `main.tex` in `arXiv:2202.04326v1` (*Essential norm of composition operators Harmonic Bloch spaces*, Y. Estaremi, S. Esmaeili, A. Ebadian).

### 1. Theorem 2.11 (, `main.tex:496–499, 525–528`): Missing boundedness assumption on $C_\varphi$ for $0 < \alpha < 1$

#### Note

Theorem 2.11 (`main.tex:496–499`) is stated for every $0 < \alpha < \infty$ and every analytic self-map $\varphi \colon \mathbb{D} \to \mathbb{D}$ without assuming that $C_\varphi \colon HB(\alpha) \to HB(\alpha)$ is bounded. In the proof (`main.tex:523–528`), the authors write that if $\limsup_{n \to \infty} n^{\alpha - 1} \|\varphi^n + \bar{\varphi}^n\|_{HB(\alpha)} < \infty$, then "$C_\varphi$ is a bounded operator from $HB(\alpha)$ to $HB(\alpha)$ and, clearly, $\|\varphi + \bar{\varphi}\|_{HB(\alpha)} < \infty$."

This implication holds when $\alpha \ge 1$ (since every analytic self-map automatically induces a bounded composition operator on $HB(\alpha)$ for $\alpha \ge 1$), and it would hold if $\sup_{n \ge 1} n^{\alpha - 1} \|\varphi^n + \bar{\varphi}^n\|_{HB(\alpha)} < \infty$ were assumed as in Theorem 2.9 (, `main.tex:453`). When $0 < \alpha < 1$, however, finiteness of the $\limsup$ controls only large $n$ and does not force $n = 1$ (or boundedness of $C_\varphi$): for $\varphi(z) = \frac{1}{4}(1 - z)^{1/2}$ and $\alpha = \frac{1}{4}$, the derivative $\varphi'(z) = -\frac{1}{8}(1 - z)^{-1/2}$ makes $w_{1/4}(\varphi + \bar{\varphi}, z)$ blow up like $(1 - |z|)^{-1/4}$ near $z = 1$, whereas for every $n \ge 2$ the extra factor $\varphi(z)^{n - 1}$ cancels the singularity and makes $\|\varphi^n + \bar{\varphi}^n\|_{HB(1/4)} = O(n 2^{-n})$, so $n^{1/4 - 1} \|\varphi^n + \bar{\varphi}^n\|_{HB(1/4)} \to 0$ even though $C_\varphi$ is unbounded on $HB(1/4)$.

#### Compiling counterexample

In [`Papers/arxiv_2202_04326/PowerCharacterization.lean`](Papers/arxiv_2202_04326/PowerCharacterization.lean), we define `counterexampleSelfMap z = (1 / 4 : ℂ) * (1 - z) ^ (1 / 2 : ℂ)` and prove:
- `isAnalyticSelfMap_counterexampleSelfMap`: `counterexampleSelfMap` is an analytic self-map of `Metric.ball (0 : ℂ) 1` (with `‖counterexampleSelfMap z‖ ≤ 1 / 2`).
- `satisfiesHarmonicBlochBound_counterexampleSelfMap_of_two_le` and `limsup_rpow_mul_enorm_counterexampleSelfMap_eq_zero`: every `n ≥ 2` power belongs to `HB(1/4)` and both the `ℝ≥0∞` and `ℝ`-valued `limsup` expressions in Theorem 2.11 equal `0`.
- `not_satisfiesHarmonicBlochBound_counterexampleSelfMap_one` and `not_hasBoundedCompOp_counterexampleSelfMap`: at `n = 1`, `symmPowFun counterexampleSelfMap 1` has `harmonicBlochENorm = ⊤`, and `¬ HasBoundedCompOp (1 / 4) counterexampleSelfMap`.

#### Formalization repair

- `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_eq_limsup_symmPow` and `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_eq_limsup_symmPowFun` prove the exact essential-norm formula for all `α > 0` under the explicit hypothesis `(h : HasBoundedCompOp α φ)`.
- `Papers.arxiv_2202_04326.essentialNorm_compOpCLM_of_one_le_eq_limsup_symmPow` proves the unconditional statement for all `1 ≤ α`.

### 2. Proof of Theorem 2.8 (, `main.tex:445–446`): Sign of the integral bound for $\alpha \neq 1$

#### Step discrepancy

The statement of Theorem 2.8 (`main.tex:411–413`)—that $C_\varphi$ is bounded below in the $HB(\alpha)$-seminorm if and only if it is bounded below in the full $HB(\alpha)$-norm—is correct for every $\alpha$. However, in the reverse implication when $\alpha \neq 1$, the proof evaluates $\int_0^{|\varphi(0)|} (1 - t)^{-\alpha}\,\mathrm{d}t$ at `main.tex:445–446` as
\[
  \frac{1}{-\alpha + 1}\bigl[(1 - |\varphi(0)|)^{-\alpha + 1} - 1\bigr]
\]
(alongside an extraneous trailing factor $|||f|||_{HB(\alpha)}$ on `main.tex:445` and an implicit $\delta \le 1$ when pulling out $\delta^{-1}$ across $|f(\varphi(0))|$ on `main.tex:446`). The exact value of $\int_0^r (1 - t)^{-\alpha}\,\mathrm{d}t$ ($0 \le r < 1$, $\alpha \neq 1$) is $\frac{(1 - r)^{1 - \alpha} - 1}{\alpha - 1}$ with denominator $\alpha - 1$, not $-\alpha + 1$. With denominator $-\alpha + 1$, the integral term is nonpositive whenever $\varphi(0) \neq 0$, and for $\alpha > 1$ the multiplier $1 + \frac{(1 - |\varphi(0)|)^{1 - \alpha} - 1}{-\alpha + 1}$ can become negative.

#### Compiling counterexample

In [`Papers/arxiv_2202_04326/PowerCharacterization.lean`](Papers/arxiv_2202_04326/PowerCharacterization.lean), `not_rpow_sign_ineq_involutionHalfSelfMap` verifies at `α = 3`, `φ = involutionHalfSelfMap` (where `φ 0 = 1 / 2`), and `f = monomial (by norm_num : (0 : ℝ) ≤ 3) 1` (`‖f‖ = 1`) that `compOpCLM` is seminorm bounded below on `HB(3)`, the displayed multiplier `1 + ((1 - ‖φ 0‖)^{-α + 1} - 1) / (-α + 1)` equals `-1 / 2`, and the upper bound displayed at `main.tex:446` fails for every seminorm lower-bound constant `δ > 0`.

#### Formalization repair

- `Papers.arxiv_2202_04326.isSeminormBoundedBelow_compOpCLM_iff_isNormBoundedBelow` in [`Papers/arxiv_2202_04326/EssentialNorm.lean`](Papers/arxiv_2202_04326/EssentialNorm.lean) proves the full equivalence for every `α : ℝ`.
- `Papers.arxiv_2202_04326.norm_bounded_below_of_seminorm_bounded_below_rpow` proves the corrected quantitative lower bound with denominator `α - 1` (`min 1 (δ / (1 + ((1 - ‖φ 0‖)^(1 - α) - 1) / (α - 1))) * ‖f‖ ≤ ‖compOpCLM h f‖` unconditionally for `0 < α`, `α ≠ 1`, and the `1 / δ` reciprocal bound under `δ ≤ 1`).

## Source & Attribution

- **Title**: *Essential norm of composition operators Harmonic Bloch spaces*
- **Author(s)**: Y. Estaremi, S. Esmaeili, A. Ebadian
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.04326 (`arXiv:2202.04326v1`); arXiv math.FA (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, theorem, and corollary in `main.tex` (`arXiv:2202.04326v1`) is formalized and proved with zero `sorry` strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without extra axioms or external assumptions. In particular, compactness of the radial dilation operators $K_r$ on $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$ (cited in `main.tex:227` from `arXiv:1812.08979`) is proved directly inside Lean.
- Two mathematical discrepancies in `arXiv:2202.04326v1`—the missing boundedness hypothesis on $C_\varphi$ in Theorem 2.11 when $0 < \alpha < 1$, and a sign inversion in the quantitative integral estimate inside the proof of Theorem 2.8 (, `main.tex:445–446`)—are repaired with compiling counterexamples in `## Formalization Notes`. A typographical misprint in Lemma 2.1(c) (`main.tex:184`, writing `\lim_{n\to\alpha}` for $\lim_{n\to\infty}$) is corrected in the formal statement.

## Module Architecture

### Reusable Harmonic Bloch Infrastructure (`PaperLib.Analysis.Complex.HarmonicBloch.*`)

- `PaperLib.Analysis.Complex.HarmonicBloch.Defs` — Pointwise harmonic $\alpha$-Bloch weights, extended norms in $\mathbb{R}_{\ge 0}^\infty$, the normed spaces `Complex.HarmonicBlochSpace α` and `Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace α`, conjugation involution, harmonic monomials, isometric embedding from `Complex.DiskBlochSpace`, and non-membership of $z \mapsto (1 - z)^{-1}$ for $\alpha < 2$.
- `PaperLib.Analysis.Complex.HarmonicBloch.RadialWeight` — Real-analytic study of $H_{n,\alpha}(x) = x^{n-1}(1 - x^2)^\alpha$ and peak sequence $r_n(\alpha)$, unimodality, peak asymptotics $n^\alpha H_{n,\alpha}(r_n) \to (2\alpha / e)^\alpha$, and lacunary summation estimates.
- `PaperLib.Analysis.Complex.HarmonicBloch.Basic` — Radial growth bounds, canonical splitting $f = h + \bar{g}$, holomorphicity of Wirtinger derivatives, bounded evaluations, Banach-space completeness, holomorphic pullback, and Schwarz–Pick boundedness of $C_\varphi$ for $\alpha \ge 1$.
- `PaperLib.Analysis.Complex.HarmonicBloch.WeakNull` — Exact norms and asymptotics of normalized symmetric monomials $\hat{u}_n$, lacunary Cesàro decay and compact-operator annihilation, rational Bloch test functions, and the weight-ratio necessity criterion.
- `PaperLib.Analysis.Complex.HarmonicBloch.RadialDilation` — Radial dilation contractions $K_r$ and compactness on $\mathcal{HB}(\alpha)$ and $\mathcal{HB}_0(\alpha)$ for $\alpha > 0$.
- `PaperLib.Analysis.Complex.HarmonicBloch.CesaroApproximation` — Quantitative interior Wirtinger convergence rates for $I - K_r$, Cesàro radial averages $L_n$, the five-part approximation theorem ($\limsup \|I - L_n\| \le 1$), and logarithmic boundary tail bounds for $\alpha = 1$.

### Paper Modules (`Papers.arxiv_2202_04326.*`)

- [`Papers/arxiv_2202_04326.lean`](Papers/arxiv_2202_04326/) — Root entry point importing all four paper modules.
- [`Papers/arxiv_2202_04326/Defs.lean`](Papers/arxiv_2202_04326/Defs.lean) — Analytic self-maps, distortion weight ratios, bounded composition operators (`compOpCLM`, `littleCompOpCLM`), Closed Graph characterizations, Definition 1.1 connections, bounded-below predicates, and Lemma 2.1.
- [`Papers/arxiv_2202_04326/CesaroOperators.lean`](Papers/arxiv_2202_04326/CesaroOperators.lean) — Radial dilations $K_r$, 1-indexed Cesàro averages $L_n$, guarded supremum functionals, and Lemmas 2.3–2.5.
- [`Papers/arxiv_2202_04326/EssentialNorm.lean`](Papers/arxiv_2202_04326/EssentialNorm.lean) — Canonical splitting and Colonna's hyperbolic Lipschitz formula, essential-norm lower and upper bounds and exact formulas (Theorems 2.2, 2.6, 2.7), compactness criteria, and boundedness-below equivalences with quantitative bounds (Theorem 2.8).
- [`Papers/arxiv_2202_04326/PowerCharacterization.lean`](Papers/arxiv_2202_04326/PowerCharacterization.lean) — Symmetric-power boundedness characterization (Theorem 2.9), $\alpha = 1$ corollary (Corollary 2.10), symmetric-power essential-norm formula (Theorem 2.11), the $0 < \alpha < 1$ counterexample `counterexampleSelfMap`, joint non-vacuity witness `involutionHalfSelfMap_joint_witness`, and the `main.tex:445–446` counterexample `not_rpow_sign_ineq_involutionHalfSelfMap`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Introduction & Definition 1.1 (`70–122`) | `IsAnalyticSelfMap`, `compFun`, `bloWeightRatio`, `HasBoundedCompOp`, `compOpCLM`, `HasBoundedLittleCompOp`, `littleCompOpCLM`, `harmonicBloch_seminorm_eq_iSup`, `harmonicBloch_norm_eq`, `harmonicBloch_one_seminorm_eq`, `mem_littleHarmonicBloch_iff`, `harmonicBloch_banach_and_little_isClosed`, `canonical_harmonic_decomposition`, `hyperbolicLipschitzNumber_eq_seminorm` |
| Lemma 2.1 (, `152–185`) | `radialWeight_isMaxOn_unitInterval`, `radialWeight_peak_value`, `radialPeak_value`, `radialWeight_monotone_antitone`, `radialWeight_annulus_min`, `tendsto_rpow_mul_radialWeight_annulus_min` |
| Theorem 2.2 (, `187–225`) | `asympTailWeightRatio_le_essentialNorm_compOpCLM`, `asympTailWeightRatio_le_essentialNorm_littleCompOpCLM`, `tendsto_tailSupWeightRatio_nhdsLT_one` |
| Radial dilation $K_r$ (`227`) | `radialDilationOp`, `littleRadialDilationOp`, `isCompactOperator_and_norm_radialDilationOp`, `isCompactOperator_and_norm_littleRadialDilationOp` |
| Lemma 2.3 (, `229–296`) | `exists_cesaroDilationOp_lt_one` |
| Lemma 2.4 (, `299–310`) | `exists_cesaroDilationOp_one`, `exists_cesaroDilationOp_one_tail_le_one` |
| Lemma 2.5 (, `312–353`) | `exists_cesaroDilationOp_gt_one`, `exists_cesaroDilationOp_pos` |
| Theorem 2.6 (, `355–397`) | `essentialNorm_compOpCLM_le_asympTailWeightRatio`, `essentialNorm_compOpCLM_eq_asympTailWeightRatio`, `isCompactOperator_compOpCLM_iff`, `isCompactOperator_compOpCLM_of_sup_lt_one`, `essentialNorm_littleCompOpCLM_le_asympTailWeightRatio`, `essentialNorm_littleCompOpCLM_eq_asympTailWeightRatio` |
| Theorem 2.7 (, `399–407`) | `boundaryLimsupWeightRatio_eq_asympTailWeightRatio`, `essentialNorm_littleCompOpCLM_eq_boundaryLimsupWeightRatio`, `isCompactOperator_littleCompOpCLM_iff` |
| Theorem 2.8 (, `411–449`) | `isSeminormBoundedBelow_compOpCLM_iff_isNormBoundedBelow`, `isZeroNormalizedSeminormBoundedBelow_compOpCLM_iff`, `norm_le_of_seminorm_bounded_below_one`, `norm_bounded_below_of_seminorm_bounded_below_rpow` |
| Theorem 2.9 (, `451–490`) | `hasBoundedCompOp_iff_bddAbove_rpow_mul_norm`, `hasBoundedCompOp_iff_iSup_rpow_mul_enorm_lt_top` |
| Corollary 2.10 (`492–495`) | `iSup_harmonicBlochENorm_symmPowFun_one_lt_top`, `bddAbove_norm_symmPow_one` |
| Theorem 2.11 (, `496–583`) | `essentialNorm_compOpCLM_eq_limsup_symmPow`, `essentialNorm_compOpCLM_eq_limsup_symmPowFun`, `essentialNorm_compOpCLM_of_one_le_eq_limsup_symmPow` |
