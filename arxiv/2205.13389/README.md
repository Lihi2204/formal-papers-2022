# New Hohlov-Type Integral Operator Involving Clausen's Hypergeometric Functions (`arXiv:2205.13389`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies found while formalizing `main.tex` (`arXiv:2205.13389`, v1) in Lean 4, together with compiling counterexamples to the un-repaired printed statements and the amended theorem statements proved in this repository.

### 1. Theorem 2.3 (`\label{ch3thm2eq001}`, lines 409–417; equation `\eqref{ch3thm2eq1}`)

- **Printed statement**: Assumes $a, b \in \mathbb{C} \setminus \{0\}$, $c > 0$, $|a| \neq 1$, $|b| \neq 1, 2$, and
  $$c > \max\{|a| + 1, |a| + |b| - 1\},$$
  and claims that under `\eqref{ch3thm2eq1}` the Clausen–Hohlov operator $\mathcal{I}^{a, b/2, (b+1)/2}_{c/2, (c+1)/2}$ maps $\mathcal{R}(\beta)$ into $\mathcal{S}^*_\lambda$.
- **Note**: In the strip $|a| + |b| - 1 < c < |a| + |b|$, the unit-argument ${}_3F_2(1)$ series $\sum_{n=0}^\infty \frac{(|a|)_n (|b|/2)_n ((|b|+1)/2)_n}{(c/2)_n ((c+1)/2)_n (1)_n}$ diverges (so Driver–Johnston summation `\eqref{inteq6}`, which requires $\operatorname{Re}(c - a - b) > 0$, does not apply), and $\Gamma(c - |a| - |b|) < 0$ flips the sign of the prefactor on the left-hand side of `\eqref{ch3thm2eq1}`. As a result, `\eqref{ch3thm2eq1}` can hold while the operator fails to map $\mathcal{R}(\beta)$ into $\mathcal{S}^*_\lambda$.
- **Compiling counterexample**: `Papers.arxiv_2205_13389.exists_counterexample_theorem_2_3` in `Papers/arxiv_2205_13389/StarlikeConvex.lean` instantiates $(a, b, c, \lambda, \beta) = (2, 6, 15/2, 1, 0)$ and $f(z) = z + \frac{1}{2} z^2 \in \mathcal{R}(0)$, where all printed hypotheses hold (`max (‖a‖ + 1) (‖a‖ + ‖b‖ - 1) = 7 < 15/2`), `\eqref{ch3thm2eq1}` evaluates to $-143 \cdot {}_2F_1(2, 6; 11/2; -1) \le -26 \le 3/2$, yet the image polynomial $z + \frac{56}{85} z^2$ fails $\mathcal{S}^*_1$ because $|A_2| = 56/85 > 1/2$.
- **Formalization**: `Papers.arxiv_2205_13389.isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` strengthens the parameter hypothesis to `max (‖a‖ + 1) (‖a‖ + ‖b‖) < c` (consistent with Corollary 2.6 at $\lambda = 1$, which already states $c > |a| + |b|$).

### 2. Theorem 5.2 (`\label{ch3thm5eq0}`, lines 636–643; equation `\eqref{ch3thm5eq1}`)

Theorem 5.2 exhibits two statement discrepancies relative to the derivation on lines 644–671:

#### 2(a). Sign of the shifted hypergeometric term (line 639)

- **Printed statement**: Equation `\eqref{ch3thm5eq1}` (line 639) prints a `+` sign before $\frac{(c - |a| - 1)(c - |a| - |b|)}{(|a| - 1)(|b| - 1)(|b| - 2)} {}_2F_1(|a| - 1, |b| - 2; c - |a| - 1; -1)$, whereas the proof (lines 661 and 667) derives a `-` sign.
- **Compiling counterexample**: `Papers.arxiv_2205_13389.exists_counterexample_theorem_5_2_sign` in `Papers/arxiv_2205_13389/UniformParabolic.lean` instantiates $(a, b, c, \beta) = (19/20, 10, 12, 0)$ and $f(z) = z + \frac{1}{2} z^2 \in \mathcal{R}(0)$ inside the convergent range $c > \max\{|a| + 1, |a| + |b|\}$ (`12 > 10.95`), where the printed `+` inequality holds (the left-hand side is negative while the right-hand side is $3/2$), yet the image polynomial $z + \frac{209}{624} z^2$ fails $\mathcal{S}_p$ because $|A_2| = 209/624 > 1/3$.

#### 2(b). Missing convergence bound in the parameter range (line 636)

- **Printed statement**: Line 636 assumes only $c > \max\{|a| + 1, |a| + |b| - 1\}$, allowing the divergent interval $|a| + |b| - 1 < c < |a| + |b|$ where `\eqref{inteq6}` does not apply and $\Gamma(c - |a| - |b|) < 0$.
- **Compiling counterexample**: `Papers.arxiv_2205_13389.exists_counterexample_theorem_5_2_range` in `Papers/arxiv_2205_13389/UniformParabolic.lean` instantiates $(a, b, c, \beta) = (2, 6, 15/2, 0)$ and $f(z) = z + \frac{1}{2} z^2 \in \mathcal{R}(0)$, proving that even with the corrected `-` sign the inequality holds while $|A_2| = 56/85 > 1/3$ violates $\mathcal{S}_p$.
- **Formalization**: `Papers.arxiv_2205_13389.isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` incorporates both the `-` sign from the derivation and the convergent hypothesis `max (‖a‖ + 1) (‖a‖ + ‖b‖) < c`.

## Source & Attribution

- **Title**: *New Hohlov Type Integral Operator involving Clausen's Hypergeometric Functions*
- **Author(s)**: K. Chandrasekran, D. J. Prabhakaran
- **Copyright**: Copyright © 2022 K. Chandrasekran, D. J. Prabhakaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.13389 (`arXiv:2205.13389v1`, v1, 2022-05-24); arXiv math.CV (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `main.tex` (`arXiv:2205.13389`, v1) inside `namespace Papers.arxiv_2205_13389`.

- **Source discrepancies & repairs**: Theorems 2.3 and 5.2 in `arXiv:2205.13389` contain statement discrepancies (parameter range in Theorem 2.3; sign and parameter range in Theorem 5.2). The formalization proves the amended theorems and provides compiling counterexamples to the un-repaired printed statements; see `## Formalization Notes`.
- **Pole-free form of Lemma 1.11(4)**: To avoid the removable $\Gamma(0)$ pole when writing $(c - a - b)\Gamma(c - a - b)$ at $c = a + b$, `ClausenWeightedSums.lean` proves both the pole-free identity `tsum_realClausenUnitCoeff_div_succ_poleFree` (using $\Gamma(c - a - b + 1)$ under the exact hypotheses of Lemma 1.11(4)) and the literal factored form `tsum_realClausenUnitCoeff_div_succ` under the explicit assumption $c \neq a + b$.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2205_13389.lean](Papers/arxiv_2205_13389/) | Umbrella re-export module |
| [Subclasses.lean](Papers/arxiv_2205_13389/Subclasses.lean) | Unit-disc subclasses ($\mathcal{S}^*_\lambda$, $\mathcal{C}_\lambda$, $\mathcal{UCV}$, $\mathcal{UST}$, $\mathcal{S}_p$, $\mathcal{R}(\beta)$), coefficient criteria, Alexander duality, MacGregor's bound |
| [ClausenHypergeometric.lean](Papers/arxiv_2205_13389/ClausenHypergeometric.lean) | Pfaff analytic continuation for ${}_2F_1$ across $z = -1$, Clausen's ${}_3F_2$, Pochhammer norm bound, Clausen's squaring identity |
| [ClausenSummation.lean](Papers/arxiv_2205_13389/ClausenSummation.lean) | Legendre Pochhammer duplication and Driver–Johnston summation (`\eqref{inteq6}`) |
| [ClausenWeightedSums.lean](Papers/arxiv_2205_13389/ClausenWeightedSums.lean) | Weighted Clausen summation identities of Lemma 1.11(1)–(4) |
| [ClausenOperator.lean](Papers/arxiv_2205_13389/ClausenOperator.lean) | Clausen kernel `clausenKernel`, convolution operator `clausenHohlovOp`, Taylor coefficient bounds, and witness tail bound |
| [StarlikeConvex.lean](Papers/arxiv_2205_13389/StarlikeConvex.lean) | Sections 2–3: $\mathcal{S}^*_\lambda$ and $\mathcal{C}_\lambda$ theorems (Theorems 2.1–3.3), Theorem 2.3 counterexample, joint witnesses |
| [UniformParabolic.lean](Papers/arxiv_2205_13389/UniformParabolic.lean) | Sections 4–5: $\mathcal{UCV}$ and $\mathcal{S}_p$ theorems (Theorems 4.1–5.4), Theorem 5.2 counterexamples, joint witnesses |

## Source Mapping

| Source item (`main.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| `\mathcal{S}^*_\lambda`, `\eqref{inteq2}` (Sec. 1, L143–146) | `IsDiskStarlike`, `isDiskStarlike_of_tsum_le` | Sharp quadratic characterization `isDiskStarlike_quadratic_iff` |
| `\mathcal{C}_\lambda`, `\eqref{inteq}` (Sec. 1, L149–152) | `IsDiskConvex`, `isDiskConvex_of_tsum_le` | Alexander duality via `Complex.IsConvexOfOrder` |
| `\mathcal{UCV}`, `\mathcal{UST}`, `\eqref{lem4eq1}` (Sec. 1, L155–162) | `IsUniformlyConvex`, `IsUniformlyStarlike`, `isUniformlyConvex_of_tsum_le` | Includes $\mathcal{UCV} \subseteq \mathcal{C}$ and $\mathcal{UST} \subseteq \mathcal{S}^*$ |
| `\mathcal{S}_p`, `\eqref{lem2eq1}` (Sec. 1, L164–172) | `IsParabolicStarlike`, `isParabolicStarlike_of_tsum_le` | `isUniformlyConvex_iff_isParabolicStarlike` |
| `\mathcal{R}(\beta)`, `\eqref{inteq3}` (Sec. 1, L176–184) | `IsRotatedBoundedTurning`, `IsRotatedBoundedTurning.norm_taylorCoeffZero_le` | Includes univalence for $\beta \ge 0$ and non-univalence witness for $\beta < 0$ |
| `|(a)_n| \le (|a|)_n`, Clausen squaring, `{}_3F_2` (Sec. 1, L190–212) | `norm_ascPochhammer_eval_le`, `ordinaryHypergeometric_sq_eq_clausenHypergeom`, `clausenHypergeom` | Cancellation to `${}_4F_3$` via `clausenHypergeom_eq_generalized_four_three` |
| Driver–Johnston summation `\eqref{inteq6}` (Sec. 1, L218–220) | `clausenHypergeom_driver_johnston`, `tsum_clausenUnitCoeff`, `tsum_realClausenUnitCoeff` | Analytic continuation in `b` |
| `\mathcal{I}^{a,b/2,(b+1)/2}_{c/2,(c+1)/2}` `\eqref{inteq7}`–`\eqref{inteq007}` (Sec. 1, L224–231) | `clausenKernel`, `clausenHohlovOp` | Defined via `Complex.hadamardProd` |
| Lemma 1.11(1)–(4) (`\label{ch3lem1eq1}`, L234–279) | `tsum_realClausenUnitCoeff_mul_succ`, `*_sq`, `*_cube`, `tsum_realClausenUnitCoeff_div_succ_poleFree`, `tsum_realClausenUnitCoeff_div_succ` | Part (4) provided in both pole-free and factored forms |
| Theorem 2.1 (`\label{ch3thm1eq0}`, L380–386) | `isDiskStarlike_clausenKernel` | Generalizes $0 < \lambda \le 1$ to $0 < \lambda$; witness `isDiskStarlike_clausenKernel_witness` |
| Theorem 2.3 (`\label{ch3thm2eq001}`, L409–417) | `isDiskStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` | Repaired range (`max (‖a‖ + 1) (‖a‖ + ‖b‖) < c`); disproof `exists_counterexample_theorem_2_3` |
| Corollary 2.6 (`\label{cor2eq1}`, L453–459) | `isDiskStarlike_one_clausenHohlovOp_of_isRotatedBoundedTurning` | $\lambda = 1$ specialization; witness `isDiskStarlike_one_clausenHohlovOp_quadratic_witness` |
| Theorem 2.7 (`\label{ch3thm3eq0}`, L462–470) | `isDiskStarlike_clausenHohlovOp_of_isSchlicht` | Uses de Branges' theorem; witness `isDiskStarlike_clausenHohlovOp_koebeFun_witness` |
| Theorem 3.1 (`\label{ch3thm10eq1}`, L500–508) | `isDiskConvex_clausenKernel` | Witness `isDiskConvex_clausenKernel_witness` |
| Theorem 3.2 (`\label{ch3thm11eq0}`, L511–516) | `isDiskConvex_clausenHohlovOp_of_isRotatedBoundedTurning` | Witness `isDiskConvex_clausenHohlovOp_quadratic_witness` |
| Theorem 3.3 (`\label{thm12eq0}`, L519–528) | `isDiskConvex_clausenHohlovOp_of_isSchlicht` | Uses de Branges' theorem; witness `isDiskConvex_clausenHohlovOp_koebeFun_witness` |
| Theorem 4.1 (`\label{ch3thm7eq1}`, L563–568) | `isUniformlyConvex_clausenKernel` | Witness `exists_witness_isUniformlyConvex_clausenKernel` |
| Theorem 4.3 (`\label{ch3thm8eq0}`, L598–604) | `isUniformlyConvex_clausenHohlovOp_of_isRotatedBoundedTurning` | Witness `exists_witness_isUniformlyConvex_clausenHohlovOp` |
| Theorem 5.1 (`\label{ch3thm4eq0}`, L627–632) | `isParabolicStarlike_clausenKernel` | Witness `exists_witness_isParabolicStarlike_clausenKernel` |
| Theorem 5.2 (`\label{ch3thm5eq0}`, L636–643) | `isParabolicStarlike_clausenHohlovOp_of_isRotatedBoundedTurning` | Amended sign and range; disproofs `exists_counterexample_theorem_5_2_sign`, `exists_counterexample_theorem_5_2_range` |
| Theorem 5.4 (`\label{ch3thm6eq0}`, L672–680) | `isParabolicStarlike_clausenHohlovOp_of_isSchlicht` | Uses de Branges' theorem; witness `exists_witness_isParabolicStarlike_op_schlicht` |

## Upstream Library Carriers

The formalization builds on canonical shared definitions from `Mathlib`, `TauCeti`, and `PaperLib`:
- `PaperLib.Analysis.Prestarlike.Basic`: `Complex.IsNormalizedAnalytic`, `Complex.taylorCoeffZero`, `Complex.hadamardProd`, `Complex.ruscheweyhKernel`, `Complex.logDerivNormalized`, `Complex.IsStarlikeOfOrder`.
- `PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem` and `.DeBranges`: `Complex.IsSchlicht`, `Complex.norm_iteratedDeriv_zero_div_factorial_le`.
- `PaperLib.Analysis.SchlichtSubclasses.Subclasses` and `PaperLib.Analysis.UnivalentFunctions.{Starlike,CloseToConvex}`: `Complex.IsStarlikeUnivalent`, `Complex.IsConvexAnalytic`, `Complex.IsCloseToConvexAnalytic`, `Complex.IsConvexOfOrder`, `Complex.koebeFun`, `Complex.IsCaratheodoryOnDisc`.
- `PaperLib.Analysis.SpecialFunctions.{Racah,Hypergeometric.*}` and `Mathlib` / `TauCeti`: `Hypergeometric.generalized`, `ordinaryHypergeometric`, `TauCeti.analyticOnNhd_ordinaryHypergeometric`, `TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2205_13389'
```
