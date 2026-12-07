# Formalization of *On a class of robust nonconvex quadratic optimization problems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On a class of robust nonconvex quadratic optimization problems*
- **Author(s)**: F. Flores-Bazán, Y. García, A. Pérez
- **Copyright**: Copyright © 2022 F. Flores-Bazán, Y. García, A. Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.02369 (`arXiv:2210.02369v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This repository formalizes all results of Sections 2, 3, and 4 of `arXiv:2210.02369v1` in Lean 4 (`namespace Papers.arxiv_2210_02369`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`, zero `axiom`, and zero external megatheorems. All matrices, vectors, and Euclidean distances are modeled directly on Mathlib's `Matrix (Fin n) (Fin n) ℝ`, `Fin n → ℝ`, `Fin n ⊕ Unit → ℝ`, and `EuclideanSpace ℝ (Fin n)`, building on the homogenized block matrix construction `Matrix.homogQuadMatrix` and Dines's joint-range convexity theorem `Matrix.convex_image_quadFormPair` (`PaperLib.Optimization.Conic.YakubovichSLemma`).

### Generalizations and Highlights

- **Lemma 1 (`convex_range_liftedQuadMap`)**: proved for arbitrary square matrices `A i : Matrix (Fin n) (Fin n) ℝ` without assuming symmetry `(A i).IsSymm`.
- **Theorem 3 (`robust_alternative`) and Theorem 4 (`robust_s_lemma`)**: the scalar inequality `α < β` is omitted from `robust_alternative` (since it is unused in the proof) and derived inside `robust_s_lemma` / `robust_optimality_iff` from `HasTwoSidedSlater` via `HasTwoSidedSlater.lt_of_le`.
- **Theorem 6 (`oneSided_robust_optimality_iff`)**: generalized from strict intervals `μ₁ < μ₂`, `δ₁ < δ₂` to arbitrary nonempty intervals `μ₁ ≤ μ₂`, `δ₁ ≤ δ₂` (retaining `μ₁ < μ₂` for the Jeyakumar–Li pencil matrices `jeyakumarW1` and `jeyakumarW2`).
- **Cited external pillars proved directly**: Beck's proportional quadratic joint-range convexity theorem (`convex_range_quadLinMap_of_posDef_smul`), the Ramana–Goldman recession equality (`range_quadLinMap_add_range_homogMap_eq`), and Corollary 1 of Flores-Bazán–Pérez (`convex_omegaW_of_convex_omegaMu` and `convex_omegaWBeta_of_convex_omegaMuBeta`) are all proved from first principles under standard Lean axioms.
- **Discrepancies documented in `## Formalization Notes`**: four sections of minor typographical/statement slips in the source preprint are documented below and paired with compiling Lean counterexamples and amended formulations where applicable.

## Section-to-Module Mapping

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2210_02369`) |
|:--- |:--- |:--- |
| Umbrella entrypoint | [`Papers/arxiv_2210_02369.lean`](Papers/arxiv_2210_02369/) | Re-exports all five formalization modules |
| Section 2: Definitions, Lemma 1, Corollary 2 | [`QuadraticImageConvexity.lean`](Papers/arxiv_2210_02369/QuadraticImageConvexity.lean) | `blockMatrix`, `quadLinMap`, `homogMap`, `liftedQuadMap`, `range_quadLinMap_add_range_homogMap_eq`, `convex_range_liftedQuadMap`, `convex_range_quadLinMap_of_posDef_smul`, `cor_R_5` |
| Section 1 (Problem (1.1)) & Section 3.1: Problem setup, $\Omega_W$, $\Omega_\mu$, Theorem 3 | [`RobustAlternative.lean`](Papers/arxiv_2210_02369/RobustAlternative.lean) | `quadObj`, `paramConstraint`, `uncertaintySet`, `IsRobustFeasible`, `IsRobustOptimal`, `HasTwoSidedSlater`, `omegaW`, `omegaMu`, `convex_omegaW_of_convex_omegaMu`, `quad_nonneg_forall_iff_posSemidef_and_stationary`, `twoSidedLagrangian`, `robust_alternative`, `repaired_twoSidedLagrangian_nonneg_iff` |
| Section 3.2: Theorem 4, Theorem 5, `n ≥ 9` convexity bridge & witnesses | [`RobustOptimality.lean`](Papers/arxiv_2210_02369/RobustOptimality.lean) | `nonneg_quadObj_add_of_twoSidedLagrangian_nonneg`, `robust_s_lemma`, `isRobustOptimal_of_kkt`, `exists_kkt_with_sum_eq_of_isRobustOptimal`, `robust_optimality_iff`, `convex_omegaW_of_posDef_smul`, `exists_twoSided_nonvacuity_witness_dim9`, `errata_teoralt_printed_sign_counterexample`, `errata_teoralt_printed_omitted_const_counterexample` |
| Section 4.1: Problem (4.1), $\Omega_W^\beta$, $\Omega_\mu^\beta$, Theorem 6, $H_1$–$H_4$, $W_1, W_2$ | [`OneSidedOptimality.lean`](Papers/arxiv_2210_02369/OneSidedOptimality.lean) | `IsOneSidedFeasible`, `IsOneSidedOptimal`, `HasOneSidedSlater`, `oneSidedLagrangian`, `omegaWBeta`, `omegaMuBeta`, `convex_omegaWBeta_of_convex_omegaMuBeta`, `cornerH1`–`cornerH4`, `jeyakumarW1`, `jeyakumarW2`, `not_exists_homogOneSidedStrict_of_forall_feasible_nonneg`, `oneSided_robust_s_lemma`, `oneSided_robust_optimality_iff` |
| Section 4.2: Example 7 for all `n ≥ 5` | [`JeyakumarLiExample.lean`](Papers/arxiv_2210_02369/JeyakumarLiExample.lean) | `onesVec`, `exObj`, `exParamG`, `exFeasibleSet`, `exOptPt`, `exGamma`, `ex_isOneSidedFeasible_iff`, `exOptPt_isUniqueOptimal`, `exOptPt_isNearestPoint`, `exOptPt_kkt_certificate`, `ex_posDef_combo_posDef`, `ex_convex_triple_range`, `ex_convex_omegaWBeta`, `ex_not_exists_homogOneSidedStrict`, `ex_jeyakumarPencil_admits_solution`, `errata_ex100_H3_H4_bottomRight`, `errata_ex100_line754_factor_two` |

## Formalization Notes

All references below are to the source preprint `arXiv:2210.02369v1` (`main.tex`).

### 1. Post-Theorem 3 Quadratic Nonnegativity Reformulation (Section 3.1, lines 341–346)

- **Source remark (`arXiv:2210.02369v1`, Theorem 3, lines 341–346)**:
  After stating assertion `(b)` of Theorem 3 (`∀ x ∈ ℝⁿ, twoSidedLagrangian ... x ≥ 0`), the text writes that `(b)` is equivalent to:
  $$\lambda_0 A + \lambda_1(B_1 + \mu_\beta B_2) - \lambda_2(B_1 + \mu_\alpha B_2) \succeq 0 \quad \text{and}$$
  $$\exists \overline{x} \in \mathbb{R}^n : \bigl(\lambda_0 A + \lambda_1(B_1 + \mu_\beta B_2) - \lambda_2(B_1 + \mu_\alpha B_2)\bigr)\overline{x} + \lambda_0 a + \lambda_1(b_1 + \delta_\beta b_2) + \lambda_2(b_1 + \delta_\alpha b_2) = 0.$$
- **Formalization note**: Two adjustments are needed for equivalence with `(b)`:
  1. In line 336, the linear term multiplying $\lambda_2$ in the Lagrangian is $-\lambda_2(b_1 + \delta_\alpha b_2)$, so the stationary-point gradient carries $-\lambda_2(b_1 + \delta_\alpha b_2)$ rather than $+\lambda_2(b_1 + \delta_\alpha b_2)$ (note that in Theorem 5, line 548, the paper uses the correct sign).
  2. Positive semidefiniteness of the Hessian together with existence of a stationary point $\overline{x}$ only implies that the quadratic function attains a global minimum at $\overline{x}$; equivalence with global nonnegativity `(b)` additionally requires that the value at $\overline{x}$ be nonnegative (`0 ≤ twoSidedLagrangian ... x_bar`).
- **Compiling counterexamples and amended theorem**:
  - `Papers.arxiv_2210_02369.errata_teoralt_printed_sign_counterexample` ([`RobustOptimality.lean`](Papers/arxiv_2210_02369/RobustOptimality.lean)): constructs a nine-dimensional proportional positive-definite instance satisfying all standing and local hypotheses of Theorem 3 (`A.PosDef`, `B₁.IsSymm`, `B₂.IsSymm`, `μ₁ < μ₂`, `δ₁ < δ₂`, `α < β`, `Convex ℝ omegaW`, `HasTwoSidedSlater`) with `(lam₀, lam₁, lam₂) = (1, 0, 1)`, where `twoSidedLagrangian` is identically `10 ≥ 0`, yet the printed `+ lam₂` stationary equation has no solution.
  - `Papers.arxiv_2210_02369.errata_teoralt_printed_omitted_const_counterexample` ([`RobustOptimality.lean`](Papers/arxiv_2210_02369/RobustOptimality.lean)): constructs a nine-dimensional proportional positive-definite instance satisfying all hypotheses of Theorem 3 in which assertion `(a)` holds (and assertion `(b)` fails for all nonzero nonnegative multipliers and all interval parameters), yet both printed matrix/gradient conditions hold at `(lam₀, lam₁, lam₂) = (1, 0, 0)` and `x_bar = fun _ ↦ -(1 / 2)`.
  - `Papers.arxiv_2210_02369.repaired_twoSidedLagrangian_nonneg_iff` ([`RobustAlternative.lean`](Papers/arxiv_2210_02369/RobustAlternative.lean)): proves the sharp equivalence on arbitrary symmetric matrices `A, B₁, B₂` with the `- lam₂` linear sign and the condition `0 ≤ twoSidedLagrangian ... x_bar`.

### 2. Subscript and Index Typographical Slips in Proof of Theorem 3 (Section 3.1, lines 443–486 and 493)

- **Source text (`arXiv:2210.02369v1`, lines 443–460, 479–486, and 493)**:
  In Steps 2 and 3 of the proof of Theorem 3, the displayed inequalities on lines 443–446 and the matrix combinations in $\Omega_2$ and its separation inequality (lines 452–460 and 479–486) print $W_{1_\beta}, W_{2_\beta}$ ($H_{2,1_\beta}, H_{2,2_\beta}, H_{1,1_\beta}, H_{1,2_\beta}$) on the $-\lambda_3, -\lambda_4$ terms instead of $W_{1_\alpha}, W_{2_\alpha}$ ($H_{2,1_\alpha}, H_{2,2_\alpha}, H_{1,1_\alpha}, H_{1,2_\alpha}$) defined on lines 470–473, and line 493 prints $\delta_\alpha = \frac{\lambda_3 \delta_2 + \lambda_4 \delta_1}{\lambda_3 + \lambda_4}$ instead of $\frac{\lambda_3 \delta_1 + \lambda_4 \delta_2}{\lambda_3 + \lambda_4}$ (when $\lambda_1 + \lambda_2 = 0$ or $\lambda_3 + \lambda_4 = 0$, any point in $[\delta_1, \delta_2]$ suffices).
- **Formalization note**: The theorem statement (`Theorem 3`) is unaffected; the Lean proof of `Papers.arxiv_2210_02369.robust_alternative_iff_not` ([`RobustAlternative.lean`](Papers/arxiv_2210_02369/RobustAlternative.lean)) uses the exact `α`-corner matrices `homogCornerMatrix B₁ B₂ b₁ b₂ μᵢ δⱼ α` and guards the `λ₁ + λ₂ = 0` and `λ₃ + λ₄ = 0` cases by defaulting to `δ₁ ∈ [δ₁, δ₂]`.

### 3. Sign of the Lower-Right Entries of $H_3$ and $H_4$ and Corollary 2 Parameters in Example 7 (Section 4.2, lines 701–703 and 766–767)

- **Source text (`arXiv:2210.02369v1`, Example 7, lines 701–703 and 766–767)**:
  With $H_3 := H_{1,2_\beta}$ and $H_4 := H_{2,1_\beta}$ (line 625) and $\beta = 1$ (line 660), lines 701–703 print `+2β` in the lower-right $(n+1, n+1)$ entry of both $H_3$ and $H_4$, and lines 766–767 correspondingly set $c_3 = c_4 = \beta$ together with $\rho_1 = \rho_3 = 4$, $\rho_2 = \rho_4 = 0$, $a_1 = a_3 = 0$, $a_2 = a_4 = 2s$ when invoking Corollary 2.
- **Formalization note**: By the definition of $W(\delta, \lambda)$ and $H_{i,j_\beta}$ (lines 273–284 and 463–468), the lower-right entry is $-2\beta = -2$ rather than $+2\beta = +2$, so the Corollary 2 parameters matching $(H_1, H_2, H_3, H_4)$ are $\rho_1 = \rho_3 = 0$, $\rho_2 = \rho_4 = 4$, $b_1 = b_4 = 0$, $b_2 = b_3 = 2s$, and $c_1 = c_2 = c_3 = c_4 = -1$ (i.e., $c_3 = c_4 = -\beta = -1$). Because Corollary 2 applies to arbitrary real scalars $\rho_i, c_i \in \mathbb{R}$ and vectors $b_i \in \mathbb{R}^n$, convexity of the five-component quadratic range and of $\Omega_\mu^\beta$ and $\Omega_W^\beta$ holds unchanged.
- **Compiling check**: `Papers.arxiv_2210_02369.errata_ex100_H3_H4_bottomRight` ([`JeyakumarLiExample.lean`](Papers/arxiv_2210_02369/JeyakumarLiExample.lean)) proves `exH3 n (Sum.inr ()) (Sum.inr ()) = -2 ≠ 2 * 1` and `exH4 n (Sum.inr ()) (Sum.inr ()) = -2 ≠ 2 * 1` for every `n : ℕ` (and `-2 * β ≠ 2 * β` for general `cornerH3`/`cornerH4` whenever `β ≠ 0`), while `ex_convex_five_range`, `ex_convex_cornerHMap_range`, `ex_convex_omegaMuBeta`, and `ex_convex_omegaWBeta` establish convexity for all `n ≥ 5`.

### 4. Omitted Factor of $2$ in Evaluating $y_0^\top H_0 y_0$ in Example 7 (Section 4.2, line 754)

- **Source text (`arXiv:2210.02369v1`, Example 7, line 754)**:
  For $y_0 = (-s, 1)$ and $\gamma = \sqrt{n/2} - 1/4$, line 754 writes
  $$\frac{1}{2}(-n + 2\gamma) = \frac{1}{2}\Bigl(-n + \sqrt{\frac{n}{2}} - \frac{1}{4}\Bigr) < 0.$$
- **Formalization note**: Substituting $\gamma = \sqrt{n/2} - 1/4$ into $\frac{1}{2}(-n + 2\gamma)$ yields $-n/2 + \sqrt{n/2} - 1/4$ (with $2\gamma$ rather than $\gamma$ inside the parentheses). The difference between the left-hand expression and the printed right-hand expression is $\gamma / 2 = \frac{1}{2}(\sqrt{n/2} - 1/4) > 0$ for all $n \ge 1$, and the true value $-n/2 + \sqrt{n/2} - 1/4$ remains strictly negative for all $n \ge 5$, so the refutation of the Jeyakumar–Li implication holds as claimed.
- **Compiling check**: `Papers.arxiv_2210_02369.errata_ex100_line754_factor_two` ([`JeyakumarLiExample.lean`](Papers/arxiv_2210_02369/JeyakumarLiExample.lean)) proves the discrepancy for all `n ≥ 1`, and `ex_jeyakumarPencil_admits_solution` proves the exact negated-half evaluation and strict negativity for all `n ≥ 5`.
