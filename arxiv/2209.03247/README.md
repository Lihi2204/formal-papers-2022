# Some extensions of Krasnoselskii's fixed point result for real functions (`arXiv:2209.03247`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies in the compiled text of Hassan Khandani, *"Some extensions of Krasnoselskii's fixed point result for real functions"* (`arXiv:2209.03247v1`), together with compiling Lean 4 counterexamples in [`Counterexamples.lean`](Papers/arxiv_2209_03247/Counterexamples.lean) and repaired formalizations in [`Basic.lean`](Papers/arxiv_2209_03247/Basic.lean).

### 1. Theorem 1.1 (Krasnoselskii's theorem)

- **Note**: Theorem 1.1 cites Equation (1) from Definition 1.2, which specifies $t \in (0, 1]$ and $x_{n+1} = t x_n + (1 - t) h(x_n)$, and states "Suppose $A$ is a uniformly convex compact subset of a Banach space $X$." At the endpoint $t = 1$, the iteration becomes constant ($x_{n+1} = x_n$) and fails to converge to a fixed point whenever $h(x_0) \ne x_0$. Moreover, Krasnoselskii's theorem requires $X$ to be a uniformly convex Banach space and $A \subseteq X$ to be nonempty, compact, and convex (subsequent refinements by Edelstein and Ishikawa weakened and then removed the norm-convexity requirement on $X$).
- **Counterexample (`counterexample_krasnoselskii_at_one`)**: On $X = \mathbb{R}$, $A = [-1, 1]$ (nonempty, compact, and convex), $h(x) = -x$ (nonexpansive self-map of $A$), $t = 1 \in (0, 1]$, and $x_0 = 1 \in A$, the recurrence $x_{n+1} = t x_n + (1 - t) h(x_n)$ produces $x_n = 1$ for all $n$, which converges to $1$ rather than the fixed point $0$.
- **Amended formalization (`krasnoselskii_thm_compact_convex`)**: Assumes a uniformly convex real Banach space $E$, a compact convex subset $A \subseteq E$, a nonexpansive self-map $h$ on $A$, $x_0 \in A$, and $t \in (0, 1)$, proving strong convergence of `IsKrasnoselskiiSeq h t x` to a fixed point of $h$ in $A$.

### 2. Theorem 1.2 and Theorem 2.2 (Hillam's theorem)

- **Note**: Both Theorem 1.2 and Theorem 2.2 state that the sequence defined by Equation (1), namely $x_{n+1} = t x_n + (1 - t) h(x_n)$, converges monotonically to a fixed point of $h$ whenever $0 < t \le \frac{1}{1 + L}$. However, Equation (1) places weight $1 - t \ge \frac{L}{1 + L}$ on $h(x_n)$, which can fail both monotonicity and convergence; the proof of Theorem 2.2 instead uses Equation (4) (repeated as Equation (6)), $x_{n+1} = (1 - t) x_n + t h(x_n)$.
- **Counterexample (`counterexample_hillam_eq_krsequence`)**: Take $[a, b] = [-1, 1]$, $L = 3$, $h(x) = \max(-1, \min(1, -3x))$ (a $3$-Lipschitz self-map of $[-1, 1]$), $t = \frac{1}{4} \le \frac{1}{1 + 3}$, and $x_0 = \frac{3}{5}$. Under Equation (1), $x_{n+1} = \frac{1}{4} x_n + \frac{3}{4} h(x_n)$ yields $x_n = (-1)^n \frac{3}{5}$, which is neither monotone nor convergent.
- **Amended formalization (`hillam_thm_lipschitz`, `hillam_thm_lower_lipschitz`)**: Formalized using Equation (4) (`IsKrasnoselskiiMeanSeq h t x`), i.e. $x_{n+1} = (1 - t) x_n + t h(x_n)$ with $0 < t \le \frac{1}{1 + L}$.

### 3. Theorem 2.1 (Global dichotomy on $\mathbb{R}$)

- **Note**: Theorem 2.1 omits the step-size bound $0 < t \le \frac{1}{1 + L}$ (which is invoked in its proof via Lemma 2.1) and writes $n \ge 1$ in Equation (7) rather than $n \ge 0$, leaving $x_1$ unconstrained.
- **Counterexamples (`counterexample_real_dichotomy_without_step_bound`, `counterexample_real_dichotomy_index_ge_one`)**:
  - Without $t \le \frac{1}{1 + L}$: for $L = 1$, $h(x) = -x$, $e = 1$, and $t = 1$, Equation (4) gives $x_n = (-1)^n$, which is neither monotone nor antitone, does not converge, and diverges neither to $+\infty$ nor to $-\infty$.
  - With the recurrence imposed only for $n \ge 1$: for $L = 1$, $h(x) = 2$, $t = \frac{1}{2}$, $x_0 = 1$, and $x_1 = 0$, the recurrence for $n \ge 1$ yields $x_2 = 1$, so $(1, 0, 1, \dots)$ is neither monotone nor antitone.
- **Amended formalization (`thm_2_3_real_dichotomy_lipschitz`, `thm_2_3_real_dichotomy_lower_lipschitz`)**: Includes $0 < t \le \frac{1}{1 + L}$ and imposes `IsKrasnoselskiiMeanSeq h t x` for all $n \ge 0$.

### 4. Corollary 2.1

- **Note**: Corollary 2.1 likewise omits $0 < t \le \frac{1}{1 + L}$ and writes $n \ge 1$ instead of $n \ge 0$ in Equation (8); it also writes $e \in \mathbb{R}$ rather than $e \in [a, b]$ even though $h$ is only defined on $[a, b]$.
- **Counterexample (`counterexample_Icc_dichotomy_without_step_bound`)**: For $a = 1, b = 3$ (satisfying $a, b > 0$ and $a < b$), $L = 1$, $h(x) = 4 - x$ on $[1, 3]$, $e = 1 \in [1, 3]$, and $t = 1$, the sequence satisfies $x_n = 2 - (-1)^n \in [1, 3]$ for all $n \ge 0$, remaining inside $[1, 3]$ forever without being monotone or convergent.
- **Amended formalization (`cor_2_1_Icc_dichotomy_lipschitz`, `cor_2_1_Icc_dichotomy_lower_lipschitz`)**: Assumes $e \in [a, b]$, $0 < t \le \frac{1}{1 + L}$, and the recurrence step for $n \ge 0$ while iterates remain in $[a, b]$ (generalizing $a, b > 0$ to arbitrary intervals $[a, b]$), yielding either monotone convergence in $[a, b]$ to a fixed point or a strictly monotone exit from $[a, b]$ at a finite step $N + 1$.

### 5. Remark 2.1

- **Note**: Remark 2.1 states that all results of Section 2 remain true if the $L$-Lipschitz hypothesis on $h$ is replaced solely by the one-sided lower bound $\frac{h(x) - h(y)}{x - y} \ge -L$. Without retaining continuity of $h$, a monotone step function can satisfy the one-sided bound and all fixed-point hypotheses while its Krasnoselskii mean sequence converges to a point of discontinuity that is not a fixed point.
- **Counterexample (`counterexample_lower_lipschitz_without_continuity`)**: On $[0, 2]$ with $L = 1$, define $h(x) = 1$ for $x < 1$ and $h(x) = 2$ for $x \ge 1$. Then $h$ maps $[0, 2]$ into $[0, 2]$, is monotone nondecreasing (hence $1$-lower Lipschitz on $[0, 2]$), satisfies $h(x) > x$ on $[0, 2)$, and has $2$ as its unique fixed point in $[0, 2]$, yet with $t = \frac{1}{2}$ and $x_0 = 0$ the iterates $x_n = 1 - 2^{-n}$ converge to $1$, whereas $h(1) = 2 \ne 1$.
- **Amended formalization (`lemma_2_1_lower_lipschitz`, `lemma_2_2_lower_lipschitz`, `thm_2_3_real_dichotomy_lower_lipschitz`, `cor_2_1_Icc_dichotomy_lower_lipschitz`, `hillam_thm_lower_lipschitz`)**: Extends all Section 2 results to continuous $L$-lower Lipschitz functions (`ContinuousOn`/`Continuous` combined with `IsLowerLipschitzOn`).

## Source & Attribution

- **Title**: *Some extensions of Krasnoselskii's fixed point result for real functions*
- **Author(s)**: Hassan Khandani
- **Copyright**: Copyright © 2022 Hassan Khandani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03247 (`arXiv:2209.03247v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, lemmas, theorems, corollaries, and remarks in Sections 1–3 of the compiled manuscript (`arXiv:2209.03247v1`), formalized in Lean 4 (`v4.36.0`, `module` system) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only. All paper-specific definitions, theorems, and witnesses live in `namespace Papers.arxiv_2209_03247`, building on reusable one-dimensional and Banach-space fixed-point theory in `PaperLib.Analysis.FixedPoint`.

Five statement discrepancies in the compiled preprint—concerning the endpoint $t = 1$ in Krasnoselskii's theorem (Theorem 1.1), the weight convention in Hillam's theorem (Theorems 1.2 and 2.2), omitted step-size and domain/index conditions in Theorem 2.1 and Corollary 2.1, and the missing continuity hypothesis in Remark 2.1—are amended in the formalized statements and backed by compiling counterexamples in [`Counterexamples.lean`](Papers/arxiv_2209_03247/Counterexamples.lean) and `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2209_03247.lean`](Papers/arxiv_2209_03247/) | Re-exports all paper modules |
| Section 1 (Definitions 1.1–1.2, Theorems 1.1–1.4) | [`Basic.lean`](Papers/arxiv_2209_03247/Basic.lean) | `IsRealLipschitzOnIcc`, `IsKrasnoselskiiSeq`, `krasnoselskii_thm_compact_convex`, `hillam_thm_lipschitz`, `khandani_khojasteh_th1`, `khandani_khojasteh_th2` |
| Section 2 (Lemmas 2.1–2.2, Theorem 2.1, Corollary 2.1, Theorem 2.2, Remark 2.1) | [`Basic.lean`](Papers/arxiv_2209_03247/Basic.lean) | `IsKrasnoselskiiMeanSeq`, `lemma_2_1_lipschitz`, `lemma_2_1_lower_lipschitz`, `lemma_2_2_lipschitz`, `lemma_2_2_lower_lipschitz`, `thm_2_3_real_dichotomy_lipschitz`, `cor_2_1_Icc_dichotomy_lipschitz`, `hillam_thm_lipschitz`, non-vacuity witnesses |
| Section 3 (Theorems 3.1–3.2) | [`NewtonRaphson.lean`](Papers/arxiv_2209_03247/NewtonRaphson.lean) | `IsNewtonSeqOnIcc`, `thm_3_1_newton_left`, `thm_3_2_newton_right`, `witness_thm_3_1_newton_left`, `witness_thm_3_2_newton_right` |
| Compiled source discrepancies | [`Counterexamples.lean`](Papers/arxiv_2209_03247/Counterexamples.lean) | `counterexample_krasnoselskii_at_one`, `counterexample_hillam_eq_krsequence`, `counterexample_real_dichotomy_without_step_bound`, `counterexample_real_dichotomy_index_ge_one`, `counterexample_Icc_dichotomy_without_step_bound`, `counterexample_lower_lipschitz_without_continuity` |
