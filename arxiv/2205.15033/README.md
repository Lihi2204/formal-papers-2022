# Formalization of `arXiv:2205.15033`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal first-order methods for convex functions with a quadratic upper
bound* (`arXiv:2205.15033`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record two discrepancies identified in the compiled LaTeX source of
`arXiv:2205.15033` (2022-05-30; `{core,appendix}.tex`), together
with compiling Lean counterexamples on genuine Euclidean carriers and the corresponding sharp
amended statements.

---

### 1. Sufficiency conditions in the `QG⁺` interpolation theorem

- **Source location**: Theorem 2.6 (`core.tex:352-362`; proof in
  Appendix E, `appendix.tex:453-506`).
- **Note**: The printed theorem states that for any family $(x_i, g_i, f_i)_{i \in I}$ in
  $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$ with nonempty stationary index set
  $I_\star = \{i \in I \mid g_i = 0\}$, there exists a convex $L$-$\mathrm{QG}^+$ interpolating
  function if and only if
  $$f_i \ge f_j + \langle g_j, x_i - x_j \rangle \quad (\forall i, j \in I)$$
  and
  $$f_i \ge f_j + \langle g_j, x_i - x_j \rangle + \frac{1}{2L}\|g_j\|^2 \quad (\forall i \in I_\star, \forall j \in I).$$
  The sufficiency ($\Leftarrow$) direction omits two conditions that are both needed:
  1. **Strict suboptimality at non-stationary points**: For any $L$-$\mathrm{QG}^+$ function,
     every global minimizer has singleton subdifferential $\{0\}$ (as noted in `core.tex:131`).
     Hence any interpolating family must satisfy $f_k < f_i$ whenever $k \in I_\star$ and
     $i \in I \setminus I_\star$. Without this condition, the two printed inequalities can hold
     even for a two-point set in $\mathbb{R}^1$, causing the parameter
     $\mu = 2\min_{i \in I \setminus I_\star} \frac{f_i - f_\star}{d(x_i, \mathcal{X}^\star)^2}$
     in `appendix.tex:478` to vanish.
  2. **Finiteness of the index set $I$**: Even when strict suboptimality $f_k < f_i$ holds for all
     $k \in I_\star$ and $i \in I \setminus I_\star$, an infinite index set $I$ can approach a new
     minimizer at a linear rate incompatible with quadratic upper growth, while still satisfying
     both printed inequalities. (The proof in `appendix.tex:478,482` takes a minimum and maximum
     over $I$, implicitly assuming $I$ is finite.)
- **Counterexamples**:
  - `Papers.arxiv_2205_15033.interp_counterexample_finite_zero_subopt`
    (`Papers/arxiv_2205_15033/Interpolation.lean`): On $\mathbb{R}^1$ with $L = 1$ and
    $I = \mathrm{Fin}\; 2$, the family $(x_0, g_0, f_0) = (0, 0, 0)$ and
    $(x_1, g_1, f_1) = (2, 1, 0)$ satisfies $I_\star = \{0\} \neq \emptyset$ and both printed
    inequalities, yet admits no convex $1$-$\mathrm{QG}^+$ interpolant.
  - `Papers.arxiv_2205_15033.interp_counterexample_infinite_index`
    (`Papers/arxiv_2205_15033/Interpolation.lean`): On $\mathbb{R}^1$ with $L = 2$ and
    $I = \mathbb{N}$, the family $(x_0, g_0, f_0) = (0, 0, 0)$ and
    $(x_{m+1}, g_{m+1}, f_{m+1}) = (1 + \frac{1}{m+1}, 1, \frac{1}{m+1})$ satisfies
    $I_\star = \{0\} \neq \emptyset$, both printed inequalities, and strict suboptimality
    $f_0 < f_{m+1}$, yet admits no convex $2$-$\mathrm{QG}^+$ interpolant (continuity of any
    convex interpolant forces $f(1) = 0$, contradicting $2$-$\mathrm{QG}^+$ at $1 + \frac{1}{m+1}$
    for $m \ge 1$).
- **Formalized statement**: `Papers.arxiv_2205_15033.exists_convex_isQuadUpperBounded_interp_iff`
  (`Papers/arxiv_2205_15033/Interpolation.lean`) establishes the exact biconditional for finite
  index sets `[Finite I]` and $L > 0$, adding the necessary and sufficient strict suboptimality
  condition $\forall i, k,\; g_k = 0 \to g_i \neq 0 \to f_k < f_i$. The forward implication
  `interp_conditions_of_exists_qg` holds for arbitrary (finite or infinite) `I`.

---

### 2. Factor in the perturbed-initialization remark of Appendix B.1

- **Source location**: Remark following Theorem 2.3 in Appendix B.1 (`appendix.tex:260-265`).
- **Note**: For $f(x) = \frac{L}{2}\|x\|_\infty^2$ on $\mathbb{R}^{n+1}$, the remark states
  that choosing the perturbed initial point
  $x_0 = (1, 1 - \varepsilon/n, 1 - 2\varepsilon/n, \dots, 1 - \varepsilon)^\top$ yields
  $$f(x_n) - f_\star \ge \frac{L}{2}\frac{1 - \varepsilon}{n + 1} d(x_0, \mathcal{X}_\star)^2$$
  regardless of the oracle's subgradient choices. However, for $n \ge 1$ and $\varepsilon \in (0, 1)$,
  the reachable span iterate $x_n = (0, \dots, 0, 1 - \varepsilon)^\top$ has
  $f(x_n) - f_\star = \frac{L}{2}(1 - \varepsilon)^2$, while
  $\frac{1}{n+1}\|x_0\|_2^2 = \frac{1}{n+1}\sum_{j=0}^n (1 - \frac{j}{n}\varepsilon)^2 > (1 - \frac{\varepsilon}{2})^2 > 1 - \varepsilon$,
  so $\frac{L}{2}(1 - \varepsilon)^2 < \frac{L}{2}\frac{1 - \varepsilon}{n + 1}\|x_0\|_2^2$.
- **Counterexample**: `Papers.arxiv_2205_15033.remark_B1_literal_counterexample`
  (`Papers/arxiv_2205_15033/LowerBounds.lean`) verifies this strict inequality for $n = 1$,
  $L = 2$, $\varepsilon = 1/2$, $x_0 = (1, 1/2)$, $g_0 = (2, 0) \in \partial f(x_0)$, and
  $x_1 = (0, 1/2) \in x_0 + \mathrm{span}\{g_0\}$, giving $f(x_1) - f(0) = 1/4 < 5/16$.
- **Amended statements**:
  - `Papers.arxiv_2205_15033.lower_bound_span_any_oracle_sq`
    (`Papers/arxiv_2205_15033/LowerBounds.lean`) proves that the literal vector
    $x_0 = (1, 1 - \varepsilon/n, \dots, 1 - \varepsilon)^\top$ yields the oracle-independent lower
    bound $f(x_n) - f_\star \ge \frac{L}{2}\frac{(1 - \varepsilon)^2}{n + 1} d(x_0, \mathcal{X}_\star)^2$.
  - `Papers.arxiv_2205_15033.lower_bound_span_any_oracle`
    (`Papers/arxiv_2205_15033/LowerBounds.lean`) achieves the target oracle-independent factor
    $f(x_n) - f_\star \ge \frac{L}{2}\frac{1 - \varepsilon}{n + 1} d(x_0, \mathcal{X}_\star)^2$
    for every $n \in \mathbb{N}$ and $\varepsilon \in (0, 1)$ by reparametrizing the perturbation to
    $\varepsilon' = 1 - \sqrt{1 - \varepsilon}$.

## Source & Attribution

- **Title**: *Optimal first-order methods for convex functions with a quadratic upper bound*
- **Author(s)**: Baptiste Goujaud, Adrien Taylor, Aymeric Dieuleveut
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2205.15033 (`arXiv:2205.15033v1`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled mathematical definition, assumption, algorithm, theorem, corollary, remark, open
conjecture, and worked example in `{main,core,appendix}.tex` is
formalized inside `namespace Papers.arxiv_2205_15033` on shared canonical carriers
(`EuclideanSpace ℝ (Fin d)`, `ConvexOn`, `LipschitzWith`, `Metric.infDist`,
`Optimization.hilbertSubdiff`, `Optimization.metricProj`, `Optimization.IsExactLineSearchStep`,
`Optimization.huber`, `TauCeti.HasLipschitzGrad`, and `Optimization.HasQuadraticGrowthOn`):

- **All proved results hold under standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Open conjecture**: Conjecture A.3 is stated as a named `Prop`
  predicate `DecreasingStepGDConjecture`, while its step-size recurrence, balancing identity, and
  asymptotic equivalence $u_n \sim 2\sqrt{n}$ are proved unconditionally.
- **Statement discrepancies**: Two discrepancies in the compiled preprint (Theorem 2.6 and
  the Remark in Appendix B.1) are documented in `## Formalization Notes` together with compiling
  Lean counterexamples and sharp amended theorems.
- Numerical PEP plots (Figure 1, `Figure_1.png`) are empirical supporting illustrations rather than
  theorems and are not formalized.

## Module Mapping

| Module | Paper sections & labels | Main declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2205_15033/Defs.lean` | Sec. 1 (Def. 1.1, Eq. (1)), Algs. 1–3 & 7, Sec. 3.3 (Def. 3.1 `def:h_rg`, Rem. 3.2 `rem:h_linear`), App. G (Assump. G.1 `assump:h_kappa`, Rem. G.2) | `minimizerSet`, `IsQuadUpperBounded`, `isQuadUpperBounded_of_hasLipschitzGrad`, `IsQuadUpperBounded.hilbertSubdiff_eq_singleton_zero`, `IsQuadUpperBounded.subgrad_ineq`, `IsRelUpperBounded`, `isRelUpperBounded_linear_iff_isQuadUpperBounded`, `isRelUpperBounded_sqrt_iff_lipschitzWith`, `isRelUpperBounded_sqrt_add_linear`, `IsRelLowerBounded`, `isRelLowerBounded_linear_iff_hasQuadraticGrowthOn`, `linfNorm`, `linfNormSq`, `polyakRuppertAvg`, `IsSubgradTraj`, `IsHeavyBallQGTraj`, `IsHeavyBallLSTraj`, `IsSubgradELSTraj` |
| `Papers/arxiv_2205_15033/SubgradientUpper.lean` | Sec. 2.1 (Thm. 2.1 `thm:gd_average`, Eq. (5) `eq:LB_smooth`), App. A.1 (Rems. A.1–A.2 `rem:gd_average`, `eq:huber`), App. A.3 (Alg. 6 `alg:gd_decreasing_step_sizes`, Conj. A.3 `conj:gd_sqrt`) | `subgrad_step_infDist_sq_le`, `subgrad_sum_sub_le`, `subgrad_average_convergence`, `subgrad_min_iterate_le`, `subgrad_polyakRuppertAvg_le`, `scaledHuber`, `subgrad_average_tight_scaledHuber`, `subgrad_huber_variable_step_lower_bound`, `decreasingStepU`, `decreasingStepGamma`, `decreasingStepU_eq_one_add_two_sum`, `decreasingStepGamma_balance`, `tendsto_decreasingStepU_div_two_sqrt`, `DecreasingStepGDConjecture` |
| `Papers/arxiv_2205_15033/SubgradientLower.lean` | Sec. 2.1 (Thm. 2.2 `thm:non_convergence_gd`), App. A.2–A.3 (Eq. (23) `eq:gd_lower_bound`), App. D (Thm. D.1 `thm:subgrad_constant_lower_lip`, Thm. D.2 `thm:gd_els_lower_bound`) | `oneSidedHuber`, `nonConvObj`, `subgrad_last_iterate_lower_bound`, `subgrad_combined_lower_bound`, `subgrad_constant_step_nonconvergence_lip`, `subgrad_els_lower_bound_qg`, `subgrad_els_lower_bound_lip`, `subgrad_els_lower_bound` |
| `Papers/arxiv_2205_15033/LowerBounds.lean` | Sec. 2.2 (Thm. 2.3 `thm:general_lower_bound`), App. B.1 (Remark `appendix.tex:260-265`), App. B.2 (Thm. B.2 `appendix.tex:273-306`) | `adversarialLinfOracle`, `lower_bound_span_assumption`, `remark_B1_literal_counterexample`, `lower_bound_span_any_oracle_sq`, `lower_bound_span_any_oracle`, `firstOrderRun`, `lower_bound_without_span` |
| `Papers/arxiv_2205_15033/Interpolation.lean` | Sec. 2.4 & App. E (Thm. 2.6 `thm:interp`) | `interp_conditions_of_exists_qg`, `interp_counterexample_finite_zero_subopt`, `interp_counterexample_infinite_index`, `convexOn_infDist_sq`, `exists_convex_isQuadUpperBounded_interp_iff` |
| `Papers/arxiv_2205_15033/HeavyBall.lean` | Sec. 2.3 & App. C (Eq. (6) `alg:hb_ogm`, Thm. 2.4 `thm:main`, Cor. 2.5 `cor:optimal`) | `isHeavyBallQGTraj_iff_momentum`, `lyapunovV`, `lyapunovV_succ_le`, `main_optimal_guarantee`, `exists_mem_hilbertSubdiff_inner_eq_zero_of_isExactLineSearchStep`, `heavyBallQG_optimal_guarantee`, `heavyBallLS_optimal_guarantee`, `heavyBallQG_linfNormSq_witness`, `heavyBallLS_linfNormSq_witness` |
| `Papers/arxiv_2205_15033/RelativeGrowth.lean` | Sec. 3.3 & App. F (Algs. 4–5 `alg:hb_general`, `alg:hb_lip_from_qg`, Thm. 3.3 `thm:hb_general`) | `relGrowthInv`, `relGrowthStepWeight`, `relGrowthStepWeight_eq_inv_deriv`, `IsHeavyBallRGTraj`, `heavyBallRG_convergence`, `heavyBallRG_linear`, `IsHeavyBallLipTraj`, `heavyBallLip_convergence`, `heavyBallRG_sqrt_add_linear` |
| `Papers/arxiv_2205_15033/Restart.lean` | App. G (Alg. 8 `alg:hb_restart`, Thm. G.3 `thm:hb_restart`, Cor. G.4 `cor:hb_restart`, Ex. G.5) | `restartPeriod`, `div_floor_mul_exp_le_one_sub_inv_pow`, `one_sub_inv_pow_le_exp_mul_pow`, `IsHeavyBallRestartTraj`, `heavyBallRestart_dist_sq_le`, `heavyBallRestart_val_le`, `logisticObj2D`, `logisticSq2D`, `logisticSq2D_restart_active_witness` |
| `Papers/arxiv_2205_15033.lean` | Umbrella export | Re-exports all eight modules above |

## Building

```bash
lake build
```
