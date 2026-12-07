# Ensemble Methods for Robust Support Vector Machines using Integer Programming (`arXiv:2203.01606v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the mathematical theory, optimization
reformulations, algorithms, and worked geometric examples of Jannis Kurtz, *Ensemble Methods for
Robust Support Vector Machines using Integer Programming* (`arXiv:2203.01606v1`).

## Formalization Notes

The notes below record a boundary-case statement discrepancy identified while formalizing
Jannis Kurtz, *Ensemble Methods for Robust Support Vector Machines using Integer Programming*,
`arXiv:2203.01606v1` (https://arxiv.org/abs/2203.01606), under standard Lean axioms.

---

### 1. Boundary Tie Behavior in Lemma 1 and Its Ensemble-Fooling Consequence

- **Source location**: `main_paper.tex` (`arXiv:2203.01606v1`), Section 3.1 (*The Adversarial
  Problem*), Lemma 1 (Problem (8), lines 379–390), its proof (lines 391–397), and the
  ensemble-fooling remark immediately following the proof (lines 398–399).
- **Source statement**: Section 3.1 defines an adversary as fooling hyperplane $H_i$ at $(x^j, y^j)$
  when $y^j (w_i^\top (x^j + \delta^j) + b_i) < 0$ (lines 371–375), and defines the Exact
  Adversarial Problem as finding $\delta^j \in U_j$ maximizing the number of fooled hyperplanes
  (lines 377–378). Lemma 1 states that the Exact Adversarial Problem is solved by the mixed-integer
  program (8),
  $$
  \min_{\delta \in \mathbb{R}^n,\, z \in \{0, 1\}^k} \sum_{i=1}^k z_i
  \quad \text{s.t.} \quad
  y^j (w_i^\top (x^j + \delta) + b_i) \le M_i z_i \;\;\forall i \in [k], \quad \|\delta\| \le r_j,
  $$
  with $M_i := \|w_i\|_2 (\|x^j\|_2 + R) + |b_i|$ and $R = \max_{\delta \in U_j} \|\delta\|_2$, and
  that the optimal objective value $v^*$ equals the number of hyperplanes that are not fooled. The
  subsequent remark (line 398) concludes that if $v^* \le \lfloor \frac{k-1}{2} \rfloor$, then the
  ensemble model is fooled with respect to $x^j$.
- **Note**: In the proof of Lemma 1 (line 396), from $y^j (w_i^\top (x^j + \delta^*) + b_i) \le 0$
  and $z_i^* = 0$ it is deduced that $x^j + \delta^*$ is misclassified (and fooled) by $H_i$. When
  a perturbed point lies directly on hyperplane $H_i$, however, $y^j (w_i^\top (x^j + \delta^*) + b_i) = 0$:
  1. Under the strict inequality definition $y^j (w_i^\top (x^j + \delta^*) + b_i) < 0$, hyperplane
     $H_i$ is not fooled.
  2. Moreover, for $y^j = 1$, the paper's sign convention $\mathrm{sgn}(0) = 1$ (Section 2.1,
     line 144) assigns prediction $\mathrm{sgn}(w_i^\top (x^j + \delta^*) + b_i) = 1 = y^j$, so
     $x^j + \delta^*$ is classified *correctly* by $H_i$, even though the constraint
     $0 \le M_i z_i$ allows $z_i^* = 0$.

  Consequently, Problem (8) maximizes the number of *weakly* fooled
  hyperplanes $\#\{i \in [k] \mid y^j (w_i^\top (x^j + \delta) + b_i) \le 0\}$ (equivalently,
  minimizes $\#\{i \in [k] \mid y^j (w_i^\top (x^j + \delta) + b_i) > 0\}$) rather than the number
  of strictly fooled hyperplanes $\#\{i \in [k] \mid y^j (w_i^\top (x^j + \delta) + b_i) < 0\}$.
  When two or more foolable hyperplanes intersect inside $x^j + U_j$, every optimal solution of
  Problem (8) can place $x^j + \delta^*$ on their intersection where strictly
  fewer hyperplanes (or none at all) are fooled or misclassified.
- **Verified counterexamples on the intended domain (`Papers/arxiv_2203_01606/EnsembleExact.lean`)**:
  - `Papers.arxiv_2203_01606.exactAdvMip_boundary_counterexample_foolable`: In dimension $n = 2$
    with $k = 2$ hyperplanes $w_1 = (1, 0)$, $w_2 = (-1, 0)$, $b_1 = b_2 = 0$, sample $x^j = (0, 0)$,
    binary label $y^j = 1 \in \{-1, 1\}$, and unit Euclidean ($\ell_2$) uncertainty ball $U_j$ of
    radius $r_j = 1 > 0$:
    - Both normal vectors are nonzero and both hyperplanes are foolable on $U_j$ (so both survive
      the foolable-hyperplane pre-filtering step in Algorithm 1).
    - Every optimal solution $(\delta^*, z^*)$ of Problem (8) satisfies
      $z^* = (0, 0)$, $\delta^*_1 = 0$, optimal MIP value $v^* = 0$, strict fooled count $0$, and
      $\mathrm{sgn}(w_i^\top (x^j + \delta^*) + b_i) = 1 = y^j$ for both $i \in \{1, 2\}$.
    - Meanwhile, $\delta = (1, 0) \in U_j$ strictly fools $H_2$, and the true minimum number of
      non-fooled hyperplanes over $U_j$ is $1 \ne 0$.
  - `Papers.arxiv_2203_01606.exactAdvMip_ensemble_fooling_counterexample`: Adding a third
    hyperplane $w_3 = (0, 1)$, $b_3 = 2$ ($k = 3$, odd) on the same unit Euclidean ball in
    $\mathbb{R}^2$ gives optimal MIP value $v^* = 1 \le \lfloor (3 - 1) / 2 \rfloor = 1$ (attained
    at $\delta^* = (0, 0)$, $z^* = (0, 0, 1)$), yet for every $\delta \in U_j$, at least $2$ of the
    $3$ hyperplanes are non-fooled, no $\delta \in U_j$ fools the ensemble, and the majority-vote
    prediction equals $+1 = y^j$ across the entire uncertainty ball.
- **Amended statements proved in `Papers/arxiv_2203_01606/EnsembleExact.lean`**:
  1. **Exact characterization of Problem (8) as written**:
     `isLeast_exactAdvMip_iff_weakFooled` and `exists_isLeast_exactAdvMip` prove that $(\delta^*, z^*)$
     is feasible and optimal for Problem (8) if and only if $\delta^* \in U_j$
     maximizes `weakFooledCount` ($\le 0$) over $U_j$ and
     $z_i^* = \mathbf{1}_{y^j (w_i^\top (x^j + \delta^*) + b_i) > 0}$, with optimal value
     `strictNonFooledCount`.
  2. **Boundary-avoidance sufficiency**: `exactAdvMip_solves_exactAdv_of_strict_at_zero` and
     `exactAdvMip_solves_exactAdv_of_notMem_hyperplane` prove that whenever an optimal MIP
     perturbation $\delta^*$ avoids boundary ties at indices with $z_i^* = 0$ (in particular,
     whenever $x^j + \delta^* \notin H_i$ for all $i$), $\delta^*$ solves the strict Exact
     Adversarial Problem and the optimal MIP value equals `nonFooledCount`.
  3. **Strict $\varepsilon$-margin MIP repair**: `IsEpsExactAdvMipFeasible`,
     `isLeast_epsExactAdvMip_iff`, and `exists_pos_eps_epsExactAdvMip_solves_exactAdv` prove that
     tightening the Big-$M$ constraint to
     $y^j (w_i^\top (x^j + \delta) + b_i) + \varepsilon (1 - z_i) \le M_i z_i$ admits a threshold
     $\varepsilon_0 > 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$, the tightened MIP
     attains its minimum and *every* optimal solution $(\delta^*, z^*)$ maximizes strict
     `fooledCount` with optimal objective value equal to `nonFooledCount`.
  4. **Ensemble-fooling threshold trichotomy on the true minimum non-fooled count**:
     `minNonFooledCount_le_floor_iff_exists_foolsEnsemble`,
     `ceil_div_two_le_minNonFooledCount_iff_not_exists_foolsEnsemble`,
     `not_exists_foolsEnsemble_of_ceil_le_minNonFooledCount`, and `minNonFooledCount_trichotomy`
     establish the exact threshold characterizations for `minNonFooledCount`.

## Source & Attribution

- **Title**: *Ensemble Methods for Robust Support Vector Machines using Integer Programming*
- **Author(s)**: Jannis Kurtz
- **Copyright**: Copyright © 2022 Jannis Kurtz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.01606 (`arXiv:2203.01606v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero
  custom axioms or `sorry`s):
  - **Section 2 (Preliminaries)**: Arbitrary definite norms on $\mathbb{R}^n$ (`Fin n → ℝ`),
    norm-ball uncertainty sets $U_j = \{\delta \in \mathbb{R}^n \mid \|\delta\| \le r_j\}$,
    $\ell_p$ norms ($1 \le p \le \infty$), dual norms $\|\cdot\|^*$ and exact $\ell_p / \ell_q$
    duality, the binary classification sign function $\mathrm{sgn}(0) = 1$, affine hyperplanes,
    hinge loss, classical soft-margin `(SVM)` and its quadratic epigraph program (including global
    attainment for all datasets and nonnegative weights), and classical `(RO-SVM)` together with
    its dual-norm finite-constraint equivalence and $\ell_2 / \ell_1 / \ell_\infty$ reductions.
  - **Section 3.0 & Section 3.1 (Majority-Vote Ensembles & Exact Adversarial Problem)**:
    Majority-vote prediction, the two-dimensional $\ell_\infty$ separation example from Figure 1
    (proving impossibility for any single hyperplane and exact robust separation by three
    hyperplanes), boosting sample weights $\gamma_j^t$ and $\lambda_j^t = \frac{1}{1 + \gamma_j^t}$,
    dual-norm characterization of foolable hyperplanes, the iterative Robust Ensemble Method
    (Algorithm 1), the Exact Adversarial Problem and its Big-$M$ mixed-integer programming
    formulation (Lemma 1, including boundary tie counterexamples and repaired characterizations),
    the ensemble-fooling threshold trichotomy, and $2^k$ continuous subset-enumeration programs.
  - **Section 3.2 (Relaxed Adversarial Problem)**: Matrix-vector formulation $f(A\delta + c)$,
    Fenchel conjugate $f^*$ of $f(t) = \sum_{i=1}^k [t_i]_+$ as the characteristic indicator of
    $[0, 1]^k$, the dual-norm unit-cube reformulation and optimal perturbation recovery over
    $\ell_p$ balls (Theorem 2), exact mixed-integer programming reformulations and closed-form
    extremal perturbations for $\ell_\infty$ (Corollary 3) and $\ell_1$ (Corollary 4) uncertainty,
    and concrete 2D orthogonal-ensemble benchmarks separating the $\ell_1$, $\ell_2$, and
    $\ell_\infty$ optimal values ($8 < 9 < 11$).
  - **Section 3.3 & Section 4.2 (Heuristic Adversarial Algorithm & Evaluation Framework)**:
    Adversarial hyperplane weights $\beta_i = [1 + y^j (w_i^\top x^j + b_i)]_+$, normalized weights
    $\tilde{\beta}_i$, norm-normalized heuristic perturbation $\delta^j$ (Algorithm 2), the worked
    two-hyperplane 2D computation in Example 5 / Figure 2, columnwise dataset standardization
    (zero empirical mean and unit empirical standard deviation), worst-case attacked test accuracy,
    instantiations of `Ens-E`, `Ens-R`, and `Ens-H`, and strict worst-case accuracy separation on
    Figure 1 ($1$ vs. $\le 2/3$).
- **Outside formal scope**: The empirical Python / `scikit-learn` / Gurobi experiments, plots, and
  numerical accuracy and runtime tables on the Random Gaussian, Breast Cancer Wisconsin, and UCI
  Digits datasets in Sections 4.1, 4.3–4.5, and the Appendix.

## Section-to-Module Mapping

| Paper section (`arXiv:2203.01606v1`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2203_01606.lean` | Re-exports all modules under `namespace Papers.arxiv_2203_01606` |
| §2.1–§2.3 Notation, `(SVM)`, `(RO-SVM)` | `Papers/arxiv_2203_01606/Preliminaries.lean` | `IsDefinite`, `uncertaintySet`, `lpSeminorm`, `dualNorm`, `dualNorm_lpSeminorm_of_holderConjugate`, `binarySign`, `hingeLoss`, `svmObjective`, `isLeast_svmObjective_iff_svmQp`, `exists_isLeast_svmObjective`, `roSvmObjective`, `forall_mem_uncertaintySet_marginLoss_le_iff`, `isLeast_roSvmObjective_iff_dualFeasible` |
| §3.0–§3.1 Majority Vote, Algorithm 1 step, Lemma 1 | `Papers/arxiv_2203_01606/EnsembleExact.lean` | `ensemblePredict`, `not_exists_single_hyperplane_fig1`, `exists_three_hyperplanes_fig1`, `ensembleGamma`, `ensembleLambda`, `IsFoolable`, `isFoolable_iff_dualNorm_pos`, `robustEnsembleStep`, `isLeast_svmObjective_robustEnsembleStep`, `fooledCount`, `FoolsEnsemble`, `IsExactAdvMipFeasible`, `isLeast_exactAdvMip_iff_weakFooled`, `exactAdvMip_solves_exactAdv_of_notMem_hyperplane`, `exists_pos_eps_epsExactAdvMip_solves_exactAdv`, `minNonFooledCount_trichotomy` |
| §3.2 Relaxed Adversarial Problem (Theorem 2, Corollaries 3–4) | `Papers/arxiv_2203_01606/RelaxedAdversarial.lean` | `relaxedAdvObj`, `sumPosPart`, `fenchelConjugate_sumPosPart`, `relaxedAdvDualObj`, `sSup_relaxedAdvObj_eq_sSup_relaxedAdvDualObj`, `isMaxOn_relaxedAdvObj_of_isMaxOn_dual_and_linear`, `IsRelaxedAdvInfMipFeasible`, `sSup_relaxedAdvObj_top_eq_sSup_relaxedAdvInfMip`, `isMaxOn_relaxedAdvObj_top_relaxedAdvInfOptDelta`, `IsRelaxedAdvL1MipFeasible`, `sSup_relaxedAdvObj_one_eq_sSup_relaxedAdvL1Mip`, `isMaxOn_relaxedAdvObj_one_relaxedAdvL1OptDelta` |
| §3.3 Heuristic Algorithm, Example 5 & §4.2 Evaluation / `Ens-*` | `Papers/arxiv_2203_01606/HeuristicAdversarial.lean` | `heuristicBeta`, `heuristicTildeBeta`, `heuristicDirection`, `heuristicPerturbation`, `seminorm_heuristicPerturbation_eq`, `ex5_heuristicTildeBeta`, `ex5Delta_eq`, `ex5_perturbed_hyperplanePredict`, `standardizeDataset`, `empiricalMean_standardizeDataset_eq_zero`, `empiricalStd_standardizeDataset_eq_one`, `worstCaseAccuracy`, `robustEnsemble`, `ensExact`, `ensRelaxed`, `ensHeuristic`, `worstCaseAccuracy_single_hyperplane_fig1_lt_fig1Ensemble` |
