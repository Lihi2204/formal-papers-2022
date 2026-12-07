# Why strengthening gap junctions may hinder action potential propagation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from *Why strengthening gap junctions may hinder
action potential propagation* by Erin Munro Krull and Christoph Börgers (`arXiv:2205.12185`,
2022-05-24), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Erin Munro Krull and Christoph Börgers, *Why strengthening gap junctions may hinder action
potential propagation*, `arXiv:2205.12185` (`2022-05-24`),
`MunrokrullBorgers_APPropagationThroughGapJunctions.tex`.

### 1. Admissibility of $L_{g,0}$ when $v_T < V_u < v_i - F(v_i) / F'(v_i)$

- **Source location**: `MunrokrullBorgers_APPropagationThroughGapJunctions.tex` (`arXiv:2205.12185`),
  Section 2.5 (lines 229–232, 274–277, and 307) and Section 2.7 (lines 372–377).
- **Note**: Section 2.5 states that for any $V_u > v_T$, the $k = 0$ load line
  $L_{g,0}$ is admissible whenever $g_{\min} < g < g_{\max}$, and describes the firing region as
  $g_{\min} < g < g_{\max}$, $0 \le k < k_{\max}(g)$, noting later that when $g_\ast \ge g_{\max}$
  the dashed part of the upper boundary is absent. In fact, for the small-$V_u$ regime
  $v_T < V_u < v_i - F(v_i) / F'(v_i)$ (equivalently $g_{\max} < g_\ast$; see
  `gMax_le_gStar_iff` and `gStar_lt_gMax_iff`), $k_{\max}(g) = F'(w(g)) / g - 1$ vanishes at a root
  $g_2 \in (g_{\mathrm{peak}}, g_{\max})$ strictly before $g_{\max}$ and turns negative for all
  $g > g_2$ (whereas at the borderline $g_\ast = g_{\max}$ one has $k_{\max}(g) > 0$ across
  $(g_{\min}, g_{\max})$ and $k_{\max}(g_{\max}) = 0$). Hence $L_{g,0}$ fails admissibility on
  $[g_2, g_{\max}) \subset (g_{\min}, g_{\max})$. Likewise, Section 2.7 places the solid curve
  $k = k_{\max}(g)$ inside the nonnegative quadrant $(0, \infty) \times [0, \infty)$ across all of
  $[g_{\min}, g_\ast)$, which holds only when $g_\ast \le g_{\max}$ (automatic in the paper's
  primary setting $V_u = 1$ via `gStar_lt_gMax_one`); when $g_{\max} < g_\ast$,
  $(g, k_{\max}(g)) \notin (0, \infty) \times [0, \infty)$ for all $g \in (g_2, g_\ast)$.
- **Lean counterexample**: `Papers.arxiv_2205_12185.exists_erratum_small_Vu_not_admissible`
  (in [`SingleCellFiring.lean`](Papers/arxiv_2205_12185/SingleCellFiring.lean)) exhibits $v_T = 1/5$, $V_u = 11/50$, and
  $g = 27/100$, proving $0 < v_T < 1/2$, $v_T < V_u$, $g_{\min} < g < g_{\max} < g_\ast$, and
  `kMax (1 / 5) (11 / 50) (27 / 100) < 0`, while
  `¬ IsAdmissible (1 / 5) (11 / 50) (27 / 100) 0` and
  `¬ HasFiringResponse (1 / 5) (11 / 50) (27 / 100) 0`.
- **Sharp formalization**: `isAdmissible_iff` and `hasFiringResponse_iff_kMax` prove the exact
  characterization `gMin vT Vu < g ∧ g < gMax vT ∧ k < kMax vT Vu g` across all $V_u > v_T$
  (where $k < k_{\max}(g)$ automatically rules out $k \ge 0$ when $k_{\max}(g) \le 0$). On
  $(0, \infty) \times [0, \infty)$, `not_continuousWithinAt_vInfty_on_solidCurve` and
  `continuousWithinAt_vInfty_iff` (in [`SingleCellContinuity.lean`](Papers/arxiv_2205_12185/SingleCellContinuity.lean))
  prove the exact continuity equivalence across all $v_T < V_u$ without assuming $g_\ast \le g_{\max}$:
  since `p ∈ Set.Ioi 0 ×ˢ Set.Ici 0` enforces `0 ≤ p.2`, the condition `p.2 = kMax vT Vu p.1`
  automatically restricts the discontinuity locus to $[g_{\min}, g_2]$ when $g_{\max} < g_\ast$
  (including the $k = 0$ jump at $(g_2, 0)$) and to $[g_{\min}, g_\ast)$ when $g_\ast \le g_{\max}$;
  `continuousWithinAt_vInfty_iff_one` specializes this to $V_u = 1$.

### 2. Boundary Behavior of Tree Propagation at $(g, k) = (g_{\min}, 0)$

- **Source location**: `MunrokrullBorgers_APPropagationThroughGapJunctions.tex` (`arXiv:2205.12185`),
  Section 3.2 (, line 444) and Section 3.3 (,
  lines 468 and 483–485).
- **Note**: Theorem 3.1 states that when
  $g k \le F'(v_E)$, the chain iterates satisfy $\lim_{j \to \infty} v_j = v_+$ if and only if
  the line $G_+(v) = g(k + 1)v - g v_+$ through $(v_+, F(v_+))$ lies below or at most touches the
  critical segment tangentially. Section 3.3 accordingly writes the persistent propagation region
  as $g \ge g_{\min}$, $0 \le k \le k_{\mathrm{prop}}(g)$, stating that at $g = g_{\min}$ there is
  persistent propagation for $k = 0$. At the exact boundary $(g, k) = (g_{\min}, 0) = (v_T^2 / 4, 0)$,
  however, $v_+ = 1$, the line $G_+(v) = g_{\min}(v - 1)$ touches the critical segment tangentially
  at $v_T / 2$, and the ODE right-hand side factors as $(1 - v)(v - v_T / 2)^2$. Because
  `vInfty` / $\varphi(1)$ selects the *smallest* nonnegative equilibrium, the very first iterate is
  $v_1 = \varphi(1) = v_T / 2 < v_T$, from which the monotone sequence $v_j$ converges to $0$
  rather than to $v_+ = 1$. Whenever $k > 0$ and $G_+$ touches the critical segment tangentially,
  one has $v_+ < 1 = v_0$, so strict monotonicity $v_j > v_+$ holds for all $j$ and convergence to
  $v_+$ succeeds.
- **Lean counterexample**: `Papers.arxiv_2205_12185.chainIterate_at_gMinTree_zero_tendsto_zero`
  (in [`TreePropagation.lean`](Papers/arxiv_2205_12185/TreePropagation.lean)) proves for every $0 < v_T < 1/2$ that at
  $(g, k) = (g_{\min}, 0)$ the line $G_+$ satisfies `LineThroughVPlusBelowOrTangent vT (gMinTree vT) 0`
  and `vPlus vT (gMinTree vT) 0 = 1`, yet `chainIterate vT (gMinTree vT) 0 1 = vT / 2` and
  `Tendsto (chainIterate vT (gMinTree vT) 0) atTop (nhds 0)`.
- **Sharp formalization**: `tendsto_chainIterate_vPlus_iff` proves that for $g k \le F'(v_E)$ one
  has `Tendsto (chainIterate vT g k) atTop (nhds (vPlus vT g k))` if and only if
  `LineThroughVPlusBelowOrTangent vT g k ∧ ¬ (g = gMinTree vT ∧ k = 0)`, and
  `hasPersistentPropagation_iff` establishes the exact region
  `gMinTree vT < g ∧ k ≤ kProp vT g`.

## Source & Attribution

- **Title**: *Why strengthening gap junctions may hinder action potential propagation*
- **Author(s)**: Erin Munro Krull, Christoph Börgers
- **Copyright**: Copyright © 2022 Erin Munro Krull, Christoph Börgers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.12185 (`arXiv:2205.12185v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

This formalization covers all analytical models, definitions, characterizations, and theorems in
Sections 2–3 and the Appendix of `arXiv:2205.12185` (`MunrokrullBorgers_APPropagationThroughGapJunctions.tex`),
and omits the numerical biophysical ODE simulations in Section 4 (Hodgkin–Huxley neuronal axon model
and Luo–Rudy myocyte model, Figure 18).

All theorems are proved under standard Lean axioms without unproved assumptions or external
axiomatic postulates. Two minor boundary discrepancies found in the preprint's single-cell small-$V_u$
regime and tree-propagation boundary at $(g_{\min}, 0)$ are documented with explicit Lean
counterexamples and sharp repaired characterizations in `## Formalization Notes`.

## Module Overview

| Module | Preprint section | Main contents |
|:--- |:--- |:--- |
| [`CubicModel.lean`](Papers/arxiv_2205_12185/CubicModel.lean) | §§2.1–2.3, 2.7 | Cubic firing current $F(v) = v(v - v_T)(1 - v)$, critical points $v_{\min}, v_T, v_i, v_E, v_{\max}$, gap-junction load $G(v)$, rest excitability criterion $k_{\mathrm{exc}}(g)$, global ODE existence/uniqueness, and convergence from $v(0) = 0$ to $v_\infty(g, k)$ |
| [`SingleCellFiring.lean`](Papers/arxiv_2205_12185/SingleCellFiring.lean) | §§2.4–2.6 | Dynamical firing response via threshold-rest collision, equivalence with load-line admissibility `IsAdmissible`, critical conductances $g_{\min}, g_{\mathrm{peak}}, g_\ast, g_{\max}$, unimodal connectivity boundary $k_{\max}(g)$, small-$V_u$ counterexample, and active / semi-active / passive regime witnesses |
| [`SingleCellContinuity.lean`](Papers/arxiv_2205_12185/SingleCellContinuity.lean) | §2.7 | Right-hand continuity along $k = k_{\max}(g)^+$, jump discontinuity along the nonnegative points of the solid curve $g_{\min} \le g < g_\ast$, and exact continuity characterization `continuousWithinAt_vInfty_iff` |
| [`TreePropagation.lean`](Papers/arxiv_2205_12185/TreePropagation.lean) | §§3.1–3.3 | Equilibrium-inverse $\psi$, propagation map $\varphi$, antitone iterates $v_j$, equilibria $v_-, v_+$, persistence/extinction dichotomy, $(g_{\min}, 0)$ boundary counterexample, and persistent propagation region $k_{\mathrm{prop}}(g)$ with optimal conductance $g_{\mathrm{opt}} = (v_T / (1 + v_T))^2$ |
| [`PassiveChain.lean`](Papers/arxiv_2205_12185/PassiveChain.lean) | Appendix | Steady-state passive chain difference equation, characteristic roots $0 < \alpha_- < 1 < \alpha_+$, general and bounded solutions, and modified connectivity threshold $k(1 - \alpha_-) < k_0$ |

## Section-to-Declaration Mapping

- **Section 2.1**: `firingCurrent`, `firingCurrentDeriv`,
  `firingCurrentSecondDeriv`, `inflectionPoint`, `localMinPoint`, `localMaxPoint`,
  `criticalSegment`, `strictConvexOn_firingCurrent`, `strictConcaveOn_firingCurrent`.
- **Section 2.2**: `gapCurrent`, `cellRhs`,
  `existsUnique_singleCellSolution`, `singleCellSolution`.
- **Section 2.3 & Section 2.5**:
  `restCollapsePoint`, `kExc`, `IsExcitableAtRest`, `isExcitableAtRest_iff`,
  `isExcitableAtRest_iff_lt_kExc`.
- **Section 2.4**: `HasFiringResponse`,
  `IsAdmissible`, `exists_rest_thresh_colliding_near_vuc`, `hasFiringResponse_iff_isAdmissible`.
- **Section 2.5**:
  `not_isAdmissible_of_le_threshold`, `gMax`, `gStar`, `gMax_le_gStar_iff`, `kPeak`, `gPeak`,
  `kStar`, `tangentPointZero`, `gMin`, `tangentPoint`, `kMax`, `kMax_strictMonoOn_left`,
  `kMax_strictAntiOn_right`, `isAdmissible_iff`, `exists_erratum_small_Vu_not_admissible`.
- **Section 2.6**: `IsActivePropagation`, `IsSemiActivePropagation`, `IsPassivePropagation`,
  `exists_active_semiActive_passive_witnesses`.
- **Section 2.7**: `vInfty`,
  `isSmallestEquilibrium_vInfty`, `tendsto_singleCellSolution_vInfty`,
  `tendsto_vInfty_right_on_solidCurve`, `not_continuousWithinAt_vInfty_on_solidCurve`,
  `continuousWithinAt_vInfty_iff`, `continuousWithinAt_vInfty_iff_one`.
- **Sections 3.1–3.2**: `psiMap`, `phiMap`, `chainIterate`, `vMinus`,
  `vPlus`, `gMinTree`, `gMinTree_eq_tangent_intercept`, `LineThroughVPlusBelowOrTangent`,
  `LineThroughVPlusStrictBelow`, `tendsto_chainIterate_zero_or_vPlus`,
  `tendsto_chainIterate_vPlus_iff`, `chainIterate_at_gMinTree_zero_tendsto_zero`.
- **Section 3.3**: `HasPersistentPropagation`, `gPropSwitch`, `kProp`,
  `kProp_tangency_iff`, `hasPersistentPropagation_iff`, `gOptTree`, `kProp_strictMonoOn_left`,
  `kProp_strictAntiOn_right`, `kProp_max_eq_gOptTree`, `benchmark_tree_propagation_vT_oneFifth`.
- **Appendix**:
  `IsPassiveChainEq`, `betaParam`, `chainDiscriminant`, `alphaPlus`, `alphaMinus`,
  `alphaMinus_pos`, `alphaMinus_lt_one`, `one_lt_alphaPlus`,
  `isPassiveChainEq_iff_exists_linearComb`, `isPassiveChainEq_bounded_iff`,
  `succ_eq_alphaMinus_mul_of_bounded`, `mul_one_sub_alphaMinus_lt_iff`.
