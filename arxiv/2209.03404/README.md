# Formalization of *On the $(s,r)$-contractive multi-valued operator and affirmative answers to an open question* (`arXiv:2209.03404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Section 2, Equation `(2.2)` (`main.tex:200`) — Intermediate display equality in the proof of Theorem 2.1:**
  In the final equality of Equation `(2.2)`, the manuscript writes
  $$\max\left\{d(x_n,z),\mathcal{H}(\{x_n\},Tx_n),\frac{2d(x_n,z)+\mathcal{H}(\{x_n\},Tx_n)}{2}\right\}
    = \max\left\{d(x_n,z),\mathcal{H}(\{x_n\},Tx_n),d(x_n,z)+\mathcal{H}(\{z\},Tx_n)\right\}.$$
  This equality does not hold in general, even for a non-singleton $(1, 3/4)$-contractive operator on complete $\mathbb{R}$ with strict fixed point $z = 0$ (e.g., `Papers.arxiv_2209_03404.discontinuousPopescuMap` at $x = 1$, where $T(1) = [-1/2, 1/2]$, $d(1, 0) = 1$, $\mathcal{H}(\{1\}, T(1)) = 3/2$, and $\mathcal{H}(\{0\}, T(1)) = 1/2$, so the left-hand side equals $7/4$ while the right-hand side equals $3/2$). The compiled counterexample theorem `Papers.arxiv_2209_03404.discontinuousPopescuMap_eq_4_2_counterexample` (`Papers/arxiv_2209_03404/Witnesses.lean`) proves this strict inequality under standard Lean axioms.
  - **Adjusted formulation and downstream preservation:** Every subsequent inequality in the proof of Theorem 2.1 uses only the valid additive upper bound
    $$\mathcal{M}_T(x, z) \le d(x, z) + \mathcal{H}(\{x\}, Tx),$$
    formalized in `Papers.arxiv_2209_03404.multivaluedCiricMax_le_dist_add_hausdorffDist` (together with `Papers.arxiv_2209_03404.multivaluedCiricMax_le_max_of_cb` and `Papers.arxiv_2209_03404.extMultivaluedCiricMax_le_edist_add_hausdorffEDist`), so all downstream quantitative estimates (Eqs. `(2.3)`–`(2.5)`) and Theorem 2.1 hold in full generality without modification.

## Source & Attribution

- **Title**: *On the $(s,r)$-contractive multi-valued operator and affirmative answers to an open question* (arXiv metadata title: *On the $(s,r)$-contractive multi-valued operator and affirmative answer to an open question*)
- **Author**: Farshid Khojasteh
- **Source**: https://arxiv.org/abs/2209.03404 (`arXiv:2209.03404v1`, submitted 2022-07-29)
- **Copyright**: Copyright © 2022 Farshid Khojasteh, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is licensed "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2209_03404.lean` and `Papers/arxiv_2209_03404/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the `arXiv:2209.03404v1` LaTeX manuscript (`main.tex`).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original author or licensors.

---

## Scope and Mathematical Coverage

Every compiled definition, equation, and theorem in `main.tex`
(strictly before `\end{document}`) is formalized inside `namespace Papers.arxiv_2209_03404`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one
intermediate proof-display discrepancy in Equation `(2.2)` documented in
`## Formalization Notes` and refuted by
`Papers.arxiv_2209_03404.discontinuousPopescuMap_eq_4_2_counterexample` alongside its sharp
repair `Papers.arxiv_2209_03404.multivaluedCiricMax_le_dist_add_hausdorffDist` (leaving every
theorem and quantitative bound intact).

- **Section 1 (Eq. `(1.1)`, Theorem 1.1, Eq. `(1.2)`, Definitions 1.2–1.4, Eq. `(1.3)`, Theorem 1.5, Theorem 1.6 (Open Question))**:
  - Fixed points `IsMultivaluedFixedPt`, $\mathrm{Fix}(T) = \{x \in X : x \in Tx\}$
    (`multivaluedFixedPoints`), strict fixed points (endpoints) $Tx = \{x\}$
    (`IsStrictMultivaluedFixedPt`), $\mathrm{SFix}(T) = \{x \in X : Tx = \{x\}\}$
    (`strictMultivaluedFixedPoints`), nonempty closed-bounded subsets $\mathcal{CB}(X)$
    (`IsClosedBounded`, `ClosedBoundeds`, `IsClosedBoundedValued`), closed subsets $\mathcal{CL}(X)$
    (`IsClosedValued`, `IsNonemptyClosedValued`), point-to-set distance (`infDist_eq_sInf_image`),
    and the minimax formula for the Pompeiu–Hausdorff metric $\mathcal{H}(A, B)$ (Eq. `(1.1)`,
    `hausdorffDist_eq_max_sSup_infDist`).
  - Suzuki's piecewise control function $\theta : [0, 1) \to (1/2, 1]$ (`suzukiTheta`,
    `antitoneOn_suzukiTheta`, `suzukiTheta_mem_Ioc`) and Suzuki's fixed-point and Picard-iteration
    convergence theorem on nonempty complete metric spaces (Theorem 1.1, Eq. `(1.2)`,
    `suzuki_fixedPoint_of_exists_param`, `existsUnique_fixedPt_of_suzuki_param`).
  - Multi-valued Weakly Picard ($\mathcal{MWP}$) operators (Definition 1.2,
    `IsMultivaluedWeaklyPicard`), the Ćirić–Popescu multivalued gauge $\mathcal{M}_T(x, y)$
    (Definition 1.3, Eq. `(1.3)`, `multivaluedCiricMax`, `extMultivaluedCiricMax`), Popescu's
    $(s, r)$-contractive multi-valued operators on $\mathcal{CB}(X)$ (`IsPopescuContractiveWith`)
    and $\mathcal{CL}(X)$ (`IsClosedPopescuContractiveWith`), well-posedness of the fixed-point
    problem with respect to $\mathcal{H}$ (Definition 1.4, `IsMultivaluedWellPosedOn`,
    `IsMultivaluedWellPosed`), and Popescu's fixed-point uniqueness and $s > 1$ well-posedness
    theorem (Theorem 1.5,
    `IsClosedPopescuContractiveWith.popescu_fixedPoints_and_wellPosed`,
    `IsPopescuContractiveWith.popescu_fixedPoints_and_wellPosed`).
- **Section 2 (Theorem 2.1, Eqs. `(2.1)`–`(2.5)`)**:
  - Automatic $\mathcal{CB}(X)$ boundedness for nonempty-closed-valued $(s, r)$-contractive
    operators with $s \ge 1$ and $\mathrm{SFix}(T) \neq \emptyset$
    (`IsClosedPopescuContractiveWith.isClosedBoundedValued_of_sfix_nonempty`,
    `IsClosedPopescuContractiveWith.toPopescu_of_sfix_nonempty`).
  - Quantitative Hausdorff convergence bounds $\mathcal{H}(Tx_n, \{z\}) \le \frac{2r}{1 - r}
    \mathcal{H}(\{x_n\}, Tx_n)$ and $d(x_n, z) \le \frac{1 + r}{1 - r} \mathcal{H}(\{x_n\}, Tx_n)$
    (Eqs. `(2.1)`–`(2.5)`), together with the counterexample
    `discontinuousPopescuMap_eq_4_2_counterexample` to the final equality of Eq. `(2.2)` and its
    sharp replacement `multivaluedCiricMax_le_dist_add_hausdorffDist`.
  - Affirmative answer to Popescu's open question (Theorem 1.6 (Open Question), Theorem 2.1,
    `IsClosedPopescuContractiveWith.answer_open_question`,
    `IsPopescuContractiveWith.answer_open_question`): for any $(1, r)$-contractive multi-valued
    operator $T$ with $\mathrm{SFix}(T) \neq \emptyset$, $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{z\}$
    and the fixed-point problem is well-posed with respect to $\mathcal{H}$ (in fact on arbitrary
    metric spaces without requiring completeness once $\mathrm{SFix}(T) \neq \emptyset$, and in
    both the $\mathcal{CL}(X)$ and $\mathcal{CB}(X)$ formulations).
  - Concrete non-vacuity and boundary-separation witnesses on $\mathbb{R}$ and
    $\mathbb{R} \times \mathbb{R}$ (`discontinuousPopescuMap`, `strictBoundaryPopescuMap`,
    `nonvacuity_open_question_cl_and_cb`, `nonvacuity_popescu_theorem_cl_and_cb`).

---

## Section-to-Module Mapping

| Manuscript Section (`arXiv:2209.03404v1`) | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Section 1 (reusable fixed-point theory) | `PaperLib.Topology.FixedPoint.Suzuki` | `Metric.suzukiTheta`, `Metric.IsSuzukiContractionWith`, `Metric.IsSuzukiContraction`, Suzuki's fixed-point theorem |
| Section 1 (reusable multivalued theory) | `PaperLib.Topology.FixedPoint.MultivaluedWellPosed` | `Function.multivaluedFixedPoints`, `Function.IsStrictMultivaluedFixedPt`, `Metric.IsMultivaluedWeaklyPicard`, `Metric.IsMultivaluedWellPosedOn`, `Metric.IsMultivaluedWellPosed` |
| Section 1 (Eq. `(1.1)`, Theorem 1.1, Eq. `(1.2)`, Definitions 1.2–1.4, Eq. `(1.3)`) | `Papers.arxiv_2209_03404.Defs` | Canonical recalls, `hausdorffDist_eq_max_sSup_infDist`, `suzuki_fixedPoint_of_exists_param`, `extMultivaluedCiricMax`, `IsPopescuContractiveWith`, `IsClosedPopescuContractiveWith` |
| Section 2 (Eqs. `(2.1)`–`(2.5)`) | `Papers.arxiv_2209_03404.QuantitativeEstimates` | Automatic $\mathcal{CL}(X) \to \mathcal{CB}(X)$ boundedness, sharp Ćirić–Popescu gauge bounds, quantitative Hausdorff estimates `(2.1)`–`(2.5)` |
| Section 2 (intended-domain witnesses and formalization note) | `Papers.arxiv_2209_03404.Witnesses` | `discontinuousPopescuMap` on $\mathbb{R}$, `discontinuousPopescuMap_eq_4_2_counterexample` (Eq. `(2.2)`), planar `strictBoundaryPopescuMap` on $\mathbb{R} \times \mathbb{R}$ separating $s = 1$ from $s > 1$ |
| Sections 1 & 2 (Theorem 1.5, Theorem 1.6 (Open Question), Theorem 2.1) | `Papers.arxiv_2209_03404.MainResults` | Affirmative resolution of Open Question (Theorem 2.1), Popescu's theorem (Theorem 1.5), joint non-vacuity witnesses `nonvacuity_open_question_cl_and_cb` and `nonvacuity_popescu_theorem_cl_and_cb` |
