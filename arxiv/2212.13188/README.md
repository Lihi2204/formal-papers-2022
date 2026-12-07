# An Axiomatic Viewpoint on the Rogers–Veraart and Suzuki–Elsinger Models of Systemic Risk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuri Kabanov and Arthur Sidorenko, *An Axiomatic Viewpoint on the Rogers–Veraart and Suzuki–Elsinger Models of Systemic Risk*, `arXiv:2212.13188v1` (`arXiv:2212.13188v1`).

## Source & Attribution

- **Title**: An Axiomatic Viewpoint on the Rogers–Veraart and Suzuki–Elsinger Models of Systemic Risk
- **Authors**: Yuri Kabanov and Arthur Sidorenko
- **Source**: https://arxiv.org/abs/2212.13188 (`arXiv:2212.13188v1`, 26 December 2022, `math.OC`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (no separate copyright notice supplied in the compiled `.tex` source).
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind, as set forth in Section 4(b) of the CC0 1.0 legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2212_13188/`, `Papers/arxiv_2212_13188.lean`, and `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2212.13188v1`, translating its definitions, lemmas, theorems, and algorithms into machine-checked Lean 4. No endorsement by or affiliation with the original authors is implied.

## Scope & Foundations

Every mathematical definition, lemma, theorem, corollary, specialization, and algorithm in Sections 2–4 of `arXiv:2212.13188v1` (`Kabanov-Sidorenko.tex`, `lines 145–584`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero conditional open-conjecture hypotheses.

Two statement discrepancies in the compiled preprint (in Lemma 2.1 and Lemma 3.3) are documented under `## Formalization Notes` below alongside machine-checked counterexamples satisfying all standing assumptions of the model and sharp repaired theorems. In Section 4, `Papers.arxiv_2212_13188.pivotDiag_lt_one` also shows directly from row-substochasticity and nonnegativity that `P 0 0 < 1` (and hence `α * P 0 0 < 1` for every `α ∈ [0, 1]`) whenever bank `0` strictly defaults at `(l, H(l))`, so the auxiliary `α = 1, π^{11} = 1` subcase discussed at `lines 575–580` does not arise on that branch.

## Formalization Notes

### 1. Domain of affineness, monotonicity, and convexity in Lemma 2.1 (`\label{lem21}`, `Kabanov-Sidorenko.tex:192-195`, `arXiv:2212.13188v1`)

- **Source statement**:
  > If $x \in \mathbb{R}^N$, then the equations $V = G(x, V)$ and $V = G_+(x, V)$ have unique solutions. As functions of $x$, the solution of the first equation is affine, the solution of the second is convex increasing.
- **Note**:
  Both $G(x, V) = (e + \Pi' x + \Theta' V - l) \circ \mathbf{1}_{\{x = l\}}$ and $G_+(x, V) = (e + \Pi' x + \Theta' V - l)^+ \circ \mathbf{1}_{\{x = l\}}$ contain the discontinuous indicator $\Lambda(x) = \mathrm{diag}\,\mathbf{1}_{\{x = l\}}$. In the proof (`lines 198–210`), $\Lambda$ and $B = \Theta \Lambda$ are held fixed while varying $x$. Across switching boundaries where $\mathbf{1}_{\{x = l\}}$ changes:
  1. The unique solution $V_1(x)$ of $V = G(x, V)$ is not affine on $\mathbb{R}^N$ or on $[0, l]$: for $N = 2$, $e = (2, 2)$, $l^{01} = l^{10} = 1$, $l^{00} = l^{11} = 0$, and $\Theta = 0$, one has $l = (1, 1)$, $V_1(0, 1) = (0, 1)$, $V_1(1, 1) = (2, 2)$, and $V_1(1/2, 1) = (0, 3/2) \neq \frac{1}{2} V_1(0, 1) + \frac{1}{2} V_1(1, 1) = (1, 3/2)$.
  2. The unique solution $H(x)$ of $V = G_+(x, V)$ is neither monotone increasing nor convex on all of $\mathbb{R}^N$: on the same 2-bank network, $(1, 1) \le (2, 1)$ in $\mathbb{R}^2$ while $H(1, 1)^0 = 2 > 0 = H(2, 1)^0$, and at the midpoint of $(0, 1)$ and $(2, 1)$ one has $H(1, 1)^0 = 2 > 0 = \frac{1}{2} H(0, 1)^0 + \frac{1}{2} H(2, 1)^0$.
- **Counterexamples and repaired theorems (`Papers/arxiv_2212_13188/EquityAnalysis.lean`)**:
  - Counterexamples under all standing model assumptions (`0 ≤ e`, `0 ≤ l^{ij}`, `l^{ii} = 0`, `Θ` row-substochastic without eigenvalue `1`):
    - `Papers.arxiv_2212_13188.equityLinearSol_not_affine_on_Icc`
    - `Papers.arxiv_2212_13188.equityLinearSol_not_affine_univ`
    - `Papers.arxiv_2212_13188.equitySol_not_monotone_univ`
    - `Papers.arxiv_2212_13188.equitySol_not_convexOn_univ`
  - Repaired statements (sufficient for all downstream results in Sections 2–4, which evaluate $H$ only on $[0, l]$):
    - Unique solvability on $\mathbb{R}^N$: `Papers.arxiv_2212_13188.existsUnique_eq_equityMap`, `Papers.arxiv_2212_13188.existsUnique_eq_equityMapPos`
    - Monotonicity and convexity of $H$ on $[0, l]$: `Papers.arxiv_2212_13188.monotoneOn_equitySol_Icc`, `Papers.arxiv_2212_13188.convexOn_equitySol_Icc`
    - Global affineness on $\mathbb{R}^N$ for any fixed active support $I$: `Papers.arxiv_2212_13188.exists_affineMap_fixedSupport`

### 2. Assets symbol $x$ vs. default-adjusted $y$ in Lemma 3.3 (`Kabanov-Sidorenko.tex:456-458`, `arXiv:2212.13188v1`)

- **Source statement**:
  > The vector $\check p = (\mathbf{1} - \check a) \circ x(\check p, \check V) + \check a \circ l$.
- **Note**:
  The statement writes total assets $x(\check p, \check V) = e + \Pi' \check p + \Theta' \check V$ in place of default-adjusted assets $y(\check p, \check V) = \alpha e + \beta \Pi' \check p + \gamma \Theta' \check V$. Its proof (`lines 460–462`) uses constraint `(3.5)` ($\check p \ge y(\check p, \check V) - \kappa_1 \check a$) when $\check a^j = 0$ to conclude $\check p^j = y^j(\check p, \check V)$, which is strictly smaller than $x^j(\check p, \check V)$ whenever $\alpha < 1$ and $e^j > 0$. Lemma 3.5 (`line 475`) and Theorem 3.6 (`lines 486–499`) likewise rely on $\check p^j = y^j(\check p, \check V)$ when $\check a^j = 0$ to deduce $\check p = y(\check p, \check V) \wedge l$.
- **Counterexample and repaired theorem (`Papers/arxiv_2212_13188/IntegerProgramming.lean`)**:
  - Counterexample (`N = 2`, $e = (1/4, 1/4) > 0$, $l^{01} = l^{10} = 1$, $l^{00} = l^{11} = 0$, $\Theta = 0$, $\alpha = \beta = \gamma = 1/2$, $f_1 = f_2 = f_3 = (1, 1) > 0$) showing Problem **P2** attains its minimum and every optimal triple violates the literal $x$-formula: `Papers.arxiv_2212_13188.p2Opt_vec_ne_assets_erratum`.
  - Repaired statement ($\check p = (\mathbf{1} - \check a) \circ y(\check p, \check V) + \check a \circ l$): `Papers.arxiv_2212_13188.p2Opt_vec_eq`.

## Module Structure

| Paper section (`Kabanov-Sidorenko.tex`) | Lean module | Main contents |
| :--- | :--- | :--- |
| Section 2 (`lines 145–333`): Core definitions and expansion API | `Papers/arxiv_2212_13188/Defs.lean` | `totalLiabilities`, `relativeLiabilities`, `IsClearingPair`, `clearingPairs`, `clearingVectors`, `equityMap`, `equityMapPos`, `equityLinearSol`, `equitySol`, `equityBoundVec`, `phiZero`, `phiOne`, `phiB`, `fixedMap`, `minFixedPt`, `maxFixedPt`, `minimalClearingVector`, `maximalClearingVector`, `minimalClearingPair`, `maximalClearingPair`, `IsMaximalSystemSol`, `IsMinimalSystemSol` |
| Section 2 (`lines 147–233`): Equity evaluation, Lemmas 2.1–2.2, uniform bound $K$ | `Papers/arxiv_2212_13188/EquityAnalysis.lean` | `relativeLiabilities_mem_rowStochastic`, `relativeLiabilities_diag_eq_one_iff`, `relativeLiabilities_diag_eq_one_iff_forall_zero`, `existsUnique_eq_equityMap`, `existsUnique_eq_equityMapPos`, `equitySol_liab_eq_posPartFixedSol`, `monotoneOn_equitySol_Icc`, `convexOn_equitySol_Icc`, `exists_affineMap_fixedSupport`, `eq_equityMapPos_of_isClearingPair`, `eq_equitySol_of_isClearingPair`, Lemma 2.1 counterexamples |
| Section 2 (`lines 244–333`): Binary family $F_b$, Theorem 2.3, Corollary 2.4 | `Papers/arxiv_2212_13188/FixedPoint.lean` | `phiZero_mem_Icc`, `phiOne_mem_Icc`, `phiB_mem_Icc`, `fixedMap_mem_Icc`, `clearingVectors_eq_iUnion_fixedPts`, `isLeast_clearingVectors`, `isGreatest_clearingVectors`, `isLeast_clearingPairs`, `isGreatest_clearingPairs`, `isGreatest_maximalSystemSol`, `isLeast_minimalSystemSol` |
| Section 2 (`lines 239–240, 335–368`): Model specializations and incentive remark | `Papers/arxiv_2212_13188/Specializations.lean` | `isClearingPair_eisenbergNoe_iff`, `isClearingPair_zero_cross_iff`, `isGreatest_rogersVeraart_of_zero`, `isLeast_araratMeimanjanov_of_zero`, `exists_minimalClearingVector_lt_rogersVeraart`, `pairwise_disjoint_fixedPt_singletons`, `isClearingPair_one_iff_suzukiElsinger`, `minFixedPt_update_false_le_true`, `maxFixedPt_update_false_le_true`, `exists_bank_incentive_witness` |
| Section 3.1 (`lines 371–428`): Objective, bounds $\kappa, \kappa_1$, Problem **P1**, Lemma 3.1, Theorem 3.2 | `Papers/arxiv_2212_13188/ProblemP1.lean` | `milpObjective`, `assetsMap`, `defaultAssetsMap`, `equityBoundMax`, `assetsBoundMax`, `IsP1Admissible`, `exists_isMaxOn_p1Admissible`, `p1Opt_binary_eq_decide`, `p1Opt_eq_maximalClearingPair`, `maximalClearingPair_isMaxOn_p1Admissible` |
| Section 3.2 (`lines 428–500`): Problem **P2**, Lemmas 3.3–3.5, Theorem 3.6 | `Papers/arxiv_2212_13188/IntegerProgramming.lean` | `IsP2Admissible`, `checkGPos`, `IsP2SystemSol`, `exists_isMinOn_p2Admissible`, `p2Opt_vec_eq`, `p2Opt_vec_ne_assets_erratum`, `p2Opt_snd_le_equityBoundVec`, `p2Opt_equity_eq`, `p2Opt_binary_eq_decide`, `p2Opt_isLeast_isP2SystemSol_and_le_minimalClearingPair` |
| Section 4 (`lines 504–570`): Base case, equivariance, Gaussian pivot step | `Papers/arxiv_2212_13188/GaussianReduction.lean` | `isRowSubstochastic_of_rowSum_lt_one`, `no_eig_one_of_rowSum_lt_one`, `maximalClearingPair_eq_of_le_assets_at_liab`, `maximalClearingPair_comp_equiv`, `pivotDiag_lt_one`, `gaussStepCash`, `gaussStepLiab`, `gaussStepRel`, `gaussStepCross`, `gaussLiftPair`, invariant preservation lemmas |
| Section 4 (`lines 550–584`): Recursive Gaussian elimination for $(p^*, V^*)$ | `Papers/arxiv_2212_13188/GaussianMethod.lean` | `isMaximalSystemSol_succ_iff`, `maximalClearingPair_succ_eq_gaussLift`, `gaussianClearingPair`, `gaussianClearingPair_eq_maximalClearingPair` |
| Concrete intended-domain verification (`N = 2, 3`, $\Theta \neq 0$) | `Papers/arxiv_2212_13188/Witnesses.lean` | `witnessTwoDistinct_clearingPairs` (2-bank network with $\Theta \neq 0$, distinct $\alpha, \beta, \gamma \in (0, 1)$, strict separation $(p_*, V_*) < (p^*, V^*)$, and **P1**/**P2** optima) and `witnessThreeCross_gaussian` (3-bank network with $\Theta \neq 0$, partial default, and Gaussian elimination verification) |
| Umbrella re-export | `Papers/arxiv_2212_13188.lean` | Publicly exports all nine submodules above |
