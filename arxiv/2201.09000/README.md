# On Approximate Quasi Pareto Solutions in Nonsmooth Semi-Infinite Interval-Valued Vector Optimization Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen**, *"On approximate quasi Pareto solutions in nonsmooth semi-infinite interval-valued vector optimization problems"*, `arXiv:2201.09000v1`.

## Formalization Notes

The notes below record five statement discrepancies encountered while formalizing the compiled TeX source `GAPA-2021-0594_R1.tex` of Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen, *"On approximate quasi Pareto solutions in nonsmooth semi-infinite interval-valued vector optimization problems"* (`arXiv:2201.09000v1`, *Applicable Analysis*, 2022, DOI: `10.1080/00036811.2022.2027385`). Each item below is accompanied by a Lean 4 counterexample or exact subdifferential calculation satisfying all standing assumptions of the paper, together with an amended statement proved under standard Lean axioms.

---

### 1. Limiting Subdifferential of $f^U$ at $0$ in Example 3.10 (line 486)

- **Compiled source location (`arXiv:2201.09000v1`)**: Section 3, Example 3.10 (`GAPA-2021-0594_R1.tex`, lines 461–495; calculation at line 486).
- **Note**: For
  $$f^L(x) = \begin{cases} x/2, & x \ge 0, \\ 2x/3, & x < 0, \end{cases} \qquad f^U(x) = \begin{cases} 2x/3, & x \ge 0, \\ x/2, & x < 0, \end{cases}$$
  line 486 writes $\partial f^L(0) = \partial f^U(0) = \{1/2, 2/3\}$. While $f^L(x) = \min(x/2, 2x/3)$ is concave with Fréchet subdifferential $\widehat{\partial} f^L(0) = \emptyset$ and limiting subdifferential $\partial f^L(0) = \{1/2, 2/3\}$, the upper endpoint $f^U(x) = \max(2x/3, x/2)$ is convex on $\mathbb{R}$, so its Mordukhovich limiting subdifferential at $0$ coincides with its convex subdifferential $[1/2, 2/3]$ (in particular, $7/12 \in \partial f^U(0)$). Because $2/3 \in [1/2, 2/3]$, the main claim of Example 3.10 — that $(f, g_T)$ is strictly $\mathcal{E}$-pseudo-quasi generalized convex at $0$ for $\mathcal{E} = [2/3, 3/4]$ without being generalized convex at $0$ — remains completely valid.
- **Lean 4 disproof & exact calculation** (`Papers/arxiv_2201_09000/Optimality.lean`):
  - `Papers.arxiv_2201_09000.ex2_subdiff_fst`: proves `innerLimitingSubdiff ex2FL 0 = {1 / 2, 2 / 3}`.
  - `Papers.arxiv_2201_09000.ex2_subdiff_snd_eq_Icc` and `Papers.arxiv_2201_09000.ex2_subdiff_snd_ne_pair`: prove `innerLimitingSubdiff ex2FU 0 = Set.Icc (1 / 2) (2 / 3)`, `(7 / 12 : ℝ) ∈ innerLimitingSubdiff ex2FU 0`, and `innerLimitingSubdiff ex2FU 0 ≠ {1 / 2, 2 / 3}`.
- **Main example claims verified**: `Papers.arxiv_2201_09000.ex2_isStrictlyEpsPseudoQuasiGenConvexAt` and `Papers.arxiv_2201_09000.ex2_not_isGeneralizedConvexAt`.

---

### 2. Positive KKT Multipliers Under Non-Strict Approximate Generalized Convexity in Remark 3.12(ii) (lines 574–575)

- **Compiled source location (`arXiv:2201.09000v1`)**: Section 3, Remark 3.12(ii) (`GAPA-2021-0594_R1.tex`, lines 574–575).
- **Note**: Remark 3.12(ii) states that if $(f, g_T)$ is $\mathcal{E}$-pseudo-quasi generalized convex on $\Omega$ at $\bar x \in \mathcal{F}$ and KKT condition (3) holds with strictly positive multipliers $\lambda_i^L > 0$ and $\lambda_i^U > 0$ for all $i \in I$, then $\bar x \in \mathcal{E}\text{-}\mathcal{S}_1^q(\mathrm{SIVP})$. Under non-strict $\mathcal{E}$-pseudo-quasi generalized convexity (`Definition 3.8(i)`), a non-strict component inequality $f_i^L(x) \le f_i^L(\bar x) - \epsilon_i^U \|x - \bar x\|$ does not imply $\langle z_i^{*L}, \nu \rangle + \epsilon_i^U \|x - \bar x\| \le 0$ (its contrapositive only applies when $f_i^L(x) < f_i^L(\bar x) - \epsilon_i^U \|x - \bar x\|$). On $\Omega = \mathbb{R}$ ($m = 1$) with $\mathcal{E} = [0, 0]$, $g_t = 0$, and $1$-Lipschitz endpoints $f^L(x) = \max(0, \min(|x|, 1 - |x|))$, $f^U(x) = \max(1/2, 1 - x)$ ($f^L(x) \le 1/2 \le f^U(x)$ everywhere), KKT holds at $\bar x = 0$ with $\lambda^L = \lambda^U = 1/2 > 0$ via $z^{*L} = 1 \in \partial f^L(0) = [-1, 1]$ and $z^{*U} = -1 \in \partial f^U(0) = \{-1\}$, and $(f, g)$ is $\mathcal{E}$-pseudo-quasi generalized convex at $0$ (taking $\nu = 0$ for $x \le 0$ and $\nu = x$ for $x > 0$), yet $f(1) = [0, 1/2] <_{LU} [0, 1] = f(0)$, so $0 \notin \mathcal{E}\text{-}\mathcal{S}_1^q$.
- **Lean 4 counterexample** (`Papers/arxiv_2201_09000/Optimality.lean`):
  - `Papers.arxiv_2201_09000.not_isType1QuasiPareto_of_pos_kkt_and_epsPseudoQuasi` (on `remark312CounterObj`).
- **Amended statement** (`Papers/arxiv_2201_09000/Optimality.lean`):
  - `Papers.arxiv_2201_09000.isType1QuasiPareto_of_pos_kkt_and_strongEpsPseudoQuasi`: strengthening `IsEpsPseudoQuasiGenConvexAt` to `IsStrongEpsPseudoQuasiGenConvexAt` (adding the strict pseudo-convexity implication `0 < ⟪z, ν⟫ + ε‖x - xBar‖ → f(x) > f(xBar) - ε‖x - xBar‖`, which is still implied by `IsGeneralizedConvexAt` via `IsGeneralizedConvexAt.isStrongEpsPseudoQuasiGenConvexAt`) yields $\bar x \in \mathcal{E}\text{-}\mathcal{S}_1^q$.

---

### 3. Strict $\mathcal{E}$-Pseudo-Quasi Generalized Convexity on $\Omega = \mathbb{R}$ in Example 3.13 (lines 581–594)

- **Compiled source location (`arXiv:2201.09000v1`)**: Section 3, Example 3.13 (`GAPA-2021-0594_R1.tex`, lines 581–594).
- **Note**: Example 3.13 sets $m = 1$, $f^L(x) = f^U(x) = x/2$ ($x \ge 0$), $2x/3$ ($x < 0$), $g_t(x) = -t x$ ($t \in [0, 1]$), $\Omega = \mathbb{R}$, and $\mathcal{E} = [2/3, 2/3]$, and states that $(f, g_T)$ is strictly $\mathcal{E}$-pseudo-quasi generalized convex on $\Omega$ at $\bar x = 0$ so Theorem 3.11(ii) applies. Because Definition 3.8(ii) quantifies over all $x \in \Omega \setminus \{\bar x\}$ (not merely feasible points $x \in \mathcal{F} = [0, \infty)$), evaluating at $x = -1 \in \mathbb{R} \setminus \{0\}$ and $z^{*L} = 2/3 \in \partial f^L(0)$ forces any $\nu \in \mathbb{R}$ satisfying $\langle b^*, \nu \rangle \le |-1 - 0| = 1$ for all $b^* \in [-1, 1]$ to obey $\nu \ge -1$, whence $\langle 2/3, \nu \rangle + \frac{2}{3}|{-1}| = \frac{2}{3}(\nu + 1) \ge 0$, whereas $f^L(-1) = -2/3$ is not strictly greater than $f^L(0) - \frac{2}{3}|{-1}| = -2/3$. Note that $0 \in \mathcal{E}\text{-}\mathcal{S}_1^q$ itself holds directly because $\mathcal{F} = [0, \infty)$.
- **Lean 4 disproof & direct primal check** (`Papers/arxiv_2201_09000/Optimality.lean`):
  - `Papers.arxiv_2201_09000.ex313_not_isStrictlyEpsPseudoQuasiGenConvexAt_univ`: refutes `IsStrictlyEpsPseudoQuasiGenConvexAt` on `Ω = Set.univ` at `0` for `ε = [2/3, 2/3]`.
  - `Papers.arxiv_2201_09000.ex313_zero_isType1QuasiPareto_and_kkt`: proves directly that `feasibleSet Set.univ ex2Constr = Set.Ici 0`, KKT holds at `0`, and `0` is type-1 $\mathcal{E}$-quasi Pareto.
- **Amended versions** (`Papers/arxiv_2201_09000/Optimality.lean`):
  - `Papers.arxiv_2201_09000.ex313_repaired_Ici`: restricting the abstract constraint set to $\Omega = [0, \infty)$ (preserving $\mathcal{F} = [0, \infty)$) yields `IsStrictlyEpsPseudoQuasiGenConvexAt` while keeping `¬ IsGeneralizedConvexAt`.
  - `Papers.arxiv_2201_09000.ex313_repaired_eps`: keeping $\Omega = \mathbb{R}$ and enlarging $\mathcal{E}$ to $[3/4, 3/4]$ makes `IsStrictlyEpsPseudoQuasiGenConvexAt` hold on all of $\mathbb{R}$ so Theorem 3.11(ii) applies directly.

---

### 4. Mond–Weir Dual Feasibility at $\bar y = 1$ in Example 4.2 (lines 727–736)

- **Compiled source location (`arXiv:2201.09000v1`)**: Section 4, Example 4.2 (`GAPA-2021-0594_R1.tex`, lines 727–736).
- **Note**: For $f(x) = [x^3/3,\, x^3/3 + 1]$, $g_t(x) = -t x$ ($t \in [0, 1]$), $\Omega = \mathbb{R}$, and $\mathcal{E} = [1/5, 1/4]$, lines 730–731 take $\bar y = 1$, $\bar\lambda^L = \bar\lambda^U = 1/2$, $\bar\mu_t = 0$ for $t \in [0, 1)$, and $\bar\mu_1 = 1$, and state that $(\bar y, \bar\lambda^L, \bar\lambda^U, \bar\mu) \in \mathcal{F}_{MW}$. However, at $\bar y = 1$ one has $\bar\mu_1 g_1(1) = 1 \cdot (-1) = -1 < 0$, which does not satisfy the Mond–Weir inequality $\mu_t g_t(y) \ge 0$ in the definition of $\mathcal{F}_{MW}$ (lines 630–633). Moreover, for every $\mu \in \mathbb{R}_+^{|[0, 1]|}$ satisfying $\mu_t g_t(1) = -t \mu_t \ge 0$, one must have $\mu_t = 0$ for all $t \in (0, 1]$ while $\partial g_0(1) = \{0\}$, so $\sum_{t \in T} \mu_t \partial g_t(1) = \{0\}$ cannot cancel $\lambda^L \partial f^L(1) + \lambda^U \partial f^U(1) = \{1\}$ within the tolerance ball $(\lambda^L / 4 + \lambda^U / 5)[-1, 1] \subseteq [-1/4, 1/4]$; thus no tuple $(1, \lambda^L, \lambda^U, \mu)$ belongs to $\mathcal{F}_{MW}$.
- **Lean 4 disproof** (`Papers/arxiv_2201_09000/Duality.lean`):
  - `Papers.arxiv_2201_09000.ex3_not_mem_mondWeirFeasibleSet`: proves `(μBar 1 : ℝ) * ex2Constr 1 1 = -1` and `∀ lamL lamU μ, (1, lamL, lamU, μ) ∉ mondWeirFeasibleSet ex3Obj ex2Constr Set.univ ex3Eps` (while `Papers.arxiv_2201_09000.ex3_zero_strictLt_at_one` confirms the interval arithmetic `[0, 1] <^s_{LU} [1/12, 17/15]`).
- **Repaired sharpness example** (`Papers/arxiv_2201_09000/Duality.lean`):
  - `Papers.arxiv_2201_09000.ex3_repaired_weak_duality_counterexample` (`ex3RepairedObj`): translating the cubic objective to $f(x) = [(x - 1)^3/3,\, (x - 1)^3/3 + 1]$ on the same semi-infinite feasible set $g_t(x) = -t x$ ($t \in [0, 1]$), $\Omega = \mathbb{R}$, and $\mathcal{E} = [1/5, 1/4]$ gives $(1, 1/2, 1/2, 0) \in \mathcal{F}_{MW}$, $0 \in \mathcal{F}$, failure of $\mathcal{E}$-pseudo-quasi generalized convexity at $\bar y = 1$, and $f(0) = [-1/3, 2/3] \prec^s_{LU} [-1/4, 4/5] = \mathcal{L}(1, 1/2, 1/2, 0) - \mathcal{E}|0 - 1|$, establishing that weak duality (Theorem 4.1) cannot omit $\mathcal{E}$-pseudo-quasi generalized convexity.

---

### 5. Point of Generalized Convexity in Approximate Strong Duality (Theorem 4.3, lines 765–780)

- **Compiled source location (`arXiv:2201.09000v1`)**: Section 4, Theorem 4.3 ($\mathcal{E}$-strong duality, `GAPA-2021-0594_R1.tex`, lines 765–780).
- **Note**: Theorem 4.3(i) and (ii) assume that $(f, g_T)$ is (strictly) $\mathcal{E}$-pseudo-quasi generalized convex on $\Omega$ **at $\bar x$**, and the proof (lines 773–780) invokes weak duality (Theorem 4.1) to conclude $\mathcal{L}(\bar x, \bar\lambda^L, \bar\lambda^U, \bar\mu) \nprec^s_{LU} \mathcal{L}(y, \lambda^L, \lambda^U, \mu) - \mathcal{E}\|\bar x - y\|$ for every $(y, \lambda^L, \lambda^U, \mu) \in \mathcal{F}_{MW}$. However, Theorem 4.1 requires (strict) $\mathcal{E}$-pseudo-quasi generalized convexity **at the dual point $y$**, where the dual KKT stationarity inclusion is centered, rather than at the primal point $\bar x$. Taking $m = 1$, $\Omega = \mathbb{R}$, $g_t(x) = -t x$ ($t \in [0, 1]$), $\mathcal{E} = [1/12, 1/6]$, and the smooth polynomial objective
  $$\varphi(x) = \frac{x^4}{4} - \frac{4x^3}{3} + 2x^2 = x^2\left(\frac{(x - 8/3)^2}{4} + \frac{2}{9}\right), \qquad f(x) = [\varphi(x),\, \varphi(x) + 1],$$
  one has $\varphi(0) = 0$ and $\varphi(x) > 0$ for all $x \neq 0$, so at $\bar x = 0 \in \mathcal{F} = [0, \infty)$: `(LCQ)` holds, $0 \in \mathcal{E}\text{-}\mathcal{S}_1^q \subseteq \mathcal{E}\text{-}\mathcal{S}_2^{qw}$, and $(f, g_T)$ is both strictly and non-strictly $\mathcal{E}$-pseudo-quasi generalized convex on $\Omega = \mathbb{R}$ at $\bar x = 0$ (with $\nu = 0$). Nevertheless, $\varphi'(2) = 2(2 - 2)^2 = 0$, so $(2, 1/2, 1/2, 0) \in \mathcal{F}_{MW}$ and $\mathcal{L}(0, \bar\lambda^L, \bar\lambda^U, \bar\mu) = [0, 1] \prec^s_{LU} [4/3, 7/3] - 2[1/12, 1/6] = [1, 13/6]$, giving a counterexample to both dual optimality conclusions (i) and (ii) at $\bar x = 0$.
- **Lean 4 counterexample & unconditional first part** (`Papers/arxiv_2201_09000/Duality.lean`):
  - `Papers.arxiv_2201_09000.exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto`: proves unconditionally (without any generalized convexity assumption) the first assertion of Theorem 4.3, namely existence of $(\bar\lambda^L, \bar\lambda^U, \bar\mu)$ with $\bar\mu \in A(\bar x)$, $(\bar x, \bar\lambda^L, \bar\lambda^U, \bar\mu) \in \mathcal{F}_{MW}$, and $f(\bar x) = \mathcal{L}(\bar x, \bar\lambda^L, \bar\lambda^U, \bar\mu)$.
  - `Papers.arxiv_2201_09000.strong_duality_counterexample_at_xBar_only` (`strongDualityCounterObj`): proves that all standing and local hypotheses of Theorem 4.3(i)–(ii) at $\bar x = 0$ hold simultaneously while `(0, lamL, lamU, μ)` is neither `IsDualType2QuasiWeakPareto` nor `IsDualType1QuasiPareto` for any multipliers.
- **Amended theorems** (`Papers/arxiv_2201_09000/Duality.lean`):
  - `Papers.arxiv_2201_09000.exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto` and `Papers.arxiv_2201_09000.exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto` (along with the $\Omega$-wide corollaries `exists_isDualType2QuasiWeakPareto_of_genConvex_on` and `exists_isDualType1QuasiPareto_of_strictGenConvex_on`): requiring (strict) $\mathcal{E}$-pseudo-quasi generalized convexity at every dual-feasible point $p \in \mathcal{F}_{MW}$ (or at every $y \in \Omega$) establishes both strong-duality conclusions cleanly.

## Source & Attribution

- **Title**: On approximate quasi Pareto solutions in nonsmooth semi-infinite interval-valued vector optimization problems
- **Authors**: Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen (Department of Mathematics, Hanoi Pedagogical University 2, Xuan Hoa, Phuc Yen, Vinh Phuc, Vietnam)
- **Copyright**: Copyright © 2022 Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen (retained under the source license)
- **Source**: https://arxiv.org/abs/2201.09000 (`arXiv:2201.09000v1`, submitted 22 January 2022; published in *Applicable Analysis*, 2022, DOI: https://doi.org/10.1080/00036811.2022.2027385)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: https://creativecommons.org/licenses/by/4.0/ ; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in `Papers/arxiv_2201_09000/` and `README.md` constitute an AI-generated formalization adapted from `arXiv:2201.09000v1`, translating its definitions, propositions, theorems, remarks, and examples into Lean 4 and documenting statement discrepancies together with formal counterexamples and repaired theorems. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, remarks, and worked examples across Sections 1–4 of the compiled TeX source `GAPA-2021-0594_R1.tex` (excluding the commented-out example stub on lines 254–259; Section 5 is narrative conclusion prose) are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero `sorry`** and **zero custom axioms**.

- **Generalized Hilbert-space and semi-infinite carriers**: The Euclidean carrier $\mathbb{R}^n$ is generalized to any finite-dimensional real inner product space `H` (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]`), the objective index set $I = \{1, \dots, m\}$ to a finite type `ι` (`[Fintype ι]`), the semi-infinite constraint index set $T$ to an arbitrary type `T`, closed bounded intervals $\mathcal{K}_c$ to `NonemptyInterval ℝ`, and finitely supported nonnegative multipliers $\mathbb{R}^{|T|}_+$ to `T →₀ ℝ≥0`.
- **First-principles Mordukhovich limiting calculus**: Finite-dimensional coincidence of analytic $\varepsilon$-limiting and Fréchet-limiting normal cones and subdifferentials, the extended-real finite sum rule with one locally lower semicontinuous summand, the finite pointwise maximum rule, nonnegative scaling, the Euclidean norm subdifferential formula $\partial(\|\cdot - \bar x\|)(\bar x) = \overline{B}(0, 1)$, and constrained Fermat optimality are proved unconditionally in `PaperLib/Optimization/VariationalAnalysis/{LimitingCoincidence,LimitingSumRule,LimitingCalculus}.lean`.
- **Statement discrepancies & repairs**: Five statement discrepancies in `arXiv:2201.09000v1` (Example 3.10, Remark 3.12(ii), Example 3.13, Example 4.2, and Theorem 4.3) are documented in `## Formalization Notes` with formal counterexamples satisfying all standing assumptions alongside sharp amended theorems.
- **Joint optimality and duality witness**: `Papers.arxiv_2201_09000.benchmark_joint_optimality_and_duality` (`Duality.lean`) verifies simultaneous satisfiability of all primal optimality, `(LCQ)`, KKT, and Mond–Weir strong-duality hypotheses on `EuclideanSpace ℝ (Fin 2)` with two nonsmooth strictly convex non-degenerate interval objectives and an uncountable semi-infinite constraint family indexed by `Set.Icc (0 : ℝ) 1` over a proper closed halfspace.

## Section-to-Module Mapping

| Source section (`GAPA-2021-0594_R1.tex`) | Mathematical content | Lean 4 module(s) | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (lines 58–81) | Problem `(SIVP)`, interval objectives, feasible set $\mathcal{F}$ | `Papers/arxiv_2201_09000/IntervalOrder.lean` | `mkIntervalFun`, `feasibleSet`, `isClosed_feasibleSet` |
| Section 2 (lines 84–142) | Definitions 2.1–2.2 ($\varepsilon$-normals, Mordukhovich normal cone & subdifferential), Propositions 2.3, 2.4, 2.5 | `PaperLib/Optimization/VariationalAnalysis/{LimitingSubdiff,LimitingCoincidence,LimitingSumRule,LimitingCalculus}.lean` | `mem_innerLimitingNormalCone_iff_exists_eps_pos`, `mordukhovichSubdiff_eq_limitingSubdiff_of_isLocallyLowerSemicontinuousAt`, `innerLimitingSubdiff_sum_ereal_subset`, `isLocallyLipschitzAt_sup'`, `innerLimitingSubdiff_sup'_subset`, `zero_mem_limitingSubdiff_of_isLocalMin` |
| Section 2 (lines 144–194) | Interval operations $A \pm B$, $k A$, Definition 2.6 ($\le_{LU}$, $<_{LU}$, $<^s_{LU}$) | `Papers/arxiv_2201_09000/IntervalOrder.lean` | `intervalSMul`, `IntervalLE`, `IntervalLt`, `intervalLt_iff_cases`, `IntervalStrictLt` |
| Section 3 (lines 200–269, 389–459) | Active multipliers $A(\bar x)$, Definition 3.1, Remark 3.2, Definition 3.3 (`(LCQ)`), Definitions 3.6 & 3.8, Remarks 3.7 & 3.9 | `Papers/arxiv_2201_09000/IntervalOrder.lean` | `activeMultipliers`, `IsType1QuasiPareto`, `IsType2QuasiPareto`, `IsType1QuasiWeakPareto`, `IsType2QuasiWeakPareto`, `IsLimitingCQAt`, `IsKKTMultiplierAt`, `IsGeneralizedConvexAt`, `IsStrictlyGeneralizedConvexAt`, `IsEpsPseudoQuasiGenConvexAt`, `IsStrictlyEpsPseudoQuasiGenConvexAt`, `IsStrongEpsPseudoQuasiGenConvexAt`, `isGeneralizedConvexAt_of_convex`, `isStrictlyGeneralizedConvexAt_of_strictConvex` |
| Section 3 (lines 271–387, 461–594) | Theorem 3.4, Example 3.5, Example 3.10, Theorem 3.11, Remark 3.12, Example 3.13 | `Papers/arxiv_2201_09000/Optimality.lean` | `exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto`, `ex1_zero_isType1QuasiPareto`, `ex1_exact_pareto_empty`, `ex2_isStrictlyEpsPseudoQuasiGenConvexAt`, `ex2_not_isGeneralizedConvexAt`, `ex2_subdiff_snd_eq_Icc`, `isType2QuasiWeakPareto_of_isKKTMultiplierAt`, `isType1QuasiPareto_of_isKKTMultiplierAt`, `not_isType1QuasiPareto_of_pos_kkt_and_epsPseudoQuasi`, `isType1QuasiPareto_of_pos_kkt_and_strongEpsPseudoQuasi`, `ex313_not_isStrictlyEpsPseudoQuasiGenConvexAt_univ`, `ex313_repaired_Ici`, `ex313_repaired_eps` |
| Section 4 (lines 599–800) | Vector LU orders, Mond–Weir dual `(SIVD_MW)`, Theorem 4.1, Example 4.2, Theorem 4.3 (strong duality), Theorem 4.4 (converse-like duality), 2D semi-infinite benchmark | `Papers/arxiv_2201_09000/Duality.lean` | `mondWeirDualObj`, `mondWeirFeasibleSet`, `IsDualType1QuasiPareto`, `IsDualType2QuasiWeakPareto`, `not_vectorIntervalStrict_of_mem_mondWeirFeasibleSet`, `not_vectorIntervalPreceq_of_mem_mondWeirFeasibleSet`, `ex3_not_mem_mondWeirFeasibleSet`, `ex3_repaired_weak_duality_counterexample`, `exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto`, `strong_duality_counterexample_at_xBar_only`, `exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto`, `exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto`, `isType2QuasiWeakPareto_of_mem_mondWeirFeasibleSet`, `isType1QuasiPareto_of_mem_mondWeirFeasibleSet`, `benchmark_joint_optimality_and_duality` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2201_09000.IntervalOrder Papers.arxiv_2201_09000.Optimality Papers.arxiv_2201_09000.Duality
lake exe axioms --root Papers
```
