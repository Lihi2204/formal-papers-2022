# Formalization of *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications to Interval Optimization* (`arXiv:2210.02852v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan Ansari, *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications to Interval Optimization* (`arXiv:2210.02852v1`), covering interval arithmetic and dominance relations, convexity and linearity of interval-valued functions, generalized Hukuhara Hadamard calculus, characterizations of efficient solutions, Fritz John and Karush-Kuhn-Tucker optimality conditions, and interval-valued support vector machines.

## Formalization Notes

All references below are to `main.tex` of `arXiv:2210.02852v1` (Ram Surat Chauhan, Debdas Ghosh, and Qamrul Hasan Ansari, *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications to Interval Optimization*, dated `2022-10-04`). Each note records a statement or calculation discrepancy in the compiled text, points to a compiling Lean 4 counterexample on canonical carriers (`NonemptyInterval ℝ`, `EuclideanSpace ℝ (Fin n)`, and `Submodule ℝ E`), and cites the corresponding amended theorem.

---

### 1. Comparability with `0` at Zero Values of Linear IVFs (Section 2, Lemma 4(i))

- **Source location**: Section 2.2, Lemma 4(i) (line 395) and Appendix B (lines 1272–1281).
- **Statement note**: Lemma 4(i) states that if $\mathbf{F} : \mathcal{S} \to I(\mathbb{R})$ is a linear IVF on a linear subspace $\mathcal{S}$ and $\mathbf{F}(x) \nprec \mathbf{0}$ for all $x \in \mathcal{S}$, then $\mathbf{0}$ and $\mathbf{F}(x)$ are not comparable ($\mathbf{0} \npreceq \mathbf{F}(x)$ and $\mathbf{F}(x) \npreceq \mathbf{0}$). Even for a non-degenerate linear IVF on $\mathcal{S} = \mathbb{R}^2$ such as $\mathbf{F}(y_1, y_2) = y_1 \odot [-1, 1]$ (which satisfies $\mathbf{F}(y) \nprec \mathbf{0}$ for all $y \in \mathbb{R}^2$), any nonzero vector in the kernel direction such as $x = (0, 1) \neq 0$ (as well as $x = 0$ on any subspace) satisfies $\mathbf{F}(x) = \mathbf{0}$, for which $\mathbf{0} \preceq \mathbf{F}(x)$ holds so $\mathbf{0}$ and $\mathbf{F}(x)$ are comparable under Definition 2(iv). Appendix B proves $\mathbf{F}(x) \nprec \mathbf{0}$ and $\mathbf{0} \nprec \mathbf{F}(x)$, which characterizes $\mathbf{F}(x) = \mathbf{0}$ or incomparability of $\mathbf{0}$ and $\mathbf{F}(x)$, and implies $0 \in \mathbf{F}(x)$ (the property invoked later in line 1070).
- **Counterexample and formalization**:
  - Counterexample: [`erratum_lemma_nb1_comparable_at_zero`](Papers/arxiv_2210_02852/Defs.lean)
  - Amended theorems: [`IsLinearIVFOn.eq_zero_or_incomparable_of_not_compStrictLe_zero`](Papers/arxiv_2210_02852/Defs.lean) and [`IsLinearIVFOn.zero_mem_of_not_compStrictLe_zero`](Papers/arxiv_2210_02852/Defs.lean)

---

### 2. Section 3 Remarks, Path Quantifier Scope, and Linearity of Finite Maxima

1. **Symmetric intervals in the converse remark to Theorem 2 (Remark 3, `main.tex`, lines 534–542)**:
   - **Statement note**: Remark 3 considers $\mathbf{F}(x) = \|x\| \odot \mathbf{C}$ at $\bar{x} = 0$ for arbitrary $\mathbf{C} \in I(\mathbb{R})$ and states that $v \mapsto \|v\| \odot \mathbf{C}$ is not a linear IVF. When $\mathbf{C} = [-c, c]$ is symmetric ($\underline{c} + \overline{c} = 0$, e.g. $\mathbf{C} = [-1, 1] \neq \mathbf{0}$), $\lambda \odot ([-c, c]) = |\lambda| \odot [-c, c]$ for all $\lambda \in \mathbb{R}$, so $v \mapsto \|v\| \odot \mathbf{C} = [-\|v\| c, \|v\| c]$ satisfies both conditions of Definition 6 and $\mathbf{F}$ *is* $gH$-Hadamard differentiable at $0$. Non-linearity holds whenever $n \ge 1$ and $\underline{c} + \overline{c} \neq 0$.
   - **Counterexample and formalization**: [`erratum_remark_conv_the1_symmetric_interval`](Papers/arxiv_2210_02852/HadamardCalculus.lean) and [`not_ghHadamardDifferentiableAt_exampleNormIVF`](Papers/arxiv_2210_02852/HadamardCalculus.lean).

2. **$\ominus_{gH}$ vs. Minkowski $\ominus$ in the second remark after Theorem 3 (Remark 6, `main.tex`, lines 617–621)**:
   - **Statement note**: Line 618 claims that for a convex IVF $\mathbf{F}$, $\mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) \ominus_{gH} \mathbf{F}_{\mathscr{H}}(v)(v - \bar{x}) \preceq \mathbf{0}$ fails, whereas line 620 evaluates the Minkowski difference $\mathbf{F}_{\mathscr{H}}(1)(1) \ominus \mathbf{F}_{\mathscr{H}}(2)(1) = [2, 6] \ominus [4, 12] = [-10, 2] \npreceq \mathbf{0}$. Under the $gH$-difference $\ominus_{gH}$, combining $\mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) \preceq \mathbf{F}(v) \ominus_{gH} \mathbf{F}(\bar{x})$ and $\mathbf{F}_{\mathscr{H}}(v)(\bar{x} - v) \preceq \mathbf{F}(\bar{x}) \ominus_{gH} \mathbf{F}(v)$ actually yields $\mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) \ominus_{gH} \mathbf{F}_{\mathscr{H}}(v)(v - \bar{x}) \preceq \mathbf{0}$ for *every* convex $gH$-Hadamard differentiable IVF (giving $[-6, -2] \preceq \mathbf{0}$ on $[x^2, 3x^2]$ at $\bar{x} = 1, v = 2$).
   - **Counterexample & theorems**: [`erratum_remark_convex_markovSub_monotone`](Papers/arxiv_2210_02852/HadamardCalculus.lean), [`IsConvexIVFOn.markovSub_deriv_compLe_zero`](Papers/arxiv_2210_02852/HadamardCalculus.lean), and [`remark_convex_minkowski_diff_not_compLe`](Papers/arxiv_2210_02852/HadamardCalculus.lean).

3. **Direction quantifier scope in Theorem 4 (`main.tex`, lines 624–633)**:
   - **Statement note**: Theorem 4 places "for a given direction $v \in \mathbb{R}^n$" outside the equivalence between (i) $gH$-Hadamard differentiability of $\mathbf{F}$ at $\bar{x}$ (all directions) and (ii) existence of a linear IVF $\mathbf{L}$ matching $(F \circ f)_{\mathscr{D}}(0)(1) = \mathbf{L}(v)$ along paths with $f_{\mathscr{D}}(0)(1) = v$. For fixed $v = 0$, $\mathbf{F}(x) = [|x_1|, |x_1|]$ satisfies (ii) with $\mathbf{L} \equiv \mathbf{0}$ at $\bar{x} = 0$ without being $gH$-Hadamard differentiable at $0$. Quantifying over all directions $v = f_{\mathscr{D}}(0)(1)$ inside (ii) gives the full equivalence, and for a fixed $v$ characterizes the directional Hadamard limit.
   - **Counterexample and formalization**: [`erratum_thm_th4444ed_fixed_direction`](Papers/arxiv_2210_02852/HadamardChainMax.lean), [`hasGHHadamardLimAt_iff_forall_path`](Papers/arxiv_2210_02852/HadamardChainMax.lean), and [`ghHadamardDifferentiableAt_iff_exists_linear_path`](Papers/arxiv_2210_02852/HadamardChainMax.lean).

4. **Linearity of the pointwise maximum derivative in Theorem 6 (`main.tex`, lines 757–762)**:
   - **Statement note**: For $\mathbf{F}(x) = \max_{i \in I} \mathbf{F}_i(x)$ of a finite comparable family of $gH$-Hadamard differentiable IVFs, the directional Hadamard limit $\lim_{\delta \to 0^+, d \to h} \delta^{-1} \odot (\mathbf{F}(\bar{x} + \delta d) \ominus_{gH} \mathbf{F}(\bar{x}))$ always exists and equals $\max_{i \in \mathcal{A}(\bar{x})} \mathbf{F}_{i\mathscr{H}}(\bar{x})(h)$. However, Definition 10 requires $\mathbf{F}_{\mathscr{H}}(\bar{x})$ to be a linear IVF: for $I = \{0, 1\}$, $\mathbf{F}_0(x) = [x, x]$, and $\mathbf{F}_1(x) = [-x, -x]$ on $\mathbb{R}$, $\mathbf{F}(x) = [|x|, |x|]$ has directional limit $[|h|, |h|]$ at $\bar{x} = 0$, which fails homogeneity for $\lambda = -1$. Full $gH$-Hadamard differentiability holds whenever all active indices share a common derivative (in particular when $|\mathcal{A}(\bar{x})| = 1$).
   - **Counterexample and formalization**: [`erratum_thm_th33dd_not_linearIVF`](Papers/arxiv_2210_02852/HadamardChainMax.lean), [`hasGHHadamardLimAt_finsetIntervalMax`](Papers/arxiv_2210_02852/HadamardChainMax.lean), and [`hasGHHadamardDerivAt_finsetIntervalMax_of_eq`](Papers/arxiv_2210_02852/HadamardChainMax.lean).

---

### 3. Necessary and Converse Optimality Conditions in Section 4

1. **Boundary zero in Theorem 8 (`main.tex`, lines 866–878)**:
   - **Statement note**: Theorem 8 claims that at an efficient point $\bar{x} \in \mathcal{S}$ on a linear subspace $\mathcal{S}$, $\mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) \nprec \mathbf{0}$ for all $v \in \mathcal{S}$. Its proof applies Lemma 4(ii) ($\forall x \in \mathcal{S}, \mathbf{G}(x) \preceq \mathbf{0} \implies \mathbf{G} = \mathbf{0}$) to a single direction $v - \bar{x}$. On $\mathcal{S} = \mathcal{X} = \mathbb{R}$, $\mathbf{F}(x) = [x^2 - x, 2x^2 + 1]$ is convex and globally efficient at $\bar{x} = 0$ (since $2x^2 + 1 > 1$ for all $x \neq 0$) with $gH$-Hadamard derivative $\mathbf{F}_{\mathscr{H}}(0)(v) = v \odot [-1, 0]$, which satisfies $\mathbf{F}_{\mathscr{H}}(0)(1) = [-1, 0] \prec \mathbf{0}$. The valid necessary conditions on any linear subspace are $\mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) \not< \mathbf{0}$ and $0 \in \mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x})$, and $\mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) \nprec \mathbf{0}$ holds whenever $\mathbf{F}_{\mathscr{H}}(\bar{x})$ is degenerate on $\mathcal{S}$.
   - **Counterexample and formalization**: [`erratum_thm_eeth42`](Papers/arxiv_2210_02852/EfficientSolutions.lean), [`eq_zero_and_not_compStrictLe_of_isLocalEfficientOn_subspace_deg`](Papers/arxiv_2210_02852/EfficientSolutions.lean), and [`zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace`](Papers/arxiv_2210_02852/EfficientSolutions.lean).

2. **Endpoint order domain in Remark 8 (`main.tex`, lines 881–884)**:
   - **Statement note**: Remark 8 defines $\mathbf{F}(x) = [x^2 - 4x + 4, x^2 + 5]$ on $\mathcal{S} = [-1, 7]$, but $x^2 - 4x + 4 \le x^2 + 5 \iff x \ge -\tfrac{1}{4}$ (at $x = -1$, $9 > 6$). All claims of Remark 8 hold verbatim on $[-\tfrac{1}{4}, 7]$.
   - **Counterexample and formalization**: [`erratum_remark_in_endpoint_order`](Papers/arxiv_2210_02852/EfficientSolutions.lean) and [`remark_in_convex_subset_not_subspace`](Papers/arxiv_2210_02852/EfficientSolutions.lean).

3. **Convexity of $\mathcal{S}$ in Theorem 9 (`main.tex`, lines 887–901)**:
   - **Statement note**: Theorem 9 states $\neg \exists v \in \mathcal{S}, \mathbf{F}_{\mathscr{H}}(\bar{x})(v - \bar{x}) < \mathbf{0}$ for an arbitrary nonempty subset $\mathcal{S} \subseteq \mathcal{X}$, while line 894 assumes $\bar{x} + \lambda(h - \bar{x}) \in \mathcal{S}$ for small $\lambda > 0$. On the disconnected subset $\mathcal{S} = \{0, 2\} \subseteq \mathbb{R}$ with $\mathbf{F}(x) = [x^2 - x, x^2 - x]$, $\bar{x} = 0$ is efficient on $\mathcal{S}$ yet $\mathbf{F}_{\mathscr{H}}(0)(2 - 0) = [-2, -2] < \mathbf{0}$. The conclusion holds whenever $\mathcal{S}$ is convex.
   - **Counterexample and formalization**: [`erratum_thm_eeth42r_nonconvex_domain`](Papers/arxiv_2210_02852/EfficientSolutions.lean) and [`not_compLt_zero_of_isLocalEfficientOn_convex`](Papers/arxiv_2210_02852/EfficientSolutions.lean).

4. **Converse of Theorem 10 (`main.tex`, lines 903–913)**:
   - **Statement note**: While the forward direction of Theorem 10 ($0 \in \mathbf{F}_{\mathscr{H}}(\bar{x})(v)$ for all $v \in \mathcal{S}$) holds unconditionally on any linear subspace $\mathcal{S}$, the converse for convex $\mathbf{F}$ treats $0 \in \mathbf{F}_{\mathscr{H}}(\bar{x})(w)$ as implying $\mathbf{F}_{\mathscr{H}}(\bar{x})(w) \nprec \mathbf{0}$ (line 911). On $\mathcal{S} = \mathcal{X} = \mathbb{R}$, $\mathbf{F}(x) = [x^2 - x,\, 2\max(-x, 0)^2 + 2\max(x - 1, 0)^2 + 1]$ is convex on $\mathbb{R}$ with $\mathbf{F}_{\mathscr{H}}(0)(v) = v \odot [-1, 0] \ni 0$ for all $v \in \mathbb{R}$, yet $\mathbf{F}(\tfrac{1}{2}) = [-\tfrac{1}{4}, 1] \prec [0, 1] = \mathbf{F}(0)$. Strengthening $0 \in \mathbf{F}_{\mathscr{H}}(\bar{x})(w)$ to $0 \in \mathrm{int}(\mathbf{F}_{\mathscr{H}}(\bar{x})(w)) \lor \mathbf{F}_{\mathscr{H}}(\bar{x})(w) = \mathbf{0}$ (equivalently $\mathbf{F}_{\mathscr{H}}(\bar{x})(w) \nprec \mathbf{0}$) restores sufficiency.
   - **Counterexample and formalization**: [`erratum_thm_eeth42ddd_converse`](Papers/arxiv_2210_02852/EfficientSolutions.lean), [`zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace`](Papers/arxiv_2210_02852/EfficientSolutions.lean), and [`isEfficientOn_subspace_of_convex_zero_interior_or_eq_zero`](Papers/arxiv_2210_02852/EfficientSolutions.lean).

---

### 4. Strict Dominance Cones, Active Sets, and Fritz John / KKT Conditions (Section 5)

1. **$\prec$ vs. $<$ in descent directions and descent cones (Lemma 5 and Lemma 6, lines 920–961)**:
   - **Statement note**: Because $\{A \in I(\mathbb{R}) : A \prec \mathbf{0}\}$ is not open at boundary intervals such as $[-1, 0]$, $\mathbf{F}_{\mathscr{H}}(\bar{x})(v) \prec \mathbf{0}$ does not imply $\mathbf{F}(\bar{x} + \lambda v) \prec \mathbf{F}(\bar{x})$ for small $\lambda > 0$ (e.g. $\mathbf{F}(x) = [x^2 - x, 2x^2 + 1]$ at $\bar{x} = 0, v = 1$). Replacing $\prec \mathbf{0}$ in the descent cone by better strict dominance $< \mathbf{0}$ (Definition 3, which defines an open cone) yields both local strict descent and $\hat{\mathbf{F}}_<(\bar{x}) \cap \hat{\mathcal{S}}(\bar{x}) = \emptyset$.
   - **Counterexample and formalization**: [`erratum_lemma_K1`](Papers/arxiv_2210_02852/DescentCones.lean), [`erratum_lemma_lk4`](Papers/arxiv_2210_02852/DescentCones.lean), [`exists_compLt_of_hasGHDirDerivAt_compLt_zero`](Papers/arxiv_2210_02852/DescentCones.lean), and [`strictDescentCone_inter_feasibleDirCone_eq_empty`](Papers/arxiv_2210_02852/DescentCones.lean).

2. **Upper-active constraints, Fritz John multipliers, and KKT normalization (Lemma 7, Theorem 11, Theorem 12, and Theorem 13, lines 964–1148)**:
   - **Statement note**:
     - Defining the active set as $I(\bar{x}) = \{i : \mathbf{G}_i(\bar{x}) = \mathbf{0}\}$ omits feasible constraints such as $\mathbf{G}_1(x) = [x - 1, x]$ at $\bar{x} = 0$, where $\mathbf{G}_1(0) = [-1, 0] \preceq \mathbf{0}$ has active upper endpoint $0$ while $\mathbf{G}_1(0) \neq \mathbf{0}$. On $\min_{x \in \mathbb{R}} [-x, -x]$ subject to $[x - 1, x] \preceq \mathbf{0}$ at $\bar{x} = 0$, $I(0) = \emptyset$, giving a counterexample to Lemma 7, Theorem 11, and both parts of Theorem 12 (since $u_1 \odot [-1, 0] = \mathbf{0}$ forces $u_1 = 0$). Using the upper-active set $I_0(\bar{x}) = \{i : 0 \in \mathbf{G}_i(\bar{x})\}$ (which coincides with $I(\bar{x})$ whenever inactive constraints satisfy $\mathbf{G}_i(\bar{x}) < \mathbf{0}$) and complementary slackness $0 \in u_i \odot \mathbf{G}_i(\bar{x})$ (as written in line 1147) repairs this.
     - In Theorem 12 (lines 1068–1069), rewriting $\neg \exists d, (A(d) \land B(d))$ as $\forall d, (\neg A(d) \land \neg B(d))$ is invalid; moreover, arbitrary abstract linear IVFs on $\mathbb{R}^2$ can have non-convex upper endpoints (`erratum_thm_theorem16_nonconvex_deriv`). When the derivative upper endpoints are convex (which holds automatically for every coordinate-linear IVF $d \mapsto \sum_j \varphi_j(d) \odot \mathbf{C}_j$), the Convex Gordan alternative yields uniform multipliers $(u_0, u) \neq 0$ across all $d$.
     - In Theorem 13 (lines 1117, 1123, 1143–1144), setting $u_i = u'_i / u_0$ ($u_0 > 0$) normalizes the coefficient of $\mathbf{F}_{\mathscr{H}}(\bar{x})(d)$ to $1$, whereas lines 1117, 1123, and 1144 retain $u_0 \odot \mathbf{F}_{\mathscr{H}}(\bar{x})(d)$ (which fails whenever $u_0 \neq 1$).
   - **Counterexample and formalization**: [`erratum_lemma_prop1`](Papers/arxiv_2210_02852/DescentCones.lean), [`erratum_thm_theorem13`](Papers/arxiv_2210_02852/DescentCones.lean), [`erratum_thm_theorem16`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`erratum_thm_theorem16_nonconvex_deriv`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`erratum_thm_theorem17_u0_typo`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`activeConstraintCone_subset_feasibleDirCone`](Papers/arxiv_2210_02852/DescentCones.lean), [`strictDescentCone_inter_activeConstraintCone_eq_empty`](Papers/arxiv_2210_02852/DescentCones.lean), [`convex_gordan_alternative`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`extended_fritz_john_active`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`extended_fritz_john_full`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`extended_kkt_necessary_of_linearIndependent`](Papers/arxiv_2210_02852/OptimalityConditions.lean), and [`extended_kkt_necessary_of_slater`](Papers/arxiv_2210_02852/OptimalityConditions.lean).

3. **Chord direction in KKT sufficiency (Theorem 14, `main.tex`, lines 1152–1184)**:
   - **Statement note**: Line 1164 tests $\mathbf{F}_{\mathscr{H}}(\bar{x})(v) \oplus \sum_{i=1}^m u_i \odot \mathbf{G}_{i\mathscr{H}}(\bar{x})(v) \nprec \mathbf{0}$ for $v \in \mathcal{S}$, whereas line 1176 of the proof evaluates at $v - \bar{x}$ for $v \in \mathcal{S}$ (and line 1157 writes $\mathbf{G}_i(\bar{x}) \preceq \mathbf{0}$ for $\mathbf{G}_i(x) \preceq \mathbf{0}$). On $\mathcal{S} = [1, 2]$ with $\mathbf{F}(x) = [x, x]$ and $\bar{x} = 2$, testing $v \in [1, 2]$ holds while $\bar{x} = 2$ is not efficient; testing $v - \bar{x}$ for $v \in \mathcal{S}$ (or all $d \in \mathcal{X}$) yields efficiency.
   - **Counterexample and formalization**: [`erratum_thm_kkts_direction_domain`](Papers/arxiv_2210_02852/OptimalityConditions.lean), [`extended_kkt_sufficient`](Papers/arxiv_2210_02852/OptimalityConditions.lean), and [`extended_kkt_sufficient_univ_dir`](Papers/arxiv_2210_02852/OptimalityConditions.lean).

---

### 5. Non-Degenerate Interval Constraints in Support Vector Machines (Section 6)

- **Source location**: Section 6 (*Application to Support Vector Machines*, lines 1191–1223).
- **Statement note**: For $\mathbf{G}_i(w, b) = [1, 1] \ominus_{gH} y_i \odot (w^\top \odot \mathbf{X}_i \oplus b) = [1 - y_i b, 1 - y_i b] \oplus \sum_{j=1}^n w_j \odot ((-y_i) \odot \mathbf{X}_{ij})$:
  1. When $\mathbf{X}_{ij}$ is non-degenerate (e.g. $\mathbf{X}_{11} = [0, 1], y_1 = -1$), the lower endpoint $\underline{g}_1(w, 0) = 1 + \min(w_1, 0)$ is concave rather than convex, and in dimension $n \ge 2$ at $\bar{w} \neq 0$ the off-axis $gH$-directional derivative differs from the coordinate-linear formula in line 1201; furthermore, on non-degenerate interval support vectors with $w^* \neq 0$, an active constraint satisfies $(\mathbf{G}_i(w^*, b^*)).\mathrm{snd} = 0$ ($0 \in u_i \odot \mathbf{G}_i(w^*, b^*)$) rather than $\mathbf{G}_i(w^*, b^*) = \mathbf{0}$ (which would require zero interval width), so exact interval complementarity $u_i \odot \mathbf{G}_i(w^*, b^*) = \mathbf{0}$ is not necessary (`exists_nondegenerate_interval_svm_solution`).
  2. By contrast, the upper endpoint $\overline{g}_i(w, b)$ is *always* convex on $\mathbb{R}^n \times \mathbb{R}$, $\mathbf{G}_i$ is convex and globally $gH$-Hadamard differentiable with the coordinate-linear formula in line 1201 whenever $\mathbf{X}_i$ is degenerate (and $gH$-Hadamard differentiable at $\bar{w} = 0$ for arbitrary interval data), the stationarity equivalence between line 1204 and lines 1209–1210 holds unconditionally for all interval datasets, and the KKT system with exact interval complementarity $u_i \odot \mathbf{G}_i(w, b) = \mathbf{0}$ is unconditionally sufficient for global efficiency of the interval SVM problem (`svm_efficient_of_kkt_equations`), whereas relaxing complementarity to upper-endpoint complementarity $u_i \overline{g}_i(w, b) = 0$ ($0 \in u_i \odot \mathbf{G}_i(w, b)$) is not sufficient in general (`erratum_svm_upper_complementarity_not_sufficient`).
- **Counterexamples & theorems**: [`erratum_svm_constraint_nonconvex_and_offAxis_deriv`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), [`convexOn_snd_svmConstraint`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), [`hasGHHadamardDerivAt_svmConstraint_zero_weight`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), [`hasGHHadamardDerivAt_svmConstraint_of_degenerate`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), [`svm_kkt_stationarity_iff`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), [`svm_efficient_of_kkt_equations`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), [`exists_nondegenerate_interval_svm_solution`](Papers/arxiv_2210_02852/SupportVectorMachines.lean), and [`erratum_svm_upper_complementarity_not_sufficient`](Papers/arxiv_2210_02852/SupportVectorMachines.lean).

## Source & Attribution

- **Title**: *Generalized Hukuhara Hadamard Derivative of Interval-valued Functions and Its Applications to Interval Optimization*
- **Author(s)**: Ram Surat Chauhan, Debdas Ghosh, Qamrul Hasan Ansari
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.02852 (`arXiv:2210.02852v1`, dated `2022-10-04`); arXiv math.OC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 2–6 and Appendices A–B of `main.tex` (`arXiv:2210.02852v1`).
- **Statement discrepancies & repairs**: Statement discrepancies in `arXiv:2210.02852v1` (such as boundary-zero behavior of `compStrictLe` vs. `compLt` in necessary conditions and descent cones, upper-active interval constraints with non-zero width, and non-degenerate interval SVM constraint convexity) are paired with compiling counterexamples and sharp amended theorems, documented in `## Formalization Notes`.
- **Carriers**: Built on Mathlib's `NonemptyInterval ℝ`, real normed spaces, `Submodule ℝ E`, and `EuclideanSpace ℝ (Fin n)` together with `PaperLib.Analysis.IntervalCalculus.Basic`.

## Module Overview

| Paper Section (`arXiv:2210.02852v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella | [`Papers.arxiv_2210_02852`](Papers/arxiv_2210_02852/) | Re-exports all eight modules of the formalization |
| Section 2.1 & Appendix A (*Intervals & Dominance*) | [`Basic.lean`](Papers/arxiv_2210_02852/Basic.lean) | `markovSub_eq_iff_minkowski`, `IntervalsComparable`, `IntervalsIncomparable`, `not_compStrictLe_zero_of_compLe`, `not_compStrictLe_zero_of_add_of_compLe_zero`, `BetterStrictDom`, `betterStrictDom_iff_compLt`, `intervalMax`, `finsetIntervalMax` |
| Section 2.2 & Appendix B (*Convexity, Linearity & Derivatives*) | [`Defs.lean`](Papers/arxiv_2210_02852/Defs.lean) | `IsConvexIVFOn`, `isConvexIVFOn_iff_endpoints`, `IsGHContinuousAt`, `IsLinearIVFOn`, `IsLinearIVF`, `IsLinearIVFOn.eq_zero_or_incomparable_of_not_compStrictLe_zero`, `IsLinearIVFOn.eq_zero_of_compLe_zero`, `IsEfficientOn`, `HasGHFrechetDerivAt`, `HasGHHadamardLimAt`, `HasGHHadamardDerivAt` |
| Section 3 (*gH-Hadamard Derivative & Convexity*) | [`HadamardCalculus.lean`](Papers/arxiv_2210_02852/HadamardCalculus.lean) | `continuous_of_forall_hasGHHadamardLimAt`, `hasGHHadamardDerivAt_exampleNormSqIVF`, `hasGHFrechetDerivAt_iff_hasGHHadamardDerivAt`, `yuCounterexampleIVF`, `GHHadamardDifferentiableAt.isGHContinuousAt`, `remark_r2_gateaux_not_hadamard`, `IsConvexIVFOn.not_compStrictLe_markovSub_of_hasGHHadamardDerivAt` |
| Section 3 (*Paths, Chain Rule & Finite Maxima*) | [`HadamardChainMax.lean`](Papers/arxiv_2210_02852/HadamardChainMax.lean) | `hasGHHadamardLimAt_iff_forall_path`, `ghHadamardDifferentiableAt_iff_exists_linear_path`, `HasGHHadamardLimAt.comp_hasRightDirDerivAt`, `HasGHHadamardDerivAt.comp_hasVectorHadamardDerivAt`, `example_ex31_gateaux_chain_fails`, `hasGHHadamardLimAt_finsetIntervalMax` |
| Section 4 (*Characterization of Efficient Solutions*) | [`EfficientSolutions.lean`](Papers/arxiv_2210_02852/EfficientSolutions.lean) | `isEfficientOn_of_hasGHHadamardDerivAt_not_compStrictLe_zero`, `remark_ne1_efficient_with_strict_dom_deriv`, `erratum_thm_eeth42`, `not_compLt_zero_of_isLocalEfficientOn_convex`, `zero_mem_ghHadamardDeriv_of_isLocalEfficientOn_subspace`, `isEfficientOn_subspace_of_convex_zero_interior_or_eq_zero` |
| Section 5 (*Descent & Active-Constraint Cones*) | [`DescentCones.lean`](Papers/arxiv_2210_02852/DescentCones.lean) | `exists_compLt_of_hasGHDirDerivAt_compLt_zero`, `strictDescentCone_inter_feasibleDirCone_eq_empty`, `activeConstraintCone_subset_feasibleDirCone`, `strictDescentCone_inter_activeConstraintCone_eq_empty` |
| Section 5 (*Fritz John & KKT Conditions*) | [`OptimalityConditions.lean`](Papers/arxiv_2210_02852/OptimalityConditions.lean) | `convex_gordan_alternative`, `extended_fritz_john_active`, `extended_fritz_john_full`, `extended_kkt_necessary_of_linearIndependent`, `extended_kkt_necessary_of_slater`, `extended_kkt_sufficient` |
| Section 6 (*Support Vector Machines*) | [`SupportVectorMachines.lean`](Papers/arxiv_2210_02852/SupportVectorMachines.lean) | `svmObjective`, `svmConstraint`, `convexOn_snd_svmConstraint`, `svm_kkt_stationarity_iff`, `svm_efficient_of_kkt_equations`, `svmBiasSet`, `svmSignClassifier`, `exists_nondegenerate_interval_svm_solution` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2210_02852
lake exe axioms --module Papers.arxiv_2210_02852
```
