# Formal Differential Variables and an Abstract Chain Rule (`arXiv:2211.04578v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Allen Alexander, *"Formal differential variables and an abstract chain rule"* (`ACMS Conference Proceedings 2022`, `2022-11-08`, `arXiv:2211.04578v1`, compiled TeX `faa.tex` before `\end{document}` at line 1129).

## Formalization Notes

The notes below record the five compiled-source statement or proof-step discrepancies identified while formalizing Samuel Allen Alexander, *"Formal differential variables and an abstract chain rule"* (`arXiv:2211.04578v1`, compiled source `faa.tex` before `\end{document}` at line 1129). Each item has a compiling Lean 4 counterexample on the paper's syntactic term model in [`Errata.lean`](Papers/arxiv_2211_04578/Errata.lean) and a proved amended theorem in the corresponding module.

---

### 1. Unique readability quantified over all variables (`Definition 5.1`, `faa.tex:369-372`)

- **Compiled source statement**: Definition 5.1 requires: *"For all $n,m \in \mathbb{N}$, for all variables $v$ and $w$, if $d^n v$ is the same variable as $d^m w$, then $n=m$ and $v=w$"*, while explicitly allowing $n = 0$ or $m = 0$ (`faa.tex:381-383`).
- **Note**: Because $v$ and $w$ range over *all* variables in $\mathscr{V}$ (including differential variables) rather than only precalculus variables, setting $n = 0$, $m = 1$, $v = dx_0$, and $w = x_0$ gives $d^0 v = dx_0 = d^1 w$ with $0 \ne 1$ and $v \ne w$. More generally, no nonempty set closed under a differential map $d$ can satisfy the condition over all elements.
- **Counterexamples**: [`Papers.arxiv_2211_04578.var_unique_readability_counterexample`](Papers/arxiv_2211_04578/Errata.lean) and [`Papers.arxiv_2211_04578.no_model_unique_readability_all_vars`](Papers/arxiv_2211_04578/Errata.lean).
- **Amended formalization**: [`Papers.arxiv_2211_04578.Var.unique_readability_precalc`](Papers/arxiv_2211_04578/Syntax.lean) restricts $v$ and $w$ to precalculus variables (`Var.isPrecalc`), supplemented by [`Var.diff_injective`](Papers/arxiv_2211_04578/Syntax.lean) and [`Var.diff_ne_precalc`](Papers/arxiv_2211_04578/Syntax.lean).

---

### 2. Missing Fréchet differentiability in the multivariable chain rule (`Lemma 5.19`, `faa.tex:778-794`)

- **Compiled source statement**: Lemma 5.19 assumes only that $\overline{f}(\vec{T})$ and $T_1, \dots, T_n$ are everywhere totally differentiable (with $\mathrm{FV}(T_i) \subseteq \{v_1, \dots, v_m\}$), and concludes $\frac{\partial(\overline{f}(\vec{T}))}{\partial v_i} \equiv \sum_{j=1}^n \overline{f_j}(\vec{T})\frac{\partial T_j}{\partial v_i}$ where $f_j = D_j f$.
- **Note**: In multivariable calculus, existence of all coordinate partial derivatives $D_j f$ together with differentiability along the parameterized curve $z \mapsto (T_1^{s(v_i|z)}, \dots, T_n^{s(v_i|z)})$ does not imply the multivariable chain rule unless $f : \mathbb{R}^n \to \mathbb{R}$ is Fréchet differentiable (for example, $C^1$) at the evaluation points $(T_1^s, \dots, T_n^s)$. Taking $f(y_0, y_1) = \frac{2 y_0^2 y_1}{y_0^2 + y_1^2}$ (with $f(0, 0) = 0$) and $\vec{T} = (x_0, x_0)$, all partial derivatives of $f$ exist everywhere on $\mathbb{R}^2$ and $\overline{f}(x_0, x_0) \equiv x_0$ is everywhere totally differentiable, yet at $s \equiv 0$ the left-hand side evaluates to $1$ while the right-hand side evaluates to $0$.
- **Counterexample**: [`Papers.arxiv_2211_04578.Term.technicallemma_counterexample`](Papers/arxiv_2211_04578/Errata.lean) (using `Term.counterexampleFn`).
- **Amended formalization**: [`Papers.arxiv_2211_04578.Term.partialDeriv_app_equiv_wrt`](Papers/arxiv_2211_04578/TotalDiff.lean) and [`Papers.arxiv_2211_04578.Term.partialDeriv_app_equiv`](Papers/arxiv_2211_04578/TotalDiff.lean), adding the Fréchet differentiability hypothesis `∀ s : Assignment, DifferentiableAt ℝ f (fun j ↦ (Ts j).eval s)`.

---

### 3. Literal strong differentiability vs. Fréchet differentiability (`Definition 6.4`, `Theorem 6.5`, `Corollary 6.6`, `Corollary 6.8`, `Corollary 6.9`, `faa.tex:943-974, 1050-1057, 1089-1115`)

- **Compiled source statement**: Definition 6.4 defines a term $T$ to be *strongly differentiable* if every subterm of $T$ is everywhere totally differentiable (`Term.StronglyDiffLiteral`), and Theorem 6.5 along with Corollaries 6.6, 6.8, and 6.9 deduce the abstract chain rule and its iterated and substitution forms under this hypothesis.
- **Note**: Everywhere total differentiability checks only single-variable coordinate slices $x \mapsto U^{s(w|x)}$, which for $T = \overline{f}(x_0, x_1)$ tests only the coordinate partial derivatives of $f$ rather than Fréchet differentiability. Taking $f(y_0, y_1) = \frac{2 y_0^2 y_1}{y_0^2 + y_1^2}$ (with $f(0, 0) = 0$), $T = \overline{f}(x_0, x_1)$, $v = x_1$, and $U = x_0$, every subterm of $T$ ($T, x_0, x_1$) and every $\mathbf{d}^k x_0$ is everywhere totally differentiable, yet $\mathbf{d}(T[x_1|x_0]) \equiv dx_0$ evaluates to $1$ while $(\mathbf{d}T)[x_1|x_0]$ evaluates to $0$ at an assignment with $s(dx_0) = 1$ and $s(x_0) = s(x_1) = s(dx_1) = 0$. Consequently, Theorem 6.5, Corollary 6.6, Corollary 6.8, and Corollary 6.9 ($k = 1$) all fail under literal Definition 6.4.
- **Counterexamples**: [`Papers.arxiv_2211_04578.Term.coolcorollary_counterexample`](Papers/arxiv_2211_04578/Errata.lean) and [`Papers.arxiv_2211_04578.Term.mainthm_counterexample`](Papers/arxiv_2211_04578/Errata.lean).
- **Amended formalization**: [`Papers.arxiv_2211_04578.Term.StronglyDiff`](Papers/arxiv_2211_04578/Substitution.lean) requires Fréchet differentiability of $f$ at evaluation tuples $(U_1^s, \dots, U_n^s)$ for every subterm $\overline{f}(U_1, \dots, U_n)$ (which implies `StronglyDiffLiteral` via [`StronglyDiff.stronglyDiffLiteral`](Papers/arxiv_2211_04578/Substitution.lean) and holds for all smooth terms via [`IsSmoothTerm.stronglyDiff`](Papers/arxiv_2211_04578/ChainRule.lean)), yielding [`general_abstract_chain_rule`](Papers/arxiv_2211_04578/ChainRule.lean), [`iterated_general_abstract_chain_rule`](Papers/arxiv_2211_04578/ChainRule.lean), [`abstract_chain_rule`](Papers/arxiv_2211_04578/ChainRule.lean), and [`iterated_abstract_chain_rule`](Papers/arxiv_2211_04578/ChainRule.lean).

---

### 4. Free-variable inclusion in the proof of Theorem 6.5 (`faa.tex:988, 1024-1028`)

- **Compiled source proof step**: In the inductive step of Theorem 6.5 for $T = \overline{f}(\vec{T})$, the proof sets $\{v_1, \dots, v_\ell\} = \mathrm{FV}(\phi(T_1)) \cup \cdots \cup \mathrm{FV}(\phi(T_m))$ (`faa.tex:988`) and then applies Lemma 5.17 to write $\mathbf{d}T_j \equiv \sum_{i=1}^\ell (T_j)_{v_i}\,dv_i$ (`faa.tex:1024-1028`).
- **Note**: Applying Lemma 5.17 to $T_j$ over $\{v_1, \dots, v_\ell\}$ requires $\mathrm{FV}(T_j) \subseteq \bigcup_{k=1}^m \mathrm{FV}(\phi(T_k))$, which need not hold when $\phi_0$ eliminates free variables (for example, $T_1 = x_0$ and $\phi_0(v) = \overline{0}$ gives $\mathrm{FV}(\phi(T_1)) = \emptyset$ whereas $\mathbf{d}T_1 \equiv dx_0 \not\equiv \overline{0}$).
- **Counterexample**: [`Papers.arxiv_2211_04578.Term.mainthm_proof_fv_counterexample`](Papers/arxiv_2211_04578/Errata.lean).
- **Amended formalization**: [`Papers.arxiv_2211_04578.Term.general_abstract_chain_rule`](Papers/arxiv_2211_04578/ChainRule.lean) separates the two finite variable lists, expanding the left-hand side over $\mathrm{OFV}(\overline{f}(\overrightarrow{\phi(T)}))$ and the right-hand side (before applying $\phi$) over $\mathrm{OFV}(\overline{f}(\vec{T}))$.

---

### 5. Remainder term exponent in Section 3 (`faa.tex:293`)

- **Compiled source statement**: In deriving Faà di Bruno's formula from $\sum_{\pi \in \Pi_n} f^{(|\pi|)}(g(x)) \prod_{B \in \pi} d^{|B|} g(x)$, the text writes *"One can check that $d^{|B|}g(x)=g^{(|B|)}(x)d^{|B|}x+o$ where $o$ is a sum of terms involving higher-order differentials (which can be ignored because they contribute nothing to the $(dx)^n$-coefficient we seek)."*
- **Note**: For $|B| \ge 2$, the term arising from the discrete partition $\bot$ of $\{1, \dots, |B|\}$ into $|B|$ singletons is $g^{(|B|)}(x)\,(dx)^{|B|}$ (the $|B|$-th power of $dx$), not $g^{(|B|)}(x)\,d^{|B|}x$. For $g(x) = x^2$ and $|B| = 2$, $\mathbf{d}^2(g(x)) \equiv 2(dx)^2 + 2x\,d^2x$, so $\mathbf{d}^2(g(x)) - g''(x)\,d^2x$ retains a nonzero $(dx)^2$-coefficient $2$ even when $d^j x = 0$ for all $j \ge 2$.
- **Counterexample**: [`Papers.arxiv_2211_04578.Term.faa_remainder_typo_counterexample`](Papers/arxiv_2211_04578/Errata.lean).
- **Amended formalization**: [`Papers.arxiv_2211_04578.Term.iteratedTotalDiff_app1_eq_main_add_remainder`](Papers/arxiv_2211_04578/FaaDiBruno.lean) and [`Papers.arxiv_2211_04578.Term.eval_faaRemainder_eq_zero`](Papers/arxiv_2211_04578/FaaDiBruno.lean) decompose $\mathbf{d}^m(g(x)) \equiv g^{(m)}(x)\,(dx)^m + o$, proving $o$ vanishes whenever $d^j x$ ($j \ge 2$) evaluates to $0$.

## Source & Attribution

- **Title**: *Formal differential variables and an abstract chain rule*
- **Author**: Samuel Allen Alexander (listed as *Samuel Alexander* in the preprint header)
- **Copyright**: Copyright © 2022 Samuel Allen Alexander (retained under the Creative Commons Attribution 4.0 International license; no separate copyright line appears in `faa.tex`).
- **Source**: [https://arxiv.org/abs/2211.04578v1](https://arxiv.org/abs/2211.04578v1) (`arXiv:2211.04578v1`; published in *ACMS Conference Proceedings 2022*, 2022-11-08).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work is offered as-is and provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2211_04578.lean` and `Papers/arxiv_2211_04578/*.lean`), together with `README.md`, are an AI-generated mathematical formalization adapted from the source preprint. Statements and proofs have been translated and formalized in Lean 4, with targeted hypothesis refinements, generalizations, and canonical ordering completions documented below and in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Compiled-TeX scope**: All formalizable definitions, lemmas, theorems, corollaries, and worked examples appearing in `faa.tex` before `\end{document}` (Sections 1–6) are formalized.
- **Refinements and generalizations**:
  - Five compiled-source statement or proof-step discrepancies are shown not to hold as stated via counterexample in [Errata.lean](Papers/arxiv_2211_04578/Errata.lean) and proved in sharp amended form (see `## Formalization Notes`):
    1. Unique readability (Definition 5.1) restricted to precalculus variables (`Var.unique_readability_precalc`);
    2. Fréchet differentiability of $f$ at evaluation tuples $(T_1^s, \dots, T_n^s)$ added to Lemma 5.19 (`Term.partialDeriv_app_equiv`);
    3. Fréchet differentiability of subterm operators (`Term.StronglyDiff`, implied by `Term.IsSmoothTerm`) replacing literal slicewise `Term.StronglyDiffLiteral` in Theorem 6.5, Corollary 6.6, Corollary 6.8, and Corollary 6.9;
    4. Independent free-variable superset expansion in the RHS calculation of Theorem 6.5 (`Term.general_abstract_chain_rule`);
    5. Remainder term decomposition $\mathbf{d}^{|B|} g(x) \equiv g^{(|B|)}(x)\,(dx)^{|B|} + o$ in Section 3 (`Term.iteratedTotalDiff_app1_eq_main_add_remainder`).
  - The `OFV` lexicographic ordering (Definition 5.8, written with $0 < n < m$ and $0 < i < j$ in the preprint) is canonically completed to $0 \le n < m$ and $0 \le i < j$ (`Var.instLinearOrderVar`), matching the preprint's own `OFV` example (`Term.ofv_paper_example`).
  - Lemma 5.17 (`Term.totalDiff_equiv_sum_of_fv_subset`, using Lean's totalized slice derivative), Lemma 5.19 (`Term.partialDeriv_app_equiv`, also generalized to arbitrary variable $w$ in `Term.partialDeriv_app_equiv_wrt`), and the iterated chain rules (`Term.iterated_general_abstract_chain_rule`, `Term.iterated_abstract_chain_rule`) are proved in strictly generalized form (including $k = 0$ and without unused side hypotheses).
  - Section 4's finite-calculus discussion is formalized both at the function level (`finiteDiff_eq_shift`, `finiteDiff_comp`) and via a syntactic term shift/substitution model (`Term.finiteDiffTerm`, `Term.finiteDiffSubstMap`, `Term.finiteDiffTerm_subst` when $dv \notin \mathrm{FV}(T)$, and `Term.finiteDiff_const_one_vs_diffVar_example`).

## Module Map

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2211_04578/Defs.lean) | Section 5 (`faa.tex:354-558`) | `Var`, `Var.dPow`, `Var.instLinearOrderVar`, `Term`, `Assignment`, `Term.eval`, `Term.fv`, `Term.subterms`, `Term.SemanticEquiv`, `Term.ofv` |
| [Syntax.lean](Papers/arxiv_2211_04578/Syntax.lean) | Section 5 (`faa.tex:354-566`) | `Var.unique_readability_precalc`, `Assignment.update_self`, `Term.eval_update_of_not_mem_fv`, `SemanticEquiv` congruence/algebra laws, `Term.ofv_paper_example` |
| [Derivatives.lean](Papers/arxiv_2211_04578/Derivatives.lean) | Subsection 5.1 (`faa.tex:568-719`) | `EverywhereDiffWrt`, `wellDefinedness_ofv`, `partialDeriv`, `eval_partialDeriv`, `tendsto_partialDeriv`, `example_partialDeriv_*`, `partialDeriv_add`, `partialDeriv_mul` |
| [TotalDiff.lean](Papers/arxiv_2211_04578/TotalDiff.lean) | Subsection 5.1 (`faa.tex:721-882`) | `EverywhereTotalDiff`, `totalDiff`, `iteratedTotalDiff`, `IteratedTotalDiffDefined`, `totalDiff_equiv_sum_of_fv_subset`, `partialCoord`, `partialDeriv_app_equiv_wrt`, `partialDeriv_app_equiv`, `totalDiff_app1` |
| [Substitution.lean](Papers/arxiv_2211_04578/Substitution.lean) | Section 6 (`faa.tex:884-965`) | `Term.subst`, `substAssignment`, `eval_subst`, `RespectsDiff`, `StronglyDiffLiteral`, `StronglyDiff`, `absSqTerm_witness` |
| [ChainRule.lean](Papers/arxiv_2211_04578/ChainRule.lean) | Section 6 (`faa.tex:966-1120`) | `general_abstract_chain_rule`, `iterated_general_abstract_chain_rule`, `diffSubstMap`, `diffSubst`, `abstract_chain_rule`, `iterated_abstract_chain_rule`, `IsSmoothTerm` |
| [FinpartitionSucc.lean](Papers/arxiv_2211_04578/FinpartitionSucc.lean) | Section 3 (`faa.tex:273-284`) | `eval_totalDiff_prodList_map`, `eval_totalDiff_prodList_finset`, `insertZeroSingleton`, `insertZeroInto`, `finpartitionSuccEquiv` |
| [FaaDiBruno.lean](Papers/arxiv_2211_04578/FaaDiBruno.lean) | Section 3 (`faa.tex:239-297`) | `faaTerm`, `faaSum`, `iteratedTotalDiff_app1_eq_sum_finpartition`, `faaRemainder`, `iteratedTotalDiff_app1_eq_main_add_remainder`, `eval_faaRemainder_eq_zero`, `faaDiBruno_via_abstractChainRule`, `faaDiBruno_finpartition` |
| [Examples.lean](Papers/arxiv_2211_04578/Examples.lean) | Sections 1, 2, 4 (`faa.tex:53-205`, `302-336`) | `example_product_rule`, `example_x_dx`, `example_dd_x_sq`, `example_dd_exp`, `example_dd_f`, `example_dd_exp_sq`, `iteratedDeriv_two_exp_sq`, `finiteDiff`, `finiteDiff_comp`, `finiteDiffTerm_subst` |
| [MultivariableExample.lean](Papers/arxiv_2211_04578/MultivariableExample.lean) | Section 2 (`faa.tex:208-231`) | `example_d3_sin_var`, `example_d3_sin_xy`, `example_d3_sin_xy_coefficients` |
| [Errata.lean](Papers/arxiv_2211_04578/Errata.lean) | Sections 3, 5, 6 | Compiling counterexamples for the five compiled-source statement and proof-step discrepancies |
| [../arxiv_2211_04578.lean](Papers/arxiv_2211_04578/) | Umbrella | Publicly re-exports all eleven submodules |
