# The 2-adic valuation of the general degree 2 polynomial in 2 variables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> **Shubham**, *The $2$-adic valuation of the general degree $2$ polynomial in $2$ variables*,
> `arXiv:2203.02197v1` (2022-03-04; published version: *Notes on Number Theory and Discrete Mathematics* 29 (2023), no. 4, 737–751, DOI `10.7546/nntdm.2023.29.4.737-751`).

## Formalization Notes

This document records compiled-source statement discrepancies encountered while formalizing Shubham, *The $2$-adic valuation of the general degree $2$ polynomial in $2$ variables* (`arXiv:2203.02197v1`, `main.tex`). All four discrepancies are accompanied by compiling Lean 4 counterexamples on genuine polynomial carriers in [`Errata.lean`](Papers/arxiv_2203_02197/Errata.lean) and sharp amended theorems across [`Introduction.lean`](Papers/arxiv_2203_02197/Introduction.lean), [`Examples.lean`](Papers/arxiv_2203_02197/Examples.lean), [`DiagonalQuadratic.lean`](Papers/arxiv_2203_02197/DiagonalQuadratic.lean), and [`GeneralQuadratic.lean`](Papers/arxiv_2203_02197/GeneralQuadratic.lean).

---

### 1. Section 1, Theorem 1.1 (`n^2 + 7`, `main.tex` lines 89–91)

- **Compiled source statement** (`arXiv:2203.02197v1`, lines 89–91):
  States that a non-terminating vertex $v$ at the $k$-th level of the valuation tree of $n^2 + 7$ splits into two vertices at level $k + 1$, with *"Exactly one of them terminates, with valuation $k$. The second one has valuation at least $k + 1$."*
- **Note**:
  1. At $k = 1$, the non-terminating vertex $C_{1, 1}$ splits into $C_{2, 1}$ and $C_{2, 3}$, **neither** of which terminates: for every odd $n = 2t + 1$, $n^2 + 7 = 4t(t+1) + 8 \equiv 0 \pmod{8}$, and specifically $v_2(1^2 + 7) = 3$, $v_2(5^2 + 7) = 5$, $v_2(3^2 + 7) = 4$, and $v_2(7^2 + 7) = 3$.
  2. For every $k \ge 2$, a non-terminating vertex at level $k$ corresponds to a class modulo $2^k$ on which $2^{k+1} \mid n^2 + 7$. Thus its terminating child at level $k + 1$ has exact $2$-adic valuation **$k + 1$** (not $k$), and its non-terminating child has $2$-adic valuation at least **$k + 2$** (not $k + 1$). For example, at $k = 2$, $C_{2, 1}$ splits into $C_{3, 1}$ (terminal with valuation $3$) and $C_{3, 5}$ (non-terminating, divisible by $16$).
- **Lean witness & adjusted formulation**:
  Witnessed by `Papers.arxiv_2203_02197.counterexample_theorem1_1_nSqAddSeven` in [`Errata.lean`](Papers/arxiv_2203_02197/Errata.lean); level $0$–$2$ behavior and the repaired splitting theorem for all $k \ge 2$ are proved in `Papers.arxiv_2203_02197.nSqAddSeven_level_zero_and_one` and `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired` in [`Introduction.lean`](Papers/arxiv_2203_02197/Introduction.lean). (Note: the source paper's own summary of Theorem 2.1 in Byrnes et al. reflects a level/index shift between level $k$ and modulus $2^{k+1}$.)

---

### 2. Section 2, Theorem 2.3 (`xy + x + y + 1`, `main.tex` lines 322–327)

- **Compiled source statement** (`arXiv:2203.02197v1`, lines 322–327):
  1. Asserts in the final sentence (line 326) that *"The root vertex $v_0$ splits into four vertices, each labelled by $*$."*
  2. Asserts in item (1) (line 324) that for $k > 0$ and $(i_0, j_0) = (1, 1)$, *"all four nodes will be labelled by $*$ or $k + 1$."*
  3. Lists $(i_0, j_0) = (0, 0)$ alongside $(0, 1), (1, 0)$ in item (2) at $k > 0$.
- **Note**:
  1. At the root ($k = 0 \to 1$), $(x + 1)(y + 1) = xy + x + y + 1$ is odd at $(x, y) = (0, 0)$, so the child $(0, 0)$ is terminal with label **`0`** (matching Example 2.3's TikZ tree at line 282), leaving **3** nonterminal level-1 vertices and **1** terminal-`0` vertex. Consequently, no vertex with $(i_0, j_0) = (0, 0)$ is nonterminal at any $k \ge 1$.
  2. At level $k + 1$, a terminal vertex corresponds to $2^k \mid f$ and $2^{k+1} \nmid f$, so its valuation label is **`k`** (not `k + 1`), matching Example 2.3's TikZ tree (lines 304–307, where the children of $(1, 1)$ at level $k = 2$ are labelled `2`) and the proof itself (line 344). For instance, at level $k = 2$, $(1, 1)$ is nonterminal with $(1 \% 2, 1 \% 2) = (1, 1)$ and all four level-3 children carry `.terminal 2`.
- **Lean witness & adjusted formulation**:
  Witnessed by `Papers.arxiv_2203_02197.counterexample_theorem2_3_ex23` in [`Errata.lean`](Papers/arxiv_2203_02197/Errata.lean) and proved under the repaired root split and level-$k$ labels in `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired` in [`Examples.lean`](Papers/arxiv_2203_02197/Examples.lean).

---

### 3. Section 4, Theorem 4.1 (`ax^2 + by^2`, `main.tex` lines 378–383)

- **Compiled source statement** (`arXiv:2203.02197v1`, lines 378–383):
  Given $a = 2^n \alpha$, $b = 2^m \beta$ with $\alpha, \beta$ odd, $\gamma = \min(m, n)$, and a level-$k$ vertex $(b_{k-1}, c_{k-1})$ whose first $k - 1$ binary digits vanish, claims unconditionally that:
  - if $(i_{k-1}, j_{k-1}) = (1, 1)$, descendants are nonterminal at levels $k + 1, \dots, 2k + \gamma - 1$ and terminal with label $2k + \gamma - 1$ at level $2k + \gamma$;
  - if $(i_{k-1}, j_{k-1}) = (1, 0)$ or $(0, 1)$, descendants are nonterminal at levels $k + 1, \dots, 2k + \gamma - 2$ and terminal with label $2k + \gamma - 2$ at level $2k + \gamma - 1$.
- **Note**:
  In passing to display (4) (line 397), the source proof omitted the factors $2^{n - \gamma}$ and $2^{m - \gamma}$ and assumed $v_2(\alpha + \beta) = 1$:
  1. When $m \ne n$ in part (2), the valuation of $a b_{k+l-1}^2 + b c_{k+l-1}^2$ is $2k + \gamma - 2$ rather than $\ge 2k + \gamma - 1$. For instance, on $x^2 + 2y^2$ ($n = 0, m = 1, \gamma = 0$) at $k = 2$, the vertex $(2, 2)$ already terminates at level $3 = 2k + \gamma - 1$ with valuation `2`, and level $4 = 2k + \gamma$ has no congruent descendants.
  2. When $m = n$ and $4 \mid \alpha + \beta$ ($v_2(\alpha + \beta) \ge 2$), valuation increases strictly past $2k + \gamma - 1$. For instance, on $x^2 + 3y^2$ ($n = m = 0, \gamma = 0, \alpha + \beta = 4$) at $k = 1$, all four level-$2$ children of $(1, 1)$ remain nonterminal rather than terminating with `1`.
  3. When $n \ge m + 2$ with $(1, 0)$ (or $m \ge n + 2$ with $(0, 1)$) in part (3), the active term carries $2^m$ or $2^n$ above $2^\gamma$. On $x^2 + 4y^2$ ($n = 0, m = 2, \gamma = 0$) at $k = 2$, vertex $(0, 2)$ has level-$3$ (`2k + γ - 1`) children `(0, 2)` and `(4, 2)` labelled nonterminal rather than `2`. Additionally, when $k = 1$ and $\gamma = 0$ (e.g. $x^2 + y^2$), $(1, 0)$ and $(0, 1)$ already terminate at level $1 = 2k + \gamma - 1$ with `.terminal 0`.
- **Lean witness & adjusted formulation**:
  Witnessed on all four genuine diagonal quadratics in `Papers.arxiv_2203_02197.counterexample_theorem4_1_diagQuad` ([`Errata.lean`](Papers/arxiv_2203_02197/Errata.lean)). The sharp amended Theorem 4.1 (making $m = n$, $4 \nmid \alpha + \beta$, and $2 \le k + \gamma$ for descending levels explicit) together with the full classification for arbitrary $(m, n, \alpha, \beta)$ are proved in `Papers.arxiv_2203_02197.theorem4_1_diagQuad_repaired` and `Papers.arxiv_2203_02197.diagQuad_general_classification` ([`DiagonalQuadratic.lean`](Papers/arxiv_2203_02197/DiagonalQuadratic.lean)).

---

### 4. Section 5, Theorem 5.1 & Table 5.1 (`ax^2 + by^2 + cxy + dx + ey + g`, `main.tex` lines 406, 434–435)

- **Compiled source statement** (`arXiv:2203.02197v1`, lines 406, 434–435):
  1. Theorem 5.1 states that for $k > 1$, every nonterminal level-$k$ vertex splits into four children such that *"either all are non-terminating or two of them are non-terminating."*
  2. Rows 10–11 of Table 5.1 (for $(i_k, j_k) = (0, 1)$, $c$ odd, $e$ even, $\alpha \equiv 0 \pmod 2$) list $(i_0, j_0) \in \{(0, 0), (1, 0)\}$ as `*` and $(i_0, j_0) \in \{(1, 1), (0, 1)\}$ as `k`.
- **Note**:
  1. The congruence $\alpha + i_k(c j_0 + d) + j_k(c i_0 + e) \equiv 0 \pmod{2}$ has **0** solutions $(i_k, j_k) \in \{0, 1\}^2$ whenever $c j_0 + d$ and $c i_0 + e$ are both even and $\alpha = f(b_{k-1}, c_{k-1}) / 2^k$ is odd (precisely the odd-$\alpha$ flip of rows 1, 7, 13, 24 of Table 5.1 itself). For example, on $x^2 + y^2$ at level $k = 2$, $(0, 2)$ is nonterminal (`\alpha = 1` odd), and all four level-3 children terminate with valuation `2`; likewise on $x^2 + y^2 + 4$ at level $k = 2$, $(0, 0)$ has $0$ nonterminal level-3 children.
  2. For $(i_k, j_k) = (0, 1)$ with $c$ odd, $e$ even, and $\alpha$ even, the congruence reduces to $c i_0 + e \equiv i_0 \equiv 0 \pmod{2}$, which depends on $i_0$ rather than $j_0$. Thus $(i_0, j_0) \in \{(0, 0), (0, 1)\}$ yields `*` (`.nonterminal`) and $(i_0, j_0) \in \{(1, 0), (1, 1)\}$ yields `k` (`.terminal k`). Rows 10–11 in Table 5.1 swap $(0, 1)$ and $(1, 0)$: on $f(x, y) = xy$ at level $k = 1$, $(1, 0)$ produces child $(1, 2)$ labelled `.terminal 1` (not `*`), whereas $(0, 1)$ produces child $(0, 3)$ labelled `.nonterminal` (not `1`).
- **Lean witness & adjusted formulation**:
  Witnessed by `Papers.arxiv_2203_02197.counterexample_theorem5_1_and_table5_1` ([`Errata.lean`](Papers/arxiv_2203_02197/Errata.lean)); the repaired `{0, 2, 4}` nonterminal-child trichotomy and corrected 25-row Table 5.1 are proved in `Papers.arxiv_2203_02197.theorem5_1_genQuad_repaired`, `Papers.arxiv_2203_02197.table5_1_corrected`, and `Papers.arxiv_2203_02197.table5_1_rows_01` ([`GeneralQuadratic.lean`](Papers/arxiv_2203_02197/GeneralQuadratic.lean)).

## Source & Attribution

- **Title**: *The $2$-adic valuation of the general degree $2$ polynomial in $2$ variables*
- **Author**: Shubham
- **Copyright**: Copyright © 2022 Shubham (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [`https://arxiv.org/abs/2203.02197`](https://arxiv.org/abs/2203.02197) (`arXiv:2203.02197v1`, DOI [`10.7546/nntdm.2023.29.4.737-751`](https://doi.org/10.7546/nntdm.2023.29.4.737-751))
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal text at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and these adapted materials are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2203_02197.lean` and `Papers/arxiv_2203_02197/**/*.lean`) together with `Papers/arxiv_2203_02197/README.md` are an AI-generated formalization adapted from `arXiv:2203.02197v1`. Mathematical definitions, examples, theorems, and proofs were translated and verified in Lean 4, with repaired statements and compiling counterexamples added where the source preprint contained minor statement discrepancies. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Coverage**: All formalizable theorems, propositions, lemmas, definitions, and valuation-tree diagrams in Sections 1–6 of `main.tex` (`arXiv:2203.02197v1`) are formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or external conjecture assumptions required for the main theorems.
- **Unconditional verification & open conjectures**: All closed-form evaluations (`v_p(n!)`, `v_2(\binom{2n}{n})`, and `v_2(S(n, k))` for $1 \le k \le 4$), valuation trees, diagonal and general quadratic classifications, and cubic Hensel arguments are proved unconditionally. The Amdeberhan–Manna–Moll conjecture mentioned in Section 1 (`Nat.AmdeberhanMannaMollStirlingConjecture` in `PaperLib.NumberTheory.Padics.StirlingValuation`) is formalized as a `Prop` predicate alongside unconditional verification for $1 \le k \le 4$.
- **Repaired source statements**: Four compiled-source statement discrepancies (Section 1 Theorem 1.1, Section 2 Theorem 2.3, Section 4 Theorem 4.1, and Section 5 Theorem 5.1 / Table 5.1) are documented in [Formalization Notes](#formalization-notes), witnessed by compiling counterexamples in `Papers.arxiv_2203_02197.Errata`, and proved under sharp amended hypotheses.

## Architecture & Module Map

The formalization operates directly on canonical Mathlib/foundation types (`Polynomial ℤ`, `MvPolynomial (Fin 2) ℤ`, `ℤ_[p]`, `ℚ_[p]`, `ℕ`, `ℤ`) and general $p$-adic valuation tree / Stirling / Legendre infrastructure (`PaperLib.NumberTheory.Padics.BivariateValuationTree`, `PaperLib.NumberTheory.Padics.StirlingValuation`, `PaperLib.NumberTheory.Padics.UltrametricRoot`, `PaperLib.NumberTheory.MinkowskiNumber.Basic`).

| Paper Section | Source Coverage | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Legendre's formula, central binomials, explicit $S(n,k)$, $v_2(S(n,k))$ ($1 \le k \le 4$), Amdeberhan–Manna–Moll predicate, univariate trees, Ex. 1.1 ($n^2+5$), Thm. 1.1 ($n^2+7$, repaired), Def. 1.2, Ex. 1.2 | [`Introduction.lean`](Papers/arxiv_2203_02197/Introduction.lean) | `Papers.arxiv_2203_02197.legendre_factorial_valuation_formulas`, `Papers.arxiv_2203_02197.centralBinom_two_valuation_properties`, `Papers.arxiv_2203_02197.stirlingSecond_explicit_formula`, `Papers.arxiv_2203_02197.stirlingSecond_two_valuation_le_four`, `Papers.arxiv_2203_02197.univariateTreeVertices`, `Papers.arxiv_2203_02197.example1_1_nSqAddFive_tree`, `Papers.arxiv_2203_02197.theorem1_1_nSqAddSeven_repaired`, `Papers.arxiv_2203_02197.bivariate_def1_2_structure`, `Papers.arxiv_2203_02197.example1_2_tree`, `Papers.arxiv_2203_02197.example1_2_closed_form` |
| Section 2 | Ex. 2.1 & Thm. 2.1 ($x^2+y^2$), Ex. 2.2 & Thm. 2.2 ($x^2+y^2+xy+x+y$), Ex. 2.3 & Thm. 2.3 ($xy+x+y+1$, repaired) | [`Examples.lean`](Papers/arxiv_2203_02197/Examples.lean) | `Papers.arxiv_2203_02197.example2_1_tikz_tree`, `Papers.arxiv_2203_02197.theorem2_1_sum_sq`, `Papers.arxiv_2203_02197.example2_2_tikz_tree`, `Papers.arxiv_2203_02197.theorem2_2_ex22`, `Papers.arxiv_2203_02197.example2_3_tikz_tree`, `Papers.arxiv_2203_02197.theorem2_3_ex23_repaired` |
| Section 3 | Terminal class Lemmas 3.1–3.3, Thm. 3.1 (infinite branch ↔ $\mathbb{Z}_p^2 \subseteq \mathbb{Q}_p^2$ root), Corollary 1 (uniform bound without $\mathbb{Q}_p^2$ roots), Ex. 2.1–2.3 unboundedness | [`Examples.lean`](Papers/arxiv_2203_02197/Examples.lean) | `Papers.arxiv_2203_02197.lemma3_1_terminal_zero`, `Papers.arxiv_2203_02197.lemma3_2_terminal_one`, `Papers.arxiv_2203_02197.lemma3_3_terminal_n`, `Papers.arxiv_2203_02197.theorem3_1_branch_to_padic_root`, `Papers.arxiv_2203_02197.corollary3_1_bounded_of_no_padic_root`, `Papers.arxiv_2203_02197.examples2_1_to_2_3_roots_and_unbounded` |
| Section 4 | Thm. 4.1 ($ax^2+by^2$ general classification and sharp amended statement) | [`DiagonalQuadratic.lean`](Papers/arxiv_2203_02197/DiagonalQuadratic.lean) | `Papers.arxiv_2203_02197.bivariatePolyDiagQuad`, `Papers.arxiv_2203_02197.diagQuad_general_classification`, `Papers.arxiv_2203_02197.theorem4_1_diagQuad_repaired`, `Papers.arxiv_2203_02197.diagQuad_intended_domain_witnesses` |
| Section 5 | Thm. 5.1 (`0/2/4` child dichotomy for $k \ge 1$), root splits `{0,1,2,3,4}`, corrected 25-row Table 5.1 | [`GeneralQuadratic.lean`](Papers/arxiv_2203_02197/GeneralQuadratic.lean) | `Papers.arxiv_2203_02197.bivariatePolyGenQuad`, `Papers.arxiv_2203_02197.bivariateLabel_genQuad_succ_iff`, `Papers.arxiv_2203_02197.theorem5_1_genQuad_repaired`, `Papers.arxiv_2203_02197.genQuad_root_split_criterion`, `Papers.arxiv_2203_02197.table5_1_corrected`, `Papers.arxiv_2203_02197.table5_1_rows_01` |
| Section 6 | $x^2 y + 5$ TikZ tree, Thm. 6.1 ($2$-and-$2$ split for $k \ge 1$), generalized Hensel roots $(-1,-5)$ and $(1,-5)$, analytic Newton vertical slice lifting | [`CubicExample.lean`](Papers/arxiv_2203_02197/CubicExample.lean) | `Papers.arxiv_2203_02197.bivariatePolyCubic`, `Papers.arxiv_2203_02197.cubic_tikz_tree`, `Papers.arxiv_2203_02197.theorem6_1_xSqYAddFive`, `Papers.arxiv_2203_02197.cubic_hensel_roots_and_branches`, `Papers.arxiv_2203_02197.cubic_newton_hensel_slice`, `Papers.arxiv_2203_02197.cubic_two_nonterminal_children_via_hensel` |
| Formalization Notes | Counterexamples & repairs for Theorems 1.1, 2.3, 4.1, and 5.1 / Table 5.1 | [`Errata.lean`](Papers/arxiv_2203_02197/Errata.lean) | `Papers.arxiv_2203_02197.counterexample_theorem1_1_nSqAddSeven`, `Papers.arxiv_2203_02197.counterexample_theorem2_3_ex23`, `Papers.arxiv_2203_02197.counterexample_theorem4_1_diagQuad`, `Papers.arxiv_2203_02197.counterexample_theorem5_1_and_table5_1` |
| Umbrella | Re-exports all paper modules | [`../arxiv_2203_02197.lean`](Papers/arxiv_2203_02197/) | `Papers.arxiv_2203_02197` |
