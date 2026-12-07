# The Muirhead-Rado Inequality, 2: Symmetric Means and Inequalities (`arXiv:2201.01270v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Melvyn B. Nathanson's paper *The Muirhead-Rado inequality, 2: Symmetric
means and inequalities* (`arXiv:2201.01270v2`, May 5, 2024), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms or external assumptions.

## Formalization Notes

The notes below record minor domain, normalization, and sorting-convention discrepancies identified in
the bundled LaTeX source (`main.tex`, `arXiv:2201.01270v2`, May 5, 2024), covering both the compiled
manuscript (Sections 1–5) and the post-`\end{document}` draft exercises included in `main.tex`, of:

> Melvyn B. Nathanson, *The Muirhead-Rado inequality, 2: Symmetric means and inequalities*,
> `arXiv:2201.01270v2` (https://arxiv.org/abs/2201.01270v2; in: *Combinatorial and Additive Number
> Theory VI*, Springer, New York, 2025, pp. 347–369).

Each statement discrepancy below is accompanied by a verified counterexample in Lean 4 on genuine
carriers satisfying the stated assumptions and by the corresponding amended theorem(s) in
`namespace Papers.arxiv_2201_01270`.

---

### 1. Statement Discrepancies with Lean Counterexamples and Repairs

#### 1.1 Section 4, Majorization, Strict Majorization, Lemma 5, and Theorem 4

- **Source statements**:
  1. In Section 4, after introducing the decreasing rearrangements $\mathbf{a}^\downarrow$ and
     $\mathbf{b}^\downarrow$, the definition of majorization ($\mathbf{b} \prec \mathbf{a}$) writes
     $\sum_{i=1}^k b_i \le \sum_{i=1}^k a_i$ without the $\downarrow$ superscripts (and prints
     $i \in \{1, \ldots, n-1\}$ in place of $k \in \{1, \ldots, n-1\}$), and defines strict
     majorization by $\mathbf{b} \prec \mathbf{a}$ and $\mathbf{b} \neq \mathbf{a}$. Lemma 5 states
     $\mathbf{v} \prec \mathbf{u}$ and $d_H(\mathbf{u}, \mathbf{v}) = 2$ without requiring
     $\mathbf{u}$ and $\mathbf{v}$ to be decreasing (appealing to Lemma 2 in its proof), and
     Theorem 4 (Muirhead's inequality) states strict inequality for distinct unsorted vectors
     $\mathbf{a}, \mathbf{b} \in \mathbb{R}^n_{\ge 0}$ with $\mathbf{b} \prec \mathbf{a}$. (By
     contrast, Theorem 5, the converse of Muirhead's inequality, states weak majorization
     $\mathbf{b} \prec \mathbf{a}$ from $[\mathbf{x}^{\mathbf{b}}]_{S_n} \le
     [\mathbf{x}^{\mathbf{a}}]_{S_n}$.)
  2. In the second proof of Theorem 4, strict positivity of the weighted sum
     $\sum_{\sigma \in S_n} \bigl(\prod_{i=1}^n x_{\sigma(i)}^{b_i}\bigr)
     \bigl(\prod_{i=1}^n x_{\sigma(i)}^{c_i} - 1\bigr)$ is deduced directly from
     $0 < \sum_{\sigma \in S_n} \bigl(\prod_{i=1}^n x_{\sigma(i)}^{c_i} - 1\bigr)$ using only that
     $\mathbf{c} = \mathbf{a} - \mathbf{b}$ is nonzero with $\sum_{i=1}^n c_i = 0$.
- **Observations**:
  1. On unsorted vectors that are nontrivial permutations of one another, such as
     $\mathbf{a} = (2, 1)$ and $\mathbf{b} = (1, 2)$, one has $\mathbf{b} \prec \mathbf{a}$ and
     $\mathbf{b} \neq \mathbf{a}$, yet $[\mathbf{x}^{\mathbf{b}}]_{S_2} =
     [\mathbf{x}^{\mathbf{a}}]_{S_2}$ for every $\mathbf{x} \in \mathbb{R}^2_{>0}$ (counterexample
     to strict inequality in Theorem 4 under bare $\mathbf{b} \neq \mathbf{a}$). Likewise, for
     $\mathbf{a} = (1, 2)$ and $\mathbf{b} = (2, 1)$ in $\mathbb{R}^2_{\ge 0}$, one has
     $[\mathbf{x}^{\mathbf{b}}]_{S_2} \le [\mathbf{x}^{\mathbf{a}}]_{S_2}$ for all
     $\mathbf{x} \in \mathbb{R}^2_{>0}$ while the unsorted prefix inequality $b_1 \le a_1$ fails
     and strict majorization does not hold (`muirhead_converse_perm_counterexample`). Strict
     majorization on unsorted tuples therefore requires $\mathbf{b}^\downarrow \neq
     \mathbf{a}^\downarrow$ (equivalently, $\mathbf{b}$ is not a coordinate permutation of
     $\mathbf{a}$), which reduces to $\mathbf{b} \neq \mathbf{a}$ when $\mathbf{a}$ and $\mathbf{b}$
     are decreasing.
  2. Weighting the terms of a positive sum by distinct positive weights $\prod_i x_{\sigma(i)}^{b_i}$
     need not preserve positivity without majorization: for $\mathbf{a} = (1, 1)$,
     $\mathbf{b} = (2, 0)$, and $\mathbf{x} = (1, 2)$, $\mathbf{c} = (-1, 1)$ satisfies
     $\sum_{i=1}^2 c_i = 0$ and $\sum_{\sigma \in S_2} (\mathbf{x}_{\sigma}^{\mathbf{c}} - 1) =
     1/2 > 0$, while the weighted sum equals $-1 < 0$. (Theorem 4 itself holds via the first proof
     using two-coordinate Robin Hood transfers.)
- **Counterexamples**: `Papers.arxiv_2201_01270.perm_eq_symMeanMonomial_counterexample`,
  `Papers.arxiv_2201_01270.muirhead_converse_perm_counterexample`, and
  `Papers.arxiv_2201_01270.second_proof_weighted_sum_counterexample`
  (`Papers/arxiv_2201_01270/Muirhead.lean`).
- **Amended definitions and theorems**:
  - `Papers.arxiv_2201_01270.StrictlyMajorizedBy`,
    `Papers.arxiv_2201_01270.strictlyMajorizedBy_iff_not_perm`,
    `Papers.arxiv_2201_01270.strictlyMajorizedBy_of_antitone`, and
    `Papers.arxiv_2201_01270.majorizedBy_iff_prefixSum_decSort`.
  - `Papers.arxiv_2201_01270.symMeanMonomial_top_lt_of_swap`,
    `Papers.arxiv_2201_01270.muirhead_le`, `Papers.arxiv_2201_01270.muirhead_lt`,
    `Papers.arxiv_2201_01270.muirhead_lt_iff_isNonconstantVec`,
    `Papers.arxiv_2201_01270.muirhead_converse_majorizedBy`,
    `Papers.arxiv_2201_01270.muirhead_converse_strictlyMajorizedBy`,
    `Papers.arxiv_2201_01270.muirhead_converse_of_antitone`, and
    `Papers.arxiv_2201_01270.symMeanMonomial_le_forall_posOctant_iff`
    (`Papers/arxiv_2201_01270/Muirhead.lean`).

---

#### 1.2 Post-`\end{document}` Draft Exercises: Integer-Exponent Shift Inequality

- **Source statement**: In the draft exercises placed after `\end{document}` in `main.tex`, for
  integers $a_1, a_2$ with $a_1 - a_2 \ge 4$ and real numbers $x_1, x_2$ with $x_1 x_2 \neq 0$ and
  $x_1 \neq \pm x_2$,
  $$x_1^{a_1-2} x_2^{a_2+2} + x_1^{a_2+2} x_2^{a_1-2} < x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1}.$$
- **Observation**: Over signed real numbers $x_1, x_2$, the direction of the inequality depends on
  exponent parity:
  1. When $x_1 x_2 < 0$ and $a_1, a_2$ are odd — for example $a_1 = 3$, $a_2 = -1$, $x_1 = -2$,
     $x_2 = 1$ — the left-hand side equals $-4$ while the right-hand side equals $-17/2$.
  2. Even under $x_1 x_2 > 0$, when $x_1, x_2 < 0$ and $a_1 + a_2$ is odd — for example $a_1 = 5$,
     $a_2 = 0$, $x_1 = -2$, $x_2 = -1$ — the left-hand side equals $-12$ while the right-hand side
     equals $-33$.
- **Counterexamples**: `Papers.arxiv_2201_01270.zpow_sym_shift_two_counterexample` and
  `Papers.arxiv_2201_01270.zpow_sym_shift_two_mul_pos_odd_counterexample`
  (`Papers/arxiv_2201_01270/SimpleInequality.lean`).
- **Amended theorems**:
  - `Papers.arxiv_2201_01270.zpow_sym_shift_two_lt_of_pos`: holds for all $a_1 - a_2 \ge 4$ when
    $x_1, x_2 > 0$ and $x_1 \neq x_2$.
  - `Papers.arxiv_2201_01270.zpow_sym_shift_two_lt_of_mul_pos`: holds when $a_1 + a_2$ is even,
    $x_1 x_2 > 0$, and $x_1 \neq x_2$.
  - `Papers.arxiv_2201_01270.zpow_sym_shift_two_lt_of_even` and
    `Papers.arxiv_2201_01270.zpow_sym_shift_two_forall_iff_even`: holds for all $x_1 x_2 \neq 0$,
    $x_1 \neq \pm x_2$ if and only if $a_1$ and $a_2$ are both even.

---

#### 1.3 Post-`\end{document}` Exercises 1(a) and 1(b)

- **Source statements**:
  1. Exercise 1(a) (after `\end{document}` in `main.tex`): The symmetric mean of
     $f(x_1, x_2) = x_1$ is $[f](x_1, x_2) = x_1 + x_2$.
  2. Exercise 1(b) (after `\end{document}` in `main.tex`): The symmetric mean of
     $f(x_1, x_2, x_3) = x_1$ is $[f](x_1, x_2, x_3) = 2x_1 + 2x_2 + 2x_3$.
- **Observation**: In Section 3, the symmetric mean of $f$ is defined as the normalized
  $S_n$-symmetric mean $[f]_{S_n} = \frac{1}{n!} \sum_{\sigma \in S_n} \sigma f$ (matching
  Section 1, where $[\mathbf{x}^{\mathbf{e}_1}]_{S_n} = \frac{1}{n} \sum_{j=1}^n x_j$). Exercises
  1(a) and 1(b) omit the $\frac{1}{2!}$ and $\frac{1}{3!}$ prefactors, writing the unnormalized
  permutation sums $\sum_{\sigma \in S_n} \sigma f$ instead: at $(1, 1) \in \mathbb{R}^2_{>0}$,
  $[f]_{S_2}(1, 1) = 1 \neq 2$, and at $(1, 1, 1) \in \mathbb{R}^3_{>0}$,
  $[f]_{S_3}(1, 1, 1) = 1 \neq 6$.
- **Counterexamples**:
  `Papers.arxiv_2201_01270.symMean_fin2_coord_zero_not_sum_counterexample` and
  `Papers.arxiv_2201_01270.symMean_fin3_coord_zero_not_two_sum_counterexample`
  (`Papers/arxiv_2201_01270/Exercises.lean`).
- **Amended theorems**: `Papers.arxiv_2201_01270.symMean_fin2_coord_zero` and
  `Papers.arxiv_2201_01270.symMean_fin3_coord_zero` for normalized `symMean ⊤`, alongside
  `Papers.arxiv_2201_01270.sum_perm_fin2_coord_zero` and
  `Papers.arxiv_2201_01270.sum_perm_fin3_coord_zero` for the unnormalized permutation sums (and
  both normalized and unnormalized forms for Exercise 2).

---

#### 1.4 Post-`\end{document}` Exercise 4

- **Source statement**: For $0 \le x < y$, $x^3 y^2 + x^2 y^3 < x^4 y + x y^4$.
- **Observation**: At the boundary $x = 0, y = 1$, every term carries a factor of $x$, so both sides
  equal $0$ (and similarly in Exercise 5(b), multiplying $x^2 y + x y^2 < x^3 + y^3$ by $x y$
  preserves strictness only when $x > 0$).
- **Counterexample**: `Papers.arxiv_2201_01270.pow_three_two_lt_pow_four_one_zero_counterexample`
  (`Papers/arxiv_2201_01270/Exercises.lean`).
- **Amended theorems**: `Papers.arxiv_2201_01270.pow_three_two_lt_pow_four_one` (strict
  inequality for $0 < x < y$) and `Papers.arxiv_2201_01270.pow_three_two_le_pow_four_one`
  (non-strict inequality for $x, y \ge 0$).

---

#### 1.5 Post-`\end{document}` Exercise 6

- **Source statement**: For $r \ge 0$, $s \ge 0$, and $x, y, z > 0$,
  $$x^{r+s}(y^s + z^s) + y^{r+s}(x^s + z^s) + z^{r+s}(x^s + y^s) \le x^{2r+s} + y^{2r+s} + z^{2r+s}.$$
- **Observation**: The left-hand side is the sum of six monomials of total degree $r + 2s$, whereas
  the right-hand side sums three terms of degree $2r + s$ without a factor of $2$. At $r = 1$,
  $s = 1$, $x = 1$, $y = 2$, $z = 3$, the left-hand side is $48$ while the right-hand side is $36$
  (and at $x = y = z = 1$ for any $r, s \ge 0$, the left-hand side is $6$ while the right-hand side
  is $3$). Applying Muirhead's inequality to $(r + s, s, 0) \preceq (r + 2s, 0, 0)$ yields the
  homogeneous bound $2(x^{r+2s} + y^{r+2s} + z^{r+2s})$ on the right-hand side.
- **Counterexample**: `Papers.arxiv_2201_01270.exer6_literal_counterexample`
  (`Papers/arxiv_2201_01270/Exercises.lean`).
- **Formalized statement**: `Papers.arxiv_2201_01270.rpow_three_var_muirhead_le`
  (`Papers/arxiv_2201_01270/Exercises.lean`).

---

#### 1.6 Post-`\end{document}` Exercise 8

- **Source statement**: Homogeneous polynomials $f = \sum_I r_I x^I$ and $g = \sum_J s_J x^J$ of
  distinct degrees $k \neq \ell$ satisfying $\sum_I r_I \neq \sum_J s_J$ are not comparable on
  $\mathbb{R}^n_{\ge 0}$.
- **Observation**: When the coefficient sums $r = \sum_I r_I = f(1, \ldots, 1)$ and
  $s = \sum_J s_J = g(1, \ldots, 1)$ are allowed to have opposite signs (or vanish), $f$ and $g$ can
  be comparable everywhere on $\mathbb{R}^n_{\ge 0}$: for $f(x_1, x_2) = -(x_1 + x_2)$ ($k = 1$,
  $r = -2$) and $g(x_1, x_2) = x_1^2 + x_2^2$ ($\ell = 2$, $s = 2$), one has $f(a) \le 0 \le g(a)$
  for all $a \in \mathbb{R}^2_{\ge 0}$. Conversely, whenever $f(1, \ldots, 1)$ and $g(1, \ldots, 1)$
  have the same nonzero sign ($f(1, \ldots, 1) \cdot g(1, \ldots, 1) > 0$, in particular when $f, g$
  are nonzero with nonnegative coefficients), neither $f \le g$ nor $g \le f$ holds on
  $\mathbb{R}^n_{\ge 0}$, even if $\sum_I r_I = \sum_J s_J$.
- **Counterexample**:
  `Papers.arxiv_2201_01270.homogeneous_comparable_opposite_sign_counterexample`
  (`Papers/arxiv_2201_01270/Exercises.lean`).
- **Amended theorems**: `Papers.arxiv_2201_01270.not_comparableOnNonneg_of_isHomogeneous_same_sign`
  and `Papers.arxiv_2201_01270.not_comparableOnNonneg_of_isHomogeneous_nonneg_coeff`
  (`Papers/arxiv_2201_01270/Exercises.lean`).

---

#### 1.7 Post-`\end{document}` Exercise 9

- **Source statement**: If $0 < \beta_1 \le \alpha_1$ and $0 < \beta_1 \beta_2 \le \alpha_1 \alpha_2$,
  then $\beta_1 + \beta_2 \le \alpha_1 + \alpha_2$.
- **Observation**: As the two-variable case of Section 4, Theorem 6 (additive-multiplicative
  majorization), this inequality requires the decreasing-order condition $\beta_2 \le \beta_1$
  (more generally $\beta_2 \le \alpha_1$). Without $\beta_2 \le \beta_1$, taking
  $(\alpha_1, \alpha_2) = (4, 3)$ and $(\beta_1, \beta_2) = (1, 11)$ satisfies
  $0 < \alpha_2 \le \alpha_1$, $0 < \beta_1 \le \alpha_1$, and
  $0 < \beta_1 \beta_2 = 11 \le 12 = \alpha_1 \alpha_2$, while
  $\beta_1 + \beta_2 = 12 > 7 = \alpha_1 + \alpha_2$.
- **Counterexample**: `Papers.arxiv_2201_01270.exer9_unrestricted_counterexample`
  (`Papers/arxiv_2201_01270/Exercises.lean`).
- **Formalized statement**: `Papers.arxiv_2201_01270.add_le_add_of_le_of_mul_le`
  (`Papers/arxiv_2201_01270/Exercises.lean`).

---

### 2. Minor Typographical and Notational Notes

- **Post-`\end{document}` Exercise 7**: Writes $[\mathbf{a}] = x^{\sum_{i=1}^n b_i}$ for a given
  $\mathbf{a} \in \mathbb{R}^n_{\ge 0}$ and constant positive vector $(x, \ldots, x)$, repeating
  Section 1, Equation (1) with a typographical $b_i$ for $a_i$; this is covered by
  `Papers.arxiv_2201_01270.symMeanMonomial_const` (`Papers/arxiv_2201_01270/SymmetricMean.lean`).

## Source & Attribution

- **Title**: *The Muirhead-Rado inequality, 2: Symmetric means and inequalities*
- **Author(s)**: Melvyn B. Nathanson
- **Copyright**: Copyright © 2022 Melvyn B. Nathanson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.01270v2 (`arXiv:2201.01270v2`, May 5, 2024); in: Combinatorial and Additive Number Theory VI, Springer, New York, 2025, pages 347--369
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All compiled sections, definitions, lemmas, theorems, corollaries, and worked examples in `main.tex`
(`arXiv:2201.01270v2`, Sections 1–5), together with the post-`\end{document}` draft material and
exercises included in `main.tex`, are formalized inside `namespace Papers.arxiv_2201_01270`, exported
through the umbrella module `Papers/arxiv_2201_01270.lean`:

1. **Symmetric Means of Monomial Functions and Classical Means (Section 1)**: Defines monomial
   functions $\mathbf{x}^{\mathbf{a}} = \prod_i x_i^{a_i}$ and their $G$-symmetric means
   $[\mathbf{x}^{\mathbf{a}}]_G = \frac{1}{|G|} \sum_{\sigma \in G} \prod_i x_{\sigma(i)}^{a_i}$,
   evaluates $[\mathbf{x}^{\mathbf{a}}]_G = x^{\sum_i a_i}$ on constant positive vectors
   (Equation (1)), proves the worked $S_2$ comparison $(6, 4)$ vs. $(7, 3)$ (Equation (3)), and
   recovers the arithmetic mean at $\mathbf{e}_1$, the geometric mean at $(1/n, \ldots, 1/n)$, and
   the strict arithmetic-geometric mean inequality on nonconstant positive vectors.
2. **Simple Two-Variable Inequalities (Section 2)**: Starting from Theorem 1 (sign characterization
   of positive real products), proves Corollary 1 ($x_1^{a_1} x_2^{a_2} + x_1^{a_2} x_2^{a_1} <
   x_1^{a_1+a_2} + x_2^{a_1+a_2}$ for distinct nonnegative reals), Corollary 2 (symmetric
   exponent-pair comparisons around any real center $\rho$ for $|\delta| < \Delta$), the degree-10
   monomial chain, and Theorem 2 (the two-variable Muirhead inequality).
3. **Symmetric Means of Functions of $n$ Variables (Section 3)**: Models the left action
   $(\sigma \mathbf{x})_i = x_{\sigma^{-1}(i)}$ of `Equiv.Perm (Fin n)` on `Fin n → ℝ`, the induced
   action $(\sigma f)(\mathbf{x}) = f(\sigma^{-1} \mathbf{x})$ on functions, and the $G$-symmetric
   mean $[f]_G = \frac{1}{|G|} \sum_{\sigma \in G} \sigma f$ for arbitrary subgroups $G \le S_n$.
   Establishes Lemma 1 ($[\tau f]_G = [f]_G$), Lemma 2 (exponent-permutation invariance
   $[\mathbf{x}^{\mathbf{a}}]_G = [\mathbf{x}^{\tau(\mathbf{a})}]_G$), Lemma 3 (transposition
   decomposition with $(2|G|)^{-1}$ normalization), and Lemma 4 (two-coordinate symmetric exponent
   transfer when $\exists \sigma \in G,\ x_{\sigma(j)} \neq x_{\sigma(k)}$).
4. **Muirhead's Inequality, Its Converse, and Additive-Multiplicative Majorization (Section 4)**:
   Establishes Lemma 5 (two-coordinate transfer on $S_n$), Theorem 3 (Hardy-Littlewood-Pólya
   interpolation chain via `PaperLib`), and both directions of Muirhead's theorem on $S_n$
   (Theorems 4 and 5): $[\mathbf{x}^{\mathbf{b}}]_{S_n} \le [\mathbf{x}^{\mathbf{a}}]_{S_n}$ holds
   for all $\mathbf{x} \in \mathbb{R}^n_{>0}$ if and only if $\mathbf{b} \prec \mathbf{a}$, with
   strict inequality for all nonconstant $\mathbf{x} \in \mathbb{R}^n_{>0}$ when $\mathbf{b}$ is
   strictly majorized by $\mathbf{a}$ ($\mathbf{b}^\downarrow \neq \mathbf{a}^\downarrow$). Using
   dimension extension $n \mapsto n + 1$ and logarithms, Muirhead's inequality yields Theorem 6,
   the strict additive-multiplicative majorization inequality
   $\sum_{i=1}^n v_i < \sum_{i=1}^n u_i$ for distinct decreasing positive sequences satisfying
   $\prod_{i=1}^j v_i \le \prod_{i=1}^j u_i$.
5. **Permutohedra and Rado's Inequality (Section 5)**: Defines the $G$-permutohedron
   $K_G(\mathbf{a}) = \mathrm{conv}\{\gamma(\mathbf{a}) : \gamma \in G\}$ for any subgroup
   $G \le S_n$ and proves both directions of Rado's theorem (Theorems 9 and 10):
   $[\mathbf{x}^{\mathbf{b}}]_G \le [\mathbf{x}^{\mathbf{a}}]_G$ for all
   $\mathbf{x} \in \mathbb{R}^n_{>0}$ if and only if $\mathbf{b} \in K_G(\mathbf{a})$ (the forward
   direction via the weighted arithmetic-geometric mean inequality, and the converse via geometric
   Hahn-Banach hyperplane separation of compact convex sets), together with a concrete proper
   subgroup separation witness on $A_3 < S_3$.
6. **Post-`\end{document}` Draft Material and Exercises**: Formalizes permutation matrices
   $P_\sigma$ ($P_\sigma P_\tau = P_{\sigma \tau}$), the characterization
   $\mathbf{y} \preceq \mathbf{x} \iff \mathbf{y} \in K_{S_n}(\mathbf{x}) \iff \exists S\text{ doubly
   stochastic},\ \mathbf{y} = S \mathbf{x}$ via the Hardy-Littlewood-Pólya and Birkhoff-von Neumann
   theorems, concrete subgroup symmetric mean examples ($S_3$, $A_3$, and $\{e, (1,2)\} \le S_4$),
   exact parity/sign conditions for integer-exponent shifts, and Exercises 1–10 (including
   non-comparability of homogeneous polynomials of distinct degrees and Schur's inequality).

Several theorems (including Corollaries 1–2, Theorem 2, Lemmas 2–4, Theorems 4–5, and Theorems 9–10)
generalize cleanly from positive or nonnegative vectors to nonnegative or arbitrary real vectors.
Minor statement discrepancies in Section 4 (unsorted vs. sorted strict majorization and the second
proof of Theorem 4) and in the post-`\end{document}` exercises (normalization, boundary positivity,
homogeneity, and sign/order hypotheses) are documented with Lean counterexamples and amended
statements in `## Formalization Notes`.

## Module Mapping

| Source Section (`main.tex`, `arXiv:2201.01270v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2201_01270.lean` | Re-exports all modules in `Papers.arxiv_2201_01270` |
| §2 "Simple inequalities" & post-`\end{document}` draft exercises | `Papers/arxiv_2201_01270/SimpleInequality.lean` | `mul_pos_iff_both_pos_or_both_neg`, `rpow_mul_add_lt_rpow_add`, `rpow_sym_pair_lt_of_abs_lt`, `pow_six_four_lt_pow_seven_three`, `two_var_muirhead`, `pow_ten_muirhead_chain`, `pow_ten_even_chain`, `zpow_sym_shift_two_forall_iff_even` |
| §1 "Symmetric means of monomial functions", §3 "Symmetric means of functions of $n$ variables" (Lemma 1), & post-`\end{document}` permutation matrices | `Papers/arxiv_2201_01270/SymmetricMean.lean` | `permActVec`, `permActLinearMap`, `permActMatrix`, `permActFun`, `symMeanOn`, `symMean`, `symMean_permActFun`, `nonnegOctant`, `posOctant`, `IsNonconstantVec`, `monomialFun`, `symMeanMonomial`, `symMeanMonomial_const`, `symMeanMonomial_top_single`, `symMeanMonomial_top_uniform`, `symMeanMonomial_geom_lt_arith` |
| §3 Lemmas 2–4 & §4 "Muirhead's inequality" (Lemma 5, Theorems 3–6) | `Papers/arxiv_2201_01270/Muirhead.lean` | `StrictlyMajorizedBy`, `majorizedBy_iff_prefixSum_decSort`, `symMeanMonomial_permActVec_exp`, `symMeanMonomial_swap_finsum`, `symMeanMonomial_lt_of_swap_iff`, `symMeanMonomial_top_lt_of_swap`, `prod_perm_monomialFun_eq_one`, `sum_perm_monomialFun_sub_one_pos`, `muirhead_le`, `muirhead_lt`, `muirhead_converse_majorizedBy`, `symMeanMonomial_le_forall_posOctant_iff`, `sum_lt_sum_of_antitone_prod_le` |
| §5 "Rado's inequality" (Theorems 7–10) & post-`\end{document}` $K_{S_n}(\mathbf{x})$ characterization | `Papers/arxiv_2201_01270/Rado.lean` | `permutohedron`, `convex_permutohedron`, `isCompact_permutohedron`, `mem_permutohedron_iff_exists_weights`, `majorizedBy_iff_mem_permutohedron_top`, `mem_permutohedron_top_iff_exists_doublyStochastic`, `rado_le`, `rado_converse`, `symMeanMonomial_le_forall_posOctant_iff_mem_permutohedron`, `rado_proper_subgroup_nonvacuous` |
| §1 Worked Example ($(7,3)$ vs. $(6,4)$) & post-`\end{document}` Worked Examples and Exercises 1–10 | `Papers/arxiv_2201_01270/Exercises.lean` | `symMeanMonomial_fin2_seven_three_gt_six_four`, `symMeanMonomial_fin3_six_five_four`, `symMeanMonomial_fin3_cyclic_six_five_four`, `symMeanMonomial_fin4_swap_diff_pos`, `symMean_top_coord`, `sum_perm_coord`, `pow_three_two_lt_pow_five`, `pow_three_two_lt_pow_four_one`, `rpow_two_thirds_sym_lt_add`, `rpow_three_var_muirhead_le`, `not_comparableOnNonneg_of_isHomogeneous_same_sign`, `add_le_add_of_le_of_mul_le`, `schur_inequality` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2201_01270
lake exe axioms --module Papers.arxiv_2201_01270
```
