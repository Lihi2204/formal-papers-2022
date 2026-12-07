# Formalization of *On product decomposition* (`arXiv:2201.00653v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ming-Deh A. Huang's paper *On product decomposition* (`arXiv:2201.00653v1`, compiled lines 1–483 of `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer strictly to the compiled text of `main.tex` (`arXiv:2201.00653v1`, lines 1–483 up to `\end{document}`). Every discrepancy is witnessed by a compiling Lean counterexample satisfying all standing and stated assumptions of the paper, together with the repaired Lean theorem.

### 1. Bounded-degree vs. exact-degree ideal submodules (Section 2, line 167)

- **Compiled source**: Line 167 of `main.tex` defines $I_i$ to be "the submodule of $I$ consisting of all $f \in I$ with $\deg f = i$."
- **Note**: A nonzero set of total-degree-$i$ polynomials together with $0$ is not closed under subtraction unless $\deg f \le i$ is meant, and the proofs of Theorem 2.2, Lemma 2.5, Lemma 2.6, and Section 3 ($V_{\mathcal{F}, d} \cap R_{\le d-1}$ vs. $I_i$) require the filtration submodule $I_i = I \cap R_{\le i}$ of polynomials of total degree at most $i$.
- **Counterexample**: [`idealDegreeSubmodule_exactDeg_not_closed_sub`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean) shows for $I = \langle X_0 \rangle \subseteq K[X_0]$ and $i = 2$ that $\{f \in I \mid f = 0 \lor \deg f = 2\}$ contains $X_0^2 + X_0$ and $X_0^2$, yet $(X_0^2 + X_0) - X_0^2 = X_0$ has degree $1 \ne 2$.
- **Amended Lean formalization**: [`idealDegreeSubmodule`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean) and [`vanishingIdealDeg`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean) formalize $I \cap R_{\le i}$.

### 2. Ambient field for matrix factorization (Eq. (1.1), line 129)

- **Compiled source**: Lines 120–129 of `main.tex` start with polynomials $g_1, \ldots, g_n \in \bar{k}[x_1, \ldots, x_n]$ and $\mu \in \mathrm{GL}_n(\bar{k})$, but Equation (1.1) (line 129) writes $\lambda, \rho \in \mathrm{GL}_n(k)$ over the base field $k$ rather than $\mathrm{GL}_n(\bar{k})$.
- **Counterexample**: [`eq_decompose_counterexample_base_field`](Papers/arxiv_2201_00653/ProductDecomposition.lean) exhibits $g_0 = X_0^2 + 2 X_1^2 - 1$, $g_1 = X_0 X_1 \in \mathbb{Q}[X_0, X_1]$ ($d = 2$, $n = 2$), whose zero locus $W \subseteq \overline{\mathbb{Q}}^2$ admits a size-$2$ product decomposition over $\overline{\mathbb{Q}}$ (hence a matrix factorization with $\rho, \lambda \in \mathrm{GL}_2(\overline{\mathbb{Q}})$), yet admits no matrix factorization with $\lambda \in \mathrm{GL}_2(\mathbb{Q})$.
- **Amended Lean statement**: [`exists_productDecomposition_same_card_iff_matrix_factorization`](Papers/arxiv_2201_00653/ProductDecomposition.lean) (and `_all_deg`) states $\rho, \lambda \in \mathrm{GL}_n(K)$ over the algebraically closed field $K$.

### 3. Omitted positivity hypothesis $d \ge 1$ in Theorem 2.2 (lines 175–185) and Lemma 2.5 (lines 217–220)

- **Compiled source**: Lemma 2.5 asserts that $f_1(x_1), \ldots, f_n(x_n)$ form a basis of $I_d$ for any degree $d$, and Theorem 2.2 states the equivalence between equal-cardinality product decomposition with $|V_i| = d$ and $g_1, \ldots, g_n$ forming a basis of $I(W)_d$, without assuming $d \ge 1$.
- **Counterexamples**:
  - [`not_linearIndependent_inCoord_monic_deg_zero`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean) proves that at $d = 0$, $n = 2$, the unique monic degree-$0$ polynomials $f_0 = f_1 = 1$ give $f_0(X_0) = f_1(X_1) = 1$, which are linearly dependent ($\dim I_0 = 1 \ne 2$).
  - [`theorem_main_counterexample_deg_zero`](Papers/arxiv_2201_00653/ProductDecomposition.lean) constructs over any algebraically closed field $K$ at $d = 0$, $n = 2$ two distinct nonzero constants $g_0 = 1, g_1 = c$ ($c \notin \{0, 1\}$): $W = Z(\{g_0, g_1\}) = \emptyset$ has a product decomposition with $|V_0| = |V_1| = 0$, yet $g_0, g_1$ are linearly dependent and cannot form a basis of $I(\emptyset)_0$.
- **Amended Lean statements**: [`basisIdealDegOfMonicNodup`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean), [`basisIdealDegOfMonicSquarefree`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean), and [`productDecomposition_same_card_iff`](Papers/arxiv_2201_00653/ProductDecomposition.lean) add the sharp hypothesis `1 ≤ d` (and [`exists_productDecomposition_same_card_iff_matrix_factorization_all_deg`](Papers/arxiv_2201_00653/ProductDecomposition.lean) separately recovers the $d = 0$ matrix-factorization equivalence).

### 4. Omitted hypothesis $d \ge 2$ in Theorem 2.3 (lines 187–193) and Lemma 2.7 (lines 235–239)

- **Compiled source**: Lemma 2.7 assumes only that $g$ is monic of degree $d$ with $\mathrm{char}(k) \nmid d$, without $d \ge 2$ (or $n \ge 1$), and Theorem 2.3 omits $d \ge 2$.
- **Counterexamples**:
  - [`lemma_mixed_counterexample_deg_one`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean): over every field $K$, $d = 1$ satisfies $\mathrm{char}(K) \nmid 1$, $g(X) = X$, and $\ell = X_0 + X_1$ gives $g(\ell) = X_0 + X_1$ while $\ell \ne a_i X_i$. (Sharpness of $\mathrm{char}(K) \nmid d$ at $d = 2$ is also witnessed by [`lemma_mixed_counterexample_char_dvd`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean) and [`lemma_mixed_counterexample_zmod_two`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean).)
  - [`theorem_main_unique_counterexample_deg_one`](Papers/arxiv_2201_00653/ProductDecomposition.lean): over every field $K$, at $d = 1, n = 2$, $W = \{0\} \subseteq K^2$ has $|W| = 1^2$ and $\mathrm{char}(K) \nmid 1$, yet both $\lambda = I_2$ and the non-monomial shear $\lambda' = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ decompose $W$ onto $\{0\} \times \{0\}$.
- **Amended Lean statements**: [`eq_term_of_aeval_linear_eq_sum_inCoord`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean) assumes `1 ≤ n` and `2 ≤ d`, and [`productDecomposition_unique_up_to_monomial`](Papers/arxiv_2201_00653/ProductDecomposition.lean) assumes `2 ≤ d`.

### 5. Missing generator degree bound in Theorem 3.1 (lines 269–298)

- **Compiled source**: Line 272 of `main.tex` initializes the fall subspace $V_{\mathcal{F}, i}$ with $\{f \in \mathcal{F} : \deg(f) \le i\}$ (as in Definition 2.1 of Huang–Kosters–Yang–Yeo *J. Symbolic Computation* 87, 2018, where generators are bounded, or where $\mathrm{Span}_k(\mathcal{F}) \cap R_{\le i}$ seeds $V_{\mathcal{F}, i}$). However, Theorem 3.1 (lines 284–287) assumes only that the nodal polynomials $f_i(x_i)$ lie in the linear span of $\lambda^*(\mathcal{F})$, without bounding the degrees of the generators in $\mathcal{F}$ (contrasting with the Introduction, line 136, which assumed $\deg g_i \le d$).
- **Counterexample**: [`lastFallDegree_counterexample_unbounded`](Papers/arxiv_2201_00653/LastFallDegree.lean) shows over any field $K$ that at $n = 1, d = 1, V_0 = \{0\}, \lambda = 1$, the system $\mathcal{F} = \{X_0 + X_0^2, X_0^2\}$ satisfies $Z(\mathcal{F}) = \{0\} = V_0$ and $X_0 \in \mathrm{Span}_K(\mathcal{F})$, yet $V_{\mathcal{F}, 1} = \{0\}$ while $V_{\mathcal{F}, 2}$ contains $X_0$, giving $d_{\mathcal{F}} = 2 > 1$.
- **Amended Lean statements**: [`lastFallDegree_le_of_inv_pullback_span`](Papers/arxiv_2201_00653/LastFallDegree.lean) assumes that each coordinate nodal polynomial lies in $\mathrm{Span}_K \{h \in (\lambda^{-1})^*(\mathcal{F}) \mid \deg h \le d\}$ (derived from $\deg f \le d$ for all $f \in \mathcal{F}$ in [`lastFallDegree_le_of_deg_le`](Papers/arxiv_2201_00653/LastFallDegree.lean)), and [`spanLastFallDegree_le_of_inv_pullback_span`](Papers/arxiv_2201_00653/LastFallDegree.lean) proves the bound without degree restrictions on $\mathcal{F}$ for the span-initialized variant $V^{\mathrm{span}}_{\mathcal{F}, i}$.

### 6. Omitted hypothesis $d \ge 1$ in Lemma 3.4 (part 1, lines 362–366)

- **Compiled source**: Lemma 3.4 writes $d = \deg f$ and asserts $x_i \equiv_{pd} g_i$ with $g_i \in k[x_0]$ and $\deg g_i < d$ for $i = 1, \ldots, m - 1$ without requiring $d \ge 1$.
- **Counterexample**: [`lemma_dp_counterexample_deg_zero`](Papers/arxiv_2201_00653/UnivariateFrobenius.lean) shows over $k = \mathbb{F}_4$ ($p = 2, m = 2$) with $f = 1$ ($\deg f = 0, p d = 0$) that $V_{\mathcal{F}, 0} \subseteq k$, so no univariate polynomial $g \in k[X]$ satisfies $X_1 - g(X_0) \in V_{\mathcal{F}, 0}$.
- **Amended Lean statements**: [`modFall_var_frobeniusChain_univariate`](Papers/arxiv_2201_00653/UnivariateFrobenius.lean) assumes `1 ≤ f.natDegree`; part 2 ([`modFall_gcd_fieldPoly_zero_of_ne_zero`](Papers/arxiv_2201_00653/UnivariateFrobenius.lean)) holds for all nonzero $f$, and Theorem 3.5(2) ([`lastFallDegree_union_frobeniusChainSet_le`](Papers/arxiv_2201_00653/RationalPointBounds.lean)) holds unconditionally for all $d \ge 0$.

## Source & Attribution

- **Title**: *On product decomposition*
- **Author(s)**: Ming-Deh A. Huang
- **Copyright**: Copyright © 2021 Ming-Deh A. Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.00653 (`arXiv:2201.00653`, staged `arXiv:2201.00653v1`); arXiv math.AC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100% of the compiled mathematical statements and proofs** (13 core results: Theorems 2.1, 2.2, 2.3, 3.1, 3.5, Equation (1.1), and Lemmas 2.4, 2.5, 2.6, 2.7, 3.2, 3.3, 3.4, together with the last-fall-degree calculus and finite-field rational-point equivalences) from `main.tex` up to `\end{document}` (lines 1–483; post-`\end{document}` text in lines 484–1100 is uncompiled and excluded). Every theorem is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Informal algorithmic complexity remarks in Section 1 and Section 3 referencing Huang–Kosters–Yang–Yeo Proposition 2.11 and Lakshman–Lazard (solver running time estimates $n^{O(d+q)}$ and $(nm)^{O(dp)}$) are prose complexity commentary rather than formal theorem statements in the paper and are not formalized. Where the compiled source statements omit sharp boundary hypotheses (`d ≥ 1`, `d ≥ 2`, `n ≥ 1`, generator degree/span conditions, or $\mathrm{GL}_n(\bar{k})$ base fields), the sharp amended theorems are proved and the exact counterexamples are documented in `## Formalization Notes`.

## Module Map

All declarations live strictly inside `namespace Papers.arxiv_2201_00653` and are re-exported by [`Papers/arxiv-2201.00653.lean`](Papers/arxiv_2201_00653/):

- [`AlgebraicPreliminaries.lean`](Papers/arxiv_2201_00653/AlgebraicPreliminaries.lean): affine zero loci, vanishing ideals, bounded-degree filtration $I_d$, $\mathrm{GL}_n$ actions and pullbacks, product decompositions, Theorem 2.1, Lemma 2.4, Lemma 2.5, Lemma 2.6, and Lemma 2.7.
- [`ProductDecomposition.lean`](Papers/arxiv_2201_00653/ProductDecomposition.lean): finite nonempty zero-locus linear independence, Theorem 2.2, matrix factorization characterization, Theorem 2.3, counterexamples, and non-vacuity benchmark.
- [`LastFallDegree.lean`](Papers/arxiv_2201_00653/LastFallDegree.lean): degree-filtered fall subspaces $V_{\mathcal{F}, i}$, fall congruence $\equiv_i$, Gröbner finiteness and ideal-filtration equivalence of `lastFallDegree`, $\mathrm{GL}_\sigma$-invariance and linear-span invariances (HKYY Proposition 2.6(v)), Theorem 3.1, and the span-initialized variant `spanLastFallDegree`.
- [`FieldEquations.lean`](Papers/arxiv_2201_00653/FieldEquations.lean): finite-field equations $\mathcal{E}$, Frobenius chain $\mathcal{E}'$, block-diagonal Frobenius $\mathrm{GL}_{\sigma \times \mathrm{Fin}\, m}(k)$ action, rational-point equivalences, Lemma 3.2, and Lemma 3.3.
- [`UnivariateFrobenius.lean`](Papers/arxiv_2201_00653/UnivariateFrobenius.lean): single-block univariate Frobenius system, degree-controlled Bézout identity, Lemma 3.4, and $d = 0$ counterexample.
- [`DisjointFallDegree.lean`](Papers/arxiv_2201_00653/DisjointFallDegree.lean): disjoint-variables last fall degree bound $d_{S_1 \cup S_2} \le \max(d_{S_1}, d_{S_2})$ and $n$-block extension via `degLex` Gröbner remainders and quotient tensor products.
- [`RationalPointBounds.lean`](Papers/arxiv_2201_00653/RationalPointBounds.lean): single-block Frobenius bound $d_{\{f(X_0)\} \cup \mathcal{E}'_1} \le d p$, Theorem 3.5 parts (1) and (2), and a joint non-vacuity benchmark over $\mathbb{F}_4$.

## Theorem Cross-Reference

| Source item (`main.tex`, `arXiv:2201.00653v1`) | Main Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Theorem 2.1 | `exists_productDecomposition_iff_exists_zeroSet`, `exists_productDecomposition_iff_exists_zeroSet_squarefree` | `AlgebraicPreliminaries.lean` |
| Eq. (1.1) | `exists_productDecomposition_same_card_iff_matrix_factorization`, `_all_deg` | `ProductDecomposition.lean`; see `## Formalization Notes` on $\mathrm{GL}_n(\bar{k})$ |
| Theorem 2.2 | `productDecomposition_same_card_iff`, `_basis`, `_over_algebraicClosure` | `ProductDecomposition.lean`; requires `1 ≤ d` (counterexample at `d = 0`) |
| Theorem 2.3 | `productDecomposition_unique_up_to_monomial`, `_perm_smul`, `_algebraicClosure` | `ProductDecomposition.lean`; requires `2 ≤ d` (counterexample at `d = 1`) |
| Lemma 2.4 | `eq_zero_of_degreeOf_lt_card_of_eval_prodBox_eq_zero` | `AlgebraicPreliminaries.lean` |
| Lemma 2.5 | `basisIdealDegOfMonicNodup`, `basisIdealDegOfMonicSquarefree`, `vanishingIdeal_prodBox_eq_span` | `AlgebraicPreliminaries.lean`; requires `1 ≤ d` for linear independence (`n ≥ 2`) |
| Lemma 2.6 | `pullbackGLVanishingIdealEquiv`, `pullbackGLVanishingIdealDegEquiv`, `map_pullbackGL_vanishingIdealDeg` | `AlgebraicPreliminaries.lean` |
| Lemma 2.7 | `eq_term_of_aeval_linear_eq_sum_inCoord`, `exists_eq_C_mul_X_of_aeval_linear_eq_sum_inCoord` | `AlgebraicPreliminaries.lean`; requires `2 ≤ d`, `1 ≤ n` |
| Theorem 3.1 | `lastFallDegree_le_of_inv_pullback_span`, `lastFallDegree_le_of_deg_le`, `spanLastFallDegree_le_of_inv_pullback_span` | `LastFallDegree.lean`; see `## Formalization Notes` for generator degree condition |
| Lemma 3.2 | `lastFallDegree_pullback_union_fieldEqSet` | `FieldEquations.lean` |
| Lemma 3.3 | `lastFallDegree_union_frobeniusChainSet_eq_pullback` | `FieldEquations.lean` |
| Lemma 3.4 | `modFall_var_frobeniusChain_univariate`, `modFall_gcd_fieldPoly_zero`, `modFall_gcd_fieldPoly_zero_of_ne_zero` | `UnivariateFrobenius.lean`; part 1 requires `1 ≤ d` |
| Theorem 3.5 | `lastFallDegree_union_fieldEqSet_le`, `lastFallDegree_union_frobeniusChainSet_le` | `RationalPointBounds.lean` |
