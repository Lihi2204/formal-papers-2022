# $C^*$-Algebraic Gauss–Lucas Theorem and $C^*$-Algebraic Sendov's Conjecture (`arXiv:2203.06916`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. Mahesh Krishna, *"C\*-algebraic Gauss-Lucas Theorem and C\*-algebraic Sendov's Conjecture"*, built on `Mathlib` and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical findings discovered while formalizing K. Mahesh Krishna, *"C\*-algebraic Gauss-Lucas Theorem and C\*-algebraic Sendov's Conjecture"* (`arXiv:2203.06916v1`, compiled source `SENDOV.tex`, submitted 2022-03-14, record updated 2026-04-03). All proved theorems in `SENDOV.tex`—Theorem 2.2 (the $C^*$-algebraic Gauss–Lucas theorem, for $n \ge 1$) and Theorem 2.6 (the degree-$2$ $C^*$-algebraic Sendov theorem)—are mathematically sound and verified unconditionally. The two open conjectures proposed in Section 2 (Conjecture 2.4 and Conjecture 2.5), however, turn out to be false already at degree $n = 3$ over $C([0, 1], \mathbb{C})$.

---

### 1. Refutation of Conjectures 2.4 and 2.5 at degree $n = 3$ over $C([0, 1], \mathbb{C})$

1. **Source location**: `SENDOV.tex` (`arXiv:2203.06916v1`, submitted 2022-03-14, record updated 2026-04-03), Section 2, Conjecture 2.4 (*Commutative C\*-algebraic Sendov's conjecture*, lines 162–164) and Conjecture 2.5 (*C\*-algebraic Sendov's conjecture*, lines 166–173).
2. **Mathematical explanation & counterexample**:
   Conjecture 2.4 posits that for every unital commutative $C^*$-algebra $\mathcal{A}$ with dense invertible group $G(\mathcal{A})$, every degree $n \ge 2$, and every monic split polynomial $p(z) = \prod_{j=1}^n (z - a_j)$ with roots $a_1, \dots, a_n \in \overline{\mathbb{D}^*(0, 1)}$ whose derivative admits $n - 1$ roots $b_1, \dots, b_{n-1} \in \overline{\mathbb{D}^*(0, 1)}$ expressible as positive $C^*$-convex combinations of $a_1, \dots, a_n$, each $a_j$ admits a zero $b \in \mathcal{A}$ of $p'$ in $\overline{\mathbb{D}^*(a_j, 1)}$. Conjecture 2.5 asks the same for arbitrary unital $C^*$-algebras using the ordered derivative $p'(z) = \sum_{j=1}^n \prod_{i \ne j}(z - a_i)$.

   Take the unital commutative $C^*$-algebra $\mathcal{A} = C([0, 1], \mathbb{C})$. Its invertible group $G(\mathcal{A})$ is norm-dense in $\mathcal{A}$ (it has topological stable rank $1$, proved in `Ring.hasTopStableRankOne_continuousMap_unitInterval_complex`), so $\mathcal{A}$ satisfies the standing hypotheses of both conjectures. Because $[0, 1]$ is connected, any continuous zero $b \in C([0, 1], \mathbb{C})$ of $p'$ must stay on a single continuous branch whenever the roots of $p'_t$ remain pointwise distinct across $t \in [0, 1]$. Even though classical Sendov's conjecture holds pointwise at every $t \in [0, 1]$, the unique critical point inside $\overline{\mathbb{D}(a_1(t), 1)}$ can switch branches between $t = 0$ and $t = 1$, preventing any single continuous zero $b \in C([0, 1], \mathbb{C})$ from remaining in $\overline{\mathbb{D}^*(a_1, 1)}$.

   Explicitly, for $t \in [0, 1]$ define
   $$m(t) = \left(\frac{1}{2} - \frac{3}{4}t\right) - \frac{3}{4}t\,i, \qquad n(t) = \left(\frac{3}{2} - \frac{5}{4}t\right) + \left(\frac{1}{4} + \frac{3}{4}t\right)i,$$
   $$u(t) = \frac{n(t)^2 + 2m(t)n(t) - 3m(t)^2}{2}, \quad v(t) = 2m(t)n(t), \quad s(t) = \frac{n(t)^2 + 3m(t)^2}{2},$$
   and set $a_1(t) = 1$, $a_2(t) = 1 - u(t)$, $a_3(t) = 1 - v(t)$, together with
   $$b_1(t) = \frac{3 - u(t) - v(t) + s(t)}{3}, \qquad b_2(t) = \frac{3 - u(t) - v(t) - s(t)}{3}.$$
   - **Polynomial derivative factorization**: $u^2 - uv + v^2 = s^2$ identically, so $p'_t(z) = 3(z - b_1(t))(z - b_2(t))$ for all $t \in [0, 1]$ and $z \in \mathbb{C}$, giving $p'(b_1) = p'(b_2) = 0$ in $C([0, 1], \mathbb{C})$.
   - **Unit-disc roots**: $|a_1(t)| = 1$, and exact degree-$4$ / degree-$5$ Bernstein expansions of $1 - |a_2(t)|^2$ and $1 - |a_3(t)|^2$ in $(1 - t, t)$ have strictly positive coefficients, hence $a_1, a_2, a_3 \in \overline{\mathbb{D}^*(0, 1)}$.
   - **Positive $C^*$-convex combinations & unit-disc critical points**: $u(t), v(t), u(t) - v(t)$ never vanish on $[0, 1]$, so $b_k(t) \ne a_j(t)$ everywhere; pointwise Gauss–Lucas weights yield continuous nonnegative functions $\omega_{k,j} \in C([0, 1], \mathbb{C})$ with $\sum_j \omega_{k,j} = 1$ and $b_k = \sum_j \omega_{k,j} a_j$, which also implies $b_1, b_2 \in \overline{\mathbb{D}^*(0, 1)}$.
   - **Branch separation and failure at $a_1 \equiv 1$**: $\mathrm{Im}(s(t)) = \frac{3}{4}(t - \frac{5}{24})^2 + \frac{263}{768} > 0$, so $b_1(t) \ne b_2(t)$ for all $t \in [0, 1]$. By connectedness of $[0, 1]$, every continuous root $b \in C([0, 1], \mathbb{C})$ of $p'$ satisfies $b = b_1$ or $b = b_2$. However,
     $$|b_1(1) - 1|^2 = \frac{530}{256} > 1 \qquad \text{and} \qquad |b_2(0) - 1|^2 = \frac{5365}{2304} > 1,$$
     so neither $b_1$ nor $b_2$ belongs to $\overline{\mathbb{D}^*(a_1, 1)}$.
3. **Compiling Lean counterexamples**:
   - `Papers.arxiv_2203_06916.not_cstarSendovConjectureAt_three_continuousMap_unitInterval` and `Papers.arxiv_2203_06916.not_cstarSendovConjecture_continuousMap_unitInterval` in `Papers/arxiv_2203_06916/Sendov.lean` (counterexample to Conjecture 2.5 on `C(unitInterval, ℂ)` at $n = 3$).
   - `Papers.arxiv_2203_06916.not_commCStarSendovConjectureAt_three_continuousMap_unitInterval` and `Papers.arxiv_2203_06916.not_commCStarSendovConjecture_continuousMap_unitInterval` in `Papers/arxiv_2203_06916/Sendov.lean` (counterexample to Conjecture 2.4 on `C(unitInterval, ℂ)` at $n = 3$, using `Ring.hasTopStableRankOne_continuousMap_unitInterval_complex`).
4. **Positive scope & refinements**:
   - **Degree $n = 2$ (Theorem 2.6, arbitrary unital ordered $C^*$-algebras)**: proved unconditionally in `Papers.arxiv_2203_06916.cstar_sendov_degree_two`, `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two`, and `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_two` (no monodromy occurs because $p'$ has degree $1$ and a unique root $\frac{1}{2}(a + b)$).
   - **Finite-dimensional commutative $C^*$-algebras $\mathbb{C}^{\iota}$**: when the Gelfand spectrum is finite discrete (removing the topological connectivity obstruction), both conjectures reduce coordinatewise to classical Sendov's conjecture (`Papers.arxiv_2203_06916.cstarSendovConjectureAt_pi_complex_of_sendovConjectureAt`, `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_pi_complex_of_sendovConjectureAt`, `Papers.arxiv_2203_06916.cstarSendovConjecture_pi_complex_of_sendovConjecture`, and `Papers.arxiv_2203_06916.commCStarSendovConjecture_pi_complex_of_sendovConjecture` in `Papers/arxiv_2203_06916/Sendov.lean`).

## Source & Attribution

- **Title**: C\*-algebraic Gauss-Lucas Theorem and C\*-algebraic Sendov's Conjecture
- **Author**: K. Mahesh Krishna (Statistics and Mathematics Unit, Indian Statistical Institute, Bangalore Centre)
- **Copyright**: Copyright © 2022 K. Mahesh Krishna (retained under the Creative Commons license below)
- **Source**: [https://arxiv.org/abs/2203.06916](https://arxiv.org/abs/2203.06916) (`arXiv:2203.06916v1`, compiled source `SENDOV.tex`, submitted 2022-03-14, record updated 2026-04-03); published in *Vestnik KRAUNC, Fiziko-Matematicheskie Nauki*, 2026, Vol. 54, No. 1, pp. 56–63, DOI: `10.26117/2079-6641-2026-54-1-56-63`
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties of any kind (see Section 5 of the [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2203_06916.lean`, `Papers/arxiv_2203_06916/*.lean`, and `Papers/arxiv_2203_06916/README.md`) is an AI-generated adapted work translating the definitions, theorems, conjectures, and proofs of the source preprint into machine-checked Lean 4, supplemented with intended-domain witnesses, a coordinatewise transfer on finite-dimensional commutative $C^*$-algebras, and a formal degree-$3$ counterexample refuting Conjectures 2.4 and 2.5 over $C([0, 1], \mathbb{C})$. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Compiled TeX scope**: Covers every compiled definition, theorem, and conjecture in `SENDOV.tex` (lines 1–222, strictly ignoring the `%`-commented draft variant on lines 174–178).
- **Conjecture status & conditional results**:
  - Classical Sendov's conjecture (Conjecture 1.1) is imported as the canonical open-problem predicate `Polynomial.SendovConjecture` (`PaperLib.Analysis.Complex.SendovConjecture`).
  - The $C^*$-algebraic Gauss–Lucas theorem (Theorem 2.2) and the degree-$2$ $C^*$-algebraic Sendov theorem (Theorem 2.6, in arbitrary noncommutative unital ordered $C^*$-algebras) are proved unconditionally.
  - Both $C^*$-algebraic Sendov conjectures (Conjecture 2.4 and Conjecture 2.5) are **disproved** at degree $n = 3$ over the unital commutative $C^*$-algebra $C([0, 1], \mathbb{C})$ (which has dense unit group); see `## Formalization Notes`.
  - On finite-dimensional commutative $C^*$-algebras $\mathbb{C}^{\iota}$, both $C^*$-algebraic Sendov conjectures are proved conditional on `Polynomial.SendovConjecture` (or fixed-degree `Polynomial.SendovConjectureAt n`).

## Section-to-Module Mapping

Umbrella module: `Papers.arxiv_2203_06916` ([`Papers/arxiv_2203_06916.lean`](Papers/arxiv_2203_06916/)).

| Source (`SENDOV.tex`) | Module | Main declarations |
|:--- |:--- |:--- |
| §1, Conjecture 1.1 | `PaperLib.Analysis.Complex.SendovConjecture` | `Polynomial.SendovConjectureAt`, `Polynomial.SendovConjecture`, `Polynomial.sendovConjecture_iff_prod_X_sub_C`, `Polynomial.sendovConjectureAt_two` |
| §2, Dense unit groups (Robertson background) | `PaperLib.Analysis.BanachAlgebra.DenseUnits`, `PaperLib.Analysis.BanachAlgebra.ComplexStableRank` | `Ring.hasTopStableRankOne_complex`, `Ring.hasTopStableRankOne_pi_complex`, `Ring.hasTopStableRankOne_continuousMap_Icc_complex`, `Ring.hasTopStableRankOne_continuousMap_unitInterval_complex` |
| §2, Definition 2.1, well-definedness | [`Papers/arxiv_2203_06916/Defs.lean`](Papers/arxiv_2203_06916/Defs.lean) | `Papers.arxiv_2203_06916.HasCStarDerivAt`, `Papers.arxiv_2203_06916.CStarDifferentiableAt`, `Papers.arxiv_2203_06916.cstarDeriv`, `Papers.arxiv_2203_06916.HasCStarDerivAt.unique`, `Papers.arxiv_2203_06916.HasCStarDerivAt.polynomial_eval`, `Papers.arxiv_2203_06916.cstarDeriv_polynomial_eval` |
| §2, Definition 2.3, noncommutative products (Conjecture 2.5), convex combinations (Theorem 2.2, Equation (1)) | [`Papers/arxiv_2203_06916/Defs.lean`](Papers/arxiv_2203_06916/Defs.lean) | `Papers.arxiv_2203_06916.cstarClosedDisc`, `Papers.arxiv_2203_06916.mem_cstarClosedDisc_one_iff_norm_le_one`, `Papers.arxiv_2203_06916.convex_cstarClosedDisc_one`, `Papers.arxiv_2203_06916.noncommRootProd`, `Papers.arxiv_2203_06916.noncommRootProdDeriv`, `Papers.arxiv_2203_06916.IsPosConvexComb` |
| §2, Theorem 2.2 ($C^*$-algebraic Gauss–Lucas Theorem, Equations (1)–(2)) | [`Papers/arxiv_2203_06916/GaussLucas.lean`](Papers/arxiv_2203_06916/GaussLucas.lean) | `Papers.arxiv_2203_06916.unitShiftSet`, `Papers.arxiv_2203_06916.cstarCritSet`, `Papers.arxiv_2203_06916.ringInverse_prod_mul_derivative_eq_sum`, `Papers.arxiv_2203_06916.sum_ringInverse_mul_star_sub_eq_zero`, `Papers.arxiv_2203_06916.gaussLucasWeightSum`, `Papers.arxiv_2203_06916.isStrictlyPositive_gaussLucasWeightSum`, `Papers.arxiv_2203_06916.cstar_gauss_lucas_weights`, `Papers.arxiv_2203_06916.cstar_gauss_lucas`, `Papers.arxiv_2203_06916.cstar_gauss_lucas_witness_complex`, `Papers.arxiv_2203_06916.cstar_gauss_lucas_witness_continuousMap_unitInterval` |
| §2, Conjectures 2.4 and 2.5, Theorem 2.6 (degree-$2$), $\mathbb{C}^{\iota}$ transfer & $C([0,1], \mathbb{C})$ refutation | [`Papers/arxiv_2203_06916/Sendov.lean`](Papers/arxiv_2203_06916/Sendov.lean) | `Papers.arxiv_2203_06916.CommCStarSendovConjecture`, `Papers.arxiv_2203_06916.CStarSendovConjecture`, `Papers.arxiv_2203_06916.cstar_sendov_degree_two`, `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two`, `Papers.arxiv_2203_06916.commCStarSendovConjectureAt_two`, `Papers.arxiv_2203_06916.cstarSendovConjectureAt_two_cstarMatrix`, `Papers.arxiv_2203_06916.commCStarSendovConjecture_pi_complex_of_sendovConjecture`, `Papers.arxiv_2203_06916.not_cstarSendovConjectureAt_three_continuousMap_unitInterval`, `Papers.arxiv_2203_06916.not_commCStarSendovConjectureAt_three_continuousMap_unitInterval` |
