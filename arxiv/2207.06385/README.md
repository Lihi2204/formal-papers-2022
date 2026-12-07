# Unit Reducible Fields and Perfect Unary Forms (`arXiv:2207.06385v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alar Leibak, Christian Porter, and Cong Ling, *"Unit Reducible Fields and Perfect Unary Forms"*, proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Unit Reducible Fields and Perfect Unary Forms*
- **Author(s)**: Alar Leibak, Christian Porter, Cong Ling
- **Copyright**: Copyright © 2022 Alar Leibak, Christian Porter, Cong Ling (arXiv preprint; published version © 2024, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.06385v2 (`arXiv:2207.06385v2`, 2022; later published in *Journal de Théorie des Nombres de Bordeaux*, 2024, DOI: https://doi.org/10.5802/jtnb.1267)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `main.tex` (`arXiv:2207.06385v2`, 2022; 987 compiled lines; text after `\end{document}` excluded; no figures).
- **Discrepancies & Repairs**: Four compiled statements in the source manuscript require side conditions or sign adjustments (`Theorem 3`, `Lemma 8`, `Lemma 10`, and the Appendix Corollary). All four are formally refuted on genuine number-field carriers in [`Errata.lean`](Papers/arxiv_2207_06385/Errata.lean) and proved in repaired form alongside the literal Section 3 Minkowski bound (`Theorem 12`); see [Formalization Notes](#formalization-notes) for full details.

## Module Map

| Module | Contents & Main Declarations |
| :--- | :--- |
| [`Papers/arxiv_2207_06385.lean`](Papers/arxiv_2207_06385/) | Top-level public export module |
| [`UnaryForms.lean`](Papers/arxiv_2207_06385/UnaryForms.lean) | Trace forms `unaryTrace`, `unaryMin`, `minimalVectors`, reduction domain `IsReducedUnary`, `reductionDomain`, unit reducibility `IsUnitReducible` (`isUnitReducible_iff_isLeast`, `isUnitReducible_iff_isReducedUnary`, `isUnitReducible_rat`) |
| [`PerfectForms.lean`](Papers/arxiv_2207_06385/PerfectForms.lean) | `IsPerfectUnary`, `isPerfectUnary_tfae`, `UnaryHomothetyEquiv`, `PerfectUnaryClass`, `perfectUnaryClassCount`, `homothetyInvariant`, convex-combination minima (`unaryMin_convex_comb`, `minimalVectors_convex_comb`) |
| [`VoronoiDescent.lean`](Papers/arxiv_2207_06385/VoronoiDescent.lean) | Reduced rational binary quadratic form lower bounds (`bqr_le_eval`, `bqr_eval_eq_a_iff`) and Ryshkov descent (`ryshkov_step`, `exists_isPerfectUnary_min_eq_subset`) |
| [`QuadraticReduction.lean`](Papers/arxiv_2207_06385/QuadraticReduction.lean) | Real quadratic fundamental unit and reduction domain (`Lemma 4`, `isReducedUnary_iff_fundamental_quadratic`, `isReducedUnary_iff_ratio_bounds`) |
| [`QuadraticCriteria.lean`](Papers/arxiv_2207_06385/QuadraticCriteria.lean) | Real quadratic class-count criteria (`quadratic_perfectUnaryClassCount_eq_one_iff_isUnitReducible`, `quadratic_perfectUnaryClassCount_eq_two_of_two_forms`) |
| [`RealQuadratic.lean`](Papers/arxiv_2207_06385/RealQuadratic.lean) | Unit-reducibility classification `IsTypeT1to4`, `Theorem 5`, `Lemma 6`, and `Theorem 1` (`isUnitReducible_iff_isTypeT1to4`, `isReducedUnary_iff_tanh_regulator`, `thm1_perfectUnaryClassCount_eq_one_iff`) |
| [`RichaudDegert.lean`](Papers/arxiv_2207_06385/RichaudDegert.lean) | Richaud–Degert real quadratic classification and `Theorem 2` (`thm2_perfectUnaryClassCount_eq_two`, `thm2_perfectUnaryClassCount_eq_two_of_mod_four_ne_one`) |
| [`GeneralFields.lean`](Papers/arxiv_2207_06385/GeneralFields.lean) | `Lemma 9` (`covolume_le_successiveMin_last_pow`), repaired `Lemma 10` (`closure_union_neg_one_eq_top_of_isReductionSet`), `Lemma 11` (`exists_finite_isNonRedundantReductionSet`, `exists_mem_reductionDomain_trace_eq_of_isNonRedundantReductionSet`), `not_isUnitReducible_of_sharp_minkowski_bound` |
| [`MinkowskiLiteral.lean`](Papers/arxiv_2207_06385/MinkowskiLiteral.lean) | Complete proof of the literal Section 3 Minkowski non-unit-reducibility bound (`Theorem 12`) for all degrees $n \ge 2$ (`not_isUnitReducible_of_minkowski_bound`) |
| [`SimplestCubic.lean`](Papers/arxiv_2207_06385/SimplestCubic.lean) | Simplest cubic fields `simplestCubicPoly`, cyclic Galois automorphism `simplestCubicAut`, extreme rays `rayR1`–`rayS3`, hexagonal conic decomposition, repaired `Lemma 8` (`isReducedUnary_iff_simplestCubic`), `Theorem 7` (`isUnitReducible_of_adjoin_eq_top`) |
| [`SimplestCubicPerfect.lean`](Papers/arxiv_2207_06385/SimplestCubicPerfect.lean) | Exact minima/minimal vectors of rays, Voronoï facet vectors `facetPsi1`–`facetPsi5`, neighbour identities (`appendix_voronoi_neighbours`), repaired `Theorem 3` (`thm3_perfectUnaryClassCount_eq_two`), repaired Appendix Corollary (`appendix_corollary_minimalVectors_subset_units`) |
| [`Errata.lean`](Papers/arxiv_2207_06385/Errata.lean) | Genuine-carrier counterexamples (`errata_thm3_monogenic_simplestCubic_classCount_ne_two`, `errata_lm4_three_inequalities_insufficient`, `errata_lm3_closure_ne_top_without_neg_one`, `errata_appendix_corollary_non_monogenic`) |

## Formalization Notes

This section records statement discrepancies observed when formalizing compiled sections of Alar Leibak, Christian Porter, and Cong Ling, *"Unit Reducible Fields and Perfect Unary Forms"* (`main.tex`, `arXiv:2207.06385v2`, 2022; published version DOI `10.5802/jtnb.1267`, 2024), together with compiling counterexamples on genuine number-field carriers in [`Errata.lean`](Papers/arxiv_2207_06385/Errata.lean) (verified under standard Lean axioms).

---

### 1. Theorem 3 (`main.tex`, Section 1, lines 109–111)

- **Compiled statement**: Let $K$ be the totally real cubic number field with defining polynomial $f(x) = x^3 - t x^2 - (t + 3) x - 1$, where $t \ge 0$. Then $n_K = 2$ if the ring of integers $\mathcal{O}_K$ is monogenic.
- **Discrepancy**: Being monogenic as a number field ($\mathcal{O}_K = \mathbb{Z}[\alpha]$ for *some* integer $\alpha$, i.e. `TauCeti.NumberField.IsMonogenic K`) does not imply $\mathcal{O}_K = \mathbb{Z}[\theta_t]$ for the simplest cubic root $\theta_t$, even when $t \ge 0$; see Kashio–Sekigawa (2021) [Corollary 1.4]. Without $\mathcal{O}_K = \mathbb{Z}[\theta_t]$, a monogenic simplest cubic field can have $n_K \ge 3$ (and indeed fails to be unit reducible).
- **Counterexample (`errata_thm3_monogenic_simplestCubic_classCount_ne_two` in `Errata.lean`)**:
  Let $K = \mathbb{Q}(\alpha)$ be defined by the irreducible cubic $P(x) = x^3 - 174 x^2 - 9487 x - 113999$, whose discriminant is $7823209 = 2797^2$ ($2797$ prime). Since $|\Delta_K| > 2$ and $\mathrm{discr}(P) = [\mathcal{O}_K : \mathbb{Z}[\alpha]]^2 \Delta_K$, we have $\mathcal{O}_K = \mathbb{Z}[\alpha]$, so $K$ is monogenic (`IsMonogenic K`). Moreover, $\theta = 478 + 21 \alpha \in \mathcal{O}_K$ is a root of $x^3 - 5088 x^2 - 5091 x - 1$ ($t = 5088 \ge 0$), so $K$ is a monogenic simplest cubic field with $t \ge 0$. Yet $K$ admits three perfect unary forms with pairwise distinct homothety invariants $\mu(f_i)^3 / \mathrm{Nm}(f_i)$:
  1. $f_0 = \frac{1}{21} r_1 = 535339561 + 21031881 \alpha - 106890 \alpha^2$ ($\mu = 2797$, $\mathrm{Nm} = 2797$, invariant $7823209$),
  2. $f_1 = \frac{1}{441} s_1 = 68224 + 348 \alpha - 3 \alpha^2$ ($\mu = 5594$, $\mathrm{Nm} = 7823209$, invariant $22376$),
  3. $f_2 = 85043630077 + 3341108402 \alpha - 16980463 \alpha^2$ ($\mu = 676874$, $\mathrm{Nm} = 114539602969$, invariant $2707496$),
  so `perfectUnaryClassCount K ≠ 2`.
- **Repaired formalization (`SimplestCubicPerfect.lean`)**: `thm3_perfectUnaryClassCount_eq_two` and `thm3_perfectUnaryClassCount_eq_two_of_nonneg` prove `perfectUnaryClassCount K = 2` under the hypothesis `Algebra.adjoin ℤ {θ} = ⊤` ($\mathcal{O}_K = \mathbb{Z}[\theta_t]$), valid for all $t \in \mathbb{Z}$. (Similarly, Section 2.2 on unit reducibility holds under `Algebra.adjoin ℤ {θ} = ⊤`, as proved in `isUnitReducible_of_adjoin_eq_top`.)

---

### 2. Lemma 8 (`main.tex`, Section 2.2, lines 406–412)

- **Compiled statement**: Assuming $\mathcal{O}_K = \mathbb{Z}[\theta_t]$ ($t \ge 0$), Lemma 8 states that $a \in \mathcal{F}_K$ if and only if the three inequalities $\mathrm{Tr}_{K/\mathbb{Q}}(a) \le \mathrm{Tr}_{K/\mathbb{Q}}(a\,\sigma_2^i(\theta_t)^2)$ ($i \in \{0, 1, 2\}$) hold, whereas the proof in lines 476–481 actually requires both $\sigma_2^i(\theta_t)^2$ and the inverse squares $\sigma_2^i(\theta_t)^{-2}$.
- **Discrepancy**: The three forward-unit inequalities alone do not force $a \in \mathcal{F}_K$.
- **Counterexample (`errata_lm4_three_inequalities_insufficient` in `Errata.lean`)**:
  In the monogenic simplest cubic field at $t = 1$ ($\Delta_K = 169 = 13^2$, $\mathcal{O}_K = \mathbb{Z}[\theta_1]$), taking $y = -4 - 4\theta_1 - 4\sigma_2(\theta_1)$ and $a = y^2 = 64 + 32\theta_1 + 48\sigma_2(\theta_1) \in K_{>>0}$ gives
  $\mathrm{Tr}(a\theta_1^2) - \mathrm{Tr}(a) = 336 \ge 0$,
  $\mathrm{Tr}(a\sigma_2(\theta_1)^2) - \mathrm{Tr}(a) = 1168 \ge 0$, and
  $\mathrm{Tr}(a\sigma_2^2(\theta_1)^2) - \mathrm{Tr}(a) = 128 \ge 0$,
  yet $\mathrm{Tr}(a\sigma_2(\theta_1)^{-2}) - \mathrm{Tr}(a) = -112 < 0$, so `¬ IsReducedUnary a`.
- **Repaired formalization (`SimplestCubic.lean`)**: `isReducedUnary_iff_simplestCubic` establishes the six-inequality characterization using both $\sigma_2^i(\theta_t)^2$ and $\sigma_2^i(\theta_t)^{-2}$ for all $t \ge -1$ when `Algebra.adjoin ℤ {θ} = ⊤`.

---

### 3. Lemma 10 (`main.tex`, Section 3, lines 569–574)

- **Compiled statement**: Let $U_K$ denote the set of units defining non-redundant boundaries of $\mathcal{F}_K$. Then the multiplicative group generated by $U_K$ is the entire unit group $\mathcal{O}_K^\times$.
- **Discrepancy**: Because the trace condition $\mathrm{Tr}_{K/\mathbb{Q}}(a) \le \mathrm{Tr}_{K/\mathbb{Q}}(a u^2)$ depends only on $u^2$, every minimal non-redundant reduction set $U_K$ can consist entirely of units that are positive under a chosen real embedding, so $-1$ need not belong to $\langle U_K \rangle$. (In the paper's proof, replacing a unit $v \notin \langle U_K \rangle$ minimizes $\mathrm{Tr}(v^2 u^2)$, which only controls $v^2$ or $v$ up to $\pm 1$.)
- **Counterexample (`errata_lm3_closure_ne_top_without_neg_one` in `Errata.lean`)**:
  In $K = \mathbb{Q}(\sqrt{3})$, the set $U = \{2 + \sqrt{3},\, 2 - \sqrt{3}\}$ satisfies `IsNonRedundantReductionSet K U`, yet under the embedding sending $\sqrt{3} \mapsto \sqrt{3} > 0$, both $2 + \sqrt{3} > 0$ and $2 - \sqrt{3} > 0$, so $-1 \notin \mathrm{closure}(U)$ and `Subgroup.closure U ≠ ⊤`.
- **Repaired formalization (`GeneralFields.lean`)**: `closure_union_neg_one_eq_top_of_isReductionSet` proves `Subgroup.closure (U ∪ {-1}) = ⊤` for every reduction set $U$, which suffices identically in the rest of Section 3.

---

### 4. Appendix Corollary (`main.tex`, lines 982–986)

- **Compiled statement**: Let $K = \mathbb{Q}(\theta_t)$ be a simplest cubic field. If $a x^2$ is a positive definite unary quadratic form over $K$, then $\mathcal{M}(a) \subset \mathbb{Z}[\theta_t]^\times$.
- **Discrepancy**: As in Theorem 3, the conclusion requires the hypothesis $\mathcal{O}_K = \mathbb{Z}[\theta_t]$ omitted in the Appendix statement. Without it, a totally positive unary form over $K$ can have minimal vectors outside $\mathbb{Z}[\theta_t]$ and even non-unit minimal vectors in $\mathcal{O}_K$.
- **Counterexample (`errata_appendix_corollary_non_monogenic` in `Errata.lean`)**:
  In the $t = 5088$ monogenic simplest cubic field $K = \mathbb{Q}(\alpha)$ from Section 1, the form $f_1 = \frac{1}{441} s_1 \in K_{>>0}$ has minimal vector $x = 23 + \alpha \in \mathcal{M}(f_1)$ with $\mathrm{Nm}_{K/\mathbb{Q}}(x) = 11$, so `¬ IsUnit x` and `x ∉ Algebra.adjoin ℤ {θ}`.
- **Repaired formalization (`SimplestCubicPerfect.lean`)**: `appendix_corollary_minimalVectors_subset_units` proves that when `Algebra.adjoin ℤ {θ} = ⊤` ($\mathcal{O}_K = \mathbb{Z}[\theta_t]$, for any $t \in \mathbb{Z}$), every minimal vector $x \in \mathcal{M}(a)$ of any $a \in K_{>>0}$ is a unit in $\mathcal{O}_K$.

---

### 5. Additional Minor Typographical Notes (Non-Blocking)

In the proof of Theorem 12 (Section 3 Minkowski theorem, `main.tex:596`), dividing $2\,\mathrm{Tr}(a_i) > n (2 + \dots)^{1/n} \mathrm{Nm}(a_i)^{1/n}$ by $2$ directly yields the factor $2(n\pi / 8)^n$ on the right-hand side (`not_isUnitReducible_of_sharp_minkowski_bound` in `GeneralFields.lean`); nevertheless, the stated bound $(n\pi / 4)^n / \Gamma(n/2 + 1)^2$ itself is true for every totally real field of degree $n \ge 2$ and is proved unconditionally in `not_isUnitReducible_of_minkowski_bound` in [`MinkowskiLiteral.lean`](Papers/arxiv_2207_06385/MinkowskiLiteral.lean). Minor index typos in the Appendix facet equations (`main.tex:823, 915, 919–921`) are corrected in the definitions and proofs of `SimplestCubicPerfect.lean`.
