# Wetzel: Formalisation of an Undecidable Problem Linked to the Continuum Hypothesis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Lawrence C. Paulson's paper *"Wetzel: Formalisation of an
Undecidable Problem Linked to the Continuum Hypothesis"* (`arXiv:2205.03159`, based on Erdős's
1964 solution to Wetzel's problem and the exposition in Aigner and Ziegler's *Proofs from THE
BOOK*). Every definition, lemma, proposition, and theorem in the compiled source is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2205_03159`.

## Source & Attribution

- **Title**: *Wetzel: Formalisation of an Undecidable Problem Linked to the Continuum Hypothesis*
- **Author(s)**: Lawrence C Paulson
- **Copyright**: Copyright © 2022 Lawrence C Paulson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03159 (`arXiv:2205.03159v2`); DOI: https://doi.org/10.1007/978-3-031-16681-5_6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A family $F$ of entire analytic functions on $\mathbb{C}$ satisfies *Wetzel's property $P_0$*
(`IsWetzel F`) if for every $z \in \mathbb{C}$, the set of values $\{f(z) : f \in F\}$ is
countable. Erdős proved that every Wetzel family is countable if and only if the Continuum
Hypothesis ($\mathfrak{c} = \aleph_1$) is false:

- **$\neg\mathrm{CH}$ direction (`erdos_wetzel_nonCH`)**: If $\aleph_1 < \mathfrak{c}$, then
  any uncountable family of entire functions contains an $\omega_1$-indexed subfamily whose
  pairwise coincidence sets are each countable (by the identity theorem for analytic functions).
  Their union has cardinality at most $\aleph_1 < |\mathbb{C}|$, yielding a point $z_0 \in
  \mathbb{C}$ where the family takes at least $\aleph_1$ distinct values.
- **$\mathrm{CH}$ direction (`erdos_wetzel_CH`)**: If $\mathfrak{c} = \aleph_1$, enumerating
  $\mathbb{C} = \{\zeta_\alpha : \alpha < \omega_1\}$ allows a transfinite recursion of length
  $\omega_1$ constructing pairwise distinct entire functions $\{f_\beta : \beta < \omega_1\}$
  such that $f_\beta(\zeta_\alpha) \in D = \{p + i q : p, q \in \mathbb{Q}\}$ whenever
  $\alpha < \beta$. At finite stages $f_\gamma$ is constructed as an interpolating polynomial; at
  countably infinite stages it is constructed as a Newton series
  $\sum_{i=0}^\infty \varepsilon_i \prod_{j < i}(z - w_j)$ with recursively calibrated
  coefficients $|\varepsilon_n| < \bigl(n! \prod_{i < n}(1 + |w_i|)\bigr)^{-1}$, converging
  uniformly on every closed unit disk by the Weierstrass $M$-test.
- **Equivalence (`erdos_wetzel`)**: $\mathfrak{c} = \aleph_1 \iff \exists F,\; \mathrm{IsWetzel}(F) \land \neg F.\mathrm{Countable}$.

## Module Layout

- `Papers/arxiv_2205_03159.lean` — Top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2205_03159/ZFCIntegration.lean` — Section 2 (§2.4–§2.5): polymorphic transfinite
  $\in$-recursion on `ZFSet` (`transrec`, `transrec_eq`, `transrec_unique`) and ZFC embeddability
  and smallness (`IsZFEmbeddable`, `IsZFSmallSet`, `IsZFSmall`), closure under `×`, `⊕`, `List`,
  and `→`, smallness of `ℕ`, `ℤ`, `ℚ`, `Bool`, `ℝ`, `ℂ`, non-smallness of `ZFSet`, and
  non-embeddability of `ZFSet → ZFSet`.
- `Papers/arxiv_2205_03159/Defs.lean` — Core definition `IsWetzel`, equivalent formulations of
  the Continuum Hypothesis `𝔠 = ℵ₁` (`2 ^ ℵ₀ = ℵ₁`, `#ℝ = ℵ₁`, `#ℂ = ℵ₁`, no intermediate
  cardinal, universe invariance, `𝔠 ≠ ℵ₁ ↔ ℵ₁ < 𝔠`), and non-degenerate witnesses
  (`isWetzel_monomials`, `infinite_monomials`, `not_isWetzel_consts`).
- `Papers/arxiv_2205_03159/NonCH.lean` — Section 3: countability of coincidence sets of distinct
  entire functions (`countable_eq_of_analyticOnNhd_ne`), contrapositive cardinality lower bound
  (`exists_uncountable_eval_of_uncountable_analytic`), `erdos_wetzel_nonCH`, and
  `erdos_wetzel_of_continuum_ne_aleph_one`.
- `Papers/arxiv_2205_03159/CH.lean` — Section 4: complex rationals `complexRationals`, Newton
  basis polynomials/weights/partial sums (`newtonPoly`, `newtonWeight`, `newtonPartialSum`),
  calibrated coefficients `newtonCoeff`, entire series `newtonSeries` with Weierstrass $M$-test
  uniform convergence (`tendstoUniformlyOn_newtonSeries`), finite and countable-ordinal extension
  lemmas (`exists_poly_interp_avoid_fin`, `exists_entire_extension`), `erdos_wetzel_CH`, and
  Erdős's equivalences (`erdos_wetzel`, `erdos_wetzel_neg_iff`, `erdos_wetzel_lt_iff`).

## Statement Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2205_03159`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §1 Property $P_0$ (`main.tex:56-57`) & §3 `Wetzel` (`main.tex:228-229`) | `IsWetzel`, `isWetzel_iff`, `isWetzel_iff_differentiable` |
| §1 Continuum Hypothesis $\mathfrak{c} = \aleph_1$ (`main.tex:64-67`) | `continuum_eq_aleph_one_iff_two_pow`, `continuum_eq_aleph_one_iff_mk_real`, `continuum_eq_aleph_one_iff_mk_complex`, `continuum_eq_aleph_one_iff_no_intermediate`, `continuum_eq_aleph_one_iff_universe`, `continuum_ne_aleph_one_iff` |
| §2.4 `transrec`, eq. (1) `eqn:transrec` (`main.tex:160-173`) | `restrictZF`, `transrec`, `transrec_eq`, `transrec_unique` |
| §2.5 `embeddable`, `small`, closure & `ℝ`/`ℂ` (`main.tex:178-216`) | `IsZFEmbeddable`, `IsZFSmallSet`, `IsZFSmall`, `isZFSmallSet_iff_small`, `isZFSmall_of_countable`, `isZFEmbeddable_of_isZFSmall`, `isZFEmbeddable_zfSet`, `not_isZFSmall_zfSet`, `isZFEmbeddable_prod`, `isZFEmbeddable_sum`, `isZFEmbeddable_list`, `isZFSmall_prod`, `isZFSmall_sum`, `isZFSmall_list`, `isZFEmbeddable_fun`, `isZFSmall_fun`, `not_isZFEmbeddable_zfSet_fun`, `isZFSmall_real`, `isZFSmall_complex` |
| §3 Countability of $S(\alpha, \beta)$ (`main.tex:263-267`) | `countable_eq_of_analyticOnNhd_ne` |
| §3 Contrapositive value-set lower bound (`main.tex:241-281`) | `exists_uncountable_eval_of_uncountable_analytic` |
| §3 `proposition Erdos_Wetzel_nonCH` (`main.tex:234-237`) | `erdos_wetzel_nonCH`, `erdos_wetzel_of_continuum_ne_aleph_one` |
| §4.1–§4.2 Complex rationals $D$ (`main.tex:292-294, 352-364, 433`) | `complexRationals`, `complexRationals_eq_range`, `countable_complexRationals`, `infinite_complexRationals`, `exists_complexRational_norm_sub_lt`, `dense_complexRationals`, `closure_complexRationals`, `exists_complexRational_mem_ball_ne` |
| §4.1 & §4.3 Newton polynomials, weights, partial sums, `norm_p_bound` (`main.tex:415-418, 466-468`) | `newtonPoly`, `newtonWeight`, `newtonPartialSum`, `norm_newtonPoly_le` |
| §4.1 & §4.3 Calibrated coefficients `coeff`, eq. (5) `eqn:epsilon_bound` (`main.tex:329, 444-448`) | `newtonCoeff`, `norm_newtonCoeff_lt` |
| §4.1 & §4.3 Newton series `hh`, eq. (3) `eqn:f_gamma`, Weierstrass $M$-test, interpolation & diagonalization (`main.tex:311, 318, 454-500`) | `newtonSeries`, `norm_newtonSeries_term_le`, `tendstoUniformlyOn_newtonSeries`, `analyticOnNhd_newtonSeries`, `newtonSeries_apply_mem_complexRationals`, `newtonSeries_apply_ne` |
| §4.3 Finite polynomial case & transfinite step `*` (`main.tex:384-396`) | `exists_poly_interp_avoid_fin`, `exists_entire_extension` |
| §4.2 & §4.4 `proposition Erdos_Wetzel_CH` (`main.tex:345-348, 502-541`) | `erdos_wetzel_CH` |
| §4.4 `theorem Erdos_Wetzel` & Abstract equivalence (`main.tex:43, 546`) | `erdos_wetzel`, `erdos_wetzel_neg_iff`, `erdos_wetzel_lt_iff` |

## Axioms

Note: The Continuum Hypothesis is stated directly using Mathlib's canonical cardinal equation
`Cardinal.continuum.{0} = Cardinal.aleph.{0} 1` (`𝔠 = ℵ₁`, not as a Lean axiom), matching the
source paper's `C_continuum = ℵ1` verbatim. The main equivalence `erdos_wetzel` is proved
unconditionally under standard Lean axioms, and the one-way theorems `erdos_wetzel_CH` and
`erdos_wetzel_nonCH` take `𝔠 = ℵ₁` or `ℵ₁ < 𝔠` as explicit hypotheses.

## Formalization Notes

- **ZFC-in-HOL integration (§2.4–§2.5):** Mathlib provides a native ZFC universe `ZFSet.{u} : Type (u + 1)` with well-founded membership `ZFSet.mem_wf`, ordered pairs `ZFSet.pair`, and small ranges `ZFSet.range`. We formalize Paulson's `transrec` directly via `ZFSet.mem_wf.fix` and model `embeddable`/`small` via universe-polymorphic predicates `IsZFEmbeddable.{u}` and `IsZFSmall.{u}`, proving `IsZFSmall.{u} α ↔ Small.{u} α` and witnessing their genuine separation (`IsZFEmbeddable.{u} ZFSet.{u}`, `¬ IsZFSmall.{u} ZFSet.{u}`, and `¬ IsZFEmbeddable.{u} (ZFSet.{u} → ZFSet.{u})`).
- **Canonical Mathlib carriers for Wetzel's problem (§3–§4):** Entire analyticity is represented via Mathlib's `AnalyticOnNhd ℂ f Set.univ` (proved equivalent to `Differentiable ℂ f`), cardinalities via `Cardinal.continuum` (`𝔠`) and `Cardinal.aleph 1` (`ℵ₁`), and the initial segment below $\omega_1$ via `Ordinal.ToType (ω₁ : Ordinal.{0})`. The identity principle uses `AnalyticOnNhd.eq_of_frequently_eq`, and the Weierstrass $M$-test uses `tendstoUniformlyOn_tsum_nat` and `Complex.differentiableOn_tsum_of_summable_norm`.
- **Minor source prose remark:** In `main.tex:507` and `main.tex:513`, the informal commentary writes $\alpha < \gamma$ where $\omega_1$ is intended; the accompanying Isabelle/HOL formal proof at `main.tex:521-524` uses $\omega_1$ as expected, and our formalization follows the proof with $\omega_1$.
