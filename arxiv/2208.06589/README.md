# $X$-convexity and Applications of Quasi-$X$-Convex Functions (`arXiv:2208.06589`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sections 2–5 of Musavvir Ali and Ehtesham Akhter,
*"$X$-convexity and Applications of Quasi-$X$-Convex Functions"* (`arXiv:2208.06589`, dated
2022-08-13), checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero `sorry`s.

## Source & Attribution

- **Title**: *$X$-convexity and Applications of Quasi-$X$-Convex Functions*
- **Authors**: Musavvir Ali, Ehtesham Akhter
- **Copyright**: Copyright © 2022 the authors (retained under the Creative Commons Attribution 4.0
  International license)
- **Source**: [arXiv:2208.06589](https://arxiv.org/abs/2208.06589) (`https://arxiv.org/abs/2208.06589`,
  `arXiv:2208.06589v1`, dated 2022-08-13; compiled source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  `https://creativecommons.org/licenses/by/4.0/` (legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: This formalization and accompanying documentation are provided
  without warranties of any kind (see Section 5 of `CC BY 4.0`,
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2208_06589.lean` and
  `Papers/arxiv_2208_06589/*.lean`) and companion `README.md` are an AI-generated
  formalization adapted from the source preprint, translating its mathematical definitions,
  theorems, and proofs into Lean 4 and documenting statement repairs and counterexamples under
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Coverage**: All formalizable mathematical definitions, examples, remarks, propositions, and
  theorems in Sections 2–5 of `main.tex` (`arXiv:2208.06589v1`,
  dated 2022-08-13) are formalized in `namespace Papers.arxiv_2208_06589` over real vector
  spaces, topological vector spaces, and real normed spaces (not restricted to finite dimensions
  where infinite-dimensional spaces work identically, and generalizing `ℝ^p` to `ι → ℝ`).
- **Statement repairs and counterexamples**: Eight compiled source discrepancies (concerning
  quantifier order in Definitions 3.1/3.3/3.6, the strict $X$-convexity right-hand side in
  Definition 3.3(b), Example 3.8's numerical witness, Example 3.10's non-$X$-convexity claim,
  Remark 3.5, omitted $X$-convexity of $\phi$ in Theorems 4.2 and 4.4, the conclusion of Theorem
  4.9, and omitted neighborhood reachability in Theorems 5.3–5.7) are formalized with both
  compiling counterexamples and repaired statements; see `## Formalization Notes` below.
- **Shared multiobjective infrastructure**: Section 5 cone-difference definitions are proved
  equivalent to `Multiobjective.IsEfficient`, `Multiobjective.IsLocallyEfficient`,
  `Multiobjective.IsWeaklyEfficient`, and `Multiobjective.IsLocallyWeaklyEfficient` from
  `PaperLib.Optimization.Multiobjective.LocalCriticality` and
  `PaperLib.Optimization.Multiobjective.Basic`.

## Formalization Notes

All notes below concern the compiled LaTeX source `main.tex`
(`arXiv:2208.06589v1`, dated 2022-08-13). Numbering follows the LaTeX counters declared in
`main.tex` (a shared `[theorem]` counter for `theorem`, `proposition`, `definition`, and `example`,
and a separate `[remark]` counter). Each source-statement discrepancy noted below includes a
compiling counterexample on standard mathematical carriers together with the repaired formal
statement.

1. **Quantifier order in Definitions 3.1, 3.3, and 3.6 (`main.tex:140-190`, `arXiv:2208.06589v1`)**:
   Definitions 3.1, 3.3, and 3.6 place `∃ g : M → ℝ^n` inside `∀ r, t ∈ M, ∀ δ ∈ [0, 1]`. Under
   that inner quantifier order, choosing a constant map `g(_) = m₀ - δ(r - t)` makes every nonempty
   set and every real-valued function on a nonempty set trivially $X$-convex
   (`Papers.arxiv_2208_06589.forall_nonempty_isLiteralInnerXConvexSet`,
   `Papers.arxiv_2208_06589.forall_nonempty_isLiteralInnerXConvexFunOn`), whereas the paper's
   examples and Sections 4–5 fix a single map `g` globally on `M` (for instance `{0, 2} ⊆ ℝ` and
   `x ↦ -x^2` fail fixed-`g` $X$-convexity in `Papers.arxiv_2208_06589.not_isXConvexSet_pair`
   and `Papers.arxiv_2208_06589.not_isXConvexFunOn_neg_sq`). All formal definitions in
   `Defs.lean` take `g : E → E` as a fixed map.
2. **Strict $X$-convexity right-hand side in Definition 3.3(b) (`main.tex:158`, `arXiv:2208.06589v1`)**:
   Definition 3.3(b) prints `φ(δ(r - t) + g(t)) < δ φ(t) + (1 - δ) φ(t)` (which simplifies to
   `φ(δ(r - t) + g(t)) < φ(t)`), failing on `Example 3.5` and on `φ(x) = x^2` with `g = id`
   (`Papers.arxiv_2208_06589.not_isLiteralStrictXConvexFunOn_example35`,
   `Papers.arxiv_2208_06589.not_isLiteralStrictXConvexFunOn_sq`). `IsStrictlyXConvexFunOn`
   uses the intended right-hand side `δ * φ r + (1 - δ) * φ t`, under which `Example 3.5` is
   verified (`Papers.arxiv_2208_06589.isStrictlyXConvexFunOn_example35`).
3. **Numerical witness in Example 3.8 (`main.tex:202`, `arXiv:2208.06589v1`)**:
   Example 3.8 (`φ(r) = α + ⌊r⌋` on `(-∞, -1/50] ∪ [-1/100, 0]`, `g(t) = t - 1/50`) cites
   `δ = 0.502, r = -1.5, t = -2.5` as violating $X$-convexity, whereas at `δ = 0.502` one gets
   `α - 3 ≤ α - 2.498` (`Papers.arxiv_2208_06589.example38_paper_witness_fails`). The
   conclusion that `φ` is not $X$-convex remains true and is verified at `δ = 3/5`
   (`Papers.arxiv_2208_06589.not_isXConvexFunOn_example38`).
4. **Non-$X$-convexity claim in Example 3.10 (`main.tex:223`, `arXiv:2208.06589v1`)**:
   Example 3.10 defines `φ(0) = 2` and `φ(r) = 1` for `r ≠ 0` on `M = [0, 2] ∪ [5, ∞)` with
   `g(t) = t + 5`, and states that `φ` is not $X$-convex. Because `r, t ≥ 0` implies
   `δ(r - t) + t + 5 ≥ 5 > 0`, `φ(δ(r - t) + g(t)) = 1 ≤ δ φ(r) + (1 - δ) φ(t)` everywhere on `M`,
   so `φ` is in fact $X$-convex w.r.t. `g` (`Papers.arxiv_2208_06589.isXConvexFunOn_example310`).
5. **Strict quasi-$X$-convexity vs. quasi-$X$-convexity in Remark 3.5 (`main.tex:228`, `arXiv:2208.06589v1`)**:
   Remark 3.5 asserts that every strictly quasi-$X$-convex function is quasi-$X$-convex. When
   `g(t) ≠ t`, the cases `r = t` or `δ ∈ {0, 1}` are unconstrained by strict quasi-$X$-convexity,
   refuted on `M = [0, ∞)` with `g(t) = t + 1`
   (`Papers.arxiv_2208_06589.isStrictlyQuasiXConvexFunOn_remark35Counterex`,
   `Papers.arxiv_2208_06589.not_isQuasiXConvexFunOn_remark35Counterex`), and repaired under the
   boundary conditions `φ(g(t)) ≤ φ(t)` and `φ(r - t + g(t)) ≤ max(φ(r), φ(t))`
   (`Papers.arxiv_2208_06589.IsStrictlyQuasiXConvexFunOn.isQuasiXConvexFunOn_of_boundary`).
6. **$X$-convexity of `φ` and nonempty level sets in Theorems 4.2, 4.4, and 4.6 (`main.tex:252,296,343`, `arXiv:2208.06589v1`)**:
   Theorems 4.2 and 4.4 omit the hypothesis that `φ` is $X$-convex w.r.t. `g` in their statements
   even though both proofs immediately apply it (`main.tex:254,300`); without that hypothesis both
   literal statements fail (`Papers.arxiv_2208_06589.not_isXConvexFunOn_comp_without_isXConvexFunOn`,
   `Papers.arxiv_2208_06589.not_isXConvexSet_lowerLevelSet_without_isXConvexFunOn`), and the
   repaired statements are proved in `Properties.lean` (`IsXConvexFunOn.comp_monotoneOn_convexOn`,
   `IsXConvexFunOn.isXConvexClosedOn_lowerLevelSet`, `IsXConvexFunOn.isXConvexSet_lowerLevelSet`).
   Because Definition 3.1 requires an $X$-convex set to be nonempty, `Properties.lean` separates
   unconditional closure (`IsXConvexClosedOn`) from `IsXConvexSet` (assuming nonemptiness of
   `lowerLevelSet M φ η`) in Theorems 4.4 and 4.6.
7. **Conclusion of Theorem 4.9 (`main.tex:384`, `arXiv:2208.06589v1`)**:
   Theorem 4.9 states that `θ ∘ φ` is $X$-convex (whereas the proof at `main.tex:390` concludes
   quasi-$X$-convexity); `φ(x) = min(|x|, 1)` with `θ = g = id` refutes $X$-convexity for every
   map `g'` (`Papers.arxiv_2208_06589.not_isXConvexFunOn_min_abs_id`), and
   `Papers.arxiv_2208_06589.IsQuasiXConvexFunOn.comp_monotoneOn` proves the repaired
   quasi-$X$-convexity conclusion (without needing convexity of `θ`).
8. **Local reachability in Theorems 5.3–5.7 (`main.tex:426-464`, `arXiv:2208.06589v1`)**:
   Theorems 5.3–5.7 omit any condition ensuring `δ(s - r) + g(r)` enters the local-optimality
   neighborhood `N(r)` of `r`. `Papers.arxiv_2208_06589.erratum8_simultaneous_counterexample`
   refutes the unguarded statements simultaneously for `p = 2` on `M = [0, ∞)` with `g(t) = t + 2`,
   and `Multiobjective.lean` proves repaired versions under (a) explicit neighborhood reachability
   (`*_of_reach`), (b) `g r = r` (`*_of_eq_self`), and (c) the Section 4 uniform norm bound
   (`*_of_norm_lt`), together with non-degenerate witnesses in `MultiobjectiveExamples.lean`.
9. **Uniform-norm collapse in Theorems 4.5, 4.7, and 4.10 (`main.tex:309-401`, `arXiv:2208.06589v1`)**:
   Assuming `IsXConvexSet g M` and `∀ s, r ∈ M, ∀ δ ∈ [0, 1], ‖δ(s - r) + g(r) - r‖ < ν` forces
   `g(r) = r` everywhere on `M` (`Papers.arxiv_2208_06589.eqOn_id_of_isXConvexSet_norm_lt`),
   so Theorems 4.5, 4.7, and 4.10 hold verbatim (`uniformNormBound_nontrivial_witness`), while
   `Minimality.lean` also provides sharp local-reachability generalizations allowing `g ≠ id` and
   `g(r) ≠ r` (`Papers.arxiv_2208_06589.reachability_nontrivial_witness`).

## Module Map

Note: `main.tex` shares one section counter across `theorem`,
`proposition`, `definition`, and `example` environments (and a separate counter for `remark`),
yielding compiled numbers `Example 3.2`, `Definition 3.3`, ..., `Example 3.10` and `Theorems
5.3–5.9` (with equation `(5.6)` for the single-objective problem).

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2208_06589/Defs.lean) | Sections 2–3 (`Def. 2.1–2.4`, `Def. 3.1–3.6`, `Ex. 3.2`) | Epigraphs, hypographs, upper/lower level sets, classical convexity bridges, and fixed-map $X$-convex sets and (strictly, semi-strictly, quasi-) $X$-convex / $X$-concave functions |
| [`Examples.lean`](Papers/arxiv_2208_06589/Examples.lean) | Sections 2–3 (`Def. 2.1–Rem. 3.5`) | Affine lines/segments, `g = id` bridges, hierarchy implications, Examples 3.2, 3.4, 3.5, 3.7–3.10, Remark 3.5, and Section 3 counterexamples |
| [`Properties.lean`](Papers/arxiv_2208_06589/Properties.lean) | Section 4 (`Prop. 4.1`, `Thm. 4.2–4.4`, `Thm. 4.6`, `Thm. 4.9`) | Epigraph $X$-convexity, monotone compositions, nonnegative linear combinations, lower level sets, and counterexamples for Theorems 4.2, 4.4, and 4.9 |
| [`Minimality.lean`](Papers/arxiv_2208_06589/Minimality.lean) | Section 4 (`Thm. 4.5`, `Thm. 4.7–4.8`, `Thm. 4.10`) | Minimizer-set $X$-convexity, uniqueness (Theorem 4.8), uniform-norm `g = id` collapse (`Papers.arxiv_2208_06589.eqOn_id_of_isXConvexSet_norm_lt`), local-to-global optimality (Theorems 4.5, 4.7, 4.10), sharp reachability variants, and joint-satisfiability witnesses |
| [`Multiobjective.lean`](Papers/arxiv_2208_06589/Multiobjective.lean) | Section 5 (`Eq. (5.1)–Thm. 5.9`) | Orthant cone Pareto efficiency bridged to `Multiobjective`, repaired Theorems 5.3–5.7 (reachability, fixed-point, uniform norm), and single-objective specialization (Problem (5.6) and Theorems 5.8–5.9) |
| [`MultiobjectiveExamples.lean`](Papers/arxiv_2208_06589/MultiobjectiveExamples.lean) | Section 5 (`Thm. 5.3–5.7`) | Simultaneous `p = 2` counterexample for Theorems 5.3–5.7 (`Papers.arxiv_2208_06589.erratum8_simultaneous_counterexample`) and non-degenerate joint-satisfiability witnesses for Theorems 5.3–5.7 |
| [`../arxiv_2208_06589.lean`](Papers/arxiv_2208_06589/) | Umbrella | Re-exports `Defs`, `Examples`, `Minimality`, `Multiobjective`, `MultiobjectiveExamples`, and `Properties` |

## Building

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2208_06589
```
