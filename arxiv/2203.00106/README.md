# Touching multifunctions on a Hilbert space (`arXiv:2203.00106`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Stephen Simons, *Touching multifunctions
on a Hilbert space* (`arXiv:2203.00106`).

## Formalization Notes

Compiled source audited: `main.tex` (lines 1–416 up to
`\end{document}`, Stephen Simons, *Touching multifunctions on a Hilbert space*, `arXiv:2203.00106`,
`2022-02-28`; note that `arxiv_metadata.json` is not present in the staged source directory, so no
`vN` revision suffix is recorded locally).

None.

## Source & Attribution

- **Title**: *Touching multifunctions on a Hilbert space*
- **Author**: Stephen Simons
- **Copyright**: Copyright © 2022 Stephen Simons (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2203.00106> (`arXiv:2203.00106v1`, submitted `2022-02-28`; staged
  at `main.tex` and `SOURCE_LICENSE.txt`.
  Because `arxiv_metadata.json` is not present in the staged source directory, no `vN` revision
  suffix is recorded locally.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is,
  without warranties or representations of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-2203.00106/`, `README.md`,
  `## Formalization Notes`) and [`Papers/arxiv-2203.00106.lean`](Papers/arxiv_2203_00106/) are an AI-generated
  Lean 4 formalization adapted from the source preprint, translating all definitions, cited
  Hilbert-space prerequisites, theorems, lemmas, corollaries, and proofs of the compiled text into
  Lean 4 and adding explicit non-vacuity and hypothesis-sharpness witnesses. No endorsement by or
  affiliation with the original author or copyright holder is implied.

## Formalization Scope

- **Umbrella module**: [`Papers/arxiv-2203.00106.lean`](Papers/arxiv_2203_00106/)
  (`'Papers.arxiv_2203_00106'`, declarations in `namespace Papers.arxiv_2203_00106`).
- **Full compiled coverage**: every formalizable definition, cited fact, lemma, theorem,
  corollary, and remark in the compiled portion of `main.tex`
  (lines 1–416 up to `\end{document}`) is formalized:
  1. **Section 2 (lines 163–323)**: $\mu$-unmonotone operators (`Definition 1`),
     monotonicity of $-Q - \mu \mathrm{Id}_Y$ (`Lemma 2`), Rockafellar's full-domain sum theorem
     (`Fact 3`, proved unconditionally in `PaperLib.Optimization.MonotoneOperator.SumTheorem`),
     scaled Minty surjectivity (`Fact 4`), touching multifunctions (`Definition 5`), the general
     touching theorem (`Theorem 6`), maximal monotonicity of continuous monotone operators
     (`Fact 7`), bounded linear touching (`Corollary 8`), fixed points of $M \circ T$ (`Lemma 9`),
     maximal monotonicity of subdifferentials for $g \in \Gamma_0(Y)$ (`Fact 10`), and the
     subspace conjugate-subdifferential touching corollary (`Corollary 11`, generalized by omitting
     the unused hypothesis $f \in \Gamma_0(X)$).
  2. **Section 3 (lines 325–397)**: the Hilbert-subspace fixed-point and
     subdifferential-minimizer equivalences (`Theorem 13`, including `(qlr)`, `(a)`, and
     `(b)`, together with a companion version for the fixed point, `(qlr)`, and `(a)` without
     assuming $f \in \Gamma_0(X)$), and the remark showing $\langle x, S x \rangle + \frac{1}{2}\|S x\|^2 = 0$
     holds for all $x \in X$ iff $S + \mathrm{Id}_X$ is an isometry (proved on any real inner
     product space without completeness or closedness).
  3. **Non-vacuity & sharpness**: concrete intended-domain witnesses on `EuclideanSpace ℝ (Fin 2)`
     with proper closed subspace $Y = \{x \mid x_1 = 0\}$, non-symmetric unmonotone linear maps,
     reflection-displacement isometries, nonzero fixed/touching points, and boundary counterexamples.

## Module Overview

| Module | Source correspondence | Key Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2203.00106.lean`](Papers/arxiv_2203_00106/) | Umbrella module | Re-exports `Nonlinear` and `HilbertSubspaces` |
| [`Nonlinear.lean`](Papers/arxiv_2203_00106/Nonlinear.lean) | Sec. 2 (`lines 163–323`), Def. 1, Lem. 2, Fact 4, Def. 5, Thm. 6, Cor. 8, Lem. 9, Fact 10, Cor. 11 | `IsMuUnmonotone`, `IsMuUnmonotone.isSetMonotone_neg_sub_smul`, `IsMaximalMonotone.exists_zero_mem_opAdd_smul`, `Touch`, `IsMuUnmonotone.touch_of_isMaximalMonotone`, `touch_ofFun_continuousLinearMap`, `existsUnique_fixedPt_comp_of_isMaximalMonotone`, `isMaximalMonotone_subdifferential_of_inGamma0`, `exists_pair_graph_subdifferential_inter_eq_singleton`, `exists_skewNegative_isMuUnmonotone_and_touch`, `not_isMuUnmonotone_ofFun_id`, `exists_not_touch_of_nontrivial`, `exists_witness_subdifferential_touch` |
| [`HilbertSubspaces.lean`](Papers/arxiv_2203_00106/HilbertSubspaces.lean) | Sec. 3 (`lines 325–397`), Thm. 13 (`BWTh4.10`), Remark (`lines 395–397`) | `subdifferential_fenchelConjugate_comp_unique_fixedPt_and_equiv`, `subdifferential_fenchelConjugate_comp_unique_fixedPt_and_min`, `isometry_add_id_iff_inner_add_half_norm_sq_eq_zero`, `exists_witness_hilbertSubspaces` |
| `PaperLib.Optimization.MonotoneOperator.SumTheorem` | Fact 3 (`SUMS`) | `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ`, `IsMaximalMonotone.opAdd_of_effectiveDomain_eq_univ_right`, `exists_nontrivial_opAdd_effectiveDomain_eq_univ`, `exists_isMaximalMonotone_opAdd_not_isMaximalMonotone_of_inter_nonempty` |

## Verification Commands

```bash
lake build --no-ansi -q PaperLib.Optimization.MonotoneOperator 'Papers.arxiv_2203_00106'
lake exe runLinter --no-build PaperLib.Optimization.MonotoneOperator 'Papers.arxiv_2203_00106'
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Optimization.MonotoneOperator
lake exe axioms --module 'Papers.arxiv_2203_00106'
```
