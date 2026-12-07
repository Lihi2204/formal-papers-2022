# Formalization of `arXiv:2203.13836` (*Let's reinvent subtraction*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Peter G. Doyle, *Let's reinvent subtraction* (`arXiv:2203.13836v1`,
25 March 2022, compiled source header `Version 240 dated 25 March 2022`), across all compiled
sections (`Matchings`, `Respectful subtraction`, `Subtraction`, `Inclusion-exclusion`,
`Extreme division`, `Mode d'emploi`, and the `Appendix` `gauss 000`).

## Formalization Notes

Formalization notes for Peter G. Doyle, *Let's reinvent subtraction* (`arXiv:2203.13836v1`,
25 March 2022, source header `Version 240 dated 25 March 2022`, compiled text of
`lrs.tex` up to `\end{document}`).

### 1. Extreme monomials vs. singleton boundary points of the Newton polytope (`lrs.tex:521-524`)

- **Compiled source text**: Section 5 (`lrs.tex:521-524`) characterizes an extreme monomial as
  *"having a unique extreme monomial $\omega$ for some linear function on the space of degrees
  (in other words a singleton monomial on the boundary of its Newton polytope)"*.
- **Note**: Lying on the topological boundary (`frontier`) of the Newton polytope with
  coefficient $1$ is strictly weaker than strictly maximizing a real linear functional (equivalently,
  being a vertex / extreme point in `Set.extremePoints ℝ C.newtonPolytope` with coefficient $1$).
  A monomial with multiplicity $1$ can lie in the relative interior of a positive-dimensional
  proper face (hence on the topological boundary `frontier C.newtonPolytope`) without being an
  extreme point, and Proposition 9 (`lrs.tex:581-585`) can fail at such a monomial.
- **Counterexample (`boundaryNonExtremeCounterexample` in [NewtonPolytope.lean](Papers/arxiv_2203_13836/NewtonPolytope.lean))**:
  Let $\sigma = \mathrm{Fin}\,2$, $C = 1 + x^2 + xy + y^2$, $A = B = x + y$, and $\omega = xy$
  (degree $(1, 1)$). Then `C.coeff ω = 1`, `C.newtonPolytope` is the full-dimensional triangle
  $\mathrm{conv}\{(0,0), (2,0), (0,2)\} \subseteq \mathbb{R}^2$ with nonempty interior, and
  `exponentCast ω` lies in `frontier C.newtonPolytope`, yet `exponentCast ω` lies on the open
  segment between $(2,0)$ and $(0,2)$, so `exponentCast ω ∉ C.newtonPolytope.extremePoints ℝ` and
  `¬ IsExtremeMonomial C ω`. Moreover, the degree-preserving involution
  $F : \mathrm{PolyTerm}\,A \times \mathrm{PolyTerm}\,C \simeq \mathrm{PolyTerm}\,A \times \mathrm{PolyTerm}\,C$
  swapping $(x, xy) \leftrightarrow (y, x^2)$ and $(y, xy) \leftrightarrow (x, y^2)$ satisfies
  `¬ IsXDivisible F F.symm (extremeTerm C ω ...)` because $(x, xy) \mapsto (y, x^2)$ and
  $(y, xy) \mapsto (x, y^2)$ trap `xdiv` in an infinite alternating cycle.
- **Formalization**: Both `isExtremeMonomial_iff_coeff_one_and_mem_extremePoints` and Proposition 9
  (`extreme_division_multinomial_prod`, `extreme_division_multinomial_bijections`,
  `extreme_division_multinomial`) in [NewtonPolytope.lean](Papers/arxiv_2203_13836/NewtonPolytope.lean) use the exact
  characterization via strict maximization of a linear functional (equivalently, `C.coeff ω = 1`
  and `exponentCast ω ∈ C.newtonPolytope.extremePoints ℝ`).

*(Note: `lrs.tex:141` contains a typographical slip printing $f^{-1} : A \equiv B$ instead of
$f^{-1} : B \equiv A$; this does not invalidate any mathematical claim and is formalized as
`Equiv.symm : B ≃ A` in [Matchings.lean](Papers/arxiv_2203_13836/Matchings.lean).)*

## Source & Attribution

- **Title**: *Let's reinvent subtraction*
- **Author(s)**: Peter G. Doyle
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2203.13836 (`arXiv:2203.13836v1`, submitted 25 March 2022);
  arXiv math.CO (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including
  its `Formalization Notes` section) are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Verification Scope

All definitions, intermediate constructions, propositions, examples, and the `boundaryNonExtremeCounterexample`
discrepancy note are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s or custom axioms. Commented-out material inside `\begin{comment}...\end{comment}`
in `lrs.tex` is excluded from compiled scope.

## Module Map

- [Papers/arxiv_2203_13836.lean](Papers/arxiv_2203_13836/) — root export importing all paper modules.
- [Matchings.lean](Papers/arxiv_2203_13836/Matchings.lean) — Sections 1–2 (`Matching`, `Respects`, `RespectsLeft`,
  `respectfulSdiff`, `respectfulSdiffLeft`, closure properties, and piecewise formulas).
- [Subtraction.lean](Papers/arxiv_2203_13836/Subtraction.lean) — Section 3 (`subStep`, `subPFun`, `sdiff`, `sdiffLeft`,
  agreement with respectful subtraction, `respectsLeft_sdiff`, characterization
  `f \ (f \ g) = g ↔ g ≪ f`, and three- and four-fold closure laws).
- [InclusionExclusion.lean](Papers/arxiv_2203_13836/InclusionExclusion.lean) — Section 4 (`LowerSum`, `StrictLowerSum`,
  `inclusionExclusionEquiv_of_finite_Iic`, `inclusionExclusionEquiv`, `inclExclBijection`, and
  the mutually recursive partial functions `inclExclFPFun`, `inclExclFBarPFun`, and
  `inclExclRecEquiv` on posets with finite principal lower sets).
- [ExtremeDivision.lean](Papers/arxiv_2203_13836/ExtremeDivision.lean) — Section 5 operational semantics (`XDivF`, `XDivG`,
  `xdivF`, `xdivG`, `xdiv`, `xdivEval`, `IsXDivisible`, `xdivEquiv` when `G = F⁻¹`).
- [GradedXDivisibility.lean](Papers/arxiv_2203_13836/GradedXDivisibility.lean) — Section 5 linear-graded termination and
  bijection theorem (`isXDivisible_of_graded`, `exists_xdiv_bijections_of_graded`).
- [NewtonPolytope.lean](Papers/arxiv_2203_13836/NewtonPolytope.lean) — Section 5 multinomial extreme-division theorem on
  `MvPolynomial.newtonPolytope` (`IsExtremeMonomial`,
  `isExtremeMonomial_iff_coeff_one_and_mem_extremePoints`, `extreme_division_multinomial_prod`,
  `extreme_division_multinomial_bijections`, `extreme_division_multinomial`, and
  `boundaryNonExtremeCounterexample`).
- [BinomialExample.lean](Papers/arxiv_2203_13836/BinomialExample.lean) — Section 6 (`Mode d'emploi`) and Appendix
  (`gauss 000`: `ChooseSep`, `compressPerm`, `binomEquiv`, `flipklEquiv`, `binomF`, `binomG`,
  `binom_isXDivisible`, `followAlgebraMatch`, `followAlgebraMatch_five_two_table`, and
  `followAlgebraMatch_five_two_ne_complementSep`).
- [Formalization Notes](#formalization-notes) — statement discrepancy note and verified counterexample for `lrs.tex:523`.
