# How did Euler solve the equation $xyz(x+y+z) = a$?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seiji Tomita and Oliver Couto, *"How did Euler solve the equation $xyz(x+y+z) = a$?"* (arXiv title: *"Furthur developements regarding Euler equation xyz(x+y+z)=a"*), `arXiv:2209.08157v1` (`math.GM`, 2022).

## Formalization Notes

Formalized source: Seiji Tomita and Oliver Couto, *"How did Euler solve the equation $xyz(x+y+z) = a$?"* (arXiv title: *"Furthur developements regarding Euler equation xyz(x+y+z)=a"*), `arXiv:2209.08157v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Furthur developements regarding Euler equation xyz(x+y+z)=a*
- **Author(s)**: Seiji Tomita, Oliver Couto
- **Copyright**: Copyright © 2022 Seiji Tomita, Oliver Couto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.08157 (`arXiv:2209.08157v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in Sections 1–4 and the Appendix of `arXiv:2209.08157v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing `Mathlib.AlgebraicGeometry.EllipticCurve` for Weierstrass curves and affine group laws together with the Nagell–Lutz theorem over principal ideal domains from `TauCeti`.

## Module Map

| Module | Source correspondence (`main.tex`) | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2209_08157.Defs`](Papers/arxiv_2209_08157/Defs.lean) | Sections 1–4 | Solution predicates `IsEulerThreeSol`, `IsPositiveRatThreeSol`, Euler and Elkies ansatzes, explicit parametric solutions, quartic/Weierstrass curves, and birational maps. |
| [`Papers.arxiv_2209_08157.FourVarDefs`](Papers/arxiv_2209_08157/FourVarDefs.lean) | Appendix | Four-variable solution predicate `IsEulerFourSol`, general and specialized ansatzes, `fourVarParamSol`, quartic curve, and Weierstrass curve `E₃`. |
| [`Papers.arxiv_2209_08157.EulerAlgebra`](Papers/arxiv_2209_08157/EulerAlgebra.lean) | Section 2 (lines 50–125) | Ansatz specialization, equivalence with the cubic and quartic curves, birational equivalence with `E₁`, doubling `2 • P₁` (Euler's 1749 solution), and tripling `3 • P₁`. |
| [`Papers.arxiv_2209_08157.EulerInfinitude`](Papers/arxiv_2209_08157/EulerInfinitude.lean) | Section 2 (lines 61, 115–125) | Nagell–Lutz proof that `P₁` has infinite order over `ℚ` and `ℚ(t)`, yielding infinitely many distinct rational and parametric solutions in Euler's family for arbitrary `a : ℚ`. |
| [`Papers.arxiv_2209_08157.ElkiesAlgebra`](Papers/arxiv_2209_08157/ElkiesAlgebra.lean) | Section 3 (lines 127–203) | Elkies's ansatz, discriminant factorization, specialization to `E₂`, unique determination of the polynomial parametrization `(p, q, r) = (-4a, 0, 12a)`, and doubling `2 • P`. |
| [`Papers.arxiv_2209_08157.ElkiesInfinitude`](Papers/arxiv_2209_08157/ElkiesInfinitude.lean) | Section 3 (lines 137, 185–203) | Nagell–Lutz proof that `P` has infinite order over `ℚ` and `ℚ(s)`, yielding infinitely many distinct rational and parametric solutions in Elkies's family for arbitrary `a : ℚ`. |
| [`Papers.arxiv_2209_08157.FourVarAlgebra`](Papers/arxiv_2209_08157/FourVarAlgebra.lean) | Appendix (lines 333–401) | General four-variable ansatz, discriminant identity, birational equivalence between the quartic and `E₃`, doubling `2 • P`, and verification of `fourVarParamSol`. |
| [`Papers.arxiv_2209_08157.FourVarInfinitude`](Papers/arxiv_2209_08157/FourVarInfinitude.lean) | Appendix (lines 338, 382–401) | Nagell–Lutz proof that `P` has infinite order on `E₃`, yielding infinitely many distinct rational and rational-function solutions to `wxyz(w + x + y + z) = a` for arbitrary `a : ℚ`. |
| [`Papers.arxiv_2209_08157.SolutionTable`](Papers/arxiv_2209_08157/SolutionTable.lean) | Section 4 (lines 207–322) | Verification of all 99 positive rational triples `(x, y, z)` solving `xyz(x + y + z) = a` for `1 ≤ a < 100`. |
