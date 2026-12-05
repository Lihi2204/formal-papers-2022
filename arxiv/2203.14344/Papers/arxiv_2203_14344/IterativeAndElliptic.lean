module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. M. Sitnik, "On generalizations of
   discrete and integral Cauchy-Bunyakovskii inequalities by the method of mean values. Some
   applications", arXiv:2203.14344 (v1), https://arxiv.org/abs/2203.14344. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14344.IterativeCB
public import Papers.arxiv_2203_14344.EllipticBounds

/-!
# Iterative Power-Mean Refinement and Complete Elliptic Integral Bounds

This umbrella module re-exports Section 5.3 of S. M. Sitnik's paper `arXiv:2203.14344v1`, split
into two focused submodules proved under standard Lean axioms:

* `Papers.arxiv_2203_14344.IterativeCB`: iterative power-mean Cauchy–Bunyakovskii refinement
  procedure (Theorem 12, , `\eqref{it1}`–`\eqref{it3}`) on s-finite measure spaces
  and on `[a, b]`, pointwise convergence to `√(x * y)`, integral convergence, and the `n = 1`
  counterexample without `g ≤ f`.
* `Papers.arxiv_2203_14344.EllipticBounds`: Jacobi integral, Gauss hypergeometric, asymptotic,
  and AM–GM bounds for `TauCeti.Real.legendreK`, the master rational–radical integral, the
  three-step iterative bounds for `TauCeti.Real.legendreK` (Theorem 13, ), and
  refutations of the misprinted `o(1 - x)` remainder and formulas in `\eqref{Leg2}`–`\eqref{Leg3}`.
-/
