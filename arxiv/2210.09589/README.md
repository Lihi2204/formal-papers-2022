# The Sparse(st) Optimization Problem: Reformulations, Optimality, Stationarity, and Numerical Results (`arXiv:2210.09589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, and proofs in:

> Christian Kanzow, Alexandra Schwarz, Felix Weiß,
> *The Sparse(st) Optimization Problem: Reformulations, Optimality, Stationarity, and Numerical Results*,
> `arXiv:2210.09589v1` (preprint dated October 6, 2022; arXiv submission October 18, 2022).

## Scope

All definitions, intermediate lemmas, propositions, and theorems in Sections 1–6 of the preprint
are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero custom axioms. Section 7 reports empirical numerical
benchmarks (MATLAB/Python runs on portfolio selection, compressive sensing, and logistic
regression datasets) and contains no mathematical theorems.

## Module Map

- [`Papers/arxiv_2210_09589.lean`](Papers/arxiv_2210_09589/): top-level umbrella importing all
  formalized paper modules.
- [`Papers/arxiv_2210_09589/Defs.lean`](Papers/arxiv_2210_09589/Defs.lean): Euclidean vector operations (`allOnes`,
  `hadamard`, `diagMatrix`), active index sets (`zeroIndexSet`, `activeIneqSet`), formulations
  `(SPO)`, `(MIP)`, `(SPOlin)`, and `(SPOsq)`, Lagrangians $L^{SP}$, $L^{lin}$, $L^{sq}$, and
  identifications with `Optimization.NonlinearProgram`.
- [`Papers/arxiv_2210_09589/Reformulations.lean`](Papers/arxiv_2210_09589/Reformulations.lean): $\ell_0$-norm bounds
  (Lemma 3.1), optimal auxiliary values $y^*_i = 1$ on $I_0(x^*)$ at local minima (Lemma 3.2),
  penalty-parameter independence (Proposition 3.3), equivalence of local minima (Theorem 3.4),
  equivalence of global minima (Theorem 3.5), and cardinality-constrained /
  cardinality-minimization comparisons.
- [`Papers/arxiv_2210_09589/Stationarity.lean`](Papers/arxiv_2210_09589/Stationarity.lean): KKT equivalence and unique
  multiplier formulas (Proposition 4.1), S-stationarity (Definition 4.2), equivalence of
  S-stationary and KKT points (Theorem 4.3), sparse LICQ (`HasSPLICQ`, Definition 4.4),
  and equivalence of LICQ-type conditions (Theorem 4.5).
- [`Papers/arxiv_2210_09589/SecondOrder.lean`](Papers/arxiv_2210_09589/SecondOrder.lean): sparse critical cone and
  critical subspace (Definition 5.1), `SP-SOSC` and `strong SP-SOSC` (Definition 5.2),
  second-order sufficiency conditions (Theorem 5.3),
  and second-order necessity under `SP-LICQ` (Theorem 5.4).
- [`Papers/arxiv_2210_09589/NCPFunctions.lean`](Papers/arxiv_2210_09589/NCPFunctions.lean): NCP-functions (`minNCP`,
  `Complementarity.fischerBurmeister`), local smoothness and directional gradients away from
  `(0, 0)`, Bouligand subdifferential row structure, and general NLP KKT nonsingularity under LICQ
  and strong SOSC.
- [`Papers/arxiv_2210_09589/LagrangeNewton.lean`](Papers/arxiv_2210_09589/LagrangeNewton.lean): full, reduced, and
  complementarity-augmented KKT operators $T$, $T_{red}$, and $T_C$, and full-system
  BD-regularity (Theorem 6.1).
- [`Papers/arxiv_2210_09589/LagrangeNewtonReduced.lean`](Papers/arxiv_2210_09589/LagrangeNewtonReduced.lean): reduced
  KKT BD-regularity equivalence (Theorem 6.2), complementarity-augmented BD-regularity for $T_C$
  (Theorem 6.3), and a concrete two-dimensional joint non-vacuity witness.

Shared nonlinear-programming critical-cone second-order theory promoted to the mathematical library:

- [`PaperLib/Optimization/NonlinearProgramming/CriticalCone.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/CriticalCone.lean):
  critical cone, standard SOSC quadratic growth and strict local optimality without LICQ or strict
  complementarity, inequality-constrained second-order KKT necessity under LICQ, and concrete
  two-dimensional separation witnesses.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *The Sparse(st) Optimization Problem: Reformulations, Optimality, Stationarity, and Numerical Results*
- **Author(s)**: Christian Kanzow, Alexandra Schwarz, Felix Weiß
- **Copyright**: Copyright © 2022 Christian Kanzow, Alexandra Schwarz, Felix Weiß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09589 (`arXiv:2210.09589v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
