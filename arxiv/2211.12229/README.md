# OptiRica: Towards an Efficient Optimizing Horn Solver (`arXiv:2211.12229`)

## Formalization Notes

None.

All mathematical definitions, monotonicity/downward-closedness properties, and worked optimization
examples in Hossein Hojjat and Philipp Rümmer, *OptiRica: Towards an Efficient Optimizing Horn
Solver* (`arXiv:2211.12229`, EPTCS 373, 2022, pp. 35–43) formalize faithfully without requiring
statement repairs.

### Minor Notation Notes

- **Section 4.1 (`main.tex`, line 471 vs Figure 3 line 423)**:
  In Figure 3, the two shaded maximal feasible intervals in the inverted
  closed-interval lattice are the closed intervals $[2, 3]$ and $[4, +\infty)$, whereas the
  accompanying prose on line 471 writes the open-parenthesis notation $(2, 3)$ alongside
  $[4, +\infty)$. The lattice diagram and substitution formula $m_{[l, u]}(\mathrm{filter})$
  specify closed intervals $[l, u]$, and our formalization in `SDNRepair.lean` follows the
  closed-interval lattice of Figure 3.

## Source & Attribution

- **Title**: *OptiRica: Towards an Efficient Optimizing Horn Solver*
- **Authors**: Hossein Hojjat, Philipp Rümmer
- **Copyright**: Copyright © 2022 Hossein Hojjat and Philipp Rümmer (retained under the source
  license below).
- **Source**: [https://arxiv.org/abs/2211.12229](https://arxiv.org/abs/2211.12229)
  (`arXiv:2211.12229`, published in EPTCS 373, 2022, pp. 35–43,
  DOI [10.4204/EPTCS.373.4](https://doi.org/10.4204/EPTCS.373.4)).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided "as is" without warranties or
  representations of any kind, as specified in Section 5 of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 formalization modules in
  `Papers/arxiv_2211_12229.lean` and `Papers/arxiv_2211_12229/*.lean`, together with this
  `README.md`, are an AI-generated adaptation translating and formalizing the
  mathematical definitions, theorems, and examples from the source paper into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization models the lattice-based optimization framework, its Constrained Horn Clause
(CHC) instantiation, and the worked optimization case studies from Hojjat and Rümmer
(`arXiv:2211.12229`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and zero `sorry`s.

**Scope note**: The paper is a workshop paper presenting a mathematical optimization-lattice
framework and parameterized-CHC formulation alongside a Scala/Eldarica library prototype. All
mathematical definitions, structural theorems, and concrete optimization problems presented in the
compiled LaTeX source (Definitions 1–3, Example 1 / Listing 1, MaxCHC and MUS duality, Listing 2,
the Figure 3 inverted interval lattice, the Figure 2 SDN topology safety/violation/repair
analysis, and Listing 3 fine-grained destination/type filter optimization) are formalized
faithfully. Executable Scala/Eldarica solver heuristics (randomized lattice walk strategies,
incremental CEGAR internals, and the unprinted 40-clause external `NetworkTest.scala` test file
cited only by URL footnote) are outside the formal mathematical statements of the paper and are
not modeled as Scala code.

## Module Structure & Section Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.2 (Def. 1, Def. 2, combinators) | `Papers/arxiv_2211_12229/OptLattice.lean` | `Papers.arxiv_2211_12229.OptLattice`, `IsMaximalFeasible`, `IsOptimal`, `exists_isOptimal_of_finite`, `maximalFeasibleSet_prod`, `powerset`, `invertedPowerset`, `LabeledOptLattice` |
| Section 2.2 (Example 1, Listing 1) | `Papers/arxiv_2211_12229/SquaresExample.lean` | `Papers.arxiv_2211_12229.SquaresExample.squaresOptLattice`, `maximalFeasibleSet_squaresOptLattice_eq`, `ncard_maximalFeasibleSet_squaresOptLattice`, `optimalSet_squaresOptLattice_eq` |
| Sections 1 & 3.1 (Least models, MaxCHC, MUS, Def. 3, `ClauseSatLattice`, `ClauseUnsatLattice`) | `Papers/arxiv_2211_12229/HornClauses.lean` | `Papers.arxiv_2211_12229.CHC.HornClause`, `leastModel`, `isSatisfiable_iff_leastModel_queries`, `maxCHCLattice`, `musLattice`, `ParamHornClause`, `isLowerSet_paramSat`, `clauseSatLattice`, `clauseUnsatLattice` |
| Section 3.2 (Listing 2, MaxCHC & MUS example) | `Papers/arxiv_2211_12229/MaxCHCExample.lean` | `Papers.arxiv_2211_12229.MaxCHCExample.l2`, `isSatisfiable_paramClauses_iff`, `maximalFeasibleSet_l2_eq`, `ncard_maximalFeasibleSet_l2`, `optimalSet_l2_eq`, `maximalFeasibleSet_l2Mus_eq` |
| Section 4.1–4.2 (Figures 2–3, Listing 3, SDN repair) | `Papers/arxiv_2211_12229/SDNRepair.lean` | `Papers.arxiv_2211_12229.SDNRepair.portFilterSubst`, `monotone_portFilterSubst`, `ncard_fig3Intervals_eq_fourteen`, `isSatisfiable_sdn_c2_offline`, `not_isSatisfiable_sdn_c2_online`, `latt3`, `optimalSet_latt3_eq`, `ncard_optimalSet_latt3_eq_two` |
| Umbrella export | `Papers/arxiv_2211_12229.lean` | Re-exports all five modules above |

## Main Verified Results

1. **Optimization-lattice theory (`OptLattice.lean`)**:
   - Downward closure of feasibility (`OptLattice.feasible_of_le`), upward closure of
     infeasibility (`OptLattice.not_feasible_of_le`), and the antichain property of maximal
     feasible elements (`OptLattice.isAntichain_maximalFeasibleSet`).
   - Existence of dominating maximal feasible elements under `[WellFoundedGT L]` and existence of
     optimal elements on any optimization lattice with finite nonempty feasible set
     (`OptLattice.exists_isOptimal_of_finite`).
   - Upper feasibility bound pruning (`OptLattice.obj_le_of_upper_feasibility_bound`) and
     incomparable-element exploration (`OptLattice.exists_new_isMaximalFeasible_of_not_le`).
   - Product-lattice characterization (`OptLattice.maximalFeasibleSet_prod`) and inverted powerset
     duality identifying maximal feasible elements with inclusion-minimal elements (`Minimal`).
2. **Square-free subset optimization (`SquaresExample.lean`, Example 1 / Listing 1)**:
   - Exact characterization of all `4` maximal feasible subsets of `{0, …, 16}` containing no
     element together with its square (`ncard_maximalFeasibleSet_squaresOptLattice`).
   - Uniqueness of the optimal subset `{2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16}` with
     element sum `128` (`optimalSet_squaresOptLattice_eq`, `setSum_optSol`).
3. **Constrained Horn Clauses and parameterized optimization (`HornClauses.lean`, Section 3.1)**:
   - Existence of Knaster–Tarski least models (`leastModel`) for definite clauses and reduction
     of general CHC satisfiability to query satisfaction in the least model
     (`isSatisfiable_iff_leastModel_queries`).
   - Syntactic downward-closedness of satisfiability (`isLowerSet_paramSat`) for body-parameterized
     clauses under monotone parameter substitutions, and dual downward-closedness of
     unsatisfiability (`isLowerSet_paramUnsat`) under antitone substitutions.
4. **4-clause MaxCHC and MUS example (`MaxCHCExample.lean`, Section 3.2 / Listing 2)**:
   - Exact satisfiability criterion (`isSatisfiable_paramClauses_iff`): satisfiable iff not all of
     clauses `0`, `2`, `3` are simultaneously active.
   - Exact set of `3` maximal feasible subsets corresponding to disabling the first, third, or
     fourth clause (`maximalFeasibleSet_l2_eq`, `ncard_maximalFeasibleSet_l2`), and uniqueness of
     the MUS `{0, 2, 3}` on `l2Mus` (`maximalFeasibleSet_l2Mus_eq`).
5. **Software-defined network repair (`SDNRepair.lean`, Section 4 / Figures 2–3 & Listing 3)**:
   - Monotonicity of port-range exclusion `m_I(filter) = (port ∉ I)` on `(Interval α)ᵒᵈ`
     (`monotone_portFilterSubst`) and exact count of `14` intervals in Figure 3
     (`ncard_fig3Intervals_eq_fourteen`).
   - Formal verification of pre-maintenance safety with `C2` offline
     (`isSatisfiable_sdn_c2_offline`), safety violation with `C2` online
     (`not_isSatisfiable_sdn_c2_online`), and single-link/two-link disabling repairs.
   - Exact proof that the Listing 3 product optimization lattice `latt3` has precisely `2`
     optimal filter solutions on link `A4–T4` (filtering out destination `H4` or packet type `0`,
     both attaining score `11`: `optimalSet_latt3_eq`, `ncard_optimalSet_latt3_eq_two`).

## Building

```bash
lake build
```
