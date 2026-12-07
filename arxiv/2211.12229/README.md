# OptiRica: Towards an Efficient Optimizing Horn Solver (`arXiv:2211.12229`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All mathematical definitions, monotonicity/downward-closedness properties, and worked optimization
examples in Hossein Hojjat and Philipp Rümmer, *OptiRica: Towards an Efficient Optimizing Horn
Solver* (`arXiv:2211.12229v1`, EPTCS 373, 2022, pp. 35–43) are formalized with the following
clarifications and modeling choices:

- **Section 3.1, Definition 3 & downward-closedness (`main.tex`, lines 242–244 & 266–267)**:
  `CHC.ParamHornClause` models parameterized constrained Horn clauses over the combined signature
  `Sym ⊕ Par` (`R = R_sym ∪ R_par`), permitting parameter symbols in both clause bodies and clause
  heads. The body-only restriction `ParamHornClause.IsBodyParameterized` is supplied explicitly as a
  hypothesis to `isLowerSet_paramSat`, `isLowerSet_paramUnsat`, `clauseSatLattice`, and
  `clauseUnsatLattice` (with `not_isLowerSet_paramSat_of_headParam` proving that head parameters
  break downward-closedness even under a monotone substitution).
- **Section 3.2, Listing 2 (`main.tex`, line 291)**:
  Listing 2 leaves `withScore([...])` unspecified. In `MaxCHCExample.lean`, `l1` and `l2` are
  parameterized over an arbitrary monotone objective `score : Set (Fin 4) → D`
  (`maximalFeasibleSet_l2_eq`, `optimalSet_l2_eq_of_score`), while `cardScore` (`Nat.card`)
  supplies unit cardinality weights for `optimalSet_l2_eq`.
- **Section 4.1, Figure 3 (`main.tex`, line 471 vs Figure 3 line 423)**:
  In Figure 3, the two shaded maximal feasible intervals in the inverted closed-interval lattice
  are the closed intervals `[2, 3]` and `[4, +∞)`, whereas the accompanying prose on line 471 writes
  the open-parenthesis notation `(2, 3)` alongside `[4, +∞)`. The lattice diagram and substitution
  formula `m_{[l,u]}(filter)` specify closed intervals `[l, u]`, and `SDNRepair.fig3Intervals`
  follows Figure 3 by using the closed interval `[2, 3]`.
- **Section 4.1–4.2, Figure 2 & Implementation (`main.tex`, lines 352–412 & 505–516)**:
  The external 40-clause `NetworkTest.scala` file referenced in the footnote on line 506 (which
  yields 12 minimal link-removal cut sets) is not printed in `.source/main.tex`. Accordingly,
  `SDNRepair.sdnBaseClauses` and `SDNRepair.sdnRepairClauses` model the printed fat-tree topology
  of Figure 2 using 4 ingress clauses, 1 safety property clause, and 19 directional network clauses
  (20 clauses total with `C2` offline and 24 with `C2` online). On this printed topology,
  `SDNRepair.sdnRepairLattice` derives all `6` minimal link-removal cut sets
  (`maximalFeasibleSet_sdnRepairLattice_eq`), of which precisely `2` require disabling a single link
  (`A4–T4` or `C2–A4`: `optimalSet_sdnRepairLattice_eq`).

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
  `Papers/arxiv_2211_12229/*.lean`, together with this `README.md`, are an AI-generated adaptation
  translating and formalizing the mathematical definitions, theorems, and examples from the source
  paper into Lean 4. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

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
| Sections 1 & 3.1 (Least models, MaxCHC, MUS, Def. 3, `ClauseSatLattice`, `ClauseUnsatLattice`) | `Papers/arxiv_2211_12229/HornClauses.lean` | `Papers.arxiv_2211_12229.CHC.HornClause`, `leastModel`, `isSatisfiable_iff_leastModel_queries`, `maxCHCLattice`, `musLattice`, `ParamHornClause`, `ParamHornClause.IsBodyParameterized`, `isLowerSet_paramSat`, `not_isLowerSet_paramSat_of_headParam`, `clauseSatLattice`, `clauseUnsatLattice` |
| Section 3.2 (Listing 2, MaxCHC & MUS example) | `Papers/arxiv_2211_12229/MaxCHCExample.lean` | `Papers.arxiv_2211_12229.MaxCHCExample.l2`, `isSatisfiable_paramClauses_iff`, `maximalFeasibleSet_l2_eq`, `ncard_maximalFeasibleSet_l2`, `optimalSet_l2_eq_of_score`, `optimalSet_l2_eq`, `maximalFeasibleSet_l2Mus_eq` |
| Section 4.1–4.2 (Figures 2–3, Listing 3, SDN repair) | `Papers/arxiv_2211_12229/SDNRepair.lean` | `Papers.arxiv_2211_12229.SDNRepair.portFilterSubst`, `monotone_portFilterSubst`, `isLowerSet_portFilterSat`, `ncard_fig3Intervals_eq_fourteen`, `isSatisfiable_sdn_c2_offline`, `not_isSatisfiable_sdn_c2_online`, `sdnRepairLattice`, `maximalFeasibleSet_sdnRepairLattice_eq`, `optimalSet_sdnRepairLattice_eq`, `latt3`, `optimalSet_latt3_eq`, `ncard_optimalSet_latt3_eq_two` |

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
     clauses (`IsBodyParameterized`) under monotone parameter substitutions, counterexample
     `not_isLowerSet_paramSat_of_headParam` for head parameters, and dual downward-closedness of
     unsatisfiability (`isLowerSet_paramUnsat`) under antitone substitutions.
4. **4-clause MaxCHC and MUS example (`MaxCHCExample.lean`, Section 3.2 / Listing 2)**:
   - Exact satisfiability criterion (`isSatisfiable_paramClauses_iff`): satisfiable iff not all of
     clauses `0`, `2`, `3` are simultaneously active.
   - Exact set of `3` maximal feasible subsets for any monotone `score : Set (Fin 4) → D`
     (`maximalFeasibleSet_l2_eq`, `ncard_maximalFeasibleSet_l2`), general optimality characterization
     (`optimalSet_l2_eq_of_score`), cardinality-weighted specialization (`optimalSet_l2_eq`), and
     uniqueness of the MUS `{0, 2, 3}` on `l2Mus` (`maximalFeasibleSet_l2Mus_eq`).
5. **Software-defined network repair (`SDNRepair.lean`, Section 4 / Figures 2–3 & Listing 3)**:
   - Monotonicity of port-range exclusion `m_I(filter) = (port ∉ I)` on `(Interval α)ᵒᵈ`
     (`monotone_portFilterSubst`), downward-closedness `isLowerSet_portFilterSat`, and exact
     count of `14` intervals in Figure 3 (`ncard_fig3Intervals_eq_fourteen`).
   - Formal verification of pre-maintenance safety with `C2` offline
     (`isSatisfiable_sdn_c2_offline`), safety violation with `C2` online
     (`not_isSatisfiable_sdn_c2_online`), single-link/two-link disabling repairs, and MaxCHC
     classification of all `6` minimal cut sets (`maximalFeasibleSet_sdnRepairLattice_eq`) with
     precisely `2` single-link repairs (`A4–T4` or `C2–A4`: `optimalSet_sdnRepairLattice_eq`).
   - Exact proof that the Listing 3 product optimization lattice `latt3` has precisely `2`
     optimal filter solutions on link `A4–T4` (filtering out destination `H4` or packet type `0`,
     both attaining score `11`: `optimalSet_latt3_eq`, `ncard_optimalSet_latt3_eq_two`).

## Building

```bash
lake build
```
