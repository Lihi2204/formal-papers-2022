# Synthesizing Mathematical Identities with E-Graphs (`arXiv:2206.07086`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, soundness invariants, counterexamples, and
integer linear programming (ILP) core-cover theory in Ian Briggs and Pavel Panchekha,
*Synthesizing Mathematical Identities with E-Graphs* (`arXiv:2206.07086`, EGRAPHS '22).

## Source & Attribution

- **Title**: *Synthesizing Mathematical Identities with E-Graphs*
- **Author(s)**: Ian Briggs, Pavel Panchekha
- **Copyright**: Copyright © 2022 Ian Briggs, Pavel Panchekha (rights retained; `\copyrightyear{2022}`)
- **Source**: https://arxiv.org/abs/2206.07086 (`arXiv:2206.07086v1`, DOI `10.1145/3520308.3534506`, EGRAPHS '22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, range-reduction and compound-function identities (`§2`, `§3.2`,
`§4`, `§6`), partial-domain rewrite-rule soundness and unsoundness counterexamples (`§3.1`),
finite e-graph congruence closure, inductive domain-preservation and non-collapse theorems for
equality saturation, and `thefunc` all-enode extraction soundness (`§§3.1–3.2`), Phase-1
abstract-`thefunc` deduplication and definitional-identity criteria (`§§4–5`), and the exact
soundness, completeness, cardinality optimality, exponential age bound, and big-`M` pure linear
integer program equivalence of the Phase-2 age-variable ILP (`§4`) are formalized and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The empirical evaluation counts reported in `§5` (`main.tex:718-752`, Figure 2, running
`egg`/`snake_egg` on 61 FPBench/Herbie benchmarks) are experimental measurements of an external
Python/Rust implementation rather than mathematical theorems and are not formalized.

### Modeling Conventions

- **Strict partial real semantics (`Table 2`, `main.tex:486-496`)**: All operations evaluate into
  `Option ℝ` and return `none` on their invalid domains, avoiding Lean/Mathlib totalization
  defaults. In Table 2 (`main.tex:493`), `\F{log1p}^{-1}(x)` is listed with invalid domain
  `x ≤ -1`; we model `UnaryOp.log1p` as `Real.log (1 + x)` with invalid domain `x ≤ -1`.
  `BinaryOp.atan2 y x` matches Table 2's invalid domain `x = 0` (`main.tex:495`) via the
  standard two-argument arctangent, and `UnaryOp.tan` additionally excludes poles where
  `Real.cos x = 0`.
- **Upstream reuse**: Finite e-graphs reuse `Cslib.DataStructure.DisjointSet.Partition`
  (`CslibFrontier.DataStructure.DisjointSet.Spec`) for union-find equivalence classes and
  component-count termination of congruence closure, alongside `Mathlib` real, trigonometric,
  logarithmic, floor, and finset libraries.

## Module Structure

All declarations live in `namespace Papers.arxiv_2206_07086` and are re-exported by
`Papers/arxiv_2206_07086.lean`.

| Module | Paper sections | Key formalizations |
| :--- | :--- | :--- |
| `Papers/arxiv_2206_07086/Defs.lean` | `§§2–4`, Table 2 | `RangeReduction`, `RangeReduction.comp`, `Expr`, `Expr.evalPartial`, `table2_invalid_domains`, `Expr.composeThefunc`, `Expr.composeThefunc_range_form`, `Pat`, `RewriteRule.IsDomainPreserving`, `RewriteRule.thefuncDefForward_isDomainPreservingFor`, `RewriteRule.thefuncDefBackward_isDomainPreservingFor` |
| `Papers/arxiv_2206_07086/RangeReduction.lean` | `§2` (Table 1), `§3.1`, `§4`, `§6` | `sinNegReduction_satisfies`, `sinModTwoPiReduction_reduces`, `sinSubPiReduction_satisfies`, `sinPiSubReduction_satisfies`, `sin_full_range_reduction`, `tanSubSin_odd`, `tanSubSin_shiftTwoPi`, `shiftTwoPi_comp_self`, `cosDoubleViaTan_eq_cos_two_mul`, `oneSubCosDivSin_odd_and_periodic`, `log_add_one_sub_log_eq`, `hypot_symm_and_even`, `ruleDivMul_isDomainPreserving`, `ruleDivRecip_not_isDomainPreserving`, `unsound_syntactic_zero_eq_one` |
| `Papers/arxiv_2206_07086/EGraph.lean` | `§3.1` | `EGraph` (backed by `Cslib.DataStructure.DisjointSet.Partition`), `EGraph.rebuild`, `EGraph.isCongruent_rebuild`, `EGraph.IsCongruent.equiv_of_represents`, `EGraph.saturation_domain_preservation`, `EGraph.SatRel.exists_best` |
| `Papers/arxiv_2206_07086/Synthesis.lean` | `§3.2` | `EGraph.synthesisCostModel`, `EGraph.extractAllRootENodes_represents`, `EGraph.synthesis_extractAllRootENodes_sound`, `EGraph.synthesis_tanSubSin_nonvacuity` |
| `Papers/arxiv_2206_07086/Deduplication.lean` | `§§4–5` | `abstract_dedup_sound`, `abstract_dedup_tautology`, `abstract_dedup_preserves_satisfied_set`, `abstract_dedup_nonvacuity`, `zero_add_thefunc_universallyEquiv`, `abs_thefunc_not_universallyEquiv`, `shiftTwoPi_compose_and_separate`, `odd_compose_self_universallyEquiv_trivial`, `isDefinitionalOn_of_equiv_thefuncFree`, `isDefinitionalOn_of_sub_eq_zero_entails`, `isDefinitionalOn_of_div_eq_one_entails`, `one_add_cos_definitional`, `sin_div_two_definitional_and_method1_incomplete`, `useful_identities_neither_tautological_nor_definitional` |
| `Papers/arxiv_2206_07086/CoreCoverILP.lean` | `§§4–5` | `Derivable`, `DerivationTree`, `naiveSAT_cyclic_counterexample`, `AgeILPValid`, `ageILP_sound_tree`, `ageILP_self_loop_forces_core`, `ageILP_complete`, `isGeneratingCore_iff_ageILP`, `isMinGeneratingCore_iff_optimalAgeILP`, `exists_optimal_ageILP_solution`, `minLeaves_le_two_pow`, `LinearILPFeasible`, `linearILP_iff_isGeneratingCore`, `pipeline_core_generates_all_identities`, `tanSubSin_ilp_example`, `idempotent_ilp_example`, `involution_omits_trivial_ilp_example`, `pipeline_and_linearILP_nonvacuity` |

## Paper-to-Lean Correspondence

- **Range reduction & reconstruction for `sin(x)` (`§2`, Table 1, `main.tex:288-378`)**:
  `sinNegReduction_satisfies`, `sinNegReduction_reduces`, `sinPeriodReduction_satisfies`,
  `sinModTwoPiReduction_satisfies`, `sinModTwoPiReduction_reduces`,
  `sinSubPiReduction_satisfies`, `sinSubPiReduction_reduces`, `sinPiSubReduction_satisfies`,
  `sinPiSubReduction_reduces`, and `sin_full_range_reduction`.
- **Compound benchmarks (`main.tex:387-389, 504-507, 607-614, 883-908`)**:
  `tanSubSin_odd`, `tanSubSin_add_int_two_pi`, `tanSubSin_shiftTwoPi`, `tanSubSin_shiftFourPi`,
  `shiftTwoPi_comp_self`, `cosDoubleViaTan_eq_cos_two_mul`,
  `cosDoubleViaTan_even_and_periodic`, `oneSubCosDivSin_odd_and_periodic`,
  `log_add_one_sub_log_eq`, and `hypot_symm_and_even`.
- **Partial domains & rewrite soundness (`§3.1`, Table 2, `main.tex:429-497`)**:
  `table2_invalid_domains`, `unsound_syntactic_zero_eq_one` (`0 * (1 / 0)` deriving `0 ≡ 1`),
  `ruleDivRecip_not_isDomainPreserving` (`a / b ⇝ 1 / (b / a)` failing at `a = 0, b = 1`),
  `ruleDivMul_isDomainPreserving` (`a / (b * c) ⇝ (a / b) / c`), and
  `EGraph.saturation_domain_preservation` (inductive domain preservation, absence of
  wholly-undefined terms, root soundness, and non-collapse of distinct constants).
- **E-graph synthesis & all-enode extraction (`§3.2`, `main.tex:499-557`)**:
  `RewriteRule.thefuncDefForward_isDomainPreservingFor`,
  `RewriteRule.thefuncDefBackward_isDomainPreservingFor`, `EGraph.synthesisCostModel`,
  `EGraph.synthesisCostModel_unary_gt_thefunc`, `EGraph.synthesisCostModel_binary_gt_thefunc`,
  `EGraph.extractAllRootENodes_represents`, `EGraph.synthesis_extractAllRootENodes_sound`, and
  `EGraph.synthesis_tanSubSin_nonvacuity`.
- **Phase-1 abstract-`thefunc` deduplication (`§4`, `main.tex:568-604`)**:
  `abstract_dedup_sound`, `abstract_dedup_tautology`,
  `abstract_dedup_preserves_satisfied_set`, `abstract_dedup_nonvacuity`,
  `zero_add_thefunc_universallyEquiv`, `abs_thefunc_not_universallyEquiv`, and
  `abs_identity_iff_nonneg`.
- **Phase-2 composition & age-variable ILP (`§4`, `main.tex:605-695`)**:
  `Expr.composeThefunc_range_form`, `Expr.satisfies_composeThefunc`,
  `shiftTwoPi_compose_and_separate`, `naiveSAT_cyclic_counterexample`,
  `ageILP_sound_tree`, `ageILP_sound`, `ageILP_self_loop_forces_core`, `ageILP_complete`,
  `isGeneratingCore_iff_ageILP`, `isMinGeneratingCore_iff_optimalAgeILP`,
  `exists_optimal_ageILP_solution`, `minLeaves_le_two_pow`, `linearILP_iff_isGeneratingCore`,
  `pipeline_core_generates_all_identities`, `tanSubSin_ilp_example`, `idempotent_ilp_example`,
  `involution_omits_trivial_ilp_example`, and `pipeline_and_linearILP_nonvacuity`.
- **Definitional identities (`§5`, `main.tex:737-803`)**:
  `odd_compose_self_universallyEquiv_trivial`, `isDefinitionalOn_of_equiv_thefuncFree`,
  `isDefinitionalOn_of_sub_eq_zero_entails`, `isDefinitionalOn_of_div_eq_one_entails`,
  `one_add_cos_definitional`, `sin_div_two_definitional_and_method1_incomplete`, and
  `useful_identities_neither_tautological_nor_definitional`.
