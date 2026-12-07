# Formalization of `arXiv:2205.03428v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alessandro Podo and Filippo Revello, *"Integer solutions to the
anomaly equations for a class of chiral gauge theories"*, `arXiv:2205.03428v3`
(`https://arxiv.org/abs/2205.03428`), published in *Physical Review D* 106 (2022) 116020
(`https://doi.org/10.1103/PhysRevD.106.116020`).

## Source & Attribution

- **Title**: *Integer solutions to the anomaly equations for a class of chiral gauge theories*
- **Author(s)**: Alessandro Podo, Filippo Revello
- **Copyright**: Copyright © 2022 Alessandro Podo, Filippo Revello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.03428 (`arXiv:2205.03428v3`); DOI: https://doi.org/10.1103/PhysRevD.106.116020; arXiv hep-th (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical derivations in Sections 2, 3, 4, and 5 and
  Appendix A of `integers.tex` (`arXiv:2205.03428v3`), with
  zero `sorry`s:
  - Full compact semisimple unitary representation framework (`𝔤 →ₗ⁅ℝ⁆ LieAlgebra.Unitary.u V`),
    trace-form Dynkin indices (`suFundTraceForm N` giving `T(1) = 0`, `T(N) = T(N̄) = 1`,
    `T(Λ²(N)) = N - 2`, `T(Sym²(N)) = N + 2`, `T(adj(N)) = 2N`), vanishing of mixed semisimple
    traces, and exact equivalence between local gauge + gravitational anomaly cancellation and the
    integer Diophantine system `IsAnomalyCancelled`.
  - Complete classification of integer solutions for `n_f = 2`, complete chiral classification for
    nondegenerate `n_f = 3` (both secant parametrization and tangent-plane ruling lines), general
    `ν = n_f` singular-cubic double-point secant and ruling-line parametrizations with joint
    completeness, Mordell Ch. 7, Theorem 5 (`mordell_conic_bounded`, proved in
    `PaperLib.NumberTheory.QuadraticForm.TernaryDiagonal.Holzer`) and a finite-step decision
    procedure (`hasNontrivialInfinityPoint_eq_true_iff`) for `W = 0` points at infinity, and all
    three Appendix A cases (`SU(3)` `(3, 6, 1)`, `SU(4)` `(4, 1, 6)` infinite family, and `SU(5)`
    `(10, 5, 24)`).
  - Hypercharge mixed-anomaly equations (`U(1)_Y × [U(1)]²` and `U(1) × [U(1)_Y]²`), `n_f = 2`
    classification and uniqueness, and `n_f = 3` quadratic reduction, non-equal-pair condition,
    and exact discriminant squareness criterion.
  - Composite QCD axion models and Peccei–Quinn operator protection: all 11 Table 2 models and all
    7 Table 3 models realized on genuine `𝔰𝔲(3)` / `𝔰𝔲(5)` unitary representations, constructive
    maximal-quality existence for every `ν ≥ 3`, and the `SU(5)_GUT` `(1, 10, 15)` dimension-18
    headline theorem (`su5_1_10_15_exists_quality_18`).

## Formalization Notes

During formalization of `integers.tex` (`arXiv:2205.03428v3`),
five substantive statement discrepancies and five minor typographical misprints were identified;
every substantive discrepancy has both a compiling genuine-representation counterexample in
[`Errata.lean`](Papers/arxiv_2205_03428/Errata.lean) and a sharp repaired theorem verified under standard Lean axioms:

1. **Section 3.2.1 (`integers.tex:258–285`): Tangent-plane ruling lines omitted in the nondegenerate `n_f = 3` secant parametrization**
   - **Discrepancy**: The text states that intersecting `q(x, y, z) = 0` with rational lines
     `y = k x + 1`, `z = ℓ x + 1` through `(0, 1, 1)` produces all other rational points (`W ≠ 0`)
     on the quadric. However, lines lying in the tangent plane at `(0, 1, 1)`, characterized by
     `k d_2 D_{31} + ℓ d_3 D_{12} = 0`, either meet the quadric only at `(0, 1, 1)` or lie
     entirely inside the quadric as rational ruling lines, where the secant formula evaluates to
     `(0, …, 0)` or scales `(0, 1, 1)`.
   - **Counterexample**: [`Papers.arxiv_2205_03428.erratum1_sec321_ruling_counterexample`](Papers/arxiv_2205_03428/Errata.lean)
     constructs a chiral (`p_i + q_i ≠ 0`), finite-chart (`W = -3 ≠ 0`) anomaly-free multiplet for
     `SU(3) × U(1) × SU(5)` with `(5̄, 10, 1)` (`d = (5, 10, 1)`, `T = (1, 3, 0)`,
     `p = (-3, -1, 1)`, `q = (0, 2, 4)`), which satisfies `k = ℓ = 0` and cannot be produced by
     `threeFlavorNondegenSol*` for any `(n, k, ℓ, m) ∈ ℤ⁴`.
   - **Sharp repair**: [`Papers.arxiv_2205_03428.threeFlavorNondegen_affine_completeness`](Papers/arxiv_2205_03428/ThreeFlavor.lean)
     proves completeness away from the tangent plane (`k d_2 D_{31} + ℓ d_3 D_{12} ≠ 0`),
     [`Papers.arxiv_2205_03428.threeFlavorNondegenRulingSolP₁`](Papers/arxiv_2205_03428/ThreeFlavorRuling.lean) (and
     companions) parametrizes the tangent-plane ruling lines (`IsThreeFlavorRulingDir`), and
     [`Papers.arxiv_2205_03428.threeFlavorNondegen_chiral_completeness`](Papers/arxiv_2205_03428/ThreeFlavorRuling.lean)
     establishes joint completeness across both branches.

2. **Section 4.2 (`integers.tex:474`, eq. (50)): Reduced discriminant formula for `n_f = 3` hypercharge existence**
   - **Discrepancy**: Eq. (50) prints the solvability condition
     `√(- d_1 d_2 D_{23} D_{31} (p_3 - q_3) (d_1 D_{23} (p_1 - q_1) + d_2 D_{31} (p_2 - q_2) + d_1 D_{23} (p_3 - q_3))) ∈ ℤ`,
     omitting `d_3 D_{12}` in the prefactor, omitting the squares on `(p_3 - q_3)` and `(p_i - q_i)`,
     and repeating `d_1 D_{23}` instead of `d_3 D_{12}` in the final bracketed term. The exact
     reduced discriminant `B^2 - A C` of lines 465–470 is
     `-d_1 d_2 d_3 D_{12} D_{23} D_{31} (p_3 - q_3)^2 (d_1 D_{23} (p_1 - q_1)^2 + d_2 D_{31} (p_2 - q_2)^2 + d_3 D_{12} (p_3 - q_3)^2)`.
   - **Counterexample**: [`Papers.arxiv_2205_03428.erratum2_sec42_eq46_disc_counterexample`](Papers/arxiv_2205_03428/Errata.lean)
     constructs an anomaly-free `SU(3) × U(1) × SU(4)` multiplet with `(4, 6, 1)` (`d = (4, 6, 1)`,
     `T = (1, 2, 0)`), charges `p = (2, -1, 1)`, `q = (0, 0, -3)` (`d_1 D_{23}^3 + d_2 D_{31}^3 + d_3 D_{12}^3 = -18 ≠ 0`),
     and nontrivial hypercharges `y = (1, 0, 2)`; the printed eq. (50) radicand is `-10368 < 0`
     (not a square in `ℤ`), whereas `hyperchargeThreeFlavorReducedDisc` equals `96^2 = 9216`.
   - **Sharp repair**: [`Papers.arxiv_2205_03428.hypercharge_threeFlavor_disc_iff`](Papers/arxiv_2205_03428/Hypercharge.lean),
     [`Papers.arxiv_2205_03428.hypercharge_threeFlavor_cancelled_disc_iff`](Papers/arxiv_2205_03428/Hypercharge.lean), and
     [`Papers.arxiv_2205_03428.hypercharge_threeFlavor_explicit_nontrivial_solution`](Papers/arxiv_2205_03428/Hypercharge.lean).

3. **Section 5.1, Table 2 (`integers.tex:596–609`): Printed `(k/ℓ)_min` bounds**
   - **Discrepancy**: Table 2 prints `(k/ℓ)_min` values `14/9`, `5/2`, and `10/9` equal to
     `(Δ_PQ^max - 5)(d_2 - d_1)/(3 d_2)`, which guarantee only `Δ(𝒪_1)|_min > Δ_PQ^max - 5`
     (`Δ(𝒪_1) ≥ Δ_PQ^max - 3`) rather than `Δ(𝒪_1) > Δ_PQ^max` (requiring
     `k/ℓ > Δ_PQ^max (d_2 - d_1)/(3 d_2) = 8/3, 15/4, 5/3`) or the nonlocal effective bound
     `Δ(𝒪_1)|_eff > Δ_PQ^max` (requiring
     `k/ℓ > 3 (Δ_PQ^max - 4)(d_2 - d_1)/(5 d_2) = 16/5, 99/20, 11/5`).
   - **Counterexample**: [`Papers.arxiv_2205_03428.erratum3_sec51_table2_kl_counterexample`](Papers/arxiv_2205_03428/Errata.lean)
     exhibits row 3 `SU(3)_c` `(3 ⊕ 1, 3(3 ⊕ 1))` (`d_1 = 4, d_2 = 12, Δ_PQ^max = 12`, printed
     `(k/ℓ)_min = 14/9`) at `(k, ℓ) = (2, 1)` (`2 > 14/9`), yielding chiral anomaly-free charges
     `p = (26, -19)`, `q = (1, 10)` with `IsMinimalSingleInsertionDim p q 12` that admit the
     `SU(3)`-invariant `U(1)`-neutral cross-flavor operator `(ψ_1 χ_2)(ψ_2 χ_1)^2` of dimension
     `9 < 12`.
   - **Sharp repair**: [`Papers.arxiv_2205_03428.twoFlavor_subop_O1_dim_lower_bound`](Papers/arxiv_2205_03428/CompositeAxion.lean)
     proves all three exact inequalities, and
     [`Papers.arxiv_2205_03428.table2_concrete_chiral_multiplets`](Papers/arxiv_2205_03428/CompositeAxion.lean) realizes
     all 11 rows above the true nonlocal thresholds `(16/5, 99/20, 11/5)`.

4. **Section 5.2 (`integers.tex:712–758`): Index-order sign and missing `D_{ν-1, ν}` factor**
   - **Discrepancy**:
     - *(a) Bézout parametrization (`integers.tex:712, 717, 722, 723`)*: Prints
       `D_{ν, ν-1} x + D_{ν, 1} y = E_ν` and uses `D_{ν, ν-1} = -D_{ν-1, ν}` in `[κ_1 : κ_{ν-1} : κ_ν]`
       and `[κ_i : κ_{ν-1} : κ_ν]`, which conflicts with lines 701–705.
     - *(b) Reduced generic-operator neutrality (`integers.tex:744, 758`)*: Eliminating `p_ν + q_ν`
       and `ℓ_{ν-1} + m_{ν-1}` from line 736 gives
       `∑_{i=1}^{ν-2} J_i(κ)(ℓ_i + m_i) + D_{ν-1, ν} d_ν ∑_{i=1}^ν ε_i ℓ_i = 0`; line 744 and
       line 758 omit `D_{ν-1, ν}` on `d_ν ∑_{i=1}^ν ε_i ℓ_i`.
   - **Counterexamples**: [`Papers.arxiv_2205_03428.erratum4a_sec52_bezout_counterexample`](Papers/arxiv_2205_03428/Errata.lean)
     (`ν = 4` `SU(5)` model `(1, 5̄, 10, 15)` yielding `300 ≠ 0` in line 701) and
     [`Papers.arxiv_2205_03428.erratum4b_sec52_kep_counterexample`](Papers/arxiv_2205_03428/Errata.lean) (`ν = 3`
     `SU(5)_GUT` model `(1, 5̄, 10)` yielding `160 ≠ 0` vs `0` in line 744).
   - **Sharp repairs**: [`Papers.arxiv_2205_03428.generalPQBezoutKappa`](Papers/arxiv_2205_03428/GeneralQuality.lean),
     [`Papers.arxiv_2205_03428.general_pq_bezout_sound`](Papers/arxiv_2205_03428/GeneralQuality.lean),
     [`Papers.arxiv_2205_03428.general_pq_bezout_complete`](Papers/arxiv_2205_03428/GeneralQuality.lean),
     [`Papers.arxiv_2205_03428.generalSol_generic_neutral_iff`](Papers/arxiv_2205_03428/GeneralQuality.lean),
     [`Papers.arxiv_2205_03428.exists_max_quality_charge_assignment`](Papers/arxiv_2205_03428/GeneralQuality.lean), and
     [`Papers.arxiv_2205_03428.exists_max_quality_with_single_insertion_bound`](Papers/arxiv_2205_03428/GeneralQuality.lean).

5. **Sections 3.2.2 & 3.3 (`integers.tex:333, 350, 366`): Ruling-line and non-constant vectorlike locus (`A_1 = 0`)**
   - **Discrepancy**: Sections 3.2.2 and 3.3 state that `[k_1 : k_2] = [A_2 : -A_1]` (`generalSolP` /
     `generalSolQ`) recovers all remaining rational points on `generalCubicForm = 0` and that
     vectorlike solutions arise when `A_1 = 0`. For `ν ≥ 3`, whenever `A_1 = 0`, `generalSolP` and
     `generalSolQ` collapse to constant multiples of `Π_0` (`p_i = -q_i` independent of `i`),
     missing both chiral solutions on rational ruling lines (`A_1 = A_2 = 0`,
     `∑ d_i (p_i^2 - q_i^2) = 0`) and non-constant vectorlike assignments (`p_i = -q_i` with
     `p_i ≠ p_j`).
   - **Counterexample**: [`Papers.arxiv_2205_03428.erratum5_sec322_sec33_ruling_counterexample`](Papers/arxiv_2205_03428/Errata.lean)
     exhibits both a chiral `SU(3)` `(3, 3, 3)` solution `p = (2, -1, 1)`, `q = (1, -1, -2)` and a
     non-constant vectorlike solution `p_vl = (1, -1, 0)`, `q_vl = (-1, 1, 0)` unreachable by
     `generalSolP` / `generalSolQ`, and realizes both via `generalRulingSolP` / `generalRulingSolQ`.
   - **Sharp repair**: [`Papers.arxiv_2205_03428.generalSol_weighted_sq_diff_ne_zero`](Papers/arxiv_2205_03428/GeneralFlavor.lean),
     [`Papers.arxiv_2205_03428.generalRulingSolP`](Papers/arxiv_2205_03428/GeneralFlavor.lean), and
     [`Papers.arxiv_2205_03428.general_param_completeness`](Papers/arxiv_2205_03428/GeneralFlavor.lean).

6. **Minor typographical misprints in `integers.tex`**:
   - Section 3.2.2 (`integers.tex:328`) and Section 3.3 (`integers.tex:382`): `ℓ_1^3 + m_1^3`
     (second summand) and `ℓ_3^3` correspond to `ℓ_2^3 + m_2^3` and `ℓ_ν^3`
     ([`Papers.arxiv_2205_03428.generalCubicForm_line_expansion`](Papers/arxiv_2205_03428/GeneralFlavor.lean)).
   - Section 4.2 (`integers.tex:439`): `(p_3 + q_2)` is a misprint for `(p_3 + q_3)`.
   - Section 4.2 (`integers.tex:464`, Footnote 6): `p_i + q_i = 0` is a misprint for `p_i - q_i = 0`
     (pure-sum solutions `q_i = p_i`, characterized by `d_1 D_{23}^3 + d_2 D_{31}^3 + d_3 D_{12}^3 = 0`
     in [`Papers.arxiv_2205_03428.hypercharge_threeFlavor_no_equal_pq_iff`](Papers/arxiv_2205_03428/Hypercharge.lean)).
   - Section 5.1, Table 2 (`integers.tex:603`): row 8 (`SU(5)_GUT`, `5 ⊕ m 1`,
     `2(5 ⊕ m 1)`) prints `3 + m` and `2(3 + m)` in the `d_1, d_2` columns for `5 + m` and
     `2(5 + m)` ([`Papers.arxiv_2205_03428.table2_concrete_rep_dims`](Papers/arxiv_2205_03428/CompositeAxion.lean)).
   - Section 5.2 (`integers.tex:701–705`): `k_i` is printed for `κ_i`.

## Section-to-Module Mapping

| Paper section (`integers.tex`) | Module | Key declarations |
| --- | --- | --- |
| Root export barrel | [`arxiv_2205_03428.lean`](Papers/arxiv_2205_03428/Umbrella.lean) | Re-exports all formalized modules |
| Sec. 2 | [`AnomalySystem.lean`](Papers/arxiv_2205_03428/AnomalySystem.lean) | `UnitaryRep`, `repDim`, `HasDynkinIndex`, `trace_rep_eq_zero_of_isSemisimple`, `ChiralMultiplet`, `IsGaugeAnomalyFree`, `isGaugeAnomalyFree_iff_isAnomalyCancelled`, `suFundTraceForm` |
| Sec. 2 / Sec. 5 / App. A reps | [`ConcreteReps.lean`](Papers/arxiv_2205_03428/ConcreteReps.lean) | `suAntisymRep` (`Λ²(N)`), `suSymRep` (`Sym²(N)`), dimensions and Dynkin indices |
| Sec. 2 / Sec. 5 / App. A adj | [`AdjointRep.lean`](Papers/arxiv_2205_03428/AdjointRep.lean) | `AdjointIdx`, `suAdjointRep` (`adj(N)`), `hasDynkinIndex_suAdjointRep` (`T = 2N`) |
| Sec. 3.1 (`n_f = 2`) | [`TwoFlavor.lean`](Papers/arxiv_2205_03428/TwoFlavor.lean) | `twoFlavor_linear_compat`, `twoFlavor_equal_dim_classification`, `twoFlavor_conic_reduction`, `twoFlavorSolP₁`, `twoFlavor_classification` |
| Sec. 3.2 (`n_f = 3` nondegen) | [`ThreeFlavor.lean`](Papers/arxiv_2205_03428/ThreeFlavor.lean) | `dynkinDet`, `threeFlavor_quadric_reduction`, `threeFlavorNondegen_affine_completeness`, `tangentPlane_not_in_threeFlavorNondegenSol` |
| Sec. 3.2.1 (ruling lines) | [`ThreeFlavorRuling.lean`](Papers/arxiv_2205_03428/ThreeFlavorRuling.lean) | `IsThreeFlavorRulingDir`, `threeFlavorNondegenRulingSolP₁`, `threeFlavorNondegen_chiral_completeness` |
| Sec. 3.2.2 & Sec. 3.3 (`ν ≥ 2`) | [`GeneralFlavor.lean`](Papers/arxiv_2205_03428/GeneralFlavor.lean) | `generalCubicForm`, `generalCubicForm_doublePoint`, `generalSolP`, `generalSol_weighted_sq_diff_ne_zero`, `generalRulingSolP`, `isAnomalyCancelled_generalSol`, `general_param_completeness` |
| Sec. 3.2.1 (`W = 0`) & App. A | [`PointsAtInfinity.lean`](Papers/arxiv_2205_03428/PointsAtInfinity.lean) | `threeFlavorInfinityConic`, `threeFlavor_W0_iff_anomalyCancelled`, `mordell_conic_bounded`, `hasNontrivialInfinityPoint_eq_true_iff`, `su3_case1_no_nontrivial_solution`, `su4Case2_sound`, `su4Case2_complete`, `su4Case2_infinite_primitive_chiral_solutions`, `su5_case3_no_nontrivial_solution` |
| Sec. 4 (`U(1)_Y` hypercharge) | [`Hypercharge.lean`](Papers/arxiv_2205_03428/Hypercharge.lean) | `IsHyperchargeAnomalyFree`, `hypercharge_twoFlavor_equal_dim_iff`, `hypercharge_twoFlavor_distinct_dim_vanishing`, `hyperchargeThreeFlavorReducedDisc`, `hypercharge_threeFlavor_cancelled_disc_iff`, `hypercharge_threeFlavor_explicit_nontrivial_solution` |
| Sec. 5.1 & 5.2 (Tables 2 & 3) | [`CompositeAxion.lean`](Papers/arxiv_2205_03428/CompositeAxion.lean) | `nonlocalEffDim`, `IsMinimalSingleInsertionDim`, `twoFlavor_local_min_dim`, `twoFlavor_subop_O1_dim_lower_bound`, `table2_concrete_chiral_multiplets`, `threeFlavor_pq_bezout_complete`, `table3_all_rows_verified` |
| Sec. 5.2 (`ν ≥ 3` quality) | [`GeneralQuality.lean`](Papers/arxiv_2205_03428/GeneralQuality.lean) | `generalPQBezoutKappa`, `general_pq_bezout_complete`, `IsGenericOperatorNeutral`, `generalSol_generic_neutral_iff`, `exists_max_quality_charge_assignment`, `exists_max_quality_with_single_insertion_bound` |
| Sec. 5.2 (Table 3 & dim 18) | [`Table3Models.lean`](Papers/arxiv_2205_03428/Table3Models.lean) | `table3_concrete_chiral_multiplets`, `su5_1_10_15_exists_quality_18` |
| Discrepancy counterexamples & repairs | [`Errata.lean`](Papers/arxiv_2205_03428/Errata.lean) | `erratum1_sec321_ruling_counterexample`, `erratum2_sec42_eq46_disc_counterexample`, `erratum3_sec51_table2_kl_counterexample`, `erratum4a_sec52_bezout_counterexample`, `erratum4b_sec52_kep_counterexample`, `erratum5_sec322_sec33_ruling_counterexample` |
