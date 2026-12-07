# Absolute Minima of Potentials of a Certain Class of Spherical Designs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergiy Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs* (`arXiv:2212.04594`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

## Source & Attribution

- **Title**: *Absolute Minima of Potentials of a Certain Class of Spherical Designs*
- **Author(s)**: Sergiy Borodachov
- **Copyright**: Copyright © 2022 Sergiy Borodachov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.04594 (`arXiv:2212.04594v1`); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, lemmas, propositions, theorems, and explicit configuration constructions in `main.tex` are formalized inside `namespace Papers.arxiv_2212_04594` and exported by `Papers/arxiv_2212_04594.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General linear-programming framework**: Sections 1–4 and 6–7 (`Defs`, `HermiteBound`, `DesignGegenbauer`, `DotProductDistribution`, `MainTheorems`), including concrete completely monotone potentials (Riesz, Gaussian, logarithmic), Lemma 6.1, Lemma 6.2, Lemma 6.3, Theorem 7.1, Remarks 2.1–2.2 and 4.2, Propositions 7.2–7.3, Theorems 4.3 and 4.5, and minimum-value formulas `(e1)` and `(e2)`.
- **Immediate consequences (Section 5 & Table 4)**: explicit constructions, design-strength proofs, duality lemmas (Lemmas 5.1–5.4), and universal-minimum theorems for all eight rows of Table 4: regular $2m$-gons and $(2m+1)$-gons on $S^1$, regular $d$-simplices on $S^{d-1}$, regular cross-polytopes and hypercubes on $S^{d-1}$ ($d \ge 2$), the $24$-cell and dual $24$-cell on $S^3$, the Schläfli configuration $\overline{\omega}_{27} \subset S^5$, and the McLaughlin configuration $\overline{\omega}_{275} \subset S^{21}$ (constructed explicitly from the Leech lattice in `McLaughlinConfig.lean`, in addition to the general strongly $2$-sharp specialization in `PolytopeConsequences.lean`).
- **Three pairs of mutually dual stiff configurations**:
  - Section 8 (`SymmetrizedSimplex`): Proposition 8.1 (non-stiffness of $\overline{\omega}_{2d+2}$ for even $d \ge 4$), Lemmas 8.2–8.4, and Theorem 8.5 for $\overline{\omega}_{2d+2}$ and $\overline{\omega}_{\kappa(d)}$ on $S^{d-1}$ ($d \ge 3$ odd).
  - Section 9 (`SphereFiveDefs`, `SphereFiveConfigs`): explicit construction of $\overline{\omega}_{27}$, $\overline{\omega}_{54}$, and the normalized $E_6$ root system $\overline{\omega}_{72}$ on $S^5$, Lemmas 9.1–9.2, and Theorem 9.3.
  - Section 10 (`SphereSixDefs`, `SphereSixConfigs`): explicit Walsh–Hadamard isometry $\mathbb{R}^7 \xrightarrow{\sim} \mathcal{H} \subset \mathbb{R}^8$, explicit constructions of the kissing configuration $\overline{\omega}_{56}$ and normalized $E_7$ minimal vectors $\overline{\omega}_{126}$ on $S^6$, Lemmas 10.1–10.2, and Theorem 10.3.

## Module Map

| Module | Source sections / results | Key declarations (`Papers.arxiv_2212_04594.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | Sections 1–4 (Defs 3.1, 4.1, 4.4) | `EuclideanSphere`, `IsPotentialFunction`, `IsCompletelyMonotonePotential`, `rieszPotential`, `gaussianPotential`, `logPotential`, `sphericalPotential`, `minPotential`, `IsUniversalMinimum`, `dotProductSet`, `dualConfig`, `IsSphericalDesignSet`, `IsStiffConfig`, `IsSharpConfig`, `IsStronglySharpConfig` |
| `HermiteBound.lean` | Section 6 (Lemma 6.1) | `endpointHermitePoly`, `hermite_le_of_convexOn_iteratedDeriv`, `hermite_lt_of_strictConvexOn_iteratedDeriv`, `iteratedDeriv_comp_two_sub_two_mul`, `convexOn_iteratedDeriv_comp_two_sub_two_mul_of_even`, `convexOn_iteratedDeriv_comp_two_sub_two_mul_of_odd` |
| `DesignGegenbauer.lean` | Section 2 & Section 7 (Theorem 7.1) | `sphereWeight`, `zerothGegenbauerCoeff`, `gegenbauerRoot`, `isSphericalDesignSet_iff_innerPotential_eq_const`, `isSphericalDesignSet_iff_sum_gegenbauer_eq_zero` |
| `DotProductDistribution.lean` | Remarks 2.1–2.2, 4.2; Lemma 6.2; Props 7.2–7.3 | `card_dotProductSet_eq_of_mem_dualConfig`, `dotProductSet_subset_Ioo_of_isStiffConfig`, `no_antipodal_pair_of_isStronglySharpConfig`, `dualConfig_eq_empty_of_isStronglySharpConfig`, `dotProductSet_eq_gegenbauerRoots_of_isStiffConfig`, `dotProductFreq_eq_lagrangeBasis_of_isStiffConfig`, `not_isStiffConfig_and_isStronglySharpConfig`, `offDiagDotProducts_eq_jacobiZeros_of_isStronglySharpConfig`, `offDiagDotProducts_eq_gegenbauerRoots_of_isSharpConfig_antipodal` |
| `MainTheorems.lean` | Lemma 6.3; Theorems 4.3 & 4.5; `(e1)`, `(e2)` | `innerPotential_le_of_poly_le`, `innerPotential_lt_of_poly_lt`, `sphericalPotential_le_of_isStiffConfig`, `eq_minPotential_iff_mem_dualConfig_of_isStiffConfig`, `isUniversalMinimum_of_isStiffConfig`, `minPotential_eq_sum_gegenbauerRoots_of_isStiffConfig`, `sphericalPotential_le_of_isStronglySharpConfig`, `eq_minPotential_iff_mem_antipodalConfig_of_isStronglySharpConfig`, `isUniversalMinimum_of_isStronglySharpConfig`, `minPotential_eq_sum_jacobiZeros_of_isStronglySharpConfig` |
| `ImmediateConsequences.lean` | Section 5 (Lemma 5.1; Table 4 Rows 1–3) | `regularPolygon`, `dualRegularPolygon`, `dualConfig_regularPolygon_even`, `isStiffConfig_regularPolygon_even`, `isStronglySharpConfig_regularPolygon_odd`, `simplexConfig`, `isStronglySharpConfig_simplexConfig` |
| `PolytopeConsequences.lean` | Section 5 (Lemmas 5.2–5.4; Table 4 Rows 4–8) | `crossPolytope`, `hypercube`, `dualConfig_crossPolytope`, `dualConfig_hypercube`, `cell24`, `dualCell24`, `dualConfig_cell24`, `sphericalPotential_le_of_isStronglySharpConfig_two`, `eq_minPotential_iff_mem_antipodal_of_isStronglySharpConfig_two` |
| `McLaughlinConfig.lean` | Section 5 (Table 4 Row 8: $\overline{\omega}_{275} \subset S^{21}$) | `mclaughlin275`, `card_mclaughlin275`, `offDiagDotProducts_mclaughlin275`, `isSphericalDesignSet_mclaughlin275`, `isStronglySharpConfig_mclaughlin275`, `disjoint_mclaughlin275_antipodal`, `sphericalPotential_le_mclaughlin275`, `eq_minPotential_iff_mem_antipodal_mclaughlin275`, `isUniversalMinimum_mclaughlin275` |
| `SymmetrizedSimplex.lean` | Section 8 (Prop 8.1; Lemmas 8.2–8.4; Thm 8.5) | `exists_regularSphericalSimplex`, `symmSimplex`, `dualSymmSimplex`, `dualConfig_symmSimplex_eq_empty_of_even`, `not_isStiffConfig_symmSimplex_of_even`, `dualConfig_symmSimplex_of_odd`, `isSphericalDesignSet_dualSymmSimplex`, `dualConfig_dualSymmSimplex`, `sphericalPotential_le_symmSimplex`, `eq_minPotential_iff_mem_dualSymmSimplex`, `sphericalPotential_le_dualSymmSimplex`, `eq_minPotential_iff_mem_symmSimplex` |
| `SphereFiveDefs.lean` | Table 4 Row 7 & Section 9 definitions | `schlafli27`, `isStronglySharpConfig_schlafli27`, `sphericalPotential_le_schlafli27`, `eq_minPotential_iff_mem_antipodal_schlafli27`, `symmSchlafli54`, `isSphericalDesignSet_symmSchlafli54`, `e6Roots72` |
| `SphereFiveConfigs.lean` | Section 9 (Lemmas 9.1–9.2; Thm 9.3) | `isSphericalDesignSet_e6Roots72`, `dualConfig_symmSchlafli54`, `dualConfig_e6Roots72`, `sphericalPotential_le_symmSchlafli54`, `eq_minPotential_iff_mem_e6Roots72_symmSchlafli54`, `sphericalPotential_le_e6Roots72`, `eq_minPotential_iff_mem_symmSchlafli54_e6Roots72` |
| `SphereSixDefs.lean` | Section 10 definitions & $\overline{\omega}_{56}$ | `hyperplaneIso`, `sphere6EquivH`, `kissing56`, `isSphericalDesignSet_kissing56`, `isSharpConfig_kissing56`, `e7Roots126` |
| `SphereSixConfigs.lean` | Section 10 (Lemmas 10.1–10.2; Thm 10.3) | `isSphericalDesignSet_e7Roots126`, `dualConfig_kissing56`, `dualConfig_e7Roots126`, `sphericalPotential_le_kissing56`, `eq_minPotential_iff_mem_e7Roots126`, `sphericalPotential_le_e7Roots126`, `eq_minPotential_iff_mem_kissing56` |

## Formalization Notes

See [Formalization Notes](#formalization-notes).

Sergiy Borodachov, *Absolute Minima of Potentials of a Certain Class of Spherical Designs* (`arXiv:2212.04594`, `main.tex`).
