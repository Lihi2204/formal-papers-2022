# Formalization of arXiv:2208.04755 — *Characterisations for uniform amenability*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Jingming Zhu and Jiawen Zhang, *Characterisations for uniform amenability* ([arXiv:2208.04755v2](https://arxiv.org/abs/2208.04755))
- **Source**: `characterisations_for_uniform_amenability_rev.tex`
- **Root umbrella**: `Papers/arxiv_2208_04755.lean` (`Papers.arxiv_2208_04755`)
- **Reused upstream foundations**:
  - `PaperLib.Topology.Coarse.Basic`, `PaperLib.Topology.Coarse.Maps`, `PaperLib.Topology.Coarse.BoundedGeometry`, `PaperLib.Topology.Coarse.Invariance`, `PaperLib.Topology.Coarse.MetricNet` (`CoarseSpace.IsUniformlyLocallyFinite`, `CoarseSpace.IsCoarseEmbedding`, `CoarseSpace.IsCoarseEquiv`, `CoarseSpace.IsCoarselyEquivalent`)
  - `PaperLib.Analysis.CStarAlgebra.UniformRoe` (`Metric.HasBoundedGeometryDiscrete`)
  - `PaperLib.GroupTheory.GeometricGroupTheory.WordMetric` (`Group.wordLength`, `Group.wordDist`, `Group.WithWordDist`)
  - `PaperLib.GroupTheory.FreeGroup.HallSeparability` (`IsFreeGroup.residuallyFinite`), `PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroupProof` (`Group.OsajdaGroup`, `Group.osajdaGroup_fg`, `Group.osajdaGeneratorSet`, `Group.osajdaGroup_not_propertyA_witness`)
  - `TauCeti.GroupTheory.Amenable.Foelner`, `TauCeti.GroupTheory.Amenable.DiscreteFoelner`, `TauCeti.GroupTheory.Amenable.Reiter`, `TauCeti.GroupTheory.Amenable.FreeGroup`
- **Status**: `0` errors, `0` warnings, `0` `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every compiled definition, proposition, lemma, theorem, corollary, and counterexample in the paper is formalized unconditionally.

## Source & Attribution

- **Title**: *Characterisations for uniform amenability*
- **Author(s)**: Jingming Zhu, Jiawen Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2208.04755 (`arXiv:2208.04755v2`); arXiv math.MG (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Coarse Geometry, Word Metrics, Amenability, and Property A (`Defs.lean`, `Preliminaries.lean`)**:
   - Formalizes uniform amenability (`IsUniformlyAmenableFamily`) on `lpUnitNonneg (G i) 2` ($\ell^2(G_i)_{1,+}$), word-metric Følner amenability (`IsWordMetricAmenable`), metric bridges for canonical `CoarseSpace.IsUniformlyLocallyFinite` and `Metric.HasBoundedGeometryDiscrete`, $R$-neighborhoods and $R$-boundaries (`rNeighborhood`, `rBoundary`), $R$-connectedness (`IsRConnected`), metric bridges for canonical `CoarseSpace.IsCoarseEmbedding` and `CoarseSpace.IsCoarseEquiv`, coarse disjoint unions (`IsCoarseDisjointUnion`, `CoarseDisjointUnion`, `isCoarseDisjointUnion_coarseDisjointUnion`), $(\varepsilon, R)$-variation (`HasVariation`), Yu's Property A (`HasPropertyA`), and uniform Property A (`HasUniformPropertyA`).
   - Proves closed-ball growth bounds `(2 * L + 1) ^ ⌊R⌋₊`, uniform local finiteness (`CoarseSpace.IsUniformlyLocallyFinite`) of `Group.WithWordDist S`, Gromov's coarse equivalence (`CoarseSpace.IsCoarseEquiv`, `CoarseSpace.IsCoarselyEquivalent`) between word metrics for distinct finite generating sets, mutual coarse equivalence of coarse disjoint unions, equivalence of bounded geometry of a coarse disjoint union of finite generated groups with uniform generator-set cardinality bounds, the Hulanicki–Reiter and uniform Hulanicki–Reiter equivalences, the Higson–Roe characterization of Property A, unit-radius variation reductions on word metrics, and `IsWordMetricAmenable.hasPropertyA`.
2. **General Characterisations & Quantitative Bounds (`GeneralCase.lean`)**:
   - Proves the level-cut intermediate value lemma (`exists_min_cut_norm_eq`: $\|\min(f, c)\|_2 = \varepsilon$), quantitative $\ell^1$-to-support-cardinality reduction (`exists_support_ncard_le_of_l1_le` with bound $4 M^2 (1 + \varepsilon)^2 / \varepsilon^2$ at tolerance $2\varepsilon$), $2$-connected component translation packing into a ball of radius $4(N' + 2)N'$ (`exists_support_ball_of_support_ncard_le`), the three-way equivalence `uniformAmenability_general_tfae`, and the non-degenerate joint-hypothesis witness `exists_nondegenerate_general_tfae_witness` (using `Multiplicative ℤ` over `ℕ`).
3. **Associated Kernels, Bounded Operators, and Amenable Norm Identity (`AssociatedOperators.lean`)**:
   - Proves the radius-preserving Hulanicki–Reiter / Higson–Roe equivalence on amenable groups (`exists_ball_hulanickiReiter_iff_higsonRoe` for `IsWordMetricAmenable S`, via `exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets`).
   - Constructs the Gram kernel $K_f(x, y) = \langle x \star f, y \star f \rangle_{\ell^2(G)}$ (`associatedKernel`), right convolution `rightConvOp` with Young's inequality (`norm_rightConvOp_le`), and the self-adjoint positive bounded operator `associatedOp` ($T_f = R_f^* R_f$) uniquely extending formal matrix multiplication by $K_f$ on $G \to_0 \mathbb{C}$, proving $\|T_f\| = \|f\|_1^2$ for $[0, 1]$-valued $f \in \ell^1(G)$ on any amenable group (`norm_associatedOp_eq_sq_of_isWordMetricAmenable`).
4. **Amenable-Case Five-Way Equivalence & Coarse Disjoint Unions (`AmenableCase.lean`)**:
   - Proves `uniformAmenability_amenable_tfae` connecting uniform $\ell^1$, associated-operator norm, support-cardinality, uniform amenability, and uniform Property A conditions, deduces `coarseDisjointUnion_finite_groups_tfae` characterizing Property A on a coarse disjoint union of finite generated groups with uniformly bounded generator counts, and verifies the nontrivial cyclic-group sequence witnesses `exists_nondegenerate_coarseDisjointUnion_witness` and `exists_nondegenerate_amenable_tfae_witness`.
5. **Counterexample to the Uniform $\ell^1$-Bounded Higson–Roe Question (`Questions.lean`)**:
   - Refutes ascending trivial-intersection finite-index chains in $\mathbb{F}_2$ (`not_finiteIndex_bot_freeGroup_fin_two`, `not_finiteIndex_of_monotone_iInf_eq_bot`), constructs a decreasing residual filtration of finite-index normal subgroups of $\mathbb{F}_2$ (`exists_residual_filtration_freeGroup_fin_two`) via `IsFreeGroup.residuallyFinite`, verifies `HasUniformL1HigsonRoe` for the sequence of finite quotients $G_n = \mathbb{F}_2 / N_n$ (`hasUniformL1HigsonRoe_residualQuotient`), proves failure of uniform amenability (`not_isUniformlyAmenableFamily_residualQuotient`) and uniform Property A (`not_hasUniformPropertyA_residualQuotient`), constructs an unconditional finitely generated non-Property-A group (`exists_fg_not_hasPropertyA` via `Group.OsajdaGroup` and `Group.osajdaGroup_not_propertyA_witness`), and refutes `UniformL1HigsonRoeQuestion` both in general (`not_uniformL1HigsonRoeQuestion`) and over finite nonempty / singleton index sets (`not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA`, `not_uniformL1HigsonRoeQuestion_finite`, `not_uniformL1HigsonRoeQuestion_singleton`).

## Source-to-Lean Correspondence

| Paper Item (`characterisations_for_uniform_amenability_rev.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 1, Def. 1.1 (, lines 139–141) | `Defs.lean` | `IsUniformlyAmenableFamily`, `isUniformlyAmenableFamily_iff_lpUnitNonneg` |
| Sec. 2.1, Def. 2.1 (, lines 169–178) | `Defs.lean` | `CoarseSpace.IsUniformlyLocallyFinite`, `Metric.HasBoundedGeometryDiscrete`, `isUniformlyLocallyFinite_ofPseudoMetricSpace_iff_encard_le`, `rNeighborhood`, `rBoundary`, `IsRConnected` |
| Sec. 2.1, Def. 2.2 (, lines 181–187) & word metrics (lines 189–194) | `Defs.lean`, `Preliminaries.lean` | `CoarseSpace.IsCoarseEmbedding`, `CoarseSpace.IsCoarseEquiv`, `CoarseSpace.IsCoarselyEquivalent`, `isCoarseEmbedding_ofPseudoMetricSpace_iff_rho`, `isCoarseEquiv_ofPseudoMetricSpace_iff_rho_rNeighborhood`, `ncard_closedBall_withWordDist_le`, `hasBoundedGeometry_withWordDist`, `isCoarseEquivalence_withWordDist_of_finite` |
| Sec. 2.1, Def. 2.3 (, lines 205–213) | `Defs.lean`, `Preliminaries.lean` | `IsCoarseDisjointUnion`, `CoarseDisjointUnion`, `isCoarseDisjointUnion_coarseDisjointUnion`, `IsCoarseDisjointUnion.isCoarselyEquivalent`, `IsCoarseDisjointUnion.hasBoundedGeometry_iff_bdd_ncard` |
| Sec. 2.1, Def. 2.4 (, lines 217–219) | `Defs.lean` | `HasVariation` |
| Sec. 2.2, Def. 2.5 (, lines 228–233) | `Defs.lean`, `AssociatedOperators.lean` | `IsWordMetricAmenable`, `IsWordMetricAmenable.hasFoelnerSets`, `isWordMetricAmenable_iff_hasFoelnerSets` |
| Sec. 2.2, Prop. 2.6 (, lines 253–261) | `Preliminaries.lean` | `isWordMetricAmenable_iff_exists_lpUnitNonneg`, `exists_lpUnitNonneg_gen_iff_wordLength_le` |
| Sec. 2.2, Prop. 2.7 (, lines 266–275) | `Preliminaries.lean` | `isUniformlyAmenableFamily_iff_uniformFoelner` |
| Sec. 2.3, Def. 2.8 (, lines 290–296) | `Defs.lean` | `HasPropertyA`, `hasPropertyA_iff_nonempty_inter` |
| Sec. 2.3, Prop. 2.9 (, lines 307–313) & Rem. 2.10 (, lines 315–320) | `Preliminaries.lean` | `hasPropertyA_iff_exists_higsonRoe`, `exists_higsonRoe_withWordDist_iff_one_variation`, `hasUniformPropertyA_withWordDist_iff_one_variation`, `IsWordMetricAmenable.hasPropertyA` |
| Sec. 2.3, Def. 2.11 (, lines 324–326) | `Defs.lean` | `HasUniformPropertyA` |
| Sec. 3, Thm. 3.1 (, lines 335–344) & Rem. 3.3 (, lines 434–436) | `GeneralCase.lean` | `HasUniformL1HulanickiReiter`, `HasUniformSupportCardHulanickiReiter`, `exists_support_ncard_le_of_l1_le`, `exists_support_ball_of_support_ncard_le`, `uniformAmenability_general_tfae`, `exists_nondegenerate_general_tfae_witness` |
| Sec. 3, Lem. 3.2 (, lines 352–358) | `GeneralCase.lean` | `exists_min_cut_norm_eq` |
| Sec. 3, Lem. 3.4 (, lines 443–461) | `AssociatedOperators.lean` | `exists_ball_hulanickiReiter_iff_higsonRoe`, `exists_ball_hulanickiReiter_iff_higsonRoe_of_hasFoelnerSets` |
| Sec. 3, Def. 3.5 (, lines 468–476) & Def. 3.7 (, lines 526–528) | `AssociatedOperators.lean` | `associatedKernel`, `kernelFormalMul`, `associatedOp`, `existsUnique_associatedOp` |
| Sec. 3, Prop. 3.6 (, lines 480–522) | `AssociatedOperators.lean` | `rightConvOp`, `norm_rightConvOp_le`, `norm_associatedOp_eq_sq_of_hasFoelnerSets`, `norm_associatedOp_eq_sq_of_isWordMetricAmenable` |
| Sec. 3, Thm. 3.8 (, lines 533–545) | `AmenableCase.lean` | `hasUniformL1HulanickiReiter_iff_hasUniformAssociatedOpHulanickiReiter`, `HasUniformAssociatedOpHulanickiReiter.hasUniformSupportCardHulanickiReiter`, `isUniformlyAmenableFamily_iff_hasUniformPropertyA`, `uniformAmenability_amenable_tfae` |
| Sec. 3, Cor. 3.9 (, lines 550–559) | `AmenableCase.lean` | `isWordMetricAmenable_of_finite`, `IsCoarseDisjointUnion.hasPropertyA_iff_hasUniformPropertyA_of_finite`, `coarseDisjointUnion_finite_groups_tfae`, `exists_nondegenerate_amenable_tfae_witness`, `exists_nondegenerate_coarseDisjointUnion_witness` |
| Sec. 4, Ques. 4.1 (, lines 567–569), Ex. 4.2 (, lines 574–576), & finite-$I$ remark (line 578) | `Defs.lean`, `Questions.lean` | `HasUniformL1HigsonRoe`, `UniformL1HigsonRoeQuestion`, `not_finiteIndex_bot_freeGroup_fin_two`, `not_finiteIndex_of_monotone_iInf_eq_bot`, `exists_residual_filtration_freeGroup_fin_two`, `hasUniformL1HigsonRoe_residualQuotient`, `not_hasUniformPropertyA_residualQuotient`, `not_uniformL1HigsonRoeQuestion`, `exists_fg_not_hasPropertyA`, `not_uniformL1HigsonRoeQuestion_of_not_hasPropertyA`, `not_uniformL1HigsonRoeQuestion_finite`, `not_uniformL1HigsonRoeQuestion_singleton` |

## Formalization Notes

- **Inclusion direction of the residual filtration in Example ** (`characterisations_for_uniform_amenability_rev.tex`, lines 574–576, `arXiv:2208.04755v2`): The preprint writes $\{1\} = N_0 \triangleleft N_1 \triangleleft N_2 \triangleleft \cdots$ for a sequence of finite-index normal subgroups of $\mathbb{F}_2$ with trivial intersection. An ascending chain starting at $N_0 = \{1\}$ cannot consist of finite-index subgroups of $\mathbb{F}_2$ (`Papers.arxiv_2208_04755.not_finiteIndex_bot_freeGroup_fin_two`), nor can a monotone sequence satisfy $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$ with $N_0$ of finite index (`Papers.arxiv_2208_04755.not_finiteIndex_of_monotone_iInf_eq_bot`). The intended residual filtration is the descending chain $\mathbb{F}_2 \triangleright N_0 \triangleright N_1 \triangleright N_2 \triangleright \cdots$ (`Antitone N`) with $\bigcap_{n \in \mathbb{N}} N_n = \{1\}$ (`⨅ n, N n = ⊥`), whose existence and negative resolution of Question  are formalized in `Papers.arxiv_2208_04755.exists_residual_filtration_freeGroup_fin_two` and `Papers.arxiv_2208_04755.not_uniformL1HigsonRoeQuestion` (`Questions.lean`).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv_2208_04755/Defs.lean` | 789 |
| `Papers/arxiv_2208_04755/Preliminaries.lean` | 1,414 |
| `Papers/arxiv_2208_04755/GeneralCase.lean` | 1,126 |
| `Papers/arxiv_2208_04755/AssociatedOperators.lean` | 934 |
| `Papers/arxiv_2208_04755/AmenableCase.lean` | 1,035 |
| `Papers/arxiv_2208_04755/Questions.lean` | 997 |
| `Papers/arxiv_2208_04755.lean` | 118 |
| **Total (`Papers/arxiv-2208.04755*`)** | **6,413** |
