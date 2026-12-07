# Formalization of `arXiv:2205.02477`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Compiled source evaluated: `arXiv-odd-edge-4-magic-new.tex` (`arXiv:2205.02477v1`, lines `1–2448` ending at `\end{document}`). All counterexamples below are verified in Lean 4 on canonical simple-graph and permutation carriers satisfying every standing assumption of the paper.

### 1. Condition `Sc-9` Sign Typo (Definition 10, L606)

- **Source statement**: `Sc-9` in Definition 10 (`L606`) writes $\lvert f(x) - f(y) - f(xy) \rvert = c$ for felicitous-difference / strongly total labelings, whereas `(17*)` (`L439`) and Example 5 `(B)` use $\lvert f(x) + f(y) - f(xy) \rvert = c$.
- **Counterexample (`Papers/arxiv_2205_02477/Errata.lean`)**: `pathGraph_two_stronglyFelicitousDiff_and_not_sc9_printed` shows that `path2StronglyFelicitousWitness` (`![0, 1]` on vertices, `1` on edge `0~1` of `pathGraph 2`) satisfies `IsStronglyTotalLabeling false .felicitousDifference` (`Sp-7` under `(17*)`, `k = 0`, `cMatch = 1`), yet fails the printed `Sc-9` equation $\lvert f(x) - f(y) - f(xy) \rvert = c$ simultaneously for both orientations `(0, 1)` and `(1, 0)` because $\lvert 0 - 1 - 1\rvert = 2 \neq 0 = \lvert 1 - 0 - 1\rvert$.
- **Formalization**: `IsStronglyTotalLabeling` (`Papers/arxiv_2205_02477/Defs.lean`) uses `WMagicEq .felicitousDifference` (`Int.natAbs ((uVal + vVal : ℤ) - eVal) = k`).

### 2. Numerical Example Discrepancies (`Pro-1` L237, Sec 1.5 L350–352)

- **Source statements**:
  1. `Pro-1` (`L237`) lists the vertex labels of $B_{10}$ while omitting `7`, which appears in column `1` (`yVec 0 = 7`) and column `2` (`xVec 1 = 7`) of $T_{code}(B_{10})$ and also in $B_1$ (`topcodeB1_vertexLabels_union_topcodeB10` in `Papers/arxiv_2205_02477/Examples.lean`).
  2. Section 1.5 (`L350–352`) prints `y_5 ↔ x_1` twice where `y_6 ↔ x_1` is intended, and reverses the spine order of $B_2$'s leaf-degree sequence relative to $B_1$ (`complexCatB2_signedLeafDegree_rev`).

### 3. Swapped Pairs in `Matching-3` and `Matching-4` (L925–928)

- **Source statement**: `Matching-3` (`L925`) pairs $\langle h_{setX}, h^*_{setY} \rangle$ as two set-ordered edge-magic total labelings, `Matching-4` (`L927`) pairs $\langle h^*_{setX}, h_{setY} \rangle$ as two set-ordered felicitous-difference total labelings, and both items print $h_{setY}(x_i y_j) + h^*_{setY}(x_i y_j) = q + 1$.
- **Counterexample (`Papers/arxiv_2205_02477/ErrataRLA.lean`)**: On `pathGraph 3` with the set-ordered graceful labeling `![0, 2, 1]` (`pathGraph_three_setOrderedGracefulLabeling`), `path3HSetX` (`h_{setX}`) fails to be edge-magic for every `k` (`pathGraph_three_hSetX_not_edgeMagic`), `path3HStarSetY` (`h^*_{setY}`) fails edge-magic (`pathGraph_three_hStarSetY_not_edgeMagic`), and conversely `path3HStarSetX` and `path3HSetY` fail felicitous-difference (`pathGraph_three_hStarSetX_not_felicitousDifference`, `pathGraph_three_hSetY_not_felicitousDifference`).
- **Amended statements (`Papers/arxiv_2205_02477/SetDual.lean`)**: `matching_three` pairs `(xSetDualStarColoring, ySetDualColoring)` as set-ordered edge-magic labelings summing to `q + 1` on edges, and `matching_four` pairs `(xSetDualColoring, ySetDualStarColoring)` as set-ordered felicitous-difference labelings summing to `q + 1` on edges.

### 4. Leaf-Adding Algorithms (`RLA-algorithm-A`–`E`), Range Formulas, `Problem 4(i)`, and `Remark 2(2)`

- **Missing vertex-codomain and nonnegativity guards (`L940–1425`)**:
  - `RLA-algorithm-A` (`L1005–1011`), `RLA-algorithm-B` (`L1160–1166`), and `RLA-algorithm-C` (`L1271–1277`) can produce leaf vertex labels $\ge 2(q + m)$ when applied to arbitrary set-ordered bases (counterexamples `rlaA_codomain_violation` and `rlaB_codomain_violation` on `pathGraph 2`, and `rlaC_codomain_violation` on `pathGraph 3` in `Papers/arxiv_2205_02477/ErrataRLA.lean`).
  - `RLA-algorithm-D` (`L1359–1366`) can produce negative integer leaf labels $N_D + e - f(u) < 0$ unless `f u ≤ N_D + e` holds (witnessed by `rlaD_integer_negative_leaf` and `rlaD_nat_truncated_eq_failure` on `pathGraph 4`).
- **Edge-label collision in `RLA-algorithm-E` (`L1454–1492`) and factor of `2` in range formulas (`L1467, L1583, L1693, L1796`)**:
  - Keeping old edge labels unshifted (`h^{gr}_1(z) = h^{gr}_0(z)`) while assigning `[1, 2m - 1]^o` to new leaf edges collides on odd edge labels and omits `2q + 2m - 1` (witnessed by `rlaE_edge_range_collision` on `pathGraph 2`).
  - Displayed edge-label ranges at `L1467`, `L1583`, `L1693`, and `L1796` write `[1, |E(G)| + ∑ n_k]^o` instead of `[1, 2(|E(G)| + ∑ n_k) - 1]^o` (`oddInterval_ne_oddLe_add`).
- **Amended theorems (`Papers/arxiv_2205_02477/RLA.lean`)**: Explicit restricted arbitrary-profile extensions (`isOddEdgeWMagicTotalSpec_rla*`) under the exact codomain/nonnegativity hypotheses, together with repaired 1-step leaf-adding constructions (`step_wMagic` and `adding_leaves_continuously`) that shift old edge labels by `+ 2m`.
- **`Problem 4(i)` (`L1046`) and `Remark 2(2)` (`L1093`)**:
  - `L1046` states $A^k_p \cdot n(m, k) \cdot k! = n(m, k) \cdot p!$, which fails whenever $k! \neq (p - k)!$ (witnessed at `p = 3, k = 1` by `problem_four_leaf_count_counterexample` and characterized in `descFactorial_mul_factorial_eq_factorial_iff`).
  - `Remark 2(2)` (`L1093`) counts $(p!)^2 (q!)^2$ distinct `ve`-separably derived total colorings per `f`, whereas permuting domain and codomain factors through `(τV * σV⁻¹, τE * σE⁻¹)` (`veDerivedFromQuad_eq_permVeTotalColoring`), giving an upper bound of `p! * q!` (`remark_two_veDerived_strictly_lt` whenever `p ≥ 2` or `q ≥ 2`).

### 5. Equivalence Claim in Theorem 13 (L1864–1875)

- **Source statement**: Claims that on any connected graph, existence of a set-ordered odd-graceful total labeling `(0)` and set-ordered odd-edge `(1)` edge-magic, `(2)` edge-difference, `(3)` felicitous-difference, and `(4)` graceful-difference total labelings are mutually equivalent.
- **Counterexamples (`Papers/arxiv_2205_02477/Errata.lean`)**:
  - `cycleGraph 6` (`thmc_five_equivalent_counterexample_cycleGraph_six`) is connected and bipartite, admits a set-ordered odd-edge graceful-difference total labeling (`(4)`), and admits none of `(0)–(3)`.
  - $C_6 \vee C_4$ (`c6OrC4Graph`, `thmc_five_equivalent_counterexample_c6OrC4Graph`) is connected and bipartite, admits a set-ordered odd-edge felicitous-difference total labeling (`(3)`), and admits none of `(0)–(2)`.
- **Verified implications (`Papers/arxiv_2205_02477/Equivalence.lean`)**: `(0) ↔ (1)` (`iff_setOrderedOddEdge_edgeMagic`), `(0) ↔ (2)` on swapped bipartition (`iff_setOrderedOddEdge_edgeDifference`), `(0) → (3)` (`imp_setOrderedOddEdge_felicitousDifference`), and `(0) → (4)` (`imp_setOrderedOddEdge_gracefulDifference`), combined in `thm_five_equivalent_subset`.

### 6. Vertex Codomain Convention in Theorem 14 (`TCL-6` vs. Definition 6(ii), L453, L1967)

- **Source convention ambiguity**: The paper gives two definitions of a set-ordered graceful coloring: Definition 6(ii) requires vertex colors in `[0, q]` (condition `C-2`), whereas `TCL-6` in Definition 7 (`L453`) allows vertex colors in `[1, M]` for an arbitrary upper bound `M` (condition `(3*)`). Theorem 14 (`L1967`, stated without proof) does not specify which of these two definitions is intended, nor does it state a particular construction such as the doubling-shift map `v ↦ 2g(v) - 1`.
- **Scope of `path6Tcl6Counter` (`Papers/arxiv_2205_02477/ErrataRLA.lean`)**: `path6Tcl6Counter` on `pathGraph 6` (`q = 5`, `M = 7`) satisfies all five `TCL-6` conditions (`path6Tcl6Counter_satisfies_tcl6`), and shows that the direct doubling-shift construction `2g(v) - 1` can exceed `[0, 2q - 1]` under an arbitrary-`M` `TCL-6` coloring (`path6Tcl6Counter_oddGracefulShift_exceeds`, producing vertex label `11 ≥ 2q = 10`). This witnesses a limitation of the doubling-shift construction under arbitrary-`M` `TCL-6` rather than a counterexample to Theorem 14 itself (indeed, `pathGraph 6` satisfies Theorem 14's conclusion).
- **Formalization convention (`Papers/arxiv_2205_02477/Equivalence.lean`)**: As a convention disambiguation matching the paper's usage in Section 2.3 and Fig. 6, `thm_more_total_colorings` formalizes Theorem 14 under Definition 6(ii)'s `[0, q]` vertex-codomain condition (`IsSetOrderedGracefulColoring`).

### 7. Missing Set-Orderedness Hypothesis in Theorem 15 (L2097–2101)

- **Source statement**: Claims that every odd-edge graceful-difference total coloring $f^*$ of a connected bipartite $(p,q)$-graph extends via $g^*(w) = f^*(w) + 1$ to a *twin set-ordered* odd-edge graceful-difference total coloring $\langle f^*, g^* \rangle$.
- **Counterexample (`Papers/arxiv_2205_02477/Errata.lean`)**: `path4TwinCounter` (`![2, 5, 2, 1]` on `pathGraph 4`) is a valid odd-edge graceful-difference total coloring (`pathGraph_four_oddEdgeGracefulDiffColoring`), yet neither `path4TwinCounter` nor its `+1` shift is set-ordered under any bipartition (`pathGraph_four_twinCounter_not_twinSetOrdered`, `pathGraph_four_twinCounter_shift_not_setOrdered`).
- **Amended theorems (`Papers/arxiv_2205_02477/Equivalence.lean`)**: `twin_gracefulDifference_of_setOrdered` proves the twin set-ordered conclusion when $f^*$ itself is set-ordered (and `twin_gracefulDifference_of_coloring` gives the non-set-ordered conclusion without set-orderedness).

### 8. Uniformly-$k^*$ Constant Drift for Edge-Magic and Edge-Difference (Remark in Section 4.1.2, L2089)

- **Source statement**: The remark in Section 4.1.2 (`L2089`) states that LARVC uniformly-$k^*$ edge-magic and edge-difference graphic lattices work identically to graceful-difference across arbitrary leaf additions.
- **Counterexample (`Papers/arxiv_2205_02477/UniformLattices.lean`)**: Because edge labels must cover `[1, 2q - 1]^o`, attaching `m ≥ 1` leaves increases `k*` by at least `2m` for edge-magic and edge-difference (`two_mul_ncard_sub_one_le_of_edgeMagic`, `two_mul_ncard_sub_one_le_of_edgeDifference`, and `not_exists_fixed_kStar_leaf_extension_K2` on `K_2`).
- **Amended theorems (`Papers/arxiv_2205_02477/UniformLattices.lean`)**: Fixed-`k*` LARVC existence holds for `.gracefulDifference` and `.felicitousDifference` (`larvc_uniform_exists`), while adding uniform leaf count `m₀ ≥ 1` to each piece yields uniform shifted constant `nextMagicConst kind kStar m₀` across all four `WMagicKind`s (`larvc_uniform_shifted_exists`).

### 9. Twin `+1` Vertex-Shift Sign Consistency for Compound Multiple-Magic Colorings (`Facts (I-2)/(II-2)`, L2276, L2336)

- **Source statement**: `Fact (I-2)` (`L2276`) and `Fact (II-2)` (`L2336`) assert that every graph in the linear or non-linear graphic lattice admits a twin odd-edge compound multiple-magic total coloring via the `+1` vertex shift $g^*(w) = f^*(w) + 1$ (`L2100`), preserving uniform constituent magic per glued piece (`Facts (I-1)/(II-1)`).
- **Counterexamples (`Papers/arxiv_2205_02477/UniversalLattices.lean`, `LatticeWitnesses.lean`)**: While `+1` shifting preserves uniform magic for `.edgeMagic` (`c + 2`), `.edgeDifference` (`c`), `.gracefulDifference` (`c`), and sign-consistent `.felicitousDifference` (e.g., $f(uv) \le f(u) + f(v)$ throughout, as in Fig. 7 $A_1$, or $f(u) + f(v) \le f(uv)$ throughout), mixed-sign `.felicitousDifference` colorings fail component-wise uniform magic after `+1` shifting:
  - `not_shiftOneColoring_isCompoundMultipleMagic_path4` (`UniversalLattices.lean`) proves on `pathGraph 4` (`path4FelicitousCounter`: `![0, 1, 2, 5]`, edges `0~1 ↦ 3`, `1~2 ↦ 1`, `2~3 ↦ 5`, satisfying `IsOddEdgeWMagicTotalSpec .felicitousDifference` with `c = 2`) that `shiftOneColoring` fails `IsCompoundMultipleMagicColoring true` across all four `WMagicKind`s simultaneously.
  - `example_shiftOne_felicitousGreater_witness` (`LatticeWitnesses.lean`) shows `pathGraph 3` (`![0, 1, 2]`, `0~1 ↦ 3`, `1~2 ↦ 1`) breaks uniform `.felicitousDifference` under `+1` shifting (`|1 + 2 - 3| = 0 ≠ 4 = |2 + 3 - 1|`).
- **Amended statements (`Papers/arxiv_2205_02477/UniversalLattices.lean`, `LatticeWitnesses.lean`)**: `shiftOneColoring_isCompoundMultipleMagic` proves `+1`-shift preservation of constituent-indexed `IsCompoundMultipleMagicColoring true G emb` under the sharp per-constituent sign-consistency condition for `.felicitousDifference` pieces (witnessed positively by `example_shiftOne_felicitousSignConsistent_witness`), and `linearGraphicLattice_twin_exists` proves unconditional twin compound multiple-magic existence (`Fact (I-2)`) for every finite tree `T` in `InLinearGraphicLattice B T`.

## Source & Attribution

- **Title**: *New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem*
- **Author(s)**: Bing Yao, Mingjun Zhang, Sihua Yang, Guoxing Wang
- **Copyright**: Copyright © 2022 Bing Yao, Mingjun Zhang, Sihua Yang, Guoxing Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.02477v1 (`arXiv:2205.02477v1`, 2022 arXiv math.CO preprint)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory formalizes the compiled definitions, constructions, algorithms, theorems, examples,
and enumerative complexity bounds of `arXiv:2205.02477v1` (`arXiv-odd-edge-4-magic-new.tex`,
lines 1–2448 ending at `\end{document}`).

Scope disclosures:
- Open research questions stated without proof in the paper (`Problems 4(ii), 5(i), 6(i), 7(i), 8, 9, 10`) are not claimed as theorems (while exact underlying notions such as `LARVCPlan`, `complementComplexGraphicLattice`, and `IsMultiComplementSeq` are formalized).
- Figure-only `.pdf` examples lacking explicit `.tex` adjacency lists or Topcode matrices (`B_2..B_9` in Fig. 1 and `M_0..M_4`, `R_1..R_5`, `O_1..O_5`, `T_1..T_5`, `P_1..P_5`, `A_0..A_4`, `B_0..B_4`, `C_0..C_4` in Examples 4–7) are instantiated via canonical graph witnesses (`starGraph`, `pathGraph`, `cycleGraph`, `topcodeB1`, `topcodeB10`) in `Examples.lean`.
- Where compiled source statements require additional hypotheses or contain formula/sign discrepancies (`Defs.lean`, `Examples.lean`, `SetDual.lean`, `RLA.lean`, `Equivalence.lean`, `UniformLattices.lean`, `UniversalLattices.lean`), the exact discrepancies are documented in `## Formalization Notes` alongside compiling Lean counterexamples on canonical simple-graph and permutation carriers (`Errata.lean`, `ErrataRLA.lean`, `UniformLattices.lean`, `UniversalLattices.lean`, `LatticeWitnesses.lean`) and sharp amended theorems.

## Module Structure

| Paper section / items | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sec 1.4–2.3 (`Defs 1–16`, `(1*)–(20*)`, `Sc-9`) | `Papers/arxiv_2205_02477/Defs.lean` | Odd-edge intervals, `IsBipartitePartition`, `IsSetOrdered`, `TraditionalLattice`, `TopcodeMatrix`, `ComplexGraph` (with positive imaginary degree & graph-tied `signedLeafDegree`), `TotalColoring`, `WMagicKind`, `IsGracefulLabeling`..`IsSetOrderedOddGracefulColoring` (`M.IsPerfectMatching`), `TotalColoringCondition` (with `Nat.ModEq (2 * q)` in `.eqEdgeModuloTwoQ` & `pathGraph_three_tcl16_witness`), `IsOddEdgeWMagicTotalSpec`, `IsStronglyTotalLabeling`, `IsTwinOddEdgeWMagicTotalSpec`, `IsEdgeMatchingTotalLabeling`, `IsMTupleOddEdgeWMagic`, `IsMTupleTopcodeTeam`, `IsSetDualColoring`, `IsVeSeparablyDerivedColoring`, `IsDerivedColoring`. |
| Sec 1.2, Sec 1.5, Sec 2.2 (`Problems 1–2`, `Examples 1–5`) | `Papers/arxiv_2205_02477/Examples.lean` | Concrete `topcodeB1`, `topcodeB10`, string byte/permutation counts, complementary caterpillars (`catA1Deg`, `catB1Deg`, `complexCatA2`, `complexCatB2`), multiset/degree characterizations of `LeafComplement` & `UniformComplementComplexMatching`, `complexCycle4`/`complexStar4`, and star/`P_3`/`C_4` $W$-magic witnesses. |
| Sec 2.1, Sec 2.2 (`TCL-1`–`TCL-33`, `Defs 5, 10, 13`, `Rem 1`) | `Papers/arxiv_2205_02477/TotalConditions.lean` | `SatisfiesTotalConditions`, `IsTCL1`–`IsTCL33` (plus `path6Tcl6Counter_isTCL6`), even-order perfect-matching strongly total witnesses (`pathGraph 2`, `pathGraph 4`) + negative `pathGraph 3` check, `IsMTupleOddEdgeWMagic.take`, and 2-tuple witness. |
| Sec 2.3 (`Set-Dual-1`–`4`, `Thms 1–4`, `Problem 3`, `Matchings 1–4`) | `Papers/arxiv_2205_02477/SetDual.lean` | Finite-set extrema & reflection `setReflect`, Set-Dual Theorems 1–4 (labelings and colorings), `Problem 3` complement-range identity on trees + non-tree counterexample on `K_{2,3}`, and repaired `Matching-1`–`Matching-4`. |
| Sec 3 (`RLA-A`–`H`, `Thms 5, 7, 9, 11`, `Problems 4–7`, `Def 16`, `Rem 2`) | `Papers/arxiv_2205_02477/RLA.lean` | `attachPendants` coloring/bipartiteness API, arbitrary-profile RLA extensions under codomain guards, repaired 1-step `step_wMagic`, continuous leaf-adding sequences (`thm_adding_leaves_continuously`..`thm_felicitous_difference_adding_leaves_continuously`), `m!` leaf-permutation families, and derived-coloring / Topcode-matrix injectivity theorems. |
| Sec 3 & Sec 4.2.2 (`Thms 6, 8, 10, 12`, `ODD-GRACEFUL subdivision`) | `Papers/arxiv_2205_02477/TreeColoring.lean` | Existence of odd-edge $W$-magic total colorings on all finite trees with `1 ≤ q` edges across all four `WMagicKind`s, and closed-form `oddGracefulCatLabeling` for parameterized caterpillars yielding all four set-ordered odd-edge $W$-magic total labelings. |
| Sec 3.9 (`Alg 1–4`, `Thms 13–14`), Sec 4.1.3 (`Thm 15`) | `Papers/arxiv_2205_02477/Equivalence.lean` | Squeeze Theorem, Algorithms 1–4, `(0) ↔ (1) ↔ (2)`, `(0) → (3)`, `(0) → (4)` (`thm_five_equivalent_subset`), `thm_more_total_colorings`, and repaired twin shift `twin_gracefulDifference_of_setOrdered` (+ labeling & `edgeDifference`/`edgeMagic`/`felicitousDifference` generalizations). |
| Sec 4–6 infrastructure | `Papers/arxiv_2205_02477/OnePointUnion.lean` | Tree, connectedness, bipartiteness, edge-bijection, and total-coloring pullback/gluing APIs for `onePointUnion`, `onePointUnionPair`, and `attachPendants`. |
| Sec 4.1.1–4.1.2 (`LARVC`, `v-coin`, `Rem 3–4`) | `Papers/arxiv_2205_02477/UniformLattices.lean` | `IsUniformCompoundOddEdgeWMagic`, constituent-indexed `IsCompoundMultipleMagicColoring`, `UniformWMagicBase`, non-circular `IsSeqOnePointGluedPrefix` & `InLARVCLatticeFor`/`InLARVCLattice`, `larvc_uniform_exists`, `larvc_uniform_shifted_exists`, `not_exists_fixed_kStar_leaf_extension_K2`, `vertexCoincideGraph` homomorphism preservation. |
| Sec 4.1.3 & Sec 4.2 (`Twin LARVC`, `Complex`, `Caterpillars`, `Example (Lobsters)`) | `Papers/arxiv_2205_02477/ComplexLattices.lean` | `TwinUniformWMagicBase`, `twin_larvc_lattice_exists`, `complexCoincideGraph`, `complementComplexGraphicLattice`, `complexGraph_signedDegree_necessary`, `IsLobster`, `isLobster_caterpillarGraph_attachPendants` (injective odd-graceful & all four odd-edge $W$-magic total labelings), `caterpillarAppend`, `leafTopVectorLattice`, `CaterpillarFiveTupleColoring`, `larvc_uniformCompound_closure`. |
| Sec 5 & Sec 6 (`Alg I–II`, `Thm 16`, `Fact (13)`, `Universal trees`) | `Papers/arxiv_2205_02477/UniversalLattices.lean` | `IsCompSeqGluedPrefix`, coupled `InLinearGraphicLatticeColoringFor`/`InLinearGraphicLatticeFor`/`InLinearGraphicLattice`, `InNonLinearGraphicLatticeColoringFor`/`InNonLinearGraphicLatticeFor`/`InNonLinearGraphicLattice`, `linear_graphic_lattice_exists`, `linearGraphicLattice_wMagic_closure`, `linearGraphicLattice_twin_exists`, `nonlinear_graphic_lattice_exists`, repaired `shiftOneColoring_isCompoundMultipleMagic`, `not_shiftOneColoring_isCompoundMultipleMagic_path4`, `complexDual`, `universalTree`, `universalTree_induced_coloring`, `GeneralLeafComplement`. |
| Sec 4.1.2, Sec 5.2 & intended-domain witnesses | `Papers/arxiv_2205_02477/ComplexityWitnesses.lean`, `Papers/arxiv_2205_02477/LatticeWitnesses.lean` | Exact `Nat.Partition`, `b! * choose p b`, `M!`, and `(3q)!` complexity bounds plus concrete witnesses across `exampleUniformBase3`, `exampleCompoundTreeBase2`, `exampleCompoundNonTreeBase2`, `example_shiftOne_felicitousGreater_witness`, `example_shiftOne_felicitousSignConsistent_witness`, `path5_vertexCoincide_iso_cycle4`, `subdividedClaw`, `exampleTraditionalLattice`, `complexDual`, and `universalTree`. |
| Compiled-source discrepancy witnesses | `Papers/arxiv_2205_02477/Errata.lean`, `Papers/arxiv_2205_02477/ErrataRLA.lean` | Counterexamples on `cycleGraph 6`, `C_6 ∨ C_4`, `pathGraph 4`, `pathGraph 3`, `pathGraph 2`, `pathGraph 6`, and permutation-count bounds. |
