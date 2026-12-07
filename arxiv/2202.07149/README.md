# Formalization of `arXiv:2202.07149`: *Saturation for the $3$-Uniform Loose $3$-Cycle*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement repairs and minor proof clarifications relative to the compiled LaTeX source `saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`).

### 1. Statement Discrepancy Requiring Repair

#### `R₅` Definition and Lemma 4.10 — Implicit `d(ut) = 1` Condition

- **Source location**: Section 4.2, definition of `R₅` (TeX lines 590–596) and Lemma 4.10 (lines 601–620).
- **Note**: The definition of `R₅` states that `u ∈ L_8 \ 𝐑₄'` lies in an edge `{h, u, t}` with `h ∈ M`, `d(t) = 2`, `hu` and `ht` bad pairs, and no `a, b ∉ {h, u, t}` forming `{u, a, b}, {t, a, b} ∈ E(G)`, without explicitly imposing `d(ut) = 1`. In the proof of Lemma 4.10 (line 612), the authors assert that the second edge `e'_1 = {t_1, a_1, b_1}` containing `t_1` avoids `u_1`, which requires `d(u_1 t_1) = 1`.
- **Counterexample (`ErrataCounterexamples.lean`)**: Without `d(ut) = 1`, `unrepairedGarbageR5` fails the `2000n / \ell` bound (`exists_isSaturated_unrepairedGarbageR5_gt`): for `l = 4001`, `k = l^3`, `V = Fin 4 ⊕ (Fin k × Bool)`, and edges `{1, 2, 3}` together with `{0, (i, false), (i, true)}`, `{1, (i, false), (i, true)}`, `{1, (i, false), 2}`, `{1, (i, false), 3}` for `i : Fin k`, `G` is `C_3^{(3)}`-saturated with `|E(G)| ≤ 2|V|`, `bfR4' G l = ∅`, and `#(unrepairedGarbageR5 G l) * l > 2000|V|`.
- **Formal repair (`GarbageSets.lean`, `LowDegreeEdges.lean`)**: `garbageR5` includes the condition `G.codegree {u, t} = 1` (`card_garbageR5_mul_le`). Every downstream invocation of `R₅` in the paper—Corollary 4.13, Lemma 6.7 (Case 3), Lemma 6.9 (Case 2.2), Lemma 6.11 (Case 2.2), and Lemma 6.12 (Cases 2 and 4.2)—independently establishes `G.codegree {u, t} = 1` before invoking `R₅` (and Case 3.1 of Lemma 6.9 rejects `2 ≤ G.codegree {u, z}` directly via `not_degree_four_double_neighbor_oneFlat_two` without invoking `R₅`).

### 2. Minor Proof & Formula Clarifications (Statements Unchanged)

- **Construction 2.1 (line 189, `UpperBound.lean`)**: The intermediate edge-count sum is printed as `6(m - 2 + c) + 9(c - 2)`, transposing signs in the number `m + 2 - c` of `A_i` bricks defined in line 174 and counted in `|V(G_n)| = 2 + 4(m + 2 - c) + 5(c - 2)` in line 185. All four piecewise mod-`4` values in lines 190–193 equal `6(m + 2 - c) + 9(c - 2)`, matching Theorem 2.2.
- **Lemma 4.1 (line 361, `HubCover.lean`)**: The introductory overview writes `|S \ N({x})| ≤ 8n / \ell`, whereas the Case 2 calculation in line 382 establishes `|S \ N(x)| ≤ 3δn = 12n / \ell` (for `δ = 4 / \ell`), which still implies the stated `20n / \ell` bound.
- **Lemma 4.9 (lines 551, 575, 581–582, `EarlyGarbageBounds.lean`)**: Line 551 prints `{h, z, z'}` twice where `e₂ = {h, u, w₂}` is intended; lines 575 and 581 print `v` for `h`; and Case 3 handles the case where `w₃` is not a `1`-flat `2`-vertex by swapping roles with `w₂` if `w₂` is a `1`-flat `2`-vertex, or witnessing alternative (b) with `{w₂, w₃}` otherwise.
- **Lemma 4.12 (line 646, `LowDegreeEdges.lean`)**: The loose `3`-cycle in `G` uses `{h, v₂, z}`, `{v₂, a, b}`, `{z, a, w}` (where line 646 prints `{h, v₁, v₂}`, `{v₁, a, b}`, `{h, a, w}`).
- **Lemma 5.2 (lines 748, 762, `ThreeVertices.lean`)**: Line 748 uses `e₁, e₃, g` for `u` (written `e'₁, e'₃` for `u'`), and line 762 writes `e₅ = {x, v₁, v₃}` where `e₅ = {x, v₁, v₂}` matches the following core-vertex case split.
- **Lemma 6.2 (lines 854, 863, `FarNeighbors.lean`)**: Since `a₁, a₂ ∉ 𝐑₁'`, Remark 4.2 gives high neighbors `h₁, h₂ ∈ H` directly (also covering degree-`2` vertices in `Q`), and Case 2 with `z₁ = z₂` uses `e₁, e₂, g`.
- **Lemma 6.5 (line 1002, `HelpfulCore.lean`)**: `d(h'v) ≥ 3` and `{h', v}` are intended where `d(uw') ≥ 3` and `{h', u}` are written.
- **Lemma 6.6 (lines 1038, 1085–1091, 1117–1145, `DoubleNeighborBound.lean`)**: Line 1038 gives `g₂ = {v₁, u, a}` (printed `{h, u, a}`); lines 1085–1091 yield a cycle directly from `3 ≤ d(hu)` and `v_i ∈ {v₁, v₂} \ {z'}`; lines 1117, 1129, 1131 replace `u` by `w` in `f₂ = {w, u₁, v₁}` and `u₂` by `u₁`; lines 1138 and 1145 refer to `e₁₁ = {u, w, u₁}` and `e₂ = {z, u, t}` in place of `e₁₀` and `e₁`.
- **Lemma 6.7 (lines 1208, 1214, `HelpfulCore.lean`)**: The `u, t`-link avoiding `w` uses `e₇ = {t, z, z'}` with `e₁ = {h, u, t}`, and when `w' ≠ h` the `t, w`-link branch uses `g₂, e₈, e₂`.
- **Lemma 6.8 (line 1232, `HelpfulCore.lean`)**: `{u, z, t}` is intended where `{u, a, t}` is printed.
- **Lemma 6.9 & Claim 6.10 (Lemma 6.9, lines 1266, 1274; Claim 6.10, lines 1298–1305, `HelpfulVertices.lean`)**: In Case 2.2 of Lemma 6.9, `a ≠ h` follows from `IsBadPair G h u`; in Case 3.1 when `d(u, z) = 1`, `h'z` and `h'u` are the bad pairs used with `u ∉ R₅`, while `2 ≤ d(u, z)` contradicts Lemma 6.8 directly; in Claim 6.10, `d(z) ≠ 2` follows from Lemma 6.7 and `d(vz) = d(z) = 3` yields `5 ≤ d(v)` via Claim 4.3.
- **Lemma 6.11 (line 1324, `TwoFlatFive.lean`)**: Non-adjacency of `t_i` and `t_{i'}` in an edge avoiding `u` follows directly from Claim 4.4.
- **Lemma 6.12 (lines 1348, 1350, 1365, 1373, 1392, `TwoFlatHelpful.lean`)**: In Case 2, excluding `2 ≤ d(uz)` splits on whether some `M`-neighbor has codegree `2` (Lemma 6.7) or all three have codegree `1` (link analysis on `{u, t, z}` and `{z, t, w}`); in Case 3.2, `d(uv_i) < d(v_i) = 3` follows from Claim 4.3 (`d(u) = 4 < 3 + 2`); in Case 4.2, `{u, a, b} = {h', u, z'}` yields `{h', z, z'} ∈ E(G)` and `2 ≤ d(h'z')`.
- **Lemma 6.13 (line 1429, `FinalGarbageBounds.lean`)**: For a `t, v`-link `(f₁, f₂)` with `f₁ = {x, t, v₁}` and `u ∈ f₁ ∪ f₂`, `u ∉ N(x)` gives `f₂ = {u, v, v₁}` (distinct from `g₂ = {x, v, v₁}` since `4 ≤ d(u)` and `3 ≤ d(v₁)`), still yielding `4 ≤ d(v)` and `rich(v) ≥ 1`.
- **Section 6 Transition & Lemma 6.15 (`GarbageChain.lean`, lines 1406, 1446, 1469, 1475, `HalfHelpfulVertices.lean`)**: Line 1446 writes `𝐑 = 𝐑₁₀` as shorthand for `𝐑 = 𝐑₁₀ ∪ (L ∩ N(L₈ ∩ 𝐑₁₀))` defined in line 1406 (which both Lemma 6.14 and Lemma 6.15 use); in Lemma 6.15, line 1469 intends `{u, w, t}` for `{h, w, t}`, and line 1475 excludes `w' = z` because `z` is helpful while `w'` is not.
- **Section 7 Rules & Case 2 (`DischargingRules.lean`, `Discharging.lean`, line 1511)**: The text phrase "via (D4) or (D5)" refers to rules `(D5)` or `(D6)` (charge `1/2` transferred from a helpful or non-helpful half-helpful low neighbor to a `1`-flat `2`-vertex), and Lemma 6.15's hypothesis `u ∉ 𝐑` holds because `v ∉ 𝐑' = N[𝐑] ∩ L` (`bfRFinal`).

## Source & Attribution

- **Title**: *Saturation for the 3-uniform loose 3-cycle*
- **Author(s)**: Sean English, Alexandr Kostochka, Dara Zirlin
- **Copyright**: Copyright © 2023 Sean English, Alexandr Kostochka, Dara Zirlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.07149 (`arXiv:2202.07149v1`); DOI: https://doi.org/10.1016/j.disc.2023.113504; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This directory formalizes the complete mathematical argument of English, Kostochka, and Zirlin's *Saturation for the $3$-Uniform Loose $3$-Cycle* (`saturation_for_3uniform_loose_3cycle.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

- **Main Theorem (`saturationNumber_looseCycle_three_three_bounds`, Theorem 1.1)**:
  \[
  \left(\frac{4}{3} - o(1)\right) n \le \operatorname{sat}_3\bigl(n, C_3^{(3)}\bigr) \le \frac{3}{2} n + O(1) \quad (n \to \infty).
  \]
- **Upper Bound (`UpperBound.lean`)**: Formalizes the `9`-vertex `6`-edge `3 × 3` grid construction (`gridNine`, Figure 1), the `(A_i, B_i)` brick-union construction on `2 + 4a + 5b` vertices (`UpperBoundVert`, `brickUnionHypergraph`, Construction 2.1, Figure 2), and exact mod-`4` saturation edge counts (`brickUnionHypergraph_isSaturated`, `exists_isBigO_saturationNumber_looseCycle_three_three_le`, Theorem 2.2).
- **Lower Bound (`Defs.lean`–`Discharging.lean`)**: Formalizes all Section 4–6 garbage sets `R₁`–`R₁₀`, `𝐑₁'`–`𝐑₉'`, `𝐑`, and `𝐑'` (`bfRFinal`), all structural claims and lemmas (`Claim 4.3`–`Lemma 6.15`), and the 6-stage Section 7 asymptotic discharging scheme `(D1)`–`(D6)` (`four_le_finalCharge_of_notMem_bfRFinal`, `exists_isLittleO_card_edges_isSaturated_ge`, `exists_isLittleO_le_saturationNumber_looseCycle_three_three`).
- **Non-Vacuity (`nonvacuity_upperBoundGraph_fourteen`)**: Verifies simultaneously on `upperBoundGraph 14` (`Fin 14`) that `(upperBoundGraph 14).IsSaturated (looseCycle 3 3)`, `#(upperBoundGraph 14).edges = 18`, and `#(upperBoundGraph 14).edges ≤ 2 * Fintype.card (Fin 14)`.
- **Formalization notes & Repaired `R₅` (`ErrataCounterexamples.lean`, `## Formalization Notes`)**: Documents source-statement and proof discrepancies, proves why `garbageR5` requires `G.codegree {u, t} = 1` via an explicit counterexample (`exists_isSaturated_unrepairedGarbageR5_gt`), and verifies that every downstream application in the paper supplies `G.codegree {u, t} = 1`.

## Canonical Shared Carriers & Reusable Library

- `TauCeti.Combinatorics.Hypergraph.Basic`: `TauCeti.UniformHypergraph 3 V`
- `PaperLib.Combinatorics.Hypergraph.Saturation`: `IsSaturated`, `saturationSet`, `saturationNumber`, `exists_isSaturated_card_edges_eq_saturationNumber`, `overlappingCycle`, `looseCycle`, `looseCycle_three_three_embeds_iff_six_vertices`, `looseCycle_three_three_embeds_insertEdge_iff`, `gridThreeThree`, `gridThreeThree_isSaturated`, `saturationNumber_looseCycle_three_three_nine_le_six`

All paper-specific definitions, lemmas, and theorems live strictly inside `namespace Papers.arxiv_2202_07149` in `Papers/arxiv_2202_07149/`.

## Module Inventory

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2202_07149/Defs.lean) | §1.4, §3, §5 definitions | `openNhbd`, `closedNhbd`, `IsLink`, `IsGoodPair`, `IsBadPair`, `ell`, `lowVertices`, `nonLowVertices`, `highVertices`, `mWeight`, `IsKFlat`, `IsSupported` |
| [`GarbageSets.lean`](Papers/arxiv_2202_07149/GarbageSets.lean) | §4 `R₁`–`R₇`, `𝐑₁'`–`𝐑₇'`, `garbageR5` | `singleHighComplement`, `IsGoodHubSet`, `hubSet`, `expandGarbage`, `garbageR1`–`garbageR7`, `bfR1'`–`bfR7'` |
| [`Helpfulness.lean`](Papers/arxiv_2202_07149/Helpfulness.lean) | §6.2 needy/rich/reasonable edges & helpfulness | `suppCount`, `oneFlatTwoCount`, `IsRichPair`, `IsExceptionalEdge`, `IsNeedyEdge`, `IsRichEdge`, `IsHelpful`, `IsHalfHelpful` |
| [`GarbageChain.lean`](Papers/arxiv_2202_07149/GarbageChain.lean) | §6 `R₈`–`R₁₀`, `𝐑₈'`–`𝐑₉'`, `𝐑` | `IsJFarNeighbor`, `garbageR8`–`garbageR10`, `bfR8'`–`bfR9'`, `bfR`, garbage monotonicity chain |
| [`UpperBound.lean`](Papers/arxiv_2202_07149/UpperBound.lean) | Fig. 1, Constr. 2.1, Fig. 2, Thm. 2.2 | `gridNine`, `brickUnionHypergraph`, `upperBoundGraph`, `brickUnionHypergraph_isSaturated`, `exists_isBigO_saturationNumber_looseCycle_three_three_le` |
| [`PairClaims.lean`](Papers/arxiv_2202_07149/PairClaims.lean) | Claims 4.3, 4.4, 4.5 | `degree_ge_add_two_of_codegree_eq_degree`, `eq_of_degree_two_codegree_two`, `not_two_degree_two_neighbors_in_edge`, `codegree_ge_two_of_edge_isGoodPair` |
| [`HubCover.lean`](Papers/arxiv_2202_07149/HubCover.lean) | Lemma 4.1, Remark 4.2 | `exists_isGoodHubSet`, `isGoodHubSet_hubSet`, `card_bfR1_le_real`, `card_bfR1'_le_real` |
| [`EarlyGarbageBounds.lean`](Papers/arxiv_2202_07149/EarlyGarbageBounds.lean) | Lemmas 4.6, 4.7, 4.8, 4.9 | `card_garbageR2_le`, `card_garbageR3_le`, `card_garbageR4_mul_le`, `mem_bfR4'_of_degree_le_one`, `coneighbors` |
| [`LowDegreeEdges.lean`](Papers/arxiv_2202_07149/LowDegreeEdges.lean) | Lemmas 4.10, 4.11, 4.12, Cor. 4.13 | `card_garbageR5_mul_le`, `isBadPair_of_h22_or_h23`, `not_house_of_h22_or_h23`, `mem_bfR5'_of_h22_or_h23` |
| [`ThreeVertices.lean`](Papers/arxiv_2202_07149/ThreeVertices.lean) | Lemmas 5.1, 5.2 | `card_garbageR6_le`, `card_garbageR7_mul_le`, `card_garbageR7_le_real` |
| [`FarNeighbors.lean`](Papers/arxiv_2202_07149/FarNeighbors.lean) | Claim 6.1, Lemmas 6.2, 6.3, 6.4 | `card_jFarNeighbors_le`, `card_garbageR8_le`, `subset_bfR8'_of_low_two_two_edge`, `subset_bfR8'_of_low_edge_oneFlat_two_le_three`, `codegree_ge_three_of_hl2_oneFlat` |
| [`DoubleNeighborBound.lean`](Papers/arxiv_2202_07149/DoubleNeighborBound.lean) | Lemma 6.6 | `card_garbageR9_le` |
| [`HelpfulCore.lean`](Papers/arxiv_2202_07149/HelpfulCore.lean) | Lemmas 6.4 (M), 6.5, 6.7, 6.8 | `isHelpful_of_isSupported_or_six_le`, `subset_bfR9'_of_ml2_codegree_two`, `not_degree_four_double_neighbor_oneFlat_two` |
| [`HelpfulVertices.lean`](Papers/arxiv_2202_07149/HelpfulVertices.lean) | Lemma 6.9, Claim 6.10 | `isHelpful_of_isRichPair`, `isHelpful_of_isExceptionalWithException` |
| [`TwoFlatFive.lean`](Papers/arxiv_2202_07149/TwoFlatFive.lean) | Lemma 6.11 | `isHelpful_of_atLeastTwoFlat_degree_five` |
| [`TwoFlatHelpful.lean`](Papers/arxiv_2202_07149/TwoFlatHelpful.lean) | Lemma 6.12 | `isHelpful_of_atLeastTwoFlat_degree_four` |
| [`FinalGarbageBounds.lean`](Papers/arxiv_2202_07149/FinalGarbageBounds.lean) | Lemmas 6.13, 6.14 | `card_garbageR10_mul_le`, `bfRFinal`, `card_bfR_le_real`, `card_bfRFinal_le_real`, `isLittleO_card_bfR`, `isLittleO_card_bfRFinal` |
| [`HalfHelpfulVertices.lean`](Papers/arxiv_2202_07149/HalfHelpfulVertices.lean) | Lemma 6.15 | `isHalfHelpful_of_oneFlat_four_or_five`, `isHelpful_or_isHalfHelpful_of_four_le_degree` |
| [`DischargingRules.lean`](Papers/arxiv_2202_07149/DischargingRules.lean) | §7 `(D1)`–`(D6)`, conservation, Cases 2–4 | `initialCharge`, `stageOneCharge`, `stageFiveCharge`, `finalCharge`, `sum_finalCharge_eq`, `finalCharge_nonneg`, `four_le_finalCharge_of_isHelpful`, `four_le_finalCharge_of_isHalfHelpful_notMem_bfRFinal`, `four_le_finalCharge_of_degree_three_notMem_bfRFinal` |
| [`Discharging.lean`](Papers/arxiv_2202_07149/Discharging.lean) | §7 Theorem, Thm. 1.1 | `four_le_finalCharge_of_notMem_bfRFinal`, `exists_isLittleO_le_saturationNumber_looseCycle_three_three`, `saturationNumber_looseCycle_three_three_bounds`, `nonvacuity_upperBoundGraph_fourteen` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2202_07149/ErrataCounterexamples.lean) | §4.2 `R₅` counterexample | `unrepairedGarbageR5`, `exists_isSaturated_unrepairedGarbageR5_gt` |
| [`../arxiv_2202_07149.lean`](Papers/arxiv_2202_07149/) | Root export module | Imports all 21 sub-modules |
