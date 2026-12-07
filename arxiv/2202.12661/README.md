# Lower Bounds for the Depth of Second Power of Edge Ideals (`arXiv:2202.12661v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. A. Seyed Fakhari, *"Lower bounds for the depth of second power of edge ideals"* (`arXiv:2202.12661v1`), formalized inside `namespace Papers.arxiv_2202_12661` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled definitions, intermediate lemmas, Proposition 2.1, Lemma 3.1, Lemma 3.2, Lemma 3.3, Corollary 3.4, Lemma 3.5, Theorem 3.6 (, parts `(1)`–`(3)`), and Examples 3.7 (, parts `(1)`–`(3)`) in `main.tex` (`arXiv:2202.12661v1`) hold under the standing assumptions and are formalized without discrepancy under standard Lean axioms.

## Source & Attribution

- **Title**: *Lower bounds for the depth of second power of edge ideals*
- **Author(s)**: S. A. Seyed Fakhari
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2202.12661 (`arXiv:2202.12661`, formalized version `arXiv:2202.12661v1`); arXiv math.AC (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Every compiled mathematical definition, construction, intermediate lemma, proposition, corollary, main theorem, and sharpness example in `main.tex` (`arXiv:2202.12661v1`) is proved in full over an arbitrary field `K : Type u` and finite vertex type `V : Type v` (and `[CommRing R] [IsDomain R] [Finite V]` for the symbolic-square equality).
- **Axioms**: All declarations rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no custom axioms, and no external `megatheorem`s. External literature lemmas cited in the paper—including neighborhood deletion (`\cite[Lemma 3.1]{s10}`), depth exact-sequence bounds (`\cite[Proposition 1.2.9]{bh}`), polarization depth invariance (`\cite[Corollary 1.6.3]{hh}`), Banerjee's quadratic colon formula (`\cite[Theorems 6.5 and 6.7]{b}`), and Rinaldo–Terai–Yoshida's symbolic-square equality $I(G)^2 = I(G)^{(2)}$ for triangle-free graphs (`\cite[Lemma 3.10]{rty}`)—are proved directly in Lean, while Theorem 3.6(3) is proved directly via the characteristic-free quadratic colon induction.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2202_12661.lean`: root umbrella importing all six leaf modules.
- `Papers/arxiv_2202_12661/StarPacking.lean`: whiskered triangle $W(K_3)$ (`whiskeredTriangle` via `SimpleGraph.corona`), leaf-deleted graph `whiskeredTriangleMinusLeaf`, triangle-free checks (`pathGraph 4`), star packings (`IsStarPacking` via `SimpleGraph.fullStarSubgraph`) bridged with `SimpleGraph.IsTwoPacking` and `SimpleGraph.packingNumber` ($\alpha_2(G)$), neighborhood-deletion inequalities (`\cite[Lemma 3.1]{s10}`), Lemma 3.1, and exact $\alpha_2$ values for Examples 3.7.
- `Papers/arxiv_2202_12661/MonomialColon.lean`: depth invariance under variable renaming, unused-variable extensions, and coordinate elimination; edge-ideal single-vertex colons and sums; Lemma 3.2 (, `commonNeighborGraph`); and Banerjee's quadratic colon decomposition (`colon_edgeIdeal_sq_mul_X`).
- `Papers/arxiv_2202_12661/PolarizationDepth.lean`: one-step and general polarization depth-shift identities (`depth_quotient_peelIdeal`, `depth_quotient_polarizeIdeal`, `depth_ideal_polarizeIdeal`), `colonPolarBound`, `polarizedColonGraph`, and the quadratic colon depth shift (`depth_polarizedColonGraph_edgeIdeal`).
- `Papers/arxiv_2202_12661/ColonDepth.lean`: colon and Mayer–Vietoris quotient/ideal depth bounds, Proposition 2.1, Lemma 3.3, Corollary 3.4, and Lemma 3.5.
- `Papers/arxiv_2202_12661/MainTheorem.lean`: edge-subset quadratic colon decomposition, Theorem 3.6 (, parts `(1)`–`(3)` in additive `ℕ∞` and signed `WithTop ℤ` forms), and Rinaldo–Terai–Yoshida (`\cite[Lemma 3.10]{rty}`).
- `Papers/arxiv_2202_12661/SharpnessExamples.lean`: Examples 3.7 (, parts `(1)`–`(3)`) establishing $\mathrm{depth}_S\, I(G)^2 \in \{1, 1, 2\}$ and sharpness of each bound in Theorem 3.6, together with concrete `ℚ` witnesses.

## Source Correspondence

| Source result (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2202_12661.*`, or canonical upstream) |
|:--- |:--- |
| Section 2: $W(K_3)$, $\mathrm{St}(x)$, $\alpha_2(G)$ | `whiskeredTriangle`, `SimpleGraph.fullStarSubgraph`, `IsStarPacking`, `SimpleGraph.IsTwoPacking`, `SimpleGraph.packingNumber` (`packingNumber_eq_sSup_isStarPacking`) |
| Proposition 2.1: $\mathrm{depth}_S\, I(G) \ge \alpha_2(G)+1$ | `packingNumber_le_depth_quotient_edgeIdeal`, `packingNumber_add_one_le_depth_edgeIdeal` |
| Lemma 3.1: $W(K_3)$-free triangle neighborhood deletion | `packingNumber_le_induce_compl_triangle_neighbors_add_two`, `packingNumber_sub_two_le_induce_compl_triangle_neighbors` |
| Lemma 3.2: $(I(G):x_i) \cap (I(G):x_j) = I(G')+(L)$ | `commonNeighborGraph`, `colon_edgeIdeal_X_inf_colon_edgeIdeal_X` |
| Lemma 3.3: $\mathrm{depth}_{S_A} J \ge \alpha_2(G)$ | `depth_colon_edgeIdeal_induce_compl_inf_ge` |
| Corollary 3.4: $\mathrm{depth}_{S_A}(I(G')+(L)) \ge \alpha_2(G)$ | `depth_commonNeighborGraph_sup_coordVarIdeal_ge` |
| Lemma 3.5: $\mathrm{depth}_{S_A}(I(G\setminus A)^2 : x_i x_j)$ bounds | `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge`, `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_whiskeredTriangle_free`, `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_cliqueFree_three` |
| Theorem 3.6(1): $\mathrm{depth}_S\, I(G)^2 \ge \alpha_2(G)-2$ | `packingNumber_le_depth_edgeIdeal_sq_add_two`, `packingNumber_sub_two_le_depth_edgeIdeal_sq` |
| Theorem 3.6(2): $W(K_3)$-free $\Rightarrow \mathrm{depth}_S\, I(G)^2 \ge \alpha_2(G)-1$ | `packingNumber_le_depth_edgeIdeal_sq_add_one_of_whiskeredTriangle_free`, `packingNumber_sub_one_le_depth_edgeIdeal_sq_of_whiskeredTriangle_free` |
| Theorem 3.6(3): $K_3$-free $\Rightarrow \mathrm{depth}_S\, I(G)^2 \ge \alpha_2(G)$ | `packingNumber_le_depth_edgeIdeal_sq_of_cliqueFree_three`, `packingNumber_le_depth_edgeIdeal_sq_int_of_cliqueFree_three` |
| Cited `\cite[Lemma 3.10]{rty}`: $I(G)^2 = I(G)^{(2)}$ for $K_3$-free $G$ | `edgeIdeal_sq_eq_minimalSymbolicPow_two_of_cliqueFree_three` |
| Examples 3.7(1): $\mathrm{depth}_S\, I(W(K_3))^2 = 1 = \alpha_2-2$ | `depth_whiskeredTriangle_edgeIdeal_sq`, `depth_whiskeredTriangle_edgeIdeal_sq_eq_packingNumber_sub_two` |
| Examples 3.7(2): $\mathrm{depth}_S\, I(W(K_3)\setminus\text{leaf})^2 = 1 = \alpha_2-1$ | `depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq`, `depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq_eq_packingNumber_sub_one` |
| Examples 3.7(3): $\mathrm{depth}_S\, I(P_4)^2 = 2 = \alpha_2(P_4)$ | `depth_pathGraph_four_edgeIdeal_sq`, `depth_pathGraph_four_edgeIdeal_sq_eq_packingNumber` |
