# Formalization of `arXiv:2201.12028v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
**Huan Zhou and Xuding Zhu**, *"Multiple DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles"*, `arXiv:2201.12028v1`, DOI: `10.1007/s00373-022-02575-y` (*Graphs and Combinatorics*).

Every definition, lemma, proposition, corollary, and theorem of the paper (including Theorem 1.8 and Corollary 1.9, together with a joint non-vacuity witness `erratumGraph_joint_witness` on a `50`-vertex `δ ≥ 3` planar graph) is proved completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results & Source Correspondence

Source file: `2021-10-16.tex` (`arXiv:2201.12028v1`, compiled lines 1–1053).

### Reusable `PaperLib` Foundations

- `PaperLib.Combinatorics.SimpleGraph.DpColoring.Basic`: DP-covers (`SimpleGraph.DpCover`), `(L, H)`-colorings, `(f, g)`-DP-colorability (`SimpleGraph.IsMultiDpColorable`), and the equivalence `SimpleGraph.isMultiDpColorable_one_iff_isDPColorable` with `SimpleGraph.IsDPColorable`, corresponding to Definitions 1.3–1.5 (lines 129–172).
- `PaperLib.Combinatorics.SimpleGraph.DpColoring.Fractional`: multiple coloring, `(a, b)`-choosability, fractional and strong fractional choice and DP-chromatic numbers (`ch_f`, `ch_f*`, `χ_DP*`, `χ_DP**`), corresponding to Section 1 and Definition 1.6 (lines 88–94 and 176–181).
- `PaperLib.Combinatorics.SimpleGraph.DpColoring.ChromaticNumber`: bridges (`SimpleGraph.isMultiChoosable_one_iff_isChoosable`, `SimpleGraph.isMultiDpColorable_single_one_iff_isDPColorable`) and hierarchy inequalities linking fractional invariants to `SimpleGraph.listChromaticNumber` (`ch(G)`) and `SimpleGraph.dpChromaticNumber` (`χ_DP(G)`).
- `PaperLib.Combinatorics.RibbonGraph.RotationMap.Planar`: connected planar rotation systems (`IsWagnerPlanar.exists_isGraphRotation_rotationGenus_zero`, `IsTopologicallyPlanar.exists_isGraphRotation_rotationGenus_zero`), triangle-free planar degeneracy, `HasNoNormAdjFourCycle`, face-incidence bounds, and Euler's double-charge identity.

### Paper Modules (`Papers.arxiv_2201_12028`)

- `Papers/arxiv_2201_12028/Defs.lean`: cut separations (`IsCutSeparation`), partial colorings, `h'`-augmentations (`IsAugmentation`, Definition 2.1, L240–245), strongly extendable colorings (`IsStronglyExtendableColoring`, `StronglyExtendable`, Definition 2.2, L249–260), and reducible configurations (`IsReducible`, Definition 4.1, L666–668).
- `Papers/arxiv_2201_12028/StronglyExtendable.lean`:
  - Section 1 open question `StrongChoiceLeChoiceQuestion` (L97) and invariant hierarchy `observation_section1_hierarchy` (Observation 1.7, L184–189). (Section 1 also poses open Questions 1.1 and 1.2 at L108–116, concerning `(9,2)`-choosability of planar graphs and `(7,2)`-choosability of triangle-free planar graphs.)
  - Lemma 2.3 (L264–272): `stronglyExtendable_cut_dpColorable`.
  - Lemma 2.4 (L304–309): `stronglyExtendable_mono_h`, sharp repair `stronglyExtendable_subset`, and `K₂` counterexample `not_lemB_part2_completeGraph_fin_two`.
  - Lemma 2.5 (L324–329): sharp repairs `stronglyExtendable_cut_union` and `stronglyExtendable_cut_union_of_isIndepSet`, plus `P₄` counterexample `not_lemC_pathGraph_four`.
  - Lemma 2.6 (L350–356): `stronglyExtendable_threePath`, `stronglyExtendable_induce_threePath`.
  - Corollary 2.7 (L420–429): `isMultiDpColorable_of_threePath_reduce`.
  - Corollary 2.8 (L435–442): `stronglyExtendable_threePath_3m4m3m`, `stronglyExtendable_threePath_3m5m3m`, and unified `(a, b)` forms `stronglyExtendable_threePath_mid_two`, `stronglyExtendable_threePath_mid_one`.
- `Papers/arxiv_2201_12028/AlternatingPaths.lean`, `PathTails.lean`, `PathTailReductions.lean`, `PathsAndCycles.lean`:
  - Lemma 3.1 (L447–458): `P₄` counterexamples `not_lem31_pathGraph_four` / `not_lem31_pathGraph_four_hzero` to the unguarded strong-extendability assertion, sharp repair `stronglyExtendable_alternatingPath` on alternating odd paths, and the full unconditional DP-colorability conclusion `isMultiDpColorable_path_3_4`.
  - Lemma 3.2 (L491–499): `isMultiDpColorable_cycle_3_4`.
- `Papers/arxiv_2201_12028/StarsAndFourCycle.lean`:
  - Lemma 3.3 (L515–518): `isMultiDpColorable_starThree`.
  - Lemma 3.4 (L531–534): `isMultiDpColorable_starFour` and counterexample `not_lem34_step552_starFour` to the intermediate step at L552.
  - Corollary 3.5 (L575–578, Figure 1 `4-face.png`): `isMultiDpColorable_cor4c2`, `isMultiDpColorable_cor4c2_3m`.
- `Papers/arxiv_2201_12028/TreeGadgets.lean`:
  - Lemma 3.6 (L595–598, Figure 2 `4p1.png`): `isMultiDpColorable_lem4p1`, `isMultiDpColorable_lem4p1_3m`.
  - Corollary 3.7 (L611–614, Figure 3 `4p3p.png`): `isMultiDpColorable_cor4p3pLeft`, `isMultiDpColorable_cor4p3pRight`.
  - Corollary 3.8 (L627–630, Figure 4 `4p3p3p.png`): `isMultiDpColorable_cor4p3p3pLeft`, `isMultiDpColorable_cor4p3p3pRight`.
- `Papers/arxiv_2201_12028/Fig9Helpers.lean`, `Fig9Gadgets.lean`, `Fig9GadgetsBCanon.lean`, `Fig9GadgetsB.lean`: `(a, b)`-DP-colorability of all Figure 9 gadgets `(a)`–`(e)` (`1.png`, `2.png`, `3.png`), including all allowed chords.
- `Papers/arxiv_2201_12028/ReducibleConfigs.lean`:
  - Lemma 4.2 (L671–674): `IsMinimalCounterexample.not_isReducible`.
  - Corollary 4.3 (L687–695, Figure 5 `reducible.png` `(a)`–`(g)`): `IsMinimalCounterexample.no_333_path`, `IsMinimalCounterexample.no_33433_path`, `IsMinimalCounterexample.no_3343433_path`, `IsMinimalCounterexample.card_three_neighbors_le_two_of_deg_four`, `IsMinimalCounterexample.no_4343_cycle`, `IsMinimalCounterexample.no_43343_cycle`, `IsMinimalCounterexample.no_reducibleG5`.
  - Lemma 4.4 (L705–708): `IsMinimalCounterexample.two_fourFaces_inter_fourVertex`.
- `Papers/arxiv_2201_12028/FaceIntersections.lean`:
  - Lemma 4.5 (L731–739, Figure 6 `4443-face1.png`): `IsMinimalCounterexample.no_4443_4433_inter`.
  - Lemma 4.6 (L752–760, Figure 7 `4443-face2.png`): `IsMinimalCounterexample.no_4443_4353_inter`.
  - Lemma 4.7 (L768–771, Figure 8 `4443-face0.png`): `IsMinimalCounterexample.two_veryWeakFourVertex_not_on_4443_face`.
- `Papers/arxiv_2201_12028/WeakFourFaceHelpers.lean`, `WeakFourFaceCases.lean`, `WeakFourFace.lean`, `WeakFourFaceErratum.lean`:
  - Lemma 4.8 (L789–825, Figure 9 `1.png`, `2.png`, `3.png`): `IsMinimalCounterexample.at_most_two_weakFourVertex_on_4444_face`, together with `erratumGraph` (a `50`-vertex planar witness for the omitted chord `v₄–v₇` at L808).
- `Papers/arxiv_2201_12028/DischargingRules.lean`, `FourFaceCharges.lean`, `FiveFaceCharges.lean`:
  - Discharging rules R1–R6 (`dischargeWeight`, L837–875), Euler charge conservation (`sum_finalVertexCharge_add_finalFaceCharge_eq`), Observation 4.9 (L877–885, `IsMinimalCounterexample.five_neighbor_of_veryWeak_zero`), and nonnegativity of final vertex and face charges (`IsMinimalCounterexample.finalVertexCharge_nonneg`, `IsMinimalCounterexample.finalFaceCharge_nonneg`).
- `Papers/arxiv_2201_12028/Main.lean`:
  - Unified `(a, b)` theorem for `7 * b ≤ 2 * a`: `isMultiDpColorable_of_isWagnerPlanar`, `isMultiDpColorable_of_isTopologicallyPlanar`.
  - Theorem 1.8 (L193–196): `theorem_1_8`, `theorem_1_8_topological`.
  - Corollary 1.9 (L200–203): `corollary_1_9_strongFractionalChoiceNumber_le`, `corollary_1_9_strongFractionalChoiceNumber_le_topological` (and DP versions `corollary_1_9_strongFractionalDpChromaticNumber_le`, `corollary_1_9_strongFractionalDpChromaticNumber_le_topological`).
  - Joint non-vacuity witness: `erratumGraph_joint_witness`.

## Formalization Notes

During formalization of `2021-10-16.tex` (`arXiv:2201.12028v1`), five local subclaims or intermediate proof steps required minor side conditions or alternative arguments, one corollary statement contained a minor index slip, and Theorem 1.8 was generalized from `(7m, 2m)` to all `(a, b)` with `7 * b ≤ 2 * a` to establish Corollary 1.9; in every case, the paper's main statements (including Theorem 1.8 and Corollary 1.9) hold unconditionally and are proved in full:

1. **Lemma 2.4 part 2 (`2021-10-16.tex:307–308`)**: Shrinking `X` to `X' ⊆ X` does not preserve `(f, h)_X ⪯ (f, g)_G` when edges of `G` join `X'` to `X \ X'`. `not_lemB_part2_completeGraph_fin_two` constructs an explicit counterexample on `K₂` (`X = {0, 1}`, `X' = {0}`, `f = (2, 1)`, `g = (1, 1)`, `h = (0, 0)`), and `stronglyExtendable_subset` proves the sharp repair assuming no edges cross between `X'` and `X \ X'`.
2. **Lemma 2.5 (`2021-10-16.tex:324–329`)**: Pasting strongly extendable colorings across a cut-set `X` requires `X` to have no edges into `X₁ ∪ X₂` (in particular, holds when `X₁ ∪ X₂` is independent). `not_lemC_pathGraph_four` exhibits a counterexample on `P₄` (`X = X₁ = X₂ = {1, 2}`), while `stronglyExtendable_cut_union` and `stronglyExtendable_cut_union_of_isIndepSet` provide the sharp repairs.
3. **Corollary 2.7 (`2021-10-16.tex:422`)**: The source statement prints `k ≤ g(v₁), g(v₂)` instead of `k ≤ g(v₁), g(v₃)`, which is a typographical slip since `g'(vᵢ) = g(vᵢ) - k` for `i ∈ {1, 3}` and Lemma 2.6 applies with `h = (k, 0, k)` at `{v₁, v₃}`. `isMultiDpColorable_of_threePath_reduce` formalizes the intended sharp hypotheses `hk₁ : k ≤ g v₁` and `hk₃ : k ≤ g v₃`.
4. **Lemma 3.1 and Lemma 3.2 (`2021-10-16.tex:447–509`)**: The strong-extendability statement `(f, m)_{{v₁, v_k}} ⪯ (f, 2m)_G` in Lemma 3.1 (and the `k ≥ 4` step claiming `(f, (m, 0))_{{v₁, v_k}} ⪯ (f, 2m)_G`) fails on even-length paths such as `P₄` with `f = (3, 5, 5, 3)` at `m = 1` (`not_lem31_pathGraph_four`, `not_lem31_pathGraph_four_hzero`). The sharp repair `stronglyExtendable_alternatingPath` establishes strong extendability for alternating odd paths, yielding the unconditional DP-colorability of Lemma 3.1 (`isMultiDpColorable_path_3_4`), and Lemma 3.2 (`isMultiDpColorable_cycle_3_4`) is proved directly by pasting paths without invoking Lemma 2.4 or strong extendability on `P₄`.
5. **Lemma 3.4 (`2021-10-16.tex:551–552`)**: The intermediate cardinality inequality `|L₁(v₅) ∩ N_{H₁}(L₁(v₃)) ∩ N_{H₁}(L₁(v₄))| ≥ k` at line 552 does not hold in general (even under Convention 1, where every leaf color is matched into `L(v₅)`), as shown on `K_{1,4}` at `m = 2`, `k = 1` in `not_lem34_step552_starFour`. The statement of Lemma 3.4 itself (`isMultiDpColorable_starFour`) holds unconditionally via an inductive argument (`isMultiDpColorable_starFour_gen`).
6. **Lemma 4.8 (`2021-10-16.tex:808`)**: Line 808 asserts that each graph `G'` in Figure 9 appears as an induced subgraph without extra edges. In fact, triangle-freeness and absence of normally adjacent `4`-cycles allow extra chords between certain non-adjacent vertices of `G'` (such as `v₄–v₇` in Figure 9`(d)`), as witnessed explicitly by the `50`-vertex connected genus-`0` planar graph `erratumGraph` (`δ ≥ 3`, triangle-free, no normally adjacent `4`-cycles; `erratumGraphInduceFig9dChord`, `erratumGraph_has_4444_with_three_weak_4353`). `IsMinimalCounterexample.at_most_two_weakFourVertex_on_4444_face` still holds unconditionally because `Fig9Gadgets.lean`, `Fig9GadgetsBCanon.lean`, and `Fig9GadgetsB.lean` prove DP-colorability for all allowed chord configurations.
7. **Theorem 1.8 and Corollary 1.9 (`2021-10-16.tex:193–203`)**: While Theorem 1.8 is stated for pairs `(7m, 2m)`, Corollary 1.9 (`ch_f*(G) ≤ 7/2`) quantifies over all positive integers `a, b` with `a / b ≥ 7/2` (including odd `b`). `Main.lean` proves `(a, b)`-DP-colorability for all `a, b : ℕ` satisfying `7 * b ≤ 2 * a` (`isMultiDpColorable_of_isWagnerPlanar`, `isMultiDpColorable_of_isTopologicallyPlanar`), closing the deduction of both `ch_f*(G) ≤ 7/2` and `χ_DP**(G) ≤ 7/2`.

## Source & Attribution

- **Title**: *Multiple DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles*
- **Author(s)**: Huan Zhou, Xuding Zhu
- **Copyright**: Copyright © 2022 Huan Zhou, Xuding Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.12028 (`arXiv:2201.12028v1`); DOI: https://doi.org/10.1007/s00373-022-02575-y (*Graphs and Combinatorics*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
