# Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related Parameters

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hans L. Bodlaender, Carla Groenland, and Michał Pilipczuk,
*Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related Parameters*
(`arXiv:2208.12543`, compiled source `arXivApril2023.tex`), proved
unconditionally under standard Lean axioms across 90 modules in `namespace Papers.arxiv_2208_12543`
and re-exported by `Papers/arxiv_2208_12543.lean`.

## Source & Attribution

- **Title**: *Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related Parameters*
- **Author(s)**: Hans L. Bodlaender, Carla Groenland, Michał Pilipczuk
- **Copyright**: Copyright (c) 2022 Hans L. Bodlaender, Carla Groenland, and Michał Pilipczuk
- **Source**: https://arxiv.org/abs/2208.12543 (`arXiv:2208.12543`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

The formalization builds directly on canonical complexity-theoretic and combinatorial infrastructure
from `Mathlib`, `Cslib`, and `CslibFrontier`, including:
- `Cslib.Complexity` (`ComputableNat`, `ParameterizedReduction`, `FPT`, `ComputableInFPTTime`,
  `ComputableInPolyTime`, `PolyTimeReducible`, `WHierarchy`, `WSAT`, `WCS`, `WSAT_wComplete`,
  `WeightedCircuitSatisfiability`, `AClass`, `SigmaFOFormula`, `FirstOrderStructure`);
- `CslibFrontier.Computability.Machines.Turing.MultiTape` (`MultiTapeTM`, `ComputableInLogSpace`,
  `ComputableInSpace`, `ComputableInPL`, `PLReducible`, `XNLP`, `XSLP`, `encPair`, `encNat`,
  `encBool`, `encList`, `encBits`, `encUnary`, `encOption`, universal Turing machine simulation,
  stored-loop and logspace/space composition combinators);
- `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`, `SimpleGraph.IsAcyclic`,
  `SimpleGraph.ConnectedComponent`, `SimpleGraph.induce`).

## Theorem Map

| Paper result (`arXivApril2023.tex`) | Lean declaration (`Papers.arxiv_2208_12543`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:vertex_cover`, L111) | `thm_vertex_cover` | `VertexCoverW3.lean` |
| Theorem 2 (`thm:fvs`, L122) | `thm_fvs` | `FVSMem.lean` |
| Theorem 3 (`thm:oddW`, L129) | `thm_oddW_treedepth`, `thm_oddW_depthForest` | `ModulatorMem.lean` |
| Proposition 4 (`prop:S_inclusions`, L164) | `prop_S_inclusions` | `SHierarchy.lean` |
| Theorem 5 (`thm:listcol_even`, L178) | `thm_listcol_even` | `ListColoringMem.lean` |
| Theorem 6 (`theorem:df2`, L263) | `WeightedAntiMonotoneNormSAT_wComplete`, `WeightedMonotoneNormSAT_wComplete`, `WeightedNormSAT_wComplete` | `DowneyFellows.lean` |
| Theorem 7 (`theorem:df`, L269) | `WeightedAntiMonotoneSAT_wSATComplete` | `WSATAntiMonotone.lean` |
| Lemma 8 (`lemma:w3hard`, L277) & Claim (`cl:membershipw3`, L318) | `lemma_w3hard`, `anti3ToBinCSP_mem_iff` | `VertexCoverW3.lean` |
| Lemma 9 (`lem:vc_membership`, L356) | `lem_vc_membership` | `VertexCoverW3.lean` |
| Theorem 10 (`thm:machine-characterization`, L454) | `thm_machine_characterization`, `thm_machine_characterization_lang` | `XSLPMachine.lean` |
| Lemma 11 (`lem:regularization`, L522) | `exists_regular_AROSM` | `XSLPMachineReg.lean` |
| Lemma 12 (`lem:regular-reduction`, L527) | `mem_XSLP_of_regularAROSM` | `XSLPMachineRed.lean` |
| Lemma 13 (`lem:conon`, L534) | `exists_edgeLabeling_conon`, `edgeLabeling_conon_logSpace` | `UniversalTrees.lean`, `XSLPMachineCononLS.lean` |
| Lemma 14 (`lem:universal-tree`, L568) | `universalTree_universal`, `universalTree_numLeaves_le`, `computableInPL_universalTree` | `UniversalTrees.lean`, `XSLPMachineUTree.lean` |
| Lemma 15 (`lem:stronger-embedding`, L580) | `universalTree_stronger_embedding`, `universalTree2_stronger_embedding` | `UniversalTrees.lean`, `XSLPMachineUTree.lean` |
| Claim 16 (`cl:generate-block`, L598) | `cl_generate_block` | `XSLPMachineBlockGenSpace2.lean` |
| Theorem 17 (`thm:logic-characterization`, L751) | `thm_logic_characterization` | `XSLPLogic.lean` |
| Observation 18 (`obs:d_foldvc_relations`, L814) | `obs_d_foldvc_relations` | `GraphParams.lean` |
| Lemma 19 (`lem:fat-compute`, L820) | `lem_fat_compute` | `SHierarchyFPT.lean` |
| Lemma 20 (`lemma:w2d+1hard`, L910) & Claim (`cl:woddhardness`, L983) | `lemma_w2d_plus_1_hard`, `oddAntiToBinCSP_mem_iff` | `ModulatorHard.lean`, `ModulatorHardCore.lean` |
| Corollary 21 (`cor:w2d+1hard-treedepth`, L1036) | `cor_w2d_plus_1_hard_treedepth` | `ModulatorHard.lean` |
| Lemma 22 (`lemma:fvs-hardness`, L1043) | `lemma_fvs_hardness` | `FVSHard.lean` |
| Lemma 23 (`lemma:in`, L1058) | `lem_mod_treedepth_membership` | `ModulatorMem.lean` |
| Corollary 24 (`corollary:in2`, L1142) | `cor_mod_depthForest_membership` | `ModulatorMem.lean` |
| Lemma 25 (`lem:fvsmem`, L1148) | `lem_fvs_membership` | `FVSMem.lean` |
| Lemma 26 (`lem:listcol_vc_membership`, L1193) | `lem_listcol_vc_membership` | `ListColoringMem.lean` |
| Corollary 27 (`cor:listcol_even_membership`, L1311) | `cor_listcol_even_membership_treedepth`, `cor_listcol_even_membership_depthForest` | `ListColoringMem.lean` |
| Theorem 28 (`theorem:df2even`, L1337) | `WeightedMonotoneNormSAT_wComplete` | `DowneyFellows.lean` |
| Corollary 29 (`corollary:lcmod`, L1386) | `cor_listcol_mod_hard` | `ListColoringHard.lean` |
| Corollary 30 (depth-2 / FVS List Coloring hardness, L1415) | `cor_listcol_depth2_fvs_hard` | `ListColoringHard.lean` |
| Corollary 31 (List Coloring parameterized by treedepth, L1421) | `cor_listcol_td_xslp_complete` | `ListColoringTD.lean` |
| Corollary 32 (Precoloring Extension, L1434) | `cor_precoloring_extension` | `PrecoloringExt.lean` |

## Formalization Notes

During formalization of `arXivApril2023.tex`, several minor edge cases
and technical details in the preprint required careful handling; each is documented below together
with its compiling Lean 4 witness.

1. **Observation `obs:d_foldvc_relations` (`arXivApril2023.tex` line 814) — boundary case `m = 0`**:
   The preprint states that the `d`-fold vertex cover number `vc_d(G)` is bounded above by the size
   `m` of a minimum modulator to treedepth `d`. When `G` is a nonempty graph of treedepth `≤ d`
   (so the minimum modulator is empty, `m = 0`), a `d`-fold vertex cover still requires at least one
   nonempty bag (`vc_d(G) ≥ 1`, hence `vc_d(G) = 1 > 0 = m`). The formal witness
   `dFoldVertexCoverNum_two_singleton_gt_modToTreedepthNum` in `GraphParams.lean` exhibits this on
   the 1-vertex graph `K_1` for `d = 2` (`vc_2(K_1) = 1 > 0`). Accordingly,
   `obs_d_foldvc_relations` proves the sharp bound `vc_d(G) ≤ max 1 m` (and `vc_d(G) ≤ m` whenever
   `1 ≤ m`, proved in `dFoldVertexCoverNum_le_modToTreedepthNum`), which preserves all downstream
   parameterized reductions in `SHierarchy.lean`.

2. **Lemma `lem:stronger-embedding` (`arXivApril2023.tex` lines 580–590) — `h = 0` boundary**:
   The preprint states the leaf-count universal tree embedding for all `h ≥ 0` and `ℓ ≥ 1`. When
   `h = 0` and `ℓ ≥ 2`, the constructed universal tree has only `1` leaf (a single-vertex tree), so
   no tree with `ℓ ≥ 2` leaves can embed into it. The witness `stronger_embedding_zero_counterexample`
   in `UniversalTrees.lean` records this for `h = 0, ℓ = 2` (and a depth-2 tree with 2 leaves).
   `universalTree_stronger_embedding` holds for all `h ≥ 1` (and for `h = 0` when `ℓ = 1`), matching
   every application in Section 4.1 where `h ≥ 1`.

3. **Appendix B Lemma `lem:listcol_vc_membership` (`arXivApril2023.tex` lines 1242 & 1276) —
   cyclic interval wrap-around at `a = b`**:
   In the W[2]-membership encoding of List Coloring parameterized by vertex cover, the half-open
   cyclic interval `(a, b)` around a chosen color `c` in a sorted list becomes ambiguous when `a = b`
   (a single-element forbidden interval versus the full cycle). In `ListColoringMemCore.lean` and
   `ListColoringMemSem.lean`, the exterior sentinel tag `t + 1 = r` cleanly separates the two cases
   while preserving the 2-normalized formula structure and `O(k^2)` weight bound in
   `lem_listcol_vc_membership`.

4. **Appendix C Corollary `corollary:lcmod` (`arXivApril2023.tex` lines 1398 & 1405–1406) —
   reduction direction and disjoint color domains**:
   The proof text at lines 1405–1406 writes "from List Coloring ... to Binary CSP", inverting the
   intended direction (reducing Binary CSP with modulator to treedepth `d - 1` to List Coloring with
   modulator to treedepth `d`), and assigns `{c, c'}` to each forbidden-pair gadget vertex, which
   collapses to a singleton `{c}` if `u` and `v` share a color `c = c'`. In `ListColoringHard.lean`,
   we reduce from Binary CSP to List Coloring (matching the statement of `corollary:lcmod`) and tag
   domain colors by vertex (`(u, c)`), ensuring every forbidden-pair gadget list `{(u, c), (v, c')}`
   has size 2 and preserving all hardness corollaries (`cor_listcol_mod_hard`,
   `cor_listcol_depth2_fvs_hard`, `cor_listcol_td_xslp_complete`).

5. **Section 4.2 Theorem `thm:logic-characterization` (`arXivApril2023.tex` line 782) —
   guard placement in the `∀`-guided sentence**:
   In the reduction from `BinCSPTD` to model checking of `∀`-guided FO sentences on forest-shaped
   structures, line 782 places the `forest(x_1)` guard inside a conjunction in the consequent `ψ`
   rather than as an implication antecedent (`forest(x_1) → ψ`), which would require every element
   in the structure (not only elements in the forest) to satisfy `forest(x_1)`. The witness
   `tex782_conjunction_counterexample` in `XSLPLogicDefs.lean` exhibits a satisfiable 2-vertex
   Binary CSP instance on which the literal conjunction fails. Moving the `forest(x_1)` guard into
   the implication antecedent (`forest(x_1) → ...`, which remains `∀`-guided, as `forest` is an
   atomic guard) yields the exact equivalence proved in `thm_logic_characterization`
   (`XSLPLogic.lean`).

6. **Section 4.1 Machine Characterization (`arXivApril2023.tex` lines 454–725) — AROSM details**:
   - Our `AROSM k State` model (`XSLPMachineCore.lean`) fixes a finite number `k ≥ 1` of work tapes
     per machine, matching the standard multi-tape Turing machine convention in `CslibFrontier`.
   - In `ForallCompTree.contraction`, leaf children of a universal block are represented as leaves of
     the contracted ordered tree, aligning with lines 676–677 where each universal block corresponds
     to a node of the tree `T_{n,k}`.
   - In `XSLPMachineUTree.lean`, `universalTree2` enforces degree `≥ 2` at every internal node so
     that the guided block generator (`XSLPMachineBlockGen.lean`) always branches cleanly.
   - In `lem:regular-reduction` (`XSLPMachineRedDefs.lean`, `XSLPMachineRedFwd.lean`,
     `XSLPMachineRed.lean`), leaf domains explicitly check the accepting final-state condition
     `M.finalIndex c < d` (handling `f(k) = 0` cleanly), self-chunks enforce `relF(q_ℓ, q_ℓ)` on
     read-once stack prefixes, tuples track `(altCnt, lastPol)` to bound alternation faithfully, and
     the vertex-slot layout handles the conjunctive constraint overlap between slot `3K` and slot `0`
     at each tree node.
