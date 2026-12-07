# Formalization of *Results on the Small Quasi-Kernel Conjecture* (`arXiv:2207.12157`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, and Yacong Zhou, *"Results on the small quasi-kernel conjecture"* (`arXiv:2207.12157v1`, *Discrete Mathematics*, `main.tex`), verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

One minor missing hypothesis in Theorem 4 (`main.tex:283-286`, which omits `D.IsSinkFree`) is documented in `## Formalization Notes` alongside both a literal counterexample on `(⊥ : Digraph (Fin 1))` (`Papers.arxiv_2207_12157.unlabelled_thm_counterexample_finOne`) and the amended theorem under the intended sink-free hypothesis (`Papers.arxiv_2207_12157.exists_five_inNeighbors_or_two_indep_arcs_of_not_hasSmallQK`).

## Formalization Notes

### 1. Missing sink-freeness hypothesis in Theorem 4 (`main.tex:283-286`)

- **Compiled statement (`arXiv:2207.12157v1`, Theorem 4, `main.tex:283-286`)**:
  > *Let $D$ be a digraph with no small quasi-kernel. Then $D$ contains a vertex with at least 5 in-neighbours (at least $3$ of which form an independent set) or two independent arcs such that each vertex of the two arcs has at least $4$ in-neighbours, $3$ of which form an independent set.*
- **Issue**: As stated at `main.tex:283-286`, the hypothesis that $D$ is sink-free (`D.IsSinkFree`) is omitted, whereas the surrounding conjecture on the preceding line (`main.tex:281`), the earlier theorems (Theorem 2 and Theorem 3), and the proof at `main.tex:288-291` (via Equation (2) and the sink-free reduction on $A = Q \setminus M_1$) all rely on sink-freeness. Without `D.IsSinkFree`, the single-vertex edgeless digraph $K_1$ (`(⊥ : Digraph (Fin 1))`) is loopless and has no small quasi-kernel (its only quasi-kernel is the full vertex set of size $1 > 1/2$), yet it has no arcs and every vertex has in-degree $0$.
- **Formalized counterexample**: `Papers.arxiv_2207_12157.unlabelled_thm_counterexample_finOne` in [`AntiClaw.lean`](Papers/arxiv_2207_12157/AntiClaw.lean), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), shows `(⊥ : Digraph (Fin 1))` is loopless, satisfies `¬ HasSmallQK (⊥ : Digraph (Fin 1))`, and fails both disjuncts of the conclusion.
- **Formalized statement**: `Papers.arxiv_2207_12157.exists_five_inNeighbors_or_two_indep_arcs_of_not_hasSmallQK` in [`AntiClaw.lean`](Papers/arxiv_2207_12157/AntiClaw.lean), verified under standard Lean axioms, adds `(hD_sf : D.IsSinkFree)` and formalizes the full proof from `main.tex:287-304`.

## Source & Attribution

- **Title**: *Results on the small quasi-kernel conjecture*
- **Author(s)**: Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, Yacong Zhou
- **Copyright**: Copyright © 2023 Jiangdong Ai, Stefanie Gerke, Gregory Gutin, Anders Yeo, Yacong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.12157 (`arXiv:2207.12157v1`); DOI: https://doi.org/10.1016/j.disc.2023.113435; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2207_12157`, exported by [`../arxiv_2207_12157.lean`](Papers/arxiv_2207_12157/).
- Canonical carriers (`Digraph`, `IsQuasiKernel`, `IsMinimalQuasiKernel`, `HasSmallQuasiKernel`, `SmallQuasiKernelConjecture`, `IsKernelSet`, `IsKernelPerfectSet`, `IsTournament`, `rotationalTournament`) are imported directly from `PaperLib.Combinatorics.Digraph.QuasiKernelConjecture` and `PaperLib.Combinatorics.Digraph.TournamentSemidegree`.
- Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2207_12157/Defs.lean) | Standing notions (`IsSmallQuasiKernel`, `HasSmallQK`, `IsGoodQuasiKernel`, `IsSemicomplete`, `IsOneWaySplit`), gadget digraphs ($\vec{K}_{1,3}$, $\vec{K}_{3,1}$, $\vec{K}_{4,1}$, $\vec{K}_{4,1}^+$, $D^*$), composition `digraphComp`, matching setup, and Section 2 observations |
| [`AntiClaw.lean`](Papers/arxiv_2207_12157/AntiClaw.lean) | Section 2 anti-claw-free theorem (Theorem 2), forbidden $\vec{K}_{4,1}/\vec{K}_{4,1}^+$ theorem (Theorem 3), $\Delta^- \le 3$ corollary, and Theorem 4 counterexample + sink-free repair (`main.tex:283-304`) |
| [`FourColorable.lean`](Papers/arxiv_2207_12157/FourColorable.lean) | Section 3 two-step kernel lemma (Lemma 5), Kostochka–Luo–Shan kernel-perfect partition theorem (Theorem 6), and 4-colorable digraph corollaries |
| [`GoodQuasiKernel.lean`](Papers/arxiv_2207_12157/GoodQuasiKernel.lean) | Section 4 good quasi-kernel theorem (Theorem 7), van Hulst kernel corollary (Corollary 8), $D^*$ kernel-free family (Proposition 9), $C_3$ counterexamples, and Proposition 10 |
| [`OneWaySplit.lean`](Papers/arxiv_2207_12157/OneWaySplit.lean) | Section 5 maximal in-neighborhood lemma (Lemma 11), one-way split $(n+3)/2 - \sqrt{n}$ upper bound (Theorem 12, Part 1), and infinite sharpness family `oneWaySplitSharpDigraph` (Theorem 12, Part 2) |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2207_12157.*`) |
|:--- |:--- |
| Conjecture 1 (`main.tex:51-53`) | `Digraph.SmallQuasiKernelConjecture` (upstream `PaperLib`); `hasSmallQK_iff_hasSmallQuasiKernel` (`Defs.lean`) |
| Small / good / semicomplete / split defs (`main.tex:55-103`) | `IsSmallQuasiKernel`, `HasSmallQK`, `IsGoodQuasiKernel`, `IsSemicomplete`, `IsOneWaySplitPartition`, `IsOneWaySplit` (`Defs.lean`) |
| Figures 1, 2, 4, 5, 6 | `dirClawFinFour`, `dirAntiClawFinFour`, `dirK41FinFive`, `dirK41PlusFinFive`, `digraphDStarFinSix` (`Defs.lean`) |
| Matching setup & Observations 1–4 (`main.tex:117-202`) | `IsDirectedMatching`, `IsMaximalDirectedMatching`, `openInNeighborSet_matchingHeadSet_eq`, `isQuasiKernel_induce_sdiff_matchingHeadCompl`, `isSinkFree_induce_sdiff_subset_matchingHeadCompl`, `not_adj_of_isMinimalQuasiKernel_mem_sdiff`, `isQuasiKernel_union_twoStep_sdiff` (`Defs.lean`) |
| Theorem 2 (`main.tex:185-193`) | `exists_small_quasiKernel_of_antiClawFree`, `hasSmallQuasiKernel_of_antiClawFree` (`AntiClaw.lean`) |
| Theorem 3 (`main.tex:254-279`) | `exists_small_quasiKernel_of_no_dirK41_dirK41Plus`, `hasSmallQuasiKernel_of_no_dirK41_dirK41Plus` (`AntiClaw.lean`) |
| Corollary $\Delta^- \le 3$ (`main.tex:281`) | `exists_small_quasiKernel_of_inDegree_le_three`, `hasSmallQuasiKernel_of_inDegree_le_three` (`AntiClaw.lean`) |
| Theorem 4 (`main.tex:283-304`) | `unlabelled_thm_counterexample_finOne` (counterexample without sink-freeness) & `exists_five_inNeighbors_or_two_indep_arcs_of_not_hasSmallQK` (repaired under `D.IsSinkFree`) (`AntiClaw.lean`; see `## Formalization Notes`) |
| Lemma 5 (`main.tex:310-318`) | `exists_small_quasiKernel_of_twoStep_has_kernel`, `hasSmallQuasiKernel_of_twoStep_has_kernel` (`FourColorable.lean`) |
| Theorem 6 & 4-colorable corollaries (`main.tex:55, 321-333`) | `exists_quasiKernel_card_bound_of_kernelPerfect_partition`, `exists_quasiKernel_card_bound_of_kernelPerfect_partition_real`, `exists_quasiKernel_card_bound_of_four_colorable`, `exists_small_quasiKernel_of_four_colorable`, `hasSmallQuasiKernel_of_four_colorable` (`FourColorable.lean`) |
| Theorem 7 (`main.tex:340-345`) | `IsGoodQuasiKernel.hasSmallQK`, `exists_small_quasiKernel_of_isGoodQuasiKernel`, `hasSmallQuasiKernel_of_isGoodQuasiKernel` (`GoodQuasiKernel.lean`) |
| Corollary 8 (`main.tex:349-359`) | `isGoodQuasiKernel_of_isKernelSet`, `exists_small_quasiKernel_of_exists_isKernelSet`, `hasSmallQuasiKernel_of_exists_isKernelSet` (`GoodQuasiKernel.lean`) |
| Digraph composition (`main.tex:361-365`) | `digraphComp`, `isLoopless_digraphComp`, `isSinkFree_digraphComp`, `connected_digraphComp` (`Defs.lean`) |
| Proposition 9 ($D^*$ family, `main.tex:406-419`) | `connected_digraphDStarFinSix`, `not_exists_isKernelSet_digraphDStarFinSix`, `isGoodQuasiKernel_digraphDStarFinSix`, `not_exists_isKernelSet_comp_digraphDStar`, `exists_isGoodQuasiKernel_comp_digraphDStar`, `exists_infinite_connected_kernelFree_goodQuasiKernel` (`GoodQuasiKernel.lean`) |
| $C_3$ remark (`main.tex:420`) | `not_exists_isGoodQuasiKernel_cycTournamentFinThree`, `not_exists_isGoodQuasiKernel_comp_cycTournamentFinThree_bot`, `exists_infinite_loopless_no_goodQuasiKernel` (`GoodQuasiKernel.lean`) |
| Proposition 10 (`main.tex:422-428`) | `exists_isGoodQuasiKernel_digraphComp`, `exists_small_quasiKernel_digraphComp`, `hasSmallQuasiKernel_digraphComp` (`GoodQuasiKernel.lean`) |
| Lemma 11 (`main.tex:445-450`) | `isQuasiKernel_singleton_of_maximal_inNeighborSet`, `isQuasiKernel_singleton_of_forall_inNeighborSet_subset`, `exists_maximal_inNeighborSet`, `exists_isQuasiKernel_singleton_of_isSemicomplete` (`OneWaySplit.lean`) |
| Theorem 12 Part 1 (`main.tex:459-536`) | `exists_quasiKernel_le_sqrt_bound_of_isOneWaySplit`, `exists_small_quasiKernel_of_isOneWaySplit`, `hasSmallQuasiKernel_of_isOneWaySplit` (`OneWaySplit.lean`) |
| Theorem 12 Part 2 (`main.tex:461, 539-552`) | `oneWaySplitSharpDigraph`, `card_oneWaySplitSharpDigraph`, `isLoopless_oneWaySplitSharpDigraph`, `isSinkFree_oneWaySplitSharpDigraph`, `isOneWaySplit_oneWaySplitSharpDigraph`, `le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph`, `sqrt_bound_le_ncard_of_isQuasiKernel_oneWaySplitSharpDigraph`, `exists_quasiKernel_eq_sqrt_bound_oneWaySplitSharpDigraph`, `exists_infinite_oneWaySplit_sharp` (`OneWaySplit.lean`) |
