# Formalization of *Extension of Simple Algorithms to the Matroid Secretary Problem* (`arXiv:2211.02755`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Simon Park, *Extension of Simple Algorithms to the Matroid
Secretary Problem* (`arXiv:2211.02755v1`), proved unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero
`native_decide`, and zero megatheorem or conjecture axioms. All declarations live inside
`namespace Papers.arxiv_2211_02755`, reusing canonical matroid, graph, greedy-algorithm, and
probability carriers from `Mathlib`, `TauCeti`, and `Cslib`.

## Source & Attribution

- **Title**: *Extension of Simple Algorithms to the Matroid Secretary Problem*
- **Author(s)**: Simon Park
- **Copyright**: Copyright © 2022 Simon Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02755 (`arXiv:2211.02755v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2211_02755.MatroidMWB` | Max-weight basis (`mwb`, `mwbOn`), Section 2.1 greedy properties (bridged to `Cslib.Algorithms.Lean.Matroid.greedyMaxBasis`), and Section 2.2 matroid lemmas |
| `Papers.arxiv_2211_02755.Framework` | Continuous arrival model (`arrivalMeasure` via `TauCeti.Probability.uniformMeasure`), `OnlineMSPAlgo`, utility & probability competitive ratios, Forbidden Sets & Strong Forbidden Sets |
| `Papers.arxiv_2211_02755.ForbiddenSetsTheorem` | Unconditional proof of Theorem 18 (Soto–Turkieltaub–Verdugo 2021) for both `k = 1` (`1/e`) and `k ≥ 2` (`k^(-k/(k-1))`) |
| `Papers.arxiv_2211_02755.GreedyAndSamples` | `IsGreedyAlgo`, `IsOnlineGreedyAlgo`, `sampleContractedAlgo`, `sampleAlgo`, `virtualAlgo`, and Section 4.1–4.2 classification theorems |
| `Papers.arxiv_2211_02755.ForbiddenSetsLowerBound` | Section 4.5 refinement and counterexample for Lemma 45 and proof of Theorem 46 on the doubled-triangle graphic matroid |
| `Papers.arxiv_2211_02755.HatGraph` | Hat Graph `H_n` (`hatGraph`, `hatMatroid`, `IsHatWeight`), Claw Blocker lemmas, Strong Forbidden Sets of size `2`, and `1/4` probability competitive ratio for Virtual Algorithm |
| `Papers.arxiv_2211_02755.ModifiedHatGraph` | Modified Hat Graph (`modHatGraph`, `modHatMatroid`, `IsModHatWeight`), 2-coloring reachability & `mwbOn` characterizations, and refinement + counterexample for Lemma 39 |
| `Papers.arxiv_2211_02755.ModifiedHatGraphProb` | Independent coordinate-block probability lemmas, refinement + odd-`n` counterexample for Lemma 41, and Section 4.4 impossibility theorem (Theorem 43) for Virtual Algorithm |
| `Papers.arxiv_2211_02755.HatGraphGreedyCore` | Deterministic Hat Graph Greedy blocker lemmas, finite urn strategy lemma (`card_urn_win_le`), and Markov/Chebyshev concentration for independent coordinate blocks |
| `Papers.arxiv_2211_02755.HatGraphGreedyLowerBound` | Unconditional proof of Theorem 22 (Section 3.4, Bahrani–Beyhaghi–Singla–Weinberg 2022) that no online Greedy Algorithm achieves a constant utility or probability competitive ratio on the Hat Graph |
| `Papers.arxiv_2211_02755.Witnesses` | Concrete intended-domain non-vacuity witnesses (`n = 3`) and the `hatGraph 3` proof-formula witness for Proposition 36 |
| `Papers.arxiv_2211_02755` | Umbrella re-export module |

## Correspondence with `main.tex` (`arXiv:2211.02755v1`)

All Lean declarations below reside in `namespace Papers.arxiv_2211_02755` unless prefixed with an
upstream namespace (`Mathlib`, `TauCeti`, `Cslib`).

| Source item (`main.tex` lines) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Sec. 2.1 Defs. 1, 4–8 & Examples 2–3 (`L102–138`): matroid, uniform, graphic, rank, span, basis, restrict, contract | `Matroid`, `Matroid.unif`, `Graph.cycleMatroid` + `graphOfEnds`, `Matroid.rk`, `Matroid.closure`, `Matroid.IsBase`, `Matroid.restrict`, `Matroid.contract` | Upstream canonical carriers |
| Def. 9 (`L140–146`): Max-weight basis `MWB(M)`, `MWB(S)` | `mwb`, `mwbOn` (`MatroidMWB.lean`) | Faithful |
| Lemma 10 (`L148–159`) & Alg. 1 (`L161–174`) | `lemma_greedyAlgo_basis_iff_card`, `lemma_greedyAlgo_rk_submod`, `lemma_greedyAlgo_rk_insert`, `lemma_greedyAlgo_closure_mono`, `lemma_greedyAlgo_mwb_eq_greedyMaxBasis` (linked to `Cslib.Algorithms.Lean.Matroid.greedyMaxBasis`), `sum_le_mwb_and_lt_of_ne`, `lemma_greedyAlgo_mem_mwb_iff` (`MatroidMWB.lean`) | Faithful |
| Lemma 11 (`L179–185`) | `lemma_spanTheSame` (`MatroidMWB.lean`) | Faithful |
| Lemma 12 (`L187–201`) | `lemma_mwbInSubset`, `lemma_mwbInSubset_top` (`MatroidMWB.lean`) | Faithful |
| Lemma 13 (`L203–227`) | `lemma_mwbKickOutOne` (`MatroidMWB.lean`) | Faithful |
| Prop. 14 (`L231–271`) | `prop_mwbIsMWBofMWB` (`MatroidMWB.lean`) | Faithful |
| Sec. 3.1 (`L278–281`): Continuous arrival model, `V_t`, `S`, `A`, `A_t` | `arrivalMeasure` (via `TauCeti.Probability.uniformMeasure`), `arrivedBefore`, `sampleSet`, `OnlineMSPAlgo`, `acceptedBefore` (`Framework.lean`) | Faithful |
| Defs. 15–16 (`L286–294`): Utility & probability competitive ratios | `HasUtilityCompRatio`, `HasProbCompRatio`, `HasProbCompRatio.hasUtilityCompRatio` (`Framework.lean`) | Faithful |
| Def. 17 (`L301–306`): Forbidden Sets of size `k` | `HasForbiddenSets` (`Framework.lean`) | Faithful |
| Thm. 18 (`L310–320`, from STV 2021) | `forbiddenSets_prob_lower_bound`, `thm_forbiddenSetsConstant_one`, `thm_forbiddenSetsConstant_ge_two` (`ForbiddenSetsTheorem.lean`) | Faithful (proved unconditionally) |
| Def. 19 (`L325–336`): Greedy Algorithm for MSP | `IsGreedyAlgo`, `IsOnlineGreedyAlgo` (`GreedyAndSamples.lean`) | Faithful |
| Def. 21 (`L346–358`): Hat Graph `H_n` | `HatVertex`, `HatEdge`, `hatGraph`, `hatMatroid`, `IsHatWeight`, `hatWeight`, `isHatWeight_hatWeight` (`HatGraph.lean`) | Faithful |
| Thm. 22 (`L381–383`, from BBSW 2022): No constant ratio for Greedy Algorithms on Hat Graph | `thm_hatGraphGreedy_uniform_vanishing`, `thm_hatGraphGreedy_no_const_comp_ratio` (`HatGraphGreedyLowerBound.lean`) | Faithful (proved unconditionally) |
| Defs. 23–24 (`L395–411`): `SAMPLE-CONTRACTED` and `SAMPLE` | `sampleContractedAlgo`, `sampleAlgo` (`GreedyAndSamples.lean`) | Faithful |
| Lemma 25 (`L417–427`) | `lemma_sampleContracted1` (`GreedyAndSamples.lean`) | Faithful |
| Lemma 26 (`L429–443`) | `lemma_sampleContracted2` (`GreedyAndSamples.lean`) | Faithful |
| Thm. 27 (`L446–448`): `SAMPLE-CONTRACTED` is a Greedy Algorithm | `thm_sampleContracted_isOnlineGreedyAlgo`, `thm_sampleContracted_isGreedyAlgo` (`GreedyAndSamples.lean`) | Faithful |
| Thm. 28 (`L451–462`): `SAMPLE` is not a Greedy Algorithm | `thm_sampleNotGreedyAlgo` (`GreedyAndSamples.lean`) | Faithful |
| Def. 29 (`L482–493`): Virtual Algorithm for MSP | `virtualAlgo` (`GreedyAndSamples.lean`) | Faithful |
| Prop. 30 (`L497–505`) | `prop_chooseTopElement` (`GreedyAndSamples.lean`) | Faithful |
| Lemma 31 (`L507–513`) | `lemma_virtualChooseTopElement` (`GreedyAndSamples.lean`) | Faithful |
| Thm. 32 (`L516–518`): Virtual Algorithm is not a Greedy Algorithm | `thm_virtualNotGreedyAlgo` (`GreedyAndSamples.lean`) | Faithful |
| Lemma 33 (`L529–539`) | `lemma_virtualHatGraphConstant1` (`HatGraph.lean`) | Faithful |
| Lemma 34 (`L541–547`) | `lemma_virtualHatGraphConstant2` (`HatGraph.lean`) | Faithful |
| Prop. 35 (`L549–562`) | `prop_virtualHatGraphConstant` (`HatGraph.lean`) | Faithful |
| Prop. 36 (`L569–590`) | `hatVirtualForbiddenSet`, `prop_virtualAlgoForbiddenSets` (`HatGraph.lean`), `witness_propVirtualAlgoForbiddenSets_literal_b2_insufficient` (`Witnesses.lean`) | Faithful (see Formalization Notes) |
| Thm. 37 (`L593–596`): Virtual Algorithm obtains `1/4` on Hat Graph | `thm_virtualHatGraphConstant` (`HatGraph.lean`) | Faithful |
| Def. 38 (`L601–613`): Modified Hat Graph | `ModHatVertex`, `ModHatEdge`, `modHatGraph`, `modHatMatroid`, `IsModHatWeight`, `modHatWeight`, `isModHatWeight_modHatWeight` (`ModifiedHatGraph.lean`) | Faithful |
| Lemma 39 (`L640–650`) | `lemma_virtualModifiedHatGraphNotConstant1`, `counterexample_virtualModifiedHatGraphNotConstant1_unrepaired` (`ModifiedHatGraph.lean`) | Repaired with counterexample (see Formalization Notes) |
| Lemma 40 (`L653–659`) | `lemma_virtualModifiedHatGraphNotConstant2` (`ModifiedHatGraphProb.lean`) | Faithful |
| Lemma 41 (`L661–667`) | `lemma_virtualModifiedHatGraphNotConstant3`, `counterexample_virtualModifiedHatGraphNotConstant3_odd` (`ModifiedHatGraphProb.lean`) | Repaired with counterexample (see Formalization Notes) |
| Lemma 42 (`L670–672`): `lim p_n = lim q_{n,t} = 1` | `lemma_virtualModifiedHatGraph_tendsto_one` (`ModifiedHatGraphProb.lean`) | Faithful |
| Thm. 43 (`L676–690`): Virtual Algorithm has no constant ratio on Modified Hat Graph | `thm_virtualModifiedHatGraph_uniform_vanishing`, `thm_virtualModifiedHatGraph_tendsto_zero`, `thm_virtualModifiedHatGraph_no_const_comp_ratio` (`ModifiedHatGraphProb.lean`) | Faithful |
| Def. 44 (`L698–703`): Strong Forbidden Sets of size `k` | `HasStrongForbiddenSets`, `HasStrongForbiddenSets.hasForbiddenSets` (`Framework.lean`) | Faithful |
| Lemma 45 (`L706–712`) | `lemma_forbiddenFirstAfterSample`, `counterexample_forbiddenFirstAfterSample_unrepaired` (`ForbiddenSetsLowerBound.lean`) | Repaired with counterexample (see Formalization Notes) |
| Thm. 46 (`L714–722`): No Strong Forbidden Sets of size `1` on graphic matroids | `doubledTriangleGraph`, `doubledTriangleMatroid`, `doubledTriangleWeight`, `thm_strongForbiddenSetsSize1` (`ForbiddenSetsLowerBound.lean`) | Faithful (with `0 < alg.p < 1`; see Formalization Notes) |

## Formalization Notes

During formalization of `main.tex` (`arXiv:2211.02755v1`), four localized statement or
proof-formula refinements were identified and addressed while preserving every main theorem of the
paper:

1. **Lemma 45 (`main.tex:706–712`, `arXiv:2211.02755v1`)**:
   The text states that any algorithm with the Forbidden Sets property always accepts the first
   element `u` arriving after the sampling phase, omitting the precondition
   `u ∈ MWB(V_{t(u)} ∪ {u})` from the definition of Forbidden Sets (Definition 17, `main.tex:304`).
   Without that condition, Dynkin's algorithm (`sampleAlgo`) on the 1-uniform matroid `U_{1, 2}`
   with weights `1 < 2` has Strong Forbidden Sets of size `1` for every `p ∈ (0, 1)`, yet rejects
   the lighter element `0` when `1 ∈ S` and `0` arrives first after `p` (verified in
   `Papers.arxiv_2211_02755.counterexample_forbiddenFirstAfterSample_unrepaired`). Adding the
   sharp hypothesis `u ∈ MWB(S ∪ {u})` gives
   `Papers.arxiv_2211_02755.lemma_forbiddenFirstAfterSample`, which suffices directly in the proof
   of Theorem 46 (`thm_strongForbiddenSetsSize1`).

2. **Lemma 39 (`main.tex:640–650`, `arXiv:2211.02755v1`)**:
   The text asserts that under conditions (1) and (2) for a claw `i`, the Virtual Algorithm accepts
   both `1_i` and `4_i`, without checking whether `A_{t(4_i)} ∪ {4_i}` is independent. On the
   3-claw Modified Hat Graph (`modHatGraph 3`), an earlier claw can already be accepted into
   `A_{t(4_i)}` and connect `v_t` to `v_b`, causing `A_{t(4_i)} ∪ {4_i}` to contain a cycle so that
   the Virtual Algorithm rejects `4_i` (verified for every `p ∈ (0, 1)` in
   `Papers.arxiv_2211_02755.counterexample_virtualModifiedHatGraphNotConstant1_unrepaired`). The
   repaired lemma `Papers.arxiv_2211_02755.lemma_virtualModifiedHatGraphNotConstant1` proves that
   `1_i` is always accepted, `4_i` is accepted if and only if `A_{t(4_i)} ∪ {4_i}` is independent,
   and unconditionally `e_∞` is rejected (because either `{1_i, 4_i}` or an existing path in
   `A_{t(4_i)}` connects `v_t` to `v_b` before `e_∞` arrives), preserving Theorem 43 in full.

3. **Lemma 41 (`main.tex:661–667`, `arXiv:2211.02755v1`)**:
   The text writes the exponent of the probability `q_{n, t}` over claws `i ∈ {1, …, n}` with
   `i > ⌊n / 2⌋` as `⌊n / 2⌋`, whereas there are `n - ⌊n / 2⌋ = ⌈n / 2⌉` such indices. For odd `n`
   these values differ, e.g. at `n = 1` the literal exponent yields `0` while the true probability
   is `p (τ - p)^3 / 6 > 0` (verified in
   `Papers.arxiv_2211_02755.counterexample_virtualModifiedHatGraphNotConstant3_odd`). The exact
   identity with exponent `n - n / 2` is proved in
   `Papers.arxiv_2211_02755.lemma_virtualModifiedHatGraphNotConstant3`, and its limit as `n → ∞`
   remains `1` (`lemma_virtualModifiedHatGraph_tendsto_one`), preserving Theorem 43 verbatim.

4. **Proof-formula refinement in Proposition 36 (`main.tex:569–590`, `arXiv:2211.02755v1`)**:
   The proposition itself is true as stated and proved in
   `Papers.arxiv_2211_02755.prop_virtualAlgoForbiddenSets`. However, the piecewise formula in the
   source proof (`main.tex:578–581`) lists `{t_1, b_1}` for `u = e_∞` (even when `{t_1, b_1} ⊈ Y`)
   and the singleton `{b_j}` for the leading-claw cases `u = t_i` and `u = b_i`. On `hatGraph 3`,
   sampling only `b_2` (while `t_2` arrives after `p`) does not prevent claw `3` from being
   accepted before `t_2` arrives, blocking `t_1` when it arrives (witnessed in
   `Papers.arxiv_2211_02755.witness_propVirtualAlgoForbiddenSets_literal_b2_insufficient`).
   Using the 2-element forbidden set `{t_{j*}, b_{j*}}` for the leftmost complete claw `j*` in `Y`
   (when `u = e_∞`) and `{t_j, b_j}` for the next complete claw `j > i` in `Y` (when `u = t_i, b_i`
   is the leading complete claw) preserves the size bound `≤ 2` and makes the Strong Forbidden Sets
   proof completely valid via the generalized Claw Blocker lemma
   `lemma_virtualHatGraph_clawBlocker_ge`.

5. **Conventions & Implicit Hypotheses**:
   Claw indices use Lean's 0-based `Fin n` (`0, …, n - 1` corresponding to `1, …, n` in `main.tex`).
   In Section 3.4, the unconditional formalization of Theorem 22 (Bahrani–Beyhaghi–Singla–Weinberg
   2022, `thm_hatGraphGreedy_no_const_comp_ratio`) is stated for causal online Greedy Algorithms
   (`IsOnlineGreedyAlgo`, matching the irrevocable online arrival model of Section 3.1 and
   satisfied by `SAMPLE-CONTRACTED` via `thm_sampleContracted_isOnlineGreedyAlgo`), and rules out
   both utility and probability constant competitive ratios simultaneously.
   In Section 4.5, Theorem 46 (`thm_strongForbiddenSetsSize1`) makes explicit the non-degeneracy
   hypothesis `0 < alg.p < 1` on the sampling threshold `alg.p` (which is implicit in the proof of
   Theorem 46, where elements must be able to arrive both inside and after the sampling phase; at
   the degenerate endpoints `alg.p = 0` or `alg.p = 1`, Strong Forbidden Sets of size `1` holds
   trivially without yielding a constant competitive ratio).
