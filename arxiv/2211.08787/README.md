# On Minimization and Learning of Deterministic $\omega$-Automata in the Presence of Don't Care Words (`arXiv:2211.08787`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of all 20 compiled definitions, propositions, lemmas,
theorems, and corollaries of Christof Löding and Max Philip Stachon, *"On Minimization and Learning
of Deterministic $\omega$-Automata in the Presence of Don't Care Words"* (`arXiv:2211.08787`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2211_08787`.

## Source & Attribution

- **Title**: *On Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words*
- **Author(s)**: Christof Löding, Max Philip Stachon
- **Copyright**: Copyright © 2022 Christof Löding, Max Philip Stachon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.08787 (`arXiv:2211.08787`); DOI: https://doi.org/10.46298/fi.10322
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All 20 compiled items in `main.tex` (plus concrete witnesses for
Figures 1–2 and active learning) are formalized faithfully with zero `sorry`s and zero external
axioms, reusing upstream automata, $\omega$-language, right-congruence, and complexity-theory
carriers directly from:

- `Mathlib`: finite sets, `Fintype`, `SimpleGraph.Colorable`, `Relation.ReflTransGen`/`TransGen`,
  and filter-based asymptotic properties.
- `Cslib`: `Cslib.Automata.DA`, `Cslib.Automata.DA.Buchi`, `Cslib.Automata.DA.Muller`,
  `Cslib.Automata.FLTS`, `Cslib.ωSequence`, `Cslib.ωSequence.infOcc`, and `Cslib.ωLanguage`.
- `CslibFrontier`: `Cslib.Automata.Language.RightCongruence`
  (`CslibFrontier.Automata.RightCongruence`), `ComputableInPolyTime` and binary/list encodings
  (`CslibFrontier.Complexity.PolyTime`), `NPHard` and `PolyTimeReducible`
  (`CslibFrontier.Complexity.NPComplete`), and `ThreeColoring` / `ThreeColoring_npHard`
  (`CslibFrontier.Complexity.ThreeColoring`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2211_08787.lean` | Root export module for `Papers.arxiv_2211_08787`. |
| `Papers/arxiv_2211_08787/Defs.lean` | `DCA`, `DPA`, `IsWeak`, MSCCs, `DAHom`, `DAIso`, ultimately periodic words, and `exists_upWord_infOcc_eq`. |
| `Papers/arxiv_2211_08787/Congruence.lean` | `DEquiv`, `dEquivRel`, `HasTrivialRightCongruence`, `dCongruence`, `dCongruenceDA`, `HasInformativeDCongruence`, `HasIRC`, `InIB`/`InIC`/`InIP`/`InIM`, `IsDMinimal*`. |
| `Papers/arxiv_2211_08787/Encodings.lean` | Concrete finite representations (`FinTS`, `FinDPA`, `FinDBA`, `FinDCA`), polynomial-time encodings, and polynomial-time reachability. |
| `Papers/arxiv_2211_08787/WeakMinimization.lean` | WDBA $D$-minimization (**Theorem `t1`**) and Figure 2 non-uniqueness / non-IRC DBA counterexamples (**Proposition `obs_not_uniqe`**). |
| `Papers/arxiv_2211_08787/PriorityOracle.lean` | Parity consistency (**Lemma `lem:consistent-parity`**), Bohn & Löding 2021 subset-parity-oracle algorithm (**Theorem `thm:subset-priority-oracle`**), and Büchi/co-Büchi criteria. |
| `Papers/arxiv_2211_08787/PriorityOptimization.lean` | Polynomial-time subset-parity oracle (**Lemma `lem:poly-subset-priority-oracle`**), quotient/standard don't-care priority optimization (**Theorem `thm:prio-opt`**), and Figure 1 witness. |
| `Papers/arxiv_2211_08787/DCongruenceQuotient.lean` | Polynomial-time reachable restriction, state $D$-equivalence test, and $D$-congruence quotient transition system construction. |
| `Papers/arxiv_2211_08787/IRCDecision.lean` | Polynomial-time decision and construction procedures for $\mathbb{IP}(D)$, $\mathbb{IB}(D)$, $\mathbb{IC}(D)$ (**Theorem `thm:decide-IRCD`**) and the $D = \emptyset$ corollary (`main.tex:400-402`). |
| `Papers/arxiv_2211_08787/NPHardnessGraph.lean` | Graph-coloring gadgets $\mathcal{A}_G$ and $\mathcal{D}_G$, IRC proof (`main.tex:618-623`), and $k$-colorability equivalence (**Lemma `lem:colorG2`**). |
| `Papers/arxiv_2211_08787/NPHardness.lean` | Decision problems (`def:d-min_w_irc`) and polynomial-time Karp reductions from `ThreeColoring` (**Theorem `thm:NPhard`**). |
| `Papers/arxiv_2211_08787/ActiveLearningCore.lean` | `UPWord`, `MATTeacher`, `ObsTable`, **Lemma `lem:isomorphic`**, **Lemma `lem:consistent`**, marking, **Lemma `lem:conflict`**, and **Lemma `lem:distinguish`**. |
| `Papers/arxiv_2211_08787/ActiveLearningTable.lean` | `initTable`, `addSuffixesToE`, `closeTable`, `closeTable_spec`, `resolveConflict`, and `resolveConflict_spec`. |
| `Papers/arxiv_2211_08787/ActiveLearning.lean` | `learnWDBA`, **Theorem `t2`** (`learnWDBA_spec`), `exists_matTeacher_of_dpa_dontCare`, and `learnWDBA_nonvacuous_witness`. |

## Source-to-Lean Mapping

Every compiled item in `main.tex` maps 1-to-1 to the following
declarations inside `namespace Papers.arxiv_2211_08787`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem `thm:prio-opt` (`L282-284`) | `genDontCarePriorityOpt`, `genDontCarePriorityOpt_spec`, `computableInPolyTime_genDontCarePriorityOpt`, `dontCarePriorityOpt`, `computableInPolyTime_dontCarePriorityOpt` | `PriorityOptimization` |
| Lemma `lem:consistent-parity` (`L296-298`) | `IsConsistentParity`, `dEquiv_iff_isConsistentParity` | `PriorityOracle` |
| Theorem `thm:subset-priority-oracle` (`L309-311`) | `oracleChain`, `oracleChain_construct_consistent`, `oracleChain_card_priorities_bound`, `solveParityList`, `solveParityList_spec`, `computableInPolyTime_solveParityList` | `PriorityOracle` |
| Lemma `lem:poly-subset-priority-oracle` (`L314-316`) | `subsetParityOracleAlg`, `mem_subsetParityOracleAlg_iff`, `computableInPolyTime_subsetParityOracleAlg` | `PriorityOptimization` |
| Definition `def:d-con` (`L354-356`) | `dEquivRel` | `Congruence` |
| Proposition `peq` (`L359-361`) | `dCongruence` | `Congruence` |
| Definition `def:inf-d-con` (`L365-369`) | `dCongruenceDA`, `HasInformativeDCongruence`, `HasIRC`, `InIB`, `InIC`, `InIP`, `InIM`, `InIB₀`, `InIC₀`, `InIP₀` | `Congruence` |
| Theorem `thm:decide-IRCD` (`L377-380`) | `constructInIP`/`IB`/`IC`, `constructInIP`/`IB`/`IC_spec`, `decideInIP`/`IB`/`IC`, `decideInIP`/`IB`/`IC_eq_true_iff`, `computableInPolyTime_constructInIP`/`IB`/`IC`, `computableInPolyTime_decideInIP`/`IB`/`IC` | `IRCDecision` |
| Corollary (`L400-402`) | `constructInIP₀`/`IB₀`/`IC₀`, `constructInIP₀`/`IB₀`/`IC₀_spec`, `decideInIP₀`/`IB₀`/`IC₀`, `decideInIP₀`/`IB₀`/`IC₀_eq_true_iff`, `computableInPolyTime_constructInIP₀`/`IB₀`/`IC₀`, `computableInPolyTime_decideInIP₀`/`IB₀`/`IC₀` | `IRCDecision` |
| Theorem `t1` (`L413-415`) | `isDMinimalWDBA_iff_informativeDCongruence`, `dMinimalWDBA_iso_of_dEquiv` | `WeakMinimization` |
| Proposition `obs_not_uniqe` (`L438-440`) | `prop_obs_not_unique`, `prop_obs_not_unique_infB` (via `fig2A`–`fig2D`) | `WeakMinimization` |
| Definition `def:d-min_w_irc` (`L507-509`) | `DMinIRCDPA`, `DMinIRCDCA`, `DMinIRCDBA` | `NPHardness` |
| Theorem `thm:NPhard` (`L512-514`) | `dMinIRCDPA_npHard`, `dMinIRCDCA_npHard`, `dMinIRCDBA_npHard` | `NPHardness` |
| Lemma (`L618-620`) | `graphDPA_hasIRC`, `graphDCA_hasIRC`, `graphDBA_hasIRC` | `NPHardnessGraph` |
| Lemma `lem:colorG2` (`L625-627`) | `colorable_iff_dMinimalDPA_card_le`, `colorable_iff_exists_dMinimalDPA_card_le`, `colorable_iff_exists_dMinimalDCA_card_le`, `colorable_iff_exists_dMinimalDBA_card_le` | `NPHardnessGraph` |
| Lemma `lem:isomorphic` (`L676-678`) | `tableDA_iso_dCongruenceDA` | `ActiveLearningCore` |
| Lemma `lem:consistent` (`L685-687`) | `table_consistent` | `ActiveLearningCore` |
| Lemma `lem:conflict` (`L715-717`) | `ConflictWitness`, `exists_conflict_of_markingFails` | `ActiveLearningCore` |
| Lemma `lem:distinguish` (`L733-735`) | `IsDistinguishingExperiment`, `distinguishing_increases_states`, `exists_distinguishing_experiment` | `ActiveLearningCore` |
| Theorem `t2` (`L774-776`) | `learnWDBA`, `learnWDBA_spec` (with `resolveConflict_spec`, `exists_matTeacher_of_dpa_dontCare`, `learnWDBA_nonvacuous_witness`) | `ActiveLearning` |
| Figure 1 (`fig:prio-opt`, `L243-277`) | `fig1TS`, `fig1A`, `fig1D`, `fig1_priority_optimization` | `PriorityOptimization` |
| Figure 2 (`fig:IRCA`, `L442-488`) | `fig2A`, `fig2B`, `fig2C`, `fig2D`, `fig2DontCare`, `fig2DontCareInfB` | `WeakMinimization` |
