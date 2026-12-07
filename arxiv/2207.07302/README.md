# Lexicographic Ranking based on Minimal Winning Coalitions (`arXiv:2207.07302v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview & Scope

This directory contains a Lean 4 formalization of:

- **Authors**: Michele Aleandri, Vito Fragnelli, Stefano Moretti
- **Title**: *Lexicographic Ranking based on Minimal Winning Coalitions*
  (`v1` preprint title: *A Lexicographic Public Good Ranking*)
- **Source**: `arXiv:2207.07302v2` (https://arxiv.org/abs/2207.07302, updated 14 December 2022)

Every definition, proposition, theorem, corollary, remark, and numbered example in the compiled
paper (Sections 2–5) is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2207_07302`, reusing canonical simple-game, minimal
winning coalition, duality, desirability, and coalition power-index definitions from
`PaperLib.Optimization.GameTheory.SimpleGame` and
`PaperLib.Optimization.GameTheory.SimpleGameCoalitions`, as well as total preorders
(`GameTheory.WeakOrderPref`) from `PaperLib.Optimization.GameTheory.SocialChoice`. Boundary
and notation discrepancies in the Section 4 axiom/independence formulations (Property 2,
Examples 8 and 9) and the Section 5 dual axioms (Property 5, Property 6) are documented
with formal verifications, counterexamples, and repaired statements under `## Formalization Notes`
below.

## Source & Attribution

- **Title**: *Lexicographic Ranking based on Minimal Winning Coalitions*
- **Authors / Creators**: Michele Aleandri, Vito Fragnelli, Stefano Moretti
- **Source**: https://arxiv.org/abs/2207.07302 (`arXiv:2207.07302v2`, submitted 15 July 2022,
  updated 14 December 2022)
- **Copyright Notice**: Copyright © 2022 Michele Aleandri, Vito Fragnelli, Stefano Moretti.
  Retained under the Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  - Canonical license URL: https://creativecommons.org/licenses/by/4.0/
  - Full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The licensed material and this adaptation are provided "as-is" and
  "as-available" without representations or warranties of any kind, as set forth in Section 5 of
  `CC BY 4.0`.
- **Modification / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2207_07302.lean` and
  `Papers/arxiv_2207_07302/*.lean`) and this `README.md` are an AI-generated formalization in Lean 4
  adapted from the source preprint `arXiv:2207.07302v2`.
- **Non-Endorsement Notice**: Nothing in this adaptation constitutes or implies permission to
  assert or imply that the original authors or attribution parties are connected with, sponsor, or
  endorse this formalization or its use.

## Section-to-Module Mapping

| Paper Section | Module | Main Contents |
| :--- | :--- | :--- |
| Section 2 & Section 3 (Definition 1) | `Papers/arxiv_2207_07302/Defs.lean` | Inclusion-minimal coalition operator `minCoalitions` and simple games `SimpleGame` (reused from `PaperLib.Optimization.GameTheory.{SimpleGame,SimpleGameCoalitions}`), total preorders `TotalPreorder` (reused from `GameTheory.WeakOrderPref` in `PaperLib.Optimization.GameTheory.SocialChoice`), weighted majority games (`SimpleGame.IsWeightedMajorityGame`, `SimpleGame.weightedMajorityGame`), lexicographic order and ranking solutions (`lexGe`, `lexGt`, `RankingSolution`, `rankingOfPowerIndex`), coalition size profile `SimpleGame.theta`, and Definition 1 LRM (`lrmSolution`, `lrmSymm`, `lrmAsymm`). |
| Sections 2–3 Examples | `Papers/arxiv_2207_07302/Section2Examples.lean` | Example 1 (`example1Game`, `publicGoodIndex_example1Game`, `example1Game_player3_dominates_player5`), Example 2 (Deegan–Packel Index, `deeganPackelIndex_example1Game`, `deeganPackelIndex_example1Game_ord`), and Example 3 (`theta_example1Game`, `lrmAsymm_example1Game`, `example1Game_lrm_vs_pgi_dpi`). |
| Section 3: LRM and Desirability | `Papers/arxiv_2207_07302/Desirability.lean` | Property 1 Desirable Monotonicity (`SatisfiesDesirableMonotonicity`), Proposition 1 (`satisfiesDesirableMonotonicity_lrmSolution`), Remark 1 (`lrmSolution_iff_desirable_of_total`, `SimpleGame.desirable_of_isWeightedMajorityGame`, `SimpleGame.lrmSolution_of_isWeightedMajorityGame`), and Example 4 (`example4Game`, `not_satisfiesDesirableMonotonicity_publicGoodIndex`, `not_satisfiesDesirableMonotonicity_deeganPackelIndex`, `lrm_eq_desirable_example4Game`). |
| Section 4: Properties 2 & 3 | `Papers/arxiv_2207_07302/Characterization.lean` | Property 2 Anonymity of Minimal Winning Coalitions (`IsAMWCPair`, `SatisfiesAMWC`, `SatisfiesAMWCLiteral`, `not_satisfiesAMWC_of_satisfiesAMWCLiteral`), Example 5 (`example5Game`, `isAMWCPair_example4Game_example5Game`), Property 3 Independence of Larger Minimal Winning Coalitions (`SimpleGame.maxCoalitionSizePair`, `IsILMWCExtension`, `SatisfiesILMWC`), Example 6 (`example6Game`, `isILMWCExtension_example4Game_example6Game`), and axiom satisfaction for LRM (`satisfiesAMWC_lrmSolution`, `satisfiesILMWC_lrmSolution`). |
| Section 4: Uniqueness Characterization | `Papers/arxiv_2207_07302/Uniqueness.lean` | Partner subcoalition families (`SimpleGame.partnerSubcoalitions`, `pairCoalitionFamily`), Proposition 2 (`rel_of_theta_eq_of_literal`, `symmPart_of_theta_eq_of_literal`, `symmPart_of_theta_eq`), and Theorem 1 uniqueness (`asymmPart_of_lrmAsymm`, `eq_lrmSolution_of_axioms`, `eq_lrmSolution_iff`). |
| Section 4: Independence (Examples 7 & 8) | `Papers/arxiv_2207_07302/Independence.lean` | Example 7 (`noDMSolution`, `satisfiesAMWC_noDMSolution`, `satisfiesILMWC_noDMSolution`, `not_satisfiesDesirableMonotonicity_noDMSolution`), Example 8 (`SimpleGame.maxMinPartnerIndex`, `noAMWCSolution`, `satisfiesDesirableMonotonicity_noAMWCSolution`, `satisfiesILMWC_noAMWCSolution`, `not_satisfiesAMWC_noAMWCSolution`, `not_satisfiesAMWCLiteral_noAMWCSolution`, plus boundary and transitivity counterexamples `equallyDesirable_and_maxMinPartnerIndex_ne_example8DMCounterexampleGame`, `example8_literal_not_totalPreorder`, `example8_literal_rules_not_totalPreorder`, and `example8_unguarded_violates_ilmwc`). |
| Section 4: Independence (Example 9 & Summary) | `Papers/arxiv_2207_07302/IndependenceILMWC.lean` | Example 9 (`SimpleGame.revTheta`, `noILMWCSolution`, `satisfiesDesirableMonotonicity_noILMWCSolution`, `satisfiesAMWC_noILMWCSolution`, `not_satisfiesILMWC_noILMWCSolution`, plus discrepancy counterexamples `strictlyDesirable_example6Game_0_1` and `not_amwc_example9LiteralAsymm`), and combined logical independence (`logical_independence_of_axioms`). |
| Section 5: Duality & Criticality Ranking | `Papers/arxiv_2207_07302/Duality.lean` | Blocking and minimal blocking coalitions (`SimpleGame.minBlockingCoalitionsOf`, `SimpleGame.blockingSizeCount`), criticality profile `SimpleGame.thetaStar`, Definition 3 criticality-based ranking (`criticalitySolution`), Example 10 on `example1Game` (`minBlockingCoalitions_example1Game`, `thetaStar_example1Game`, `criticalityRanking_example1Game`), Proposition 3 (`lrmSolution_eq_criticalitySolution_dual`), Proposition 4 (`desirable_dual_iff`, `strictlyDesirable_dual_iff`), Corollary 1 (coincidence and self-duality: `lrmSolution_eq_criticalitySolution_of_total`, `lrmSolution_selfDual_of_total`, `criticalitySolution_selfDual_of_total`, and weighted-majority counterparts), and Example 11 (`criticalityRanking_example4Game`). |
| Section 5: Dual Characterization | `Papers/arxiv_2207_07302/DualCharacterization.lean` | Dual ranking involution `dualRankingSolution`, Property 4 (DDM: `SatisfiesDDM`, `satisfiesDDM_iff_satisfiesDesirableMonotonicity`), Property 5 (DAMWC: `IsDAMWCPair`, `SatisfiesDAMWC`, `SatisfiesDAMWCLiteral`, `not_satisfiesDAMWC_of_satisfiesDAMWCLiteral`), Property 6 (ILMWCD: `IsILMWCDExtension`, `SatisfiesILMWCD`, plus literal $\mathcal{W}^v_{\min}$ counterexample `not_satisfiesILMWCDLiteral_criticalitySolution`), Theorem 2 (`lrmDualSolution`, `eq_lrmDualSolution_iff`), Corollary 2 (`eq_criticalitySolution_iff`), Example 12 (`example12Game`, `minBlockingCoalitions_example12Game`, `lrmRanking_example12Game`, `lrmRanking_example12Game_dual`, `not_selfDual_example12Game`), and concluding PGI remark (`pgi_not_satisfiesDM_remark`). |

## Summary of Main Formalized Results

1. **Inclusion-minimal coalitions and simple games (`SimpleGameCoalitions.lean`, `Defs.lean`, `Section2Examples.lean`)**:
   - `Finset.mem_minCoalitions_iff_minimal`: membership in `minCoalitions F` coincides with
     Mathlib's `Minimal (· ∈ F) S`.
   - `GameTheory.Coalition.SimpleGame.minWinningCoalitions_ofMinWinningCoalitions`: an antichain
     of nonempty coalitions is recovered as the minimal winning coalitions of the simple game it
     generates.
   - `publicGoodIndex_example1Game` and `deeganPackelIndex_example1Game`: verified rational/real
     values of the Holler–Packel PGI and Deegan–Packel Index $(8/30, 5/30, 6/30, 7/30, 4/30)$ on
     the 5-player game of Example 1 (and Example 2).

2. **Desirability and Desirable Monotonicity of the LRM (`Desirability.lean`)**:
   - `satisfiesDesirableMonotonicity_lrmSolution` (Proposition 1): on every
     simple game $v$, $i \sim^v j \implies i \, I_{\boldsymbol{l}}^v \, j$ and
     $i \succ^v j \implies i \, P_{\boldsymbol{l}}^v \, j$.
   - `lrmSolution_iff_desirable_of_total` and `SimpleGame.lrmSolution_of_isWeightedMajorityGame`
     (Remark 1): when $\succeq^v$ is total (in particular, on every
     weighted majority game), the LRM coincides with $\succeq^v$.
   - `not_satisfiesDesirableMonotonicity_publicGoodIndex` and
     `not_satisfiesDesirableMonotonicity_deeganPackelIndex` (Example 4): on the
     5-player weighted majority game $v$ (`example4Game`) with weights $w = (4, 2, 1, 1, 1)$ and
     quota $q = 6$, both the PGI and the DPI reverse strict desirability between players 2 and 3
     ($2 \succ^v 3$).

3. **Axiomatic Characterization of the LRM (`Characterization.lean`, `Uniqueness.lean`)**:
   - `symmPart_of_theta_eq_of_literal` and `symmPart_of_theta_eq` (Proposition 2):
     any ranking solution satisfying Desirable Monotonicity (Property 1) and Anonymity of Minimal
     Winning Coalitions (Property 2, even in its literal single-direction form
     `SatisfiesAMWCLiteral`) makes any two players with $\theta_v(i) = \theta_v(j)$ indifferent.
   - `eq_lrmSolution_iff` (Theorem 1): a ranking solution $R$ satisfies Property 1
     (Desirable Monotonicity), Property 2 (AMWC), and Property 3 (ILMWC) if and only if
     $R = R_{\boldsymbol{l}}$.

4. **Logical Independence of Properties 1, 2, and 3 (`Independence.lean`, `IndependenceILMWC.lean`)**:
   - `logical_independence_of_axioms`: for each of the three axioms in Theorem 1, there exists a
     ranking solution on `Fin 5` satisfying the remaining two axioms and violating the dropped
     axiom.

5. **Duality, Criticality-Based Ranking, and Dual Characterization (`Duality.lean`, `DualCharacterization.lean`)**:
   - `GameTheory.Coalition.SimpleGame.minWinningCoalitions_dual` and `SimpleGame.thetaStar_dual`:
     the minimal winning coalitions of the dual game $v^*$ coincide with the minimal blocking
     coalitions of $v$, and $\theta^*_v = \theta_{v^*}$.
   - `lrmSolution_eq_criticalitySolution_dual` (Proposition 3):
     $R_{\boldsymbol{l}}^v = R_{\boldsymbol{c}}^{v^*}$ and
     $R_{\boldsymbol{c}}^v = R_{\boldsymbol{l}}^{v^*}$.
   - `desirable_dual_iff` and `strictlyDesirable_dual_iff` (Proposition 4):
     $i \succeq^{v^*} j \iff i \succeq^v j$ and $i \succ^{v^*} j \iff i \succ^v j$.
   - `lrmSolution_eq_criticalitySolution_of_total`, `lrmSolution_selfDual_of_total`,
     `criticalitySolution_selfDual_of_total`, and weighted-majority counterparts (Corollary 1):
     when $\succeq^v$ is total (and in particular on every weighted majority game),
     $R_{\boldsymbol{l}}^v = R_{\boldsymbol{c}}^v$ and both solutions are self-dual.
   - `eq_lrmDualSolution_iff` (Theorem 2) and `eq_criticalitySolution_iff`
     (Corollary 2): $R_{\boldsymbol{l}'}^v = R_{\boldsymbol{l}}^{v^*}$ is uniquely
     characterized by Property 4 (DDM), Property 5 (DAMWC), and Property 6 (ILMWCD), and
     $R_{\boldsymbol{c}}$ is uniquely characterized by Property 1 (DM), Property 5 (DAMWC), and
     Property 6 (ILMWCD).
   - `not_selfDual_example12Game` (Example 12): on the 5-player incomplete
     simple game of Alonso-Meijide and Freixas (2010), neither $R_{\boldsymbol{l}}$ nor
     $R_{\boldsymbol{c}}$ is self-dual.

## Formalization Notes

1. **Property 2 (AMWC) and Property 5 (DAMWC) relative-ranking formulation (Sections 4–5, `main.tex:431–439, 755–763`, `arXiv:2207.07302v2`)**:
   - **Discrepancy & repair**: Lines 438 and 762 display only the single-direction equivalences
     $i \, R^v \, j \iff i \, R^{v_\pi} \, j$ (`SatisfiesAMWCLiteral` and `SatisfiesDAMWCLiteral`),
     which do not by themselves preserve the reverse comparisons $j \, R^v \, i \iff j \,
     R^{v_\pi} \, i$ (for fixed $(i, j)$, a total preorder $R$ can shift from indifference
     $i \, I^v \, j$ to strict preference $i \, P^{v_\pi} \, j$ without changing $i \, R \, j$).
     In the prose (`main.tex:209–210, 447`) and the proofs of Proposition 2 (`main.tex:498–499`) and
     Theorem 1 (`main.tex:554`), AMWC is applied as preserving the full relative ranking between $i$
     and $j$ (both $i \, R^v \, j \iff i \, R^{v_\pi} \, j$ and $j \, R^v \, i \iff j \,
     R^{v_\pi} \, i$, equivalently $I^v$ and $P^v$). Note that Proposition 2 itself still holds
     under the literal single-direction condition (`symmPart_of_theta_eq_of_literal`), whereas
     Theorem 1 and its dual (Theorem 2 and Corollary 2) use the bilateral form (`SatisfiesAMWC`,
     `SatisfiesDAMWC`).
   - **Lean counterexamples and definitions**: `Papers.arxiv_2207_07302.SatisfiesAMWCLiteral`,
     `Papers.arxiv_2207_07302.not_satisfiesAMWC_of_satisfiesAMWCLiteral`,
     `Papers.arxiv_2207_07302.SatisfiesAMWC`, `Papers.arxiv_2207_07302.SatisfiesDAMWCLiteral`,
     `Papers.arxiv_2207_07302.not_satisfiesDAMWC_of_satisfiesDAMWCLiteral`, and
     `Papers.arxiv_2207_07302.SatisfiesDAMWC`.

2. **Property 6 (ILMWCD, Section 5, `main.tex:766–775`, `arXiv:2207.07302v2`)**:
   - **Discrepancy & repair**: The display on line 767 writes $h = \max\{|S| : S \in
     \mathcal{W}^v_{\min} \mbox{ and } S \cap \{i, j\} \neq \varnothing\}$ using
     $\mathcal{W}^v_{\min}$, whereas the immediately following prose reads *"be the highest
     cardinality of coalitions in the set $\mathcal{W}^{v^*}_{\min}$ containing either $i$ or $j$"*
     and the proof of Theorem 2 (`main.tex:781`) applies Theorem 1 *"with
     $v^*$ in the role of $v$"*. Under the literal $\mathcal{W}^v_{\min}$ bound (`SatisfiesILMWCDLiteral`),
     `criticalitySolution` fails Property 6 (ILMWCD) on the 3-player game $\mathcal{W}^v_{\min} =
     \{\{1\}, \{3\}\}$ (`ilmwcdCounterBaseGame`, where $\mathcal{W}^{v^*}_{\min} = \{\{1, 3\}\}$,
     $h = 1$, and adjoining $\{2, 3\}$ of size $2 > 1$ turns $1 \, P_{\boldsymbol{c}}^v \, 2$ into
     $1 \, I_{\boldsymbol{c}}^{v'} \, 2$). Using the dual bound $h$ over $\mathcal{W}^{v^*}_{\min}$
     (`IsILMWCDExtension`, `SatisfiesILMWCD`) matches the prose and proof and restores both
     Theorem 2 and Corollary 2.
   - **Lean counterexample and repair**:
     `Papers.arxiv_2207_07302.SatisfiesILMWCDLiteral`,
     `Papers.arxiv_2207_07302.not_satisfiesILMWCDLiteral_criticalitySolution`,
     `Papers.arxiv_2207_07302.IsILMWCDExtension`, and
     `Papers.arxiv_2207_07302.SatisfiesILMWCD`.

3. **Example 8 (Section 4, `main.tex:581–598`, `arXiv:2207.07302v2`)**:
   - **Boundary & transitivity discrepancies**: Without an activation guard on the $B^v$ tie-breaker
     when $\theta_v(i) = \theta_v(j)$: (a) equally desirable players $2 \sim^v 3$ in the 4-player
     game $\mathcal{W}^v_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 3, 4\}\}$
     (`example8DMCounterexampleGame`) have distinct values $B^v(2) = 3 \neq 2 = B^v(3)$; (b) in
     the 5-player game $\mathcal{W}^v_{\min} = \{\{1, 3\}, \{1, 4\}, \{2, 3\}, \{2, 4\}, \{3, 4, 5\},
     \{1, 2, 5\}\}$ (`example8TransitivityGame`), $3 \sim^v 4$, players $1$ and $3$ are
     incomparable with $\theta_v(1) = \theta_v(3)$ and $B^v(1) = 4 = B^v(3)$, and players $1$ and
     $4$ are incomparable with $\theta_v(1) = \theta_v(4)$ and $B^v(1) = 4 > 3 = B^v(4)$, so no
     total preorder in $\mathcal{T}^N$ can satisfy the unguarded clauses literally; and (c) in the
     5-player game $\mathcal{W}^v_{\min} = \{\{1, 3\}, \{2, 4\}\}$
     (`example8ILMWCCounterexampleBase`), $3$ and $4$ are desirability-incomparable with
     $\theta_v(4) = \theta_v(3)$ and $B^v(4) = 2 > 1 = B^v(3)$, yet the valid ILMWC extension
     $\mathcal{S}_h = \{\{2, 3, 5\}\}$ (`example8ILMWCCounterexampleExt`, size $3 > h = 2$)
     reverses the ranking to $\theta_{v'}(3) >_L \theta_{v'}(4)$.
   - **Lean counterexamples and repair**:
     `Papers.arxiv_2207_07302.equallyDesirable_and_maxMinPartnerIndex_ne_example8DMCounterexampleGame`,
     `Papers.arxiv_2207_07302.example8_literal_not_totalPreorder`,
     `Papers.arxiv_2207_07302.example8_literal_rules_not_totalPreorder`,
     `Papers.arxiv_2207_07302.example8_unguarded_violates_ilmwc`, and the guarded ranking solution
     `Papers.arxiv_2207_07302.noAMWCSolution` (active on `example5Game`, proving
     `satisfiesDesirableMonotonicity_noAMWCSolution`, `satisfiesILMWC_noAMWCSolution`,
     `not_satisfiesAMWC_noAMWCSolution`, `not_satisfiesAMWCLiteral_noAMWCSolution`, and
     `noAMWCSolution_example4Game_and_example5Game`).

4. **Example 9 (Section 4, `main.tex:601–623`, `arXiv:2207.07302v2`)**:
   - **Discrepancies**: First, line 620 states that players $1$ and $2$ are desirability-incomparable
     in game $v'$ (`example6Game`) of Example 6; in fact $1 \succ^{v'} 2$ holds, so the literal
     piecewise formula (`example9LiteralAsymm`) yields $1 \, P_{ILMWC}^{v'} \, 2$ rather than
     $2 \, P_{ILMWC}^{v'} \, 1$. Second, switching between $\succ^v$ on comparable pairs and
     $\overline{\theta}_v$ on incomparable pairs violates Property 2 (AMWC) on the AMWC pair
     $\mathcal{W}^{v_1}_{\min} = \{\{1, 2\}, \{1, 3\}, \{2, 3, 4\}\}$
     (`example9AMWCCounterexampleGame1`) and $\mathcal{W}^{v_2}_{\min} = \{\{1, 2\}, \{1, 3\},
     \{2, 4, 5\}\}$ (`example9AMWCCounterexampleGame2`).
   - **Lean counterexamples and repair**:
     `Papers.arxiv_2207_07302.strictlyDesirable_example6Game_0_1`,
     `Papers.arxiv_2207_07302.example9LiteralAsymm_example6Game_0_1`,
     `Papers.arxiv_2207_07302.not_amwc_example9LiteralAsymm`, and the linear-profile ranking
     solution `Papers.arxiv_2207_07302.noILMWCSolution` on `Fin 5` comparing
     $(\theta_1, 3\theta_2 + \theta_3, \theta_3, \theta_4, \theta_5)$ lexicographically
     (`satisfiesDesirableMonotonicity_noILMWCSolution`, `satisfiesAMWC_noILMWCSolution`,
     `not_satisfiesILMWC_noILMWCSolution`).
