# Tower Gaps in Multicolour Ramsey Numbers (`arXiv:2202.14032v2`)

Lean 4 formalization of Quentin Dubroff, António Girão, Eoin Hurley, and Corrine Yap,
*Tower Gaps in Multicolour Ramsey Numbers* (`arXiv:2202.14032v2`, published in
*Forum of Mathematics, Sigma*, 2023, DOI: `10.1017/fms.2023.89`; `v1` preprint titled
*New Stepping-Up Constructions for Multicoloured Hypergraphs*), from
`Ramsey_arXiv-final.tex`.

## Scope

Every compiled definition, claim, lemma, proposition, theorem, and corollary proved in the `v2`
source paper is formalized in `namespace Papers.arxiv_2202_14032` on canonical shared carriers
(`TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.IsDegenerate`,
`Finset.hypergraphRamsey₂`, `Real.binaryTower`, `IsOrderIsomorphic`, `Equiv.Perm.AvoidsPattern`,
`PatternPerm.perm132`, `PatternPerm.perm231`, `catalan`) and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorems or conjecture axioms.

One minor edge-case quantifier issue remains in the `v2` source paper — the unrestricted-"for all
$t$" quantifier in the Section 4 Conlon–Fox–Rödl hedgehog lemma (`Ramsey_arXiv-final.tex:602-607`)
— and is accompanied by a formal counterexample under standard Lean axioms alongside the sharp
repaired statement for sufficiently large $t$; see [Formalization Notes](#formalization-notes).
The background theorem of Conlon, Fox, and Rödl (`Ramsey_arXiv-final.tex:592-597`) is cited only
for context in Section 4 and is not used in any proof in the paper; Section 5 states open problems
and a conjecture without claimed proofs.

## Module Map

| Module | Contents & Paper Correspondence |
|---|---|
| `Papers/arxiv_2202_14032.lean` | Public umbrella exporting all paper modules |
| `Papers/arxiv_2202_14032/Defs.lean` | Generalized Ramsey numbers `rainbowRamsey` / `cliqueRainbowRamsey` (`IsRainbow`, bridge `cliqueRainbowRamsey_two_two_eq_hypergraphRamsey₂`), sequence pattern predicates (`IsHomogeneous` for monotonic sequences), binary `delta` / `deltaSeq`, generalized/balanced/CFR hedgehogs, `piercingNumber` (reusing `Real.binaryTower` and `TauCeti.UniformHypergraph.IsDegenerate`) |
| `Papers/arxiv_2202_14032/SetColoring.lean` | Section 1: set-colouring Ramsey numbers `setColoringRamsey` ($R_k(t; q, s)$), coincidence `setColoringRamsey_sub_one_eq` ($R_k(t; q, q-1) = r_k(t; q, q)$), and reduction bound `cliqueRainbowRamsey_le_setColoringRamsey` |
| `Papers/arxiv_2202_14032/MaxInduced.lean` | Section 2.1: pattern equivalence API, `132`-/`231`-avoidance characterizations (`hasLeftProperty_iff_avoidsPattern_perm132`, `hasRightProperty_iff_avoidsPattern_perm231`), reversal duality, Lemma `231_avoiding` (`exists_perm_avoiding_231`, `exists_perm_avoiding_231_maxInduced`) |
| `Papers/arxiv_2202_14032/MaxInducedSplit.lean` | Section 2.1: canonical `rankPattern`, interval-trimming and permutation splitting/splicing lemmas |
| `Papers/arxiv_2202_14032/MaxInducedEH.lean` | Section 2.1: max-induced dichotomy (`maxInduced_dichotomy`), Theorem `thm:indEHfam` (`hasMaxInducedEH_iff_exists_132_231_avoiding`, `hasMaxInducedEH_iff_exists_left_right`), Corollary `cor: maxEH` (`perm_hasMaxInducedEHWith_of_hasUniqueLocalMin`, `perm_hasMaxInducedEH_iff_hasUniqueLocalMin`, `perm_hasMaxInducedEH_iff_avoidsPattern_132_231`) |
| `Papers/arxiv_2202_14032/MaxInducedCatalan.lean` | Section 2.1: Catalan enumeration (`card_avoids132_perms_eq_catalan`, `card_avoids231_perms_eq_catalan`, `card_leftProperty_perms_eq_catalan`, `card_rightProperty_perms_eq_catalan`) and Corollary `cat` (`catalan_is_maxInducedPatternThreshold`) |
| `Papers/arxiv_2202_14032/Separated.lean` | Section 2.2: Lemma `lem:spread_or_all` (`containsSeparatedPattern_of_hasUniqueMax`); Section 3: $\delta$-sequence properties `(1)` and `(2)` (`deltaSeq_hasUniqueMax`, `delta_endpoints_eq_max`, `delta_zero_last_eq_max`), Claim `CorrespEdge` (`claim_correspEdge`), separated $\delta$-correspondence (`separated_delta_corresp`) |
| `Papers/arxiv_2202_14032/SteppingUp.lean` | Section 3: Proposition `fmm` (`proposition_fmm`, `cliqueRainbowRamsey_fmm`), Theorem `thm:step-up` (`r_plus_one_step_up_first`, `r_plus_one_step_up_second`, `two_r_step_up`, `theorem_step_up`), Corollaries `cor:cliquescolours` and `cor:(3,3)` (`corollary_cliquescolours`, `corollary_3_3`) |
| `Papers/arxiv_2202_14032/HedgehogUpper.lean` | Section 4: Lemma `lem:gen_hedgehogs` (`gen_hedgehogs_ramsey_le`, `gen_hedgehogs_ramsey_gt`), Lemma `lem:hedgehogs_construction` (`balancedHedgehog_ramsey_le`, `balancedHedgehog_ramsey_gt`), Proposition `fact:deg_gives_matching` (`exists_sunflower_of_piercingNumber`), Theorem `thm:hedgehogs_upper` (a) (`balancedHedgehog_ramsey_upper`) |
| `Papers/arxiv_2202_14032/HedgehogLower.lean` | Section 4: Theorem `thm:hedgehogs_upper` (b) and combined (`balancedHedgehog_ramsey_lower`, `theorem_hedgehogs_upper_lower`), Section 4 CFR hedgehog lemma counterexample (`cfrHedgehog_lemma_counterexample`) and repaired bound (`cfrHedgehog_ramsey_lower`) |
| `Papers/arxiv_2202_14032/BurrErdos.lean` | Section 4.1: Proposition `nbe` (`burrErdosGraph_isDegenerate`, `burrErdosGraph_ramsey_lower`, `proposition_burr_erdos_counterexample`) |

## Key Formalized Results

- **Theorem `thm:hedgehogs_upper`** (`Ramsey_arXiv-final.tex:154-160`):
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_upper`,
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_lower`,
  `Papers.arxiv_2202_14032.theorem_hedgehogs_upper_lower`
- **Set-colouring Ramsey relation** (`Ramsey_arXiv-final.tex:180-183`):
  `Papers.arxiv_2202_14032.setColoringRamsey_sub_one_eq`,
  `Papers.arxiv_2202_14032.cliqueRainbowRamsey_le_setColoringRamsey`
- **Theorem `thm:step-up`** (`Ramsey_arXiv-final.tex:192-199`):
  - `Papers.arxiv_2202_14032.r_plus_one_step_up_first` (part (a): `3 ≤ k, q, p`, standing domain `p ≤ q`, `p ≤ catalan k - 2`)
  - `Papers.arxiv_2202_14032.r_plus_one_step_up_second` (part (b): `3 ≤ k, q, p`, `p ≤ catalan k`)
  - `Papers.arxiv_2202_14032.two_r_step_up` (part (c): `3 ≤ k, q, p`, `p ≤ k!`)
  - `Papers.arxiv_2202_14032.theorem_step_up` (unified `(c, t₀)` statement)
- **Corollary `cor:cliquescolours`** (`Ramsey_arXiv-final.tex:203-206`):
  `Papers.arxiv_2202_14032.corollary_cliquescolours`
- **Corollary `cor:(3,3)`** (`Ramsey_arXiv-final.tex:207-210`):
  `Papers.arxiv_2202_14032.corollary_3_3`
- **Lemma `lem:hedgehogs_construction`** (`Ramsey_arXiv-final.tex:219-224`):
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_le`,
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_gt`
- **Claim `CorrespEdge`** (`Ramsey_arXiv-final.tex:266-268`):
  `Papers.arxiv_2202_14032.claim_correspEdge`
- **Theorem `thm:indEHfam`** (`Ramsey_arXiv-final.tex:273-275`):
  `Papers.arxiv_2202_14032.hasMaxInducedEH_iff_exists_132_231_avoiding`,
  `Papers.arxiv_2202_14032.hasMaxInducedEH_iff_exists_left_right`
- **Corollary `cor: maxEH`** (`Ramsey_arXiv-final.tex:279-281`):
  `Papers.arxiv_2202_14032.perm_hasMaxInducedEHWith_of_hasUniqueLocalMin`,
  `Papers.arxiv_2202_14032.perm_hasMaxInducedEH_iff_hasUniqueLocalMin`,
  `Papers.arxiv_2202_14032.perm_hasMaxInducedEH_iff_avoidsPattern_132_231`
- **Corollary `cat`** (`Ramsey_arXiv-final.tex:286-288`):
  `Papers.arxiv_2202_14032.card_avoids132_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.card_avoids231_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.card_leftProperty_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.card_rightProperty_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.catalan_is_maxInducedPatternThreshold`
- **Lemma `231_avoiding`** (`Ramsey_arXiv-final.tex:291-294`):
  `Papers.arxiv_2202_14032.exists_perm_avoiding_231`,
  `Papers.arxiv_2202_14032.exists_perm_avoiding_231_maxInduced`
- **Lemma `lem:spread_or_all`** (`Ramsey_arXiv-final.tex:364-366`):
  `Papers.arxiv_2202_14032.containsSeparatedPattern_of_hasUniqueMax`
- **Proposition `fmm`** (`Ramsey_arXiv-final.tex:474-476`):
  `Papers.arxiv_2202_14032.proposition_fmm`,
  `Papers.arxiv_2202_14032.cliqueRainbowRamsey_fmm`
- **Lemma `lem:gen_hedgehogs`** (`Ramsey_arXiv-final.tex:550-555`):
  `Papers.arxiv_2202_14032.gen_hedgehogs_ramsey_le`,
  `Papers.arxiv_2202_14032.gen_hedgehogs_ramsey_gt`
- **Section 4 CFR Hedgehog Lemma** (`Ramsey_arXiv-final.tex:602-607`):
  `Papers.arxiv_2202_14032.cfrHedgehog_lemma_counterexample`,
  `Papers.arxiv_2202_14032.cfrHedgehog_ramsey_lower`
- **Proposition `fact:deg_gives_matching`** (`Ramsey_arXiv-final.tex:620-623`):
  `Papers.arxiv_2202_14032.exists_sunflower_of_piercingNumber`
- **Proposition `nbe`** (`Ramsey_arXiv-final.tex:674-676`):
  `Papers.arxiv_2202_14032.proposition_burr_erdos_counterexample`

## Source & Attribution

- **Title**: *Tower Gaps in Multicolour Ramsey Numbers* (arXiv preprint title: *New Stepping-Up Constructions for Multicoloured Hypergraphs*)
- **Author(s)**: Quentin Dubroff, António Girão, Eoin Hurley, Corrine Yap
- **Copyright**: Copyright © 2023 Quentin Dubroff, António Girão, Eoin Hurley, Corrine Yap (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.14032 (`arXiv:2202.14032v2`); DOI: https://doi.org/10.1017/fms.2023.89; *Forum of Mathematics, Sigma*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Quentin Dubroff, António Girão, Eoin Hurley, and Corrine Yap, *Tower Gaps in Multicolour
Ramsey Numbers* (`arXiv:2202.14032v2`, published in *Forum of Mathematics, Sigma*, 2023,
DOI: `10.1017/fms.2023.89`), `Ramsey_arXiv-final.tex`.

1. **Section 4 Conlon–Fox–Rödl hedgehog lemma (`Ramsey_arXiv-final.tex:602-607`,
   `arXiv:2202.14032v2`), unrestricted quantifier "for all $t$":**
   The lemma states that for $5 \le k \le 13$, there exist $c > 0$ and $q \in \mathbb{N}$ such that
   "for all $t$", $r_k(H_t^{(k)}; q, 2) \ge T_{k-3}(t^c)$. Under the paper's standing definition of
   generalized hedgehogs $H_t^{(k)}(s)$ (`Ramsey_arXiv-final.tex:541-545`, requiring $k > s$ and
   $t \ge s$, where $s = k - 1$ for $H_t^{(k)}$), taking $k = 7$ and $t = 6$ is valid and yields a
   $7$-uniform hypergraph $H_6^{(7)}$ with $7$ vertices and $\binom{6}{6} = 1$ edge. Hence
   $r_7(H_6^{(7)}; q, 2) \le 7$ for every $q \ge 1$, whereas
   $T_{7-3}(6^c) = T_4(6^c) > T_4(1) = 16 > 7$ for every $c > 0$.
   - **Formalized counterexample**: `Papers.arxiv_2202_14032.cfrHedgehog_lemma_counterexample` in
     `Papers/arxiv_2202_14032/HedgehogLower.lean` proves under standard Lean axioms that for all
     $c > 0$ and $q \ge 1$,
     `rainbowRamsey 7 (cfrHedgehog 6 7) q 2 < Real.binaryTower (7 - 3) ((6 : ℝ) ^ c)`.
   - **Sharp repair**: `Papers.arxiv_2202_14032.cfrHedgehog_ramsey_lower` proves the bound for
     all $5 \le k \le 13$ and all sufficiently large $t$ ($\exists t_0, \forall t \ge t_0$).
