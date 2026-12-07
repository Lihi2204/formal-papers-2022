# Tower Gaps in Multicolour Ramsey Numbers (`arXiv:2202.14032v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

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
| `Papers/arxiv_2202_14032/Defs.lean` | Generalized Ramsey numbers `rainbowRamsey` / `cliqueRainbowRamsey` (`IsRainbow`, bridge `cliqueRainbowRamsey_two_two_eq_hypergraphRamsey₂`), sequence pattern predicates (`IsHomogeneous` for monotonic sequences), binary `delta` / `deltaSeq`, generalized/balanced/CFR hedgehogs, `piercingNumber` (reusing `Real.binaryTower` and `TauCeti.UniformHypergraph.IsDegenerate`) |
| `Papers/arxiv_2202_14032/SetColoring.lean` | Section 1: set-colouring Ramsey numbers `setColoringRamsey` ($R_k(t; q, s)$), coincidence `setColoringRamsey_sub_one_eq` ($R_k(t; q, q-1) = r_k(t; q, q)$), and reduction bound `cliqueRainbowRamsey_le_setColoringRamsey` |
| `Papers/arxiv_2202_14032/MaxInduced.lean` | Section 2.1: pattern equivalence API, `132`-/`231`-avoidance characterizations (`hasLeftProperty_iff_avoidsPattern_perm132`, `hasRightProperty_iff_avoidsPattern_perm231`), reversal duality, Lemma 2.5 (`exists_perm_avoiding_231`, `exists_perm_avoiding_231_maxInduced`) |
| `Papers/arxiv_2202_14032/MaxInducedSplit.lean` | Section 2.1: canonical `rankPattern`, interval-trimming and permutation splitting/splicing lemmas |
| `Papers/arxiv_2202_14032/MaxInducedEH.lean` | Section 2.1: max-induced dichotomy (`maxInduced_dichotomy`), Theorem 2.2 (`hasMaxInducedEH_iff_exists_132_231_avoiding`, `hasMaxInducedEH_iff_exists_left_right`), Corollary 2.3 (`perm_hasMaxInducedEHWith_of_hasUniqueLocalMin`, `perm_hasMaxInducedEH_iff_hasUniqueLocalMin`, `perm_hasMaxInducedEH_iff_avoidsPattern_132_231`) |
| `Papers/arxiv_2202_14032/MaxInducedCatalan.lean` | Section 2.1: Catalan enumeration (`card_avoids132_perms_eq_catalan`, `card_avoids231_perms_eq_catalan`, `card_leftProperty_perms_eq_catalan`, `card_rightProperty_perms_eq_catalan`) and Corollary 2.4 (`catalan_is_maxInducedPatternThreshold`) |
| `Papers/arxiv_2202_14032/Separated.lean` | Section 2.2: Lemma 2.6 (`containsSeparatedPattern_of_hasUniqueMax`); Section 3: $\delta$-sequence properties `(1)` and `(2)` (`deltaSeq_hasUniqueMax`, `delta_endpoints_eq_max`, `delta_zero_last_eq_max`), Claim 2.1 (`claim_correspEdge`), separated $\delta$-correspondence (`separated_delta_corresp`) |
| `Papers/arxiv_2202_14032/SteppingUp.lean` | Section 3: Proposition 3.1 (`proposition_fmm`, `cliqueRainbowRamsey_fmm`), Theorem 1.3 (`r_plus_one_step_up_first`, `r_plus_one_step_up_second`, `two_r_step_up`, `theorem_step_up`), Corollaries 1.4 and 1.5 (`corollary_cliquescolours`, `corollary_3_3`) |
| `Papers/arxiv_2202_14032/HedgehogUpper.lean` | Section 4: Lemma 4.1 (`gen_hedgehogs_ramsey_le`, `gen_hedgehogs_ramsey_gt`), Lemma 1.6 (`balancedHedgehog_ramsey_le`, `balancedHedgehog_ramsey_gt`), Proposition 4.4 (`exists_sunflower_of_piercingNumber`), Theorem 1.2(a) (`balancedHedgehog_ramsey_upper`) |
| `Papers/arxiv_2202_14032/HedgehogLower.lean` | Section 4: Theorem 1.2(b) and combined (`balancedHedgehog_ramsey_lower`, `theorem_hedgehogs_upper_lower`), Lemma 4.3 CFR hedgehog counterexample (`cfrHedgehog_lemma_counterexample`) and repaired bound (`cfrHedgehog_ramsey_lower`) |
| `Papers/arxiv_2202_14032/BurrErdos.lean` | Section 4.1: Proposition 4.5 (`burrErdosGraph_isDegenerate`, `burrErdosGraph_ramsey_lower`, `proposition_burr_erdos_counterexample`) |

## Key Formalized Results

- **Theorem 1.2 (`thm:hedgehogs_upper`)** (`Ramsey_arXiv-final.tex:154-160`):
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_upper`,
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_lower`,
  `Papers.arxiv_2202_14032.theorem_hedgehogs_upper_lower`
- **Set-colouring Ramsey relation** (`Ramsey_arXiv-final.tex:180-183`):
  `Papers.arxiv_2202_14032.setColoringRamsey_sub_one_eq`,
  `Papers.arxiv_2202_14032.cliqueRainbowRamsey_le_setColoringRamsey`
- **Theorem 1.3 (`thm:step-up`)** (`Ramsey_arXiv-final.tex:192-199`):
  - `Papers.arxiv_2202_14032.r_plus_one_step_up_first` (part (a): `3 ≤ k, q, p`, standing domain `p ≤ q`, `p ≤ catalan k - 2`)
  - `Papers.arxiv_2202_14032.r_plus_one_step_up_second` (part (b): `3 ≤ k, q, p`, `p ≤ catalan k`)
  - `Papers.arxiv_2202_14032.two_r_step_up` (part (c): `3 ≤ k, q, p`, `p ≤ k!`)
  - `Papers.arxiv_2202_14032.theorem_step_up` (unified `(c, t₀)` statement)
- **Corollary 1.4 (`cor:cliquescolours`)** (`Ramsey_arXiv-final.tex:203-206`):
  `Papers.arxiv_2202_14032.corollary_cliquescolours`
- **Corollary 1.5 (`cor:(3,3)`)** (`Ramsey_arXiv-final.tex:207-210`):
  `Papers.arxiv_2202_14032.corollary_3_3`
- **Lemma 1.6 (`lem:hedgehogs_construction`)** (`Ramsey_arXiv-final.tex:219-224`):
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_le`,
  `Papers.arxiv_2202_14032.balancedHedgehog_ramsey_gt`
- **Claim 2.1 (`CorrespEdge`)** (`Ramsey_arXiv-final.tex:266-268`):
  `Papers.arxiv_2202_14032.claim_correspEdge`
- **Theorem 2.2 (`thm:indEHfam`)** (`Ramsey_arXiv-final.tex:273-275`):
  `Papers.arxiv_2202_14032.hasMaxInducedEH_iff_exists_132_231_avoiding`,
  `Papers.arxiv_2202_14032.hasMaxInducedEH_iff_exists_left_right`
- **Corollary 2.3 (`cor: maxEH`)** (`Ramsey_arXiv-final.tex:279-281`):
  `Papers.arxiv_2202_14032.perm_hasMaxInducedEHWith_of_hasUniqueLocalMin`,
  `Papers.arxiv_2202_14032.perm_hasMaxInducedEH_iff_hasUniqueLocalMin`,
  `Papers.arxiv_2202_14032.perm_hasMaxInducedEH_iff_avoidsPattern_132_231`
- **Corollary 2.4 (`cat`)** (`Ramsey_arXiv-final.tex:286-288`):
  `Papers.arxiv_2202_14032.card_avoids132_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.card_avoids231_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.card_leftProperty_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.card_rightProperty_perms_eq_catalan`,
  `Papers.arxiv_2202_14032.catalan_is_maxInducedPatternThreshold`
- **Lemma 2.5 (`231_avoiding`)** (`Ramsey_arXiv-final.tex:291-294`):
  `Papers.arxiv_2202_14032.exists_perm_avoiding_231`,
  `Papers.arxiv_2202_14032.exists_perm_avoiding_231_maxInduced`
- **Lemma 2.6 (`lem:spread_or_all`)** (`Ramsey_arXiv-final.tex:364-366`):
  `Papers.arxiv_2202_14032.containsSeparatedPattern_of_hasUniqueMax`
- **Proposition 3.1 (`fmm`)** (`Ramsey_arXiv-final.tex:474-476`):
  `Papers.arxiv_2202_14032.proposition_fmm`,
  `Papers.arxiv_2202_14032.cliqueRainbowRamsey_fmm`
- **Lemma 4.1 (`lem:gen_hedgehogs`)** (`Ramsey_arXiv-final.tex:550-555`):
  `Papers.arxiv_2202_14032.gen_hedgehogs_ramsey_le`,
  `Papers.arxiv_2202_14032.gen_hedgehogs_ramsey_gt`
- **Lemma 4.3 (Section 4 CFR Hedgehog Lemma)** (`Ramsey_arXiv-final.tex:602-607`):
  `Papers.arxiv_2202_14032.cfrHedgehog_lemma_counterexample`,
  `Papers.arxiv_2202_14032.cfrHedgehog_ramsey_lower`
- **Proposition 4.4 (`fact:deg_gives_matching`)** (`Ramsey_arXiv-final.tex:620-623`):
  `Papers.arxiv_2202_14032.exists_sunflower_of_piercingNumber`
- **Proposition 4.5 (`nbe`)** (`Ramsey_arXiv-final.tex:674-676`):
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

1. **Lemma 4.3 (Section 4 Conlon–Fox–Rödl hedgehog lemma, `Ramsey_arXiv-final.tex:602-607`,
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

2. **Standing colour-count domain ($q \ge p$, $q \ge 1$) and subtraction guards (`Ramsey_arXiv-final.tex:162, 180-183, 192-199, 219-224, 474-476, 550-555`):**
   Throughout the paper, $\mathbb{N}$ denotes positive integers in parameter roles and $r_k(G; q, p)$
   is defined for $q \ge p$ (`Ramsey_arXiv-final.tex:162`). The Lean formalization states these
   standing preconditions explicitly wherever totalization on `0 : ℕ` or `ℕ`-subtraction would
   otherwise fail:
   - **Theorem 1.3(a)** (`Papers.arxiv_2202_14032.r_plus_one_step_up_first` and
     `Papers.arxiv_2202_14032.theorem_step_up`, `Ramsey_arXiv-final.tex:192-199`): explicit
     `p ≤ q` (necessary because for $q < p$, $r_k(t; q, p) = t$ and $r_{k+1}(t^c; q, p) = t^c < 2^{t-1}$
     for large $t$).
   - **Section 1 set-colouring relations** (`Papers.arxiv_2202_14032.setColoringRamsey_sub_one_eq`,
     `Papers.arxiv_2202_14032.cliqueRainbowRamsey_le_setColoringRamsey`,
     `Ramsey_arXiv-final.tex:180-183`): explicit `2 ≤ q` and `2 ≤ p ≤ q` (nonempty colour-subset
     sizes and `q - 1`, `p - 2` subtraction guards).
   - **Proposition 3.1 (`fmm`)** (`Papers.arxiv_2202_14032.proposition_fmm`,
     `Ramsey_arXiv-final.tex:474-476`): explicit `1 ≤ q` (nonempty colour set; for `k < 2`, `n = 2 < t`
     holds vacuously, so no lower bound on `k` is required; `Papers.arxiv_2202_14032.cliqueRainbowRamsey_fmm`
     uses `2 ≤ q`).
   - **Lemma 4.1 (`lem:gen_hedgehogs`)** (`Papers.arxiv_2202_14032.gen_hedgehogs_ramsey_le`,
     `gen_hedgehogs_ramsey_gt`, `Ramsey_arXiv-final.tex:550-555`) and **Lemma 1.6
     (`lem:hedgehogs_construction`)** (`Papers.arxiv_2202_14032.balancedHedgehog_ramsey_le`,
     `balancedHedgehog_ramsey_gt`, `Ramsey_arXiv-final.tex:219-224`): explicit `s ≤ k`, `1 ≤ p'`,
     and `k.choose s ≤ q` (reflecting `k > s` at `Ramsey_arXiv-final.tex:543` and $q \ge p'p + 1 > p = \binom{k}{s}$
     from `Ramsey_arXiv-final.tex:162, 566`; without `k.choose s ≤ q`, $q' = \binom{q}{p} = 0$ makes
     the `0`-colouring Ramsey number drop below $t$), plus `1 ≤ t` in the strict `- 1 < ...`
     forms (`gen_hedgehogs_ramsey_gt`, `balancedHedgehog_ramsey_gt`) to guard `0 - 1` subtraction.

3. **Implicit asymptotic quantifier (`∃ t₀, ∀ t ≥ t₀`) in Corollaries 1.4 and 1.5 (`Ramsey_arXiv-final.tex:203-210`):**
   Corollaries 1.4 (`cor:cliquescolours`) and 1.5 (`cor:(3,3)`) leave $t$ free as an implicitly
   sufficiently large parameter (their proofs at `Ramsey_arXiv-final.tex:485-493` chain
   Proposition 3.1 and Theorem 1.3, both stated for $t > t_0$). For small $t$ (e.g. $t = 3$ when
   $k = 4$, or $t = k$ when $k \ge 5$), $r_k(t; q, 5) = t$ and $r_k(t; 3, 3) = t$ lie strictly below
   $T_{k-1}(t^c) \ge T_{k-1}(1)$. Both `Papers.arxiv_2202_14032.corollary_cliquescolours` and
   `Papers.arxiv_2202_14032.corollary_3_3` quantify `∃ t₀ : ℕ, ∀ t ≥ t₀` explicitly.

4. **Piercing-number uniformity and positive-parameter guards in Propositions 4.4 and 4.5 (`Ramsey_arXiv-final.tex:616, 620-623, 674-676`):**
   Proposition 4.4 (`fact:deg_gives_matching`, `Papers.arxiv_2202_14032.exists_sunflower_of_piercingNumber`)
   assumes `2 ≤ r`, matching the standing precondition `|A| < r` (`Ramsey_arXiv-final.tex:616`)
   for $A = \{v\}$ and preventing `(r - 1) * m` from collapsing to `0` when $r \le 1$.
   Proposition 4.5 (`nbe`, `Papers.arxiv_2202_14032.proposition_burr_erdos_counterexample`)
   quantifies over positive $n$ (`1 ≤ n`).
