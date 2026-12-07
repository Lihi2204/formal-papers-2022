# Existence and Construction of Voting Situations Concordant with Ranking Patterns

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emilio De Santis and Fabio Spizzichino, *Existence and construction of
voting situations concordant with ranking patterns* (`arXiv:2205.15679v1`).

## Formalization Notes

All items below refer to the compiled source `main.tex`
(`arXiv:2205.15679v1`). None affect the main theorem statements of the paper (Theorems 1–7 or
Corollary 1), all of which are verified as stated.

### 1. Example 1 (`main.tex:1520, 1526–1529`)

- **Note**: For the $m = 3$ load-sharing model with $a = 1/306$, the total initial rate is
  $\widehat{M}_3 = 3(1 - a^2)$ (`main.tex:1516`) and the two-candidate rate is
  $\widehat{M}_2 = 2 - a$. The displayed formulas for $p(1, 3, 2)$ (`main.tex:1520`) and
  $p(3, 2, 1)$ (`main.tex:1526–1527`) write the denominator as $3(1 - a)^2(2 - a)$ instead of
  $3(1 - a^2)(2 - a)$, and line 1529 correspondingly states that multiplying all six probabilities
  by $3(1 - a)^2(2 - a)$ yields polynomials of degree at most $3$. With $3(1 - a)^2(2 - a)$ in
  place of $3(1 - a^2)(2 - a)$, the six printed values do not sum to $1$, and the common clearing
  factor $(1 - a^2) = (1 - a)(1 + a)$ is needed to cancel $(1 + a)$ in $p(1, 2, 3)$ and
  $p(3, 1, 2)$.
- **Lean witness**: `Papers.arxiv_2205_15679.example1_printed_prob_discrepancy`
  (`Papers/arxiv_2205_15679/Examples.lean`) proves at $a = 1/306$ that
  $3(1 - a)^2(2 - a) \neq 3(1 - a^2)(2 - a)$ and that the sum of the six displayed fractions is
  not equal to $1$.
- **Formalized statement**: `Papers.arxiv_2205_15679.example1_lsEpsilon_permProb`
  (`Papers/arxiv_2205_15679/VoterCounts.lean`) computes all six permutation probabilities directly
  on the genuine load-sharing measure `lsEpsilonMeasure example1Pattern (canonicalEps 3)` with
  the exact denominator $3(1 - a^2)(2 - a)$ for $p(1, 3, 2)$ and $p(3, 2, 1)$, and
  `Papers.arxiv_2205_15679.example1_repaired_prob_sum_eq_one`
  (`Papers/arxiv_2205_15679/Examples.lean`) verifies that they sum to $1$ and clear to positive
  integers upon multiplying by $3(1 - a^2)(2 - a) \cdot 306^3$.

### 2. Example 3 (`main.tex:1677–1682`)

- **Note**: In the concrete $m = 4$ example illustrating equation (33), the pair
  $\{2, 3\}$ is specified twice with conflicting values:
  $\sigma(\{2, 3\}, 2) = 1, \sigma(\{2, 3\}, 3) = 1$ (`main.tex:1677`) and
  $\sigma(\{2, 3\}, 2) = 1, \sigma(\{2, 3\}, 3) = 2$ (`main.tex:1681–1682`), while the pair
  $\{2, 4\}$ is omitted. Inspecting the resulting $24$-voter voting situation
  (`main.tex:1688–1704`), permutations ending in $(2, 4)$ or $(4, 2)$ receive weight $1$, whereas
  permutations ending in $(2, 3)$ receive weight $2$ and those ending in $(3, 2)$ receive
  weight $0$, confirming that line 1677 was intended to specify
  $\sigma(\{2, 4\}, 2) = 1, \sigma(\{2, 4\}, 4) = 1$.
- **Lean witness**: `Papers.arxiv_2205_15679.example3_printed_spec_contradiction`
  (`Papers/arxiv_2205_15679/Examples.lean`) proves that no `RankingPattern 4` can simultaneously
  assign values $1$ and $2$ to candidate $3$ in $\{2, 3\}$.
- **Formalized statement**: `Papers.arxiv_2205_15679.example3Pattern4`,
  `totalVoters_example3VS4`, `isQConcordant_example3VS4`, and
  `example3VS4_values_{two,one,zero}` (`Papers/arxiv_2205_15679/Examples.lean`) verify that the
  repaired $m = 4$ pattern with $\sigma(\{2, 4\}, 2) = \sigma(\{2, 4\}, 4) = 1$ yields the exact
  $24$-voter table on lines 1688–1704 and is $q$-concordant with it.

### 3. Intermediate Denominator Sign in the Proof of Theorem 4 (`main.tex:1196, 1200, 1205, 1210`)

- **Note**: In the proof of Theorem 4, the total rate $\hat{M}_{k - 1}$ from the Appendix
  total-rate formula (`main.tex:2496–2497`, where the sign is negative) is momentarily
  written with a plus sign, $z_m^{m - k}(m + 1 - k) + \frac{(m + 1 - k)(m - k)}{2}$, in lines
  1196, 1200, 1205, and the left-hand side of line 1210, before reverting to the correct minus
  sign in the right-hand side of line 1210–1211 and the definition of $\bar{\theta}_m$ in (24).
- **Lean witness**: `Papers.arxiv_2205_15679.infsol2_proof_sign_discrepancy`
  (`Papers/arxiv_2205_15679/Examples.lean`) verifies that the printed `+` and `-` expressions
  differ for $m = 3, k = 1, z_3 = 306$.
- **Formalized statement**: `Papers.arxiv_2205_15679.explicitStrictVS_cast_eq_permProb_mul_barTheta`
  (`Papers/arxiv_2205_15679/VoterCounts.lean`) establishes the exact product identity using the
  correct minus sign throughout, proving Theorem 4 as stated.

### 4. Final Denominator in the Inductive Step of Theorem 6 (`main.tex:2657`)

- **Note**: In the inductive step of the proof of Theorem 6, the denominator of the last term
  (`main.tex:2657`) is written $\ell - n(n + 1)\varepsilon^{(n + 1)}(n + 1)$ instead of
  $(n + 1) - \frac{n(n + 1)}{2}\varepsilon^{(n + 1)}(n + 1)$ (which is $\hat{M}_{m - (n + 1)}$
  from the Appendix total-rate formula for $h = n + 1$).
- **Lean witness**: `Papers.arxiv_2205_15679.th1semplificato_proof_denom_discrepancy`
  (`Papers/arxiv_2205_15679/Examples.lean`) verifies that the two expressions disagree for
  $n = 2$ and $\varepsilon = 1/10$.
- **Formalized statement**: `Papers.arxiv_2205_15679.totalRate_lsEpsilonParams`
  (`Papers/arxiv_2205_15679/LoadSharing.lean`) proves the exact formula
  $h - \frac{h(h - 1)}{2}\varepsilon(h)$, which is used to prove Theorem 6
  (`exists_lsEpsilon_isPConcordant` and `exists_rat_lsEpsilon_isPConcordant` in
  `Papers/arxiv_2205_15679/StrictExistence.lean`).

## Source & Attribution

- **Title**: *Existence and construction of voting situations concordant with ranking patterns*
- **Author(s)**: Emilio De Santis, Fabio Spizzichino
- **Copyright**: Copyright © 2022 Emilio De Santis, Fabio Spizzichino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.15679v1 (`arXiv:2205.15679v1`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, theorem, corollary, example, and remark in
`main.tex` (up to `\end{document}`) is formalized inside
`namespace Papers.arxiv_2205_15679` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms.

The multivariate load-sharing survival models in the Appendix are constructed as genuine
absolutely continuous probability measures (`lsMeasure ≪ volume`) on `Fin m → ℝ` via pushforwards
of product exponential measures (`ProbabilityTheory.expMeasure`), with verified permutation
probabilities, winning probabilities, and right-hand multivariate conditional hazard rate limits.
In particular, both the qualitative continuity proof (Theorem 6) and the
quantitative bound cited from De Santis–Spizzichino (Theorem 7 and Corollary
1) as well as the realization of arbitrary permutation distributions by
order-dependent load-sharing models (used in Remark 2) are proved directly from
first principles.

Minor typographical discrepancies identified in intermediate displays and two concrete examples
are documented with compiling Lean counterexamples and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Ranking functions & patterns (Defs. 1–2), `p`-/`q`-concordance (Defs. 3–4), Remark 1, Props. 1–2 | `Papers/arxiv_2205_15679/Defs.lean` | `IsRankingFunction`, `RankingPattern`, `VotingSituation`, `votes`, `IsNoTie`, `permProb`, `winProb`, `IsPConcordant`, `IsQConcordant`, `winProb_eq_sum_permProb`, `existsUnique_isPConcordant`, `votingMeasure`, `winProb_votingMeasure`, `isPConcordant_iff_isQConcordant` |
| Section 3: Operations on voting situations (Props. 3–4) | `Papers/arxiv_2205_15679/Defs.lean` | `smulVS`, `shiftVS`, `addVS`, `isQConcordant_smulVS`, `isQConcordant_shiftVS`, `votes_addVS` |
| Section 3: Tie index `I(σ)`, pattern splitting, inductive reduction | `Papers/arxiv_2205_15679/WeakInduction.lean` | `tieIndex`, `tieIndex_eq_zero_iff_isStrict`, `splitRankingLower`, `splitRankingUpper`, `combineVS`, `isQConcordant_combineVS`, `exists_isQConcordant_of_forall_strict` |
| Section 3: Theorems 1 & 2 | `Papers/arxiv_2205_15679/StrictExistence.lean` | `exists_isQConcordant_of_isStrict`, `exists_isQConcordant` |
| Section 4: Voter count sets `Θ_m`, `Θ̂_m`, explicit `θ̄_m`, Theorems 3, 4, 5 | `Papers/arxiv_2205_15679/VoterCounts.lean` | `validVoterCounts`, `validStrictVoterCounts`, `infsol`, `validVoterCounts_infinite`, `barTheta`, `explicitStrictVS`, `vote`, `infsol2` |
| Section 5: Cardinality inequalities, Remark 2 | `Papers/arxiv_2205_15679/WeakInduction.lean`, `Papers/arxiv_2205_15679/StrictExistence.lean` | `card_strictRankingPattern_eq`, `card_strictRankingPattern_lt_card_rankingPattern`, `card_rankingPattern_lt_prod_pow`, `exists_orderDependentLS_isPConcordant` |
| Section 5: Examples 1–3 | `Papers/arxiv_2205_15679/Examples.lean`, `Papers/arxiv_2205_15679/VoterCounts.lean` | `example1VS`, `isQConcordant_example1VS`, `example1_lsEpsilon_permProb`, `isQConcordant_example2CombinedVS`, `pairOnlyVS`, `totalVoters_pairOnlyVS`, `isQConcordant_pairOnlyVS`, `isQConcordant_example3VS4` |
| Appendix: Load-sharing models, M.C.H.R., conditional residual law, `LS(ε, σ)`, Theorems 6–7, Corollary 1 | `Papers/arxiv_2205_15679/LoadSharing.lean`, `Papers/arxiv_2205_15679/LoadSharingMCHR.lean`, `Papers/arxiv_2205_15679/StrictExistence.lean` | `OrderDependentLS`, `LoadSharingParams`, `lsMeasure`, `lsMeasure_absolutelyContinuous_volume`, `permProb_lsMeasure`, `cond_prefixEvent_snoc_lsMeasure`, `winProb_lsMeasure`, `mchr_empty_lsMeasure`, `cond_prefixEvent_map_prefixTimes_residualTimes_lsMeasure`, `mchr_cond_lsMeasure_direct`, `mchr_cond_lsMeasure_orderedBox`, `exists_orderDependentLS_of_pmf`, `lsEpsilonMeasure`, `totalRate_lsEpsilonParams`, `winProb_lsEpsilon_eq_of_eq_above`, `exists_rat_lsEpsilon_isPConcordant`, `exists_lsEpsilon_isPConcordant`, `isPConcordant_lsEpsilon_of_explicit_bound`, `isPConcordant_lsEpsilon_canonical` |
