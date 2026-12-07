# Well Quasi-Orders Arising from Finite Ordered Semigroups (`arXiv:2203.06535v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ondřej Klíma and Jonatan Kolegar, *Well Quasi-Orders Arising
from Finite Ordered Semigroups* (`arXiv:2203.06535v1`). All definitions, lemmas, propositions,
theorems, corollaries, examples, and Appendix constructions in the source preprint are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Well quasi-orders arising from finite ordered semigroups*
- **Author(s)**: Ondřej Klíma, Jonatan Kolegar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2203.06535v1 (`arXiv:2203.06535v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All results — including the Ramsey idempotent-factor lemma, the Stuttering Higman Lemma, Simon's
Factorization Forest Theorem, Bucher's characterization, the finite automaton decision procedure,
the six-way characterization of congeniality, the `Pol*` / `0`-simple / inverse-semigroup classes,
all worked examples (`FLRB_3`, `B_2^+`, `B_2^-`, and the Appendix automaton), and the Appendix
sequence `S_m` — are proved from first principles under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on top of `Mathlib` and `Cslib`.

## Module Architecture

- `Papers/arxiv_2203_06535.lean`: umbrella export of all submodules below.
- `Papers/arxiv_2203_06535/Defs.lean`: positive powers (`powSucc`, `powPNat`), idempotent power
  `omegaPow` (`x^ω`), Green's relations (`GreenJLe`, `GreenJ`, `GreenLLe`, `GreenL`, `GreenRLe`),
  Ramsey idempotent-factor lemma (`exists_idempotent_subprod`), Bucher's quasi-order `leSigma`,
  unavoidability (`IsUnavoidable`), `twoSidedLang`, `oneSidedLang`, `IsCongenial`, and alphabet
  reduction lemmas.
- `Papers/arxiv_2203_06535/Automaton.lean`: factor/suffix triple sets (`facSigma`, `sufSigma`),
  the deterministic automaton `AutomatonStateFor` / `AutomatonState`, state-count bound
  `stateCountBound`, periodic avoidance reduction, and a computable `Finset`-based BFS decision
  procedure (`FinAutomatonState`, `decidable_hasInfinitePath`).
- `Papers/arxiv_2203_06535/Factorization.lean`: Stuttering Higman Lemma
  (`partiallyWellOrderedOn_stutLE`) and Simon's Factorization Forest Theorem
  (`FactTree`, `exists_factTree_of_finite`).
- `Papers/arxiv_2203_06535/Bucher.lean`: Bucher's equivalence (`bucher_tfae`), finite-avoidance
  criterion, automaton criterion (`wellQuasiOrdered_leSigma_iff_not_hasInfinitePath`), and
  computable decidability (`decidable_wellQuasiOrdered_leSigma`).
- `Papers/arxiv_2203_06535/Conditions.lean`: cyclic products (`cyclicProd`), Proposition 4,
  Theorem 2 (`congenial_tfae`), Corollaries 3 and 4, and Condition (1) (`SatisfiesCond1`,
  Proposition 2).
- `Papers/arxiv_2203_06535/SpecialClasses.lean`: `SatisfiesPolstar` and Theorem 3, Proposition 3,
  equality-ordered chains of simple semigroups (`IsChainOfSimple`), `0`-simple semigroups with top
  zero (`IsZeroSimpleTopOrder`, Proposition 5), and inverse semigroups with the anti-natural order
  (`InverseSemigroup`, `AntiNatural`, Proposition 6).
- `Papers/arxiv_2203_06535/Examples.lean`: 15-element free left regular band `FLRB3` (Example 1),
  ordered Brandt semigroups `BrandtB2Plus` / `BrandtB2Minus` (Example 2), Appendix automaton
  example (Example 3 / Figure 3), equality-ordered chain witness `TwoChain`, and the counterexample
  to the literal `A^*` wording in Proposition 1(3).
- `Papers/arxiv_2203_06535/SequenceSm.lean`: Appendix sequence `Sm m hm` (`m ≥ 2`), exact
  characterization `sm_cyclicOmegaCond_iff_not_dvd`, non-existence of a uniform tuple-length bound
  (`no_uniform_bound_for_cor_pologrupove`), and counterexamples to the literal `< 2m - 1` wording
  in the Appendix definition of the order on `S_m`.

## Result Correspondence

All declarations below reside in `namespace Papers.arxiv_2203_06535`.

| Paper Reference | Lean Declaration | Module |
| --- | --- | --- |
| Lemma 1 | `exists_idempotent_subprod` | `Defs.lean` |
| Definition of `≤_σ`, congeniality (Section 2) | `leSigma`, `IsCongenial` | `Defs.lean` |
| Proposition 1 | `bucher_tfae`, `wellQuasiOrdered_leSigma_iff_isUnavoidable_twoSidedLang`, `wellQuasiOrdered_leSigma_iff_isUnavoidable_oneSidedLang` | `Bucher.lean` |
| Lemma 2 | `wellQuasiOrdered_leSigma_comp_map` | `Defs.lean` |
| Lemma 3 | `isCongenial_iff_eval` | `Defs.lean` |
| Condition (1) & Proposition 2 | `SatisfiesCond1`, `satisfiesCond1_of_isCongenial`, `le_omegaPow_mul_self_of_satisfiesCond1` | `Conditions.lean` |
| Example 1 (`FLRB_3`, Figure 1) | `FLRB3`, `card_flrb3`, `flrb3_satisfiesCond1`, `flrb3_not_isCongenial`, `flrb3_periodic_abc_avoids_twoSidedLang` | `Examples.lean` |
| Example 2 (`B_2^+`, `B_2^-`, Figure 2) | `BrandtB2`, `BrandtB2Plus`, `BrandtB2Minus`, `brandtPlus_antichain`, `brandtPlus_not_isCongenial`, `brandtMinus_isCongenial`, `isUnavoidable_brandtMinus_three_words`, `antiNatural_brandtB2_le_iff` | `Examples.lean` |
| Proposition 3 | `isCongenial_of_le_mul_omegaPow` | `SpecialClasses.lean` |
| Lemma 4 (Section 4) | `wellQuasiOrdered_leSigma_iff_finite_avoiding`, `isUnavoidable_twoSidedLang_iff_finite_avoiding` | `Bucher.lean`, `Automaton.lean` |
| Lemma 5 & state bound | `AutomatonState`, `runFor_spec`, `automatonRun_isSome_iff_disjoint_facSigma`, `automatonRun_eq_some_sufSigma`, `stateCountBound`, `card_automatonState_le` | `Automaton.lean` |
| Theorem 1 | `wellQuasiOrdered_leSigma_iff_not_hasInfinitePath` | `Bucher.lean` |
| Corollary 1 | `decidable_wellQuasiOrdered_leSigma` | `Bucher.lean` |
| Corollary 2 & one-sided variant | `exists_avoiding_twoSidedLang_iff_periodic`, `exists_avoiding_oneSidedLang_iff_periodic` | `Automaton.lean` |
| Proposition 4 | `exists_pow_gt_one_leSigma` | `Conditions.lean` |
| Theorem 2 | `congenial_tfae` | `Conditions.lean` |
| Corollary 3 | `wellQuasiOrdered_leSigma_iff_isCongenial_of_surjective` | `Conditions.lean` |
| Corollary 4 | `isCongenial_iff_forall_cyclic_omegaPow` | `Conditions.lean` |
| Proposition 5 | `IsZeroSimple`, `IsZeroSimpleTopOrder`, `isCongenial_of_zeroSimpleTopOrder` | `SpecialClasses.lean` |
| Proposition 6 | `InverseSemigroup`, `AntiNatural`, `isCongenial_of_inverseSemigroup_antiNatural` | `SpecialClasses.lean` |
| Theorem 3, Equation (2) & equality-order chains | `SatisfiesPolstar`, `isCongenial_of_satisfiesPolstar`, `IsChainOfSimple`, `satisfiesPolstar_iff_isChainOfSimple_of_eq_order`, `TwoChain`, `twoChain_isChainOfSimple_and_congenial` | `SpecialClasses.lean`, `Examples.lean` |
| Example 3 (Appendix Automaton, Figure 3) | `card_automatonState_brandtPlusHom`, `brandtPlus_reachable_triples_subset`, `card_reachable_brandtPlusHom_le` | `Examples.lean` |
| Appendix Sequence `S_m` & Equation (3) | `Sm`, `sm_conj_isIdempotentElem`, `sm_cyclicOmegaCond_iff_not_dvd`, `sm_not_isCongenial`, `no_uniform_bound_for_cor_pologrupove` | `SequenceSm.lean` |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib` and `Cslib` carriers, including
`FreeSemigroup`, `MulHom` (`→ₙ*`), `IsIdempotentElem`, `MulLeftMono` / `MulRightMono`,
`WellQuasiOrdered`, `Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂` (Higman's
Lemma), `List.TFAE`, `Subsemigroup.closure`, `Cslib.ωSequence`, and
`Cslib.ωSequence.frequently_in_finite_type`.

## Formalization Notes

Two minor typographical slips in `arXiv:2203.06535v1` were identified, witnessed by
counterexamples under standard Lean axioms, and repaired sharply while proving all downstream
results:

1. **Proposition 1, item (3) (Section 2, `arXiv:2203.06535v1`)**: The statement writes
   $L'_\sigma = \{ a w \mid a \in A,\ w \in A^*,\ a \le_\sigma a w \}$ with $w \in A^*$. Allowing
   the empty word $w = \varepsilon$ places every single letter $a \in A$ in the language (since
   $a \le_\sigma a$), making it unconditionally unavoidable even when $\le_\sigma$ is not a WQO.
   This is witnessed on the non-congenial Brandt semigroup $B_2^+$ by
   `Papers.arxiv_2203_06535.bucher_literal_oneside_counterexample` (`Examples.lean`). As the
   authors themselves note in Section 4, the intended language uses nonempty words $w \in A^+$
   (`oneSidedLang`), under which the full three-way equivalence is proved in
   `Papers.arxiv_2203_06535.bucher_tfae`.

2. **Appendix ordered semigroups `S_m` (`arXiv:2203.06535v1`)**: When defining the partial order
   on $S_m$, the text writes "for two factors $x, y$ of $u^\infty$ of length smaller than
   $2m - 1$", whereas the non-zero elements of $S_m$ are all factors of length at most $2m - 1$.
   Excluding factors of maximal length $2m - 1$ (`smLiteralLe`) breaks right-monotonicity of
   multiplication at $m = 4$ (proved in
   `Papers.arxiv_2203_06535.sm_literal_order_not_mulRightMono`) and violates Equation (3) for
   $S_3$ and $n = 2$ despite $3 \nmid 2$ (proved in
   `Papers.arxiv_2203_06535.sm_literal_order_fails_eq_pologrupaSm`). Allowing length $\le 2m - 1$
   (`Sm.le`, matching the carrier of $S_m$) yields a valid finite ordered semigroup and establishes
   the full equivalence `Papers.arxiv_2203_06535.sm_cyclicOmegaCond_iff_not_dvd` and
   `Papers.arxiv_2203_06535.no_uniform_bound_for_cor_pologrupove`.
