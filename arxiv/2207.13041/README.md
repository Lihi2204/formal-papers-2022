# On the Outcome Map of MVP Parking Functions: Permutations Avoiding 321 and 3412, and Motzkin Paths

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2207.13041` (publication date `2022-07-26`, *Enumerative
Combinatorics and Applications* 3:2 (2023), Article #S2R11) in `namespace Papers.arxiv_2207_13041`.

## Formalization Notes

All numbered theorems, propositions, lemmas, and corollaries in the staged source
`main.tex` (`arXiv:2207.13041`, publication date `2022-07-26`,
*Enumerative Combinatorics and Applications* 3:2 (2023), Article #S2R11) are formalized and proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Below we record three
minor typographical slips in inline worked examples and prose displays—together with their
mechanized refutations and evaluations in `namespace Papers.arxiv_2207_13041`—and one minor
subscript and tail-notation typo in Corollary 4.3 that is repaired to match the intended statement.

### 1. Worked outcome display for `(1, 1, 1, 1)` (`main.tex`, Section 1, line 155)

- **Source text** (`main.tex`, line 155): writes
  $\mathcal{O}_{\mathrm{MVP}_4}((1, 1, 1, 1)) = (4, 3, 2, 1)$ when contrasting classical and MVP
  outcomes, whereas `main.tex`, line 135 earlier computes that cars $1, 2, 3, 4$ park in spots
  occupied at the end in the order $(4, 1, 2, 3)$.
- **Formalization**: under the sequential MVP parking rule on $\alpha = (1, 1, 1, 1)$ (`allZeros4`),
  car $1$ parks in spot $1$; car $2$ parks in spot $1$ and bumps car $1$ to spot $2$; car $3$ parks
  in spot $1$ and bumps car $2$ to spot $3$; and car $4$ parks in spot $1$ and bumps car $3$ to
  spot $4$, giving final configuration $(4, 1, 2, 3)$ (`allZeros4Perm`). In
  `Papers/arxiv_2207_13041/AllowedSpots.lean`, `not_isMVPOutcome_allZeros4_revPerm` and
  `mvpOutcome_allZeros4_ne_revPerm` refute $(4, 3, 2, 1)$ (`Fin.revPerm`), while
  `isMVPOutcome_allZeros4` and `mvpOutcome_allZeros4` establish $\mathcal{O}_{\mathrm{MVP}_4}(\alpha)
  = (4, 1, 2, 3)$.

### 2. Subscript convention in the `341526` example (`main.tex`, Section 3, lines 337–346)

- **Source text** (`main.tex`, lines 337–346, Example 3.1 following Definition 3.2):
  for $\pi = 341526 \in \mathfrak{S}_6$, writes $\mathcal{C}_2(\pi) = \{3, 4, 5, 2\}$ and
  $\Omega_2(\pi) = \{1, 2, 4, 5\}$ ("since cars $3, 4, 5$ arrived after car $2$ and have parked
  left of car $2$").
- **Formalization**: in Definition 3.1 (`main.tex`, lines 312–320) and Definition 3.2
  (`main.tex`, lines 321–329), the subscript $j \in [n]$ indexes the parking spot ($\pi_j = i$).
  For $\pi = 341526$ (`example31Perm`), spot $j = 2$ (0-indexed `1`) holds car $\pi_2 = 4$, giving
  $\mathcal{C}_2(\pi) = \{4\}$ and $\Omega_2(\pi) = \{2\}$, whereas car $i = 2$ sits at spot
  $j = 5$ ($\pi_5 = 2$, 0-indexed `4`), where $\mathcal{C}_5(\pi) = \{2, 3, 4, 5\}$ and
  $\Omega_5(\pi) = \{1, 2, 4, 5\}$. In `Papers/arxiv_2207_13041/AllowedSpots.lean`,
  `candidateCars_example31Perm_one_ne` and `allowedSpots_example31Perm_one_ne` refute the literal
  $j = 2$ sets, `candidateCars_example31Perm_one` and `allowedSpots_example31Perm_one` evaluate
  $j = 2$, and `candidateCars_example31Perm_four` and `allowedSpots_example31Perm_four` confirm the
  displayed sets at spot $j = 5$.

### 3. Cycle-direction label and exponent typo in decreasing $k$-cycle examples (`main.tex`, Section 3.1, lines 832–834 and 863)

- **Source text** (`main.tex`, line 833, Example 3.5; and line 863): writes that
  $\tau = \langle 5, 4, 3, 2, 1 \rangle = (5, 1, 2, 3, 4)$ "is an increasing $5$-cycle with
  $b = 5$", and in line 863 writes $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}((1, 2, 3, 6, 4, 5))| =
  2^{2-1} = 4$ for the decreasing $3$-cycle $\pi = \langle 6, 5, 4 \rangle$.
- **Formalization**: under the consecutive cycle definitions (`main.tex`, lines 783–786 and
  822–825), $\tau = \langle 5, 4, 3, 2, 1 \rangle = (5, 1, 2, 3, 4)$ is a *decreasing* $5$-cycle
  with $b = 5$ (and fiber size $2^{5-1} = 16$), while for $k = 3$ the exponent in $2^{k-1} = 4$ is
  $2^{3-1} = 4$. In `Papers/arxiv_2207_13041/KCycles.lean`,
  `not_isIncreasingKCycle_inv_cycleIcc_zero_four` refutes `IsIncreasingKCycle τ 5`,
  `isDecreasingKCycle_zero_four` and `card_mvpFiber_inv_cycleIcc_zero_four` prove
  `IsDecreasingKCycle τ 5` and $|\mathcal{O}_{\mathrm{MVP}_5}^{-1}(\tau)| = 16$, and
  `isDecreasingKCycle_three_five`, `card_mvpFiber_inv_cycleIcc_three_five`, and
  `card_mvpFiber_inv_cycleIcc_three_five_ne_two_pow_one` prove `IsDecreasingKCycle π 3` and
  $|\mathcal{O}_{\mathrm{MVP}_6}^{-1}(\pi)| = 4 \neq 2^{2 - 1}$.

### 4. Subscript and tail notation in Corollary 4.3 (`main.tex`, Section 4.1, lines 1305–1308)

- **Source text** (`main.tex`, lines 1305–1308, Corollary 4.3 following Lemma 4.7): writes the
  extended permutation as $\pi' = w_0(n+1)(n+1)\cdots(m-1)m \in \mathfrak{S}_n$ and its fiber as
  $|\mathcal{O}_{\mathrm{MVP}_n}^{-1}(\pi')| = |\mathcal{M}_n|$.
- **Formalization**: the intended extension appends the strictly increasing fixed tail
  $(n+1)(n+2)\cdots m$ to yield $\pi' \in \mathfrak{S}_m$, with fiber taken under
  $\mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi')$. In `Papers/arxiv_2207_13041/IncreasingTail.lean`,
  `extendIncreasingTail` defines $\pi' \in \mathfrak{S}_m$ for all $n \le m$, and
  `mvpFiberExtendIncreasingTailRevPermEquivMotzkinPath`,
  `card_mvpFiber_extendIncreasingTail_revPerm_eq_card_motzkinPath`, and
  `card_mvpFiber_extendIncreasingTail_revPerm` establish
  $|\mathcal{O}_{\mathrm{MVP}_m}^{-1}(\pi')| = |\mathcal{M}_n| = M_n$.

## Source & Attribution

- **Title**: *On the Outcome Map of MVP Parking Functions: Permutations Avoiding 321 and 3412, and Motzkin Paths*
- **Author(s)**: Pamela E. Harris, Brian M. Kamau, J. Carlos Martínez Mori, Roger Tian
- **Copyright**: Copyright © 2022 Pamela E. Harris, Brian M. Kamau, J. Carlos Martínez Mori, Roger Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.13041 (`arXiv:2207.13041v2`); DOI: https://doi.org/10.54550/ECA2023V3S2R11; Enumerative Combinatorics and Applications 3:2 (2023) Article #S2R11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and worked mathematical example in
Sections 1–4 of `main.tex` (`arXiv:2207.13041`) is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture hypotheses. Section 5 (*Future work*) discusses an open
maximization question for $n \ge 9$ alongside an exploratory numerical table for $1 \le n \le 8$,
and states no theorems, propositions, lemmas, or corollaries.

Preference vectors in $[n]^n$ are represented zero-indexed on `Fin n → Fin n` (spots and cars
`0, …, n - 1` corresponding to `1, …, n`), permutations in $\mathfrak{S}_n$ on
`Equiv.Perm (Fin n)` with longest word `Fin.revPerm`, classical parking functions via
`Combinatorics.IsParkingFunction` and `Combinatorics.parkingFunctions`, permutation patterns via
`PatternPerm` (`perm123`, `perm132`, `perm231`, `perm321`, `perm3412`) and
`Equiv.Perm.{ContainsPattern,AvoidsPattern}`, consecutive cycles via `Fin.cycleIcc`, and Motzkin
paths and Motzkin numbers via `MotzkinPath n`, `Combinatorics.MotzkinStep`, and `Nat.motzkin`.

## Module Map

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2207_13041/Defs.lean` | §1, §2.1 | Operational classical (`classicalStep`, `classicalStreet`, `IsClassicalParking`) and MVP (`mvpStep`, `mvpStreet`, `IsMVPParkingFunction`, `mvpParkingFunctions`) parking rules; occupancy-indicator equality `classicalOccupied_eq_mvpOccupied`; set equality `mvpParkingFunctions_eq_parkingFunctions`; Konheim–Weiss enumeration `card_mvpParkingFunctions`; rearrangement characterization `isMVPParkingFunction_iff_comp_sort_le`. |
| `Papers/arxiv_2207_13041/Outcome.lean` | §2.2 | Spot-monotonicity, displacement-interval, and prefix-closure invariants of `mvpStreet`; outcome relation `IsMVPOutcome`, well-definedness `existsUnique_isMVPOutcome`, outcome map `mvpOutcome`, and fibers `mvpFiber`; singleton identity fiber `mvpFiber_one`; inversion identity `mvpOutcome_perm`; fiber nonemptiness `one_le_card_mvpFiber`; fixed points on involutions `mvpOutcome_perm_of_involutive`. |
| `Papers/arxiv_2207_13041/AllowedSpots.lean` | §1, §3 (Part 1) | Classical vs. MVP outcomes on `(1, 1, 1, 1)`; candidate car sets `candidateCars` ($\mathcal{C}_j(\pi)$) and allowed spot sets `allowedSpots` ($\Omega_j(\pi)$); upper bound `card_mvpFiber_le_prod_card_allowedSpots`; `AchievesPreferenceIndependence`; order-isomorphism and pattern bridges; strict inequality `card_mvpFiber_lt_of_contains_perm321_or_perm3412` when $\pi$ contains $321$ or $3412$ and exact size `card_mvpFiber_example361Perm` ($13 < 32$); trivial-preference persistence `mvpStreet_final_eq_of_mem_allowedPrefs_of_pref_eq`. |
| `Papers/arxiv_2207_13041/PreferenceIndependence.lean` | §3 (Part 2) | Sufficiency of avoiding $321$ and $3412$ (`isMVPOutcome_of_avoids_perm321_and_perm3412`, `card_mvpFiber_eq_prod_of_avoids_perm321_and_perm3412`); exact characterization `card_mvpFiber_eq_prod_iff_avoids_perm321_and_perm3412`; worked evaluation on $(5, 1, 2, 3, 6, 9, 4, 7, 8)$ (`card_mvpFiber_example32Perm`). |
| `Papers/arxiv_2207_13041/KCycles.lean` | §3.1 | Consecutive increasing $k$-cycles (`increasingKCycle`, `IsIncreasingKCycle`) with fiber cardinality $k$ (`card_mvpFiber_of_isIncreasingKCycle`), consecutive decreasing $k$-cycles (`decreasingKCycle`, `IsDecreasingKCycle`) with fiber cardinality $2^{k - 1}$ (`card_mvpFiber_of_isDecreasingKCycle`), and worked examples. |
| `Papers/arxiv_2207_13041/MotzkinForward.lean` | §4 (Part 1) | Preference-multiplicity lattice path map `prefLatticePath` ($\Phi$); multiplicity bound `prefCount_le_two_of_mem_mvpFiber_revPerm`; prefix upward-step dominance `card_down_le_card_up_Iic`, initial step `prefLatticePath_zero_eq_level_or_up`, and suffix downward-step dominance `card_up_le_card_down_Ici`; forward map `prefMotzkinPath` into `MotzkinPath n`. |
| `Papers/arxiv_2207_13041/MotzkinBracketing.lean` | §4 (Part 2) | Iterative rightmost-upward-diagonal bracketing (`bracketStepList`, `bracketPairs`, `IsBracketPair`); bijection between upward and downward diagonals (`bracketEquiv`); laminar trichotomy and enclosure disjointness/nesting (`isBracketPair_trichotomy`, `enclosure_ssubset_or_disjoint`); maximal-enclosure partition (`maximal_enclosure_partition`); laminar level (`laminarLevel`, `IsNestedEnclosureChain`). |
| `Papers/arxiv_2207_13041/MotzkinBijection.lean` | §4 (Part 3) | Inverse construction `motzkinToPref` ($\Phi^{-1}$); laminar enclosure parking dynamics `enclosure_cars_and_mvpStreet`; fiber membership `motzkinToPref_mem_mvpFiber_revPerm`; bijection `mvpFiberRevPermEquivMotzkinPath`; Motzkin fiber enumeration `card_mvpFiber_revPerm_eq_card_motzkinPath` and `card_mvpFiber_revPerm`; length-`9` worked examples. |
| `Papers/arxiv_2207_13041/IncreasingTail.lean` | §4.1 | Increasing-tail permutation extension `extendIncreasingTail` and preference extension `extendPrefIncreasingTail`; operational coupling `mvpStreet_extendPrefIncreasingTail_final`; fiber bijection `mvpFiberExtendIncreasingTailEquiv` and size invariance `card_mvpFiber_extendIncreasingTail`; Motzkin fiber enumeration `card_mvpFiber_extendIncreasingTail_revPerm` for $w_0 (n + 1) \cdots m$. |
| `Papers/arxiv_2207_13041.lean` | Umbrella | Public umbrella re-exporting all modules above. |
