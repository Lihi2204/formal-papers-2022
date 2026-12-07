# Balanced Generalized de Bruijn Sequences (`arXiv:2201.11863v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Matthew Baker, Bhumika Mittal, Haran Mouli, and Eric Tang,
> *On the Existence of Balanced Generalized de Bruijn Sequences*,
> `arXiv:2201.11863v1` (`template.tex`).

## Formalization Notes

### Source Notes for `arXiv:2201.11863v1`

Two minor notes recorded while formalizing `template.tex`
(`arXiv:2201.11863v1`; Baker, Mittal, Mouli, and Tang, *On the Existence of Balanced Generalized de
Bruijn Sequences*): a transposition in the Section 3 52-card deck listing and an explicit positivity
convention on `ℕ` for classical de Bruijn sequence order.

---

### Note 1: Transposed `4♦` and `4♥` in the Section 3 52-card cyclic deck

1. **Source location**: `template.tex` (`arXiv:2201.11863v1`), Section 3, lines 273–285 (crib table
   rows `01101` / `01111` and published 52-card cyclic deck).
2. **Discrepancy**:
   - The crib table (lines 273, 275) specifies `01101: Q♥, 4♦` and `01111: 4♥, J♦`.
   - The 52-bit `(52, 5, 2)` cyclic color sequence `motivationSeq` (line 260, `0` = red, `1` = black)
     places window `01101` at 0-based indices `23` (`Q♥`) and `38`, and window `01111` at 0-based
     indices `26` and `41` (`J♦`).
   - In the published 52-card cyclic list (lines 284–285), `4♦` appears at 0-based index `26`
     (after `2♣`) and `4♥` appears at 0-based index `38` (between `Q♠` and `2♠`). Thus both cards
     disagree with their crib-table rows, and both pairs `(23 = Q♥, 38 = 4♥)` and `(26 = 4♦, 41 = J♦)`
     share both their 5-bit color window and their suit, preventing single-question suit
     disambiguation ("it's not a heart, is it?").
3. **Compiling Lean verification**:
   In `Papers/arxiv_2201_11863/Motivation.lean` (`namespace Papers.arxiv_2201_11863`),
   `publishedMotivationDeck` has length `52`, zero duplicates (`publishedMotivationDeck_nodup`),
   and exact color-bit agreement with `motivationSeq` (`publishedMotivationDeck_colorBits`), yet
   fails crib-table membership and suit disambiguation:
   - `publishedMotivationDeck_not_matching_cribTable` (proving `publishedMotivationDeck[26] = 4♦`
     has window `01111` and `∉ motivationCribTable w26`, `publishedMotivationDeck[38] = 4♥` has
     window `01101` and `∉ motivationCribTable w38`, and `¬ ∀ i : Fin 52, ...`);
   - `publishedMotivationDeck_not_suit_disambiguated` (proving `23 ≠ 38` share window `01101` and
     suit `hearts`, `26 ≠ 41` share window `01111` and suit `diamonds`, and refuting global
     uniqueness from `(window, suit)`).
4. **Repaired theorem**:
   In `Papers/arxiv_2201_11863/Motivation.lean`, swapping `4♦` and `4♥` between indices `26` and
   `38` (`repairedMotivationDeck`, proved equal to the 2-entry swap by
   `repairedMotivationDeck_eq_swap`) yields:
   - `repairedMotivationDeck_mem_cribTable`: every position `i : Fin 52` lies in the crib-table
     row indexed by its 5-bit cyclic color window;
   - `repairedMotivationDeck_cribTable_disambiguate` and
     `repairedMotivationDeck_uniquely_identifies_five_cards`: the 5-bit cyclic color window and
     first spectator's suit uniquely identify the cut index `i : Fin 52` and all 5 dealt cards.

---

### Note 2: Implicit positivity convention `1 ≤ m` for classical de Bruijn balance

1. **Source location**: `template.tex` (`arXiv:2201.11863v1`),
   Section 1, line 110:
   *"In our terminology, a (classical) de Bruijn sequence of order $m$ is a generalized de Bruijn
   sequence with parameters $(2^m,m,1)$. Such a sequence is automatically balanced."*
2. **Convention clarified on `ℕ`**:
   The source text implicitly treats the order $m$ as a positive integer (consistent with the
   counting formula $2^{2^{m-1}-m}$ on line 101 and Theorem 2 on line 117, which restricts to
   positive integers). When formalized over Lean's natural numbers `ℕ` (which include `0`), the
   degenerate case `m = 0` has `2 ^ 0 = 1`, and the unique `0`-bit substring is the empty list `[]`.
   Every cyclic sequence of length `1` (e.g. `[0]` or `[1]`) contains `[]` as a cyclic subword `1`
   time and therefore satisfies `Cycle.IsClassicalDeBruijnSeq 0`, yet cannot have equal numbers of
   `0`s and `1`s since its length is odd (`1`).
3. **Boundary witness on `ℕ`**:
   In `Papers/arxiv_2201_11863/MainTheorem.lean` (`namespace Papers.arxiv_2201_11863`),
   `exists_classicalDeBruijn_zero_not_isBalancedSeq` records this boundary behavior at `m = 0` by
   proving `Cycle.IsClassicalDeBruijnSeq 0 (↑[(0 : Fin 2)]) ∧ ¬ Cycle.IsBalancedSeq (↑[(0 : Fin 2)])`.
4. **Formalized theorem**:
   In `Papers/arxiv_2201_11863/MainTheorem.lean`, `Cycle.IsClassicalDeBruijnSeq.isBalancedSeq`
   makes the implicit positivity hypothesis explicit as `(hm : 1 ≤ m)` and proves that every
   classical binary de Bruijn sequence of order `m ≥ 1` is balanced.

## Source & Attribution

- **Title**: *On the existence of balanced generalized de Bruijn sequences*
- **Author(s)**: Matthew Baker, Bhumika Mittal, Haran Mouli, Eric Tang
- **Copyright**: Copyright © 2023 Matthew Baker, Bhumika Mittal, Haran Mouli, Eric Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.11863 (`arXiv:2201.11863v1`); DOI: https://doi.org/10.1016/j.disc.2023.113487; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents & `PaperLib` Reuse | Source Scope |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2201_11863/Defs.lean) | Binary counts (`zeroCount`, `oneCount`, `bitFlip`), `IsBalancedSeq`, `IsAlmostBalancedSeq`, `IsGenDeBruijnSeq`, `IsClassicalDeBruijnSeq`, red/blue arc colorings and subgraph/circuit/cycle predicates over `PaperLib.Combinatorics.Words.CyclicDeBruijn`, plus concrete `Fin 2` witnesses. | Secs. 1–2 (lines 106–110, 158–171, 235) |
| [GraphLemmas.lean](Papers/arxiv_2201_11863/GraphLemmas.lean) | In/out-degrees, Eulerian property, red/blue degree symmetries, `deBruijnDigraph` color-balance, `Digraph.ofCyclePairs`, Eulerian circuit extraction from connected balanced subgraphs, circuit–sequence bijections, and line-graph circuit-to-cycle lifting. | Sec. 2 (Lemma 4, Lemma 5, Lemma 7, Lemma 8, Lemma 9, lines 134–196) |
| [BalancedCircuits.lean](Papers/arxiv_2201_11863/BalancedCircuits.lean) | Subdigraph difference arithmetic, 2-arc component-merging switches preserving in/out-degrees and edge colors, strong-induction realization, and existence + sharpness for balanced and almost-balanced circuits of length `0 < n ≤ 2 ^ l`. | Sec. 2 (Lemma 10, lines 198–212; almost-balanced case, lines 233–240) |
| [MainTheorem.lean](Papers/arxiv_2201_11863/MainTheorem.lean) | Order `m ≥ 1` classical balance (plus `m = 0` boundary witness), Pigeonhole bounds, length-`1` alternating construction, unconditional `w ++ w'` cyclic splicing, `exists_almostBalancedGenDeBruijnSeq_iff[_nat]`, `exists_balancedGenDeBruijnSeq_iff[_nat]`, and `(52, 5, 2)` / `(9, 3, 2)` / `(2, 4, 1)` / `(6, 2, 1)` witnesses. | Secs. 1–2 (line 110, Theorem 2, Theorem 12, lines 110–118, 223–240) |
| [Motivation.lean](Papers/arxiv_2201_11863/Motivation.lean) | Standard 52-card domain (`PlayingCard`), concrete `(52, 5, 2)` `motivationCycle`, 32-entry `motivationCribTable`, Section 3 published-deck verification, `repairedMotivationDeck` (`4♦`/`4♥` swap), and unique 5-card identification. | Sec. 3 (lines 242–290) |
| [../arxiv_2201_11863.lean](Papers/arxiv_2201_11863/) | Top-level umbrella module exporting all five submodules. | Whole paper |

## Source Notes

Two notes recorded during formalization of `arXiv:2201.11863v1` are documented in
[Formalization Notes](#formalization-notes):

1. Section 3 transposed `4♦` (index `26`) and `4♥` (index `38`) in the 52-card cyclic deck
   relative to the 32-entry crib table (verified and repaired in `Motivation.lean`).
2. Section 1, line 110 implicitly assumes `1 ≤ m` for automatic balance of classical order-`m` de
   Bruijn sequences; over `ℕ`, `Cycle.IsClassicalDeBruijnSeq.isBalancedSeq` makes `1 ≤ m` explicit
   (noting that `↑[(0 : Fin 2)]` satisfies the `m = 0` definition while having odd length).
