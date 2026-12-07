# T-Tetrominos in Arithmetic Progression

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emily Feller and Robert Hochberg, *T-Tetrominos in Arithmetic Progression* (`arXiv:2207.00533v2`).

## Source & Attribution

- **Title**: *T-Tetrominos in Arithmetic Progression*
- **Author(s)**: Emily Feller, Robert Hochberg
- **Copyright**: Copyright © 2022 Emily Feller, Robert Hochberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.00533 (`arXiv:2207.00533v2`); DOI: https://doi.org/10.1016/j.disc.2024.113922; *Discrete Mathematics* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every numbered theorem, lemma, corollary, and proof in Sections 1–5 of `arXiv:2207.00533v2` (`FinalVersion2.tex`), including:
  - **Walkup's theorem & Korn–Pak chain graphs** (`PaperLib.Combinatorics.BoardTiling.{Tetromino,TetrominoWalkup,TetrominoChainGraph}`): exact T-tetromino tilings of `rectBoard W H`, Walkup's diagonal classification and `4 ∣ W ∧ 4 ∣ H` characterization, the Walkup tile–edge bijection, the `dx/dy` modulo-4 lemma, shaded-arrow AP equivalence (`l ≥ 3`), and both directions of the HV Lemma.
  - **Section 2 (`BasicResults.lean`)**: Theorem 1 (the `7`-square boundary `2`-AP theorem, plus the `6`-square sharpness witness from Figure 2), Theorem 2 (the `W(6, l)` boundary Ramsey theorem), Theorem 3 (van der Waerden's theorem), and Corollary 4 (the rectangle Ramsey corollary).
  - **Section 3 (`WidthFour.lean`)**: Lemma 5 (the mod-`4` lemma), the 3-state vertical-cut automaton and unit decomposition of `4 × 4k` tilings, Lemma 6 (the `d1` lemma), Lemma 7 (the `AB` lemma), Lemma 8 (`T_4(l) = 4 W(2, l)` for all `l ≥ 3`), and `L(4, 4) = 1`.
  - **Section 4 (`FiniteTilings12.lean`, `FiniteTilings16A.lean`, `FiniteTilings16B.lean`, `MainResults.lean`)**: Lemma 9 (the shaded-arrow bijection), Lemma 10 (the `dx/dy` lemma), Lemma 11 (the HV lemma), the general upper bound `T_w(l) ≤ 4 W(2, l)` (and improved boundary bound), stacked `A`/`B`-unit lower bounds, `43` chain-graph-certified finite tilings (`12 × 4b` for `1 ≤ b ≤ 8`, `16 × 4b` for `1 ≤ b ≤ 34`, and `20 × 20`), and Theorem 12 (`T_4(l) = T_8(l) = T_{12}(l) = T_{16}(l) = 4 W(2, l)` for all `l ≥ 3`).
  - **Section 5 (`BasicResults.lean`, `MainResults.lean`)**: symmetry `L(h, w) = L(w, h)` and `L_{vdW}(h, w) = L_{vdW}(w, h)`, grid-size monotonicity of `L_{vdW}`, monotonicity of `L(h, w)` in `w` for `h ∈ {4, 8, 12, 16}`, exact evaluation `L_{vdW}(3, 5) = 3` (and `3 ≤ L_{vdW}(3, w)` for `w ≥ 5`), exact evaluations `L(12, 20) = 2`, `L(20, 20) = 2`, `L(16, 136) = 3`, the lower bound `40 < W(2, 5)`, and the full exact table of `L(4h, 4w)` for `1 ≤ h ≤ 4`, `1 ≤ w ≤ 40`.
- **Computational tables, remarks, and further investigations**: In Section 4 and Section 5, Figure 10 reports additional numerical table entries computed via multi-day PySAT runs (including `T_{20}(3) = 24`, `T_{20}(4) = 140`, other `L(4h, 4w)` entries with `h ≥ 5` besides `L(20, 20) = 2`, and `L_{vdW}(h, w)` values beyond `L_{vdW}(3, 5) = 3`, such as the five `L_{vdW} = 4` pairs listed in Section 5.1), and Section 5.2 (*Further Investigations*) lists two conjectures and a suggested research direction on diagonal bounds `L(h, h)`. Those external SAT-computed table entries and open problems are outside the proved Lean theorems.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2207_00533` (`Papers/arxiv_2207_00533.lean`) | Top-level umbrella importing all paper modules |
| `Papers.arxiv_2207_00533.Defs` | Tile APs, `(h, w) → l`, `T_w(l)`, `L(h, w)`, boundary tilings, `L_{vdW}(h, w)`, non-vacuity witnesses |
| `Papers.arxiv_2207_00533.BasicResults` | Section 2 boundary and rectangle Ramsey theorems (Theorems 1–3, Corollary 4); `L_{vdW}(3, 5) = 3` |
| `Papers.arxiv_2207_00533.WidthFour` | Section 3 mod-`4` lemma (Lemma 5), width-`4` automaton, `d1` lemma (Lemma 6), `AB` lemma (Lemma 7), `T_4(l) = 4 W(2, l)` (Lemma 8), `L(4, 4) = 1` |
| `Papers.arxiv_2207_00533.FiniteTilings12` | Verified `3`-AP-free tilings of `12 × 4b` (`1 ≤ b ≤ 8`) and `20 × 20` |
| `Papers.arxiv_2207_00533.FiniteTilings16A` | Verified `3`-AP-free tilings of `16 × 4b` (`1 ≤ b ≤ 8`) and `4`-AP-free tilings of `16 × 4b` (`9 ≤ b ≤ 20`) |
| `Papers.arxiv_2207_00533.FiniteTilings16B` | Verified `4`-AP-free tilings of `16 × 4b` (`21 ≤ b ≤ 34`), including `16 × 136` |
| `Papers.arxiv_2207_00533.MainResults` | Section 4 chain-graph lemmas (Lemmas 9–11), `T_w(l) ≤ 4 W(2, l)`, stacked `A`/`B` bounds, Theorem 12, Section 5 monotonicity and exact values |

Supporting reusable library modules in `PaperLib/`:

- `PaperLib.Combinatorics.BoardTiling.Tetromino`: T-tetromino placements, exact tilings, and Walkup's 16 residue classes.
- `PaperLib.Combinatorics.BoardTiling.TetrominoWalkup`: Walkup's diagonal classification and rectangle tileability theorem.
- `PaperLib.Combinatorics.BoardTiling.TetrominoChainGraph`: Korn–Pak chain graphs, shaded-arrow AP equivalence, forward/backward HV theorem, and decidable block-grid validators.
- `PaperLib.Combinatorics.Ramsey.VanDerWaerden` & `PaperLib.Combinatorics.Ramsey.CyclicProgression`: van der Waerden numbers, `W(2, 3) = 9`, and `W(2, 4) = 35`.

## Formalization Notes

Source: Emily Feller and Robert Hochberg, *T-Tetrominos in Arithmetic Progression*, `arXiv:2207.00533v2` (`FinalVersion2.tex`, https://arxiv.org/abs/2207.00533).

All 12 numbered statements in Sections 2–4 (Theorems 1–3, Corollary 4, Lemmas 5–11, and Theorem 12) together with the proved Section 5 evaluations and monotonicity results are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s. Both directions of Lemma 11 (the HV Lemma, cited from Korn–Pak in the paper) are proved in full, and all `43` finite lower-bound tilings used in Theorem 12 and Section 5 are kernel-verified in Lean via `decide`.
