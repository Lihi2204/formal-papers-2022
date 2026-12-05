module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Feller, Robert Hochberg,
   "T-Tetrominos in Arithmetic Progression", arXiv:2207.00533 (v1),
   https://arxiv.org/abs/2207.00533, DOI:
   https://doi.org/10.1016/j.disc.2024.113922. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00533.Defs
public import PaperLib.Combinatorics.BoardTiling.TetrominoChainGraph

/-!
# Verified Finite Tilings for Width 16 (Lengths 4 to 80)

Explicit chain-graph-certified T-tetromino tilings of `16 × 4b` (`1 ≤ b ≤ 8`) avoiding
`3`-term tile APs and `16 × 4b` (`9 ≤ b ≤ 20`) avoiding `4`-term tile APs.

## Main declarations

- `Papers.arxiv_2207_00533.not_tetrominoArrows_sixteen_three_of_lt`: `(16, T) ¬→ 3` for
  positive multiples `T < 36` of `4`.
- `Papers.arxiv_2207_00533.not_tetrominoArrows_sixteen_four_of_le_eighty`: `(16, T) ¬→ 4` for
  positive multiples `T ≤ 80` of `4`.

## Source correspondence

Formalizes the width-16 lower-bound witnesses up to length `80` in Section 4 (`\ref{thm-4812}`)
of `TileRamseyNumbers.tex` (`arXiv:2207.00533v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00533

open Combinatorics.Grid


private def decodeBlockDir (code : ℕ) : BlockDir :=
  match code with
  | 0 => .e
  | 1 => .w
  | 2 => .s
  | _ => .n

private def gridOfCols (m n : ℕ) (col : ℕ → ℕ) : Fin m → Fin n → BlockDir :=
  fun i j ↦ decodeBlockDir ((col i.1 / 4 ^ j.1) % 4)

private lemma not_tetrominoArrows_of_grid {m n l : ℕ} (hl : 3 ≤ l)
    {g : Fin m → Fin n → BlockDir} (hg : checkBlockDirGrid m n g = true)
    (hap : hasNoShadedArrowAP m n l g = true) :
    ¬ TetrominoArrows (2 * n) (2 * m) l := by
  intro harr
  rcases hasTileArithProg_iff.mp
      (tetrominoArrows_iff.mp harr (finpartitionOfBlockDirGrid m n g hg)
        (checkBlockDirGrid_eq_true_implies hg)) with ⟨t₀, v, hv⟩
  exact not_exists_tileAP_of_hasNoShadedArrowAP hl hg hap t₀ v hv.ne_zero
    (fun k hk ↦ hv.mem_parts hk)

private def grid_16x4 : Fin 2 → Fin 8 → BlockDir :=
  gridOfCols 2 8 fun i ↦
    (if i < 1 then 64554 else 27389)

/-- Explicit `16 × 4` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_4_three : ¬ TetrominoArrows 16 4 3 :=
  not_tetrominoArrows_of_grid (m := 2) (n := 8) (l := 3) (by omega)
    (g := grid_16x4) (by decide) (by decide)

private def grid_16x8 : Fin 4 → Fin 8 → BlockDir :=
  gridOfCols 4 8 fun i ↦
    (if i < 2 then (if i < 1 then 64556 else 18966) else (if i < 3 then 31772 else 27350))

/-- Explicit `16 × 8` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_8_three : ¬ TetrominoArrows 16 8 3 :=
  not_tetrominoArrows_of_grid (m := 4) (n := 8) (l := 3) (by omega)
    (g := grid_16x8) (by decide) (by decide)

private def grid_16x12 : Fin 6 → Fin 8 → BlockDir :=
  gridOfCols 6 8 fun i ↦
    (if i < 3 then (if i < 1 then 49836 else (if i < 2 then 24726 else 9050)) else (if i < 4
      then 57149 else (if i < 5 then 52250 else 26365)))

/-- Explicit `16 × 12` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_12_three : ¬ TetrominoArrows 16 12 3 :=
  not_tetrominoArrows_of_grid (m := 6) (n := 8) (l := 3) (by omega)
    (g := grid_16x12) (by decide) (by decide)

private def grid_16x16 : Fin 8 → Fin 8 → BlockDir :=
  gridOfCols 8 8 fun i ↦
    (if i < 4 then (if i < 2 then (if i < 1 then 10946 else 61805) else (if i < 3 then 10700
      else 64870)) else (if i < 6 then (if i < 5 then 64554 else 27185) else (if i < 7 then
      11289 else 55037)))

/-- Explicit `16 × 16` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_16_three : ¬ TetrominoArrows 16 16 3 :=
  not_tetrominoArrows_of_grid (m := 8) (n := 8) (l := 3) (by omega)
    (g := grid_16x16) (by decide) (by decide)

private def grid_16x20 : Fin 10 → Fin 8 → BlockDir :=
  gridOfCols 10 8 fun i ↦
    (if i < 5 then (if i < 2 then (if i < 1 then 11306 else 55025) else (if i < 3 then 11305
      else (if i < 4 then 54525 else 63436))) else (if i < 7 then (if i < 6 then 28838 else
      22570) else (if i < 8 then 27377 else (if i < 9 then 11305 else 55037))))

/-- Explicit `16 × 20` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_20_three : ¬ TetrominoArrows 16 20 3 :=
  not_tetrominoArrows_of_grid (m := 10) (n := 8) (l := 3) (by omega)
    (g := grid_16x20) (by decide) (by decide)

private def grid_16x24 : Fin 12 → Fin 8 → BlockDir :=
  gridOfCols 12 8 fun i ↦
    (if i < 6 then (if i < 3 then (if i < 1 then 64554 else (if i < 2 then 18685 else 29948))
      else (if i < 4 then 27248 else (if i < 5 then 10840 else 64874))) else (if i < 9 then (if
      i < 7 then 64554 else (if i < 8 then 28925 else 22780)) else (if i < 10 then 27248 else
      (if i < 11 then 10840 else 64874))))

/-- Explicit `16 × 24` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_24_three : ¬ TetrominoArrows 16 24 3 :=
  not_tetrominoArrows_of_grid (m := 12) (n := 8) (l := 3) (by omega)
    (g := grid_16x24) (by decide) (by decide)

private def grid_16x28 : Fin 14 → Fin 8 → BlockDir :=
  gridOfCols 14 8 fun i ↦
    (if i < 7 then (if i < 3 then (if i < 1 then 8908 else (if i < 2 then 56678 else 64554))
      else (if i < 5 then (if i < 4 then 28681 else 22581) else (if i < 6 then 27389 else
      11004))) else (if i < 10 then (if i < 8 then 2416 else (if i < 9 then 13656 else 64874))
      else (if i < 12 then (if i < 11 then 64554 else 28681) else (if i < 13 then 22581 else
      27389))))

/-- Explicit `16 × 28` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_28_three : ¬ TetrominoArrows 16 28 3 :=
  not_tetrominoArrows_of_grid (m := 14) (n := 8) (l := 3) (by omega)
    (g := grid_16x28) (by decide) (by decide)

private def grid_16x32 : Fin 16 → Fin 8 → BlockDir :=
  gridOfCols 16 8 fun i ↦
    (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 11004 else 2416) else (if i < 3
      then 13656 else 64874)) else (if i < 6 then (if i < 5 then 64554 else 28681) else (if i <
      7 then 22581 else 27389))) else (if i < 12 then (if i < 10 then (if i < 9 then 11004 else
      2416) else (if i < 11 then 13656 else 64874)) else (if i < 14 then (if i < 13 then 64554
      else 28681) else (if i < 15 then 22581 else 27389))))

/-- Explicit `16 × 32` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_32_three : ¬ TetrominoArrows 16 32 3 :=
  not_tetrominoArrows_of_grid (m := 16) (n := 8) (l := 3) (by omega)
    (g := grid_16x32) (by decide) (by decide)

private def grid_16x36 : Fin 18 → Fin 8 → BlockDir :=
  gridOfCols 18 8 fun i ↦
    (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 49706 else 19965) else (if i < 3
      then 16940 else 28118)) else (if i < 6 then (if i < 5 then 10946 else 64877) else (if i <
      7 then 64556 else (if i < 8 then 19156 else 32756)))) else (if i < 13 then (if i < 11 then
      (if i < 10 then 28842 else 22780) else (if i < 12 then 26730 else 9258)) else (if i < 15
      then (if i < 14 then 5681 else 4761) else (if i < 16 then 57329 else (if i < 17 then 64553
      else 27389)))))

/-- Explicit `16 × 36` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_36_four : ¬ TetrominoArrows 16 36 4 :=
  not_tetrominoArrows_of_grid (m := 18) (n := 8) (l := 4) (by omega)
    (g := grid_16x36) (by decide) (by decide)

private def grid_16x40 : Fin 20 → Fin 8 → BlockDir :=
  gridOfCols 20 8 fun i ↦
    (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 49706 else 19965) else (if i <
      3 then 16940 else (if i < 4 then 28118 else 10946))) else (if i < 7 then (if i < 6 then
      64877 else 64556) else (if i < 8 then 19156 else (if i < 9 then 32756 else 28842)))) else
      (if i < 15 then (if i < 12 then (if i < 11 then 22780 else 26730) else (if i < 13 then
      9258 else (if i < 14 then 5681 else 4761))) else (if i < 17 then (if i < 16 then 57329
      else 49833) else (if i < 18 then 28477 else (if i < 19 then 10908 else 65494)))))

/-- Explicit `16 × 40` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_40_four : ¬ TetrominoArrows 16 40 4 :=
  not_tetrominoArrows_of_grid (m := 20) (n := 8) (l := 4) (by omega)
    (g := grid_16x40) (by decide) (by decide)

private def grid_16x44 : Fin 22 → Fin 8 → BlockDir :=
  gridOfCols 22 8 fun i ↦
    (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 49706 else 19965) else (if i <
      3 then 16940 else (if i < 4 then 28118 else 10946))) else (if i < 8 then (if i < 6 then
      64877 else (if i < 7 then 64556 else 19156)) else (if i < 9 then 32756 else (if i < 10
      then 28842 else 22780)))) else (if i < 16 then (if i < 13 then (if i < 12 then 26730 else
      9258) else (if i < 14 then 5681 else (if i < 15 then 4761 else 57329))) else (if i < 19
      then (if i < 17 then 12225 else (if i < 18 then 55053 else 50572)) else (if i < 20 then
      25766 else (if i < 21 then 9468 else 54890)))))

/-- Explicit `16 × 44` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_44_four : ¬ TetrominoArrows 16 44 4 :=
  not_tetrominoArrows_of_grid (m := 22) (n := 8) (l := 4) (by omega)
    (g := grid_16x44) (by decide) (by decide)

private def grid_16x48 : Fin 24 → Fin 8 → BlockDir :=
  gridOfCols 24 8 fun i ↦
    (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 49706 else (if i < 2 then 19965
      else 16940)) else (if i < 4 then 28118 else (if i < 5 then 10946 else 64877))) else (if i
      < 9 then (if i < 7 then 64556 else (if i < 8 then 19156 else 32756)) else (if i < 10 then
      28842 else (if i < 11 then 22780 else 26730)))) else (if i < 18 then (if i < 15 then (if i
      < 13 then 9258 else (if i < 14 then 5681 else 4761)) else (if i < 16 then 57329 else (if i
      < 17 then 12225 else 55053))) else (if i < 21 then (if i < 19 then 50572 else (if i < 20
      then 25766 else 9258)) else (if i < 22 then 55037 else (if i < 23 then 49836 else
      28630)))))

/-- Explicit `16 × 48` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_48_four : ¬ TetrominoArrows 16 48 4 :=
  not_tetrominoArrows_of_grid (m := 24) (n := 8) (l := 4) (by omega)
    (g := grid_16x48) (by decide) (by decide)

private def grid_16x52 : Fin 26 → Fin 8 → BlockDir :=
  gridOfCols 26 8 fun i ↦
    (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 49706 else (if i < 2 then 19965
      else 16940)) else (if i < 4 then 28118 else (if i < 5 then 10946 else 64877))) else (if i
      < 9 then (if i < 7 then 64556 else (if i < 8 then 19156 else 32756)) else (if i < 11 then
      (if i < 10 then 28842 else 22780) else (if i < 12 then 26730 else 9258)))) else (if i < 19
      then (if i < 16 then (if i < 14 then 5681 else (if i < 15 then 4761 else 57329)) else (if
      i < 17 then 12225 else (if i < 18 then 55053 else 50572))) else (if i < 22 then (if i < 20
      then 25766 else (if i < 21 then 9258 else 55037)) else (if i < 24 then (if i < 23 then
      49836 else 16532) else (if i < 25 then 17236 else 28630)))))

/-- Explicit `16 × 52` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_52_four : ¬ TetrominoArrows 16 52 4 :=
  not_tetrominoArrows_of_grid (m := 26) (n := 8) (l := 4) (by omega)
    (g := grid_16x52) (by decide) (by decide)

private def grid_16x56 : Fin 28 → Fin 8 → BlockDir :=
  gridOfCols 28 8 fun i ↦
    (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 49706 else (if i < 2 then 19965
      else 16940)) else (if i < 5 then (if i < 4 then 28118 else 10946) else (if i < 6 then
      64877 else 64556))) else (if i < 10 then (if i < 8 then 19156 else (if i < 9 then 32756
      else 28842)) else (if i < 12 then (if i < 11 then 22780 else 26730) else (if i < 13 then
      9258 else 5681)))) else (if i < 21 then (if i < 17 then (if i < 15 then 4761 else (if i <
      16 then 57329 else 12225)) else (if i < 19 then (if i < 18 then 55053 else 50572) else (if
      i < 20 then 25766 else 9258))) else (if i < 24 then (if i < 22 then 55037 else (if i < 23
      then 49836 else 16532)) else (if i < 26 then (if i < 25 then 17236 else 28630) else (if i
      < 27 then 10946 else 64877)))))

/-- Explicit `16 × 56` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_56_four : ¬ TetrominoArrows 16 56 4 :=
  not_tetrominoArrows_of_grid (m := 28) (n := 8) (l := 4) (by omega)
    (g := grid_16x56) (by decide) (by decide)

private def grid_16x60 : Fin 30 → Fin 8 → BlockDir :=
  gridOfCols 30 8 fun i ↦
    (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 49706 else (if i < 2 then 19965
      else 16940)) else (if i < 5 then (if i < 4 then 28118 else 10946) else (if i < 6 then
      64877 else 64556))) else (if i < 11 then (if i < 9 then (if i < 8 then 19156 else 32756)
      else (if i < 10 then 28842 else 22780)) else (if i < 13 then (if i < 12 then 26730 else
      9258) else (if i < 14 then 5681 else 4761)))) else (if i < 22 then (if i < 18 then (if i <
      16 then 57329 else (if i < 17 then 12225 else 55053)) else (if i < 20 then (if i < 19 then
      50572 else 25766) else (if i < 21 then 9258 else 55037))) else (if i < 26 then (if i < 24
      then (if i < 23 then 49836 else 16532) else (if i < 25 then 16468 else 24662)) else (if i
      < 28 then (if i < 27 then 11098 else 65341) else (if i < 29 then 49820 else 28630)))))

/-- Explicit `16 × 60` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_60_four : ¬ TetrominoArrows 16 60 4 :=
  not_tetrominoArrows_of_grid (m := 30) (n := 8) (l := 4) (by omega)
    (g := grid_16x60) (by decide) (by decide)

private def grid_16x64 : Fin 32 → Fin 8 → BlockDir :=
  gridOfCols 32 8 fun i ↦
    (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 49706 else
      19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then 10946
      else 64877) else (if i < 7 then 64556 else 19156))) else (if i < 12 then (if i < 10 then
      (if i < 9 then 32756 else 28842) else (if i < 11 then 22780 else 26730)) else (if i < 14
      then (if i < 13 then 9258 else 5681) else (if i < 15 then 4761 else 57329)))) else (if i <
      24 then (if i < 20 then (if i < 18 then (if i < 17 then 12225 else 55053) else (if i < 19
      then 50572 else 25766)) else (if i < 22 then (if i < 21 then 9258 else 55037) else (if i <
      23 then 49836 else 16532))) else (if i < 28 then (if i < 26 then (if i < 25 then 16468
      else 24662) else (if i < 27 then 11098 else 65341)) else (if i < 30 then (if i < 29 then
      49820 else 28628) else (if i < 31 then 10916 else 65494)))))

/-- Explicit `16 × 64` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_64_four : ¬ TetrominoArrows 16 64 4 :=
  not_tetrominoArrows_of_grid (m := 32) (n := 8) (l := 4) (by omega)
    (g := grid_16x64) (by decide) (by decide)

private def grid_16x68 : Fin 34 → Fin 8 → BlockDir :=
  gridOfCols 34 8 fun i ↦
    (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 49706 else
      19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then 10946
      else 64877) else (if i < 7 then 64556 else 19156))) else (if i < 12 then (if i < 10 then
      (if i < 9 then 32756 else 28842) else (if i < 11 then 22780 else 26730)) else (if i < 14
      then (if i < 13 then 9258 else 5681) else (if i < 15 then 4761 else (if i < 16 then 57329
      else 12225))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then 55053
      else 50572) else (if i < 20 then 25766 else 9258)) else (if i < 23 then (if i < 22 then
      55037 else 49836) else (if i < 24 then 16532 else 17236))) else (if i < 29 then (if i < 27
      then (if i < 26 then 28630 else 11458) else (if i < 28 then 54381 else 63484)) else (if i
      < 31 then (if i < 30 then 27304 else 10916) else (if i < 32 then 65492 else (if i < 33
      then 49860 else 28006))))))

/-- Explicit `16 × 68` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_68_four : ¬ TetrominoArrows 16 68 4 :=
  not_tetrominoArrows_of_grid (m := 34) (n := 8) (l := 4) (by omega)
    (g := grid_16x68) (by decide) (by decide)

private def grid_16x72 : Fin 36 → Fin 8 → BlockDir :=
  gridOfCols 36 8 fun i ↦
    (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 49706 else
      19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then 10946
      else 64877) else (if i < 7 then 64556 else (if i < 8 then 19156 else 32756)))) else (if i
      < 13 then (if i < 11 then (if i < 10 then 28842 else 22780) else (if i < 12 then 26730
      else 9258)) else (if i < 15 then (if i < 14 then 5681 else 4761) else (if i < 16 then
      57329 else (if i < 17 then 12225 else 55053))))) else (if i < 27 then (if i < 22 then (if
      i < 20 then (if i < 19 then 50572 else 25766) else (if i < 21 then 9258 else 55037)) else
      (if i < 24 then (if i < 23 then 49836 else 16532) else (if i < 25 then 16468 else (if i <
      26 then 24662 else 11098)))) else (if i < 31 then (if i < 29 then (if i < 28 then 65341
      else 49820) else (if i < 30 then 25558 else 49602)) else (if i < 33 then (if i < 32 then
      27981 else 64636) else (if i < 34 then 26730 else (if i < 35 then 9260 else 54998))))))

/-- Explicit `16 × 72` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_72_four : ¬ TetrominoArrows 16 72 4 :=
  not_tetrominoArrows_of_grid (m := 36) (n := 8) (l := 4) (by omega)
    (g := grid_16x72) (by decide) (by decide)

private def grid_16x76 : Fin 38 → Fin 8 → BlockDir :=
  gridOfCols 38 8 fun i ↦
    (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 49706 else
      19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then 10946
      else 64877) else (if i < 7 then 64556 else (if i < 8 then 19156 else 32756)))) else (if i
      < 14 then (if i < 11 then (if i < 10 then 28842 else 22780) else (if i < 12 then 26730
      else (if i < 13 then 9258 else 5681))) else (if i < 16 then (if i < 15 then 4761 else
      57329) else (if i < 17 then 12225 else (if i < 18 then 55053 else 50572))))) else (if i <
      28 then (if i < 23 then (if i < 21 then (if i < 20 then 25766 else 9258) else (if i < 22
      then 55037 else 49836)) else (if i < 25 then (if i < 24 then 16532 else 16468) else (if i
      < 26 then 24662 else (if i < 27 then 11098 else 65341)))) else (if i < 33 then (if i < 30
      then (if i < 29 then 49820 else 28628) else (if i < 31 then 64548 else (if i < 32 then
      26838 else 63484))) else (if i < 35 then (if i < 34 then 27402 else 9602) else (if i < 36
      then 5249 else (if i < 37 then 5953 else 54957))))))

/-- Explicit `16 × 76` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_76_four : ¬ TetrominoArrows 16 76 4 :=
  not_tetrominoArrows_of_grid (m := 38) (n := 8) (l := 4) (by omega)
    (g := grid_16x76) (by decide) (by decide)

private def grid_16x80 : Fin 40 → Fin 8 → BlockDir :=
  gridOfCols 40 8 fun i ↦
    (if i < 20 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 49706 else
      19965) else (if i < 3 then 16940 else (if i < 4 then 28118 else 10946))) else (if i < 7
      then (if i < 6 then 64877 else 64556) else (if i < 8 then 19156 else (if i < 9 then 32756
      else 28842)))) else (if i < 15 then (if i < 12 then (if i < 11 then 22780 else 26730) else
      (if i < 13 then 9258 else (if i < 14 then 5681 else 4761))) else (if i < 17 then (if i <
      16 then 57329 else 12225) else (if i < 18 then 55053 else (if i < 19 then 50572 else
      25766))))) else (if i < 30 then (if i < 25 then (if i < 22 then (if i < 21 then 9258 else
      55037) else (if i < 23 then 49836 else (if i < 24 then 16532 else 16468))) else (if i < 27
      then (if i < 26 then 24662 else 11098) else (if i < 28 then 65341 else (if i < 29 then
      49820 else 28628)))) else (if i < 35 then (if i < 32 then (if i < 31 then 64548 else
      26838) else (if i < 33 then 63484 else (if i < 34 then 27402 else 9602))) else (if i < 37
      then (if i < 36 then 5249 else 5185) else (if i < 38 then 5729 else (if i < 39 then 7209
      else 55037))))))

/-- Explicit `16 × 80` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_80_four : ¬ TetrominoArrows 16 80 4 :=
  not_tetrominoArrows_of_grid (m := 40) (n := 8) (l := 4) (by omega)
    (g := grid_16x80) (by decide) (by decide)


/-- For every positive multiple `T < 36` of `4`, `(16, T) ¬→ 3`. -/
theorem not_tetrominoArrows_sixteen_three_of_lt {T : ℕ} (hT : 0 < T) (h4 : 4 ∣ T)
    (hlt : T < 36) : ¬ TetrominoArrows 16 T 3 := by
  rcases h4 with ⟨b, rfl⟩
  have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_tetrominoArrows_sixteen_4_three
  · exact not_tetrominoArrows_sixteen_8_three
  · exact not_tetrominoArrows_sixteen_12_three
  · exact not_tetrominoArrows_sixteen_16_three
  · exact not_tetrominoArrows_sixteen_20_three
  · exact not_tetrominoArrows_sixteen_24_three
  · exact not_tetrominoArrows_sixteen_28_three
  · exact not_tetrominoArrows_sixteen_32_three

/-- For every positive multiple `T ≤ 80` of `4`, `(16, T) ¬→ 4`. -/
theorem not_tetrominoArrows_sixteen_four_of_le_eighty {T : ℕ} (hT : 0 < T) (h4 : 4 ∣ T)
    (hle : T ≤ 80) : ¬ TetrominoArrows 16 T 4 := by
  by_cases hlt : T < 36
  · intro harr
    exact not_tetrominoArrows_sixteen_three_of_lt hT h4 hlt (harr.mono_length (by omega))
  · rcases h4 with ⟨b, rfl⟩
    have hb : b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨
        b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 ∨ b = 19 ∨ b = 20 := by omega
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_tetrominoArrows_sixteen_36_four
    · exact not_tetrominoArrows_sixteen_40_four
    · exact not_tetrominoArrows_sixteen_44_four
    · exact not_tetrominoArrows_sixteen_48_four
    · exact not_tetrominoArrows_sixteen_52_four
    · exact not_tetrominoArrows_sixteen_56_four
    · exact not_tetrominoArrows_sixteen_60_four
    · exact not_tetrominoArrows_sixteen_64_four
    · exact not_tetrominoArrows_sixteen_68_four
    · exact not_tetrominoArrows_sixteen_72_four
    · exact not_tetrominoArrows_sixteen_76_four
    · exact not_tetrominoArrows_sixteen_80_four

end Papers.arxiv_2207_00533
