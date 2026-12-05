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
# Verified Finite Tilings for Width 12 and the 20x20 Square

Explicit chain-graph-certified T-tetromino tilings of `12 × 4b` (`1 ≤ b ≤ 8`) and `20 × 20`
rectangles avoiding `3`-term arithmetic progressions of T-tetrominos.

## Main declarations

- `Papers.arxiv_2207_00533.not_tetrominoArrows_twelve_three_of_lt`: `(12, T) ¬→ 3` for all
  positive multiples `T < 36` of `4`.
- `Papers.arxiv_2207_00533.not_tetrominoArrows_twelve_20_three`: `(12, 20) ¬→ 3`.
- `Papers.arxiv_2207_00533.not_tetrominoArrows_twenty_twenty_three`: `(20, 20) ¬→ 3`.

## Source correspondence

Formalizes the width-12 lower-bound witnesses (Section 4, `\ref{thm-4812}`, `\ref{fig-apon12x20}`)
and the `20 × 20` 3-AP-free tiling (`\ref{fig-4x4}`, `\ref{fig-rotSymmetry}`) of
`TileRamseyNumbers.tex` (`arXiv:2207.00533v1`).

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

private def grid_12x4 : Fin 2 → Fin 6 → BlockDir :=
  gridOfCols 2 6 fun i ↦
    (if i < 1 then 3114 else 1789)

/-- Explicit `12 × 4` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_4_three : ¬ TetrominoArrows 12 4 3 :=
  not_tetrominoArrows_of_grid (m := 2) (n := 6) (l := 3) (by omega)
    (g := grid_12x4) (by decide) (by decide)

private def grid_12x8 : Fin 4 → Fin 6 → BlockDir :=
  gridOfCols 4 6 fun i ↦
    (if i < 2 then (if i < 1 then 3106 else 1757) else (if i < 3 then 706 else 3437))

/-- Explicit `12 × 8` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_8_three : ¬ TetrominoArrows 12 8 3 :=
  not_tetrominoArrows_of_grid (m := 4) (n := 6) (l := 3) (by omega)
    (g := grid_12x8) (by decide) (by decide)

private def grid_12x12 : Fin 6 → Fin 6 → BlockDir :=
  gridOfCols 6 6 fun i ↦
    (if i < 3 then (if i < 1 then 4034 else (if i < 2 then 1153 else 1857)) else (if i < 4 then
      1709 else (if i < 5 then 764 else 3434)))

/-- Explicit `12 × 12` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_12_three : ¬ TetrominoArrows 12 12 3 :=
  not_tetrominoArrows_of_grid (m := 6) (n := 6) (l := 3) (by omega)
    (g := grid_12x12) (by decide) (by decide)

private def grid_12x16 : Fin 8 → Fin 6 → BlockDir :=
  gridOfCols 8 6 fun i ↦
    (if i < 4 then (if i < 2 then (if i < 1 then 684 else 4054) else (if i < 3 then 3114 else
      1545)) else (if i < 6 then (if i < 5 then 3125 else 1789) else (if i < 7 then 764 else
      3434)))

/-- Explicit `12 × 16` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_16_three : ¬ TetrominoArrows 12 16 3 :=
  not_tetrominoArrows_of_grid (m := 8) (n := 6) (l := 3) (by omega)
    (g := grid_12x16) (by decide) (by decide)

private def grid_12x20 : Fin 10 → Fin 6 → BlockDir :=
  gridOfCols 10 6 fun i ↦
    (if i < 5 then (if i < 2 then (if i < 1 then 4034 else 1665) else (if i < 3 then 577 else
      (if i < 4 then 3405 else 636))) else (if i < 7 then (if i < 6 then 3432 else 4084) else
      (if i < 8 then 1674 else (if i < 9 then 578 else 3437))))

/-- Explicit `12 × 20` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_20_three : ¬ TetrominoArrows 12 20 3 :=
  not_tetrominoArrows_of_grid (m := 10) (n := 6) (l := 3) (by omega)
    (g := grid_12x20) (by decide) (by decide)

private def grid_12x24 : Fin 12 → Fin 6 → BlockDir :=
  gridOfCols 12 6 fun i ↦
    (if i < 6 then (if i < 3 then (if i < 1 then 764 else (if i < 2 then 3440 else 600)) else
      (if i < 4 then 3402 else (if i < 5 then 3906 else 1805))) else (if i < 9 then (if i < 7
      then 1468 else (if i < 8 then 1712 else 600)) else (if i < 10 then 3402 else (if i < 11
      then 578 else 3437))))

/-- Explicit `12 × 24` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_24_three : ¬ TetrominoArrows 12 24 3 :=
  not_tetrominoArrows_of_grid (m := 12) (n := 6) (l := 3) (by omega)
    (g := grid_12x24) (by decide) (by decide)

private def grid_12x28 : Fin 14 → Fin 6 → BlockDir :=
  gridOfCols 14 6 fun i ↦
    (if i < 7 then (if i < 3 then (if i < 1 then 684 else (if i < 2 then 150 else 860)) else (if
      i < 5 then (if i < 4 then 3862 else 3098) else (if i < 6 then 1545 else 693))) else (if i
      < 10 then (if i < 8 then 1021 else (if i < 9 then 508 else 3402)) else (if i < 12 then (if
      i < 11 then 3916 else 1158) else (if i < 13 then 1858 else 1709))))

/-- Explicit `12 × 28` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_28_three : ¬ TetrominoArrows 12 28 3 :=
  not_tetrominoArrows_of_grid (m := 14) (n := 6) (l := 3) (by omega)
    (g := grid_12x28) (by decide) (by decide)

private def grid_12x32 : Fin 16 → Fin 6 → BlockDir :=
  gridOfCols 16 6 fun i ↦
    (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 764 else 3440) else (if i < 3
      then 600 else 3434)) else (if i < 6 then (if i < 5 then 3114 else 1545) else (if i < 7
      then 3125 else 1789))) else (if i < 12 then (if i < 10 then (if i < 9 then 764 else 3440)
      else (if i < 11 then 600 else 3434)) else (if i < 14 then (if i < 13 then 3114 else 1545)
      else (if i < 15 then 3125 else 1789))))

/-- Explicit `12 × 32` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twelve_32_three : ¬ TetrominoArrows 12 32 3 :=
  not_tetrominoArrows_of_grid (m := 16) (n := 6) (l := 3) (by omega)
    (g := grid_12x32) (by decide) (by decide)

private def grid_20x20 : Fin 10 → Fin 10 → BlockDir :=
  gridOfCols 10 10 fun i ↦
    (if i < 5 then (if i < 2 then (if i < 1 then 1032908 else 298308) else (if i < 3 then 475716
      else (if i < 4 then 434534 else 141730))) else (if i < 7 then (if i < 6 then 914397 else
      1032652) else (if i < 8 then 437606 else (if i < 9 then 1032908 else 437606))))

/-- Explicit `20 × 20` T-tetromino tiling avoiding `3`-term tile APs. -/
theorem not_tetrominoArrows_twenty_twenty_three : ¬ TetrominoArrows 20 20 3 :=
  not_tetrominoArrows_of_grid (m := 10) (n := 10) (l := 3) (by omega)
    (g := grid_20x20) (by decide) (by decide)


/-- For every positive multiple `T < 36` of `4`, `(12, T) ¬→ 3`. -/
theorem not_tetrominoArrows_twelve_three_of_lt {T : ℕ} (hT : 0 < T) (h4 : 4 ∣ T)
    (hlt : T < 36) : ¬ TetrominoArrows 12 T 3 := by
  rcases h4 with ⟨b, rfl⟩
  have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_tetrominoArrows_twelve_4_three
  · exact not_tetrominoArrows_twelve_8_three
  · exact not_tetrominoArrows_twelve_12_three
  · exact not_tetrominoArrows_twelve_16_three
  · exact not_tetrominoArrows_twelve_20_three
  · exact not_tetrominoArrows_twelve_24_three
  · exact not_tetrominoArrows_twelve_28_three
  · exact not_tetrominoArrows_twelve_32_three

end Papers.arxiv_2207_00533
