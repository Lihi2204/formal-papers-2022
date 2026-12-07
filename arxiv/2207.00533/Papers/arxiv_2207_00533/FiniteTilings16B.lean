module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Feller, Robert Hochberg,
   "T-Tetrominos in Arithmetic Progression", arXiv:2207.00533 (v2),
   https://arxiv.org/abs/2207.00533, DOI:
   https://doi.org/10.1016/j.disc.2024.113922. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00533.Defs
public import PaperLib.Combinatorics.BoardTiling.TetrominoChainGraph
import Mathlib.Tactic.Ring

/-!
# Verified Finite Tilings for Width 16 (Lengths 84 to 136)

Explicit chain-graph-certified T-tetromino tilings of `16 × 4b` (`21 ≤ b ≤ 34`) avoiding
`4`-term arithmetic progressions of T-tetrominos, including the `16 × 136` witness.

## Main declarations

- `Papers.arxiv_2207_00533.not_tetrominoArrows_sixteen_136_four`: `(16, 136) ¬→ 4`.
- `Papers.arxiv_2207_00533.not_tetrominoArrows_sixteen_four_of_eightyfour_to_lt`:
  `(16, T) ¬→ 4` for multiples `84 ≤ T < 140` of `4`.

## Source correspondence

Formalizes the width-16 lower-bound witnesses for lengths `84` through `136` in Section 4
(`\ref{thm-4812}`, `\ref{fig-16x136}`) of `TileRamseyNumbers.tex`
(`arXiv:2207.00533v2`).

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

private lemma decodeBlockDir_inj {a b : ℕ} (ha : a < 4) (hb : b < 4)
    (h : decodeBlockDir a = decodeBlockDir b) : a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha' with rfl | rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl | rfl <;>
    simp [decodeBlockDir] at h ⊢

private def cellCode (col : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (col i / 4 ^ j) % 4

private lemma cellCode_lt_four (col : ℕ → ℕ) (i j : ℕ) : cellCode col i j < 4 :=
  Nat.mod_lt _ (by decide)

private def gridOfCols (m n : ℕ) (col : ℕ → ℕ) : Fin m → Fin n → BlockDir :=
  fun i j ↦ decodeBlockDir (cellCode col i.1 j.1)

private def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allBelow k p

private lemma allBelow_eq_true {n : ℕ} {p : ℕ → Bool} :
    allBelow n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allBelow]
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    refine ⟨fun ⟨hk, hlt⟩ i hi ↦ ?_,
      fun h ↦ ⟨h k (Nat.lt_succ_self k), fun i hi ↦ h i (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact hlt i h
    · exact hk

private def fastNoAP4 (m n : ℕ) (col : ℕ → ℕ) : Bool :=
  allBelow m fun i ↦ allBelow n fun j ↦
    let c0 := cellCode col i j
    allBelow ((m - 1 - i) / 3 + 1) fun di ↦
      allBelow ((n - 1 - j) / 3 + 1) (fun dj ↦
        (di == 0 && dj == 0) || (di + dj) % 2 == 1 ||
        cellCode col (i + di) (j + dj) != c0 ||
        cellCode col (i + 2 * di) (j + 2 * dj) != c0 ||
        cellCode col (i + 3 * di) (j + 3 * dj) != c0) &&
      (di == 0 || allBelow (j / 3) fun r ↦
        let dj := r + 1
        (di + dj) % 2 == 1 ||
        cellCode col (i + di) (j - dj) != c0 ||
        cellCode col (i + 2 * di) (j - 2 * dj) != c0 ||
        cellCode col (i + 3 * di) (j - 3 * dj) != c0)

private lemma parity_eq_of_graySide {d : BlockDir} {u v : ℤ × ℤ}
    (h : d.graySide u = d.graySide v) : (u.1 + u.2) % 2 = (v.1 + v.2) % 2 := by
  cases d <;> simp only [BlockDir.graySide_def] at h <;> split_ifs at h <;> omega

private lemma fastNoAP4_pos_absurd {m n : ℕ} {col : ℕ → ℕ} {i j diN djN : ℕ}
    (hfast : fastNoAP4 m n col = true) (hi : i < m) (hj : j < n)
    (hdi_lt : diN < (m - 1 - i) / 3 + 1) (hdj_lt : djN < (n - 1 - j) / 3 + 1)
    (hne : ¬ (diN = 0 ∧ djN = 0)) (heven : (diN + djN) % 2 = 0)
    (hc1 : cellCode col (i + diN) (j + djN) = cellCode col i j)
    (hc2 : cellCode col (i + 2 * diN) (j + 2 * djN) = cellCode col i j)
    (hc3 : cellCode col (i + 3 * diN) (j + 3 * djN) = cellCode col i j) : False := by
  have h1 := allBelow_eq_true.mp hfast i hi
  have h2 := allBelow_eq_true.mp h1 j hj
  have h3 := allBelow_eq_true.mp h2 diN hdi_lt
  rw [Bool.and_eq_true] at h3
  have hchk := allBelow_eq_true.mp h3.1 djN hdj_lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with ((((h0 | hodd) | hne1) | hne2) | hne3)
  · exact hne h0
  · omega
  · exact hne1 hc1
  · exact hne2 hc2
  · exact hne3 hc3

private lemma fastNoAP4_neg_absurd {m n : ℕ} {col : ℕ → ℕ} {i j diN djN : ℕ}
    (hfast : fastNoAP4 m n col = true) (hi : i < m) (hj : j < n)
    (hdi_lt : diN < (m - 1 - i) / 3 + 1) (hdi_pos : diN ≠ 0)
    (hdj_pos : 1 ≤ djN) (hr_lt : djN - 1 < j / 3) (heven : (diN + djN) % 2 = 0)
    (hc1 : cellCode col (i + diN) (j - djN) = cellCode col i j)
    (hc2 : cellCode col (i + 2 * diN) (j - 2 * djN) = cellCode col i j)
    (hc3 : cellCode col (i + 3 * diN) (j - 3 * djN) = cellCode col i j) : False := by
  have h1 := allBelow_eq_true.mp hfast i hi
  have h2 := allBelow_eq_true.mp h1 j hj
  have h3 := allBelow_eq_true.mp h2 diN hdi_lt
  rw [Bool.and_eq_true] at h3
  have h4 := h3.2
  rw [Bool.or_eq_true, beq_iff_eq] at h4
  have hchk := allBelow_eq_true.mp (h4.resolve_left hdi_pos) (djN - 1) hr_lt
  have hdj_succ : djN - 1 + 1 = djN := by omega
  dsimp only at hchk
  rw [hdj_succ] at hchk
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hchk
  rcases hchk with (((hodd | hne1) | hne2) | hne3)
  · omega
  · exact hne1 hc1
  · exact hne2 hc2
  · exact hne3 hc3

private lemma exists_norm_ap4 {m n : ℕ} {col : ℕ → ℕ}
    (hAP : HasShadedArrowAP m n 4 (gridOfCols m n col)) :
    ∃ (i : Fin m) (j : Fin n) (di dj : ℤ),
      (0 < di ∨ (di = 0 ∧ 0 < dj)) ∧ (di + dj) % 2 = 0 ∧
      ∀ k : ℕ, k < 4 → ∃ (ik : Fin m) (jk : Fin n),
        (ik.1 : ℤ) = (i.1 : ℤ) + (k : ℤ) * di ∧ (jk.1 : ℤ) = (j.1 : ℤ) + (k : ℤ) * dj ∧
        cellCode col ik.1 jk.1 = cellCode col i.1 j.1 := by
  rcases hasShadedArrowAP_iff.mp hAP with ⟨u₀, dv, d₀, s₀, hdv_ne, hterms⟩
  obtain ⟨i₀, j₀, hi₀, hj₀, hg₀, hs₀⟩ := hterms 0 (by omega)
  obtain ⟨i₁, j₁, hi₁, hj₁, _, hs₁⟩ := hterms 1 (by omega)
  have hpar_dv : (dv.1 + dv.2) % 2 = 0 := by
    have hp := parity_eq_of_graySide (hs₀.trans hs₁.symm)
    omega
  by_cases hp : 0 < dv.1 ∨ (dv.1 = 0 ∧ 0 < dv.2)
  · refine ⟨i₀, j₀, dv.1, dv.2, hp, hpar_dv, fun k hlt ↦ ?_⟩
    obtain ⟨ik, jk, hik, hjk, hgk, _⟩ := hterms k hlt
    refine ⟨ik, jk, by omega, by omega, decodeBlockDir_inj (cellCode_lt_four _ _ _)
      (cellCode_lt_four _ _ _) (hgk.trans hg₀.symm)⟩
  · obtain ⟨i₃, j₃, hi₃, hj₃, hg₃, _⟩ := hterms 3 (by omega)
    have hpos' : 0 < -dv.1 ∨ (-dv.1 = 0 ∧ 0 < -dv.2) := by
      by_cases h1 : dv.1 < 0
      · exact .inl (by omega)
      · exact .inr ⟨by omega, by
          have h2 : dv.2 ≠ 0 := fun h0 ↦ hdv_ne (Prod.ext (by omega) h0)
          omega⟩
    refine ⟨i₃, j₃, -dv.1, -dv.2, hpos', by omega, fun k hlt ↦ ?_⟩
    obtain ⟨ik, jk, hik, hjk, hgk, _⟩ := hterms (3 - k) (by omega)
    have hkcast : ((3 - k : ℕ) : ℤ) = 3 - (k : ℤ) := by omega
    refine ⟨ik, jk, by rw [hik, hi₃, hkcast]; ring, by rw [hjk, hj₃, hkcast]; ring,
      decodeBlockDir_inj (cellCode_lt_four _ _ _) (cellCode_lt_four _ _ _) (hgk.trans hg₃.symm)⟩

private lemma not_hasShadedArrowAP_of_fastNoAP4 {m n : ℕ} {col : ℕ → ℕ}
    (hfast : fastNoAP4 m n col = true) :
    ¬ HasShadedArrowAP m n 4 (gridOfCols m n col) := by
  intro hAP
  obtain ⟨i, j, di, dj, hpos, hpar, hk⟩ := exists_norm_ap4 hAP
  obtain ⟨i1, j1, hi1, hj1, hc1⟩ := hk 1 (by omega)
  obtain ⟨i2, j2, hi2, hj2, hc2⟩ := hk 2 (by omega)
  obtain ⟨i3, j3, hi3, hj3, hc3⟩ := hk 3 (by omega)
  clear hAP hk
  have hdi_nn : 0 ≤ di := by rcases hpos with h | ⟨h, _⟩ <;> omega
  let diN : ℕ := di.toNat
  have hdi_eq : (diN : ℤ) = di := Int.toNat_of_nonneg hdi_nn
  have hi3_lt := i3.isLt
  have hj3_lt := j3.isLt
  have ⟨hdi_lt, hi1n, hi2n, hi3n⟩ :
      diN < (m - 1 - i.1) / 3 + 1 ∧ i1.1 = i.1 + diN ∧ i2.1 = i.1 + 2 * diN ∧
      i3.1 = i.1 + 3 * diN := by
    clear hfast hc1 hc2 hc3; omega
  by_cases hdj : 0 ≤ dj
  · let djN : ℕ := dj.toNat
    have hdj_eq : (djN : ℤ) = dj := Int.toNat_of_nonneg hdj
    have ⟨hdj_lt, hj1n, hj2n, hj3n, hne, heven⟩ :
        djN < (n - 1 - j.1) / 3 + 1 ∧ j1.1 = j.1 + djN ∧ j2.1 = j.1 + 2 * djN ∧
        j3.1 = j.1 + 3 * djN ∧ ¬ (diN = 0 ∧ djN = 0) ∧ (diN + djN) % 2 = 0 := by
      clear hfast hc1 hc2 hc3; rcases hpos with h | ⟨h, h'⟩ <;> omega
    exact fastNoAP4_pos_absurd hfast i.isLt j.isLt hdi_lt hdj_lt hne heven
      (hi1n ▸ hj1n ▸ hc1) (hi2n ▸ hj2n ▸ hc2) (hi3n ▸ hj3n ▸ hc3)
  · let djN : ℕ := (-dj).toNat
    have hdj_eq : (djN : ℤ) = -dj := Int.toNat_of_nonneg (by omega)
    have ⟨hdi_pos, hdj_pos, hr_lt, heven, hj1n, hj2n, hj3n⟩ :
        diN ≠ 0 ∧ 1 ≤ djN ∧ djN - 1 < j.1 / 3 ∧ (diN + djN) % 2 = 0 ∧
        j1.1 = j.1 - djN ∧ j2.1 = j.1 - 2 * djN ∧ j3.1 = j.1 - 3 * djN := by
      clear hfast hc1 hc2 hc3; rcases hpos with h | ⟨h, h'⟩ <;> omega
    exact fastNoAP4_neg_absurd hfast i.isLt j.isLt hdi_lt hdi_pos hdj_pos hr_lt heven
      (hi1n ▸ hj1n ▸ hc1) (hi2n ▸ hj2n ▸ hc2) (hi3n ▸ hj3n ▸ hc3)

private lemma not_tetrominoArrows_four_of_cols {m n : ℕ} {col : ℕ → ℕ}
    (hg : checkBlockDirGrid m n (gridOfCols m n col) = true)
    (hf : fastNoAP4 m n col = true) :
    ¬ TetrominoArrows (2 * n) (2 * m) 4 := by
  intro harr
  rcases hasTileArithProg_iff.mp
      (tetrominoArrows_iff.mp harr (finpartitionOfBlockDirGrid m n (gridOfCols m n col) hg)
        (checkBlockDirGrid_eq_true_implies hg)) with ⟨t₀, v, hv⟩
  have hsh := ((checkBlockDirGrid_eq_true_implies hg).hasTetrominoAP_iff_hasShadedArrowAP
    (l := 4) (by omega)).mp
    (Finpartition.hasTetrominoAP_iff.mpr ⟨t₀, v, hv.ne_zero, fun k hk ↦ hv.mem_parts hk⟩)
  rw [chainDirGridOfTiling_finpartitionOfBlockDirGrid hg] at hsh
  exact not_hasShadedArrowAP_of_fastNoAP4 hf hsh

private def cols_16x84 (i : ℕ) : ℕ :=
  (if i < 21 then (if i < 10 then (if i < 5 then (if i < 2 then (if i < 1 then 49706 else 19965)
    else (if i < 3 then 16940 else (if i < 4 then 28118 else 10946))) else (if i < 7 then (if i
    < 6 then 64877 else 64556) else (if i < 8 then 19156 else (if i < 9 then 32756 else
    28842)))) else (if i < 15 then (if i < 12 then (if i < 11 then 22780 else 26730) else (if i
    < 13 then 9258 else (if i < 14 then 5681 else 4761))) else (if i < 18 then (if i < 16 then
    57329 else (if i < 17 then 12225 else 55053)) else (if i < 19 then 50572 else (if i < 20
    then 25766 else 9258))))) else (if i < 31 then (if i < 26 then (if i < 23 then (if i < 22
    then 55037 else 49836) else (if i < 24 then 16532 else (if i < 25 then 16468 else 24662)))
    else (if i < 28 then (if i < 27 then 11098 else 65341) else (if i < 29 then 49820 else (if i
    < 30 then 28628 else 64548)))) else (if i < 36 then (if i < 33 then (if i < 32 then 26838
    else 63484) else (if i < 34 then 27402 else (if i < 35 then 9602 else 5249))) else (if i <
    39 then (if i < 37 then 5185 else (if i < 38 then 5729 else 4777)) else (if i < 40 then
    53437 else (if i < 41 then 50012 else 28630))))))

/-- Explicit `16 × 84` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_84_four : ¬ TetrominoArrows 16 84 4 :=
  not_tetrominoArrows_four_of_cols (m := 42) (n := 8) (col := cols_16x84)
    (by decide) (by decide)

private def cols_16x88 (i : ℕ) : ℕ :=
  (if i < 22 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 49706 else 19965)
    else (if i < 3 then 16940 else (if i < 4 then 28118 else 10946))) else (if i < 8 then (if i
    < 6 then 64877 else (if i < 7 then 64556 else 19156)) else (if i < 9 then 32756 else (if i <
    10 then 28842 else 22780)))) else (if i < 16 then (if i < 13 then (if i < 12 then 26730 else
    9258) else (if i < 14 then 5681 else (if i < 15 then 4761 else 57329))) else (if i < 19 then
    (if i < 17 then 12225 else (if i < 18 then 55053 else 50572)) else (if i < 20 then 25766
    else (if i < 21 then 62506 else 27389))))) else (if i < 33 then (if i < 27 then (if i < 24
    then (if i < 23 then 49836 else 24724) else (if i < 25 then 11092 else (if i < 26 then 13270
    else 6442))) else (if i < 30 then (if i < 28 then 64829 else (if i < 29 then 49692 else
    24854)) else (if i < 31 then 10642 else (if i < 32 then 62429 else 49612)))) else (if i < 38
    then (if i < 35 then (if i < 34 then 28006 else 49836) else (if i < 36 then 28438 else (if i
    < 37 then 49818 else 24745))) else (if i < 41 then (if i < 39 then 11253 else (if i < 40
    then 2217 else 14325)) else (if i < 42 then 13309 else (if i < 43 then 6604 else 64870))))))

/-- Explicit `16 × 88` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_88_four : ¬ TetrominoArrows 16 88 4 :=
  not_tetrominoArrows_four_of_cols (m := 44) (n := 8) (col := cols_16x88)
    (by decide) (by decide)

private def cols_16x92 (i : ℕ) : ℕ :=
  (if i < 23 then (if i < 11 then (if i < 5 then (if i < 2 then (if i < 1 then 49836 else 16532)
    else (if i < 3 then 16468 else (if i < 4 then 24662 else 11098))) else (if i < 8 then (if i
    < 6 then 65341 else (if i < 7 then 49820 else 28628)) else (if i < 9 then 64548 else (if i <
    10 then 26838 else 63484)))) else (if i < 17 then (if i < 14 then (if i < 12 then 27402 else
    (if i < 13 then 9602 else 5249)) else (if i < 15 then 5185 else (if i < 16 then 5729 else
    4777))) else (if i < 20 then (if i < 18 then 53437 else (if i < 19 then 50012 else 25366))
    else (if i < 21 then 10650 else (if i < 22 then 2749 else 16220))))) else (if i < 34 then
    (if i < 28 then (if i < 25 then (if i < 24 then 65492 else 65476) else (if i < 26 then 27398
    else (if i < 27 then 9474 else 54541))) else (if i < 31 then (if i < 29 then 50620 else (if
    i < 30 then 25770 else 62716)) else (if i < 32 then 27210 else (if i < 33 then 53116 else
    26250)))) else (if i < 40 then (if i < 37 then (if i < 35 then 8770 else (if i < 36 then
    56673 else 8745)) else (if i < 38 then 7433 else (if i < 39 then 7221 else 55037))) else (if
    i < 43 then (if i < 41 then 49836 else (if i < 42 then 28630 else 11458)) else (if i < 44
    then 5741 else (if i < 45 then 6908 else 64874))))))

/-- Explicit `16 × 92` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_92_four : ¬ TetrominoArrows 16 92 4 :=
  not_tetrominoArrows_four_of_cols (m := 46) (n := 8) (col := cols_16x92)
    (by decide) (by decide)

private def cols_16x96 (i : ℕ) : ℕ :=
  (if i < 24 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 49706 else (if i
    < 2 then 19965 else 16940)) else (if i < 4 then 28118 else (if i < 5 then 10946 else
    64877))) else (if i < 9 then (if i < 7 then 64556 else (if i < 8 then 19156 else 32756))
    else (if i < 10 then 28842 else (if i < 11 then 22780 else 26730)))) else (if i < 18 then
    (if i < 15 then (if i < 13 then 9258 else (if i < 14 then 5681 else 4761)) else (if i < 16
    then 57329 else (if i < 17 then 12225 else 55053))) else (if i < 21 then (if i < 19 then
    50572 else (if i < 20 then 25766 else 9258)) else (if i < 22 then 55037 else (if i < 23 then
    49836 else 16532))))) else (if i < 36 then (if i < 30 then (if i < 27 then (if i < 25 then
    16468 else (if i < 26 then 24662 else 11098)) else (if i < 28 then 65341 else (if i < 29
    then 49820 else 28628))) else (if i < 33 then (if i < 31 then 64548 else (if i < 32 then
    26838 else 63484)) else (if i < 34 then 27402 else (if i < 35 then 9602 else 5249)))) else
    (if i < 42 then (if i < 39 then (if i < 37 then 5185 else (if i < 38 then 5729 else 4777))
    else (if i < 40 then 53437 else (if i < 41 then 50012 else 25366))) else (if i < 45 then (if
    i < 43 then 10650 else (if i < 44 then 2729 else 16373)) else (if i < 46 then 65341 else (if
    i < 47 then 64540 else 27350))))))

/-- Explicit `16 × 96` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_96_four : ¬ TetrominoArrows 16 96 4 :=
  not_tetrominoArrows_four_of_cols (m := 48) (n := 8) (col := cols_16x96)
    (by decide) (by decide)

private def cols_16x100 (i : ℕ) : ℕ :=
  (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 49706 else (if i
    < 2 then 19965 else 16940)) else (if i < 4 then 28118 else (if i < 5 then 10946 else
    64877))) else (if i < 9 then (if i < 7 then 64556 else (if i < 8 then 19156 else 32756))
    else (if i < 10 then 28842 else (if i < 11 then 22780 else 26730)))) else (if i < 18 then
    (if i < 15 then (if i < 13 then 9258 else (if i < 14 then 5681 else 4761)) else (if i < 16
    then 57329 else (if i < 17 then 12225 else 55053))) else (if i < 21 then (if i < 19 then
    50572 else (if i < 20 then 25766 else 9258)) else (if i < 23 then (if i < 22 then 55037 else
    49836) else (if i < 24 then 16532 else 16468))))) else (if i < 37 then (if i < 31 then (if i
    < 28 then (if i < 26 then 24662 else (if i < 27 then 11098 else 65341)) else (if i < 29 then
    49820 else (if i < 30 then 28628 else 64548))) else (if i < 34 then (if i < 32 then 26838
    else (if i < 33 then 63484 else 27402)) else (if i < 35 then 9602 else (if i < 36 then 5249
    else 5185)))) else (if i < 43 then (if i < 40 then (if i < 38 then 5729 else (if i < 39 then
    4777 else 53437)) else (if i < 41 then 50012 else (if i < 42 then 25366 else 10650))) else
    (if i < 46 then (if i < 44 then 2697 else (if i < 45 then 16245 else 65341)) else (if i < 48
    then (if i < 47 then 64540 else 27350) else (if i < 49 then 12226 else 54957))))))

/-- Explicit `16 × 100` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_100_four : ¬ TetrominoArrows 16 100 4 :=
  not_tetrominoArrows_four_of_cols (m := 50) (n := 8) (col := cols_16x100)
    (by decide) (by decide)

private def cols_16x104 (i : ℕ) : ℕ :=
  (if i < 26 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 49706 else (if i
    < 2 then 19965 else 16940)) else (if i < 4 then 28118 else (if i < 5 then 10946 else
    64877))) else (if i < 9 then (if i < 7 then 64556 else (if i < 8 then 19156 else 32756))
    else (if i < 11 then (if i < 10 then 28842 else 22780) else (if i < 12 then 26730 else
    9258)))) else (if i < 19 then (if i < 16 then (if i < 14 then 5681 else (if i < 15 then 4761
    else 57329)) else (if i < 17 then 12225 else (if i < 18 then 55053 else 50572))) else (if i
    < 22 then (if i < 20 then 25766 else (if i < 21 then 9258 else 55037)) else (if i < 24 then
    (if i < 23 then 49836 else 16532) else (if i < 25 then 16468 else 24662))))) else (if i < 39
    then (if i < 32 then (if i < 29 then (if i < 27 then 11098 else (if i < 28 then 65341 else
    49820)) else (if i < 30 then 28628 else (if i < 31 then 64548 else 26838))) else (if i < 35
    then (if i < 33 then 63484 else (if i < 34 then 27402 else 9602)) else (if i < 37 then (if i
    < 36 then 5249 else 5185) else (if i < 38 then 5729 else 4777)))) else (if i < 45 then (if i
    < 42 then (if i < 40 then 53437 else (if i < 41 then 50012 else 25366)) else (if i < 43 then
    10650 else (if i < 44 then 2729 else 16373))) else (if i < 48 then (if i < 46 then 65341
    else (if i < 47 then 64540 else 27350)) else (if i < 50 then (if i < 49 then 12226 else
    54957) else (if i < 51 then 49708 else 28118))))))

/-- Explicit `16 × 104` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_104_four : ¬ TetrominoArrows 16 104 4 :=
  not_tetrominoArrows_four_of_cols (m := 52) (n := 8) (col := cols_16x104)
    (by decide) (by decide)

private def cols_16x108 (i : ℕ) : ℕ :=
  (if i < 27 then (if i < 13 then (if i < 6 then (if i < 3 then (if i < 1 then 49706 else (if i
    < 2 then 19965 else 16940)) else (if i < 4 then 28118 else (if i < 5 then 10946 else
    64877))) else (if i < 9 then (if i < 7 then 64556 else (if i < 8 then 19156 else 32756))
    else (if i < 11 then (if i < 10 then 28842 else 22780) else (if i < 12 then 26730 else
    9258)))) else (if i < 20 then (if i < 16 then (if i < 14 then 5681 else (if i < 15 then 4761
    else 57329)) else (if i < 18 then (if i < 17 then 12225 else 55053) else (if i < 19 then
    50572 else 25766))) else (if i < 23 then (if i < 21 then 9258 else (if i < 22 then 55037
    else 49836)) else (if i < 25 then (if i < 24 then 16532 else 16468) else (if i < 26 then
    24662 else 11098))))) else (if i < 40 then (if i < 33 then (if i < 30 then (if i < 28 then
    65341 else (if i < 29 then 49820 else 28628)) else (if i < 31 then 64548 else (if i < 32
    then 26838 else 63484))) else (if i < 36 then (if i < 34 then 27402 else (if i < 35 then
    9602 else 5249)) else (if i < 38 then (if i < 37 then 5185 else 5729) else (if i < 39 then
    4777 else 53437)))) else (if i < 47 then (if i < 43 then (if i < 41 then 50012 else (if i <
    42 then 25366 else 10650)) else (if i < 45 then (if i < 44 then 2749 else 16220) else (if i
    < 46 then 65492 else 65476))) else (if i < 50 then (if i < 48 then 27398 else (if i < 49
    then 9474 else 54541)) else (if i < 52 then (if i < 51 then 50620 else 25770) else (if i <
    53 then 62508 else 27350))))))

/-- Explicit `16 × 108` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_108_four : ¬ TetrominoArrows 16 108 4 :=
  not_tetrominoArrows_four_of_cols (m := 54) (n := 8) (col := cols_16x108)
    (by decide) (by decide)

private def cols_16x112 (i : ℕ) : ℕ :=
  (if i < 28 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 64556 else (if i
    < 2 then 19156 else 32756)) else (if i < 5 then (if i < 4 then 28842 else 22780) else (if i
    < 6 then 26730 else 9258))) else (if i < 10 then (if i < 8 then 5681 else (if i < 9 then
    4761 else 57329)) else (if i < 12 then (if i < 11 then 12225 else 55053) else (if i < 13
    then 50572 else 25766)))) else (if i < 21 then (if i < 17 then (if i < 15 then 9258 else (if
    i < 16 then 55037 else 49836)) else (if i < 19 then (if i < 18 then 16532 else 16468) else
    (if i < 20 then 24662 else 11098))) else (if i < 24 then (if i < 22 then 65341 else (if i <
    23 then 49820 else 28628)) else (if i < 26 then (if i < 25 then 64548 else 26838) else (if i
    < 27 then 63484 else 27402))))) else (if i < 42 then (if i < 35 then (if i < 31 then (if i <
    29 then 9602 else (if i < 30 then 5249 else 5185)) else (if i < 33 then (if i < 32 then 5729
    else 4777) else (if i < 34 then 53437 else 50012))) else (if i < 38 then (if i < 36 then
    25366 else (if i < 37 then 10650 else 2749)) else (if i < 40 then (if i < 39 then 16220 else
    65492) else (if i < 41 then 65476 else 27398)))) else (if i < 49 then (if i < 45 then (if i
    < 43 then 9474 else (if i < 44 then 54541 else 50620)) else (if i < 47 then (if i < 46 then
    25770 else 62716) else (if i < 48 then 27210 else 53116))) else (if i < 52 then (if i < 50
    then 26250 else (if i < 51 then 8770 else 56673)) else (if i < 54 then (if i < 53 then 8745
    else 7433) else (if i < 55 then 7221 else 55037))))))

/-- Explicit `16 × 112` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_112_four : ¬ TetrominoArrows 16 112 4 :=
  not_tetrominoArrows_four_of_cols (m := 56) (n := 8) (col := cols_16x112)
    (by decide) (by decide)

private def cols_16x116 (i : ℕ) : ℕ :=
  (if i < 29 then (if i < 14 then (if i < 7 then (if i < 3 then (if i < 1 then 64556 else (if i
    < 2 then 19156 else 32756)) else (if i < 5 then (if i < 4 then 28842 else 22780) else (if i
    < 6 then 26730 else 9258))) else (if i < 10 then (if i < 8 then 5681 else (if i < 9 then
    4761 else 57329)) else (if i < 12 then (if i < 11 then 12225 else 55053) else (if i < 13
    then 50572 else 25766)))) else (if i < 21 then (if i < 17 then (if i < 15 then 9258 else (if
    i < 16 then 55037 else 49836)) else (if i < 19 then (if i < 18 then 16532 else 16468) else
    (if i < 20 then 24662 else 11098))) else (if i < 25 then (if i < 23 then (if i < 22 then
    65341 else 49820) else (if i < 24 then 28628 else 64548)) else (if i < 27 then (if i < 26
    then 26838 else 63484) else (if i < 28 then 27402 else 9602))))) else (if i < 43 then (if i
    < 36 then (if i < 32 then (if i < 30 then 5249 else (if i < 31 then 5185 else 5729)) else
    (if i < 34 then (if i < 33 then 4777 else 53437) else (if i < 35 then 50012 else 25366)))
    else (if i < 39 then (if i < 37 then 10650 else (if i < 38 then 2749 else 16220)) else (if i
    < 41 then (if i < 40 then 65492 else 65476) else (if i < 42 then 27398 else 9474)))) else
    (if i < 50 then (if i < 46 then (if i < 44 then 54541 else (if i < 45 then 50620 else
    25770)) else (if i < 48 then (if i < 47 then 62716 else 27210) else (if i < 49 then 53116
    else 26250))) else (if i < 54 then (if i < 52 then (if i < 51 then 8770 else 56673) else (if
    i < 53 then 8745 else 7433)) else (if i < 56 then (if i < 55 then 7221 else 55037) else (if
    i < 57 then 49836 else 28630))))))

/-- Explicit `16 × 116` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_116_four : ¬ TetrominoArrows 16 116 4 :=
  not_tetrominoArrows_four_of_cols (m := 58) (n := 8) (col := cols_16x116)
    (by decide) (by decide)

private def cols_16x120 (i : ℕ) : ℕ :=
  (if i < 30 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 10946 else (if i
    < 2 then 64877 else 64556)) else (if i < 5 then (if i < 4 then 19156 else 32756) else (if i
    < 6 then 28842 else 22780))) else (if i < 11 then (if i < 9 then (if i < 8 then 26730 else
    9258) else (if i < 10 then 5681 else 4761)) else (if i < 13 then (if i < 12 then 57329 else
    12225) else (if i < 14 then 55053 else 50572)))) else (if i < 22 then (if i < 18 then (if i
    < 16 then 25766 else (if i < 17 then 9258 else 55037)) else (if i < 20 then (if i < 19 then
    49836 else 16532) else (if i < 21 then 16468 else 24662))) else (if i < 26 then (if i < 24
    then (if i < 23 then 11098 else 65341) else (if i < 25 then 49820 else 28628)) else (if i <
    28 then (if i < 27 then 64548 else 26838) else (if i < 29 then 63484 else 27402))))) else
    (if i < 45 then (if i < 37 then (if i < 33 then (if i < 31 then 9602 else (if i < 32 then
    5249 else 5185)) else (if i < 35 then (if i < 34 then 5729 else 4777) else (if i < 36 then
    53437 else 50012))) else (if i < 41 then (if i < 39 then (if i < 38 then 25366 else 10650)
    else (if i < 40 then 2749 else 16220)) else (if i < 43 then (if i < 42 then 65492 else
    65476) else (if i < 44 then 27398 else 9474)))) else (if i < 52 then (if i < 48 then (if i <
    46 then 54541 else (if i < 47 then 50620 else 25770)) else (if i < 50 then (if i < 49 then
    62716 else 27210) else (if i < 51 then 53116 else 26250))) else (if i < 56 then (if i < 54
    then (if i < 53 then 8770 else 56673) else (if i < 55 then 8745 else 7433)) else (if i < 58
    then (if i < 57 then 7221 else 55037) else (if i < 59 then 49836 else 28630))))))

/-- Explicit `16 × 120` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_120_four : ¬ TetrominoArrows 16 120 4 :=
  not_tetrominoArrows_four_of_cols (m := 60) (n := 8) (col := cols_16x120)
    (by decide) (by decide)

private def cols_16x124 (i : ℕ) : ℕ :=
  (if i < 31 then (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 49706 else (if i
    < 2 then 19965 else 16940)) else (if i < 5 then (if i < 4 then 28118 else 10946) else (if i
    < 6 then 64877 else 64556))) else (if i < 11 then (if i < 9 then (if i < 8 then 19156 else
    32756) else (if i < 10 then 28842 else 22780)) else (if i < 13 then (if i < 12 then 26730
    else 9258) else (if i < 14 then 5681 else 4761)))) else (if i < 23 then (if i < 19 then (if
    i < 17 then (if i < 16 then 57329 else 12225) else (if i < 18 then 55053 else 50572)) else
    (if i < 21 then (if i < 20 then 25766 else 9258) else (if i < 22 then 55037 else 49836)))
    else (if i < 27 then (if i < 25 then (if i < 24 then 16532 else 16468) else (if i < 26 then
    24662 else 11098)) else (if i < 29 then (if i < 28 then 65341 else 49820) else (if i < 30
    then 28628 else 64548))))) else (if i < 46 then (if i < 38 then (if i < 34 then (if i < 32
    then 26838 else (if i < 33 then 63484 else 27402)) else (if i < 36 then (if i < 35 then 9602
    else 5249) else (if i < 37 then 5185 else 5729))) else (if i < 42 then (if i < 40 then (if i
    < 39 then 4777 else 53437) else (if i < 41 then 50012 else 25366)) else (if i < 44 then (if
    i < 43 then 10650 else 2749) else (if i < 45 then 16220 else 65492)))) else (if i < 54 then
    (if i < 50 then (if i < 48 then (if i < 47 then 65476 else 27398) else (if i < 49 then 9474
    else 54541)) else (if i < 52 then (if i < 51 then 50620 else 25770) else (if i < 53 then
    62716 else 27210))) else (if i < 58 then (if i < 56 then (if i < 55 then 53116 else 26250)
    else (if i < 57 then 8770 else 56673)) else (if i < 60 then (if i < 59 then 8745 else 7433)
    else (if i < 61 then 7221 else 55037))))))

/-- Explicit `16 × 124` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_124_four : ¬ TetrominoArrows 16 124 4 :=
  not_tetrominoArrows_four_of_cols (m := 62) (n := 8) (col := cols_16x124)
    (by decide) (by decide)

private def cols_16x128 (i : ℕ) : ℕ :=
  (if i < 32 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then
    49706 else 19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then
    10946 else 64877) else (if i < 7 then 64556 else 19156))) else (if i < 12 then (if i < 10
    then (if i < 9 then 32756 else 28842) else (if i < 11 then 22780 else 26730)) else (if i <
    14 then (if i < 13 then 9258 else 5681) else (if i < 15 then 4761 else 57329)))) else (if i
    < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 12225 else 55053) else (if i < 19
    then 50572 else 25766)) else (if i < 22 then (if i < 21 then 9258 else 55037) else (if i <
    23 then 49836 else 16532))) else (if i < 28 then (if i < 26 then (if i < 25 then 16468 else
    24662) else (if i < 27 then 11098 else 65341)) else (if i < 30 then (if i < 29 then 49820
    else 28628) else (if i < 31 then 64548 else 26838))))) else (if i < 48 then (if i < 40 then
    (if i < 36 then (if i < 34 then (if i < 33 then 63484 else 27402) else (if i < 35 then 9602
    else 5249)) else (if i < 38 then (if i < 37 then 5185 else 5729) else (if i < 39 then 4777
    else 53437))) else (if i < 44 then (if i < 42 then (if i < 41 then 50012 else 25366) else
    (if i < 43 then 10650 else 2749)) else (if i < 46 then (if i < 45 then 16220 else 65492)
    else (if i < 47 then 65476 else 27398)))) else (if i < 56 then (if i < 52 then (if i < 50
    then (if i < 49 then 9474 else 54541) else (if i < 51 then 50620 else 25770)) else (if i <
    54 then (if i < 53 then 62716 else 27210) else (if i < 55 then 53116 else 26250))) else (if
    i < 60 then (if i < 58 then (if i < 57 then 8770 else 56673) else (if i < 59 then 8745 else
    7433)) else (if i < 62 then (if i < 61 then 7221 else 55037) else (if i < 63 then 49836 else
    28630))))))

/-- Explicit `16 × 128` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_128_four : ¬ TetrominoArrows 16 128 4 :=
  not_tetrominoArrows_four_of_cols (m := 64) (n := 8) (col := cols_16x128)
    (by decide) (by decide)

private def cols_16x132 (i : ℕ) : ℕ :=
  (if i < 33 then (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then
    49706 else 19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then
    10946 else 64877) else (if i < 7 then 64556 else 19156))) else (if i < 12 then (if i < 10
    then (if i < 9 then 32756 else 28842) else (if i < 11 then 22780 else 26730)) else (if i <
    14 then (if i < 13 then 9258 else 5681) else (if i < 15 then 4761 else 57329)))) else (if i
    < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 12225 else 55053) else (if i < 19
    then 50572 else 25766)) else (if i < 22 then (if i < 21 then 9258 else 55037) else (if i <
    23 then 49836 else 16532))) else (if i < 28 then (if i < 26 then (if i < 25 then 16468 else
    24662) else (if i < 27 then 11098 else 65341)) else (if i < 30 then (if i < 29 then 49820
    else 28628) else (if i < 31 then 64548 else (if i < 32 then 26838 else 63484)))))) else (if
    i < 49 then (if i < 41 then (if i < 37 then (if i < 35 then (if i < 34 then 27402 else 9602)
    else (if i < 36 then 5249 else 5185)) else (if i < 39 then (if i < 38 then 5729 else 4777)
    else (if i < 40 then 53437 else 50012))) else (if i < 45 then (if i < 43 then (if i < 42
    then 25366 else 10650) else (if i < 44 then 2749 else 16220)) else (if i < 47 then (if i <
    46 then 65492 else 53188) else (if i < 48 then 26374 else 9474)))) else (if i < 57 then (if
    i < 53 then (if i < 51 then (if i < 50 then 54541 else 62908) else (if i < 52 then 26794
    else 63484)) else (if i < 55 then (if i < 54 then 27274 else 53116) else (if i < 56 then
    26250 else 8770))) else (if i < 61 then (if i < 59 then (if i < 58 then 56673 else 8745)
    else (if i < 60 then 7433 else 7221)) else (if i < 63 then (if i < 62 then 55037 else 49836)
    else (if i < 64 then 25558 else (if i < 65 then 8642 else 56685)))))))

/-- Explicit `16 × 132` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_132_four : ¬ TetrominoArrows 16 132 4 :=
  not_tetrominoArrows_four_of_cols (m := 66) (n := 8) (col := cols_16x132)
    (by decide) (by decide)

private def cols_16x136 (i : ℕ) : ℕ :=
  (if i < 34 then (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then
    49706 else 19965) else (if i < 3 then 16940 else 28118)) else (if i < 6 then (if i < 5 then
    10946 else 64877) else (if i < 7 then 64556 else 19156))) else (if i < 12 then (if i < 10
    then (if i < 9 then 32756 else 28842) else (if i < 11 then 22780 else 26730)) else (if i <
    14 then (if i < 13 then 9258 else 5681) else (if i < 15 then 4761 else (if i < 16 then 57329
    else 12225))))) else (if i < 25 then (if i < 21 then (if i < 19 then (if i < 18 then 55053
    else 50572) else (if i < 20 then 25766 else 9258)) else (if i < 23 then (if i < 22 then
    55037 else 49836) else (if i < 24 then 16532 else 16468))) else (if i < 29 then (if i < 27
    then (if i < 26 then 24662 else 11098) else (if i < 28 then 65341 else 49820)) else (if i <
    31 then (if i < 30 then 28628 else 64548) else (if i < 32 then 26838 else (if i < 33 then
    63484 else 27402)))))) else (if i < 51 then (if i < 42 then (if i < 38 then (if i < 36 then
    (if i < 35 then 9602 else 5249) else (if i < 37 then 5185 else 5729)) else (if i < 40 then
    (if i < 39 then 4777 else 53437) else (if i < 41 then 50012 else 25366))) else (if i < 46
    then (if i < 44 then (if i < 43 then 10650 else 2749) else (if i < 45 then 16220 else
    65492)) else (if i < 48 then (if i < 47 then 65476 else 27398) else (if i < 49 then 9474
    else (if i < 50 then 54541 else 50620))))) else (if i < 59 then (if i < 55 then (if i < 53
    then (if i < 52 then 25770 else 62716) else (if i < 54 then 27210 else 53116)) else (if i <
    57 then (if i < 56 then 26250 else 8770) else (if i < 58 then 56673 else 8745))) else (if i
    < 63 then (if i < 61 then (if i < 60 then 7433 else 7221) else (if i < 62 then 55037 else
    49836)) else (if i < 65 then (if i < 64 then 28630 else 11458) else (if i < 66 then 5741
    else (if i < 67 then 6908 else 64874)))))))

/-- Explicit `16 × 136` T-tetromino tiling avoiding `4`-term tile APs. -/
theorem not_tetrominoArrows_sixteen_136_four : ¬ TetrominoArrows 16 136 4 :=
  not_tetrominoArrows_four_of_cols (m := 68) (n := 8) (col := cols_16x136)
    (by decide) (by decide)


/-- For every positive multiple `84 ≤ T < 140` of `4`, `(16, T) ¬→ 4`. -/
theorem not_tetrominoArrows_sixteen_four_of_eightyfour_to_lt {T : ℕ} (h4 : 4 ∣ T)
    (hlo : 84 ≤ T) (hlt : T < 140) : ¬ TetrominoArrows 16 T 4 := by
  rcases h4 with ⟨b, rfl⟩
  have hb : b = 21 ∨ b = 22 ∨ b = 23 ∨ b = 24 ∨ b = 25 ∨ b = 26 ∨ b = 27 ∨
      b = 28 ∨ b = 29 ∨ b = 30 ∨ b = 31 ∨ b = 32 ∨ b = 33 ∨ b = 34 := by omega
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_tetrominoArrows_sixteen_84_four
  · exact not_tetrominoArrows_sixteen_88_four
  · exact not_tetrominoArrows_sixteen_92_four
  · exact not_tetrominoArrows_sixteen_96_four
  · exact not_tetrominoArrows_sixteen_100_four
  · exact not_tetrominoArrows_sixteen_104_four
  · exact not_tetrominoArrows_sixteen_108_four
  · exact not_tetrominoArrows_sixteen_112_four
  · exact not_tetrominoArrows_sixteen_116_four
  · exact not_tetrominoArrows_sixteen_120_four
  · exact not_tetrominoArrows_sixteen_124_four
  · exact not_tetrominoArrows_sixteen_128_four
  · exact not_tetrominoArrows_sixteen_132_four
  · exact not_tetrominoArrows_sixteen_136_four

end Papers.arxiv_2207_00533
