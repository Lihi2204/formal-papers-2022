module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.RectanglePeeling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Parallel Chain Families $C_1, C_2, C_3$ and Their Chain Rectangles in $L(5, n)$

This module formalizes Tables 1–3 (Section 2) and the corresponding rectangular grids (Section 3)
of `arXiv:2212.02700`:

- **Families $C_1$ and $C_2$** (`chain1Elem`, `chain1Grid`, `chain2Elem`, `chain2Grid`):
  parameterized by `(i, j, k)` with `2 + 2 * i + 2 * j + 3 * k ≤ n` (for $C_1$) or
  `3 + 2 * i + 2 * j + 3 * k ≤ n` (for $C_2$), forming `(k + 1) × M` rectangles indexed by
  `r ∈ Fin (k + 1)` (`p = r` in $C_1$ and `p = k - r` in $C_2$).
- **Family $C_3$** (`chain3Elem`, `chain3Grid`):
  parameterized by `(u, i, j, k)` with `u ≤ 1` and `2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n`,
  including the alternating-coordinate zigzag segment of length `2 * i` and forming
  `(2 * k + u + 1) × chain3Len n u i j k` rectangles indexed by `p ∈ Fin (2 * k + u + 1)`.

## Main declarations

- `Papers.arxiv_2212_02700.mkYL5`, `Papers.arxiv_2212_02700.mkYL5_le_mkYL5`.
- `Papers.arxiv_2212_02700.chain1Len`, `Papers.arxiv_2212_02700.chain1Elem`,
  `Papers.arxiv_2212_02700.chain1Grid`.
- `Papers.arxiv_2212_02700.chain2Len`, `Papers.arxiv_2212_02700.chain2Elem`,
  `Papers.arxiv_2212_02700.chain2Grid`.
- `Papers.arxiv_2212_02700.chain3Len`, `Papers.arxiv_2212_02700.chain3Elem`,
  `Papers.arxiv_2212_02700.chain3Grid`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Sections 2–3,
Tables 1–3 and Figures 1–2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_02700

/-! ### Helper constructor for 5-tuples in `YoungLattice 5 n` -/

/-- Construct an element of `YoungLattice 5 n` from five integers `a₀ ≤ a₁ ≤ a₂ ≤ a₃ ≤ a₄ ≤ n`. -/
def mkYL5 (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) : YoungLattice 5 n where
  val idx := match idx with
    | ⟨0, _⟩ => a₀
    | ⟨1, _⟩ => a₁
    | ⟨2, _⟩ => a₂
    | ⟨3, _⟩ => a₃
    | ⟨4, _⟩ => a₄
  monotone idx₁ idx₂ hij := by
    fin_cases idx₁ <;> fin_cases idx₂ <;> simp at hij ⊢ <;> omega
  le_top idx := by
    fin_cases idx <;> simp <;> omega

@[simp]
theorem mkYL5_val_zero (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) :
    (mkYL5 n a₀ a₁ a₂ a₃ a₄ h01 h12 h23 h34 h4n).val 0 = a₀ := rfl

@[simp]
theorem mkYL5_val_one (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) :
    (mkYL5 n a₀ a₁ a₂ a₃ a₄ h01 h12 h23 h34 h4n).val 1 = a₁ := rfl

@[simp]
theorem mkYL5_val_two (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) :
    (mkYL5 n a₀ a₁ a₂ a₃ a₄ h01 h12 h23 h34 h4n).val 2 = a₂ := rfl

@[simp]
theorem mkYL5_val_three (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) :
    (mkYL5 n a₀ a₁ a₂ a₃ a₄ h01 h12 h23 h34 h4n).val 3 = a₃ := rfl

@[simp]
theorem mkYL5_val_four (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) :
    (mkYL5 n a₀ a₁ a₂ a₃ a₄ h01 h12 h23 h34 h4n).val 4 = a₄ := rfl

@[simp]
theorem rank_mkYL5 (n a₀ a₁ a₂ a₃ a₄ : ℕ) (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂)
    (h23 : a₂ ≤ a₃) (h34 : a₃ ≤ a₄) (h4n : a₄ ≤ n) :
    (mkYL5 n a₀ a₁ a₂ a₃ a₄ h01 h12 h23 h34 h4n).rank = a₀ + a₁ + a₂ + a₃ + a₄ := by
  simp only [YoungLattice.rank_def, Fin.sum_univ_five, mkYL5]

/-- Coordinatewise monotonicity criterion for `mkYL5`. -/
theorem mkYL5_le_mkYL5 {n a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℕ}
    {ha01 : a₀ ≤ a₁} {ha12 : a₁ ≤ a₂} {ha23 : a₂ ≤ a₃} {ha34 : a₃ ≤ a₄} {ha4n : a₄ ≤ n}
    {hb01 : b₀ ≤ b₁} {hb12 : b₁ ≤ b₂} {hb23 : b₂ ≤ b₃} {hb34 : b₃ ≤ b₄} {hb4n : b₄ ≤ n}
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    mkYL5 n a₀ a₁ a₂ a₃ a₄ ha01 ha12 ha23 ha34 ha4n ≤
      mkYL5 n b₀ b₁ b₂ b₃ b₄ hb01 hb12 hb23 hb34 hb4n := by
  intro idx
  fin_cases idx <;> simp <;> omega

/-! ### Parallel chain family $C_1$ (Table 1) -/

section Family1

/-- Length of each parallel chain in family $C_1$ for parameters `(n, i, j, k)`. -/
def chain1Len (n i j k : ℕ) : ℕ :=
  5 * n - 3 - 4 * i - 8 * j - 13 * k

/-- Coordinate `0` at step `s` along the `p`-th chain of family $C_1$ (Table 1). -/
def chain1Coord0 (n i j k p s : ℕ) : ℕ :=
  let L := n - (2 + 2 * i + 2 * j + 3 * k)
  let s₁ := 1 + i + p
  let s₂ := s₁ + (1 + i + j)
  let s₃ := s₂ + (1 + i + k - p)
  let s₄ := s₃ + (1 + L + i + p)
  let s₅ := s₄ + (1 + L + i + j)
  let s₆ := s₅ + (1 + L + i + k - p)
  let s₇ := s₆ + L
  if s ≤ s₂ then p else if s ≤ s₃ then p + (s - s₂)
         else if s ≤ s₇ then 1 + i + k else 1 + i + k + (s - s₇)

/-- Coordinate `1` at step `s` along the `p`-th chain of family $C_1$ (Table 1). -/
def chain1Coord1 (n i j k p s : ℕ) : ℕ :=
  let L := n - (2 + 2 * i + 2 * j + 3 * k)
  let s₁ := 1 + i + p
  let s₂ := s₁ + (1 + i + j)
  let s₃ := s₂ + (1 + i + k - p)
  let s₄ := s₃ + (1 + L + i + p)
  let s₅ := s₄ + (1 + L + i + j)
  let s₆ := s₅ + (1 + L + i + k - p)
  if s ≤ s₁ then k else if s ≤ s₂ then k + (s - s₁)
         else if s ≤ s₆ then 1 + i + j + k
         else if s ≤ s₆ + L then 1 + i + j + k + (s - s₆) else n - 1 - i - j - 2 * k

/-- Coordinate `2` at step `s` along the `p`-th chain of family $C_1$ (Table 1). -/
def chain1Coord2 (n i j k p s : ℕ) : ℕ :=
  let L := n - (2 + 2 * i + 2 * j + 3 * k)
  let s₁ := 1 + i + p
  let s₂ := s₁ + (1 + i + j)
  let s₃ := s₂ + (1 + i + k - p)
  let s₄ := s₃ + (1 + L + i + p)
  let s₅ := s₄ + (1 + L + i + j)
  let s₆ := s₅ + (1 + L + i + k - p)
  if s ≤ s₁ then j + k + s else if s ≤ s₅ then 1 + i + j + k + p
         else if s ≤ s₆ then 1 + i + j + k + p + (s - s₅) else n - j - k

/-- Coordinate `3` at step `s` along the `p`-th chain of family $C_1$ (Table 1). -/
def chain1Coord3 (n i j k p s : ℕ) : ℕ :=
  let L := n - (2 + 2 * i + 2 * j + 3 * k)
  let s₁ := 1 + i + p
  let s₂ := s₁ + (1 + i + j)
  let s₃ := s₂ + (1 + i + k - p)
  let s₄ := s₃ + (1 + L + i + p)
  let s₅ := s₄ + (1 + L + i + j)
  if s ≤ s₄ then 1 + i + j + 2 * k
         else if s ≤ s₅ then 1 + i + j + 2 * k + (s - s₄) else n - k

/-- Coordinate `4` at step `s` along the `p`-th chain of family $C_1$ (Table 1). -/
def chain1Coord4 (n i j k p s : ℕ) : ℕ :=
  let L := n - (2 + 2 * i + 2 * j + 3 * k)
  let s₁ := 1 + i + p
  let s₂ := s₁ + (1 + i + j)
  let s₃ := s₂ + (1 + i + k - p)
  let s₄ := s₃ + (1 + L + i + p)
  if s ≤ s₃ then 1 + i + 2 * j + 2 * k
         else if s ≤ s₄ then 1 + i + 2 * j + 2 * k + (s - s₃) else n - k + p

/-- The `s`-th element (`s : Fin (chain1Len n i j k)`) along the `p`-th chain (`p : Fin (k + 1)`)
of family $C_1$ in `YoungLattice 5 n`. -/
def chain1Elem (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) : YoungLattice 5 n :=
  mkYL5 n (chain1Coord0 n i j k p.val s.val) (chain1Coord1 n i j k p.val s.val)
    (chain1Coord2 n i j k p.val s.val) (chain1Coord3 n i j k p.val s.val)
    (chain1Coord4 n i j k p.val s.val)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain1Coord0, chain1Coord1, chain1Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain1Coord1, chain1Coord2, chain1Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain1Coord2, chain1Coord3, chain1Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain1Coord3, chain1Coord4, chain1Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain1Coord4, chain1Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain1Elem (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Elem n i j k h p s).rank = (2 + 2 * i + 4 * j + 6 * k) + p.val + s.val := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have := s.isLt
  simp only [chain1Elem, rank_mkYL5, chain1Coord0, chain1Coord1, chain1Coord2, chain1Coord3,
      chain1Coord4, chain1Len, Nat.add_sub_cancel_right] at *
  split_ifs <;> omega

private lemma chain1_point_case (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    ((chain1Elem n i j k h p s).val 0 = p.val ∧
      (chain1Elem n i j k h p s).val 1 < 1 + i + j + k ∧
      (chain1Elem n i j k h p s).val 3 = 1 + i + j + 2 * k ∧
      (chain1Elem n i j k h p s).val 4 = 1 + i + 2 * j + 2 * k) ∨
    ((chain1Elem n i j k h p s).val 0 + (2 + 2 * i + j) = s.val ∧
      (chain1Elem n i j k h p s).val 1 = 1 + i + j + k ∧
      (chain1Elem n i j k h p s).val 3 = 1 + i + j + 2 * k ∧
      (chain1Elem n i j k h p s).val 4 = 1 + i + 2 * j + 2 * k) ∨
    ((chain1Elem n i j k h p s).val 3 = 1 + i + j + 2 * k ∧
      1 + i + 2 * j + 2 * k < (chain1Elem n i j k h p s).val 4 ∧
      (chain1Elem n i j k h p s).val 4 + (3 + 3 * i + j + k) =
        (1 + i + 2 * j + 2 * k) + s.val) ∨
    (1 + i + j + 2 * k < (chain1Elem n i j k h p s).val 3 ∧
      (chain1Elem n i j k h p s).val 4 = n - k + p.val) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hs := s.isLt
  simp only [chain1Elem, mkYL5_val_zero, mkYL5_val_one, mkYL5_val_three, mkYL5_val_four,
    chain1Coord0, chain1Coord1, chain1Coord3, chain1Coord4,
    chain1Len, Nat.add_sub_cancel_right] at hs ⊢
  by_cases h1 : s.val < 2 + 2 * i + j + p.val
  · left; split_ifs <;> omega
  · by_cases h2 : s.val ≤ 3 + 3 * i + j + k
    · right; left; split_ifs <;> omega
    · by_cases h3 : s.val ≤ 3 + 3 * i + j + k + (1 + L + i + p.val)
      · right; right; left; split_ifs <;> omega
      · right; right; right; split_ifs <;> omega

private lemma chain1Grid_injective (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n) :
    Function.Injective fun p : Fin (k + 1) × Fin (chain1Len n i j k) ↦
      chain1Elem n i j k h p.1 p.2 := by
  rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ heq
  have h0 := congrArg (fun a ↦ a.val 0) heq
  have h1 := congrArg (fun a ↦ a.val 1) heq
  have h3 := congrArg (fun a ↦ a.val 3) heq
  have h4 := congrArg (fun a ↦ a.val 4) heq
  have hrk := congrArg YoungLattice.rank heq
  dsimp only at h0 h1 h3 h4 hrk
  rw [rank_chain1Elem, rank_chain1Elem] at hrk
  have hc1 := chain1_point_case n i j k h p₁ s₁
  have hc2 := chain1_point_case n i j k h p₂ s₂
  have hp_eq : p₁.val = p₂.val := by
    rcases hc1 with h1' | h1' | h1' | h1' <;> rcases hc2 with h2' | h2' | h2' | h2' <;> omega
  exact Prod.ext (Fin.ext hp_eq) (Fin.ext (by dsimp only; omega))

private lemma chain1Grid_horiz_step (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) (hs : s.val + 1 < chain1Len n i j k) :
    chain1Elem n i j k h p s ≤ chain1Elem n i j k h p ⟨s.val + 1, hs⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain1Coord0, chain1Coord1, chain1Coord2, chain1Coord3, chain1Coord4,
        chain1Len, Nat.add_sub_cancel_right] at hs ⊢
      split_ifs <;> omega

private lemma chain1Grid_left_vert_step (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (d r : ℕ) (hd : d < chain1Len n i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d < k + 1) :
    chain1Elem n i j k h ⟨r, by omega⟩ ⟨d, hd⟩ ≤
      chain1Elem n i j k h ⟨r + 1, by omega⟩ ⟨d, hd⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q₁, hk₁⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r < k + 1))
  obtain ⟨q₂, hk₂⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r + 1 < k + 1))
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain1Coord0, chain1Coord1, chain1Coord2, chain1Coord3, chain1Coord4,
        Nat.add_sub_cancel_right]
      split_ifs <;> omega

private lemma chain1Grid_right_vert_step (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (d r : ℕ) (hd : d < chain1Len n i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d + 1 < k + 1) :
    chain1Elem n i j k h ⟨r, by omega⟩ ⟨chain1Len n i j k - 1 - d, by omega⟩ ≤
      chain1Elem n i j k h ⟨r + 1, by omega⟩ ⟨chain1Len n i j k - 1 - d, by omega⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q₁, hk₁⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r < k + 1))
  obtain ⟨q₂, hk₂⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r + 1 < k + 1))
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain1Coord0, chain1Coord1, chain1Coord2, chain1Coord3, chain1Coord4,
        chain1Len, Nat.add_sub_cancel_right] at hd ⊢
      split_ifs <;> omega

private lemma chain1Len_pos {n i j k : ℕ} (h : 2 + 2 * i + 2 * j + 3 * k ≤ n) :
    0 < chain1Len n i j k := by
  dsimp only [chain1Len]; omega

/-- The `(k + 1) × chain1Len n i j k` rectangular grid formed by parallel chains in $C_1$. -/
def chain1Grid (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n) :
    RectChainGrid 5 n (k + 1) (chain1Len n i j k) where
  posH := Nat.succ_pos k
  posM := by exact chain1Len_pos h
  grid p s := chain1Elem n i j k h p s
  injective := by exact chain1Grid_injective n i j k h
  horiz_step p s hs := by exact chain1Grid_horiz_step n i j k h p s hs
  left_vert_step d r hd hr1 hr2 := by exact chain1Grid_left_vert_step n i j k h d r hd hr1 hr2
  right_vert_step d r hd hr1 hr2 := by exact chain1Grid_right_vert_step n i j k h d r hd hr1 hr2
  rank_entry p s := by
    rw [rank_chain1Elem, rank_chain1Elem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain1Elem, rank_chain1Elem]
    simp only [chain1Len]
    omega

end Family1

/-! ### Parallel chain family $C_2$ (Table 2) -/

section Family2

/-- Length of each parallel chain in family $C_2$ for parameters `(n, i, j, k)`. -/
def chain2Len (n i j k : ℕ) : ℕ :=
  5 * n - 5 - 4 * i - 8 * j - 13 * k

/-- Coordinate `0` at step `s` along the `r`-th chain (`p = k - r`) of $C_2$. -/
def chain2Coord0 (n i j k r s : ℕ) : ℕ :=
  let L := n - (3 + 2 * i + 2 * j + 3 * k)
  let s₁ := L
  let s₂ := s₁ + (1 + L)
  let s₃ := s₂ + (2 + L + i + r)
  let s₄ := s₃ + (2 + L + i + j)
  let s₅ := s₄ + (2 + L + i + (k - r))
  if s ≤ s₄ then r else if s ≤ s₅ then r + (s - s₄) else n - 1 - i - 2 * j - 2 * k

/-- Coordinate `1` at step `s` along the `r`-th chain of family $C_2$ (Table 2). -/
def chain2Coord1 (n i j k r s : ℕ) : ℕ :=
  let L := n - (3 + 2 * i + 2 * j + 3 * k)
  let s₁ := L
  let s₂ := s₁ + (1 + L)
  let s₃ := s₂ + (2 + L + i + r)
  let s₄ := s₃ + (2 + L + i + j)
  if s ≤ s₃ then k else if s ≤ s₄ then k + (s - s₃) else n - 1 - i - j - 2 * k

/-- Coordinate `2` at step `s` along the `r`-th chain of family $C_2$ (Table 2). -/
def chain2Coord2 (n i j k r s : ℕ) : ℕ :=
  let L := n - (3 + 2 * i + 2 * j + 3 * k)
  let s₁ := L
  let s₂ := s₁ + (1 + L)
  let s₃ := s₂ + (2 + L + i + r)
  let s₄ := s₃ + (2 + L + i + j)
  let s₅ := s₄ + (2 + L + i + (k - r))
  let s₆ := s₅ + (1 + i + r)
  let s₇ := s₆ + (1 + i + j)
  if s ≤ s₂ then j + k else if s ≤ s₃ then j + k + (s - s₂)
         else if s ≤ s₇ then n - 1 - i - j - 2 * k + r
         else n - 1 - i - j - 2 * k + r + (s - s₇)

/-- Coordinate `3` at step `s` along the `r`-th chain of family $C_2$ (Table 2). -/
def chain2Coord3 (n i j k r s : ℕ) : ℕ :=
  let L := n - (3 + 2 * i + 2 * j + 3 * k)
  let s₁ := L
  let s₂ := s₁ + (1 + L)
  let s₃ := s₂ + (2 + L + i + r)
  let s₄ := s₃ + (2 + L + i + j)
  let s₅ := s₄ + (2 + L + i + (k - r))
  let s₆ := s₅ + (1 + i + r)
  let s₇ := s₆ + (1 + i + j)
  if s ≤ s₁ then 1 + i + j + 2 * k else if s ≤ s₂ then 1 + i + j + 2 * k + (s - s₁)
         else if s ≤ s₆ then n - 1 - i - j - k
         else if s ≤ s₇ then n - 1 - i - j - k + (s - s₆) else n - k

/-- Coordinate `4` at step `s` along the `r`-th chain of family $C_2$ (Table 2). -/
def chain2Coord4 (n i j k r s : ℕ) : ℕ :=
  let L := n - (3 + 2 * i + 2 * j + 3 * k)
  let s₁ := L
  let s₂ := s₁ + (1 + L)
  let s₃ := s₂ + (2 + L + i + r)
  let s₄ := s₃ + (2 + L + i + j)
  let s₅ := s₄ + (2 + L + i + (k - r))
  let s₆ := s₅ + (1 + i + r)
  if s ≤ s₁ then 2 + i + 2 * j + 2 * k + s else if s ≤ s₅ then n - 1 - i - k
         else if s ≤ s₆ then n - 1 - i - k + (s - s₅) else n - k + r

/-- The `s`-th element (`s : Fin (chain2Len n i j k)`) along the `r`-th chain (`r : Fin (k + 1)`)
of family $C_2$ in `YoungLattice 5 n`. -/
def chain2Elem (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) : YoungLattice 5 n :=
  mkYL5 n (chain2Coord0 n i j k r.val s.val) (chain2Coord1 n i j k r.val s.val)
    (chain2Coord2 n i j k r.val s.val) (chain2Coord3 n i j k r.val s.val)
    (chain2Coord4 n i j k r.val s.val)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
        have := s.isLt
        dsimp only [chain2Coord0, chain2Coord1, chain2Len] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
        have := s.isLt
        dsimp only [chain2Coord1, chain2Coord2, chain2Len] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
        have := s.isLt
        dsimp only [chain2Coord2, chain2Coord3, chain2Len] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
        have := s.isLt
        dsimp only [chain2Coord3, chain2Coord4, chain2Len] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
        have := s.isLt
        dsimp only [chain2Coord4, chain2Len] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain2Elem (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Elem n i j k h r s).rank = (3 + 2 * i + 4 * j + 6 * k) + r.val + s.val := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
  have := s.isLt
  simp only [chain2Elem, rank_mkYL5, chain2Coord0, chain2Coord1, chain2Coord2, chain2Coord3,
      chain2Coord4, chain2Len, Nat.add_sub_cancel_right] at *
  split_ifs <;> omega

private lemma chain2_point_case (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    let L := n - (3 + 2 * i + 2 * j + 3 * k)
    ((chain2Elem n i j k h r s).val 0 = r.val ∧
      (chain2Elem n i j k h r s).val 1 < n - 1 - i - j - 2 * k ∧
      (chain2Elem n i j k h r s).val 3 ≤ n - 1 - i - j - k ∧
      (chain2Elem n i j k h r s).val 4 ≤ n - 1 - i - k) ∨
    ((chain2Elem n i j k h r s).val 0 + (5 + 4 * L + 2 * i + j) = s.val ∧
      (chain2Elem n i j k h r s).val 1 = n - 1 - i - j - 2 * k ∧
      (chain2Elem n i j k h r s).val 3 = n - 1 - i - j - k ∧
      (chain2Elem n i j k h r s).val 4 = n - 1 - i - k) ∨
    ((chain2Elem n i j k h r s).val 3 = n - 1 - i - j - k ∧
      n - 1 - i - k < (chain2Elem n i j k h r s).val 4 ∧
      (chain2Elem n i j k h r s).val 4 + (7 + 5 * L + 3 * i + j + k) =
        (n - 1 - i - k) + s.val) ∨
    (n - 1 - i - j - k < (chain2Elem n i j k h r s).val 3 ∧
      (chain2Elem n i j k h r s).val 4 = n - k + r.val) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
  have hs := s.isLt
  simp only [chain2Elem, mkYL5_val_zero, mkYL5_val_one, mkYL5_val_three, mkYL5_val_four,
    chain2Coord0, chain2Coord1, chain2Coord3, chain2Coord4,
    chain2Len, Nat.add_sub_cancel_right] at hs ⊢
  by_cases h1 : s.val < 5 + 4 * L + 2 * i + j + r.val
  · left; split_ifs <;> omega
  · by_cases h2 : s.val ≤ 7 + 5 * L + 3 * i + j + k
    · right; left; split_ifs <;> omega
    · by_cases h3 : s.val ≤ 7 + 5 * L + 3 * i + j + k + (1 + i + r.val)
      · right; right; left; split_ifs <;> omega
      · right; right; right; split_ifs <;> omega

private lemma chain2Grid_injective (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n) :
    Function.Injective fun p : Fin (k + 1) × Fin (chain2Len n i j k) ↦
      chain2Elem n i j k h p.1 p.2 := by
  rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
  have h0 := congrArg (fun a ↦ a.val 0) heq
  have h1 := congrArg (fun a ↦ a.val 1) heq
  have h3 := congrArg (fun a ↦ a.val 3) heq
  have h4 := congrArg (fun a ↦ a.val 4) heq
  have hrk := congrArg YoungLattice.rank heq
  dsimp only at h0 h1 h3 h4 hrk
  rw [rank_chain2Elem, rank_chain2Elem] at hrk
  have hc1 := chain2_point_case n i j k h r₁ s₁
  have hc2 := chain2_point_case n i j k h r₂ s₂
  have hr_eq : r₁.val = r₂.val := by
    rcases hc1 with h1' | h1' | h1' | h1' <;> rcases hc2 with h2' | h2' | h2' | h2' <;> omega
  exact Prod.ext (Fin.ext hr_eq) (Fin.ext (by dsimp only; omega))

private lemma chain2Grid_horiz_step (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) (hs : s.val + 1 < chain2Len n i j k) :
    chain2Elem n i j k h r s ≤ chain2Elem n i j k h r ⟨s.val + 1, hs⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨p, hk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp r.isLt)
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain2Coord0, chain2Coord1, chain2Coord2, chain2Coord3, chain2Coord4,
        chain2Len, Nat.add_sub_cancel_right] at hs ⊢
      split_ifs <;> omega

private lemma chain2Grid_left_vert_step (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (d r : ℕ) (hd : d < chain2Len n i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d < k + 1) :
    chain2Elem n i j k h ⟨r, by omega⟩ ⟨d, hd⟩ ≤
      chain2Elem n i j k h ⟨r + 1, by omega⟩ ⟨d, hd⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨p₁, hk₁⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r < k + 1))
  obtain ⟨p₂, hk₂⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r + 1 < k + 1))
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain2Coord0, chain2Coord1, chain2Coord2, chain2Coord3, chain2Coord4,
        Nat.add_sub_cancel_right]
      split_ifs <;> omega

private lemma chain2Grid_right_vert_step (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (d r : ℕ) (hd : d < chain2Len n i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d + 1 < k + 1) :
    chain2Elem n i j k h ⟨r, by omega⟩ ⟨chain2Len n i j k - 1 - d, by omega⟩ ≤
      chain2Elem n i j k h ⟨r + 1, by omega⟩ ⟨chain2Len n i j k - 1 - d, by omega⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨p₁, hk₁⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r < k + 1))
  obtain ⟨p₂, hk₂⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r + 1 < k + 1))
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain2Coord0, chain2Coord1, chain2Coord2, chain2Coord3, chain2Coord4,
        chain2Len, Nat.add_sub_cancel_right] at hd ⊢
      split_ifs <;> omega

private lemma chain2Len_pos {n i j k : ℕ} (h : 3 + 2 * i + 2 * j + 3 * k ≤ n) :
    0 < chain2Len n i j k := by
  dsimp only [chain2Len]; omega

/-- The `(k + 1) × chain2Len n i j k` rectangular grid formed by parallel chains in $C_2$. -/
def chain2Grid (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n) :
    RectChainGrid 5 n (k + 1) (chain2Len n i j k) where
  posH := Nat.succ_pos k
  posM := by exact chain2Len_pos h
  grid r s := chain2Elem n i j k h r s
  injective := by exact chain2Grid_injective n i j k h
  horiz_step r s hs := by exact chain2Grid_horiz_step n i j k h r s hs
  left_vert_step d r hd hr1 hr2 := by exact chain2Grid_left_vert_step n i j k h d r hd hr1 hr2
  right_vert_step d r hd hr1 hr2 := by exact chain2Grid_right_vert_step n i j k h d r hd hr1 hr2
  rank_entry r s := by
    rw [rank_chain2Elem, rank_chain2Elem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain2Elem, rank_chain2Elem]
    simp only [chain2Len]
    omega

end Family2

/-! ### Parallel chain family $C_3$ (Table 3) -/

section Family3

/-- Length of each parallel chain in family $C_3$ for parameters `(n, u, i, j, k)`. -/
def chain3Len (n u i j k : ℕ) : ℕ :=
  5 * n + 1 - 12 * i - 28 * j - 18 * k - 9 * u

/-- Coordinate `0` at step `s` along the `p`-th chain of family $C_3$ (Table 3). -/
def chain3Coord0 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (1 + L + i)
  let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (1 + L + 2 * j)
  let s₅ := s₄ + (1 + L + (2 * k + u - p))
  if s ≤ s₁ then 2 * j + (s + 1) / 2
         else if s ≤ s₅ then i + 2 * j else i + 2 * j + (s - s₅)

/-- Coordinate `1` at step `s` along the `p`-th chain of family $C_3$ (Table 3). -/
def chain3Coord1 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (1 + L + i)
  let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (1 + L + 2 * j)
  let s₅ := s₄ + (1 + L + (2 * k + u - p))
  if s ≤ s₄ then i + 2 * j + p
         else if s ≤ s₅ then i + 2 * j + p + (s - s₄) else n - 2 * i - 4 * j - 2 * k - u

/-- Coordinate `2` at step `s` along the `p`-th chain of family $C_3$ (Table 3). -/
def chain3Coord2 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (1 + L + i)
  let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (1 + L + 2 * j)
  if s ≤ s₁ then i + 2 * j + 2 * k + u + s / 2
         else if s ≤ s₃ then 2 * i + 2 * j + 2 * k + u
         else if s ≤ s₄ then 2 * i + 2 * j + 2 * k + u + (s - s₃) else n - i - 2 * j - 2 * k - u

/-- Coordinate `3` at step `s` along the `p`-th chain of family $C_3$ (Table 3). -/
def chain3Coord3 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (1 + L + i)
  let s₃ := s₂ + (1 + L + p)
  if s ≤ s₂ then 2 * i + 4 * j + 2 * k + u
         else if s ≤ s₃ then 2 * i + 4 * j + 2 * k + u + (s - s₂)
         else n - i - 2 * j - 2 * k + p - u

/-- Coordinate `4` at step `s` along the `p`-th chain of family $C_3$ (Table 3). -/
def chain3Coord4 (n u i j k _p s : ℕ) : ℕ :=
  let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (1 + L + i)
  if s ≤ s₁ then 2 * i + 4 * j + 4 * k + 2 * u
         else if s ≤ s₂ then 2 * i + 4 * j + 4 * k + 2 * u + (s - s₁) else n - 2 * j

/-- The `s`-th element (`s : Fin (chain3Len n u i j k)`) along the `p`-th chain
(`p : Fin (2 * k + u + 1)`) of family $C_3$ in `YoungLattice 5 n`. -/
def chain3Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) : YoungLattice 5 n :=
  mkYL5 n (chain3Coord0 n u i j k p.val s.val) (chain3Coord1 n u i j k p.val s.val)
    (chain3Coord2 n u i j k p.val s.val) (chain3Coord3 n u i j k p.val s.val)
    (chain3Coord4 n u i j k p.val s.val)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain3Coord0, chain3Coord1, chain3Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain3Coord1, chain3Coord2, chain3Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain3Coord2, chain3Coord3, chain3Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain3Coord3, chain3Coord4, chain3Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain3Coord4, chain3Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain3Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Elem n u i j k hu h p s).rank =
      (6 * i + 14 * j + 8 * k + 4 * u) + p.val + s.val := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have := s.isLt
  simp only [chain3Elem, rank_mkYL5, chain3Coord0, chain3Coord1, chain3Coord2, chain3Coord3,
      chain3Coord4, chain3Len, Nat.add_sub_cancel_right] at *
  split_ifs <;> omega

private lemma chain3_point_case (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    ((chain3Elem n u i j k hu h p s).val 1 = i + 2 * j + p.val ∧
      (chain3Elem n u i j k hu h p s).val 2 < n - i - 2 * j - 2 * k - u) ∨
    ((chain3Elem n u i j k hu h p s).val 1 = i + 2 * j + p.val ∧
      (chain3Elem n u i j k hu h p s).val 3 = n - i - 2 * j - 2 * k + p.val - u) ∨
    ((chain3Elem n u i j k hu h p s).val 3 = n - i - 2 * j - 2 * k + p.val - u ∧
      (chain3Elem n u i j k hu h p s).val 2 = n - i - 2 * j - 2 * k - u) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hs := s.isLt
  simp only [chain3Elem, mkYL5_val_one, mkYL5_val_two, mkYL5_val_three,
    chain3Coord1, chain3Coord2, chain3Coord3, chain3Len, Nat.add_sub_cancel_right] at hs ⊢
  split_ifs <;> omega

private lemma chain3Grid_injective (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n) :
    Function.Injective fun p : Fin (2 * k + u + 1) × Fin (chain3Len n u i j k) ↦
      chain3Elem n u i j k hu h p.1 p.2 := by
  rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ heq
  have h1 := congrArg (fun a ↦ a.val 1) heq
  have h2 := congrArg (fun a ↦ a.val 2) heq
  have h3 := congrArg (fun a ↦ a.val 3) heq
  have hrk := congrArg YoungLattice.rank heq
  dsimp only at h1 h2 h3 hrk
  rw [rank_chain3Elem, rank_chain3Elem] at hrk
  have hc1 := chain3_point_case n u i j k hu h p₁ s₁
  have hc2 := chain3_point_case n u i j k hu h p₂ s₂
  have hp_eq : p₁.val = p₂.val := by
    rcases hc1 with h1' | h1' | h1' <;> rcases hc2 with h2' | h2' | h2' <;> omega
  exact Prod.ext (Fin.ext hp_eq) (Fin.ext (by dsimp only; omega))

private lemma chain3Grid_horiz_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k))
    (hs : s.val + 1 < chain3Len n u i j k) :
    chain3Elem n u i j k hu h p s ≤ chain3Elem n u i j k hu h p ⟨s.val + 1, hs⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain3Coord0, chain3Coord1, chain3Coord2, chain3Coord3, chain3Coord4,
        chain3Len, Nat.add_sub_cancel_right] at hs ⊢
      split_ifs <;> omega

private lemma chain3Grid_left_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain3Len n u i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d < 2 * k + u + 1) :
    chain3Elem n u i j k hu h ⟨r, by omega⟩ ⟨d, hd⟩ ≤
      chain3Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨d, hd⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q₁, hpk₁⟩ :=
    Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r < 2 * k + u + 1))
  obtain ⟨q₂, hpk₂⟩ :=
    Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r + 1 < 2 * k + u + 1))
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain3Coord0, chain3Coord1, chain3Coord2, chain3Coord3, chain3Coord4,
        Nat.add_sub_cancel_right]
      split_ifs <;> omega

private lemma chain3Grid_right_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain3Len n u i j k) (_hr1 : d ≤ r)
    (hr2 : r + 1 + d + 1 < 2 * k + u + 1) :
    chain3Elem n u i j k hu h ⟨r, by omega⟩ ⟨chain3Len n u i j k - 1 - d, by omega⟩ ≤
      chain3Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨chain3Len n u i j k - 1 - d, by omega⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q₁, hpk₁⟩ :=
    Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r < 2 * k + u + 1))
  obtain ⟨q₂, hpk₂⟩ :=
    Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp (by omega : r + 1 < 2 * k + u + 1))
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain3Coord0, chain3Coord1, chain3Coord2, chain3Coord3, chain3Coord4,
        chain3Len, Nat.add_sub_cancel_right] at hd ⊢
      split_ifs <;> omega

private lemma chain3Len_pos {n u i j k : ℕ} (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n) :
    0 < chain3Len n u i j k := by
  dsimp only [chain3Len]; omega

/-- The `(2 * k + u + 1) × chain3Len n u i j k` rectangular grid of parallel chains in $C_3$. -/
def chain3Grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n) :
    RectChainGrid 5 n (2 * k + u + 1) (chain3Len n u i j k) where
  posH := Nat.succ_pos (2 * k + u)
  posM := by exact chain3Len_pos hu h
  grid p s := chain3Elem n u i j k hu h p s
  injective := by exact chain3Grid_injective n u i j k hu h
  horiz_step p s hs := by exact chain3Grid_horiz_step n u i j k hu h p s hs
  left_vert_step d r hd hr1 hr2 := by exact chain3Grid_left_vert_step n u i j k hu h d r hd hr1 hr2
  right_vert_step d r hd hr1 hr2 := by
    exact chain3Grid_right_vert_step n u i j k hu h d r hd hr1 hr2
  rank_entry p s := by
    rw [rank_chain3Elem, rank_chain3Elem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain3Elem, rank_chain3Elem]
    simp only [chain3Len]
    omega

end Family3


/-! ### Equational unfolding API -/

/-- Unfolding lemma for `chain1Len`. -/
theorem chain1Len_def (n i j k : ℕ) :
    chain1Len n i j k =
    5 * n - 3 - 4 * i - 8 * j - 13 * k := rfl

/-- Unfolding lemma for `chain1Coord0`. -/
theorem chain1Coord0_def (n i j k p s : ℕ) :
    chain1Coord0 n i j k p s =
    let L := n - (2 + 2 * i + 2 * j + 3 * k); let s₁ := 1 + i + p
    let s₂ := s₁ + (1 + i + j); let s₃ := s₂ + (1 + i + k - p)
    let s₄ := s₃ + (1 + L + i + p); let s₅ := s₄ + (1 + L + i + j)
    let s₆ := s₅ + (1 + L + i + k - p); let s₇ := s₆ + L
    if s ≤ s₂ then p else if s ≤ s₃ then p + (s - s₂)
           else if s ≤ s₇ then 1 + i + k else 1 + i + k + (s - s₇) := rfl

/-- Unfolding lemma for `chain1Coord1`. -/
theorem chain1Coord1_def (n i j k p s : ℕ) :
    chain1Coord1 n i j k p s =
    let L := n - (2 + 2 * i + 2 * j + 3 * k); let s₁ := 1 + i + p
    let s₂ := s₁ + (1 + i + j); let s₃ := s₂ + (1 + i + k - p)
    let s₄ := s₃ + (1 + L + i + p); let s₅ := s₄ + (1 + L + i + j)
    let s₆ := s₅ + (1 + L + i + k - p)
    if s ≤ s₁ then k else if s ≤ s₂ then k + (s - s₁)
           else if s ≤ s₆ then 1 + i + j + k
           else if s ≤ s₆ + L then 1 + i + j + k + (s - s₆) else n - 1 - i - j - 2 * k := rfl

/-- Unfolding lemma for `chain1Coord2`. -/
theorem chain1Coord2_def (n i j k p s : ℕ) :
    chain1Coord2 n i j k p s =
    let L := n - (2 + 2 * i + 2 * j + 3 * k); let s₁ := 1 + i + p
    let s₂ := s₁ + (1 + i + j); let s₃ := s₂ + (1 + i + k - p)
    let s₄ := s₃ + (1 + L + i + p); let s₅ := s₄ + (1 + L + i + j)
    let s₆ := s₅ + (1 + L + i + k - p)
    if s ≤ s₁ then j + k + s else if s ≤ s₅ then 1 + i + j + k + p
           else if s ≤ s₆ then 1 + i + j + k + p + (s - s₅) else n - j - k := rfl

/-- Unfolding lemma for `chain1Coord3`. -/
theorem chain1Coord3_def (n i j k p s : ℕ) :
    chain1Coord3 n i j k p s =
    let L := n - (2 + 2 * i + 2 * j + 3 * k); let s₁ := 1 + i + p
    let s₂ := s₁ + (1 + i + j); let s₃ := s₂ + (1 + i + k - p)
    let s₄ := s₃ + (1 + L + i + p); let s₅ := s₄ + (1 + L + i + j)
    if s ≤ s₄ then 1 + i + j + 2 * k
           else if s ≤ s₅ then 1 + i + j + 2 * k + (s - s₄) else n - k := rfl

/-- Unfolding lemma for `chain1Coord4`. -/
theorem chain1Coord4_def (n i j k p s : ℕ) :
    chain1Coord4 n i j k p s =
    let L := n - (2 + 2 * i + 2 * j + 3 * k); let s₁ := 1 + i + p
    let s₂ := s₁ + (1 + i + j); let s₃ := s₂ + (1 + i + k - p)
    let s₄ := s₃ + (1 + L + i + p)
    if s ≤ s₃ then 1 + i + 2 * j + 2 * k
           else if s ≤ s₄ then 1 + i + 2 * j + 2 * k + (s - s₃) else n - k + p := rfl

/-- Unfolding lemma for `chain2Len`. -/
theorem chain2Len_def (n i j k : ℕ) :
    chain2Len n i j k =
    5 * n - 5 - 4 * i - 8 * j - 13 * k := rfl

/-- Unfolding lemma for `chain2Coord0`. -/
theorem chain2Coord0_def (n i j k r s : ℕ) :
    chain2Coord0 n i j k r s =
    let L := n - (3 + 2 * i + 2 * j + 3 * k); let s₁ := L
    let s₂ := s₁ + (1 + L); let s₃ := s₂ + (2 + L + i + r)
    let s₄ := s₃ + (2 + L + i + j); let s₅ := s₄ + (2 + L + i + (k - r))
    if s ≤ s₄ then r else if s ≤ s₅ then r + (s - s₄) else n - 1 - i - 2 * j - 2 * k := rfl

/-- Unfolding lemma for `chain2Coord1`. -/
theorem chain2Coord1_def (n i j k r s : ℕ) :
    chain2Coord1 n i j k r s =
    let L := n - (3 + 2 * i + 2 * j + 3 * k); let s₁ := L
    let s₂ := s₁ + (1 + L); let s₃ := s₂ + (2 + L + i + r)
    let s₄ := s₃ + (2 + L + i + j)
    if s ≤ s₃ then k else if s ≤ s₄ then k + (s - s₃) else n - 1 - i - j - 2 * k := rfl

/-- Unfolding lemma for `chain2Coord2`. -/
theorem chain2Coord2_def (n i j k r s : ℕ) :
    chain2Coord2 n i j k r s =
    let L := n - (3 + 2 * i + 2 * j + 3 * k); let s₁ := L
    let s₂ := s₁ + (1 + L); let s₃ := s₂ + (2 + L + i + r)
    let s₄ := s₃ + (2 + L + i + j); let s₅ := s₄ + (2 + L + i + (k - r))
    let s₆ := s₅ + (1 + i + r); let s₇ := s₆ + (1 + i + j)
    if s ≤ s₂ then j + k else if s ≤ s₃ then j + k + (s - s₂)
           else if s ≤ s₇ then n - 1 - i - j - 2 * k + r
           else n - 1 - i - j - 2 * k + r + (s - s₇) := rfl

/-- Unfolding lemma for `chain2Coord3`. -/
theorem chain2Coord3_def (n i j k r s : ℕ) :
    chain2Coord3 n i j k r s =
    let L := n - (3 + 2 * i + 2 * j + 3 * k); let s₁ := L
    let s₂ := s₁ + (1 + L); let s₃ := s₂ + (2 + L + i + r)
    let s₄ := s₃ + (2 + L + i + j); let s₅ := s₄ + (2 + L + i + (k - r))
    let s₆ := s₅ + (1 + i + r); let s₇ := s₆ + (1 + i + j)
    if s ≤ s₁ then 1 + i + j + 2 * k else if s ≤ s₂ then 1 + i + j + 2 * k + (s - s₁)
           else if s ≤ s₆ then n - 1 - i - j - k
           else if s ≤ s₇ then n - 1 - i - j - k + (s - s₆) else n - k := rfl

/-- Unfolding lemma for `chain2Coord4`. -/
theorem chain2Coord4_def (n i j k r s : ℕ) :
    chain2Coord4 n i j k r s =
    let L := n - (3 + 2 * i + 2 * j + 3 * k); let s₁ := L
    let s₂ := s₁ + (1 + L); let s₃ := s₂ + (2 + L + i + r)
    let s₄ := s₃ + (2 + L + i + j); let s₅ := s₄ + (2 + L + i + (k - r))
    let s₆ := s₅ + (1 + i + r)
    if s ≤ s₁ then 2 + i + 2 * j + 2 * k + s else if s ≤ s₅ then n - 1 - i - k
           else if s ≤ s₆ then n - 1 - i - k + (s - s₅) else n - k + r := rfl

/-- Unfolding lemma for `chain3Len`. -/
theorem chain3Len_def (n u i j k : ℕ) :
    chain3Len n u i j k =
    5 * n + 1 - 12 * i - 28 * j - 18 * k - 9 * u := rfl

/-- Unfolding lemma for `chain3Coord0`. -/
theorem chain3Coord0_def (n u i j k p s : ℕ) :
    chain3Coord0 n u i j k p s =
    let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (1 + L + i); let s₃ := s₂ + (1 + L + p)
    let s₄ := s₃ + (1 + L + 2 * j); let s₅ := s₄ + (1 + L + (2 * k + u - p))
    if s ≤ s₁ then 2 * j + (s + 1) / 2
           else if s ≤ s₅ then i + 2 * j else i + 2 * j + (s - s₅) := rfl

/-- Unfolding lemma for `chain3Coord1`. -/
theorem chain3Coord1_def (n u i j k p s : ℕ) :
    chain3Coord1 n u i j k p s =
    let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (1 + L + i); let s₃ := s₂ + (1 + L + p)
    let s₄ := s₃ + (1 + L + 2 * j); let s₅ := s₄ + (1 + L + (2 * k + u - p))
    if s ≤ s₄ then i + 2 * j + p
           else if s ≤ s₅ then i + 2 * j + p + (s - s₄) else n - 2 * i - 4 * j - 2 * k - u := rfl

/-- Unfolding lemma for `chain3Coord2`. -/
theorem chain3Coord2_def (n u i j k p s : ℕ) :
    chain3Coord2 n u i j k p s =
    let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (1 + L + i); let s₃ := s₂ + (1 + L + p)
    let s₄ := s₃ + (1 + L + 2 * j)
    if s ≤ s₁ then i + 2 * j + 2 * k + u + s / 2
           else if s ≤ s₃ then 2 * i + 2 * j + 2 * k + u
           else if s ≤ s₄ then 2 * i + 2 * j + 2 * k + u + (s - s₃) else n - i - 2 * j - 2 * k - u
    := rfl

/-- Unfolding lemma for `chain3Coord3`. -/
theorem chain3Coord3_def (n u i j k p s : ℕ) :
    chain3Coord3 n u i j k p s =
    let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (1 + L + i); let s₃ := s₂ + (1 + L + p)
    if s ≤ s₂ then 2 * i + 4 * j + 2 * k + u
           else if s ≤ s₃ then 2 * i + 4 * j + 2 * k + u + (s - s₂)
           else n - i - 2 * j - 2 * k + p - u := rfl

/-- Unfolding lemma for `chain3Coord4`. -/
theorem chain3Coord4_def (n u i j k p s : ℕ) :
    chain3Coord4 n u i j k p s =
    let L := n - (2 * u + 1 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (1 + L + i)
    if s ≤ s₁ then 2 * i + 4 * j + 4 * k + 2 * u
           else if s ≤ s₂ then 2 * i + 4 * j + 4 * k + 2 * u + (s - s₁) else n - 2 * j := rfl

/-- Coordinate evaluations of `chain1Elem`. -/
theorem chain1Elem_val_zero (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Elem n i j k h p s).val 0 = chain1Coord0 n i j k p.val s.val := rfl

theorem chain1Elem_val_one (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Elem n i j k h p s).val 1 = chain1Coord1 n i j k p.val s.val := rfl

theorem chain1Elem_val_two (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Elem n i j k h p s).val 2 = chain1Coord2 n i j k p.val s.val := rfl

theorem chain1Elem_val_three (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Elem n i j k h p s).val 3 = chain1Coord3 n i j k p.val s.val := rfl

theorem chain1Elem_val_four (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Elem n i j k h p s).val 4 = chain1Coord4 n i j k p.val s.val := rfl

/-- Grid evaluation of `chain1Grid`. -/
theorem chain1Grid_grid (n i j k : ℕ) (h : 2 + 2 * i + 2 * j + 3 * k ≤ n)
    (p : Fin (k + 1)) (s : Fin (chain1Len n i j k)) :
    (chain1Grid n i j k h).grid p s = chain1Elem n i j k h p s := rfl

/-- Coordinate evaluations of `chain2Elem`. -/
theorem chain2Elem_val_zero (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Elem n i j k h r s).val 0 = chain2Coord0 n i j k r.val s.val := rfl

theorem chain2Elem_val_one (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Elem n i j k h r s).val 1 = chain2Coord1 n i j k r.val s.val := rfl

theorem chain2Elem_val_two (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Elem n i j k h r s).val 2 = chain2Coord2 n i j k r.val s.val := rfl

theorem chain2Elem_val_three (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Elem n i j k h r s).val 3 = chain2Coord3 n i j k r.val s.val := rfl

theorem chain2Elem_val_four (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Elem n i j k h r s).val 4 = chain2Coord4 n i j k r.val s.val := rfl

/-- Grid evaluation of `chain2Grid`. -/
theorem chain2Grid_grid (n i j k : ℕ) (h : 3 + 2 * i + 2 * j + 3 * k ≤ n)
    (r : Fin (k + 1)) (s : Fin (chain2Len n i j k)) :
    (chain2Grid n i j k h).grid r s = chain2Elem n i j k h r s := rfl

/-- Coordinate evaluations of `chain3Elem`. -/
theorem chain3Elem_val_zero (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Elem n u i j k hu h p s).val 0 = chain3Coord0 n u i j k p.val s.val := rfl

theorem chain3Elem_val_one (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Elem n u i j k hu h p s).val 1 = chain3Coord1 n u i j k p.val s.val := rfl

theorem chain3Elem_val_two (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Elem n u i j k hu h p s).val 2 = chain3Coord2 n u i j k p.val s.val := rfl

theorem chain3Elem_val_three (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Elem n u i j k hu h p s).val 3 = chain3Coord3 n u i j k p.val s.val := rfl

theorem chain3Elem_val_four (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Elem n u i j k hu h p s).val 4 = chain3Coord4 n u i j k p.val s.val := rfl

/-- Grid evaluation of `chain3Grid`. -/
theorem chain3Grid_grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 1 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain3Len n u i j k)) :
    (chain3Grid n u i j k hu h).grid p s = chain3Elem n u i j k hu h p s := rfl

end Papers.arxiv_2212_02700
