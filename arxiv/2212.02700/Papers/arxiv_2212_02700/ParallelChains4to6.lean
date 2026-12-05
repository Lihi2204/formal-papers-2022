module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.ParallelChains1to3

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Parallel Chain Families $C_4, C_5, C_6$ and Their Chain Rectangles in $L(5, n)$

This module formalizes Tables 4–6 (Section 2) and the corresponding rectangular grids (Section 3)
of `arXiv:2212.02700`:

- **Families $C_4, C_5, C_6$** (`chain4Elem`..`chain6Elem`, `chain4Grid`..`chain6Grid`):
  parameterized by `(u, i, j, k)` with `u ≤ 1` and `2 * u + c₀ + 6 * j + 4 * k + 3 * i ≤ n`
  (`c₀ ∈ {4, 4, 7}`), including the alternating-coordinate zigzag segments of lengths `2 * i`
  (in $C_4$) and `2 * i + 1` (in $C_5, C_6$) as well as the boundary case
  `2 * u + 7 + 6 * j + 4 * k + 3 * i = n` of Table 6, forming `(2 * k + u + 1) × M` rectangles
  indexed by `p ∈ Fin (2 * k + u + 1)`.

## Main declarations

- `Papers.arxiv_2212_02700.chain4Len`, `Papers.arxiv_2212_02700.chain4Elem`,
  `Papers.arxiv_2212_02700.chain4Grid`.
- `Papers.arxiv_2212_02700.chain5Len`, `Papers.arxiv_2212_02700.chain5Elem`,
  `Papers.arxiv_2212_02700.chain5Grid`.
- `Papers.arxiv_2212_02700.chain6Len`, `Papers.arxiv_2212_02700.chain6Elem`,
  `Papers.arxiv_2212_02700.chain6Grid`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Sections 2–3,
Tables 4–6 and Figures 1–2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_02700

/-! ### Parallel chain family $C_4$ (Table 4) -/

section Family4

/-- Length of each parallel chain in family $C_4$ for parameters `(n, u, i, j, k)`. -/
def chain4Len (n u i j k : ℕ) : ℕ :=
  5 * n - 15 - 12 * i - 28 * j - 18 * k - 9 * u

/-- Coordinate `0` at step `s` along the `p`-th chain of family $C_4$ (Table 4). -/
def chain4Coord0 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (L + i)
  let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (2 + L + 2 * j)
  let s₅ := s₄ + (1 + L + (2 * k + u - p))
  if s ≤ s₁ then 1 + 2 * j + s / 2
         else if s ≤ s₅ then 1 + i + 2 * j else 1 + i + 2 * j + (s - s₅)

/-- Coordinate `1` at step `s` along the `p`-th chain of family $C_4$ (Table 4). -/
def chain4Coord1 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (L + i)
  let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (2 + L + 2 * j)
  let s₅ := s₄ + (1 + L + (2 * k + u - p))
  if s ≤ s₄ then 1 + i + 2 * j + p
         else if s ≤ s₅ then 1 + i + 2 * j + p + (s - s₄) else n - 2 - 2 * i - 4 * j - 2 * k - u

/-- Coordinate `2` at step `s` along the `p`-th chain of family $C_4$ (Table 4). -/
def chain4Coord2 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (L + i)
  let s₃ := s₂ + (1 + L + p)
  let s₄ := s₃ + (2 + L + 2 * j)
  if s ≤ s₁ then 1 + i + 2 * j + 2 * k + u + (s + 1) / 2
         else if s ≤ s₃ then 1 + 2 * i + 2 * j + 2 * k + u
         else if s ≤ s₄ then 1 + 2 * i + 2 * j + 2 * k + u + (s - s₃)
         else n - 1 - i - 2 * j - 2 * k - u

/-- Coordinate `3` at step `s` along the `p`-th chain of family $C_4$ (Table 4). -/
def chain4Coord3 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (L + i)
  let s₃ := s₂ + (1 + L + p)
  if s ≤ s₂ then 2 + 2 * i + 4 * j + 2 * k + u
         else if s ≤ s₃ then 2 + 2 * i + 4 * j + 2 * k + u + (s - s₂)
         else n - 1 - i - 2 * j - 2 * k + p - u

/-- Coordinate `4` at step `s` along the `p`-th chain of family $C_4$ (Table 4). -/
def chain4Coord4 (n u i j k _p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := 2 * i
  let s₂ := s₁ + (L + i)
  if s ≤ s₁ then 3 + 2 * i + 4 * j + 4 * k + 2 * u
         else if s ≤ s₂ then 3 + 2 * i + 4 * j + 4 * k + 2 * u + (s - s₁) else n - 1 - 2 * j

/-- The `s`-th element (`s : Fin (chain4Len n u i j k)`) along the `p`-th chain
(`p : Fin (2 * k + u + 1)`) of family $C_4$ in `YoungLattice 5 n`. -/
def chain4Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) : YoungLattice 5 n :=
  mkYL5 n (chain4Coord0 n u i j k p.val s.val) (chain4Coord1 n u i j k p.val s.val)
    (chain4Coord2 n u i j k p.val s.val) (chain4Coord3 n u i j k p.val s.val)
    (chain4Coord4 n u i j k p.val s.val)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain4Coord0, chain4Coord1, chain4Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain4Coord1, chain4Coord2, chain4Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain4Coord2, chain4Coord3, chain4Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain4Coord3, chain4Coord4, chain4Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain4Coord4, chain4Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain4Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Elem n u i j k hu h p s).rank =
      (8 + 6 * i + 14 * j + 8 * k + 4 * u) + p.val + s.val := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hs := s.isLt
  simp only [chain4Elem, rank_mkYL5, chain4Coord0, chain4Coord1, chain4Coord2, chain4Coord3,
      chain4Coord4, chain4Len, Nat.add_sub_cancel_right] at hs ⊢
  by_cases h1 : s.val ≤ 2 * i
  · split_ifs <;> omega
  · by_cases h2 : s.val ≤ 2 * i + (L + i)
    · split_ifs <;> omega
    · by_cases h3 : s.val ≤ 2 * i + (L + i) + (1 + L + p.val)
      · split_ifs <;> omega
      · by_cases h4 : s.val ≤ 2 * i + (L + i) + (1 + L + p.val) + (2 + L + 2 * j)
        · split_ifs <;> omega
        · by_cases h5 : s.val ≤ 2 * i + (L + i) + (1 + L + p.val) + (2 + L + 2 * j) +
              (1 + L + (2 * k + u - p.val))
          · split_ifs <;> omega
          · split_ifs <;> omega

private lemma chain4_point_case (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    ((chain4Elem n u i j k hu h p s).val 2 < n - 1 - i - 2 * j - 2 * k - u ∧
      (chain4Elem n u i j k hu h p s).val 1 = 1 + i + 2 * j + p.val) ∨
    (n - 1 - i - 2 * j - 2 * k - u ≤ (chain4Elem n u i j k hu h p s).val 2 ∧
      (chain4Elem n u i j k hu h p s).val 3 = n - 1 - i - 2 * j - 2 * k + p.val - u) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hs := s.isLt
  simp only [chain4Elem, mkYL5_val_one, mkYL5_val_two, mkYL5_val_three,
    chain4Coord1, chain4Coord2, chain4Coord3, chain4Len, Nat.add_sub_cancel_right] at hs ⊢
  by_cases h1 : s.val < 2 * i + (L + i) + (1 + L + p.val) + (2 + L + 2 * j)
  · left; split_ifs <;> omega
  · right; split_ifs <;> omega

private lemma grid_injective_of_two_cases {n H M : ℕ}
    (f : Fin H → Fin M → YoungLattice 5 n) {base c₁ c₂ : ℕ}
    (hrank : ∀ p s, (f p s).rank = base + p.val + s.val)
    (hcase : ∀ p s,
      ((f p s).val 2 < c₂ ∧ (f p s).val 1 = c₁ + p.val) ∨
      (c₂ ≤ (f p s).val 2 ∧
        ∀ p' s', c₂ ≤ (f p' s').val 2 → (f p s).val 3 = (f p' s').val 3 → p.val = p'.val)) :
    Function.Injective fun x : Fin H × Fin M ↦ f x.1 x.2 := by
  rintro ⟨p₁, s₁⟩ ⟨p₂, s₂⟩ heq
  have h1 := congrArg (fun a ↦ a.val 1) heq
  have h2 := congrArg (fun a ↦ a.val 2) heq
  have h3 := congrArg (fun a ↦ a.val 3) heq
  have hrk := congrArg YoungLattice.rank heq
  dsimp only at h1 h2 h3 hrk
  rw [hrank, hrank] at hrk
  have hc1 := hcase p₁ s₁
  have hc2 := hcase p₂ s₂
  have hp_eq : p₁.val = p₂.val := by
    rcases hc1 with ⟨h21, h11⟩ | ⟨h21, h31⟩ <;> rcases hc2 with ⟨h22, h12⟩ | ⟨h22, _⟩
    · omega
    · omega
    · omega
    · exact h31 p₂ s₂ h22 h3
  exact Prod.ext (Fin.ext hp_eq) (Fin.ext (by dsimp only; omega))

private lemma chain4Grid_injective (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n) :
    Function.Injective fun p : Fin (2 * k + u + 1) × Fin (chain4Len n u i j k) ↦
      chain4Elem n u i j k hu h p.1 p.2 :=
  grid_injective_of_two_cases (chain4Elem n u i j k hu h) (c₁ := 1 + i + 2 * j)
    (c₂ := n - 1 - i - 2 * j - 2 * k - u)
    (rank_chain4Elem n u i j k hu h) fun p s ↦ by
      rcases chain4_point_case n u i j k hu h p s with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ⟨h2.1, fun p' s' hc2' heq3 ↦ ?_⟩
        rcases chain4_point_case n u i j k hu h p' s' with h1' | h2' <;> omega

private lemma chain4Grid_horiz_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k))
    (hs : s.val + 1 < chain4Len n u i j k) :
    chain4Elem n u i j k hu h p s ≤ chain4Elem n u i j k hu h p ⟨s.val + 1, hs⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain4Coord0, chain4Coord1, chain4Coord2, chain4Coord3, chain4Coord4,
        chain4Len, Nat.add_sub_cancel_right] at hs ⊢
      split_ifs <;> omega

private lemma chain4Grid_left_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain4Len n u i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d < 2 * k + u + 1) :
    chain4Elem n u i j k hu h ⟨r, by omega⟩ ⟨d, hd⟩ ≤
      chain4Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨d, hd⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain4Coord0, chain4Coord1, chain4Coord2, chain4Coord3, chain4Coord4,
        Nat.add_sub_cancel_right]
      split_ifs <;> omega

private lemma chain4Grid_right_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain4Len n u i j k) (_hr1 : d ≤ r)
    (hr2 : r + 1 + d + 1 < 2 * k + u + 1) :
    chain4Elem n u i j k hu h ⟨r, by omega⟩ ⟨chain4Len n u i j k - 1 - d, by omega⟩ ≤
      chain4Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨chain4Len n u i j k - 1 - d, by omega⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain4Coord0, chain4Coord1, chain4Coord2, chain4Coord3, chain4Coord4,
        chain4Len, Nat.add_sub_cancel_right] at hd ⊢
      split_ifs <;> omega

private lemma chain4Len_pos {n u i j k : ℕ} (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n) :
    0 < chain4Len n u i j k := by
  dsimp only [chain4Len]; omega

/-- The `(2 * k + u + 1) × chain4Len n u i j k` rectangular grid of parallel chains in $C_4$. -/
def chain4Grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n) :
    RectChainGrid 5 n (2 * k + u + 1) (chain4Len n u i j k) where
  posH := Nat.succ_pos (2 * k + u)
  posM := by exact chain4Len_pos hu h
  grid p s := chain4Elem n u i j k hu h p s
  injective := by exact chain4Grid_injective n u i j k hu h
  horiz_step p s hs := by exact chain4Grid_horiz_step n u i j k hu h p s hs
  left_vert_step d r hd hr1 hr2 := by exact chain4Grid_left_vert_step n u i j k hu h d r hd hr1 hr2
  right_vert_step d r hd hr1 hr2 := by
    exact chain4Grid_right_vert_step n u i j k hu h d r hd hr1 hr2
  rank_entry p s := by
    rw [rank_chain4Elem, rank_chain4Elem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain4Elem, rank_chain4Elem]
    simp only [chain4Len]
    omega

end Family4

/-! ### Parallel chain family $C_5$ (Table 5) -/

section Family5

/-- Length of each parallel chain in family $C_5$ for parameters `(n, u, i, j, k)`. -/
def chain5Len (n u i j k : ℕ) : ℕ :=
  5 * n - 13 - 12 * i - 28 * j - 18 * k - 9 * u

/-- Coordinate `0` at step `s` along the `p`-th chain of family $C_5$ (Table 5). -/
def chain5Coord0 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (1 + L + p)
  let s₃ := s₂ + (1 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  let s₅ := s₄ + (2 + L + i)
  if s ≤ s₄ then 2 * j else if s ≤ s₅ then 2 * j + (s - s₄)
         else n - 2 - 2 * i - 4 * j - 4 * k - 2 * u

/-- Coordinate `1` at step `s` along the `p`-th chain of family $C_5$ (Table 5). -/
def chain5Coord1 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (1 + L + p)
  let s₃ := s₂ + (1 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  if s ≤ s₃ then 1 + i + 2 * j + p else if s ≤ s₄ then 1 + i + 2 * j + p + (s - s₃)
         else n - 2 - 2 * i - 4 * j - 2 * k - u

/-- Coordinate `2` at step `s` along the `p`-th chain of family $C_5$ (Table 5). -/
def chain5Coord2 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (1 + L + p)
  let s₃ := s₂ + (1 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  let s₅ := s₄ + (2 + L + i)
  if s ≤ s₂ then 1 + i + 2 * j + 2 * k + u
         else if s ≤ s₃ then 1 + i + 2 * j + 2 * k + u + (s - s₂)
         else if s ≤ s₅ then n - 2 - 2 * i - 2 * j - 2 * k - u
         else n - 2 - 2 * i - 2 * j - 2 * k - u + (s - s₅ + 1) / 2

/-- Coordinate `3` at step `s` along the `p`-th chain of family $C_5$ (Table 5). -/
def chain5Coord3 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (1 + L + p)
  if s ≤ s₁ then 2 + 2 * i + 4 * j + 2 * k + u
         else if s ≤ s₂ then 2 + 2 * i + 4 * j + 2 * k + u + (s - s₁)
         else n - 1 - i - 2 * j - 2 * k + p - u

/-- Coordinate `4` at step `s` along the `p`-th chain of family $C_5$ (Table 5). -/
def chain5Coord4 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (1 + L + p)
  let s₃ := s₂ + (1 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  let s₅ := s₄ + (2 + L + i)
  if s ≤ s₁ then 3 + 2 * i + 4 * j + 4 * k + 2 * u + s
         else if s ≤ s₅ then n - 1 - i - 2 * j
         else n - 1 - i - 2 * j + (s - s₅) / 2

/-- The `s`-th element (`s : Fin (chain5Len n u i j k)`) along the `p`-th chain
(`p : Fin (2 * k + u + 1)`) of family $C_5$ in `YoungLattice 5 n`. -/
def chain5Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) : YoungLattice 5 n :=
  mkYL5 n (chain5Coord0 n u i j k p.val s.val) (chain5Coord1 n u i j k p.val s.val)
    (chain5Coord2 n u i j k p.val s.val) (chain5Coord3 n u i j k p.val s.val)
    (chain5Coord4 n u i j k p.val s.val)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain5Coord0, chain5Coord1, chain5Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain5Coord1, chain5Coord2, chain5Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain5Coord2, chain5Coord3, chain5Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain5Coord3, chain5Coord4, chain5Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain5Coord4, chain5Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain5Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Elem n u i j k hu h p s).rank =
      (7 + 6 * i + 14 * j + 8 * k + 4 * u) + p.val + s.val := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hq : 2 * k + u - p.val = q := by omega
  have hs := s.isLt
  simp only [chain5Elem, rank_mkYL5, chain5Coord0, chain5Coord1, chain5Coord2, chain5Coord3,
      chain5Coord4, chain5Len, Nat.add_sub_cancel_right, hq] at hs ⊢
  by_cases h1 : s.val ≤ L
  · split_ifs <;> omega
  · by_cases h2 : s.val ≤ L + (1 + L + p.val)
    · split_ifs <;> omega
    · by_cases h3 : s.val ≤ L + (1 + L + p.val) + (1 + L + 2 * j)
      · split_ifs <;> omega
      · by_cases h4 : s.val ≤ L + (1 + L + p.val) + (1 + L + 2 * j) + (1 + L + q)
        · split_ifs <;> omega
        · by_cases h5 : s.val ≤ L + (1 + L + p.val) + (1 + L + 2 * j) + (1 + L + q) +
              (2 + L + i)
          · split_ifs <;> omega
          · split_ifs <;> omega

private lemma chain5_point_case (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    ((chain5Elem n u i j k hu h p s).val 2 < n - 2 - 2 * i - 2 * j - 2 * k - u ∧
      (chain5Elem n u i j k hu h p s).val 1 = 1 + i + 2 * j + p.val) ∨
    (n - 2 - 2 * i - 2 * j - 2 * k - u ≤ (chain5Elem n u i j k hu h p s).val 2 ∧
      (chain5Elem n u i j k hu h p s).val 3 = n - 1 - i - 2 * j - 2 * k + p.val - u) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hs := s.isLt
  simp only [chain5Elem, mkYL5_val_one, mkYL5_val_two, mkYL5_val_three,
    chain5Coord1, chain5Coord2, chain5Coord3, chain5Len, Nat.add_sub_cancel_right] at hs ⊢
  by_cases h1 : s.val < L + (1 + L + p.val) + (1 + L + 2 * j)
  · left; split_ifs <;> omega
  · right; split_ifs <;> omega

private lemma chain5Grid_injective (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n) :
    Function.Injective fun p : Fin (2 * k + u + 1) × Fin (chain5Len n u i j k) ↦
      chain5Elem n u i j k hu h p.1 p.2 :=
  grid_injective_of_two_cases (chain5Elem n u i j k hu h) (c₁ := 1 + i + 2 * j)
    (c₂ := n - 2 - 2 * i - 2 * j - 2 * k - u)
    (rank_chain5Elem n u i j k hu h) fun p s ↦ by
      rcases chain5_point_case n u i j k hu h p s with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ⟨h2.1, fun p' s' hc2' heq3 ↦ ?_⟩
        rcases chain5_point_case n u i j k hu h p' s' with h1' | h2' <;> omega

private lemma chain5Grid_horiz_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k))
    (hs : s.val + 1 < chain5Len n u i j k) :
    chain5Elem n u i j k hu h p s ≤ chain5Elem n u i j k hu h p ⟨s.val + 1, hs⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain5Coord0, chain5Coord1, chain5Coord2, chain5Coord3, chain5Coord4,
        chain5Len, Nat.add_sub_cancel_right] at hs ⊢
      split_ifs <;> omega

private lemma chain5Grid_left_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain5Len n u i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d < 2 * k + u + 1) :
    chain5Elem n u i j k hu h ⟨r, by omega⟩ ⟨d, hd⟩ ≤
      chain5Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨d, hd⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain5Coord0, chain5Coord1, chain5Coord2, chain5Coord3, chain5Coord4,
        Nat.add_sub_cancel_right]
      split_ifs <;> omega

private lemma chain5Grid_right_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain5Len n u i j k) (_hr1 : d ≤ r)
    (hr2 : r + 1 + d + 1 < 2 * k + u + 1) :
    chain5Elem n u i j k hu h ⟨r, by omega⟩ ⟨chain5Len n u i j k - 1 - d, by omega⟩ ≤
      chain5Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨chain5Len n u i j k - 1 - d, by omega⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain5Coord0, chain5Coord1, chain5Coord2, chain5Coord3, chain5Coord4,
        chain5Len, Nat.add_sub_cancel_right] at hd ⊢
      split_ifs <;> omega

private lemma chain5Len_pos {n u i j k : ℕ} (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n) :
    0 < chain5Len n u i j k := by
  dsimp only [chain5Len]; omega

/-- The `(2 * k + u + 1) × chain5Len n u i j k` rectangular grid of parallel chains in $C_5$. -/
def chain5Grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n) :
    RectChainGrid 5 n (2 * k + u + 1) (chain5Len n u i j k) where
  posH := Nat.succ_pos (2 * k + u)
  posM := by exact chain5Len_pos hu h
  grid p s := chain5Elem n u i j k hu h p s
  injective := by exact chain5Grid_injective n u i j k hu h
  horiz_step p s hs := by exact chain5Grid_horiz_step n u i j k hu h p s hs
  left_vert_step d r hd hr1 hr2 := by exact chain5Grid_left_vert_step n u i j k hu h d r hd hr1 hr2
  right_vert_step d r hd hr1 hr2 := by
    exact chain5Grid_right_vert_step n u i j k hu h d r hd hr1 hr2
  rank_entry p s := by
    rw [rank_chain5Elem, rank_chain5Elem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain5Elem, rank_chain5Elem]
    simp only [chain5Len]
    omega

end Family5

/-! ### Parallel chain family $C_6$ (Table 6) -/

section Family6

/-- Length of each parallel chain in family $C_6$ for parameters `(n, u, i, j, k)`. -/
def chain6Len (n u i j k : ℕ) : ℕ :=
  5 * n - 29 - 12 * i - 28 * j - 18 * k - 9 * u

/-- Coordinate `0` at step `s` along the `p`-th chain of family $C_6$ (Table 6),
covering both the generic regime `2 * u + 7 + 6 * j + 4 * k + 3 * i < n` and the shaded-row
boundary regime `2 * u + 7 + 6 * j + 4 * k + 3 * i = n` (`L = 0`). -/
def chain6Coord0 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (L + p)
  let s₃ := s₂ + (2 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  let s₅ := s₄ + (1 + L + i)
  if s ≤ s₄ then 1 + 2 * j else if s ≤ s₅ then 1 + 2 * j + (s - s₄)
         else n - 5 - 2 * i - 4 * j - 4 * k - 2 * u

/-- Coordinate `1` at step `s` along the `p`-th chain of family $C_6$ (Table 6). -/
def chain6Coord1 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (L + p)
  let s₃ := s₂ + (2 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  if s ≤ s₃ then 2 + i + 2 * j + p else if s ≤ s₄ then 2 + i + 2 * j + p + (s - s₃)
         else n - 4 - 2 * i - 4 * j - 2 * k - u

/-- Coordinate `2` at step `s` along the `p`-th chain of family $C_6$ (Table 6). -/
def chain6Coord2 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (L + p)
  let s₃ := s₂ + (2 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  let s₅ := s₄ + (1 + L + i)
  if s ≤ s₂ then 2 + i + 2 * j + 2 * k + u
         else if s ≤ s₃ then 2 + i + 2 * j + 2 * k + u + (s - s₂)
         else if s ≤ s₅ then n - 3 - 2 * i - 2 * j - 2 * k - u
         else n - 3 - 2 * i - 2 * j - 2 * k - u + (s - s₅) / 2

/-- Coordinate `3` at step `s` along the `p`-th chain of family $C_6$ (Table 6). -/
def chain6Coord3 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (L + p)
  if s < s₁ then 4 + 2 * i + 4 * j + 2 * k + u
         else if s ≤ s₂ then 5 + 2 * i + 4 * j + 2 * k + u + (s - s₁)
         else n - 2 - i - 2 * j - 2 * k + p - u

/-- Coordinate `4` at step `s` along the `p`-th chain of family $C_6$ (Table 6). -/
def chain6Coord4 (n u i j k p s : ℕ) : ℕ :=
  let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i)
  let s₁ := L
  let s₂ := s₁ + (L + p)
  let s₃ := s₂ + (2 + L + 2 * j)
  let s₄ := s₃ + (1 + L + (2 * k + u - p))
  let s₅ := s₄ + (1 + L + i)
  if s < s₁ then 6 + 2 * i + 4 * j + 4 * k + 2 * u + s
         else if s ≤ s₅ then n - 2 - i - 2 * j
         else n - 2 - i - 2 * j + (s - s₅ + 1) / 2

/-- The `s`-th element (`s : Fin (chain6Len n u i j k)`) along the `p`-th chain
(`p : Fin (2 * k + u + 1)`) of family $C_6$ in `YoungLattice 5 n`. -/
def chain6Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) : YoungLattice 5 n :=
  mkYL5 n (chain6Coord0 n u i j k p.val s.val) (chain6Coord1 n u i j k p.val s.val)
    (chain6Coord2 n u i j k p.val s.val) (chain6Coord3 n u i j k p.val s.val)
    (chain6Coord4 n u i j k p.val s.val)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain6Coord0, chain6Coord1, chain6Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain6Coord1, chain6Coord2, chain6Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain6Coord2, chain6Coord3, chain6Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain6Coord3, chain6Coord4, chain6Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)
    (by obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
        have := s.isLt
        simp only [chain6Coord4, chain6Len, Nat.add_sub_cancel_right] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain6Elem (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Elem n u i j k hu h p s).rank =
      (15 + 6 * i + 14 * j + 8 * k + 4 * u) + p.val + s.val := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hq : 2 * k + u - p.val = q := by omega
  have hs := s.isLt
  simp only [chain6Elem, rank_mkYL5, chain6Coord0, chain6Coord1, chain6Coord2, chain6Coord3,
      chain6Coord4, chain6Len, Nat.add_sub_cancel_right, hq] at hs ⊢
  by_cases h1 : s.val < L
  · split_ifs <;> omega
  · by_cases h2 : s.val ≤ L + (L + p.val)
    · split_ifs <;> omega
    · by_cases h3 : s.val ≤ L + (L + p.val) + (2 + L + 2 * j)
      · split_ifs <;> omega
      · by_cases h4 : s.val ≤ L + (L + p.val) + (2 + L + 2 * j) + (1 + L + q)
        · split_ifs <;> omega
        · by_cases h5 : s.val ≤ L + (L + p.val) + (2 + L + 2 * j) + (1 + L + q) +
              (1 + L + i)
          · split_ifs <;> omega
          · split_ifs <;> omega

private lemma chain6_point_case (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    ((chain6Elem n u i j k hu h p s).val 2 < n - 3 - 2 * i - 2 * j - 2 * k - u ∧
      (chain6Elem n u i j k hu h p s).val 1 = 2 + i + 2 * j + p.val) ∨
    (n - 3 - 2 * i - 2 * j - 2 * k - u ≤ (chain6Elem n u i j k hu h p s).val 2 ∧
      (chain6Elem n u i j k hu h p s).val 3 = n - 2 - i - 2 * j - 2 * k + p.val - u) := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  have hs := s.isLt
  simp only [chain6Elem, mkYL5_val_one, mkYL5_val_two, mkYL5_val_three,
    chain6Coord1, chain6Coord2, chain6Coord3, chain6Len, Nat.add_sub_cancel_right] at hs ⊢
  by_cases h1 : s.val < L + (L + p.val) + (2 + L + 2 * j)
  · left; split_ifs <;> omega
  · right; split_ifs <;> omega

private lemma chain6Grid_injective (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n) :
    Function.Injective fun p : Fin (2 * k + u + 1) × Fin (chain6Len n u i j k) ↦
      chain6Elem n u i j k hu h p.1 p.2 :=
  grid_injective_of_two_cases (chain6Elem n u i j k hu h) (c₁ := 2 + i + 2 * j)
    (c₂ := n - 3 - 2 * i - 2 * j - 2 * k - u)
    (rank_chain6Elem n u i j k hu h) fun p s ↦ by
      rcases chain6_point_case n u i j k hu h p s with h1 | h2
      · exact Or.inl h1
      · refine Or.inr ⟨h2.1, fun p' s' hc2' heq3 ↦ ?_⟩
        rcases chain6_point_case n u i j k hu h p' s' with h1' | h2' <;> omega

private lemma chain6Grid_horiz_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k))
    (hs : s.val + 1 < chain6Len n u i j k) :
    chain6Elem n u i j k hu h p s ≤ chain6Elem n u i j k hu h p ⟨s.val + 1, hs⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  obtain ⟨q, hpk⟩ := Nat.exists_eq_add_of_le' (Nat.lt_succ_iff.mp p.isLt)
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain6Coord0, chain6Coord1, chain6Coord2, chain6Coord3, chain6Coord4,
        chain6Len, Nat.add_sub_cancel_right] at hs ⊢
      split_ifs <;> omega

private lemma chain6Grid_left_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain6Len n u i j k) (_hr1 : d ≤ r) (hr2 : r + 1 + d < 2 * k + u + 1) :
    chain6Elem n u i j k hu h ⟨r, by omega⟩ ⟨d, hd⟩ ≤
      chain6Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨d, hd⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain6Coord0, chain6Coord1, chain6Coord2, chain6Coord3, chain6Coord4,
        Nat.add_sub_cancel_right]
      split_ifs <;> omega

private lemma chain6Grid_right_vert_step (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (d r : ℕ) (hd : d < chain6Len n u i j k) (_hr1 : d ≤ r)
    (hr2 : r + 1 + d + 1 < 2 * k + u + 1) :
    chain6Elem n u i j k hu h ⟨r, by omega⟩ ⟨chain6Len n u i j k - 1 - d, by omega⟩ ≤
      chain6Elem n u i j k hu h ⟨r + 1, by omega⟩ ⟨chain6Len n u i j k - 1 - d, by omega⟩ := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h
  apply mkYL5_le_mkYL5 <;>
    · simp only [chain6Coord0, chain6Coord1, chain6Coord2, chain6Coord3, chain6Coord4,
        chain6Len, Nat.add_sub_cancel_right] at hd ⊢
      split_ifs <;> omega

private lemma chain6Len_pos {n u i j k : ℕ} (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n) :
    0 < chain6Len n u i j k := by
  dsimp only [chain6Len]; omega

/-- The `(2 * k + u + 1) × chain6Len n u i j k` rectangular grid of parallel chains in $C_6$. -/
def chain6Grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n) :
    RectChainGrid 5 n (2 * k + u + 1) (chain6Len n u i j k) where
  posH := Nat.succ_pos (2 * k + u)
  posM := by exact chain6Len_pos hu h
  grid p s := chain6Elem n u i j k hu h p s
  injective := by exact chain6Grid_injective n u i j k hu h
  horiz_step p s hs := by exact chain6Grid_horiz_step n u i j k hu h p s hs
  left_vert_step d r hd hr1 hr2 := by exact chain6Grid_left_vert_step n u i j k hu h d r hd hr1 hr2
  right_vert_step d r hd hr1 hr2 := by
    exact chain6Grid_right_vert_step n u i j k hu h d r hd hr1 hr2
  rank_entry p s := by
    rw [rank_chain6Elem, rank_chain6Elem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain6Elem, rank_chain6Elem]
    simp only [chain6Len]
    omega

end Family6


/-! ### Equational unfolding API -/

/-- Unfolding lemma for `chain4Len`. -/
theorem chain4Len_def (n u i j k : ℕ) :
    chain4Len n u i j k =
    5 * n - 15 - 12 * i - 28 * j - 18 * k - 9 * u := rfl

/-- Unfolding lemma for `chain4Coord0`. -/
theorem chain4Coord0_def (n u i j k p s : ℕ) :
    chain4Coord0 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (L + i); let s₃ := s₂ + (1 + L + p)
    let s₄ := s₃ + (2 + L + 2 * j); let s₅ := s₄ + (1 + L + (2 * k + u - p))
    if s ≤ s₁ then 1 + 2 * j + s / 2
           else if s ≤ s₅ then 1 + i + 2 * j else 1 + i + 2 * j + (s - s₅) := rfl

/-- Unfolding lemma for `chain4Coord1`. -/
theorem chain4Coord1_def (n u i j k p s : ℕ) :
    chain4Coord1 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (L + i); let s₃ := s₂ + (1 + L + p)
    let s₄ := s₃ + (2 + L + 2 * j); let s₅ := s₄ + (1 + L + (2 * k + u - p))
    if s ≤ s₄ then 1 + i + 2 * j + p
           else if s ≤ s₅ then 1 + i + 2 * j + p + (s - s₄) else n - 2 - 2 * i - 4 * j - 2 * k - u
    := rfl

/-- Unfolding lemma for `chain4Coord2`. -/
theorem chain4Coord2_def (n u i j k p s : ℕ) :
    chain4Coord2 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (L + i); let s₃ := s₂ + (1 + L + p)
    let s₄ := s₃ + (2 + L + 2 * j)
    if s ≤ s₁ then 1 + i + 2 * j + 2 * k + u + (s + 1) / 2
           else if s ≤ s₃ then 1 + 2 * i + 2 * j + 2 * k + u
           else if s ≤ s₄ then 1 + 2 * i + 2 * j + 2 * k + u + (s - s₃)
           else n - 1 - i - 2 * j - 2 * k - u := rfl

/-- Unfolding lemma for `chain4Coord3`. -/
theorem chain4Coord3_def (n u i j k p s : ℕ) :
    chain4Coord3 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (L + i); let s₃ := s₂ + (1 + L + p)
    if s ≤ s₂ then 2 + 2 * i + 4 * j + 2 * k + u
           else if s ≤ s₃ then 2 + 2 * i + 4 * j + 2 * k + u + (s - s₂)
           else n - 1 - i - 2 * j - 2 * k + p - u := rfl

/-- Unfolding lemma for `chain4Coord4`. -/
theorem chain4Coord4_def (n u i j k p s : ℕ) :
    chain4Coord4 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := 2 * i
    let s₂ := s₁ + (L + i)
    if s ≤ s₁ then 3 + 2 * i + 4 * j + 4 * k + 2 * u
           else if s ≤ s₂ then 3 + 2 * i + 4 * j + 4 * k + 2 * u + (s - s₁) else n - 1 - 2 * j
    := rfl

/-- Unfolding lemma for `chain5Len`. -/
theorem chain5Len_def (n u i j k : ℕ) :
    chain5Len n u i j k =
    5 * n - 13 - 12 * i - 28 * j - 18 * k - 9 * u := rfl

/-- Unfolding lemma for `chain5Coord0`. -/
theorem chain5Coord0_def (n u i j k p s : ℕ) :
    chain5Coord0 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (1 + L + p); let s₃ := s₂ + (1 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p)); let s₅ := s₄ + (2 + L + i)
    if s ≤ s₄ then 2 * j else if s ≤ s₅ then 2 * j + (s - s₄)
           else n - 2 - 2 * i - 4 * j - 4 * k - 2 * u := rfl

/-- Unfolding lemma for `chain5Coord1`. -/
theorem chain5Coord1_def (n u i j k p s : ℕ) :
    chain5Coord1 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (1 + L + p); let s₃ := s₂ + (1 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p))
    if s ≤ s₃ then 1 + i + 2 * j + p else if s ≤ s₄ then 1 + i + 2 * j + p + (s - s₃)
           else n - 2 - 2 * i - 4 * j - 2 * k - u := rfl

/-- Unfolding lemma for `chain5Coord2`. -/
theorem chain5Coord2_def (n u i j k p s : ℕ) :
    chain5Coord2 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (1 + L + p); let s₃ := s₂ + (1 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p)); let s₅ := s₄ + (2 + L + i)
    if s ≤ s₂ then 1 + i + 2 * j + 2 * k + u
           else if s ≤ s₃ then 1 + i + 2 * j + 2 * k + u + (s - s₂)
           else if s ≤ s₅ then n - 2 - 2 * i - 2 * j - 2 * k - u
           else n - 2 - 2 * i - 2 * j - 2 * k - u + (s - s₅ + 1) / 2 := rfl

/-- Unfolding lemma for `chain5Coord3`. -/
theorem chain5Coord3_def (n u i j k p s : ℕ) :
    chain5Coord3 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (1 + L + p)
    if s ≤ s₁ then 2 + 2 * i + 4 * j + 2 * k + u
           else if s ≤ s₂ then 2 + 2 * i + 4 * j + 2 * k + u + (s - s₁)
           else n - 1 - i - 2 * j - 2 * k + p - u := rfl

/-- Unfolding lemma for `chain5Coord4`. -/
theorem chain5Coord4_def (n u i j k p s : ℕ) :
    chain5Coord4 n u i j k p s =
    let L := n - (2 * u + 4 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (1 + L + p); let s₃ := s₂ + (1 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p)); let s₅ := s₄ + (2 + L + i)
    if s ≤ s₁ then 3 + 2 * i + 4 * j + 4 * k + 2 * u + s
           else if s ≤ s₅ then n - 1 - i - 2 * j
           else n - 1 - i - 2 * j + (s - s₅) / 2 := rfl

/-- Unfolding lemma for `chain6Len`. -/
theorem chain6Len_def (n u i j k : ℕ) :
    chain6Len n u i j k =
    5 * n - 29 - 12 * i - 28 * j - 18 * k - 9 * u := rfl

/-- Unfolding lemma for `chain6Coord0`. -/
theorem chain6Coord0_def (n u i j k p s : ℕ) :
    chain6Coord0 n u i j k p s =
    let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (L + p); let s₃ := s₂ + (2 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p)); let s₅ := s₄ + (1 + L + i)
    if s ≤ s₄ then 1 + 2 * j else if s ≤ s₅ then 1 + 2 * j + (s - s₄)
           else n - 5 - 2 * i - 4 * j - 4 * k - 2 * u := rfl

/-- Unfolding lemma for `chain6Coord1`. -/
theorem chain6Coord1_def (n u i j k p s : ℕ) :
    chain6Coord1 n u i j k p s =
    let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (L + p); let s₃ := s₂ + (2 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p))
    if s ≤ s₃ then 2 + i + 2 * j + p else if s ≤ s₄ then 2 + i + 2 * j + p + (s - s₃)
           else n - 4 - 2 * i - 4 * j - 2 * k - u := rfl

/-- Unfolding lemma for `chain6Coord2`. -/
theorem chain6Coord2_def (n u i j k p s : ℕ) :
    chain6Coord2 n u i j k p s =
    let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (L + p); let s₃ := s₂ + (2 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p)); let s₅ := s₄ + (1 + L + i)
    if s ≤ s₂ then 2 + i + 2 * j + 2 * k + u
           else if s ≤ s₃ then 2 + i + 2 * j + 2 * k + u + (s - s₂)
           else if s ≤ s₅ then n - 3 - 2 * i - 2 * j - 2 * k - u
           else n - 3 - 2 * i - 2 * j - 2 * k - u + (s - s₅) / 2 := rfl

/-- Unfolding lemma for `chain6Coord3`. -/
theorem chain6Coord3_def (n u i j k p s : ℕ) :
    chain6Coord3 n u i j k p s =
    let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (L + p)
    if s < s₁ then 4 + 2 * i + 4 * j + 2 * k + u
           else if s ≤ s₂ then 5 + 2 * i + 4 * j + 2 * k + u + (s - s₁)
           else n - 2 - i - 2 * j - 2 * k + p - u := rfl

/-- Unfolding lemma for `chain6Coord4`. -/
theorem chain6Coord4_def (n u i j k p s : ℕ) :
    chain6Coord4 n u i j k p s =
    let L := n - (2 * u + 7 + 6 * j + 4 * k + 3 * i); let s₁ := L
    let s₂ := s₁ + (L + p); let s₃ := s₂ + (2 + L + 2 * j)
    let s₄ := s₃ + (1 + L + (2 * k + u - p)); let s₅ := s₄ + (1 + L + i)
    if s < s₁ then 6 + 2 * i + 4 * j + 4 * k + 2 * u + s
           else if s ≤ s₅ then n - 2 - i - 2 * j
           else n - 2 - i - 2 * j + (s - s₅ + 1) / 2 := rfl

/-- Coordinate evaluations of `chain4Elem`. -/
theorem chain4Elem_val_zero (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Elem n u i j k hu h p s).val 0 = chain4Coord0 n u i j k p.val s.val := rfl

theorem chain4Elem_val_one (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Elem n u i j k hu h p s).val 1 = chain4Coord1 n u i j k p.val s.val := rfl

theorem chain4Elem_val_two (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Elem n u i j k hu h p s).val 2 = chain4Coord2 n u i j k p.val s.val := rfl

theorem chain4Elem_val_three (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Elem n u i j k hu h p s).val 3 = chain4Coord3 n u i j k p.val s.val := rfl

theorem chain4Elem_val_four (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Elem n u i j k hu h p s).val 4 = chain4Coord4 n u i j k p.val s.val := rfl

/-- Grid evaluation of `chain4Grid`. -/
theorem chain4Grid_grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain4Len n u i j k)) :
    (chain4Grid n u i j k hu h).grid p s = chain4Elem n u i j k hu h p s := rfl

/-- Coordinate evaluations of `chain5Elem`. -/
theorem chain5Elem_val_zero (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Elem n u i j k hu h p s).val 0 = chain5Coord0 n u i j k p.val s.val := rfl

theorem chain5Elem_val_one (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Elem n u i j k hu h p s).val 1 = chain5Coord1 n u i j k p.val s.val := rfl

theorem chain5Elem_val_two (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Elem n u i j k hu h p s).val 2 = chain5Coord2 n u i j k p.val s.val := rfl

theorem chain5Elem_val_three (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Elem n u i j k hu h p s).val 3 = chain5Coord3 n u i j k p.val s.val := rfl

theorem chain5Elem_val_four (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Elem n u i j k hu h p s).val 4 = chain5Coord4 n u i j k p.val s.val := rfl

/-- Grid evaluation of `chain5Grid`. -/
theorem chain5Grid_grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 4 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain5Len n u i j k)) :
    (chain5Grid n u i j k hu h).grid p s = chain5Elem n u i j k hu h p s := rfl

/-- Coordinate evaluations of `chain6Elem`. -/
theorem chain6Elem_val_zero (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Elem n u i j k hu h p s).val 0 = chain6Coord0 n u i j k p.val s.val := rfl

theorem chain6Elem_val_one (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Elem n u i j k hu h p s).val 1 = chain6Coord1 n u i j k p.val s.val := rfl

theorem chain6Elem_val_two (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Elem n u i j k hu h p s).val 2 = chain6Coord2 n u i j k p.val s.val := rfl

theorem chain6Elem_val_three (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Elem n u i j k hu h p s).val 3 = chain6Coord3 n u i j k p.val s.val := rfl

theorem chain6Elem_val_four (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Elem n u i j k hu h p s).val 4 = chain6Coord4 n u i j k p.val s.val := rfl

/-- Grid evaluation of `chain6Grid`. -/
theorem chain6Grid_grid (n u i j k : ℕ) (hu : u ≤ 1)
    (h : 2 * u + 7 + 6 * j + 4 * k + 3 * i ≤ n)
    (p : Fin (2 * k + u + 1)) (s : Fin (chain6Len n u i j k)) :
    (chain6Grid n u i j k hu h).grid p s = chain6Elem n u i j k hu h p s := rfl

end Papers.arxiv_2212_02700
