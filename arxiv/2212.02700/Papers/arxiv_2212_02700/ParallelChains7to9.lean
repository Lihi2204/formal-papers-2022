module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangdong Wen, "A symmetric chain
   decomposition of $L(5,n)$", arXiv:2212.02700, https://arxiv.org/abs/2212.02700. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_02700.ParallelChains4to6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Parallel Chain Families $C_7, C_8, C_9$ and Their $L(2, k)$-Indexed Chain Rectangles

This module formalizes Tables 7–9 (Section 2) and Figure 3 (Section 3) of `arXiv:2212.02700`:

- **Family $C_7$** (`chain7Len`, `chain7Elem`, `chain7Grid`): parameterized by `(w, i, k)` with
  `6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n` and `(q, p) ∈ YoungLattice 2 k`.
- **Family $C_8$** (`chain8Len`, `chain8Elem`, `chain8Grid`): parameterized by `(w, i, k)` with
  `12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2)` and `(q, p) ∈ YoungLattice 2 k`.
- **Family $C_9$** (`chain9Len`, `chain9Elem`, `chain9Grid`): parameterized by `(w, k)` with
  `2 * k + 3 * (n % 2) + 6 * w = n` and `(q, p) ∈ YoungLattice 2 k`.

For each fixed tuple of outer parameters and each symmetric chain `l2Chain k t ht` of `L(2, k)`
(`2 * t ≤ k`), evaluating the chains of $C_r$ ($r \in \{7, 8, 9\}$) along `l2ChainElem k t ht`
produces a `(2 * (k - 2 * t) + 1) × chainRLen` `RectChainGrid` in `YoungLattice 5 n`.

## Main declarations

- `Papers.arxiv_2212_02700.chain7Len`, `Papers.arxiv_2212_02700.chain7Elem`,
  `Papers.arxiv_2212_02700.chain7Grid`.
- `Papers.arxiv_2212_02700.chain8Len`, `Papers.arxiv_2212_02700.chain8Elem`,
  `Papers.arxiv_2212_02700.chain8Grid`.
- `Papers.arxiv_2212_02700.chain9Len`, `Papers.arxiv_2212_02700.chain9Elem`,
  `Papers.arxiv_2212_02700.chain9Grid`.

## Source correspondence

Source file: `main.tex` (`arXiv:2212.02700`, Sections 2–3,
Tables 7–9 and Figure 3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_02700

private theorem mkYL5_le_mkYL5_789 {n a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℕ}
    {ha01 : a₀ ≤ a₁} {ha12 : a₁ ≤ a₂} {ha23 : a₂ ≤ a₃} {ha34 : a₃ ≤ a₄} {ha4n : a₄ ≤ n}
    {hb01 : b₀ ≤ b₁} {hb12 : b₁ ≤ b₂} {hb23 : b₂ ≤ b₃} {hb34 : b₃ ≤ b₄} {hb4n : b₄ ≤ n}
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄) :
    mkYL5 n a₀ a₁ a₂ a₃ a₄ ha01 ha12 ha23 ha34 ha4n ≤
      mkYL5 n b₀ b₁ b₂ b₃ b₄ hb01 hb12 hb23 hb34 hb4n := by
  intro idx
  fin_cases idx <;> simp <;> omega

private lemma yl5_le_of_eq024 {n : ℕ} {a b : YoungLattice 5 n}
    (h0 : a.val 0 = b.val 0) (h1 : a.val 1 ≤ b.val 1) (h2 : a.val 2 = b.val 2)
    (h3 : a.val 3 ≤ b.val 3) (h4 : a.val 4 = b.val 4) : a ≤ b := by
  intro idx
  fin_cases idx
  · exact le_of_eq h0
  · exact h1
  · exact le_of_eq h2
  · exact h3
  · exact le_of_eq h4

/-! ### Parallel chain family $C_7$ (Table 7) -/

section Family7

/-- Length of each parallel chain in family $C_7$ for parameters `(n, w, i)`. -/
def chain7Len (n w i : ℕ) : ℕ :=
  2 * i + 3 * (n % 2) + 6 * w + 3

/-- Coordinate `0` at step `s` along the `(q, p)`-th chain of family $C_7$. -/
def chain7Coord0 (n w i _k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := u + 2 * w
  let s₂ := s₁ + (u + 2 * w)
  let s₃ := s₂ + 1
  let s₄ := s₃ + i
  let s₅ := s₄ + (i + u + 2 * w)
  if s ≤ s₁ then 1 + i + s else if s ≤ s₃ then 1 + i + u + 2 * w
         else if s ≤ s₄ then 1 + i + u + 2 * w + (s - s₃)
         else if s ≤ s₅ then 1 + 2 * i + u + 2 * w else 2 + 2 * i + u + 2 * w

/-- Coordinate `1` at step `s` along the `(q, p)`-th chain of family $C_7$ (Table 7). -/
def chain7Coord1 (n w i _k _q p _s : ℕ) : ℕ :=
  let u := n % 2
  2 + 2 * i + p + u + 2 * w

/-- Coordinate `2` at step `s` along the `(q, p)`-th chain of family $C_7$ (Table 7). -/
def chain7Coord2 (n w i k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := u + 2 * w
  let s₂ := s₁ + (u + 2 * w)
  if s ≤ s₁ then 3 + 3 * i + k + u + 2 * w
         else if s ≤ s₂ then 3 + 3 * i + k + u + 2 * w + (s - s₁)
         else 3 + 3 * i + k + 2 * u + 4 * w

/-- Coordinate `3` at step `s` along the `(q, p)`-th chain of family $C_7$ (Table 7). -/
def chain7Coord3 (n w i k q _p _s : ℕ) : ℕ :=
  let u := n % 2
  4 + 4 * i + k + q + 2 * u + 4 * w

/-- Coordinate `4` at step `s` along the `(q, p)`-th chain of family $C_7$ (Table 7). -/
def chain7Coord4 (n w i k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := u + 2 * w
  let s₂ := s₁ + (u + 2 * w)
  let s₃ := s₂ + 1
  let s₄ := s₃ + i
  let s₅ := s₄ + (i + u + 2 * w)
  if s ≤ s₂ then 4 + 4 * i + 2 * k + 2 * u + 4 * w
         else if s ≤ s₃ then 4 + 4 * i + 2 * k + 2 * u + 4 * w + (s - s₂)
         else if s ≤ s₄ then 5 + 4 * i + 2 * k + 2 * u + 4 * w
         else if s ≤ s₅ then 5 + 4 * i + 2 * k + 2 * u + 4 * w + (s - s₄)
         else 5 + 5 * i + 2 * k + 3 * u + 6 * w

/-- The `s`-th element (`s : Fin (chain7Len n w i)`) along the `qp`-th chain
(`qp : YoungLattice 2 k`) of family $C_7$ in `YoungLattice 5 n`. -/
def chain7Elem (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) : YoungLattice 5 n :=
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  mkYL5 n (chain7Coord0 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain7Coord1 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain7Coord2 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain7Coord3 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain7Coord4 n w i k (qp.val 0) (qp.val 1) s.val)
    (by have := s.isLt
        dsimp only [chain7Coord0, chain7Coord1, chain7Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain7Coord1, chain7Coord2, chain7Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain7Coord2, chain7Coord3, chain7Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain7Coord3, chain7Coord4, chain7Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain7Coord4, chain7Len] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain7Elem (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) :
    (chain7Elem n w i k h qp s).rank =
      (14 + 14 * i + 4 * k + 6 * (n % 2) + 12 * w) + qp.rank + s.val := by
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  have hs := s.isLt
  rw [chain7Elem, rank_mkYL5, YoungLattice.rank_def, Fin.sum_univ_two]
  simp only [chain7Coord0, chain7Coord1, chain7Coord2, chain7Coord3,
      chain7Coord4, chain7Len] at hs ⊢
  split_ifs <;> omega

/-- The `(2 * (k - 2 * t) + 1) × chain7Len n w i` rectangular grid formed by evaluating
family $C_7$ along the `t`-th symmetric chain of `YoungLattice 2 k` (`2 * t ≤ k`). -/
def chain7Grid (n w i k t : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (ht : 2 * t ≤ k) :
    RectChainGrid 5 n (2 * (k - 2 * t) + 1) (chain7Len n w i) where
  posH := Nat.succ_pos _
  posM := by unfold chain7Len; omega
  grid r s := chain7Elem n w i k h (l2ChainElem k t ht r) s
  injective := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
    have h1 := congrArg (fun a ↦ a.val 1) heq
    have h3 := congrArg (fun a ↦ a.val 3) heq
    have hrk := congrArg YoungLattice.rank heq
    dsimp only at h1 h3 hrk
    rw [rank_chain7Elem, rank_chain7Elem] at hrk
    simp only [chain7Elem, mkYL5_val_one, mkYL5_val_three, chain7Coord1, chain7Coord3,
      rank_l2ChainElem] at h1 h3 hrk
    have hs1 := s₁.isLt; have hs2 := s₂.isLt
    unfold chain7Len at hs1 hs2
    have hq_eq : (l2ChainElem k t ht r₁).val 0 = (l2ChainElem k t ht r₂).val 0 := by omega
    have hp_eq : (l2ChainElem k t ht r₁).val 1 = (l2ChainElem k t ht r₂).val 1 := by omega
    have hr_eq : r₁.val = r₂.val := by
      simp only [l2ChainElem_val_zero, l2ChainElem_val_one] at hq_eq hp_eq
      split_ifs at hq_eq hp_eq <;> omega
    exact Prod.ext (Fin.ext hr_eq) (Fin.ext (by dsimp only; omega))
  horiz_step r s hs := by
    have hqp : (l2ChainElem k t ht r).val 0 ≤ (l2ChainElem k t ht r).val 1 :=
      (l2ChainElem k t ht r).monotone (by decide)
    have hpk : (l2ChainElem k t ht r).val 1 ≤ k := (l2ChainElem k t ht r).le_top 1
    apply mkYL5_le_mkYL5_789 <;>
      · dsimp only [chain7Coord0, chain7Coord1, chain7Coord2, chain7Coord3, chain7Coord4,
          chain7Len] at hs ⊢
        (try split_ifs) <;> omega
  left_vert_step d r hd hr1 hr2 := by
    obtain ⟨hq_le, hp_le, _⟩ := l2ChainElem_step_coord ht ⟨r, by omega⟩ (by dsimp only; omega)
    dsimp only at hq_le hp_le
    exact yl5_le_of_eq024 rfl
      (by simp only [chain7Elem, mkYL5_val_one, chain7Coord1]; omega) rfl
      (by simp only [chain7Elem, mkYL5_val_three, chain7Coord3]; omega) rfl
  right_vert_step d r hd hr1 hr2 := by
    obtain ⟨hq_le, hp_le, _⟩ := l2ChainElem_step_coord ht ⟨r, by omega⟩ (by dsimp only; omega)
    dsimp only at hq_le hp_le
    exact yl5_le_of_eq024 rfl
      (by simp only [chain7Elem, mkYL5_val_one, chain7Coord1]; omega) rfl
      (by simp only [chain7Elem, mkYL5_val_three, chain7Coord3]; omega) rfl
  rank_entry r s := by
    rw [rank_chain7Elem, rank_chain7Elem, rank_l2ChainElem, rank_l2ChainElem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain7Elem, rank_chain7Elem, rank_l2ChainElem, rank_l2ChainElem]
    simp only [chain7Len]
    omega

end Family7

/-! ### Parallel chain family $C_8$ (Table 8) -/

section Family8

/-- Length of each parallel chain in family $C_8$ for parameters `(n, w, i)`. -/
def chain8Len (n w i : ℕ) : ℕ :=
  7 + 2 * i + 6 * w - 3 * (n % 2)

/-- Coordinate `0` at step `s` along the `(q, p)`-th chain of family $C_8$. -/
def chain8Coord0 (n w i _k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := 2 + i + 2 * w - u
  let s₂ := s₁ + i
  let s₃ := s₂ + 1
  if s ≤ s₁ then 1 + i + s else if s ≤ s₂ then 3 + 2 * i + 2 * w - u
         else if s ≤ s₃ then 3 + 2 * i + 2 * w - u + (s - s₂) else 4 + 2 * i + 2 * w - u

/-- Coordinate `1` at step `s` along the `(q, p)`-th chain of family $C_8$ (Table 8). -/
def chain8Coord1 (n w i _k _q p _s : ℕ) : ℕ :=
  let u := n % 2
  4 + 2 * i + p + 2 * w - u

/-- Coordinate `2` at step `s` along the `(q, p)`-th chain of family $C_8$ (Table 8). -/
def chain8Coord2 (n w i k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := 2 + i + 2 * w - u
  let s₂ := s₁ + i
  let s₃ := s₂ + 1
  let s₄ := s₃ + (2 + 2 * w - u)
  if s ≤ s₃ then 5 + 3 * i + k + 2 * w - u
         else if s ≤ s₄ then 5 + 3 * i + k + 2 * w - u + (s - s₃)
         else 7 + 3 * i + k + 4 * w - 2 * u

/-- Coordinate `3` at step `s` along the `(q, p)`-th chain of family $C_8$ (Table 8). -/
def chain8Coord3 (n w i k q _p _s : ℕ) : ℕ :=
  let u := n % 2
  8 + 4 * i + k + q + 4 * w - 2 * u

/-- Coordinate `4` at step `s` along the `(q, p)`-th chain of family $C_8$ (Table 8). -/
def chain8Coord4 (n w i k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := 2 + i + 2 * w - u
  let s₂ := s₁ + i
  let s₃ := s₂ + 1
  let s₄ := s₃ + (2 + 2 * w - u)
  if s ≤ s₁ then 9 + 4 * i + 2 * k + 4 * w - 2 * u
         else if s ≤ s₂ then 9 + 4 * i + 2 * k + 4 * w - 2 * u + (s - s₁)
         else if s ≤ s₄ then 9 + 5 * i + 2 * k + 4 * w - 2 * u
         else 9 + 5 * i + 2 * k + 4 * w - 2 * u + (s - s₄)

/-- The `s`-th element (`s : Fin (chain8Len n w i)`) along the `qp`-th chain
(`qp : YoungLattice 2 k`) of family $C_8$ in `YoungLattice 5 n`. -/
def chain8Elem (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) : YoungLattice 5 n :=
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  mkYL5 n (chain8Coord0 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain8Coord1 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain8Coord2 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain8Coord3 n w i k (qp.val 0) (qp.val 1) s.val)
    (chain8Coord4 n w i k (qp.val 0) (qp.val 1) s.val)
    (by have := s.isLt
        dsimp only [chain8Coord0, chain8Coord1, chain8Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain8Coord1, chain8Coord2, chain8Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain8Coord2, chain8Coord3, chain8Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain8Coord3, chain8Coord4, chain8Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain8Coord4, chain8Len] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain8Elem (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) :
    (chain8Elem n w i k h qp s).rank =
      (27 + 14 * i + 4 * k + 12 * w - 6 * (n % 2)) + qp.rank + s.val := by
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  have hs := s.isLt
  rw [chain8Elem, rank_mkYL5, YoungLattice.rank_def, Fin.sum_univ_two]
  simp only [chain8Coord0, chain8Coord1, chain8Coord2, chain8Coord3,
      chain8Coord4, chain8Len] at hs ⊢
  split_ifs <;> omega

/-- The `(2 * (k - 2 * t) + 1) × chain8Len n w i` rectangular grid formed by evaluating
family $C_8$ along the `t`-th symmetric chain of `YoungLattice 2 k` (`2 * t ≤ k`). -/
def chain8Grid (n w i k t : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (ht : 2 * t ≤ k) :
    RectChainGrid 5 n (2 * (k - 2 * t) + 1) (chain8Len n w i) where
  posH := Nat.succ_pos _
  posM := by unfold chain8Len; omega
  grid r s := chain8Elem n w i k h (l2ChainElem k t ht r) s
  injective := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
    have h1 := congrArg (fun a ↦ a.val 1) heq
    have h3 := congrArg (fun a ↦ a.val 3) heq
    have hrk := congrArg YoungLattice.rank heq
    dsimp only at h1 h3 hrk
    rw [rank_chain8Elem, rank_chain8Elem] at hrk
    simp only [chain8Elem, mkYL5_val_one, mkYL5_val_three, chain8Coord1, chain8Coord3,
      rank_l2ChainElem] at h1 h3 hrk
    have hs1 := s₁.isLt; have hs2 := s₂.isLt
    unfold chain8Len at hs1 hs2
    have hq_eq : (l2ChainElem k t ht r₁).val 0 = (l2ChainElem k t ht r₂).val 0 := by omega
    have hp_eq : (l2ChainElem k t ht r₁).val 1 = (l2ChainElem k t ht r₂).val 1 := by omega
    have hr_eq : r₁.val = r₂.val := by
      simp only [l2ChainElem_val_zero, l2ChainElem_val_one] at hq_eq hp_eq
      split_ifs at hq_eq hp_eq <;> omega
    exact Prod.ext (Fin.ext hr_eq) (Fin.ext (by dsimp only; omega))
  horiz_step r s hs := by
    have hqp : (l2ChainElem k t ht r).val 0 ≤ (l2ChainElem k t ht r).val 1 :=
      (l2ChainElem k t ht r).monotone (by decide)
    have hpk : (l2ChainElem k t ht r).val 1 ≤ k := (l2ChainElem k t ht r).le_top 1
    apply mkYL5_le_mkYL5_789 <;>
      · dsimp only [chain8Coord0, chain8Coord1, chain8Coord2, chain8Coord3, chain8Coord4,
          chain8Len] at hs ⊢
        (try split_ifs) <;> omega
  left_vert_step d r hd hr1 hr2 := by
    obtain ⟨hq_le, hp_le, _⟩ := l2ChainElem_step_coord ht ⟨r, by omega⟩ (by dsimp only; omega)
    dsimp only at hq_le hp_le
    exact yl5_le_of_eq024 rfl
      (by simp only [chain8Elem, mkYL5_val_one, chain8Coord1]; omega) rfl
      (by simp only [chain8Elem, mkYL5_val_three, chain8Coord3]; omega) rfl
  right_vert_step d r hd hr1 hr2 := by
    obtain ⟨hq_le, hp_le, _⟩ := l2ChainElem_step_coord ht ⟨r, by omega⟩ (by dsimp only; omega)
    dsimp only at hq_le hp_le
    exact yl5_le_of_eq024 rfl
      (by simp only [chain8Elem, mkYL5_val_one, chain8Coord1]; omega) rfl
      (by simp only [chain8Elem, mkYL5_val_three, chain8Coord3]; omega) rfl
  rank_entry r s := by
    rw [rank_chain8Elem, rank_chain8Elem, rank_l2ChainElem, rank_l2ChainElem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain8Elem, rank_chain8Elem, rank_l2ChainElem, rank_l2ChainElem]
    simp only [chain8Len]
    omega

end Family8

/-! ### Parallel chain family $C_9$ (Table 9) -/

section Family9

/-- Length of each parallel chain in family $C_9$ for parameters `(n, w)`. -/
def chain9Len (n w : ℕ) : ℕ :=
  3 * (n % 2) + 6 * w + 1

/-- Coordinate `0` at step `s` along the `(q, p)`-th chain of family $C_9$. -/
def chain9Coord0 (n w _k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := u + 2 * w
  if s ≤ s₁ then s else u + 2 * w

/-- Coordinate `1` at step `s` along the `(q, p)`-th chain of family $C_9$ (Table 9). -/
def chain9Coord1 (n w _k _q p _s : ℕ) : ℕ :=
  let u := n % 2
  p + u + 2 * w

/-- Coordinate `2` at step `s` along the `(q, p)`-th chain of family $C_9$ (Table 9). -/
def chain9Coord2 (n w k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := u + 2 * w
  let s₂ := s₁ + (u + 2 * w)
  if s ≤ s₁ then k + u + 2 * w else if s ≤ s₂ then k + u + 2 * w + (s - s₁)
         else k + 2 * u + 4 * w

/-- Coordinate `3` at step `s` along the `(q, p)`-th chain of family $C_9$ (Table 9). -/
def chain9Coord3 (n w k q _p _s : ℕ) : ℕ :=
  let u := n % 2
  k + q + 2 * u + 4 * w

/-- Coordinate `4` at step `s` along the `(q, p)`-th chain of family $C_9$ (Table 9). -/
def chain9Coord4 (n w k _q _p s : ℕ) : ℕ :=
  let u := n % 2
  let s₁ := u + 2 * w
  let s₂ := s₁ + (u + 2 * w)
  if s ≤ s₂ then 2 * k + 2 * u + 4 * w else 2 * k + 2 * u + 4 * w + (s - s₂)

/-- The `s`-th element (`s : Fin (chain9Len n w)`) along the `qp`-th chain
(`qp : YoungLattice 2 k`) of family $C_9$ in `YoungLattice 5 n`. -/
def chain9Elem (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) : YoungLattice 5 n :=
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  mkYL5 n (chain9Coord0 n w k (qp.val 0) (qp.val 1) s.val)
    (chain9Coord1 n w k (qp.val 0) (qp.val 1) s.val)
    (chain9Coord2 n w k (qp.val 0) (qp.val 1) s.val)
    (chain9Coord3 n w k (qp.val 0) (qp.val 1) s.val)
    (chain9Coord4 n w k (qp.val 0) (qp.val 1) s.val)
    (by have := s.isLt
        dsimp only [chain9Coord0, chain9Coord1, chain9Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain9Coord1, chain9Coord2, chain9Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain9Coord2, chain9Coord3, chain9Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain9Coord3, chain9Coord4, chain9Len] at *
        split_ifs <;> omega)
    (by have := s.isLt
        dsimp only [chain9Coord4, chain9Len] at *
        split_ifs <;> omega)

@[simp]
theorem rank_chain9Elem (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) :
    (chain9Elem n w k h qp s).rank =
      (4 * k + 6 * (n % 2) + 12 * w) + qp.rank + s.val := by
  have hqp : qp.val 0 ≤ qp.val 1 := qp.monotone (by decide)
  have hpk : qp.val 1 ≤ k := qp.le_top 1
  have hs := s.isLt
  rw [chain9Elem, rank_mkYL5, YoungLattice.rank_def, Fin.sum_univ_two]
  simp only [chain9Coord0, chain9Coord1, chain9Coord2, chain9Coord3,
      chain9Coord4, chain9Len] at hs ⊢
  split_ifs <;> omega

/-- The `(2 * (k - 2 * t) + 1) × chain9Len n w` rectangular grid formed by evaluating
family $C_9$ along the `t`-th symmetric chain of `YoungLattice 2 k` (`2 * t ≤ k`). -/
def chain9Grid (n w k t : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n) (ht : 2 * t ≤ k) :
    RectChainGrid 5 n (2 * (k - 2 * t) + 1) (chain9Len n w) where
  posH := Nat.succ_pos _
  posM := by unfold chain9Len; omega
  grid r s := chain9Elem n w k h (l2ChainElem k t ht r) s
  injective := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ heq
    have h1 := congrArg (fun a ↦ a.val 1) heq
    have h3 := congrArg (fun a ↦ a.val 3) heq
    have hrk := congrArg YoungLattice.rank heq
    dsimp only at h1 h3 hrk
    rw [rank_chain9Elem, rank_chain9Elem] at hrk
    simp only [chain9Elem, mkYL5_val_one, mkYL5_val_three, chain9Coord1, chain9Coord3,
      rank_l2ChainElem] at h1 h3 hrk
    have hs1 := s₁.isLt; have hs2 := s₂.isLt
    unfold chain9Len at hs1 hs2
    have hq_eq : (l2ChainElem k t ht r₁).val 0 = (l2ChainElem k t ht r₂).val 0 := by omega
    have hp_eq : (l2ChainElem k t ht r₁).val 1 = (l2ChainElem k t ht r₂).val 1 := by omega
    have hr_eq : r₁.val = r₂.val := by
      simp only [l2ChainElem_val_zero, l2ChainElem_val_one] at hq_eq hp_eq
      split_ifs at hq_eq hp_eq <;> omega
    exact Prod.ext (Fin.ext hr_eq) (Fin.ext (by dsimp only; omega))
  horiz_step r s hs := by
    have hqp : (l2ChainElem k t ht r).val 0 ≤ (l2ChainElem k t ht r).val 1 :=
      (l2ChainElem k t ht r).monotone (by decide)
    have hpk : (l2ChainElem k t ht r).val 1 ≤ k := (l2ChainElem k t ht r).le_top 1
    apply mkYL5_le_mkYL5_789 <;>
      · dsimp only [chain9Coord0, chain9Coord1, chain9Coord2, chain9Coord3, chain9Coord4,
          chain9Len] at hs ⊢
        (try split_ifs) <;> omega
  left_vert_step d r hd hr1 hr2 := by
    obtain ⟨hq_le, hp_le, _⟩ := l2ChainElem_step_coord ht ⟨r, by omega⟩ (by dsimp only; omega)
    dsimp only at hq_le hp_le
    exact yl5_le_of_eq024 rfl
      (by simp only [chain9Elem, mkYL5_val_one, chain9Coord1]; omega) rfl
      (by simp only [chain9Elem, mkYL5_val_three, chain9Coord3]; omega) rfl
  right_vert_step d r hd hr1 hr2 := by
    obtain ⟨hq_le, hp_le, _⟩ := l2ChainElem_step_coord ht ⟨r, by omega⟩ (by dsimp only; omega)
    dsimp only at hq_le hp_le
    exact yl5_le_of_eq024 rfl
      (by simp only [chain9Elem, mkYL5_val_one, chain9Coord1]; omega) rfl
      (by simp only [chain9Elem, mkYL5_val_three, chain9Coord3]; omega) rfl
  rank_entry r s := by
    rw [rank_chain9Elem, rank_chain9Elem, rank_l2ChainElem, rank_l2ChainElem]
    dsimp only
    omega
  symm_corners := by
    rw [rank_chain9Elem, rank_chain9Elem, rank_l2ChainElem, rank_l2ChainElem]
    simp only [chain9Len]
    omega

end Family9


/-! ### Equational unfolding API -/

/-- Unfolding lemma for `chain7Len`. -/
theorem chain7Len_def (n w i : ℕ) :
    chain7Len n w i =
    2 * i + 3 * (n % 2) + 6 * w + 3 := rfl

/-- Unfolding lemma for `chain7Coord0`. -/
theorem chain7Coord0_def (n w i k q p s : ℕ) :
    chain7Coord0 n w i k q p s =
    let u := n % 2
    let s₁ := u + 2 * w
    let s₂ := s₁ + (u + 2 * w)
    let s₃ := s₂ + 1
    let s₄ := s₃ + i
    let s₅ := s₄ + (i + u + 2 * w)
    if s ≤ s₁ then 1 + i + s else if s ≤ s₃ then 1 + i + u + 2 * w
           else if s ≤ s₄ then 1 + i + u + 2 * w + (s - s₃)
           else if s ≤ s₅ then 1 + 2 * i + u + 2 * w else 2 + 2 * i + u + 2 * w := rfl

/-- Unfolding lemma for `chain7Coord1`. -/
theorem chain7Coord1_def (n w i k q p s : ℕ) :
    chain7Coord1 n w i k q p s =
    let u := n % 2
    2 + 2 * i + p + u + 2 * w := rfl

/-- Unfolding lemma for `chain7Coord2`. -/
theorem chain7Coord2_def (n w i k q p s : ℕ) :
    chain7Coord2 n w i k q p s =
    let u := n % 2
    let s₁ := u + 2 * w
    let s₂ := s₁ + (u + 2 * w)
    if s ≤ s₁ then 3 + 3 * i + k + u + 2 * w
           else if s ≤ s₂ then 3 + 3 * i + k + u + 2 * w + (s - s₁)
           else 3 + 3 * i + k + 2 * u + 4 * w := rfl

/-- Unfolding lemma for `chain7Coord3`. -/
theorem chain7Coord3_def (n w i k q p s : ℕ) :
    chain7Coord3 n w i k q p s =
    let u := n % 2
    4 + 4 * i + k + q + 2 * u + 4 * w := rfl

/-- Unfolding lemma for `chain7Coord4`. -/
theorem chain7Coord4_def (n w i k q p s : ℕ) :
    chain7Coord4 n w i k q p s =
    let u := n % 2
    let s₁ := u + 2 * w
    let s₂ := s₁ + (u + 2 * w)
    let s₃ := s₂ + 1
    let s₄ := s₃ + i
    let s₅ := s₄ + (i + u + 2 * w)
    if s ≤ s₂ then 4 + 4 * i + 2 * k + 2 * u + 4 * w
           else if s ≤ s₃ then 4 + 4 * i + 2 * k + 2 * u + 4 * w + (s - s₂)
           else if s ≤ s₄ then 5 + 4 * i + 2 * k + 2 * u + 4 * w
           else if s ≤ s₅ then 5 + 4 * i + 2 * k + 2 * u + 4 * w + (s - s₄)
           else 5 + 5 * i + 2 * k + 3 * u + 6 * w := rfl

/-- Unfolding lemma for `chain8Len`. -/
theorem chain8Len_def (n w i : ℕ) :
    chain8Len n w i =
    7 + 2 * i + 6 * w - 3 * (n % 2) := rfl

/-- Unfolding lemma for `chain8Coord0`. -/
theorem chain8Coord0_def (n w i k q p s : ℕ) :
    chain8Coord0 n w i k q p s =
    let u := n % 2
    let s₁ := 2 + i + 2 * w - u
    let s₂ := s₁ + i
    let s₃ := s₂ + 1
    if s ≤ s₁ then 1 + i + s else if s ≤ s₂ then 3 + 2 * i + 2 * w - u
           else if s ≤ s₃ then 3 + 2 * i + 2 * w - u + (s - s₂) else 4 + 2 * i + 2 * w - u := rfl

/-- Unfolding lemma for `chain8Coord1`. -/
theorem chain8Coord1_def (n w i k q p s : ℕ) :
    chain8Coord1 n w i k q p s =
    let u := n % 2
    4 + 2 * i + p + 2 * w - u := rfl

/-- Unfolding lemma for `chain8Coord2`. -/
theorem chain8Coord2_def (n w i k q p s : ℕ) :
    chain8Coord2 n w i k q p s =
    let u := n % 2
    let s₁ := 2 + i + 2 * w - u
    let s₂ := s₁ + i
    let s₃ := s₂ + 1
    let s₄ := s₃ + (2 + 2 * w - u)
    if s ≤ s₃ then 5 + 3 * i + k + 2 * w - u
           else if s ≤ s₄ then 5 + 3 * i + k + 2 * w - u + (s - s₃)
           else 7 + 3 * i + k + 4 * w - 2 * u := rfl

/-- Unfolding lemma for `chain8Coord3`. -/
theorem chain8Coord3_def (n w i k q p s : ℕ) :
    chain8Coord3 n w i k q p s =
    let u := n % 2
    8 + 4 * i + k + q + 4 * w - 2 * u := rfl

/-- Unfolding lemma for `chain8Coord4`. -/
theorem chain8Coord4_def (n w i k q p s : ℕ) :
    chain8Coord4 n w i k q p s =
    let u := n % 2
    let s₁ := 2 + i + 2 * w - u
    let s₂ := s₁ + i
    let s₃ := s₂ + 1
    let s₄ := s₃ + (2 + 2 * w - u)
    if s ≤ s₁ then 9 + 4 * i + 2 * k + 4 * w - 2 * u
           else if s ≤ s₂ then 9 + 4 * i + 2 * k + 4 * w - 2 * u + (s - s₁)
           else if s ≤ s₄ then 9 + 5 * i + 2 * k + 4 * w - 2 * u
           else 9 + 5 * i + 2 * k + 4 * w - 2 * u + (s - s₄) := rfl

/-- Unfolding lemma for `chain9Len`. -/
theorem chain9Len_def (n w : ℕ) :
    chain9Len n w =
    3 * (n % 2) + 6 * w + 1 := rfl

/-- Unfolding lemma for `chain9Coord0`. -/
theorem chain9Coord0_def (n w k q p s : ℕ) :
    chain9Coord0 n w k q p s =
    let u := n % 2
    let s₁ := u + 2 * w
    if s ≤ s₁ then s else u + 2 * w := rfl

/-- Unfolding lemma for `chain9Coord1`. -/
theorem chain9Coord1_def (n w k q p s : ℕ) :
    chain9Coord1 n w k q p s =
    let u := n % 2
    p + u + 2 * w := rfl

/-- Unfolding lemma for `chain9Coord2`. -/
theorem chain9Coord2_def (n w k q p s : ℕ) :
    chain9Coord2 n w k q p s =
    let u := n % 2
    let s₁ := u + 2 * w
    let s₂ := s₁ + (u + 2 * w)
    if s ≤ s₁ then k + u + 2 * w else if s ≤ s₂ then k + u + 2 * w + (s - s₁)
           else k + 2 * u + 4 * w := rfl

/-- Unfolding lemma for `chain9Coord3`. -/
theorem chain9Coord3_def (n w k q p s : ℕ) :
    chain9Coord3 n w k q p s =
    let u := n % 2
    k + q + 2 * u + 4 * w := rfl

/-- Unfolding lemma for `chain9Coord4`. -/
theorem chain9Coord4_def (n w k q p s : ℕ) :
    chain9Coord4 n w k q p s =
    let u := n % 2
    let s₁ := u + 2 * w
    let s₂ := s₁ + (u + 2 * w)
    if s ≤ s₂ then 2 * k + 2 * u + 4 * w else 2 * k + 2 * u + 4 * w + (s - s₂) := rfl

/-- Coordinate evaluations of `chain7Elem`. -/
theorem chain7Elem_val_zero (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) :
    (chain7Elem n w i k h qp s).val 0 = chain7Coord0 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain7Elem_val_one (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) :
    (chain7Elem n w i k h qp s).val 1 = chain7Coord1 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain7Elem_val_two (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) :
    (chain7Elem n w i k h qp s).val 2 = chain7Coord2 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain7Elem_val_three (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) :
    (chain7Elem n w i k h qp s).val 3 = chain7Coord3 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain7Elem_val_four (n w i k : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (qp : YoungLattice 2 k) (s : Fin (chain7Len n w i)) :
    (chain7Elem n w i k h qp s).val 4 = chain7Coord4 n w i k (qp.val 0) (qp.val 1) s.val := rfl

/-- Grid evaluation of `chain7Grid`. -/
theorem chain7Grid_grid (n w i k t : ℕ) (h : 6 + 3 * (n % 2) + 6 * w + 6 * i + 2 * k = n)
    (ht : 2 * t ≤ k) (r : Fin (2 * (k - 2 * t) + 1)) (s : Fin (chain7Len n w i)) :
    (chain7Grid n w i k t h ht).grid r s = chain7Elem n w i k h (l2ChainElem k t ht r) s := rfl

/-- Coordinate evaluations of `chain8Elem`. -/
theorem chain8Elem_val_zero (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) :
    (chain8Elem n w i k h qp s).val 0 = chain8Coord0 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain8Elem_val_one (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) :
    (chain8Elem n w i k h qp s).val 1 = chain8Coord1 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain8Elem_val_two (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) :
    (chain8Elem n w i k h qp s).val 2 = chain8Coord2 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain8Elem_val_three (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) :
    (chain8Elem n w i k h qp s).val 3 = chain8Coord3 n w i k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain8Elem_val_four (n w i k : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (qp : YoungLattice 2 k) (s : Fin (chain8Len n w i)) :
    (chain8Elem n w i k h qp s).val 4 = chain8Coord4 n w i k (qp.val 0) (qp.val 1) s.val := rfl

/-- Grid evaluation of `chain8Grid`. -/
theorem chain8Grid_grid (n w i k t : ℕ) (h : 12 + 6 * w + 6 * i + 2 * k = n + 3 * (n % 2))
    (ht : 2 * t ≤ k) (r : Fin (2 * (k - 2 * t) + 1)) (s : Fin (chain8Len n w i)) :
    (chain8Grid n w i k t h ht).grid r s = chain8Elem n w i k h (l2ChainElem k t ht r) s := rfl

/-- Coordinate evaluations of `chain9Elem`. -/
theorem chain9Elem_val_zero (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) :
    (chain9Elem n w k h qp s).val 0 = chain9Coord0 n w k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain9Elem_val_one (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) :
    (chain9Elem n w k h qp s).val 1 = chain9Coord1 n w k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain9Elem_val_two (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) :
    (chain9Elem n w k h qp s).val 2 = chain9Coord2 n w k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain9Elem_val_three (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) :
    (chain9Elem n w k h qp s).val 3 = chain9Coord3 n w k (qp.val 0) (qp.val 1) s.val := rfl

theorem chain9Elem_val_four (n w k : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (qp : YoungLattice 2 k) (s : Fin (chain9Len n w)) :
    (chain9Elem n w k h qp s).val 4 = chain9Coord4 n w k (qp.val 0) (qp.val 1) s.val := rfl

/-- Grid evaluation of `chain9Grid`. -/
theorem chain9Grid_grid (n w k t : ℕ) (h : 2 * k + 3 * (n % 2) + 6 * w = n)
    (ht : 2 * t ≤ k) (r : Fin (2 * (k - 2 * t) + 1)) (s : Fin (chain9Len n w)) :
    (chain9Grid n w k t h ht).grid r s = chain9Elem n w k h (l2ChainElem k t ht r) s := rfl

end Papers.arxiv_2212_02700
