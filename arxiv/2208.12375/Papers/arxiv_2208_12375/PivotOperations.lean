module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Galvin, Yufei Zhang, "Totally
   non-negativity of a family of change-of-basis matrices", arXiv:2208.12375,
   https://arxiv.org/abs/2208.12375, DOI: https://doi.org/10.1016/j.laa.2023.07.009. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12375.BasisChange
public import Papers.arxiv_2208_12375.PlanarNetwork

/-!
# Triangle Pivot Operations and Initial Planar Network Construction

This module formalizes triangle instances `IsTriangleInstance`, the parameter-free pivot operator
`pivotArray`, the generic initial weight array `origArray`, and the initial path-matrix identity
`gridPathMatrix_origArray`, following Section 2
of Galvin and Zhang (`main.tex`).

## Main declarations

- **Triangle pivot**:
  `Papers.arxiv_2208_12375.IsTriangleInstance`, `Papers.arxiv_2208_12375.pivotArray`,
  `Papers.arxiv_2208_12375.IsTriangleInstance.pivotArray_col_eq`,
  `Papers.arxiv_2208_12375.IsTriangleInstance.pivotArray_inner_eq`,
  `Papers.arxiv_2208_12375.IsTriangleInstance.pivotArray_subtriangle`.
- **Initial weight array & path matrix**:
  `Papers.arxiv_2208_12375.origArray`, `Papers.arxiv_2208_12375.origArray_isTriangleInstance`,
  `Papers.arxiv_2208_12375.origArray_isTriangleInstance_zero`,
  `Papers.arxiv_2208_12375.gridPathMatrix_origArray`,
  `Papers.arxiv_2208_12375.gridPathMatrix_origArray_apply`.

## Source correspondence

- `main.tex`, Section 2.1:
  - Fig. `\label{orig-network}` (`main.tex:343-358`): `origArray`.
  - `\label{lemma2-initial_network_construction}` (`main.tex:387-390`): `gridPathMatrix_origArray`.
  - Fig. `\label{fig2}` and lines 392--418: `IsTriangleInstance`, `pivotArray`,
    `IsTriangleInstance.pivotArray_subtriangle`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_12375

open Finset Digraph TauCeti Relation Polynomial

section TrianglePivot

/-- Predicate expressing that the lower-triangular subtriangle of `A` headed at `(m, k)` is an
instance of `A(f, g)`. -/
def IsTriangleInstance {n : ℕ} {R : Type*} [AddCommGroup R] (A : Matrix (Fin n) (Fin n) R)
    (m k : Fin n) (f g : Fin (n - m.1) → R) : Prop :=
  ∃ _ : k ≤ m, ∀ l₁ l₂ : Fin (n - m.1), l₂.1 ≤ l₁.1 →
    A ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have : k.1 ≤ m.1 := ‹k ≤ m›; omega⟩ =
      f l₂ - g ⟨l₁.1 - l₂.1, by omega⟩

/-- Definitional unfolding of `IsTriangleInstance`. -/
lemma isTriangleInstance_def {n : ℕ} {R : Type*} [AddCommGroup R] (A : Matrix (Fin n) (Fin n) R)
    (m k : Fin n) (f g : Fin (n - m.1) → R) :
    IsTriangleInstance A m k f g =
      (∃ _ : k ≤ m, ∀ l₁ l₂ : Fin (n - m.1), l₂.1 ≤ l₁.1 →
        A ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have : k.1 ≤ m.1 := ‹k ≤ m›; omega⟩ =
          f l₂ - g ⟨l₁.1 - l₂.1, by omega⟩) := rfl

/-- Characterization of `IsTriangleInstance`. -/
theorem isTriangleInstance_iff {n : ℕ} {R : Type*} [AddCommGroup R] {A : Matrix (Fin n) (Fin n) R}
    {m k : Fin n} {f g : Fin (n - m.1) → R} :
    IsTriangleInstance A m k f g ↔
      ∃ _ : k ≤ m, ∀ l₁ l₂ : Fin (n - m.1), l₂.1 ≤ l₁.1 →
        A ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have : k.1 ≤ m.1 := ‹k ≤ m›; omega⟩ =
          f l₂ - g ⟨l₁.1 - l₂.1, by omega⟩ := .rfl

/-- Column ordering `k ≤ m` from `IsTriangleInstance A m k f g`. -/
theorem IsTriangleInstance.le {n : ℕ} {R : Type*} [AddCommGroup R] {A : Matrix (Fin n) (Fin n) R}
    {m k : Fin n} {f g : Fin (n - m.1) → R} (h : IsTriangleInstance A m k f g) : k ≤ m := h.1

/-- Entry evaluation from `IsTriangleInstance A m k f g`. -/
theorem IsTriangleInstance.entry_eq {n : ℕ} {R : Type*} [AddCommGroup R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (h : IsTriangleInstance A m k f g) {l₁ l₂ : Fin (n - m.1)} (hle : l₂.1 ≤ l₁.1) :
    A ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have := h.1; omega⟩ =
      f l₂ - g ⟨l₁.1 - l₂.1, by omega⟩ := h.2 l₁ l₂ hle

/-- Restricting a `(k, k)` triangle instance `(f, g)` down to `(m, k)` (`k ≤ m`). -/
theorem IsTriangleInstance.restrict_row {n : ℕ} {R : Type*} [AddCommGroup R]
    {A : Matrix (Fin n) (Fin n) R} {k m : Fin n} (hkm : k ≤ m)
    {f g : Fin (n - k.1) → R} (h : IsTriangleInstance A k k f g) :
    IsTriangleInstance A m k
      (fun l ↦ f ⟨l.1, by omega⟩) (fun l ↦ g ⟨(m.1 - k.1) + l.1, by omega⟩) := by
  refine ⟨hkm, fun l₁ l₂ hle ↦ ?_⟩
  have h1 := h.entry_eq (l₁ := ⟨(m.1 - k.1) + l₁.1, by omega⟩) (l₂ := ⟨l₂.1, by omega⟩)
    (by simp only; omega)
  have heq_i : (⟨k.1 + ((m.1 - k.1) + l₁.1), by omega⟩ : Fin n) = ⟨m.1 + l₁.1, by omega⟩ :=
    Fin.ext (by simp; omega)
  have heq_g : (⟨(m.1 - k.1) + l₁.1 - l₂.1, by omega⟩ : Fin (n - k.1)) =
      ⟨(m.1 - k.1) + (l₁.1 - l₂.1), by omega⟩ := Fin.ext (by simp; omega)
  simpa [heq_i, heq_g] using h1

/-- Shifting a `(k, k)` triangle instance `(f, g)` to `(k + 1, k + 1)`. -/
theorem IsTriangleInstance.succ {n : ℕ} {R : Type*} [AddCommGroup R]
    {A : Matrix (Fin n) (Fin n) R} {k : Fin n} (hk : k.1 + 1 < n)
    {f g : Fin (n - k.1) → R} (h : IsTriangleInstance A k k f g) :
    IsTriangleInstance A ⟨k.1 + 1, hk⟩ ⟨k.1 + 1, hk⟩
      (fun l ↦ f ⟨l.1 + 1, by have := l.isLt; dsimp only at this; omega⟩)
      (fun l ↦ g ⟨l.1, by have := l.isLt; dsimp only at this; omega⟩) := by
  refine ⟨le_rfl, fun l₁ l₂ hle ↦ ?_⟩
  have hl₁ : l₁.1 < n - (k.1 + 1) := l₁.isLt; have hl₂ : l₂.1 < n - (k.1 + 1) := l₂.isLt
  have h1 := h.entry_eq (l₁ := ⟨l₁.1 + 1, by omega⟩) (l₂ := ⟨l₂.1 + 1, by omega⟩)
    (Nat.succ_le_succ hle)
  have heq_i : (⟨k.1 + (l₁.1 + 1), by omega⟩ : Fin n) =
      ⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₁.1, by dsimp only; omega⟩ := Fin.ext (by simp; omega)
  have heq_j : (⟨k.1 + (l₂.1 + 1), by omega⟩ : Fin n) =
      ⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₂.1, by dsimp only; omega⟩ := Fin.ext (by simp; omega)
  have heq_g : (⟨(l₁.1 + 1) - (l₂.1 + 1), by omega⟩ : Fin (n - k.1)) =
      ⟨l₁.1 - l₂.1, by omega⟩ := Fin.ext (by simp)
  simpa [heq_i, heq_j, heq_g] using h1

/-- Parameter-free pivot array `A^p(m, k)` on the lower-triangular subtriangle headed at
`(m, k)`. -/
def pivotArray {n : ℕ} {R : Type*} [AddCommGroup R] (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if h : k ≤ m ∧ m ≤ i ∧ k ≤ j ∧ j.1 - k.1 ≤ i.1 - m.1 then
      if j = k then A m k
      else
        A i ⟨j.1 - 1, by omega⟩ +
          (A ⟨m.1 + (j.1 - k.1), by have := h.1; omega⟩ j -
            A ⟨m.1 + (j.1 - k.1) - 1, by have := h.1; omega⟩ ⟨j.1 - 1, by omega⟩)
    else A i j

/-- Definitional unfolding of `pivotArray`. -/
lemma pivotArray_def {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) (m k : Fin n) :
    pivotArray A m k =
      Matrix.of fun i j ↦
        if h : k ≤ m ∧ m ≤ i ∧ k ≤ j ∧ j.1 - k.1 ≤ i.1 - m.1 then
          if j = k then A m k
          else
            A i ⟨j.1 - 1, by omega⟩ +
              (A ⟨m.1 + (j.1 - k.1), by have := h.1; omega⟩ j -
                A ⟨m.1 + (j.1 - k.1) - 1, by have := h.1; omega⟩ ⟨j.1 - 1, by omega⟩)
        else A i j := rfl

/-- Entries outside the triangle headed at `(m, k)` are unchanged by `pivotArray A m k`. -/
theorem pivotArray_apply_of_not_mem {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) {m k i j : Fin n}
    (h : ¬ (k ≤ m ∧ m ≤ i ∧ k ≤ j ∧ j.1 - k.1 ≤ i.1 - m.1)) :
    pivotArray A m k i j = A i j := by
  rw [pivotArray_def, Matrix.of_apply, dite_eq_right h]

/-- In column `k` at rows `i ≥ m`, `pivotArray A m k i k` equals `A m k`. -/
theorem pivotArray_apply_col {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) {m k i : Fin n} (hkm : k ≤ m) (hmi : m ≤ i) :
    pivotArray A m k i k = A m k := by
  rw [pivotArray_def, Matrix.of_apply,
    dite_eq_left (⟨hkm, hmi, le_rfl, by simp⟩ : k ≤ m ∧ m ≤ i ∧ k ≤ k ∧ k.1 - k.1 ≤ i.1 - m.1),
    ite_eq_left rfl]

/-- Interior triangle entries `(i, j)` (`k < j`, `j - k ≤ i - m`) of `pivotArray A m k`. -/
theorem pivotArray_apply_inner {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) {m k i j : Fin n} (hkm : k ≤ m) (hmi : m ≤ i)
    (hkj : k < j) (hsub : j.1 - k.1 ≤ i.1 - m.1) :
    pivotArray A m k i j =
      A i ⟨j.1 - 1, by omega⟩ +
        (A ⟨m.1 + (j.1 - k.1), by omega⟩ j -
          A ⟨m.1 + (j.1 - k.1) - 1, by omega⟩ ⟨j.1 - 1, by omega⟩) := by
  rw [pivotArray_def, Matrix.of_apply,
    dite_eq_left (⟨hkm, hmi, hkj.le, hsub⟩ : k ≤ m ∧ m ≤ i ∧ k ≤ j ∧ j.1 - k.1 ≤ i.1 - m.1),
    ite_eq_right hkj.ne']

/-- On an `(m, k)` triangle instance `(f, g)`, column `k` of `pivotArray A m k` from `m` downward
equals `f 0 - g 0`. -/
theorem IsTriangleInstance.pivotArray_col_eq {n : ℕ} {R : Type*} [AddCommGroup R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (h : IsTriangleInstance A m k f g) {i : Fin n} (hmi : m ≤ i) :
    pivotArray A m k i k = f ⟨0, Nat.sub_pos_of_lt m.isLt⟩ - g ⟨0, Nat.sub_pos_of_lt m.isLt⟩ := by
  rw [pivotArray_apply_col A h.1 hmi]
  simpa using h.entry_eq (l₁ := ⟨0, Nat.sub_pos_of_lt m.isLt⟩)
    (l₂ := ⟨0, Nat.sub_pos_of_lt m.isLt⟩) le_rfl

/-- On an `(m, k)` triangle instance `(f, g)`, interior entries `(m + l₁, k + l₂)` (`0 < l₂ ≤ l₁`)
of `pivotArray A m k` equal `f l₂ - g (l₁ - l₂ + 1)`. -/
theorem IsTriangleInstance.pivotArray_inner_eq {n : ℕ} {R : Type*} [AddCommGroup R]
    {A : Matrix (Fin n) (Fin n) R} {m k : Fin n} {f g : Fin (n - m.1) → R}
    (h : IsTriangleInstance A m k f g) {l₁ l₂ : Fin (n - m.1)}
    (hl₂ : 0 < l₂.1) (hle : l₂.1 ≤ l₁.1) :
    pivotArray A m k ⟨m.1 + l₁.1, by omega⟩ ⟨k.1 + l₂.1, by have := h.1; omega⟩ =
      f l₂ - g ⟨l₁.1 - l₂.1 + 1, by omega⟩ := by
  have hkm := h.1
  rw [pivotArray_apply_inner A hkm (Fin.le_def.mpr (by simp))
    (Fin.lt_def.mpr (by simp; omega)) (by simp only; omega)]
  have h_prev := h.entry_eq (l₁ := l₁) (l₂ := ⟨l₂.1 - 1, by omega⟩) (by simp only; omega)
  have h_diag := h.entry_eq (l₁ := l₂) (l₂ := l₂) le_rfl
  have h_diag_prev := h.entry_eq (l₁ := ⟨l₂.1 - 1, by omega⟩)
    (l₂ := ⟨l₂.1 - 1, by omega⟩) le_rfl
  have heq₁ : (⟨k.1 + (l₂.1 - 1), by omega⟩ : Fin n) =
      ⟨(⟨k.1 + l₂.1, by omega⟩ : Fin n).1 - 1, by dsimp only; omega⟩ := Fin.ext (by simp; omega)
  have heq₂ : (⟨m.1 + l₂.1, by omega⟩ : Fin n) =
      ⟨m.1 + ((⟨k.1 + l₂.1, by omega⟩ : Fin n).1 - k.1), by dsimp only; omega⟩ := Fin.ext (by simp)
  have heq₃ : (⟨m.1 + (l₂.1 - 1), by omega⟩ : Fin n) =
      ⟨m.1 + ((⟨k.1 + l₂.1, by omega⟩ : Fin n).1 - k.1) - 1, by dsimp only; omega⟩ :=
    Fin.ext (by simp; omega)
  have heq_g : (⟨l₁.1 - (l₂.1 - 1), by omega⟩ : Fin (n - m.1)) =
      ⟨l₁.1 - l₂.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
  have heq_g0 : (⟨l₂.1 - l₂.1, by omega⟩ : Fin (n - m.1)) = ⟨0, Nat.sub_pos_of_lt m.isLt⟩ :=
    Fin.ext (by simp)
  have heq_g0' : (⟨l₂.1 - 1 - (l₂.1 - 1), by omega⟩ : Fin (n - m.1)) =
      ⟨0, Nat.sub_pos_of_lt m.isLt⟩ := Fin.ext (by simp)
  rw [← heq₁, ← heq₂, ← heq₃, h_prev, h_diag, h_diag_prev, heq_g, heq_g0, heq_g0']
  abel

/-- **Observation**: after pivoting on `(m, k)` (`k ≤ m`) inside a
`(k, k)` triangle instance `(f, g)`, column `k` from `m` downward equals `f 0 - g (m - k)` and
the `(k + 1, k + 1)` triangle is an instance of `(f', g')` dropping `f 0` and `g (m - k)`. -/
theorem IsTriangleInstance.pivotArray_subtriangle {n : ℕ} {R : Type*} [AddCommGroup R]
    {A : Matrix (Fin n) (Fin n) R} {k m : Fin n} (hkm : k ≤ m) (hk : k.1 + 1 < n)
    {f g : Fin (n - k.1) → R} (h : IsTriangleInstance A k k f g) :
    (∀ i : Fin n, m ≤ i →
      pivotArray A m k i k =
        f ⟨0, Nat.sub_pos_of_lt k.isLt⟩ - g ⟨m.1 - k.1, by omega⟩) ∧
    IsTriangleInstance (pivotArray A m k) ⟨k.1 + 1, hk⟩ ⟨k.1 + 1, hk⟩
      (fun l ↦ f ⟨l.1 + 1, by have := l.isLt; dsimp only at this; omega⟩)
      (fun d ↦ if d.1 < m.1 - k.1 then g ⟨d.1, by have := d.isLt; dsimp only at this; omega⟩
        else g ⟨d.1 + 1, by have := d.isLt; dsimp only at this; omega⟩) := by
  refine ⟨fun i hmi ↦ ?_, ⟨le_rfl, fun l₁ l₂ hle ↦ ?_⟩⟩
  · rw [pivotArray_apply_col A hkm hmi]
    have hm := h.entry_eq (l₁ := ⟨m.1 - k.1, by omega⟩)
      (l₂ := ⟨0, Nat.sub_pos_of_lt k.isLt⟩) (Nat.zero_le _)
    have heq_m : (⟨k.1 + (m.1 - k.1), by omega⟩ : Fin n) = m := Fin.ext (by simp; omega)
    simpa [heq_m] using hm
  · have hl₁ : l₁.1 < n - (k.1 + 1) := l₁.isLt; have hl₂ : l₂.1 < n - (k.1 + 1) := l₂.isLt
    dsimp only
    by_cases hd : l₁.1 - l₂.1 < m.1 - k.1
    · rw [ite_eq_left hd]
      have hnot : ¬ (k ≤ m ∧ m ≤ ⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₁.1, by dsimp only; omega⟩ ∧
          k ≤ ⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₂.1, by dsimp only; omega⟩ ∧
          (⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₂.1, by dsimp only; omega⟩ : Fin n).1 - k.1 ≤
            (⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₁.1, by dsimp only; omega⟩ : Fin n).1 - m.1) := by
        rintro ⟨_, _, _, hsub⟩; simp only at hsub; omega
      rw [pivotArray_apply_of_not_mem A hnot]
      exact (h.succ hk).entry_eq hle
    · rw [ite_eq_right hd]
      have h1 := (h.restrict_row hkm).pivotArray_inner_eq
        (l₁ := ⟨k.1 + 1 + l₁.1 - m.1, by omega⟩) (l₂ := ⟨l₂.1 + 1, by omega⟩)
        (Nat.succ_pos _) (by simp only; omega)
      have heq_i : (⟨m.1 + (k.1 + 1 + l₁.1 - m.1), by omega⟩ : Fin n) =
          ⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₁.1, by dsimp only; omega⟩ := Fin.ext (by simp; omega)
      have heq_j : (⟨k.1 + (l₂.1 + 1), by omega⟩ : Fin n) =
          ⟨(⟨k.1 + 1, hk⟩ : Fin n).1 + l₂.1, by dsimp only; omega⟩ := Fin.ext (by simp; omega)
      have heq_g : (⟨m.1 - k.1 + (k.1 + 1 + l₁.1 - m.1 - (l₂.1 + 1) + 1), by omega⟩ :
          Fin (n - k.1)) = ⟨l₁.1 - l₂.1 + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [heq_i, heq_j, heq_g] at h1; exact h1

end TrianglePivot


section OrigArray

/-- The generic lower-triangular weight array `A(a, e)` with `(i, j)` entry `a j - e (i - j)`
for `j ≤ i` and `0` strictly above the main diagonal. -/
def origArray {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if h : j ≤ i then a j - e ⟨i.1 - j.1, by omega⟩ else 0

/-- Definitional unfolding of `origArray`. -/
lemma origArray_def {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R) :
    origArray a e = Matrix.of fun i j ↦
      if h : j ≤ i then a j - e ⟨i.1 - j.1, by omega⟩ else 0 := rfl

/-- Evaluation of `origArray a e` on or below the main diagonal (`j ≤ i`). -/
@[simp, grind =]
theorem origArray_apply_of_le {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R)
    {i j : Fin n} (h : j ≤ i) : origArray a e i j = a j - e ⟨i.1 - j.1, by omega⟩ := by
  rw [origArray_def, Matrix.of_apply, dite_eq_left h]

/-- Entries of `origArray a e` strictly above the main diagonal (`i < j`) vanish. -/
@[simp, grind =]
theorem origArray_apply_of_lt {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R)
    {i j : Fin n} (h : i < j) : origArray a e i j = 0 := by
  rw [origArray_def, Matrix.of_apply, dite_eq_right (not_le_of_gt h)]

/-- Main-diagonal entries of `origArray a e` equal `a i - e 0`. -/
theorem origArray_diag {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R) (i : Fin n) :
    origArray a e i i = a i - e ⟨0, i.pos⟩ := by
  rw [origArray_apply_of_le a e le_rfl]; congr 2; ext; simp

/-- For any `k : Fin n`, the lower-triangular subtriangle of `origArray a e` headed at `(k, k)`
is a triangle instance of `(a_{k + ·}, e_{·})`. -/
theorem origArray_isTriangleInstance {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R)
    (k : Fin n) :
    IsTriangleInstance (origArray a e) k k
      (fun l ↦ a ⟨k.1 + l.1, by omega⟩) (fun l ↦ e ⟨l.1, by omega⟩) := by
  refine ⟨le_rfl, fun l₁ l₂ hle ↦ ?_⟩
  rw [origArray_apply_of_le a e (Fin.le_def.mpr (by simp; omega))]; congr 2; ext; simp; omega

/-- When `0 < n`, the full `(0, 0)`-triangle of `origArray a e` is an instance of `(a, e)`. -/
theorem origArray_isTriangleInstance_zero {n : ℕ} {R : Type*} [AddCommGroup R] (a e : Fin n → R)
    (hn : 0 < n) : IsTriangleInstance (origArray a e) ⟨0, hn⟩ ⟨0, hn⟩ a e := by
  simpa [Nat.zero_add] using origArray_isTriangleInstance a e ⟨0, hn⟩

end OrigArray

section InitialNetwork

private lemma fallingBasisPoly_castSucc_tail {R : Type*} [CommRing R] {n : ℕ}
    (e : Fin (n + 1) → R) (m : Fin (n + 1)) :
    fallingBasisPoly e m.castSucc = fallingBasisPoly (e ∘ Fin.castSucc) m := rfl

private lemma fallingBasisPoly_split_col_zero {R : Type*} [CommRing R] {n : ℕ}
    (a e : Fin (n + 1) → R) (m : Fin (n + 2)) :
    fallingBasisPoly e m =
      C (∏ i : Fin m.1, (a 0 - e ⟨i.1, by omega⟩)) +
      ∑ r : Fin m.1, C (∏ i : Fin (m.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) *
        (X - C (a 0)) * fallingBasisPoly (e ∘ Fin.castSucc) ⟨r.1, by omega⟩ := by
  refine Fin.induction ?_ ?_ m
  · rw [fallingBasisPoly_zero, Finset.prod_eq_one (fun i _ ↦ absurd i.2 (by simp)),
      Finset.sum_eq_zero (fun r _ ↦ absurd r.2 (by simp)), map_one, add_zero]
  · intro m ih; simp only [Fin.val_castSucc] at ih
    have hsplit : X - C (e m) = (X - C (a 0)) + C (a 0 - e m) := by simp only [map_sub]; ring
    rw [fallingBasisPoly_succ, hsplit, mul_add]
    nth_rw 1 [fallingBasisPoly_castSucc_tail e m]; nth_rw 1 [ih]
    have hconst : (∏ i : Fin m.1, (a 0 - e ⟨i.1, by omega⟩)) * (a 0 - e m) =
        ∏ i : Fin m.succ.1, (a 0 - e ⟨i.1, by omega⟩) := by
      simp only [Fin.val_succ]; rw [Fin.prod_univ_castSucc]; rfl
    have hterms : ∀ r : Fin m.1,
        (∏ i : Fin (m.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) * (a 0 - e m) =
        ∏ i : Fin (m.succ.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩) := fun r ↦ by
      have hsub : m.succ.1 - (r.1 + 1) = (m.1 - (r.1 + 1)) + 1 := by simp only [Fin.val_succ]; omega
      refine Eq.trans ?_ (Fintype.prod_equiv (finCongr hsub.symm) _ _ fun _ ↦ rfl)
      rw [Fin.prod_univ_castSucc]
      exact congrArg₂ (· * ·) rfl (congrArg (fun x ↦ a 0 - e x) (Fin.ext (by simp)))
    have hhead : fallingBasisPoly (e ∘ Fin.castSucc) m * (X - C (a 0)) =
        C (∏ i : Fin (m.succ.1 - (m.1 + 1)), (a 0 - e ⟨m.1 + 1 + i.1, by omega⟩)) *
          (X - C (a 0)) * fallingBasisPoly (e ∘ Fin.castSucc) ⟨m.1, m.isLt⟩ := by simp [mul_comm]
    have hsum := Fin.sum_univ_castSucc (n := m.1) fun r : Fin (m.1 + 1) ↦
      C (∏ i : Fin (m.succ.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) *
        (X - C (a 0)) * fallingBasisPoly (e ∘ Fin.castSucc) ⟨r.1, by omega⟩
    simp only [Fin.val_castSucc, Fin.val_last] at hsum
    rw [hhead, add_mul, ← C_mul, hconst, Finset.sum_mul, add_comm (C _ * _ * _), add_assoc]
    refine congrArg (_ + ·) (Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun r _ ↦ by
      rw [← hterms r, C_mul]; ring)) hsum.symm)

private lemma basisChangeMatrix_succ_col_split {R : Type*} [CommRing R] {n : ℕ}
    (a e : Fin (n + 1) → R) (m : Fin (n + 2)) (k : Fin (n + 1)) :
    basisChangeMatrix R a e m k.succ =
      ∑ r : Fin m.1, (∏ i : Fin (m.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) *
        basisChangeMatrix R (a ∘ Fin.succ) (e ∘ Fin.castSucc) ⟨r.1, by omega⟩ k := by
  let a' := a ∘ Fin.succ; let e' := e ∘ Fin.castSucc
  let c : Fin (n + 2) → R := Fin.cons (∏ i : Fin m.1, (a 0 - e ⟨i.1, by omega⟩))
    fun j : Fin (n + 1) ↦ ∑ r : Fin m.1, (∏ i : Fin (m.1 - (r.1 + 1)),
      (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) * basisChangeMatrix R a' e' ⟨r.1, by omega⟩ j
  have hc : basisChangeMatrix R a e m = c := by
    refine (basisChangeMatrix_eq_iff a e m c).mpr ?_
    rw [fallingBasisPoly_split_col_zero a e m, Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, fallingBasisPoly_zero, mul_one]; congr 1
    simp_rw [map_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, fallingBasisPoly_eq_sum_basisChangeMatrix a' e' ⟨r.1, by omega⟩,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [fallingBasisPoly_succ_head a j, C_mul]; ring
  simpa [c] using congrFun hc k.succ

private lemma gridPathMatrix_origArray_col_zero {n : ℕ} {R : Type*} [CommRing R]
    (a e : Fin (n + 1) → R) (m : Fin (n + 2)) :
    gridPathMatrix (origArray a e) m 0 = ∏ i : Fin m.1, (a 0 - e ⟨i.1, by omega⟩) := by
  rw [gridPathMatrix_eq_sum_antitone _ (Fin.zero_le m)]
  refine (Fintype.sum_eq_single ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩ fun g hg ↦
    absurd (Subtype.ext (funext fun i ↦ Fin.ext (by simpa using g.2.2 i))) hg).trans
      (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [origArray_apply_of_le a e (Fin.zero_le _)]; congr 2; ext; simp

private lemma card_fin_filter_lt {d : ℕ} (t : ℕ) (ht : t ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.1 < t).card = t := by
  have heq : Finset.univ.filter (fun i : Fin d ↦ i.1 < t) = (Finset.range t).attach.image
      fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) ht⟩ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨_, hx, hxi⟩ ↦ hxi ▸ hx⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]

private lemma antitone_pos_iff_lt_card {d N : ℕ} (g : Fin d → Fin (N + 1)) (hg : Antitone g)
    (i : Fin d) :
    0 < (g i).1 ↔ i.1 < (Finset.univ.filter fun j : Fin d ↦ 0 < (g j).1).card := by
  let S := Finset.univ.filter fun j : Fin d ↦ 0 < (g j).1
  refine ⟨fun hi ↦ lt_of_lt_of_le (Nat.lt_succ_self i.1) ?_, fun hi ↦ by_contra fun hnot ↦ ?_⟩
  · rw [Nat.succ_eq_add_one, ← card_fin_filter_lt (i.1 + 1) i.2]
    exact Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le hi (hg (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))⟩
  · have hsub : S ⊆ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1) := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
      by_contra hle; exact hnot (lt_of_lt_of_le hj (hg (Fin.le_def.mpr (not_lt.mp hle))))
    exact absurd (hi.trans_le ((Finset.card_le_card hsub).trans
      (card_fin_filter_lt i.1 i.2.le).le)) (lt_irrefl _)

private lemma gridPathMatrix_origArray_succ_col {n : ℕ} {R : Type*} [CommRing R]
    (a e : Fin (n + 1) → R) {m : Fin (n + 2)} {k : Fin (n + 1)} (hkm : k.succ ≤ m) :
    gridPathMatrix (origArray a e) m k.succ = ∑ r : Fin m.1,
      (∏ i : Fin (m.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) *
        gridPathMatrix (origArray (a ∘ Fin.succ) (e ∘ Fin.castSucc)) ⟨r.1, by omega⟩ k := by
  let a' := a ∘ Fin.succ; let e' := e ∘ Fin.castSucc
  have hsplit_sum : (∑ r : Fin m.1, (∏ i : Fin (m.1 - (r.1 + 1)),
        (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) *
      gridPathMatrix (origArray a' e') ⟨r.1, by omega⟩ k) =
      ∑ r : {r : Fin m.1 // k.1 ≤ r.1}, (∏ i : Fin (m.1 - (r.1.1 + 1)),
        (a 0 - e ⟨r.1.1 + 1 + i.1, by omega⟩)) *
        gridPathMatrix (origArray a' e') ⟨r.1.1, by omega⟩ k := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m.1 ↦ k.1 ≤ r.1)]
    have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin m.1 ↦ ¬ k.1 ≤ r.1),
        (∏ i : Fin (m.1 - (r.1 + 1)), (a 0 - e ⟨r.1 + 1 + i.1, by omega⟩)) *
          gridPathMatrix (origArray a' e') ⟨r.1, by omega⟩ k = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by rw [gridPathMatrix_eq_zero_of_lt _
        (Fin.lt_def.mpr (not_le.mp (Finset.mem_filter.mp hr).2)), mul_zero]
    rw [hzero, add_zero]
    exact Finset.sum_bij (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun r _ ↦ ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsplit_sum, gridPathMatrix_eq_sum_antitone (origArray a e) hkm]
  let d := m.1 - k.succ.1
  let G := {g : Fin d → Fin (n + 1) // Antitone g ∧ ∀ i, (g i).1 ≤ k.succ.1}
  let RIdx := {r : Fin m.1 // k.1 ≤ r.1}
  let fiberMap : G → RIdx := fun g ↦
    let t := (Finset.univ.filter fun i : Fin d ↦ 0 < (g.1 i).1).card
    have ht : t ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    ⟨⟨k.1 + t, by have : k.1 + 1 ≤ m.1 := hkm; simp only [d, Fin.val_succ] at ht ⊢; omega⟩, by simp⟩
  symm; rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fiberMap) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrk : k ≤ (⟨r.1.1, by have := r.1.2; have := m.2; omega⟩ : Fin (n + 1)) := Fin.le_def.mpr r.2
  rw [gridPathMatrix_eq_sum_antitone (origArray a' e') hrk, Finset.mul_sum]
  let t := r.1.1 - k.1
  have ht_le : t ≤ d := by have := r.1.2; have := r.2; simp only [t, d, Fin.val_succ]; omega
  refine Finset.sum_bij
    (fun g' _ ↦ ⟨fun i ↦ if h : i.1 < t then (g'.1 ⟨i.1, h⟩).succ else 0,
      fun i j hij ↦ by
        by_cases hj : j.1 < t
        · have hi : i.1 < t := lt_of_le_of_lt hij hj
          simp only [dite_eq_left hi, dite_eq_left hj, Fin.succ_le_succ_iff]
          exact g'.2.1 (Fin.le_def.mpr hij)
        · by_cases hi : i.1 < t <;> simp [hi, hj],
      fun i ↦ by
        by_cases hi : i.1 < t
        · simp only [dite_eq_left hi, Fin.val_succ]; exact Nat.succ_le_succ (g'.2.2 _)
        · simp only [dite_eq_right hi, Fin.val_zero]; exact Nat.zero_le _⟩)
    (fun g' _ ↦ by
      have hfilt : (Finset.univ.filter fun i : Fin d ↦
          0 < (if h : i.1 < t then (g'.1 ⟨i.1, h⟩).succ else 0).1) =
          Finset.univ.filter fun i : Fin d ↦ i.1 < t := by
        ext i; by_cases hi : i.1 < t <;> simp [hi]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext1; ext1; simp only [fiberMap, hfilt, card_fin_filter_lt t ht_le]
      have := r.2; simp only [t]; omega)
    (fun g₁ _ g₂ _ h ↦ by
      ext i; have hi := congrArg (fun x : G ↦ x.1 ⟨i.1, lt_of_lt_of_le i.2 ht_le⟩) h
      have hilt : i.1 < t := i.2; simp only [dite_eq_left hilt] at hi
      exact congrArg Fin.val (Fin.succ_inj.mp hi))
    (fun g hg ↦ by
      have hcard : (Finset.univ.filter fun i : Fin d ↦ 0 < (g.1 i).1).card = t := by
        have hfr := congrArg (fun x : RIdx ↦ x.1.1) (Finset.mem_filter.mp hg).2
        simp only [fiberMap] at hfr; have := r.2; simp only [t]; omega
      have hpos : ∀ i : Fin t, 0 < (g.1 ⟨i.1, lt_of_lt_of_le i.2 ht_le⟩).1 := fun i ↦
        (antitone_pos_iff_lt_card g.1 g.2.1 _).mpr (hcard.symm ▸ i.2)
      refine ⟨⟨fun i ↦ ⟨(g.1 ⟨i.1, lt_of_lt_of_le i.2 ht_le⟩).1 - 1, by
          have := (g.1 ⟨i.1, lt_of_lt_of_le i.2 ht_le⟩).2; have := hpos i; omega⟩,
        fun i j hij ↦ Fin.le_def.mpr (by
          have hij' : (⟨i.1, lt_of_lt_of_le i.2 ht_le⟩ : Fin d) ≤
              ⟨j.1, lt_of_lt_of_le j.2 ht_le⟩ := hij
          have := Fin.le_def.mp (g.2.1 hij'); dsimp only; omega),
        fun i ↦ Nat.sub_le_of_le_add (g.2.2 ⟨i.1, lt_of_lt_of_le i.2 ht_le⟩)⟩,
        Finset.mem_univ _, ?_⟩
      ext i; by_cases hi : i.1 < t
      · have hpi := (antitone_pos_iff_lt_card g.1 g.2.1 i).mpr (hcard.symm ▸ hi)
        have hgi : (⟨(⟨i.1, hi⟩ : Fin t).1, lt_of_lt_of_le hi ht_le⟩ : Fin d) = i := Fin.ext rfl
        simp only [dite_eq_left hi, Fin.val_succ, hgi]; exact Nat.sub_add_cancel hpi
      · have hz := mt (antitone_pos_iff_lt_card g.1 g.2.1 i).mp (by rw [hcard]; exact hi)
        simp only [dite_eq_right hi, Fin.val_zero]; omega)
    (fun g' _ ↦ by
      have hd_eq : d = t + (m.1 - (r.1.1 + 1)) := by
        have := r.1.2; have := r.2; simp only [d, t, Fin.val_succ]; omega
      have hpe := Fintype.prod_equiv (finCongr hd_eq)
        (fun i : Fin d ↦ origArray a e ⟨k.succ.1 + i.1, by omega⟩
          (if h : i.1 < t then (g'.1 ⟨i.1, h⟩).succ else 0))
        (fun x : Fin (t + (m.1 - (r.1.1 + 1))) ↦ origArray a e ⟨k.succ.1 + x.1, by omega⟩
          (if h : x.1 < t then (g'.1 ⟨x.1, h⟩).succ else 0))
        (fun _ ↦ congrArg₂ (origArray a e) (Fin.ext rfl) rfl)
      have h_rhs : (∏ i : Fin d, origArray a e ⟨k.succ.1 + i.1, by omega⟩
            (if h : i.1 < t then (g'.1 ⟨i.1, h⟩).succ else 0)) =
          (∏ i : Fin t, origArray a e ⟨k.succ.1 + i.1, by omega⟩ (g'.1 i).succ) *
            (∏ j : Fin (m.1 - (r.1.1 + 1)),
              origArray a e ⟨k.succ.1 + (t + j.1), by omega⟩ 0) :=
        hpe.trans ((Fin.prod_univ_add _).trans (congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ ↦ by
            have hi : i.1 < t := i.2; simp only [Fin.val_castAdd, dite_eq_left hi]; rfl)
          (Finset.prod_congr rfl fun j _ ↦ by
            have hnot : ¬ (t + j.1 < t) := by omega
            simp only [Fin.val_natAdd, dite_eq_right hnot])))
      conv_rhs => rw [h_rhs, mul_comm]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
        (Finset.prod_congr rfl fun i _ ↦ ?_)
      · rw [origArray_apply_of_le a e (Fin.zero_le _)]
        congr 2; ext; have := r.2; simp only [t, Fin.val_succ, Fin.val_zero]; omega
      · have hle1 : (g'.1 i).1 ≤ k.1 := g'.2.2 i
        rw [origArray_apply_of_le a e (Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)),
          origArray_apply_of_le a' e' (Fin.le_def.mpr (by simp only; omega))]
        simp only [a', e', Function.comp_apply, Fin.val_succ]; congr 2; ext; simp; omega)

/-- **Initial network construction**:
the path matrix of `origArray a e` equals `basisChangeMatrix R a e`. -/
theorem gridPathMatrix_origArray {n : ℕ} {R : Type*} [CommRing R] (a e : Fin n → R) :
    gridPathMatrix (origArray a e) = basisChangeMatrix R a e := by
  induction n with
  | zero => ext m k; rw [Fin.eq_zero m, Fin.eq_zero k, gridPathMatrix_diag,
      basisChangeMatrix_zero_zero]
  | succ n ih =>
    ext m k; rcases lt_or_ge m k with hmk | hkm
    · rw [gridPathMatrix_eq_zero_of_lt _ hmk, basisChangeMatrix_eq_zero_of_lt _ _ hmk]
    · cases k using Fin.cases with
      | zero => rw [gridPathMatrix_origArray_col_zero a e m,
          basisChangeMatrix_col_zero a e m (Nat.succ_pos n)]; rfl
      | succ k₀ => rw [gridPathMatrix_origArray_succ_col a e hkm,
          basisChangeMatrix_succ_col_split a e m k₀, ih]

/-- Entrywise form of `gridPathMatrix_origArray`. -/
theorem gridPathMatrix_origArray_apply {n : ℕ} {R : Type*} [CommRing R]
    (a e : Fin n → R) (m k : Fin (n + 1)) :
    gridPathMatrix (origArray a e) m k = basisChangeMatrix R a e m k :=
  congrFun (congrFun (gridPathMatrix_origArray a e) m) k

end InitialNetwork

end Papers.arxiv_2208_12375
