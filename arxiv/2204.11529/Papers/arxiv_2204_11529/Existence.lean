/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Führer, "Filling space with
   hypercubes of two sizes -- The pythagorean tiling in higher dimensions", arXiv:2204.11529v2,
   https://arxiv.org/abs/2204.11529v2, DOI: https://doi.org/10.1112/mtk.12152. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypercubeTiling.Basic
public import Papers.arxiv_2204_11529.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2 (Existence) of Führer's Higher-Dimensional Pythagorean Tiling

Formalizes Section 2 of Jakob Führer, *Filling space with hypercubes of two sizes -- The
pythagorean tiling in higher dimensions* (`arXiv:2204.11529v2`) under standard Lean axioms,
establishing the existence of a unilateral lattice hypercube tiling of `ℝⁿ` (`n ≥ 2`) by
hypercubes of any two distinct positive side lengths.

Following the paper's notation:
- In the Section 2 body (`A`, `A₁`, Claims 1–4, Lemma 1, Remark 3, Lemma 2), `0 < p < q` denotes
  small side `p` and big side `q`.
- In Theorem 2, `0 < q < p` denotes big side `p` and small side `q`,
  realized by `standardPythagoreanTiling n q p`.

## Main declarations

- `Papers.arxiv_2204_11529.pythagoreanMatrix_det`: Claim 4, `det A = q ^ n + p ^ n` (`n ≥ 1`).
- `Papers.arxiv_2204_11529.pythagoreanColA`, `Papers.arxiv_2204_11529.pythagoreanColB`:
  columns `a_k` of `A` and `b_l` of `A₁`, all in `matrixLattice (pythagoreanMatrix n p q)`.
- `Papers.arxiv_2204_11529.claim1_reduce_strip`,
  `Papers.arxiv_2204_11529.claim2_reduce_above`,
  `Papers.arxiv_2204_11529.claim3_reduce_below`: Claims 1–3 of Lemma 1.
- `Papers.arxiv_2204_11529.exists_vadd_mem_pythagoreanHalfOpenDomain`: every point of `ℝⁿ` has
  a lattice translate in `[0, q)^n ∪ ([0, p)^{n-1} × [q, q + p))`.
- `Papers.arxiv_2204_11529.volume_pythagoreanHalfOpenDomain`,
  `Papers.arxiv_2204_11529.volume_pythagoreanDomain`: exact volume `q ^ n + p ^ n`.
- `Papers.arxiv_2204_11529.lemma1_halfOpen_isAddFundamentalDomain`,
  `Papers.arxiv_2204_11529.lemma1_isAddFundamentalDomain`: Lemma 1.
- `Papers.arxiv_2204_11529.remark3_disjoint_interior_vadd`: Remark 3 (disjointness of nonzero
  lattice translates of the interior of the fundamental domain).
- `Papers.arxiv_2204_11529.isHypercubeTiling_standardPythagoreanTiling`,
  `Papers.arxiv_2204_11529.isLatticeHypercubeTiling_standardPythagoreanTiling`.
- `Papers.arxiv_2204_11529.lemma2_scaled_basis_not_mem_lattice`,
  `Papers.arxiv_2204_11529.isUnilateral_standardPythagoreanTiling`: Lemma 2 and unilaterality.
- `Papers.arxiv_2204_11529.exists_unilateral_lattice_tiling_two_sizes`,
  `Papers.arxiv_2204_11529.theorem2_existence`: Theorem 2.

## Source correspondence

- `paper.tex`: Section 2 (Theorem 2, Matrix `A`,
  Lemma 1 with Claims 1–4, Remark 3, Lemma 2).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry MeasureTheory
open scoped Matrix Pointwise

/-! ### Claim 4: Determinant of the Pythagorean matrix `A` -/

/-- For every `n ≥ 1` and `p, q : ℝ`, the Pythagorean lattice matrix `pythagoreanMatrix n p q`
has determinant `q ^ n + p ^ n`. -/
theorem pythagoreanMatrix_det {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) :
    (pythagoreanMatrix n p q).det = q ^ n + p ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases k with
  | zero => rw [Matrix.det_fin_one]; simp [pythagoreanMatrix_apply]
  | succ m =>
    rw [Matrix.det_succ_row_zero]
    have h0_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := fun h ↦ by
      have := congr_arg Fin.val h; simp at this
    have hrow : ∀ j : Fin (m + 2),
        pythagoreanMatrix (m + 2) p q 0 j =
          if j = 0 then q else if j = Fin.last (m + 1) then p else 0 := fun j ↦ by
      rw [pythagoreanMatrix_apply]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjl : j = Fin.last (m + 1)
        · subst hjl; simp [h0_ne_last, h0_ne_last.symm]
        · have hjv : j.val + 1 ≠ m + 2 := fun h ↦
            hjl (Fin.ext (by simp [Fin.val_last]; omega))
          have h0ne : (0 : Fin (m + 2)) ≠ j := Ne.symm hj0
          simp only [hj0, hjl, h0ne, hjv, ↓reduceIte, Fin.val_zero, Nat.zero_ne_add_one,
            and_false, mul_zero, sub_self]
    have hsum :
        (∑ j : Fin (m + 2),
          (-1 : ℝ) ^ (j : ℕ) * pythagoreanMatrix (m + 2) p q 0 j *
            ((pythagoreanMatrix (m + 2) p q).submatrix Fin.succ j.succAbove).det) =
          (-1 : ℝ) ^ (0 : ℕ) * pythagoreanMatrix (m + 2) p q 0 0 *
            ((pythagoreanMatrix (m + 2) p q).submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det +
          (-1 : ℝ) ^ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) *
            pythagoreanMatrix (m + 2) p q 0 (Fin.last (m + 1)) *
            ((pythagoreanMatrix (m + 2) p q).submatrix Fin.succ
              (Fin.last (m + 1)).succAbove).det := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last (m + 1)} : Finset (Fin (m + 2))))]
      · rw [Finset.sum_pair h0_ne_last, Fin.val_zero]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        rw [hrow j, ite_eq_right hj.1, ite_eq_right hj.2, mul_zero, zero_mul]
    rw [hsum, hrow 0, hrow (Fin.last (m + 1)), ite_eq_left rfl, ite_eq_right h0_ne_last.symm,
      ite_eq_left rfl]
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (pythagoreanMatrix (m + 2) p q).submatrix Fin.succ (0 : Fin (m + 2)).succAbove
    let M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      (pythagoreanMatrix (m + 2) p q).submatrix Fin.succ (Fin.last (m + 1)).succAbove
    have hM₁_lower : M₁.IsLowerTriangular := fun i j hij ↦ by
      have hlt : i.val < j.val := hij
      change pythagoreanMatrix (m + 2) p q i.succ ((0 : Fin (m + 2)).succAbove j) = 0
      rw [Fin.succAbove_zero, pythagoreanMatrix_apply]
      have hne : i.succ ≠ j.succ := fun h ↦ by have := congr_arg Fin.val h; simp at this; omega
      have h1 : i.val ≠ j.val + 1 := by omega
      simp [hne, h1]
    have hM₁_det : M₁.det = q ^ (m + 1) := by
      rw [Matrix.det_of_isLowerTriangular M₁ hM₁_lower]
      have hdiag : ∀ i : Fin (m + 1), M₁ i i = q := fun i ↦ by
        change pythagoreanMatrix (m + 2) p q i.succ ((0 : Fin (m + 2)).succAbove i) = q
        rw [Fin.succAbove_zero, pythagoreanMatrix_apply]; simp
      simp [hdiag]
    have hM₂_upper : M₂.IsUpperTriangular := fun i j hij ↦ by
      have hlt : j.val < i.val := hij
      change pythagoreanMatrix (m + 2) p q i.succ ((Fin.last (m + 1)).succAbove j) = 0
      rw [Fin.succAbove_last, pythagoreanMatrix_apply]
      have hne : i.succ ≠ j.castSucc := fun h ↦ by
        have := congr_arg Fin.val h; simp at this; omega
      have h1 : i.val ≠ j.val := by omega
      simp [hne, h1]
    have hM₂_det : M₂.det = (-p) ^ (m + 1) := by
      rw [Matrix.det_of_isUpperTriangular hM₂_upper]
      have hdiag : ∀ i : Fin (m + 1), M₂ i i = -p := fun i ↦ by
        change pythagoreanMatrix (m + 2) p q i.succ ((Fin.last (m + 1)).succAbove i) = -p
        rw [Fin.succAbove_last, pythagoreanMatrix_apply]
        have hne : i.succ ≠ i.castSucc := fun h ↦ by have := congr_arg Fin.val h; simp at this
        simp [hne]
      simp [hdiag]
    change (-1 : ℝ) ^ (0 : ℕ) * q * M₁.det +
      (-1 : ℝ) ^ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) * p * M₂.det =
      q ^ (m + 2) + p ^ (m + 2)
    rw [hM₁_det, hM₂_det, Fin.val_last]
    have hneg : (-1 : ℝ) ^ (m + 1) * (-p) ^ (m + 1) = p ^ (m + 1) := by rw [← mul_pow]; simp
    calc (-1 : ℝ) ^ 0 * q * q ^ (m + 1) + (-1 : ℝ) ^ (m + 1) * p * (-p) ^ (m + 1)
        = q * q ^ (m + 1) + p * ((-1 : ℝ) ^ (m + 1) * (-p) ^ (m + 1)) := by ring
      _ = q * q ^ (m + 1) + p * p ^ (m + 1) := by rw [hneg]
      _ = q ^ (m + 2) + p ^ (m + 2) := by rw [← pow_succ', ← pow_succ']

/-- For `n ≥ 1` and `p, q > 0`, `pythagoreanMatrix n p q` is nonsingular. -/
theorem pythagoreanMatrix_det_ne_zero {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (pythagoreanMatrix n p q).det ≠ 0 := by
  rw [pythagoreanMatrix_det hn p q]; positivity

/-! ### Columns `a_k` of `A` and `b_l` of `A₁` -/

/-- Column `j` of `pythagoreanMatrix n p q`. -/
@[expose] def pythagoreanColA (n : ℕ) (p q : ℝ) (j : Fin n) : Fin n → ℝ :=
  fun i ↦ pythagoreanMatrix n p q i j

theorem pythagoreanColA_def (n : ℕ) (p q : ℝ) (j : Fin n) :
    pythagoreanColA n p q j = fun i ↦ pythagoreanMatrix n p q i j := rfl

@[simp, grind =]
theorem pythagoreanColA_apply {n : ℕ} (p q : ℝ) (j i : Fin n) :
    pythagoreanColA n p q j i = pythagoreanMatrix n p q i j := rfl

/-- Every column of `pythagoreanMatrix n p q` belongs to `matrixLattice (pythagoreanMatrix n p q)`.
-/
theorem pythagoreanColA_mem_matrixLattice {n : ℕ} (p q : ℝ) (j : Fin n) :
    pythagoreanColA n p q j ∈ matrixLattice (pythagoreanMatrix n p q) := by
  rw [mem_matrixLattice_iff]
  refine ⟨Pi.single j (1 : ℤ), ?_⟩
  have hcast : (fun k : Fin n ↦ (((Pi.single j (1 : ℤ) : Fin n → ℤ) k : ℤ) : ℝ)) =
      Pi.single j (1 : ℝ) := by
    ext k; by_cases hkj : k = j <;> simp [hkj]
  rw [hcast, Matrix.mulVec_single_one]; rfl

/-- Auxiliary lattice column vector `b_l` with coordinates `p - q` for `i < l`, `p` at `i = l`,
`0` for `l < i < n - 1`, and an additional `q` in the last coordinate `n - 1`. -/
@[expose] def pythagoreanColB (n : ℕ) (p q : ℝ) (l : Fin n) : Fin n → ℝ :=
  fun i ↦
    (if i.val < l.val then p - q else if i.val = l.val then p else 0) +
      (if i.val + 1 = n then q else 0)

theorem pythagoreanColB_def (n : ℕ) (p q : ℝ) (l : Fin n) :
    pythagoreanColB n p q l =
      fun i ↦
        (if i.val < l.val then p - q else if i.val = l.val then p else 0) +
          (if i.val + 1 = n then q else 0) := rfl

@[simp, grind =]
theorem pythagoreanColB_apply {n : ℕ} (p q : ℝ) (l i : Fin n) :
    pythagoreanColB n p q l i =
      (if i.val < l.val then p - q else if i.val = l.val then p else 0) +
        (if i.val + 1 = n then q else 0) := rfl

/-- For `n ≥ 2`, the initial auxiliary vector `pythagoreanColB n p q 0` equals the last column
`pythagoreanColA n p q (n - 1)` of `pythagoreanMatrix n p q`. -/
theorem pythagoreanColB_zero {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) :
    pythagoreanColB n p q ⟨0, by omega⟩ = pythagoreanColA n p q ⟨n - 1, by omega⟩ := by
  ext i
  rw [pythagoreanColB_apply, pythagoreanColA_apply, congr_fun (pythagoreanMatrix_col_last hn p q) i]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Nat.not_lt_zero, ↓reduceIte]
  by_cases hi0 : i = ⟨0, by omega⟩
  · subst hi0
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp at this; omega
    have hlast : (0 : ℕ) + 1 ≠ n := by omega
    simp [hne, hlast]
  · by_cases hil : i = ⟨n - 1, by omega⟩
    · subst hil
      have h0 : n - 1 ≠ 0 := by omega
      have hlast : (n - 1) + 1 = n := by omega
      simp [hi0, h0, hlast]
    · have h0 : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      have hlast : i.val + 1 ≠ n := fun h ↦ hil (Fin.ext (by dsimp; omega))
      simp [hi0, hil, h0, hlast]

/-- Recurrence `pythagoreanColB n p q (l + 1) = pythagoreanColB n p q l - pythagoreanColA n p q l`
for `l.val + 1 < n`. -/
theorem pythagoreanColB_succ {n : ℕ} (p q : ℝ) (l : Fin n) (hl : l.val + 1 < n) :
    pythagoreanColB n p q ⟨l.val + 1, hl⟩ =
      pythagoreanColB n p q l - pythagoreanColA n p q l := by
  ext i
  rw [Pi.sub_apply, pythagoreanColB_apply, pythagoreanColB_apply, pythagoreanColA_apply,
    congr_fun (pythagoreanMatrix_col_lt p q l hl) i]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hlt : i.val < l.val
  · have h1 : i.val < l.val + 1 := by omega
    have hne1 : i ≠ l := fun h ↦ by subst h; omega
    have hne2 : i ≠ ⟨l.val + 1, hl⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
    simp [hlt, h1, hne1, hne2]
  · by_cases heq : i.val = l.val
    · have hi : i = l := Fin.ext heq; subst hi
      have hne2 : i ≠ ⟨i.val + 1, hl⟩ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp at this; omega
      simp [hne2]; ring
    · by_cases hs : i.val = l.val + 1
      · have hi : i = ⟨l.val + 1, hl⟩ := Fin.ext hs; subst hi
        have hne1 : (⟨l.val + 1, hl⟩ : Fin n) ≠ l := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp [hne1]; ring
      · have hne1 : i ≠ l := fun h ↦ heq (congr_arg Fin.val h)
        have hne2 : i ≠ ⟨l.val + 1, hl⟩ := fun h ↦ hs (congr_arg Fin.val h)
        have hnotlt : ¬ i.val < l.val + 1 := by omega
        simp [hlt, heq, hs, hne1, hne2, hnotlt]

/-- For `n ≥ 2`, every auxiliary vector `pythagoreanColB n p q l` belongs to
`matrixLattice (pythagoreanMatrix n p q)`. -/
theorem pythagoreanColB_mem_matrixLattice {n : ℕ} (hn : 2 ≤ n) (p q : ℝ) (l : Fin n) :
    pythagoreanColB n p q l ∈ matrixLattice (pythagoreanMatrix n p q) := by
  have hind : ∀ (k : ℕ) (hk : k < n),
      pythagoreanColB n p q ⟨k, hk⟩ ∈ matrixLattice (pythagoreanMatrix n p q) := fun k ↦ by
    induction k with
    | zero =>
      intro hk
      rw [show (⟨0, hk⟩ : Fin n) = ⟨0, by omega⟩ from rfl, pythagoreanColB_zero hn]
      exact pythagoreanColA_mem_matrixLattice p q ⟨n - 1, by omega⟩
    | succ k ih =>
      intro hk
      rw [pythagoreanColB_succ p q ⟨k, by omega⟩ hk]
      exact (matrixLattice _).sub_mem (ih (by omega))
        (pythagoreanColA_mem_matrixLattice p q ⟨k, by omega⟩)
  exact hind l.val l.isLt

/-! ### Claims 1–3 and lattice reduction into the fundamental domain -/

/-- For `0 < q`, every `x : Fin n → ℝ` admits a translate by an element of
`matrixLattice (pythagoreanMatrix n p q)` whose first `n - 1` coordinates lie in `[0, q)`. -/
theorem claim1_reduce_strip {n : ℕ} {p q : ℝ} (hq : 0 < q) (x : Fin n → ℝ) :
    ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
      ∀ i : Fin n, i.val + 1 < n → (x + v) i ∈ Set.Ico 0 q := by
  have hind : ∀ (k : ℕ), k + 1 ≤ n →
      ∃ v ∈ matrixLattice (pythagoreanMatrix n p q),
        ∀ i : Fin n, i.val < k → (x + v) i ∈ Set.Ico 0 q := fun k ↦ by
    induction k with
    | zero =>
      intro _; exact ⟨0, (matrixLattice _).zero_mem, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hv, hstrip⟩ := ih (by omega)
      let y : Fin n → ℝ := x + v
      let k' : Fin n := ⟨k, by omega⟩
      have hk' : k'.val + 1 < n := by dsimp [k']; omega
      let m : ℤ := -⌊y k' / q⌋
      let v' : Fin n → ℝ := v + m • pythagoreanColA n p q k'
      refine ⟨v', (matrixLattice _).add_mem hv
        ((matrixLattice _).zsmul_mem (pythagoreanColA_mem_matrixLattice p q k') m), fun i hi ↦ ?_⟩
      have hcoord : (x + v') i = y i + (m : ℝ) * pythagoreanColA n p q k' i := by
        simp [v', y, add_assoc, zsmul_eq_mul]
      rw [hcoord, pythagoreanColA_apply, congr_fun (pythagoreanMatrix_col_lt p q k' hk') i]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i.val < k
      · have hne1 : i ≠ k' := fun h ↦ by have := congr_arg Fin.val h; dsimp [k'] at this; omega
        have hne2 : i ≠ ⟨k'.val + 1, hk'⟩ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [k'] at this; omega
        simp only [hne1, hne2, ↓reduceIte, mul_zero, sub_self, add_zero]
        exact hstrip i hik
      · have heq : i = k' := Fin.ext (by dsimp [k']; omega)
        subst heq
        have hne2 : k' ≠ ⟨k'.val + 1, hk'⟩ := fun h ↦ by
          have := congr_arg Fin.val h; dsimp at this; omega
        simp only [↓reduceIte, mul_one, hne2, mul_zero, sub_zero]
        have h1 : (⌊y k' / q⌋ : ℝ) * q ≤ y k' := (le_div_iff₀ hq).mp (Int.floor_le _)
        have h2 : y k' < ((⌊y k' / q⌋ : ℝ) + 1) * q :=
          (div_lt_iff₀ hq).mp (Int.lt_floor_add_one _)
        rw [show (m : ℝ) = -(⌊y k' / q⌋ : ℝ) by simp [m]]
        exact ⟨by linarith, by linarith⟩
  cases n with
  | zero => exact ⟨0, (matrixLattice _).zero_mem, fun i ↦ i.elim0⟩
  | succ m =>
    obtain ⟨v, hv, hstrip⟩ := hind m (le_refl (m + 1))
    exact ⟨v, hv, fun i hi ↦ hstrip i (by omega)⟩

/-- Shared strip-preservation step for subtracting `b_l` when `l` is the first index with
`p ≤ x l`. -/
private lemma sub_colB_strip_mem {n : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {x : Fin n → ℝ} (hx_strip : ∀ i : Fin n, i.val + 1 < n → x i ∈ Set.Ico 0 q)
    {l : Fin n} (hl_ge : p ≤ x l) (hl_min : ∀ i : Fin n, i.val < l.val → x i < p) :
    ∀ i : Fin n, i.val + 1 < n → (x - pythagoreanColB n p q l) i ∈ Set.Ico 0 q := by
  intro i hi
  have hnotlast : i.val + 1 ≠ n := by omega
  rw [Pi.sub_apply, pythagoreanColB_apply]
  simp only [hnotlast, ↓reduceIte, add_zero]
  have hxi := hx_strip i hi
  by_cases hlt : i.val < l.val
  · rw [ite_eq_left hlt]; have := hl_min i hlt; exact ⟨by linarith [hxi.1], by linarith⟩
  · by_cases heq : i.val = l.val
    · rw [ite_eq_right hlt, ite_eq_left heq]
      have hil : i = l := Fin.ext heq; rw [hil] at hxi ⊢
      exact ⟨by linarith, by linarith [hxi.2]⟩
    · rw [ite_eq_right hlt, ite_eq_right heq, sub_zero]; exact hxi

/-- For `n ≥ 2` and `0 < p < q`, if `x` has its first `n - 1` coordinates in `[0, q)` and last
coordinate at least `p + q`, subtracting a suitable `pythagoreanColB n p q l` keeps the first
`n - 1` coordinates in `[0, q)` and moves the last coordinate into `[0, x (n - 1) - q]`. -/
theorem claim2_reduce_above {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {x : Fin n → ℝ} (hx_strip : ∀ i : Fin n, i.val + 1 < n → x i ∈ Set.Ico 0 q)
    (hx_last : p + q ≤ x ⟨n - 1, by omega⟩) :
    ∃ l : Fin n,
      (∀ i : Fin n, i.val + 1 < n → (x - pythagoreanColB n p q l) i ∈ Set.Ico 0 q) ∧
      (x - pythagoreanColB n p q l) ⟨n - 1, by omega⟩ ∈
        Set.Icc 0 (x ⟨n - 1, by omega⟩ - q) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, p ≤ x ⟨k, hk⟩ := ⟨n - 1, by omega, by linarith⟩
  obtain ⟨hl_lt, hl_ge⟩ := Nat.find_spec hex
  let l : Fin n := ⟨Nat.find hex, hl_lt⟩
  have hl_min : ∀ i : Fin n, i.val < l.val → x i < p := fun i hi ↦ by
    by_contra hge; exact Nat.find_min hex hi ⟨i.isLt, not_lt.mp hge⟩
  refine ⟨l, sub_colB_strip_mem hp hpq hx_strip hl_ge hl_min, ?_⟩
  have hlast : (n - 1) + 1 = n := by omega
  have hnotlt : ¬ (n - 1 < l.val) := by have := l.isLt; omega
  rw [Pi.sub_apply, pythagoreanColB_apply]
  simp only [hlast, hnotlt, ↓reduceIte]
  by_cases heq : n - 1 = l.val
  · rw [ite_eq_left heq]; exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right heq, zero_add]; exact ⟨by linarith, by linarith⟩

/-- For `n ≥ 2` and `0 < p < q`, if `x` has its first `n - 1` coordinates in `[0, q)` and
negative last coordinate, adding a suitable `pythagoreanColB n p q l` keeps the first `n - 1`
coordinates in `[0, q)` and moves the last coordinate into `[x (n - 1) + q, p + q)`. -/
theorem claim3_reduce_below {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {x : Fin n → ℝ} (hx_strip : ∀ i : Fin n, i.val + 1 < n → x i ∈ Set.Ico 0 q)
    (hx_last : x ⟨n - 1, by omega⟩ < 0) :
    ∃ l : Fin n,
      (∀ i : Fin n, i.val + 1 < n → (x + pythagoreanColB n p q l) i ∈ Set.Ico 0 q) ∧
      (x + pythagoreanColB n p q l) ⟨n - 1, by omega⟩ ∈
        Set.Ico (x ⟨n - 1, by omega⟩ + q) (p + q) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, x ⟨k, hk⟩ < q - p := ⟨n - 1, by omega, by linarith⟩
  obtain ⟨hl_lt, hl_lt_qp⟩ := Nat.find_spec hex
  let l : Fin n := ⟨Nat.find hex, hl_lt⟩
  have hl_min : ∀ i : Fin n, i.val < l.val → q - p ≤ x i := fun i hi ↦ by
    by_contra hlt; exact Nat.find_min hex hi ⟨i.isLt, not_le.mp hlt⟩
  refine ⟨l, fun i hi ↦ ?_, ?_⟩
  · have hnotlast : i.val + 1 ≠ n := by omega
    rw [Pi.add_apply, pythagoreanColB_apply]
    simp only [hnotlast, ↓reduceIte, add_zero]
    have hxi := hx_strip i hi
    by_cases hlt : i.val < l.val
    · rw [ite_eq_left hlt]; have := hl_min i hlt; exact ⟨by linarith, by linarith [hxi.2]⟩
    · by_cases heq : i.val = l.val
      · rw [ite_eq_right hlt, ite_eq_left heq]
        have hil : i = l := Fin.ext heq; rw [hil] at hxi ⊢
        exact ⟨by linarith [hxi.1], by linarith⟩
      · rw [ite_eq_right hlt, ite_eq_right heq, add_zero]; exact hxi
  · have hlast : (n - 1) + 1 = n := by omega
    have hnotlt : ¬ (n - 1 < l.val) := by have := l.isLt; omega
    rw [Pi.add_apply, pythagoreanColB_apply]
    simp only [hlast, hnotlt, ↓reduceIte]
    by_cases heq : n - 1 = l.val
    · rw [ite_eq_left heq]; exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right heq, zero_add]; exact ⟨by linarith, by linarith⟩

/-- Every point in `[0, q)^{n-1} × ℝ` has a translate by `matrixLattice (pythagoreanMatrix n p q)`
lying in `[0, q)^{n-1} × [0, p + q)` when `n ≥ 2` and `0 < p < q`. -/
private lemma reduce_strip_to_box {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    {y : Fin n → ℝ} (hy : ∀ i : Fin n, i.val + 1 < n → y i ∈ Set.Ico 0 q) :
    ∃ w ∈ matrixLattice (pythagoreanMatrix n p q),
      (∀ i : Fin n, i.val + 1 < n → (y + w) i ∈ Set.Ico 0 q) ∧
      (y + w) ⟨n - 1, by omega⟩ ∈ Set.Ico 0 (p + q) := by
  have hq : 0 < q := hp.trans hpq
  by_cases hnonneg : 0 ≤ y ⟨n - 1, by omega⟩
  · have hstep : ∀ (m : ℕ) (z : Fin n → ℝ),
        (∀ i : Fin n, i.val + 1 < n → z i ∈ Set.Ico 0 q) →
        0 ≤ z ⟨n - 1, by omega⟩ → z ⟨n - 1, by omega⟩ < p + q + (m : ℝ) * q →
        ∃ w ∈ matrixLattice (pythagoreanMatrix n p q),
          (∀ i : Fin n, i.val + 1 < n → (z + w) i ∈ Set.Ico 0 q) ∧
          (z + w) ⟨n - 1, by omega⟩ ∈ Set.Ico 0 (p + q) := fun m ↦ by
      induction m with
      | zero =>
        intro z hz h0 hlt
        exact ⟨0, (matrixLattice _).zero_mem, by simpa using hz, by simpa using And.intro h0 hlt⟩
      | succ m ih =>
        intro z hz h0 hlt
        by_cases hlt' : z ⟨n - 1, by omega⟩ < p + q
        · exact ⟨0, (matrixLattice _).zero_mem, by simpa using hz, by simpa using And.intro h0 hlt'⟩
        · obtain ⟨l, hl_strip, hl_last⟩ := claim2_reduce_above hn hp hpq hz (not_lt.mp hlt')
          have hlt_next : (z - pythagoreanColB n p q l) ⟨n - 1, by omega⟩ <
              p + q + (m : ℝ) * q := by push_cast at hlt; linarith [hl_last.2]
          obtain ⟨w, hw, hw_strip, hw_last⟩ :=
            ih (z - pythagoreanColB n p q l) hl_strip hl_last.1 hlt_next
          exact ⟨-pythagoreanColB n p q l + w,
            (matrixLattice _).add_mem
              ((matrixLattice _).neg_mem (pythagoreanColB_mem_matrixLattice hn p q l)) hw,
            fun i hi ↦ by simpa [sub_eq_add_neg, add_assoc] using hw_strip i hi,
            by simpa [sub_eq_add_neg, add_assoc] using hw_last⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (y ⟨n - 1, by omega⟩ / q)
    exact hstep m y hy hnonneg (by linarith [(div_lt_iff₀ hq).mp hm])
  · have hstep : ∀ (m : ℕ) (z : Fin n → ℝ),
        (∀ i : Fin n, i.val + 1 < n → z i ∈ Set.Ico 0 q) →
        -(m : ℝ) * q ≤ z ⟨n - 1, by omega⟩ → z ⟨n - 1, by omega⟩ < p + q →
        ∃ w ∈ matrixLattice (pythagoreanMatrix n p q),
          (∀ i : Fin n, i.val + 1 < n → (z + w) i ∈ Set.Ico 0 q) ∧
          (z + w) ⟨n - 1, by omega⟩ ∈ Set.Ico 0 (p + q) := fun m ↦ by
      induction m with
      | zero =>
        intro z hz hge hlt
        exact ⟨0, (matrixLattice _).zero_mem, by simpa using hz, by simpa using And.intro hge hlt⟩
      | succ m ih =>
        intro z hz hge hlt
        by_cases h0 : 0 ≤ z ⟨n - 1, by omega⟩
        · exact ⟨0, (matrixLattice _).zero_mem, by simpa using hz, by simpa using And.intro h0 hlt⟩
        · obtain ⟨l, hl_strip, hl_last⟩ := claim3_reduce_below hn hp hpq hz (not_le.mp h0)
          have hge_next : -(m : ℝ) * q ≤ (z + pythagoreanColB n p q l) ⟨n - 1, by omega⟩ := by
            push_cast at hge; linarith [hl_last.1]
          obtain ⟨w, hw, hw_strip, hw_last⟩ :=
            ih (z + pythagoreanColB n p q l) hl_strip hge_next hl_last.2
          exact ⟨pythagoreanColB n p q l + w,
            (matrixLattice _).add_mem (pythagoreanColB_mem_matrixLattice hn p q l) hw,
            fun i hi ↦ by simpa [add_assoc] using hw_strip i hi, by simpa [add_assoc] using hw_last⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (-y ⟨n - 1, by omega⟩ / q)
    exact hstep m y hy (by linarith [(div_lt_iff₀ hq).mp hm]) (by linarith [not_le.mp hnonneg])

/-- For `n ≥ 2` and `0 < p < q`, every `x : Fin n → ℝ` has a translate `v +ᵥ x` by an element
`v ∈ matrixLattice (pythagoreanMatrix n p q)` lying in `pythagoreanHalfOpenDomain n p q`. -/
theorem exists_vadd_mem_pythagoreanHalfOpenDomain {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (x : Fin n → ℝ) :
    ∃ v ∈ matrixLattice (pythagoreanMatrix n p q), v +ᵥ x ∈ pythagoreanHalfOpenDomain n p q := by
  classical
  obtain ⟨v₁, hv₁, hv₁_strip⟩ := claim1_reduce_strip (p := p) (hp.trans hpq) x
  obtain ⟨v₂, hv₂, hbox_strip, hbox_last⟩ := reduce_strip_to_box hn hp hpq hv₁_strip
  let z : Fin n → ℝ := x + v₁ + v₂
  have hz_mem_lat : v₁ + v₂ ∈ matrixLattice (pythagoreanMatrix n p q) :=
    (matrixLattice _).add_mem hv₁ hv₂
  by_cases hzC : z ∈ pythagoreanHalfOpenDomain n p q
  · exact ⟨v₁ + v₂, hz_mem_lat,
      by simpa [z, vadd_eq_add, add_comm, add_left_comm, add_assoc] using hzC⟩
  · have hlast_ge_q : q ≤ z ⟨n - 1, by omega⟩ := by
      by_contra hlt; apply hzC; rw [pythagoreanHalfOpenDomain_def]
      refine Set.mem_union_left _ (mem_halfOpenCornerHypercube_iff.mpr fun i ↦ ?_)
      simp only [Pi.zero_apply, zero_add]
      by_cases hi : i.val + 1 < n
      · exact hbox_strip i hi
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact ⟨hbox_last.1, not_le.mp hlt⟩
    have hex_ge_p : ∃ k : ℕ, ∃ hk : k + 1 < n, p ≤ z ⟨k, by omega⟩ := by
      by_contra hno; push Not at hno; apply hzC; rw [pythagoreanHalfOpenDomain_def]
      refine Set.mem_union_right _ (mem_halfOpenCornerHypercube_iff.mpr fun i ↦ ?_)
      rw [pythagoreanSmallCorner_apply]
      by_cases hi : i.val + 1 = n
      · rw [ite_eq_left hi, show i = ⟨n - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        exact ⟨hlast_ge_q, by linarith [hbox_last.2]⟩
      · rw [ite_eq_right hi, zero_add]
        exact ⟨(hbox_strip i (by omega)).1, hno i.val (by omega)⟩
    obtain ⟨hl_lt, hl_ge⟩ := Nat.find_spec hex_ge_p
    let l : Fin n := ⟨Nat.find hex_ge_p, by omega⟩
    have hl_min : ∀ i : Fin n, i.val < l.val → z i < p := fun i hi ↦ by
      by_contra hge; exact Nat.find_min hex_ge_p hi ⟨by omega, not_lt.mp hge⟩
    have hstrip' := sub_colB_strip_mem hp hpq hbox_strip hl_ge hl_min
    refine ⟨v₁ + v₂ - pythagoreanColB n p q l,
      (matrixLattice _).sub_mem hz_mem_lat (pythagoreanColB_mem_matrixLattice hn p q l), ?_⟩
    rw [pythagoreanHalfOpenDomain_def]
    refine Set.mem_union_left _ (mem_halfOpenCornerHypercube_iff.mpr fun i ↦ ?_)
    have hcoord : ((v₁ + v₂ - pythagoreanColB n p q l) +ᵥ x) i =
        (z - pythagoreanColB n p q l) i := by
      simp only [z, vadd_eq_add, Pi.add_apply, Pi.sub_apply]; ring
    rw [hcoord, Pi.zero_apply, zero_add]
    by_cases hi : i.val + 1 < n
    · exact hstrip' i hi
    · have heq : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, Pi.sub_apply, pythagoreanColB_apply,
        ite_eq_right (show ¬ (n - 1 < l.val) by dsimp [l]; omega),
        ite_eq_right (show n - 1 ≠ l.val by dsimp [l]; omega),
        ite_eq_left (show (n - 1) + 1 = n by omega), zero_add]
      exact ⟨by linarith, by linarith [hbox_last.2]⟩

/-! ### Volumes and Lemma 1 (fundamental domain) -/

/-- The half-open fundamental domain is a subset of the closed fundamental domain. -/
theorem pythagoreanHalfOpenDomain_subset_pythagoreanDomain (n : ℕ) (p q : ℝ) :
    pythagoreanHalfOpenDomain n p q ⊆ pythagoreanDomain n p q := by
  rw [pythagoreanHalfOpenDomain_def, pythagoreanDomain_def]
  exact Set.union_subset_union (halfOpenCornerHypercube_subset_cornerHypercube _ _)
    (halfOpenCornerHypercube_subset_cornerHypercube _ _)

/-- Exact Lebesgue volume of the half-open fundamental domain `[0, q)^n ∪ ([0, p)^{n-1} × [q, q+p))`
for `n ≥ 1` and `p, q ≥ 0`. -/
theorem volume_pythagoreanHalfOpenDomain {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    volume (pythagoreanHalfOpenDomain n p q) = ENNReal.ofReal (q ^ n + p ^ n) := by
  rw [pythagoreanHalfOpenDomain_def]
  have hdisj : Disjoint (halfOpenCornerHypercube (0 : Fin n → ℝ) q)
      (halfOpenCornerHypercube (pythagoreanSmallCorner n q) p) := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    let last : Fin n := ⟨n - 1, by omega⟩
    have h1 := mem_halfOpenCornerHypercube_iff.mp hx₁ last
    have h2 := mem_halfOpenCornerHypercube_iff.mp hx₂ last
    rw [Pi.zero_apply, zero_add] at h1
    rw [pythagoreanSmallCorner_apply, ite_eq_left (show (n - 1) + 1 = n by omega)] at h2
    linarith [h1.2, h2.1]
  rw [measure_union hdisj (measurableSet_halfOpenCornerHypercube _ _),
    volume_halfOpenCornerHypercube _ hq, volume_halfOpenCornerHypercube _ hp,
    ENNReal.ofReal_add (pow_nonneg hq n) (pow_nonneg hp n)]

/-- Exact Lebesgue volume of the closed fundamental domain `[0, q]^n ∪ ([0, p]^{n-1} × [q, q+p])`
for `n ≥ 1` and `p, q ≥ 0`. -/
theorem volume_pythagoreanDomain {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    volume (pythagoreanDomain n p q) = ENNReal.ofReal (q ^ n + p ^ n) := by
  have hdiff_null : volume (pythagoreanDomain n p q \ pythagoreanHalfOpenDomain n p q) = 0 := by
    have hsub : pythagoreanDomain n p q \ pythagoreanHalfOpenDomain n p q ⊆
        (cornerHypercube (0 : Fin n → ℝ) q \ halfOpenCornerHypercube (0 : Fin n → ℝ) q) ∪
        (cornerHypercube (pythagoreanSmallCorner n q) p \
          halfOpenCornerHypercube (pythagoreanSmallCorner n q) p) := by
      rw [pythagoreanDomain_def, pythagoreanHalfOpenDomain_def]
      rintro x ⟨h1 | h2, hnot⟩
      · exact Or.inl ⟨h1, fun h ↦ hnot (Or.inl h)⟩
      · exact Or.inr ⟨h2, fun h ↦ hnot (Or.inr h)⟩
    exact measure_mono_null hsub (measure_union_null
      (volume_cornerHypercube_diff_halfOpenCornerHypercube _ hq)
      (volume_cornerHypercube_diff_halfOpenCornerHypercube _ hp))
  have hsub := pythagoreanHalfOpenDomain_subset_pythagoreanDomain n p q
  have hvol_eq : volume (pythagoreanDomain n p q) = volume (pythagoreanHalfOpenDomain n p q) := by
    refine le_antisymm ?_ (measure_mono hsub)
    calc volume (pythagoreanDomain n p q)
        = volume (pythagoreanHalfOpenDomain n p q ∪
            (pythagoreanDomain n p q \ pythagoreanHalfOpenDomain n p q)) := by
            rw [Set.union_sdiff_cancel hsub]
      _ ≤ volume (pythagoreanHalfOpenDomain n p q) +
            volume (pythagoreanDomain n p q \ pythagoreanHalfOpenDomain n p q) :=
          measure_union_le _ _
      _ = volume (pythagoreanHalfOpenDomain n p q) := by rw [hdiff_null, add_zero]
  rw [hvol_eq, volume_pythagoreanHalfOpenDomain hn hp hq]

/-- For `n ≥ 2` and `0 < p < q`, the half-open union `pythagoreanHalfOpenDomain n p q` is an
additive fundamental domain of `matrixLattice (pythagoreanMatrix n p q)` with respect to Lebesgue
measure. -/
theorem lemma1_halfOpen_isAddFundamentalDomain {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    IsAddFundamentalDomain (matrixLattice (pythagoreanMatrix n p q))
      (pythagoreanHalfOpenDomain n p q) volume := by
  have hq : 0 < q := hp.trans hpq
  have hn1 : 1 ≤ n := by omega
  refine isAddFundamentalDomain_matrixLattice_of_covers_of_volume_le
    (pythagoreanMatrix_det_ne_zero hn1 hp hq) ?_ ?_ ?_
  · rw [pythagoreanHalfOpenDomain_def]
    exact (measurableSet_halfOpenCornerHypercube _ _).union
      (measurableSet_halfOpenCornerHypercube _ _)
  · exact Filter.Eventually.of_forall fun x ↦
      let ⟨v, hv, hvx⟩ := exists_vadd_mem_pythagoreanHalfOpenDomain hn hp hpq x; ⟨⟨v, hv⟩, hvx⟩
  · rw [volume_pythagoreanHalfOpenDomain hn1 hp.le hq.le, pythagoreanMatrix_det hn1 p q,
      abs_of_pos (by positivity)]

/-- For `n ≥ 2` and `0 < p < q`, the closed union `pythagoreanDomain n p q` of `[0, q]^n` and
`[0, p]^{n-1} × [q, q + p]` is an additive fundamental domain of
`matrixLattice (pythagoreanMatrix n p q)` with respect to Lebesgue measure. -/
theorem lemma1_isAddFundamentalDomain {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    IsAddFundamentalDomain (matrixLattice (pythagoreanMatrix n p q))
      (pythagoreanDomain n p q) volume := by
  have hq : 0 < q := hp.trans hpq
  have hn1 : 1 ≤ n := by omega
  refine isAddFundamentalDomain_matrixLattice_of_covers_of_volume_le
    (pythagoreanMatrix_det_ne_zero hn1 hp hq) ?_ ?_ ?_
  · rw [pythagoreanDomain_def]
    exact (measurableSet_cornerHypercube _ _).union (measurableSet_cornerHypercube _ _)
  · exact Filter.Eventually.of_forall fun x ↦
      let ⟨v, hv, hvx⟩ := exists_vadd_mem_pythagoreanHalfOpenDomain hn hp hpq x
      ⟨⟨v, hv⟩, pythagoreanHalfOpenDomain_subset_pythagoreanDomain n p q hvx⟩
  · rw [volume_pythagoreanDomain hn1 hp.le hq.le, pythagoreanMatrix_det hn1 p q,
      abs_of_pos (by positivity)]

/-! ### Remark 3 and lattice hypercube tiling property -/

/-- For `n ≥ 2` and `0 < p < q`, the interior of `pythagoreanDomain n p q` is disjoint from its
translate by any nonzero vector `v ∈ matrixLattice (pythagoreanMatrix n p q)`. -/
theorem remark3_disjoint_interior_vadd {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) {v : Fin n → ℝ}
    (hv : v ∈ matrixLattice (pythagoreanMatrix n p q)) (hv0 : v ≠ 0) :
    Disjoint (interior (pythagoreanDomain n p q)) (v +ᵥ interior (pythagoreanDomain n p q)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hopen : IsOpen (interior (pythagoreanDomain n p q) ∩
      (v +ᵥ interior (pythagoreanDomain n p q))) :=
    isOpen_interior.inter ((Homeomorph.addLeft v).isOpenMap _ isOpen_interior)
  have hpos : 0 < volume (interior (pythagoreanDomain n p q) ∩
      (v +ᵥ interior (pythagoreanDomain n p q))) :=
    hopen.measure_pos volume (Set.nonempty_iff_ne_empty.mpr hne)
  have hsub : interior (pythagoreanDomain n p q) ∩ (v +ᵥ interior (pythagoreanDomain n p q)) ⊆
      pythagoreanDomain n p q ∩ (v +ᵥ pythagoreanDomain n p q) :=
    Set.inter_subset_inter interior_subset fun _ ⟨y, hy, h⟩ ↦ ⟨y, interior_subset hy, h⟩
  have hfd := lemma1_isAddFundamentalDomain hn hp hpq
  have hne_g : (0 : matrixLattice (pythagoreanMatrix n p q)) ≠ ⟨v, hv⟩ :=
    fun h ↦ hv0 (congr_arg Subtype.val h.symm)
  have hae : volume (pythagoreanDomain n p q ∩ (v +ᵥ pythagoreanDomain n p q)) = 0 := by
    have h := hfd.aedisjoint hne_g
    change volume (((0 : matrixLattice (pythagoreanMatrix n p q)) +ᵥ pythagoreanDomain n p q) ∩
      ((⟨v, hv⟩ : matrixLattice (pythagoreanMatrix n p q)) +ᵥ pythagoreanDomain n p q)) = 0 at h
    have hvadd : ((⟨v, hv⟩ : matrixLattice (pythagoreanMatrix n p q)) +ᵥ pythagoreanDomain n p q) =
        v +ᵥ pythagoreanDomain n p q := rfl
    rw [zero_vadd, hvadd] at h
    exact h
  exact hpos.not_ge ((measure_mono hsub).trans_eq hae)

private lemma closedHypercube_bigCenter_eq (n : ℕ) (q : ℝ) :
    closedHypercube (pythagoreanBigCenter n q) q = cornerHypercube (0 : Fin n → ℝ) q := by
  rw [cornerHypercube_eq_closedHypercube]
  congr 1; ext i; rw [pythagoreanBigCenter_apply, Pi.zero_apply, zero_add]

private lemma closedHypercube_smallCenter_eq (n : ℕ) (p q : ℝ) :
    closedHypercube (pythagoreanSmallCenter n p q) p =
      cornerHypercube (pythagoreanSmallCorner n q) p := by
  rw [cornerHypercube_eq_closedHypercube, pythagoreanSmallCenter_def]

private lemma openHypercube_bigCenter_subset_interior (n : ℕ) (p q : ℝ) :
    openHypercube (pythagoreanBigCenter n q) q ⊆ interior (pythagoreanDomain n p q) := by
  rw [← interior_closedHypercube, closedHypercube_bigCenter_eq, pythagoreanDomain_def]
  exact interior_mono Set.subset_union_left

private lemma openHypercube_smallCenter_subset_interior (n : ℕ) (p q : ℝ) :
    openHypercube (pythagoreanSmallCenter n p q) p ⊆ interior (pythagoreanDomain n p q) := by
  rw [← interior_closedHypercube, closedHypercube_smallCenter_eq, pythagoreanDomain_def]
  exact interior_mono Set.subset_union_right

/-- Distinct tiles in `standardPythagoreanTiling n p q` have disjoint open interiors. -/
theorem disjoint_openHypercube_standardPythagoreanTiling {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) {t₁ t₂ : (Fin n → ℝ) × ℝ}
    (ht₁ : t₁ ∈ standardPythagoreanTiling n p q)
    (ht₂ : t₂ ∈ standardPythagoreanTiling n p q) (hne : t₁ ≠ t₂) :
    Disjoint (openHypercube t₁.1 t₁.2) (openHypercube t₂.1 t₂.2) := by
  have hshift : ∀ {v₁ v₂ : Fin n → ℝ} {S₁ S₂ : Set (Fin n → ℝ)},
      v₁ ∈ matrixLattice (pythagoreanMatrix n p q) →
      v₂ ∈ matrixLattice (pythagoreanMatrix n p q) → v₁ ≠ v₂ →
      S₁ ⊆ interior (pythagoreanDomain n p q) → S₂ ⊆ interior (pythagoreanDomain n p q) →
      Disjoint (v₁ +ᵥ S₁) (v₂ +ᵥ S₂) := by
    intro v₁ v₂ S₁ S₂ hv₁ hv₂ hvne hS₁ hS₂
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Set.mem_vadd_set.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Set.mem_vadd_set.mp hx₂ with ⟨y₂, hy₂, hxy⟩
    have hdisj := remark3_disjoint_interior_vadd hn hp hpq
      ((matrixLattice _).sub_mem hv₂ hv₁) (sub_ne_zero.mpr hvne.symm)
    have hmem2 : y₁ ∈ (v₂ - v₁) +ᵥ interior (pythagoreanDomain n p q) := by
      refine Set.mem_vadd_set.mpr ⟨y₂, hS₂ hy₂, ?_⟩
      simp only [vadd_eq_add] at hxy ⊢
      ext i; have hi := congr_fun hxy i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    exact Set.disjoint_left.mp hdisj (hS₁ hy₁) hmem2
  have hsame : ∀ {v : Fin n → ℝ} {S₁ S₂ : Set (Fin n → ℝ)},
      Disjoint S₁ S₂ → Disjoint (v +ᵥ S₁) (v +ᵥ S₂) := by
    intro v S₁ S₂ hS
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases Set.mem_vadd_set.mp hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases Set.mem_vadd_set.mp hx₂ with ⟨y₂, hy₂, hxy⟩
    have heq : y₁ = y₂ := vadd_left_cancel v hxy.symm
    exact Set.disjoint_left.mp hS hy₁ (heq ▸ hy₂)
  have hbase_disj : Disjoint (openHypercube (pythagoreanBigCenter n q) q)
      (openHypercube (pythagoreanSmallCenter n p q) p) := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    let last : Fin n := ⟨n - 1, by omega⟩
    have h1 := mem_openHypercube_iff.mp hx₁ last
    have h2 := mem_openHypercube_iff.mp hx₂ last
    rw [pythagoreanBigCenter_apply] at h1
    rw [pythagoreanSmallCenter_apply, ite_eq_left (show (n - 1) + 1 = n by omega)] at h2
    linarith [h1.2, h2.1]
  rcases mem_standardPythagoreanTiling_iff.mp ht₁ with ⟨hr₁, v₁, hv₁, hc₁⟩ | ⟨hr₁, v₁, hv₁, hc₁⟩ <;>
    rcases mem_standardPythagoreanTiling_iff.mp ht₂ with ⟨hr₂, v₂, hv₂, hc₂⟩ | ⟨hr₂, v₂, hv₂, hc₂⟩
  · rw [hr₁, hc₁, hr₂, hc₂, ← vadd_openHypercube, ← vadd_openHypercube]
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (Prod.ext (by rw [hc₁, hc₂, h]) (by rw [hr₁, hr₂]))
    exact hshift hv₁ hv₂ hvne (openHypercube_bigCenter_subset_interior n p q)
      (openHypercube_bigCenter_subset_interior n p q)
  · rw [hr₁, hc₁, hr₂, hc₂, ← vadd_openHypercube, ← vadd_openHypercube]
    by_cases hv : v₁ = v₂
    · subst hv; exact hsame hbase_disj
    · exact hshift hv₁ hv₂ hv (openHypercube_bigCenter_subset_interior n p q)
        (openHypercube_smallCenter_subset_interior n p q)
  · rw [hr₁, hc₁, hr₂, hc₂, ← vadd_openHypercube, ← vadd_openHypercube]
    by_cases hv : v₁ = v₂
    · subst hv; exact hsame hbase_disj.symm
    · exact hshift hv₁ hv₂ hv (openHypercube_smallCenter_subset_interior n p q)
        (openHypercube_bigCenter_subset_interior n p q)
  · rw [hr₁, hc₁, hr₂, hc₂, ← vadd_openHypercube, ← vadd_openHypercube]
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (Prod.ext (by rw [hc₁, hc₂, h]) (by rw [hr₁, hr₂]))
    exact hshift hv₁ hv₂ hvne (openHypercube_smallCenter_subset_interior n p q)
      (openHypercube_smallCenter_subset_interior n p q)

/-- The standard Pythagorean tiling `standardPythagoreanTiling n p q` is an axis-aligned hypercube
tiling of `Fin n → ℝ` for `n ≥ 2` and `0 < p < q`. -/
theorem isHypercubeTiling_standardPythagoreanTiling {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    IsHypercubeTiling (standardPythagoreanTiling n p q) := by
  rw [isHypercubeTiling_iff]
  refine ⟨fun t ht ↦ ?_, ?_, fun t₁ ht₁ t₂ ht₂ hne ↦ ?_⟩
  · rcases mem_standardPythagoreanTiling_iff.mp ht with ⟨hr, _⟩ | ⟨hr, _⟩ <;> linarith
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, exists_prop]
    obtain ⟨v, hv, hvx⟩ := exists_vadd_mem_pythagoreanHalfOpenDomain hn hp hpq x
    have hvx_dom := pythagoreanHalfOpenDomain_subset_pythagoreanDomain n p q hvx
    rw [pythagoreanDomain_def] at hvx_dom
    rcases hvx_dom with hbig | hsmall
    · refine ⟨(-v + pythagoreanBigCenter n q, q),
        mem_standardPythagoreanTiling_iff.mpr
          (Or.inl ⟨rfl, -v, (matrixLattice _).neg_mem hv, rfl⟩), ?_⟩
      rw [← vadd_closedHypercube, closedHypercube_bigCenter_eq]
      exact Set.mem_vadd_set.mpr ⟨v +ᵥ x, hbig, by simp [vadd_eq_add]⟩
    · refine ⟨(-v + pythagoreanSmallCenter n p q, p),
        mem_standardPythagoreanTiling_iff.mpr
          (Or.inr ⟨rfl, -v, (matrixLattice _).neg_mem hv, rfl⟩), ?_⟩
      rw [← vadd_closedHypercube, closedHypercube_smallCenter_eq]
      exact Set.mem_vadd_set.mpr ⟨v +ᵥ x, hsmall, by simp [vadd_eq_add]⟩
  · have hpos₁ : 0 < t₁.2 := by
      rcases mem_standardPythagoreanTiling_iff.mp ht₁ with ⟨hr, _⟩ | ⟨hr, _⟩ <;> linarith
    have hpos₂ : 0 < t₂.2 := by
      rcases mem_standardPythagoreanTiling_iff.mp ht₂ with ⟨hr, _⟩ | ⟨hr, _⟩ <;> linarith
    rw [volume_closedHypercube_inter_eq_zero_iff hpos₁ hpos₂]
    exact disjoint_openHypercube_standardPythagoreanTiling hn hp hpq ht₁ ht₂ hne

/-- The standard Pythagorean tiling `standardPythagoreanTiling n p q` is a lattice hypercube tiling
generated by `pythagoreanMatrix n p q`. -/
theorem isLatticeHypercubeTiling_standardPythagoreanTiling {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    IsLatticeHypercubeTiling (standardPythagoreanTiling n p q) := by
  have hq : 0 < q := hp.trans hpq
  rw [isLatticeHypercubeTiling_iff]
  refine ⟨isHypercubeTiling_standardPythagoreanTiling hn hp hpq, pythagoreanMatrix n p q,
    pythagoreanMatrix_det_ne_zero (by omega) hp hq, fun r ↦ ?_⟩
  by_cases hrq : r = q
  · rw [hrq]
    refine Or.inr ⟨pythagoreanBigCenter n q, ?_⟩
    ext c
    simp only [Set.mem_ofPred_eq, mem_standardPythagoreanTiling_iff, true_and, Set.mem_vadd_set,
      SetLike.mem_coe, vadd_eq_add]
    exact ⟨fun h ↦ h.elim (fun ⟨v, hv, hc⟩ ↦ ⟨v, hv, hc ▸ add_comm _ _⟩)
        (fun ⟨hqp, _⟩ ↦ (hpq.ne' hqp).elim),
      fun ⟨v, hv, hc⟩ ↦ Or.inl ⟨v, hv, hc ▸ add_comm _ _⟩⟩
  · by_cases hrp : r = p
    · rw [hrp]
      refine Or.inr ⟨pythagoreanSmallCenter n p q, ?_⟩
      ext c
      simp only [Set.mem_ofPred_eq, mem_standardPythagoreanTiling_iff, true_and, Set.mem_vadd_set,
        SetLike.mem_coe, vadd_eq_add]
      exact ⟨fun h ↦ h.elim (fun ⟨hpq', _⟩ ↦ (hpq.ne hpq').elim)
          (fun ⟨v, hv, hc⟩ ↦ ⟨v, hv, hc ▸ add_comm _ _⟩),
        fun ⟨v, hv, hc⟩ ↦ Or.inr ⟨v, hv, hc ▸ add_comm _ _⟩⟩
    · refine Or.inl ?_
      ext c
      simp only [Set.mem_ofPred_eq, mem_standardPythagoreanTiling_iff, Set.mem_empty_iff_false,
        iff_false, not_or, not_and]
      exact ⟨fun h _ ↦ hrq h, fun h _ ↦ hrp h⟩

/-! ### Lemma 2 and unilaterality -/

/-- For `n ≥ 2`, `0 < p < q`, and every coordinate `i : Fin n`, neither `p • e_i` nor `q • e_i`
belongs to `matrixLattice (pythagoreanMatrix n p q)`. -/
theorem lemma2_scaled_basis_not_mem_lattice {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (i : Fin n) :
    p • Pi.single i (1 : ℝ) ∉ matrixLattice (pythagoreanMatrix n p q) ∧
    q • Pi.single i (1 : ℝ) ∉ matrixLattice (pythagoreanMatrix n p q) := by
  have hp_not_mem : ∀ k : Fin n,
      p • Pi.single k (1 : ℝ) ∉ matrixLattice (pythagoreanMatrix n p q) := fun k hk ↦ by
    let v : Fin n → ℝ := p • Pi.single k (1 : ℝ)
    have hv0 : v ≠ 0 := fun h0 ↦ by have := congr_fun h0 k; simp [v] at this; linarith
    have hdisj := remark3_disjoint_interior_vadd hn hp hpq hk hv0
    let x : Fin n → ℝ := fun j ↦ if j = k then (q - p) / 2 else q / 2
    have hx_int : x ∈ interior (pythagoreanDomain n p q) := by
      refine openHypercube_bigCenter_subset_interior n p q (mem_openHypercube_iff.mpr fun j ↦ ?_)
      rw [pythagoreanBigCenter_apply]; dsimp only [x]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hvx_int : v +ᵥ x ∈ interior (pythagoreanDomain n p q) := by
      refine openHypercube_bigCenter_subset_interior n p q (mem_openHypercube_iff.mpr fun j ↦ ?_)
      rw [pythagoreanBigCenter_apply, vadd_eq_add, Pi.add_apply]
      dsimp only [v, x]; rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hvx_int (Set.vadd_mem_vadd_set hx_int)
  refine ⟨hp_not_mem i, ?_⟩
  by_cases hi : i.val + 1 < n
  · intro hqi
    have hsub : p • Pi.single (⟨i.val + 1, hi⟩ : Fin n) (1 : ℝ) =
        q • Pi.single i (1 : ℝ) - pythagoreanColA n p q i := by
      rw [pythagoreanColA_def, pythagoreanMatrix_col_lt p q i hi]; abel
    exact hp_not_mem ⟨i.val + 1, hi⟩
      (hsub ▸ (matrixLattice _).sub_mem hqi (pythagoreanColA_mem_matrixLattice p q i))
  · intro hqi
    have hi_last : i.val + 1 = n := by omega
    let v : Fin n → ℝ := q • Pi.single i (1 : ℝ)
    have hv0 : v ≠ 0 := fun h0 ↦ by have := congr_fun h0 i; simp [v] at this; linarith
    have hdisj := remark3_disjoint_interior_vadd hn hp hpq hqi hv0
    let x : Fin n → ℝ := fun _ ↦ p / 2
    have hx_int : x ∈ interior (pythagoreanDomain n p q) := by
      refine openHypercube_bigCenter_subset_interior n p q (mem_openHypercube_iff.mpr fun j ↦ ?_)
      rw [pythagoreanBigCenter_apply]; dsimp only [x]; exact ⟨by linarith, by linarith⟩
    have hvx_int : v +ᵥ x ∈ interior (pythagoreanDomain n p q) := by
      refine openHypercube_smallCenter_subset_interior n p q
        (mem_openHypercube_iff.mpr fun j ↦ ?_)
      rw [pythagoreanSmallCenter_apply, vadd_eq_add, Pi.add_apply]
      dsimp only [v, x]; rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl, ite_eq_left hi_last]; exact ⟨by linarith, by linarith⟩
      · have hjne : j.val + 1 ≠ n := fun h ↦ hji (Fin.ext (by omega))
        rw [ite_eq_right hji, ite_eq_right hjne]; exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp hdisj hvx_int (Set.vadd_mem_vadd_set hx_int)

/-- The standard Pythagorean tiling `standardPythagoreanTiling n p q` is unilateral for `n ≥ 2`
and `0 < p < q`. -/
theorem isUnilateral_standardPythagoreanTiling {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    IsUnilateralHypercubeTiling (standardPythagoreanTiling n p q) := by
  rw [isUnilateralHypercubeTiling_iff]
  refine ⟨isHypercubeTiling_standardPythagoreanTiling hn hp hpq, fun t₁ ht₁ t₂ ht₂ _ hshare ↦ ?_⟩
  rcases hypercubesShareFullFacet_iff.mp hshare with ⟨hr_eq, i, hi_abs, hj_eq⟩
  have hdiff : t₁.1 - t₂.1 = t₁.2 • Pi.single i (1 : ℝ) ∨
      t₂.1 - t₁.1 = t₁.2 • Pi.single i (1 : ℝ) := by
    rcases le_or_gt 0 (t₁.1 i - t₂.1 i) with hsign | hsign
    · refine Or.inl ?_; rw [abs_of_nonneg hsign] at hi_abs
      ext j; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp [hi_abs]
      · simp [hji, hj_eq j hji]
    · refine Or.inr ?_; rw [abs_of_neg hsign] at hi_abs
      ext j; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp; linarith
      · simp [hji, hj_eq j hji]
  have hlat_of : ∀ {c₀ v₁ v₂ : Fin n → ℝ},
      v₁ ∈ matrixLattice (pythagoreanMatrix n p q) →
      v₂ ∈ matrixLattice (pythagoreanMatrix n p q) →
      t₁.1 = v₁ + c₀ → t₂.1 = v₂ + c₀ →
      t₁.2 • Pi.single i (1 : ℝ) ∈ matrixLattice (pythagoreanMatrix n p q) :=
    fun hv₁ hv₂ hc₁ hc₂ ↦ hdiff.elim
      (fun h1 ↦ by
        rw [← h1, hc₁, hc₂, add_sub_add_right_eq_sub]
        exact (matrixLattice _).sub_mem hv₁ hv₂)
      (fun h2 ↦ by
        rw [← h2, hc₁, hc₂, add_sub_add_right_eq_sub]
        exact (matrixLattice _).sub_mem hv₂ hv₁)
  rcases mem_standardPythagoreanTiling_iff.mp ht₁ with ⟨hr₁, v₁, hv₁, hc₁⟩ | ⟨hr₁, v₁, hv₁, hc₁⟩ <;>
    rcases mem_standardPythagoreanTiling_iff.mp ht₂ with ⟨hr₂, v₂, hv₂, hc₂⟩ | ⟨hr₂, v₂, hv₂, hc₂⟩
  · exact (lemma2_scaled_basis_not_mem_lattice hn hp hpq i).2 (hr₁ ▸ hlat_of hv₁ hv₂ hc₁ hc₂)
  · linarith
  · linarith
  · exact (lemma2_scaled_basis_not_mem_lattice hn hp hpq i).1 (hr₁ ▸ hlat_of hv₁ hv₂ hc₁ hc₂)

/-! ### Theorem 2 (Existence) -/

/-- For every `n ≥ 2` and `0 < q < p`, there exists a unilateral lattice hypercube tiling of
`Fin n → ℝ` whose tiles all have side length `p` or `q` and in which both side lengths occur. -/
theorem exists_unilateral_lattice_tiling_two_sizes {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hq : 0 < q) (hqp : q < p) :
    ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
      IsUnilateralHypercubeTiling 𝒯 ∧
      IsLatticeHypercubeTiling 𝒯 ∧
      (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
      (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) := by
  refine ⟨standardPythagoreanTiling n q p,
    isUnilateral_standardPythagoreanTiling hn hq hqp,
    isLatticeHypercubeTiling_standardPythagoreanTiling hn hq hqp, ?_, ?_, ?_⟩
  · intro t ht
    rcases mem_standardPythagoreanTiling_iff.mp ht with ⟨hr, _⟩ | ⟨hr, _⟩
    · exact Or.inl hr
    · exact Or.inr hr
  · exact ⟨pythagoreanBigCenter n p,
      mem_standardPythagoreanTiling_iff.mpr (Or.inl ⟨rfl, 0, (matrixLattice _).zero_mem, by simp⟩)⟩
  · exact ⟨pythagoreanSmallCenter n q p,
      mem_standardPythagoreanTiling_iff.mpr (Or.inr ⟨rfl, 0, (matrixLattice _).zero_mem, by simp⟩)⟩

/-- For every `n ≥ 2` and `0 < q < p`, there exists a lattice hypercube tiling of `Fin n → ℝ`
whose tiles all have side length `p` or `q` and in which both side lengths occur. -/
theorem theorem2_existence {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hq : 0 < q) (hqp : q < p) :
    ∃ 𝒯 : Set ((Fin n → ℝ) × ℝ),
      IsLatticeHypercubeTiling 𝒯 ∧
      (∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) ∧
      (∃ c, (c, p) ∈ 𝒯) ∧ (∃ c, (c, q) ∈ 𝒯) := by
  obtain ⟨𝒯, _, hlat, hsides, hbig, hsmall⟩ :=
    exists_unilateral_lattice_tiling_two_sizes hn hq hqp
  exact ⟨𝒯, hlat, hsides, hbig, hsmall⟩

end Papers.arxiv_2204_11529
