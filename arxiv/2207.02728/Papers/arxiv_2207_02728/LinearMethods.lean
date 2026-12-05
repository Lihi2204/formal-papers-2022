module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chelsea Edmonds and Lawrence C. Paulson, "Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics", arXiv:2207.02728 (v1, ITP 2022, DOI 10.4230/LIPIcs.ITP.2022.11),
https://arxiv.org/abs/2207.02728. Original paper copyright (c) 2022 Chelsea Edmonds and
Lawrence C. Paulson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2207_02728.Defs

/-!
# Linear Algebraic Proof Techniques in Combinatorics

This module formalizes the general linear algebraic proof techniques from Sections 4 and 5 of
Edmonds and Paulson (2022), `arXiv:2207.02728v1`:

1. **Multi-row and multi-column elementary operations**: closed-form entry evaluation lemmas,
   transpose duality, determinant invariance over any commutative ring, and a direct
   triangularization proof of the uniform Gram-matrix determinant formula for `addRowsToRow`,
   `addRowToRows`, `addColsToCol`, and `addColToCols` (defined in
   `Papers.arxiv_2207_02728.Defs`).
2. **The rank argument**: submultiplicativity of matrix rank (`rank_mat_mult_le_min_rank_factor`),
   the general rank-based dimension inequality (`rank_argument_general`), and the determinant-based
   rank arguments (`rank_argument_det_mul`, `rank_argument_det`, `rank_argument_det_fin`).
3. **The linear algebra bound method**: the fundamental dimension bound for linearly independent
   families (`linear_algebra_bound`), `Finset`- and `Set`-based vector bounds
   (`lin_bound_arg_general_set`, `lin_bound_arg_general_set'`), and matrix column-independence
   formulations (`lin_bound_argument_cols`, `lin_bound_argument_matrix`,
   `lin_bound_argument_cols_fin`, `lin_bound_argument_fin`).
4. **Concrete witnesses**: non-degenerate checks on a 3x3 uniform Gram determinant, a 2x3 rational
   matrix for the rank argument, and a 3x3 binary matrix over `ZMod 2` for the linear algebra bound.

## Main declarations

- `Papers.arxiv_2207_02728.addRowsToRow_apply_of_ne`,
  `Papers.arxiv_2207_02728.addRowsToRow_apply_self`,
  `Papers.arxiv_2207_02728.addRowToRows_apply_of_notMem`,
  `Papers.arxiv_2207_02728.addRowToRows_apply_of_mem_nodup`
- `Papers.arxiv_2207_02728.addColsToCol_eq_transpose`,
  `Papers.arxiv_2207_02728.addColToCols_eq_transpose`,
  `Papers.arxiv_2207_02728.addColsToCol_apply_of_ne`,
  `Papers.arxiv_2207_02728.addColsToCol_apply_self`,
  `Papers.arxiv_2207_02728.addColToCols_apply_of_notMem`,
  `Papers.arxiv_2207_02728.addColToCols_apply_of_mem_nodup`
- `Papers.arxiv_2207_02728.det_addRowsToRow`, `Papers.arxiv_2207_02728.det_addRowToRows`,
  `Papers.arxiv_2207_02728.det_addColsToCol`, `Papers.arxiv_2207_02728.det_addColToCols`
- `Papers.arxiv_2207_02728.det_gram_uniform`
- `Papers.arxiv_2207_02728.rank_mat_mult_le_min_rank_factor`,
  `Papers.arxiv_2207_02728.rank_argument_general`,
  `Papers.arxiv_2207_02728.rank_argument_det_mul`,
  `Papers.arxiv_2207_02728.rank_argument_det`,
  `Papers.arxiv_2207_02728.rank_argument_det_fin`
- `Papers.arxiv_2207_02728.linear_algebra_bound`,
  `Papers.arxiv_2207_02728.lin_bound_arg_general_set`,
  `Papers.arxiv_2207_02728.lin_bound_arg_general_set'`,
  `Papers.arxiv_2207_02728.lin_bound_argument_cols`,
  `Papers.arxiv_2207_02728.lin_bound_argument_matrix`,
  `Papers.arxiv_2207_02728.lin_bound_argument_cols_fin`,
  `Papers.arxiv_2207_02728.lin_bound_argument_fin`
- `Papers.arxiv_2207_02728.witness_det_gram_uniform_three`,
  `Papers.arxiv_2207_02728.witness_rank_argument_det_fin`,
  `Papers.arxiv_2207_02728.witness_lin_bound_argument_fin`

## Source correspondence

- Section 4.1 (`sec:rankarg`), steps 1–4: `rank_argument_det_mul`.
- Section 4.2 (`add_mult_rows.tex`): entrywise evaluation lemmas (`addRowsToRow_apply_of_ne`,
  `addRowsToRow_apply_self`, `addRowToRows_apply_of_notMem`, `addRowToRows_apply_of_mem_nodup`,
  `addColsToCol_apply_of_ne`, `addColsToCol_apply_self`, `addColToCols_apply_of_notMem`,
  `addColToCols_apply_of_mem_nodup`) and determinant invariance lemmas (`det_addRowsToRow`,
  `det_addRowToRows`, `det_addColsToCol`, `det_addColToCols`).
- Section 4.2 & Section 6.2 (`uniform_fishers.tex`, Gram determinant step): `det_gram_uniform`.
- Section 4.3 (`rank_lt_prod_min.tex`): `rank_mat_mult_le_min_rank_factor`.
- Section 4.3 (general non-determinant rank argument): `rank_argument_general`.
- Section 4.3 (`rank_arg.tex`): `rank_argument_det`, `rank_argument_det_fin`.
- Section 5.1 (`sec:linearbound`, Linear Algebra Bound): `linear_algebra_bound`.
- Section 5.2 (`lin_bound_general.tex`): `lin_bound_arg_general_set`,
  `lin_bound_arg_general_set'`.
- Section 5.2 (`lin_bound.tex`): `lin_bound_argument_cols`, `lin_bound_argument_matrix`,
  `lin_bound_argument_cols_fin`, `lin_bound_argument_fin`.
-/

public section

namespace Papers.arxiv_2207_02728

open Matrix

/-! ### Multi-row and multi-column elementary operations -/

section MultiRowCol

variable {m n R : Type*}

section Semiring

variable [Semiring R]

/-- Adding multiples of rows `ls` into row `k` leaves every row `i ≠ k` unchanged. -/
theorem addRowsToRow_apply_of_ne [DecidableEq m] (a : R) (k : m) (ls : List m)
    (A : Matrix m n R) {i : m} (hi : i ≠ k) (j : n) :
    addRowsToRow a k ls A i j = A i j := by
  induction ls with
  | nil => rw [addRowsToRow_nil]
  | cons l ls ih =>
    simp only [addRowsToRow_cons, updateRow_ne hi]
    exact ih

/-- Adding `a • row l` for every `l ∈ ls` to row `k` (with `k ∉ ls`) adds
`a * ∑_{l ∈ ls} A l j` to entry `(k, j)`. -/
theorem addRowsToRow_apply_self [DecidableEq m] (a : R) (k : m) (ls : List m)
    (A : Matrix m n R) (hk : k ∉ ls) (j : n) :
    addRowsToRow a k ls A k j = A k j + a * (ls.map fun l ↦ A l j).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    have hkl : l ≠ k := fun h ↦ hk (h ▸ List.mem_cons_self)
    have hkls : k ∉ ls := fun h ↦ hk (List.mem_cons_of_mem l h)
    simp only [addRowsToRow_cons, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      List.map_cons, List.sum_cons, mul_add]
    rw [ih hkls, addRowsToRow_apply_of_ne a k ls A hkl j, add_assoc, add_comm (a * A l j)]

/-- Adding `a • row k` to every row in `ls` leaves any row `i ∉ ls` unchanged. -/
theorem addRowToRows_apply_of_notMem [DecidableEq m] (a : R) (k : m) (ls : List m)
    (A : Matrix m n R) {i : m} (hi : i ∉ ls) (j : n) :
    addRowToRows a k ls A i j = A i j := by
  induction ls with
  | nil => rw [addRowToRows_nil]
  | cons l ls ih =>
    have hil : i ≠ l := fun h ↦ hi (h ▸ List.mem_cons_self)
    have hils : i ∉ ls := fun h ↦ hi (List.mem_cons_of_mem l h)
    simp only [addRowToRows_cons, updateRow_ne hil]
    exact ih hils

/-- Adding `a • row k` to every row in a duplicate-free list `ls` not containing `k` replaces each
row `i ∈ ls` by `A i + a • A k`. -/
theorem addRowToRows_apply_of_mem_nodup [DecidableEq m] (a : R) (k : m) (ls : List m)
    (A : Matrix m n R) (hnodup : ls.Nodup) (hk : k ∉ ls) {i : m} (hi : i ∈ ls) (j : n) :
    addRowToRows a k ls A i j = A i j + a * A k j := by
  induction ls with
  | nil => cases hi
  | cons l ls ih =>
    rw [List.nodup_cons] at hnodup
    have hkls : k ∉ ls := fun h ↦ hk (List.mem_cons_of_mem l h)
    rcases List.mem_cons.mp hi with rfl | hils
    · simp only [addRowToRows_cons, updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [addRowToRows_apply_of_notMem a k ls A hnodup.1 j,
        addRowToRows_apply_of_notMem a k ls A hkls j]
    · have hil : i ≠ l := fun h ↦ hnodup.1 (h ▸ hils)
      simp only [addRowToRows_cons, updateRow_ne hil]
      exact ih hnodup.2 hkls hils

/-- Column-to-column addition is transpose-dual to row-to-row addition. -/
theorem addColsToCol_eq_transpose [DecidableEq n] (a : R) (k : n) (ls : List n)
    (A : Matrix m n R) :
    addColsToCol a k ls A = (addRowsToRow a k ls Aᵀ)ᵀ := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    ext i j
    rw [addColsToCol_cons, addRowsToRow_cons, ih]
    simp [Matrix.updateCol_apply, Matrix.updateRow_apply]

/-- Single-column-to-columns addition is transpose-dual to single-row-to-rows addition. -/
theorem addColToCols_eq_transpose [DecidableEq n] (a : R) (k : n) (ls : List n)
    (A : Matrix m n R) :
    addColToCols a k ls A = (addRowToRows a k ls Aᵀ)ᵀ := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    ext i j
    rw [addColToCols_cons, addRowToRows_cons, ih]
    simp [Matrix.updateCol_apply, Matrix.updateRow_apply]

/-- Adding multiples of columns `ls` into column `k` leaves every column `j ≠ k` unchanged. -/
theorem addColsToCol_apply_of_ne [DecidableEq n] (a : R) (k : n) (ls : List n)
    (A : Matrix m n R) (i : m) {j : n} (hj : j ≠ k) :
    addColsToCol a k ls A i j = A i j := by
  rw [addColsToCol_eq_transpose, transpose_apply]
  exact addRowsToRow_apply_of_ne a k ls Aᵀ hj i

/-- Adding `a • col l` for every `l ∈ ls` to column `k` (with `k ∉ ls`) adds
`a * ∑_{l ∈ ls} A i l` to entry `(i, k)`. -/
theorem addColsToCol_apply_self [DecidableEq n] (a : R) (k : n) (ls : List n)
    (A : Matrix m n R) (hk : k ∉ ls) (i : m) :
    addColsToCol a k ls A i k = A i k + a * (ls.map fun l ↦ A i l).sum := by
  rw [addColsToCol_eq_transpose, transpose_apply]
  exact addRowsToRow_apply_self a k ls Aᵀ hk i

/-- Adding `a • col k` to every column in `ls` leaves any column `j ∉ ls` unchanged. -/
theorem addColToCols_apply_of_notMem [DecidableEq n] (a : R) (k : n) (ls : List n)
    (A : Matrix m n R) (i : m) {j : n} (hj : j ∉ ls) :
    addColToCols a k ls A i j = A i j := by
  rw [addColToCols_eq_transpose, transpose_apply]
  exact addRowToRows_apply_of_notMem a k ls Aᵀ hj i

/-- Adding `a • col k` to every column in a duplicate-free list `ls` not containing `k` replaces
each column `j ∈ ls` by `col j + a • col k`. -/
theorem addColToCols_apply_of_mem_nodup [DecidableEq n] (a : R) (k : n) (ls : List n)
    (A : Matrix m n R) (hnodup : ls.Nodup) (hk : k ∉ ls) (i : m) {j : n} (hj : j ∈ ls) :
    addColToCols a k ls A i j = A i j + a * A i k := by
  rw [addColToCols_eq_transpose, transpose_apply]
  exact addRowToRows_apply_of_mem_nodup a k ls Aᵀ hnodup hk hj i

end Semiring

section DetInvariance

variable [CommRing R] [Fintype m] [DecidableEq m]

/-- Adding scalar multiples of rows `l ∈ ls` (`k ∉ ls`) to row `k` preserves the determinant. -/
theorem det_addRowsToRow (a : R) (k : m) (ls : List m) (A : Matrix m m R) (hk : k ∉ ls) :
    (addRowsToRow a k ls A).det = A.det := by
  induction ls with
  | nil => rw [addRowsToRow_nil]
  | cons l ls ih =>
    have hkl : k ≠ l := fun h ↦ hk (h ▸ List.mem_cons_self)
    have hkls : k ∉ ls := fun h ↦ hk (List.mem_cons_of_mem l h)
    rw [addRowsToRow_cons, det_updateRow_add_smul_self _ hkl a, ih hkls]

/-- Adding a scalar multiple of row `k` to every row `l ∈ ls` (`k ∉ ls`) preserves the
determinant. -/
theorem det_addRowToRows (a : R) (k : m) (ls : List m) (A : Matrix m m R) (hk : k ∉ ls) :
    (addRowToRows a k ls A).det = A.det := by
  induction ls with
  | nil => rw [addRowToRows_nil]
  | cons l ls ih =>
    have hlk : l ≠ k := fun h ↦ hk (h ▸ List.mem_cons_self)
    have hkls : k ∉ ls := fun h ↦ hk (List.mem_cons_of_mem l h)
    rw [addRowToRows_cons, det_updateRow_add_smul_self _ hlk a, ih hkls]

/-- Adding scalar multiples of columns `l ∈ ls` (`k ∉ ls`) to column `k` preserves the
determinant. -/
theorem det_addColsToCol (a : R) (k : m) (ls : List m) (A : Matrix m m R) (hk : k ∉ ls) :
    (addColsToCol a k ls A).det = A.det := by
  rw [addColsToCol_eq_transpose, det_transpose, det_addRowsToRow a k ls Aᵀ hk, det_transpose]

/-- Adding a scalar multiple of column `k` to every column `l ∈ ls` (`k ∉ ls`) preserves the
determinant. -/
theorem det_addColToCols (a : R) (k : m) (ls : List m) (A : Matrix m m R) (hk : k ∉ ls) :
    (addColToCols a k ls A).det = A.det := by
  rw [addColToCols_eq_transpose, det_transpose, det_addRowToRows a k ls Aᵀ hk, det_transpose]

end DetInvariance

end MultiRowCol

/-! ### Uniform Gram-matrix determinant via elementary row and column operations -/

section UniformGramDet

private lemma finRange_tail_nodup (n : ℕ) : (List.finRange (n + 1)).tail.Nodup :=
  (List.nodup_finRange (n + 1)).tail

private lemma zero_notMem_finRange_tail (n : ℕ) :
    (0 : Fin (n + 1)) ∉ (List.finRange (n + 1)).tail := by
  have hcons : List.finRange (n + 1) = 0 :: (List.finRange (n + 1)).tail := by
    rw [List.finRange_succ]
    rfl
  have hnodup := List.nodup_finRange (n + 1)
  rw [hcons, List.nodup_cons] at hnodup
  exact hnodup.1

private lemma mem_finRange_tail_iff {n : ℕ} (i : Fin (n + 1)) :
    i ∈ (List.finRange (n + 1)).tail ↔ i ≠ 0 := by
  have hcons : List.finRange (n + 1) = 0 :: (List.finRange (n + 1)).tail := by
    rw [List.finRange_succ]
    rfl
  constructor
  · intro hi h0
    exact zero_notMem_finRange_tail n (h0 ▸ hi)
  · intro hi
    have hmem : i ∈ List.finRange (n + 1) := List.mem_finRange i
    rw [hcons, List.mem_cons] at hmem
    exact hmem.resolve_left hi

private lemma gram_uniform_apply {R : Type*} [CommRing R] {v : ℕ} (r lam : R) (i j : Fin v) :
    (lam • Matrix.of (fun _ _ : Fin v ↦ (1 : R)) +
        (r - lam) • (1 : Matrix (Fin v) (Fin v) R)) i j =
      if i = j then r else lam := by
  by_cases h : i = j
  · subst h
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, ite_true]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply_ne h,
      smul_eq_mul, mul_one, mul_zero, add_zero, h, ite_false]

private lemma sum_map_finRange_tail_const_diag {R : Type*} [CommRing R] (n : ℕ) (r lam : R)
    (j : Fin (n + 1)) :
    ((List.finRange (n + 1)).tail.map fun l ↦
        (lam • Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R)) +
          (r - lam) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) l j).sum =
      if j = 0 then (n : R) * lam else r + ((n : R) - 1) * lam := by
  have htail : (List.finRange (n + 1)).tail = (List.finRange n).map Fin.succ := by
    rw [List.finRange_succ]
    rfl
  rw [htail, List.map_map]
  split_ifs with hj
  · subst hj
    have hconst :
        ((List.finRange n).map fun k : Fin n ↦
          (lam • Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R)) +
            (r - lam) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) k.succ 0) =
          List.replicate n lam := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro i hi₁ hi₂
        simp [Fin.succ_ne_zero]
    change ((List.finRange n).map fun k : Fin n ↦
      (lam • Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R)) +
        (r - lam) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) k.succ 0).sum = (n : R) * lam
    rw [hconst, List.sum_replicate, nsmul_eq_mul]
  · obtain ⟨k₀, rfl⟩ := Fin.exists_succ_eq.mpr hj
    have hfinset :
        ((List.finRange n).map fun k : Fin n ↦
          (lam • Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R)) +
            (r - lam) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) k.succ k₀.succ).sum =
          ∑ k : Fin n,
            (lam + if k = k₀ then r - lam else 0) := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gram_uniform_apply]
      by_cases hk : k = k₀
      · subst hk
        simp
      · have hne : k.succ ≠ k₀.succ := fun h ↦ hk (Fin.succ_injective _ h)
        simp [hk, hne]
    change ((List.finRange n).map fun k : Fin n ↦
      (lam • Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R)) +
        (r - lam) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) k.succ k₀.succ).sum =
      r + ((n : R) - 1) * lam
    rw [hfinset, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring

/-- Determinant of the `v × v` uniform Gram matrix `lam • J + (r - lam) • I` over any commutative
ring for `0 < v`, proved directly by reducing to lower-triangular form via `addRowsToRow` and
`addColToCols`. -/
theorem det_gram_uniform {R : Type*} [CommRing R] {v : ℕ} (hv : 0 < v) (r lam : R) :
    (lam • Matrix.of (fun _ _ : Fin v ↦ (1 : R)) +
        (r - lam) • (1 : Matrix (Fin v) (Fin v) R)).det =
      (r + lam * ((v - 1 : ℕ) : R)) * (r - lam) ^ (v - 1) := by
  cases v with
  | zero => exact absurd hv (Nat.lt_irrefl 0)
  | succ n =>
    set B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
      lam • Matrix.of (fun _ _ : Fin (n + 1) ↦ (1 : R)) +
        (r - lam) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    set ls : List (Fin (n + 1)) := (List.finRange (n + 1)).tail
    have h0ls : (0 : Fin (n + 1)) ∉ ls := zero_notMem_finRange_tail n
    have hnodup : ls.Nodup := finRange_tail_nodup n
    set B₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := addRowsToRow (1 : R) 0 ls B
    set B₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := addColToCols (-1 : R) 0 ls B₁
    have hdet : B.det = B₂.det := by
      rw [show B₂.det = B₁.det from det_addColToCols (-1) 0 ls B₁ h0ls,
        show B₁.det = B.det from det_addRowsToRow 1 0 ls B h0ls]
    have hB₁_row0 : ∀ j : Fin (n + 1), B₁ 0 j = r + lam * (n : R) := by
      intro j
      rw [show B₁ 0 j = B 0 j + 1 * (ls.map fun l ↦ B l j).sum from
        addRowsToRow_apply_self 1 0 ls B h0ls j, one_mul,
        show (ls.map fun l ↦ B l j).sum =
          if j = 0 then (n : R) * lam else r + ((n : R) - 1) * lam from
        sum_map_finRange_tail_const_diag n r lam j,
        show B 0 j = if (0 : Fin (n + 1)) = j then r else lam from gram_uniform_apply r lam 0 j]
      by_cases hj : j = 0
      · subst hj
        simp only [ite_true]
        ring
      · have h0j : (0 : Fin (n + 1)) ≠ j := Ne.symm hj
        simp only [hj, h0j, ite_false]
        ring
    have hB₁_ne0 : ∀ {i : Fin (n + 1)} (hi : i ≠ 0) (j : Fin (n + 1)), B₁ i j = B i j := by
      intro i hi j
      exact addRowsToRow_apply_of_ne 1 0 ls B hi j
    have hlower : B₂.IsLowerTriangular := by
      intro i j hij
      have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
      have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
      have hjls : j ∈ ls := (mem_finRange_tail_iff j).mpr hj0
      rw [show B₂ i j = B₁ i j + (-1 : R) * B₁ i 0 from
        addColToCols_apply_of_mem_nodup (-1) 0 ls B₁ hnodup h0ls i hjls]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hB₁_row0 j, hB₁_row0 0]
        ring
      · rw [hB₁_ne0 hi0 j, hB₁_ne0 hi0 0,
          show B i j = if i = j then r else lam from gram_uniform_apply r lam i j,
          show B i 0 = if i = 0 then r else lam from gram_uniform_apply r lam i 0]
        simp only [hlt.ne, hi0, ite_false]
        ring
    have hdiag : ∀ i : Fin (n + 1), B₂ i i = if i = 0 then r + lam * (n : R) else r - lam := by
      intro i
      by_cases hi0 : i = 0
      · subst hi0
        simp only [ite_true]
        rw [show B₂ 0 0 = B₁ 0 0 from
          addColToCols_apply_of_notMem (-1) 0 ls B₁ 0 h0ls, hB₁_row0 0]
      · have hils : i ∈ ls := (mem_finRange_tail_iff i).mpr hi0
        simp only [hi0, ite_false]
        rw [show B₂ i i = B₁ i i + (-1 : R) * B₁ i 0 from
          addColToCols_apply_of_mem_nodup (-1) 0 ls B₁ hnodup h0ls i hils,
          hB₁_ne0 hi0 i, hB₁_ne0 hi0 0,
          show B i i = if i = i then r else lam from gram_uniform_apply r lam i i,
          show B i 0 = if i = 0 then r else lam from gram_uniform_apply r lam i 0]
        simp only [ite_true, hi0, ite_false]
        ring
    rw [hdet, Matrix.det_of_isLowerTriangular B₂ hlower]
    simp only [hdiag, Fin.prod_univ_succ, ite_true, Fin.succ_ne_zero, ite_false,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

end UniformGramDet

/-! ### The rank argument -/

section RankArgument

/-- The rank of a matrix product `A * B` is at most the minimum of the ranks of `A` and `B`. -/
theorem rank_mat_mult_le_min_rank_factor {m n o R : Type*} [CommSemiring R] [StrongRankCondition R]
    [Fintype n] [Fintype o] (A : Matrix m n R) (B : Matrix n o R) :
    (A * B).rank ≤ min A.rank B.rank :=
  Matrix.rank_mul_le A B

/-- General rank argument without determinants: if `M * N` has full rank `Fintype.card m`, then
`Fintype.card m ≤ Fintype.card n`. -/
theorem rank_argument_general {m n R : Type*} [CommSemiring R] [StrongRankCondition R]
    [Fintype m] [Fintype n] (M : Matrix m n R) (N : Matrix n m R)
    (hrank : (M * N).rank = Fintype.card m) :
    Fintype.card m ≤ Fintype.card n := by
  calc Fintype.card m = (M * N).rank := hrank.symm
    _ ≤ min M.rank N.rank := rank_mat_mult_le_min_rank_factor M N
    _ ≤ M.rank := min_le_left _ _
    _ ≤ Fintype.card n := M.rank_le_card_width

/-- Determinant rank argument for a general product: if `det (M * N) ≠ 0` over a field, then
`Fintype.card m ≤ Fintype.card n`. -/
theorem rank_argument_det_mul {m n F : Type*} [Field F] [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n F) (N : Matrix n m F) (hdet : (M * N).det ≠ 0) :
    Fintype.card m ≤ Fintype.card n :=
  rank_argument_general M N (Matrix.rank_of_det_ne_zero hdet)

/-- Determinant rank argument for `M * Mᵀ`: if `det (M * Mᵀ) ≠ 0` over a field, then
`Fintype.card m ≤ Fintype.card n`. -/
theorem rank_argument_det {m n F : Type*} [Field F] [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n F) (hdet : (M * Mᵀ).det ≠ 0) :
    Fintype.card m ≤ Fintype.card n :=
  rank_argument_det_mul M Mᵀ hdet

/-- `Fin`-indexed specialization of `rank_argument_det`: if `M` is an `x × y` matrix over a field
with `det (M * Mᵀ) ≠ 0`, then `x ≤ y`. -/
theorem rank_argument_det_fin {x y : ℕ} {F : Type*} [Field F] (M : Matrix (Fin x) (Fin y) F)
    (hdet : (M * Mᵀ).det ≠ 0) :
    x ≤ y := by
  simpa using rank_argument_det M hdet

end RankArgument

/-! ### The linear algebra bound method -/

section LinearBound

/-- Linear Algebra Bound: any finite linearly independent family in a finite-dimensional vector
space has cardinality at most the dimension of the space. -/
theorem linear_algebra_bound {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Fintype ι] (v : ι → V) (hv : LinearIndependent F v) :
    Fintype.card ι ≤ Module.finrank F V :=
  hv.fintype_card_le_finrank

/-- Linear algebra bound for a `Finset` of linearly independent vectors in `Fin nr → F`. -/
theorem lin_bound_arg_general_set {F : Type*} [Field F] {nr : ℕ} (A : Finset (Fin nr → F))
    (hli : LinearIndependent F (fun v : A ↦ v.1)) :
    A.card ≤ nr := by
  have h := linear_algebra_bound (fun v : A ↦ v.1) hli
  simpa using h

/-- Linear algebra bound for an arbitrary `Set` of linearly independent vectors in `Fin nr → F`:
finiteness is deduced automatically from linear independence in a finite-dimensional space. -/
theorem lin_bound_arg_general_set' {F : Type*} [Field F] {nr : ℕ} (A : Set (Fin nr → F))
    (hli : LinearIndependent F ((↑) : A → Fin nr → F)) :
    A.Finite ∧ A.ncard ≤ nr := by
  have hfin : A.Finite := hli.setFinite
  refine ⟨hfin, ?_⟩
  have h := hfin.fintype
  have hcard : Fintype.card A ≤ nr := by
    simpa using linear_algebra_bound ((↑) : A → Fin nr → F) hli
  rwa [Set.ncard_def, ← Set.coe_fintypeCard, ENat.toNat_natCast]

/-- Linear algebra bound from coordinatewise linear independence of matrix columns: if the only
linear combination of the columns of `A : Matrix m n F` equal to zero has all coefficients zero,
then `Fintype.card n ≤ Fintype.card m`. -/
theorem lin_bound_argument_cols {m n F : Type*} [Field F] [Fintype m] [Fintype n]
    (A : Matrix m n F)
    (hlin : ∀ c : n → F, (∀ i : m, ∑ j : n, c j * A i j = 0) → ∀ j : n, c j = 0) :
    Fintype.card n ≤ Fintype.card m := by
  have hli : LinearIndependent F A.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine hlin c fun i ↦ ?_
    have hi := congr_fun hc i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  simpa using linear_algebra_bound A.col hli

/-- Linear algebra bound on a matrix with distinct columns (`lin_bound.tex`): if the columns of `A`
are pairwise distinct and every linear combination weighted by a function `f` of the columns that
vanishes coordinatewise forces `f (A.col j) = 0` for all `j`, then
`Fintype.card n ≤ Fintype.card m`. -/
theorem lin_bound_argument_matrix {m n F : Type*} [Field F] [Fintype m] [Fintype n]
    (A : Matrix m n F) (hcol : Function.Injective A.col)
    (hlin : ∀ f : (m → F) → F,
      (∀ i : m, ∑ j : n, f (A.col j) * A i j = 0) → ∀ j : n, f (A.col j) = 0) :
    Fintype.card n ≤ Fintype.card m := by
  classical
  refine lin_bound_argument_cols A fun c hc j ↦ ?_
  let f : (m → F) → F := fun v ↦
    if hv : ∃ k : n, A.col k = v then c hv.choose else 0
  have hf : ∀ k : n, f (A.col k) = c k := by
    intro k
    have hex : ∃ k' : n, A.col k' = A.col k := ⟨k, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact congr_arg c (hcol hex.choose_spec)
  have hzero := hlin f (fun i ↦ by simpa [hf] using hc i) j
  rwa [hf] at hzero

/-- `Fin`-indexed specialization of `lin_bound_argument_cols`. -/
theorem lin_bound_argument_cols_fin {nr nc : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin nr) (Fin nc) F)
    (hlin : ∀ c : Fin nc → F, (∀ i : Fin nr, ∑ j : Fin nc, c j * A i j = 0) →
      ∀ j : Fin nc, c j = 0) :
    nc ≤ nr := by
  simpa using lin_bound_argument_cols A hlin

/-- `Fin`-indexed specialization of `lin_bound_argument_matrix`. -/
theorem lin_bound_argument_fin {nr nc : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin nr) (Fin nc) F) (hcol : Function.Injective A.col)
    (hlin : ∀ f : (Fin nr → F) → F,
      (∀ i : Fin nr, ∑ j : Fin nc, f (A.col j) * A i j = 0) → ∀ j : Fin nc, f (A.col j) = 0) :
    nc ≤ nr := by
  simpa using lin_bound_argument_matrix A hcol hlin

end LinearBound

/-! ### Concrete non-degenerate witnesses -/

section Witnesses

/-- Concrete 3x3 uniform Gram determinant witness (`r = 3`, `lam = 1`, `det = 20`). -/
theorem witness_det_gram_uniform_three :
    ((1 : ℤ) • Matrix.of (fun _ _ : Fin 3 ↦ (1 : ℤ)) +
        ((3 : ℤ) - 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ)).det = 20 := by
  rw [det_gram_uniform (by decide : 0 < 3) (3 : ℤ) (1 : ℤ)]
  norm_num

/-- Concrete 2x3 rational matrix witness exercising `rank_argument_det_fin`. -/
theorem witness_rank_argument_det_fin :
    ∃ M : Matrix (Fin 2) (Fin 3) ℚ, (M * Mᵀ).det ≠ 0 ∧ (2 : ℕ) ≤ 3 := by
  let M : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | _, _ => 0
  have hdet : (M * Mᵀ).det ≠ 0 := by
    have hval : (M * Mᵀ).det = 3 := by
      rw [Matrix.det_fin_two]
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      simp [M]
      norm_num
    rw [hval]
    norm_num
  exact ⟨M, hdet, rank_argument_det_fin M hdet⟩

/-- Concrete 3x3 binary matrix witness over `ZMod 2` exercising `lin_bound_argument_fin`. -/
theorem witness_lin_bound_argument_fin :
    ∃ A : Matrix (Fin 3) (Fin 3) (ZMod 2),
      Function.Injective A.col ∧
      (∀ f : (Fin 3 → ZMod 2) → ZMod 2,
        (∀ i : Fin 3, ∑ j : Fin 3, f (A.col j) * A i j = 0) →
          ∀ j : Fin 3, f (A.col j) = 0) ∧
      (3 : ℕ) ≤ 3 := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod 2) := (1 : Matrix (Fin 3) (Fin 3) (ZMod 2))
  have hcol : Function.Injective A.col := by
    intro j₁ j₂ h
    have hval := congr_fun h j₁
    by_contra hne
    simp [A, hne] at hval
  have hlin : ∀ f : (Fin 3 → ZMod 2) → ZMod 2,
      (∀ i : Fin 3, ∑ j : Fin 3, f (A.col j) * A i j = 0) →
        ∀ j : Fin 3, f (A.col j) = 0 := by
    intro f hf j
    simpa [A, Matrix.one_apply] using hf j
  exact ⟨A, hcol, hlin, lin_bound_argument_fin A hcol hlin⟩

end Witnesses

end Papers.arxiv_2207_02728

end
