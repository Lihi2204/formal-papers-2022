module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Młotkowski, "Quadratic embedding
   constants of path graphs", arXiv:2201.01351, https://arxiv.org/abs/2201.01351, DOI:
   https://doi.org/10.1016/j.laa.2022.02.037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_01351.Polynomials

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Auxiliary Family of Matrices for Path-Graph Quadratic Embedding Constants

Complete formalization using standard Lean axioms of Section 3 ("A family of matrices") of
Wojciech Młotkowski, *Quadratic embedding constants of path graphs* (`arXiv:2201.01351`,
`qecforpathscorrectedtry.tex`, lines 342–537).

Note on terminology: in Młotkowski's paper (line 103), a real symmetric matrix is called "positive
definite" when all of its eigenvalues are nonnegative, corresponding to `Matrix.PosSemidef` in
Mathlib (uniformly covering both finite `Fin n` and infinite `ℕ` / `ℕ+` index types).

## Main declarations

* `minShiftDiag`, `minShiftDiag_def`, `minShiftDiag_apply`, `minShiftDiag_apply_one_based`,
  `isSymm_minShiftDiag`, `isHermitian_minShiftDiag`, `submatrix_minShiftDiag_castLE`: finite
  $n \times n$ real symmetric matrix $A_n(s, t) = [\min\{i, j\} + s + t \delta_{i,j}]_{i,j=1}^n$.
* `infMinShiftDiag`, `infMinShiftDiag_def`, `infMinShiftDiag_apply`, `isSymm_infMinShiftDiag`,
  `isHermitian_infMinShiftDiag`, `submatrix_infMinShiftDiag_fin`, `pnatMinShiftDiag`,
  `pnatMinShiftDiag_def`, `pnatMinShiftDiag_apply`,
  `posSemidef_pnatMinShiftDiag_iff_infMinShiftDiag`: infinite matrices $A_\infty(s, t)$
  indexed by `ℕ` and by `ℕ+`.
* `minShiftDiag_posSemidef_mono`, `minShiftDiag_posSemidef_of_infMinShiftDiag`,
  `infMinShiftDiag_posSemidef_mono`: parameter and dimension monotonicity of positive
  semidefiniteness.
* `det_minShiftDiag`, `det_minShiftDiag_eq_add`, `posSemidef_minShiftDiag_iff`: determinant
  formula $\det A_n(s, t) = S_n(1, s + 1; t)$ and positive-semidefinite characterization
  $t > t_n \wedge S_n(1, s + 1; t) \ge 0$.
* `det_minShiftDiag_same`, `charpoly_neg_minShiftDiag_zero`, `splits_mlotkowskiS_one_add_one`,
  `im_eq_zero_of_aeval_mlotkowskiS_one_add_one_eq_zero`: diagonal specialization
  $\det A_n(t, t) = W_n(t)$ and reality of all roots of $S_n(1, s_0 + 1; X)$.
* `posSemidef_minShiftDiag_same_iff`, `posSemidef_minShiftDiag_neg_half_iff`,
  `posSemidef_minShiftDiag_zero_iff`, `posSemidef_minShiftDiag_two_mul_iff`: explicit
  trigonometric thresholds for $A_n(t, t)$, $A_n(-1/2, t)$, $A_n(0, t)$, and $A_n(2t, t)$.
* `posSemidef_infMinShiftDiag_iff`, `posSemidef_pnatMinShiftDiag_iff`,
  `posSemidef_four_smul_infMinShiftDiag_neg_half_neg_quarter`,
  `four_smul_infMinShiftDiag_neg_half_neg_quarter_apply`: positive semidefiniteness of
  $A_\infty(s, t)$ ($1 + 4 t \ge 0 \wedge 1 + 2 s + \sqrt{1 + 4 t} \ge 0$) and the concrete
  boundary example $4 A_\infty(-1/2, -1/4)$.

## Source correspondence

All items correspond to Section 3 of
`qecforpathscorrectedtry.tex` (declarations in
`Papers.arxiv_2201_01351`):
* Lines 345–354: `minShiftDiag`, `infMinShiftDiag`, `pnatMinShiftDiag`,
  `minShiftDiag_posSemidef_mono`, `infMinShiftDiag_posSemidef_mono`.
* , ,  (lines 358–369):
  `det_minShiftDiag`, `det_minShiftDiag_eq_add`, `posSemidef_minShiftDiag_iff`.
* Lines 429–438: `det_minShiftDiag_same`, `charpoly_neg_minShiftDiag_zero`,
  `splits_mlotkowskiS_one_add_one`, `im_eq_zero_of_aeval_mlotkowskiS_one_add_one_eq_zero`.
*  (lines 443–463): `posSemidef_minShiftDiag_same_iff`,
  `posSemidef_minShiftDiag_neg_half_iff`, `posSemidef_minShiftDiag_zero_iff`,
  `posSemidef_minShiftDiag_two_mul_iff`.
*  and example (lines 485–536): `posSemidef_infMinShiftDiag_iff`,
  `posSemidef_pnatMinShiftDiag_iff`, `posSemidef_four_smul_infMinShiftDiag_neg_half_neg_quarter`,
  `four_smul_infMinShiftDiag_neg_half_neg_quarter_apply`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Polynomial
open Matrix

namespace Papers.arxiv_2201_01351

/-! ### Finite and infinite matrix definitions and structural API -/

/-- Finite $n \times n$ real matrix $A_n(s, t) = [\min\{i, j\} + s + t \delta_{i,j}]_{i,j=1}^n$,
indexed on `Fin n` with 0-based coordinates `min i.val j.val + 1`. -/
noncomputable def minShiftDiag (n : ℕ) (s t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ (↑(min i.val j.val) + 1 : ℝ) + s + if i = j then t else 0

/-- Explicit `Matrix.of` definition of `minShiftDiag`. -/
theorem minShiftDiag_def (n : ℕ) (s t : ℝ) :
    minShiftDiag n s t =
      Matrix.of fun i j : Fin n ↦ (↑(min i.val j.val) + 1 : ℝ) + s + if i = j then t else 0 := rfl

/-- Entry formula for `minShiftDiag n s t` at `(i, j)`. -/
@[simp, grind =]
theorem minShiftDiag_apply (n : ℕ) (s t : ℝ) (i j : Fin n) :
    minShiftDiag n s t i j = (↑(min i.val j.val) + 1 : ℝ) + s + if i = j then t else 0 := rfl

/-- One-based entry formula `min (i.val + 1) (j.val + 1) + s + t δ_{i,j}` for `minShiftDiag`. -/
theorem minShiftDiag_apply_one_based (n : ℕ) (s t : ℝ) (i j : Fin n) :
    minShiftDiag n s t i j =
      (↑(min (i.val + 1) (j.val + 1)) : ℝ) + s + if i = j then t else 0 := by
  have hmin : (↑(min (i.val + 1) (j.val + 1)) : ℝ) = ↑(min i.val j.val) + 1 := by
    rw [Nat.add_min_add_right]
    push_cast
    rfl
  rw [minShiftDiag_apply, hmin]

/-- `minShiftDiag n s t` is symmetric for all `n`, `s`, `t`. -/
theorem isSymm_minShiftDiag (n : ℕ) (s t : ℝ) : (minShiftDiag n s t).IsSymm :=
  IsSymm.ext fun i j ↦ by simp [min_comm, eq_comm]

/-- `minShiftDiag n s t` is Hermitian over `ℝ` for all `n`, `s`, `t`. -/
theorem isHermitian_minShiftDiag (n : ℕ) (s t : ℝ) : (minShiftDiag n s t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_minShiftDiag n s t)

/-- Leading principal submatrix of `minShiftDiag n₁ s t` of size `n₂ ≤ n₁` is
`minShiftDiag n₂ s t`. -/
@[simp, grind =]
theorem submatrix_minShiftDiag_castLE {n₁ n₂ : ℕ} (hn : n₂ ≤ n₁) (s t : ℝ) :
    (minShiftDiag n₁ s t).submatrix (Fin.castLE hn) (Fin.castLE hn) = minShiftDiag n₂ s t := by
  ext i j
  simp [(Fin.castLE_injective hn).eq_iff]

/-- Infinite real matrix $A_\infty(s, t) = [\min\{i, j\} + s + t \delta_{i,j}]_{i,j=1}^\infty$
indexed on `ℕ` via 0-based coordinates `min i j + 1`. -/
noncomputable def infMinShiftDiag (s t : ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j : ℕ ↦ (↑(min i j) + 1 : ℝ) + s + if i = j then t else 0

/-- Explicit `Matrix.of` definition of `infMinShiftDiag`. -/
theorem infMinShiftDiag_def (s t : ℝ) :
    infMinShiftDiag s t =
      Matrix.of fun i j : ℕ ↦ (↑(min i j) + 1 : ℝ) + s + if i = j then t else 0 := rfl

/-- Entry formula for `infMinShiftDiag s t` at `(i, j)`. -/
@[simp, grind =]
theorem infMinShiftDiag_apply (s t : ℝ) (i j : ℕ) :
    infMinShiftDiag s t i j = (↑(min i j) + 1 : ℝ) + s + if i = j then t else 0 := rfl

/-- `infMinShiftDiag s t` is symmetric for all `s`, `t`. -/
theorem isSymm_infMinShiftDiag (s t : ℝ) : (infMinShiftDiag s t).IsSymm :=
  IsSymm.ext fun i j ↦ by simp [min_comm, eq_comm]

/-- `infMinShiftDiag s t` is Hermitian over `ℝ` for all `s`, `t`. -/
theorem isHermitian_infMinShiftDiag (s t : ℝ) : (infMinShiftDiag s t).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_infMinShiftDiag s t)

/-- Restricting `infMinShiftDiag s t` along `Fin.val : Fin n → ℕ` yields `minShiftDiag n s t`. -/
@[simp, grind =]
theorem submatrix_infMinShiftDiag_fin (n : ℕ) (s t : ℝ) :
    (infMinShiftDiag s t).submatrix Fin.val Fin.val = minShiftDiag n s t := by
  ext i j
  simp [Fin.ext_iff]

/-- One-indexed infinite matrix $A_\infty(s, t)$ with entries
$\min\{i, j\} + s + t \delta_{i,j}$ for $i, j \in \mathbb{N}_+$. -/
noncomputable def pnatMinShiftDiag (s t : ℝ) : Matrix ℕ+ ℕ+ ℝ :=
  Matrix.of fun i j : ℕ+ ↦ (↑(min (i : ℕ) (j : ℕ)) : ℝ) + s + if i = j then t else 0

/-- Explicit `Matrix.of` definition of `pnatMinShiftDiag`. -/
theorem pnatMinShiftDiag_def (s t : ℝ) :
    pnatMinShiftDiag s t =
      Matrix.of fun i j : ℕ+ ↦ (↑(min (i : ℕ) (j : ℕ)) : ℝ) + s + if i = j then t else 0 := rfl

/-- Entry formula for `pnatMinShiftDiag s t` at `(i, j)`. -/
@[simp, grind =]
theorem pnatMinShiftDiag_apply (s t : ℝ) (i j : ℕ+) :
    pnatMinShiftDiag s t i j = (↑(min (i : ℕ) (j : ℕ)) : ℝ) + s + if i = j then t else 0 := rfl

private def pnatPredEquiv : ℕ+ ≃ ℕ where
  toFun i := (i : ℕ) - 1
  invFun k := ⟨k + 1, Nat.succ_pos k⟩
  left_inv i := Subtype.ext (Nat.sub_add_cancel i.pos)
  right_inv _ := rfl

private lemma submatrix_infMinShiftDiag_pnatPredEquiv (s t : ℝ) :
    (infMinShiftDiag s t).submatrix pnatPredEquiv pnatPredEquiv = pnatMinShiftDiag s t := by
  ext i j
  simp only [submatrix_apply, infMinShiftDiag_apply, pnatMinShiftDiag_apply,
    EmbeddingLike.apply_eq_iff_eq]
  have hi : (pnatPredEquiv i : ℕ) + 1 = (i : ℕ) := Nat.sub_add_cancel i.pos
  have hj : (pnatPredEquiv j : ℕ) + 1 = (j : ℕ) := Nat.sub_add_cancel j.pos
  have hmin : (↑(min (pnatPredEquiv i) (pnatPredEquiv j)) + 1 : ℝ) = ↑(min (i : ℕ) (j : ℕ)) := by
    have hnat : min (pnatPredEquiv i) (pnatPredEquiv j) + 1 = min (i : ℕ) (j : ℕ) := by
      rw [← Nat.add_min_add_right, hi, hj]
    exact_mod_cast hnat
  rw [hmin]

/-- Positive semidefiniteness of `pnatMinShiftDiag s t` is equivalent to that of
`infMinShiftDiag s t`. -/
theorem posSemidef_pnatMinShiftDiag_iff_infMinShiftDiag (s t : ℝ) :
    (pnatMinShiftDiag s t).PosSemidef ↔ (infMinShiftDiag s t).PosSemidef := by
  rw [← submatrix_infMinShiftDiag_pnatPredEquiv, posSemidef_submatrix_equiv]

/-! ### Parameter and dimension monotonicity -/

/-- Monotonicity of positive semidefiniteness for `minShiftDiag`: if $s_1 \le s_2$, $t_1 \le t_2$,
$n_2 \le n_1$, and $A_{n_1}(s_1, t_1)$ is positive semidefinite, then so is $A_{n_2}(s_2, t_2)$. -/
theorem minShiftDiag_posSemidef_mono {n₁ n₂ : ℕ} {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (hn : n₂ ≤ n₁) (h : (minShiftDiag n₁ s₁ t₁).PosSemidef) :
    (minShiftDiag n₂ s₂ t₂).PosSemidef := by
  have hshift :
      minShiftDiag n₁ s₂ t₂ =
        minShiftDiag n₁ s₁ t₁ + Matrix.of (fun _ _ : Fin n₁ ↦ s₂ - s₁) +
          diagonal (fun _ : Fin n₁ ↦ t₂ - t₁) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]; ring
  have hconst : (Matrix.of fun _ _ : Fin n₁ ↦ s₂ - s₁).PosSemidef :=
    TauCeti.posSemidef_const_of_nonneg (sub_nonneg.mpr hs)
  have hlarge : (minShiftDiag n₁ s₂ t₂).PosSemidef := by
    rw [hshift]
    exact (h.add hconst).add (PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr ht)
  rw [← submatrix_minShiftDiag_castLE hn s₂ t₂]
  exact hlarge.submatrix (Fin.castLE hn)

/-- Every finite leading principal matrix `minShiftDiag n s t` is positive semidefinite when
`infMinShiftDiag s t` is positive semidefinite. -/
theorem minShiftDiag_posSemidef_of_infMinShiftDiag (n : ℕ) {s t : ℝ}
    (h : (infMinShiftDiag s t).PosSemidef) : (minShiftDiag n s t).PosSemidef := by
  rw [← submatrix_infMinShiftDiag_fin n s t]
  exact h.submatrix Fin.val

/-- Parameter monotonicity of positive semidefiniteness for `infMinShiftDiag`. -/
theorem infMinShiftDiag_posSemidef_mono {s₁ s₂ t₁ t₂ : ℝ} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (h : (infMinShiftDiag s₁ t₁).PosSemidef) : (infMinShiftDiag s₂ t₂).PosSemidef := by
  have hshift :
      infMinShiftDiag s₂ t₂ =
        infMinShiftDiag s₁ t₁ + Matrix.of (fun _ _ : ℕ ↦ s₂ - s₁) +
          diagonal (fun _ : ℕ ↦ t₂ - t₁) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]; ring
  have hconst : (Matrix.of fun _ _ : ℕ ↦ s₂ - s₁).PosSemidef :=
    TauCeti.posSemidef_const_of_nonneg (sub_nonneg.mpr hs)
  rw [hshift]
  exact (h.add hconst).add (PosSemidef.diagonal fun _ ↦ sub_nonneg.mpr ht)

/-! ### Determinant formula and finite positive-semidefinite criterion -/

private lemma two_step_nat_ind {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := by
  suffices ∀ n, P n ∧ P (n + 1) from fun n ↦ (this n).1
  intro n; induction n with
  | zero => exact ⟨h0, h1⟩
  | succ n ih => exact ⟨ih.2, hstep n ih.1 ih.2⟩

private lemma det_corner_perturbation (m : ℕ) (s t : ℝ) :
    ((minShiftDiag (m + 2) s t).submatrix ((Fin.last m).castSucc).succAbove Fin.castSucc).det =
      (minShiftDiag (m + 1) s t).det - t * (minShiftDiag m s t).det := by
  set p : Fin (m + 2) := (Fin.last m).castSucc
  set B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    (minShiftDiag (m + 2) s t).submatrix p.succAbove Fin.castSucc
  set A' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := minShiftDiag (m + 1) s t
  set u : Fin (m + 1) → ℝ := fun r ↦ A' r (Fin.last m)
  set v : Fin (m + 1) → ℝ := fun r ↦ if r = Fin.last m then -t else 0
  have hB_eq : B = A'.updateCol (Fin.last m) (u + v) := by
    ext r j
    by_cases hj : j = Fin.last m
    · subst hj
      simp only [B, A', u, v, Pi.add_apply, updateCol_self, submatrix_apply, minShiftDiag_apply]
      by_cases hr : r = Fin.last m
      · subst hr
        have hp_succ : p.succAbove (Fin.last m) = Fin.last (m + 1) := by
          ext; simp [p, Fin.succAbove]
        have hne : Fin.last (m + 1) ≠ (Fin.last m).castSucc := by
          intro h; have := congrArg Fin.val h; simp at this
        simp only [hp_succ, hne, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
        rw [Nat.min_eq_right (Nat.le_succ m), min_self]
        ring
      · have hr_lt : r.val < m := lt_of_le_of_ne (Fin.le_last r) (Fin.val_ne_of_ne hr)
        have hp_succ : p.succAbove r = r.castSucc :=
          Fin.succAbove_of_castSucc_lt p r (by simpa [p, Fin.ext_iff, Fin.lt_def] using hr_lt)
        have hne : r.castSucc ≠ (Fin.last m).castSucc := fun h ↦ hr (Fin.castSucc_injective _ h)
        simp [hr, hp_succ, hne]
    · simp only [B, A', updateCol_ne hj, submatrix_apply, minShiftDiag_apply]
      by_cases hr : r = Fin.last m
      · subst hr
        have hj_lt : j.val < m := lt_of_le_of_ne (Fin.le_last j) (Fin.val_ne_of_ne hj)
        have hp_succ : p.succAbove (Fin.last m) = Fin.last (m + 1) := by
          ext; simp [p, Fin.succAbove]
        have hne1 : Fin.last (m + 1) ≠ j.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : Fin.last m ≠ j := Ne.symm hj
        simp only [hp_succ, hne1, hne2, ↓reduceIte, Fin.val_last, Fin.val_castSucc]
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      · have hr_lt : r.val < m := lt_of_le_of_ne (Fin.le_last r) (Fin.val_ne_of_ne hr)
        have hp_succ : p.succAbove r = r.castSucc :=
          Fin.succAbove_of_castSucc_lt p r (by simpa [p, Fin.ext_iff, Fin.lt_def] using hr_lt)
        simp [hp_succ, (Fin.castSucc_injective _).eq_iff]
  have hu : A'.updateCol (Fin.last m) u = A' := updateCol_eq_self A' (Fin.last m)
  have hv_det : (A'.updateCol (Fin.last m) v).det = -t * (minShiftDiag m s t).det := by
    rw [det_succ_column (A'.updateCol (Fin.last m) v) (Fin.last m), Fin.sum_univ_castSucc]
    have hzero : ∀ k : Fin m,
        (-1 : ℝ) ^ ((k.castSucc : ℕ) + (Fin.last m : ℕ)) *
          (A'.updateCol (Fin.last m) v) k.castSucc (Fin.last m) *
          ((A'.updateCol (Fin.last m) v).submatrix k.castSucc.succAbove
            (Fin.last m).succAbove).det = 0 := fun k ↦ by simp [v, Fin.castSucc_ne_last]
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k, zero_add]
    have hsub :
        (A'.updateCol (Fin.last m) v).submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
          minShiftDiag m s t := by
      ext i j; simp [A', Fin.succAbove_last]
    have hsign : (-1 : ℝ) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      simp [Fin.val_last, ← two_mul, pow_mul]
    rw [hsub, hsign, one_mul]; simp [v]
  rw [hB_eq, det_updateCol_add, hu, hv_det]
  ring

/-- For all `n : ℕ` and `s t : ℝ`, the determinant of `minShiftDiag n s t` equals
`S_n(1, s + 1; t)`. -/
theorem det_minShiftDiag (n : ℕ) (s t : ℝ) :
    (minShiftDiag n s t).det = (mlotkowskiS n 1 (s + 1)).eval t := by
  induction n using two_step_nat_ind with
  | h0 => simp
  | h1 =>
    rw [det_fin_one, eval_mlotkowskiS_one]
    simp; ring
  | hstep m hm hm1 =>
    set A := minShiftDiag (m + 2) s t
    set p : Fin (m + 2) := (Fin.last m).castSucc
    set q : Fin (m + 2) := Fin.last (m + 1)
    have hqp : q ≠ p := by
      intro h; have := congrArg Fin.val h; simp [p, q] at this
    set M := A.updateCol q (fun i ↦ A i q + (-1 : ℝ) • A i p)
    have hM_det : A.det = M.det := (det_updateCol_add_smul_self A hqp (-1 : ℝ)).symm
    rw [hM_det, det_succ_column M q, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hzero : ∀ k : Fin m,
        (-1 : ℝ) ^ ((k.castSucc.castSucc : ℕ) + (q : ℕ)) * M k.castSucc.castSucc q *
          (M.submatrix k.castSucc.castSucc.succAbove q.succAbove).det = 0 := by
      intro k
      have hk_lt : (k : ℕ) < m := k.isLt
      have hkq : k.castSucc.castSucc ≠ q := by
        intro h; have := congrArg Fin.val h; simp [q] at this; omega
      have hkp : k.castSucc.castSucc ≠ p := by
        intro h; have := congrArg Fin.val h; simp [p] at this; omega
      have hMq : M k.castSucc.castSucc q = 0 := by
        simp only [M, A, updateCol_self, minShiftDiag_apply, hkq, hkp, ↓reduceIte,
          Fin.val_castSucc, q, p, Fin.val_last, neg_smul, one_smul]
        rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        ring
      rw [hMq, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero fun k _ ↦ hzero k, zero_add]
    have hMp : M p q = -t := by
      have hpq : p ≠ q := hqp.symm
      simp only [M, A, updateCol_self, minShiftDiag_apply, hpq, ↓reduceIte, p, q,
        Fin.val_castSucc, Fin.val_last, neg_smul, one_smul]
      rw [Nat.min_eq_left (Nat.le_succ m), min_self]; ring
    have hMq : M q q = 1 + t := by
      simp only [M, A, updateCol_self, minShiftDiag_apply, hqp, ↓reduceIte, p, q,
        Fin.val_castSucc, Fin.val_last, neg_smul, one_smul]
      rw [min_self, Nat.min_eq_right (Nat.le_succ m)]
      push_cast; ring
    have hsub_p : M.submatrix p.succAbove q.succAbove = A.submatrix p.succAbove Fin.castSucc := by
      ext i j; simp [M, q, Fin.succAbove_last]
    have hsub_q : M.submatrix q.succAbove q.succAbove = minShiftDiag (m + 1) s t := by
      ext i j; simp [M, A, q, Fin.succAbove_last]
    have hsign_p : (-1 : ℝ) ^ ((p : ℕ) + (q : ℕ)) = -1 := by
      have hexp : (p : ℕ) + (q : ℕ) = 2 * m + 1 := by simp [p, q]; omega
      rw [hexp, pow_add, pow_mul]; norm_num
    have hsign_q : (-1 : ℝ) ^ ((q : ℕ) + (q : ℕ)) = 1 := by
      simp [q, Fin.val_last, ← two_mul, pow_mul]
    rw [hMp, hMq, hsub_p, hsub_q, hsign_p, hsign_q, det_corner_perturbation m s t, hm1, hm,
      eval_mlotkowskiS_add_two]
    ring

/-- Combined determinant and affine decomposition formula for `minShiftDiag n s t` when `1 ≤ n`. -/
theorem det_minShiftDiag_eq_add {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    (minShiftDiag n s t).det = (mlotkowskiS n 1 (s + 1)).eval t ∧
      (mlotkowskiS n 1 (s + 1)).eval t =
        (mlotkowskiS n 1 1).eval t + s * (mlotkowskiS (n - 1) 2 1).eval t :=
  ⟨det_minShiftDiag n s t, eval_mlotkowskiS_one_add_one hn s t⟩

private lemma exists_threshold_crossing {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : (t : EReal) ≤ mlotkowskiThreshold n) :
    ∃ k, 2 ≤ k ∧ k ≤ n ∧ mlotkowskiThreshold (k - 1) < (t : EReal) ∧
      (t : EReal) ≤ mlotkowskiThreshold k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · rw [Nat.zero_add, mlotkowskiThreshold_one] at ht
      exact False.elim ((not_le_of_gt (EReal.bot_lt_coe t)) ht)
    · rcases lt_or_ge (mlotkowskiThreshold m) (t : EReal) with hlt | hle
      · exact ⟨m + 1, by omega, le_rfl, hlt, ht⟩
      · obtain ⟨k, hk2, hkm, hlo, hhi⟩ := ih hm1 hle
        exact ⟨k, hk2, le_trans hkm (Nat.le_succ m), hlo, hhi⟩

private lemma posDef_of_leading_principal_det_pos :
    ∀ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}, M.IsHermitian →
      (∀ (k : ℕ) (_ : 1 ≤ k) (hk : k ≤ m), 0 < (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) →
      M.PosDef
  | 0, M, hM, _ => ⟨hM, fun x hx ↦ False.elim (hx (Subsingleton.elim _ _))⟩
  | m + 1, M, hM, hdet => by
    let hle : m ≤ m + 1 := Nat.le_succ m
    let A : Matrix (Fin m) (Fin m) ℝ := M.submatrix (Fin.castLE hle) (Fin.castLE hle)
    have hA : A.PosDef := posDef_of_leading_principal_det_pos (hM.submatrix _) fun k hk1 hkm ↦ by
      have hsub : A.submatrix (Fin.castLE hkm) (Fin.castLE hkm) =
          M.submatrix (Fin.castLE (hkm.trans hle)) (Fin.castLE (hkm.trans hle)) := by
        ext i j; rfl
      rw [hsub]
      exact hdet k hk1 (hkm.trans hle)
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let N : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := M.submatrix e e
    have hN_herm : N.IsHermitian := hM.submatrix e
    have hA_eq : N.toBlocks₁₁ = A := by ext i j; rfl
    have h21 : N.toBlocks₂₁ = N.toBlocks₁₂ᴴ := by
      ext i j
      simpa [toBlocks₂₁, toBlocks₁₂] using
        (congrFun (congrFun hN_herm (Sum.inr i)) (Sum.inl j)).symm
    have hN_blocks : N = fromBlocks A N.toBlocks₁₂ N.toBlocks₁₂ᴴ N.toBlocks₂₂ := by
      simpa [hA_eq, h21] using (fromBlocks_toBlocks N).symm
    let _ : Invertible A := hA.isUnit.invertible
    have hM_det_pos : 0 < M.det := by
      have hid : M.submatrix (Fin.castLE (le_refl (m + 1))) (Fin.castLE (le_refl (m + 1))) = M := by
        ext i j; rfl
      simpa [hid] using hdet (m + 1) (Nat.succ_pos m) le_rfl
    have hN_det : N.det = M.det := det_submatrix_equiv_self e M
    set S : Matrix (Fin 1) (Fin 1) ℝ := N.toBlocks₂₂ - N.toBlocks₁₂ᴴ * A⁻¹ * N.toBlocks₁₂
    have hdet_prod : N.det = A.det * S.det := by
      rw [hN_blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
    have hS_det_pos : 0 < S.det :=
      pos_of_mul_pos_right (by linarith [hN_det, hM_det_pos] : 0 < A.det * S.det) hA.det_pos.le
    have hS00 : 0 < S 0 0 := by rwa [det_fin_one] at hS_det_pos
    have hS_herm : S.IsHermitian := by ext i j; fin_cases i; fin_cases j; simp
    have hS_psd : S.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun x ↦ ?_
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply, star_trivial]
      have h : x 0 * (S 0 0 * x 0) = S 0 0 * x 0 ^ 2 := by ring
      rw [h]; positivity
    have hN_psd : N.PosSemidef := by
      rw [hN_blocks]
      exact (hA.fromBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₂).mpr hS_psd
    have hN_pd : N.PosDef :=
      hN_psd.posDef_iff_det_ne_zero.mpr (by linarith [hN_det, hM_det_pos])
    have hM_eq : M = N.submatrix e.symm e.symm := by ext i j; simp [N]
    rw [hM_eq]
    exact hN_pd.submatrix e.symm.injective

/-- For `1 ≤ n`, `minShiftDiag n s t` is positive semidefinite if and only if
`mlotkowskiThreshold n < t` and `0 ≤ (mlotkowskiS n 1 (s + 1)).eval t`. -/
theorem posSemidef_minShiftDiag_iff {n : ℕ} (hn : 1 ≤ n) (s t : ℝ) :
    (minShiftDiag n s t).PosSemidef ↔
      mlotkowskiThreshold n < (t : EReal) ∧
        0 ≤ (mlotkowskiS n 1 (s + 1)).eval t := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hdet⟩ ↦ ?_⟩
  · refine ⟨?_, by simpa [det_minShiftDiag] using h.det_nonneg⟩
    by_contra hnot
    have hle : (t : EReal) ≤ mlotkowskiThreshold n := le_of_not_gt hnot
    obtain ⟨k, hk2, hkn, hlo, hhi⟩ := exists_threshold_crossing hn hle
    obtain ⟨ha1, ha2⟩ := eval_mlotkowskiS_two_one_nonpos_of_le_threshold hk2 hlo hhi
    have ht_lt_q : (t : EReal) < ((-1 / 4 : ℝ) : EReal) :=
      lt_of_le_of_lt hhi (mlotkowskiThreshold_lt_neg_quarter (by omega))
    have ht_real : t < -1 / 4 := EReal.coe_lt_coe_iff.mp ht_lt_q
    have ht_ne : t ≠ 0 := by linarith
    have hpow_pos : 0 < t ^ (2 * (k - 1)) := by
      rw [pow_mul]
      exact pow_pos (sq_pos_of_ne_zero ht_ne) (k - 1)
    have hpsd1 : (minShiftDiag (k - 1) s t).PosSemidef :=
      minShiftDiag_posSemidef_mono le_rfl le_rfl (by omega) h
    have hpsd2 : (minShiftDiag k s t).PosSemidef :=
      minShiftDiag_posSemidef_mono le_rfl le_rfl hkn h
    have hl1 : 0 ≤ (mlotkowskiS (k - 1) 1 1).eval t +
        s * (mlotkowskiS (k - 2) 2 1).eval t := by
      have hd := hpsd1.det_nonneg
      rw [det_minShiftDiag, eval_mlotkowskiS_one_add_one (by omega)] at hd
      simpa [show k - 1 - 1 = k - 2 by omega] using hd
    have hl2 : 0 ≤ (mlotkowskiS k 1 1).eval t +
        s * (mlotkowskiS (k - 1) 2 1).eval t := by
      have hd := hpsd2.det_nonneg
      rwa [det_minShiftDiag, eval_mlotkowskiS_one_add_one (by omega)] at hd
    have hcassini :
        (mlotkowskiS (k - 1) 2 1).eval t *
            (mlotkowskiS (k - 1) 1 1).eval t -
          (mlotkowskiS (k - 2) 2 1).eval t *
            (mlotkowskiS k 1 1).eval t = t ^ (2 * (k - 1)) := by
      simpa [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] using
        eval_mlotkowskiS_two_one_mul_sub (n := k - 1) (by omega) 1 1 t
    nlinarith
  · have ha_pos : ∀ k, 1 ≤ k → k ≤ n → 0 < (mlotkowskiS (k - 1) 2 1).eval t := by
      intro k hk1 hkn
      have htk : mlotkowskiThreshold k < (t : EReal) := by
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · exact ht
        · exact (mlotkowskiThreshold_strictMono hk1 hlt).trans ht
      exact eval_mlotkowskiS_two_one_pos_of_threshold_lt hk1 htk
    have hpd_eps : ∀ {ε : ℝ}, 0 < ε → (minShiftDiag n (s + ε) t).PosSemidef := by
      intro ε hε
      have hminor_pos : ∀ d, d < n →
          0 < (mlotkowskiS (n - d) 1 (s + ε + 1)).eval t := by
        intro d hd
        induction d with
        | zero =>
          simp only [Nat.sub_zero]
          have hdecomp := eval_mlotkowskiS_one_add_one hn (s + ε) t
          have hbase := eval_mlotkowskiS_one_add_one hn s t
          have han := ha_pos n hn le_rfl
          nlinarith
        | succ d ih =>
          have hprev : 0 < (mlotkowskiS (n - d) 1 (s + ε + 1)).eval t := ih (by omega)
          set m := n - (d + 1)
          have hm1 : 1 ≤ m := by omega
          have hm_succ : m + 1 = n - d := by omega
          rw [← hm_succ] at hprev
          have ham1 : 0 < (mlotkowskiS (m - 1) 2 1).eval t := ha_pos m hm1 (by omega)
          have ham2 : 0 < (mlotkowskiS m 2 1).eval t :=
            ha_pos (m + 1) (by omega) (by omega)
          have hcassini := eval_mlotkowskiS_two_one_mul_sub hm1 1 (s + ε + 1) t
          have hsq : 0 ≤ t ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) m
          nlinarith
      have hpd := posDef_of_leading_principal_det_pos (isHermitian_minShiftDiag n (s + ε) t)
        fun k hk1 hkn ↦ by
          rw [submatrix_minShiftDiag_castLE hkn, det_minShiftDiag, show k = n - (n - k) by omega]
          exact hminor_pos (n - k) (by omega)
      exact hpd.posSemidef
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_minShiftDiag n s t) fun x ↦ ?_
    have hquad_eps : ∀ {ε : ℝ}, 0 < ε →
        0 ≤ star x ⬝ᵥ (minShiftDiag n s t *ᵥ x) + ε * (∑ i, x i) ^ 2 := by
      intro ε hε
      have hnonneg := (hpd_eps hε).dotProduct_mulVec_nonneg x
      have hmat : minShiftDiag n (s + ε) t =
          minShiftDiag n s t + Matrix.of (fun _ _ : Fin n ↦ ε) := by
        ext i j; simp; ring
      have hconst_quad : star x ⬝ᵥ (Matrix.of (fun _ _ : Fin n ↦ ε) *ᵥ x) = ε * (∑ i, x i) ^ 2 := by
        simp only [dotProduct, mulVec, of_apply, Pi.star_apply, star_trivial, sq,
          ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      rwa [hmat, add_mulVec, dotProduct_add, hconst_quad] at hnonneg
    by_contra hneg
    push Not at hneg
    set q := star x ⬝ᵥ (minShiftDiag n s t *ᵥ x)
    set C := (∑ i, x i) ^ 2
    have hC : 0 ≤ C := sq_nonneg _
    have hC1 : (0 : ℝ) < 2 * (C + 1) := by positivity
    let ε := -q / (2 * (C + 1))
    have hε : 0 < ε := div_pos (neg_pos.mpr hneg) hC1
    have hle := hquad_eps hε
    have hbound : ε * C < ε * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hε
    have heq : ε * (C + 1) = -q / 2 := by
      simp only [ε]
      field_simp [show C + 1 ≠ 0 by positivity]
    linarith

/-! ### Diagonal determinant specialization and real-rootedness -/

/-- Along $s = t$, $\det A_n(t, t) = S_n(1, t + 1; t) = S_n(2, 1; t) = W_n(t)$. -/
theorem det_minShiftDiag_same (n : ℕ) (t : ℝ) :
    (minShiftDiag n t t).det = (mlotkowskiS n 1 (t + 1)).eval t ∧
      (mlotkowskiS n 1 (t + 1)).eval t = (mlotkowskiS n 2 1).eval t ∧
      (mlotkowskiS n 2 1).eval t = (mlotkowskiW n).eval t :=
  ⟨det_minShiftDiag n t t, (eval_mlotkowskiS_two_one_eq_one_add_one n t).symm,
    (eval_mlotkowskiW_eq_eval_mlotkowskiS_two_one n t).symm⟩

/-- For every `n : ℕ` and `s₀ : ℝ`, `mlotkowskiS n 1 (s₀ + 1)` is the characteristic polynomial of
`-minShiftDiag n s₀ 0`. -/
theorem charpoly_neg_minShiftDiag_zero (n : ℕ) (s₀ : ℝ) :
    (-minShiftDiag n s₀ 0).charpoly = mlotkowskiS n 1 (s₀ + 1) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun t _ ↦ ?_)
  rw [Set.mem_ofPred_eq, eval_charpoly]
  have hmat : scalar (Fin n) t - (-minShiftDiag n s₀ 0) = minShiftDiag n s₀ t := by
    ext i j
    by_cases hij : i = j <;> simp [hij]; ring
  rw [hmat, det_minShiftDiag]

/-- For every `n : ℕ` and `s₀ : ℝ`, the polynomial $S_n(1, s_0 + 1; X) \in \mathbb{R}[X]$ splits
into linear factors over `ℝ`. -/
theorem splits_mlotkowskiS_one_add_one (n : ℕ) (s₀ : ℝ) :
    (mlotkowskiS n 1 (s₀ + 1)).Splits := by
  rw [← charpoly_neg_minShiftDiag_zero]
  exact (isHermitian_minShiftDiag n s₀ 0).neg.splits_charpoly

private lemma im_eq_zero_of_splits {p : ℝ[X]} (hp : p.Splits) (hp0 : p ≠ 0) {z : ℂ}
    (hz : Polynomial.aeval z p = 0) : z.im = 0 := by
  induction hp using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exfalso
      apply hp0
      have ha0 : (a : ℂ) = 0 := by simpa using hz
      rw [Complex.ofReal_eq_zero.mp ha0, map_zero]
    · simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap] at hz
      have hza : z = -(a : ℂ) := eq_neg_of_add_eq_zero_left hz
      simp [hza]
  | one => simp at hz
  | mul f g _ _ ihf ihg =>
    rw [map_mul] at hz
    rcases mul_eq_zero.mp hz with hfz | hgz
    · exact ihf (left_ne_zero_of_mul hp0) hfz
    · exact ihg (right_ne_zero_of_mul hp0) hgz

/-- Every complex root of $S_n(1, s_0 + 1; X)$ is real. -/
theorem im_eq_zero_of_aeval_mlotkowskiS_one_add_one_eq_zero (n : ℕ) (s₀ : ℝ) {z : ℂ}
    (hz : Polynomial.aeval z (mlotkowskiS n 1 (s₀ + 1)) = 0) : z.im = 0 := by
  have hp0 : mlotkowskiS n 1 (s₀ + 1) ≠ 0 := by
    intro h0
    have hc := coeff_mlotkowskiS_self n 1 (s₀ + 1)
    rw [h0, Polynomial.coeff_zero] at hc
    linarith
  exact im_eq_zero_of_splits (splits_mlotkowskiS_one_add_one n s₀) hp0 hz

/-! ### Trigonometric positive-semidefinite criteria for special parameters -/

private noncomputable def trigVal (β : ℝ) : ℝ := -1 / (2 + 2 * Real.cos β)

private lemma two_add_two_cos_pos {β : ℝ} (h0 : 0 ≤ β) (hpi : β < Real.pi) :
    0 < 2 + 2 * Real.cos β := by
  have hcos : -1 < Real.cos β := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨h0, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
  linarith

private lemma trigVal_strictAntiOn : StrictAntiOn trigVal (Set.Ioo 0 Real.pi) := by
  intro α hα β hβ hlt
  have hdα := two_add_two_cos_pos hα.1.le hα.2
  have hdβ := two_add_two_cos_pos hβ.1.le hβ.2
  have hcos := Real.strictAntiOn_cos ⟨hα.1.le, hα.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hlt
  rw [trigVal, trigVal, div_lt_div_iff₀ hdβ hdα]
  linarith

private lemma icc_one_eq_insert_icc_two {n : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma posSemidef_minShiftDiag_iff_of_affine_trig {n : ℕ} (hn : 1 ≤ n) (s : ℝ → ℝ)
    {c u v d β₁ : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : v < u) (hd : 0 < d)
    (hub : u * n - v < d) (hβ₁ : (u * (1 : ℕ) - v) * Real.pi / d = β₁)
    (h1 : 2 ≤ n → (u - v) * n < d) (h2 : 2 ≤ n → d < (2 * u - v) * n)
    (hprod : ∀ x, (1 / c) * (mlotkowskiS n 1 (s x + 1)).eval x =
      ∏ k ∈ Finset.Icc 1 n, (x + 1 / (2 + 2 * Real.cos ((u * (k : ℝ) - v) * Real.pi / d))))
    (t : ℝ) :
    (minShiftDiag n (s t) t).PosSemidef ↔ -1 / (2 + 2 * Real.cos β₁) ≤ t := by
  let β : ℕ → ℝ := fun k ↦ (u * (k : ℝ) - v) * Real.pi / d
  have hβ_mem : ∀ k ∈ Finset.Icc 1 n, β k ∈ Set.Ioo 0 Real.pi := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk.2
    have hlow : 0 < u * (k : ℝ) - v := by nlinarith
    have hhigh : u * (k : ℝ) - v < d := by nlinarith
    exact ⟨div_pos (mul_pos hlow Real.pi_pos) hd, (div_lt_iff₀ hd).mpr
      (by rw [mul_comm Real.pi d]; exact mul_lt_mul_of_pos_right hhigh Real.pi_pos)⟩
  have hthresh_lt_r1 : mlotkowskiThreshold n < (trigVal (β 1) : EReal) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [mlotkowskiThreshold_one]; exact EReal.bot_lt_coe _
    · rw [mlotkowskiThreshold_of_two_le hn2, EReal.coe_lt_coe_iff]
      have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn2
      have hn_pos : (0 : ℝ) < n := by linarith
      have hlt1 : β 1 < Real.pi / n := by
        simp only [β, Nat.cast_one, mul_one]
        rw [div_lt_div_iff₀ hd hn_pos]
        have hlin := h1 hn2
        calc (u - v) * Real.pi * n = Real.pi * ((u - v) * n) := by ring
          _ < Real.pi * d := mul_lt_mul_of_pos_left hlin Real.pi_pos
      exact trigVal_strictAntiOn (hβ_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
        ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩ hlt1
  have htail_pos : mlotkowskiThreshold n < (t : EReal) →
      0 < ∏ k ∈ Finset.Icc 2 n, (t - trigVal (β k)) := by
    intro ht_gt
    refine Finset.prod_pos fun k hk ↦ ?_
    have hk_icc := Finset.mem_Icc.mp hk
    have hn2 : 2 ≤ n := le_trans hk_icc.1 hk_icc.2
    rw [mlotkowskiThreshold_of_two_le hn2, EReal.coe_lt_coe_iff] at ht_gt
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn2
    have hn_pos : (0 : ℝ) < n := by linarith
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk_icc.1
    have hgtk : Real.pi / n < β k := by
      simp only [β]
      rw [div_lt_div_iff₀ hn_pos hd]
      have hstep : 2 * u - v ≤ u * (k : ℝ) - v := by nlinarith
      have hlin : d < (u * (k : ℝ) - v) * n :=
        lt_of_lt_of_le (h2 hn2) (mul_le_mul_of_nonneg_right hstep hn_pos.le)
      calc Real.pi * d < Real.pi * ((u * (k : ℝ) - v) * n) :=
            mul_lt_mul_of_pos_left hlin Real.pi_pos
        _ = (u * (k : ℝ) - v) * Real.pi * n := by ring
    have hrk_lt : trigVal (β k) < trigVal (Real.pi / n) :=
      trigVal_strictAntiOn
        ⟨by positivity, (div_lt_iff₀ hn_pos).mpr (by nlinarith [Real.pi_pos])⟩
        (hβ_mem k (Finset.mem_Icc.mpr ⟨by omega, hk_icc.2⟩)) hgtk
    have hgt' : trigVal (Real.pi / n) < t := ht_gt
    linarith
  have heval_eq : (mlotkowskiS n 1 (s t + 1)).eval t =
      c * ∏ k ∈ Finset.Icc 1 n, (t - trigVal (β k)) := by
    have hc_ne : c ≠ 0 := hc.ne'
    calc (mlotkowskiS n 1 (s t + 1)).eval t =
          c * ((1 / c) * (mlotkowskiS n 1 (s t + 1)).eval t) := by field_simp [hc_ne]
      _ = c * ∏ k ∈ Finset.Icc 1 n, (t - trigVal (β k)) := by
        rw [hprod t]; congr 1
        exact Finset.prod_congr rfl fun k _ ↦ by simp [β, trigVal, sub_eq_add_neg, neg_div]
  have hr1 : trigVal (β 1) = -1 / (2 + 2 * Real.cos β₁) := by simp [β, hβ₁, trigVal]
  rw [posSemidef_minShiftDiag_iff hn (s t) t, heval_eq, icc_one_eq_insert_icc_two hn,
    Finset.prod_insert (by simp), ← hr1]
  refine ⟨fun ⟨ht_gt, hnonneg⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hpos := mul_pos hc (htail_pos ht_gt)
    have hsub : 0 ≤ t - trigVal (β 1) := by nlinarith
    linarith
  · have ht_gt : mlotkowskiThreshold n < (t : EReal) :=
      lt_of_lt_of_le hthresh_lt_r1 (EReal.coe_le_coe_iff.mpr hle)
    exact ⟨ht_gt, mul_nonneg hc.le (mul_nonneg (sub_nonneg.mpr hle) (htail_pos ht_gt).le)⟩

/-- For `1 ≤ n`, $A_n(t, t)$ is positive semidefinite if and only if
$t \ge -1 / (2 + 2 \cos(\pi / (n + 1)))$. -/
theorem posSemidef_minShiftDiag_same_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (minShiftDiag n t t).PosSemidef ↔ -1 / (2 + 2 * Real.cos (Real.pi / (n + 1))) ≤ t := by
  refine posSemidef_minShiftDiag_iff_of_affine_trig hn (fun x ↦ x) (c := n + 1)
    (u := 1) (v := 0) (d := n + 1) (β₁ := Real.pi / (n + 1)) (by positivity) one_pos one_pos
    (by positivity) (by linarith) (by push_cast; ring) (fun _ ↦ by linarith)
    (fun hn2 ↦ by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]) (fun x ↦ ?_) t
  rw [← eval_mlotkowskiS_two_one_eq_one_add_one,
    eval_mlotkowskiS_two_one_eq_prod hn x]
  exact Finset.prod_congr rfl fun k _ ↦ by ring_nf

/-- For `1 ≤ n`, $A_n(-1/2, t)$ is positive semidefinite if and only if
$t \ge -1 / (2 + 2 \cos(\pi / (2 n)))$. -/
theorem posSemidef_minShiftDiag_neg_half_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (minShiftDiag n (-1 / 2) t).PosSemidef ↔ -1 / (2 + 2 * Real.cos (Real.pi / (2 * n))) ≤ t := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  refine posSemidef_minShiftDiag_iff_of_affine_trig hn (fun _ ↦ -1 / 2) (c := 1)
    (u := 2) (v := 1) (d := 2 * n) (β₁ := Real.pi / (2 * n)) one_pos two_pos one_lt_two
    (by positivity) (by linarith) (by push_cast; ring) (fun _ ↦ by linarith)
    (fun _ ↦ by linarith) (fun x ↦ ?_) t
  rw [one_div_one, one_mul, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    eval_mlotkowskiS_one_half_eq_prod hn x]

/-- For `1 ≤ n`, $A_n(0, t)$ is positive semidefinite if and only if
$t \ge -1 / (2 + 2 \cos(2 \pi / (2 n + 1)))$. -/
theorem posSemidef_minShiftDiag_zero_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (minShiftDiag n 0 t).PosSemidef ↔ -1 / (2 + 2 * Real.cos (2 * Real.pi / (2 * n + 1))) ≤ t := by
  refine posSemidef_minShiftDiag_iff_of_affine_trig hn (fun _ ↦ 0) (c := 1)
    (u := 2) (v := 0) (d := 2 * n + 1) (β₁ := 2 * Real.pi / (2 * n + 1)) one_pos two_pos two_pos
    (by positivity) (by linarith) (by push_cast; ring) (fun _ ↦ by linarith)
    (fun hn2 ↦ by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]) (fun x ↦ ?_) t
  rw [one_div_one, one_mul, zero_add, eval_mlotkowskiS_one_one_eq_prod hn x]
  exact Finset.prod_congr rfl fun k _ ↦ by ring_nf

/-- For `1 ≤ n`, $A_n(2 t, t)$ is positive semidefinite if and only if
$t \ge -1 / (2 + 2 \cos(\pi / (2 n + 1)))$. -/
theorem posSemidef_minShiftDiag_two_mul_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (minShiftDiag n (2 * t) t).PosSemidef ↔
      -1 / (2 + 2 * Real.cos (Real.pi / (2 * n + 1))) ≤ t := by
  refine posSemidef_minShiftDiag_iff_of_affine_trig hn (fun x ↦ 2 * x) (c := 2 * n + 1)
    (u := 2) (v := 1) (d := 2 * n + 1) (β₁ := Real.pi / (2 * n + 1)) (by positivity) two_pos
    one_lt_two (by positivity) (by linarith) (by push_cast; ring)
    (fun hn2 ↦ by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])
    (fun hn2 ↦ by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]) (fun x ↦ ?_) t
  rw [eval_mlotkowskiS_one_two_mul_add_one,
    eval_mlotkowskiS_three_one_eq_prod hn x]

/-! ### Infinite matrix positive-semidefinite theorem and boundary example -/

private lemma posSemidef_infMinShiftDiag_of_forall_fin {s t : ℝ}
    (h : ∀ n, 1 ≤ n → (minShiftDiag n s t).PosSemidef) : (infMinShiftDiag s t).PosSemidef := by
  refine TauCeti.posSemidef_of_support_posSemidef (fun i j ↦ infMinShiftDiag s t i j)
    (isHermitian_infMinShiftDiag s t) fun x ↦ ?_
  let N : ℕ := x.support.sup id + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  let emb : x.support → Fin N := fun i ↦
    ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
  have hemb_eq : ∀ i j : x.support, (emb i = emb j) ↔ (i.1 = j.1) :=
    fun i j ↦ ⟨congrArg Fin.val, fun h ↦ Fin.ext h⟩
  have hsub :
      (Matrix.of fun i j : x.support ↦ infMinShiftDiag s t i.1 j.1) =
        (minShiftDiag N s t).submatrix emb emb := by
    ext i j
    simp only [of_apply, submatrix_apply, infMinShiftDiag_apply, minShiftDiag_apply, hemb_eq]
    rfl
  rw [hsub]
  exact (h N hN1).submatrix emb

/-- The infinite matrix $A_\infty(s, t)$ is positive semidefinite if and only if
$1 + 4 t \ge 0$ and $1 + 2 s + \sqrt{1 + 4 t} \ge 0$. -/
theorem posSemidef_infMinShiftDiag_iff (s t : ℝ) :
    (infMinShiftDiag s t).PosSemidef ↔
      0 ≤ 1 + 4 * t ∧ 0 ≤ 1 + 2 * s + Real.sqrt (1 + 4 * t) := by
  refine ⟨fun h ↦ ?_, fun ⟨ht4, hs⟩ ↦ ?_⟩
  · have hfin : ∀ n, 1 ≤ n → mlotkowskiThreshold n < (t : EReal) ∧
        0 ≤ (mlotkowskiS n 1 (s + 1)).eval t :=
      fun n hn ↦ (posSemidef_minShiftDiag_iff hn s t).mp
        (minShiftDiag_posSemidef_of_infMinShiftDiag n h)
    have ht_ge : -1 / 4 ≤ t := by
      have htend_angle : Filter.Tendsto (fun n : ℕ ↦ Real.pi / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have htend_cos : Filter.Tendsto (fun n : ℕ ↦ Real.cos (Real.pi / (n : ℝ)))
          Filter.atTop (nhds (Real.cos 0)) :=
        (Real.continuous_cos.tendsto 0).comp htend_angle
      rw [Real.cos_zero] at htend_cos
      have htend_den : Filter.Tendsto (fun n : ℕ ↦ 2 + 2 * Real.cos (Real.pi / (n : ℝ)))
          Filter.atTop (nhds (2 + 2 * 1)) :=
        tendsto_const_nhds.add (htend_cos.const_mul 2)
      rw [show (2 : ℝ) + 2 * 1 = 4 by norm_num] at htend_den
      have htend_val : Filter.Tendsto
          (fun n : ℕ ↦ -1 / (2 + 2 * Real.cos (Real.pi / (n : ℝ))))
          Filter.atTop (nhds (-1 / 4)) :=
        tendsto_const_nhds.div htend_den (by norm_num)
      refine le_of_tendsto htend_val (Filter.eventually_atTop.mpr ⟨2, fun n hn2 ↦ ?_⟩)
      have hlt := (hfin n (by omega)).1
      rw [mlotkowskiThreshold_of_two_le hn2, EReal.coe_lt_coe_iff] at hlt
      exact hlt.le
    have ht4 : 0 ≤ 1 + 4 * t := by linarith
    refine ⟨ht4, ?_⟩
    rcases eq_or_lt_of_le ht4 with hzero | hpos
    · have ht_eq : t = -1 / 4 := by linarith
      subst ht_eq
      rw [show (1 : ℝ) + 4 * (-1 / 4) = 0 by ring, Real.sqrt_zero, add_zero]
      by_contra hs_neg
      push Not at hs_neg
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-(2 * (1 + 2 * s))))
      have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
      have hd := (hfin (N + 1) hN1).2
      rw [eval_mlotkowskiS_one_add_one_neg_quarter] at hd
      have hpos_den : (0 : ℝ) < 4 ^ (N + 1) := by positivity
      have hnum_nonneg : 0 ≤ 4 * ((N + 1 : ℕ) : ℝ) * s + 2 * ((N + 1 : ℕ) : ℝ) + 1 := by
        have := mul_nonneg hd hpos_den.le
        rwa [div_mul_cancel₀ _ hpos_den.ne'] at this
      push_cast at hnum_nonneg
      have hgt : 1 < ((N : ℝ) + 1) * (-(2 * (1 + 2 * s))) := by
        have hpos_c : 0 < -(2 * (1 + 2 * s)) := by linarith
        have hdiv : 1 < (N : ℝ) * (-(2 * (1 + 2 * s))) := (div_lt_iff₀ hpos_c).mp hN
        nlinarith
      linarith
    · have ht_gt : -1 / 4 < t := by linarith
      set r := Real.sqrt (1 + 4 * t)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = 1 + 4 * t := Real.sq_sqrt hpos.le
      set u := 1 + 2 * t + r
      set v := 1 + 2 * t - r
      have hu_pos : 0 < u := by linarith
      have huv : u * v = 4 * t ^ 2 := by
        calc u * v = (1 + 2 * t) ^ 2 - r ^ 2 := by ring
          _ = 4 * t ^ 2 := by rw [hr_sq]; ring
      have hv_nonneg : 0 ≤ v :=
        nonneg_of_mul_nonneg_right (by rw [huv]; positivity : 0 ≤ u * v) hu_pos
      have hvu_lt : v < u := by linarith
      set q := v / u
      have hq_nonneg : 0 ≤ q := div_nonneg hv_nonneg hu_pos.le
      have hq_lt : q < 1 := (div_lt_one hu_pos).mpr hvu_lt
      have hbound : ∀ n, 1 ≤ n → (1 + 2 * s - r) * q ^ n ≤ 1 + 2 * s + r := by
        intro n hn
        have hd := (hfin n hn).2
        rw [eval_mlotkowskiS_one_add_one_eq_sqrt_of_gt n s ht_gt] at hd
        have hfac_pos : (0 : ℝ) < 1 / (2 ^ (n + 1) * r) := by positivity
        have hdiff_nonneg : 0 ≤ (1 + 2 * s + r) * u ^ n - (1 + 2 * s - r) * v ^ n :=
          nonneg_of_mul_nonneg_right hd hfac_pos
        have hun_pos : 0 < u ^ n := pow_pos hu_pos n
        have hq_pow : q ^ n * u ^ n = v ^ n := by
          rw [← mul_pow, div_mul_cancel₀ _ hu_pos.ne']
        have hmul_le : ((1 + 2 * s - r) * q ^ n) * u ^ n ≤ (1 + 2 * s + r) * u ^ n := by
          rw [mul_assoc, hq_pow]; linarith
        exact le_of_mul_le_mul_right hmul_le hun_pos
      have htend0 : Filter.Tendsto (fun n : ℕ ↦ (1 + 2 * s - r) * q ^ n)
          Filter.atTop (nhds ((1 + 2 * s - r) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt).const_mul (1 + 2 * s - r)
      rw [mul_zero] at htend0
      exact le_of_tendsto htend0 (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
  · refine posSemidef_infMinShiftDiag_of_forall_fin fun n hn ↦ ?_
    rw [posSemidef_minShiftDiag_iff hn s t]
    have ht_ge : -1 / 4 ≤ t := by linarith
    have hthresh : mlotkowskiThreshold n < (t : EReal) :=
      lt_of_lt_of_le (mlotkowskiThreshold_lt_neg_quarter hn)
        (EReal.coe_le_coe_iff.mpr ht_ge)
    refine ⟨hthresh, ?_⟩
    rcases eq_or_lt_of_le ht4 with hzero | hpos
    · have ht_eq : t = -1 / 4 := by linarith
      subst ht_eq
      rw [show (1 : ℝ) + 4 * (-1 / 4) = 0 by ring, Real.sqrt_zero, add_zero] at hs
      rw [eval_mlotkowskiS_one_add_one_neg_quarter]
      have hnum : 4 * (n : ℝ) * s + 2 * n + 1 = 2 * n * (1 + 2 * s) + 1 := by ring
      rw [hnum]
      positivity
    · have ht_gt : -1 / 4 < t := by linarith
      set r := Real.sqrt (1 + 4 * t)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = 1 + 4 * t := Real.sq_sqrt hpos.le
      set u := 1 + 2 * t + r
      set v := 1 + 2 * t - r
      have hu_pos : 0 < u := by linarith
      have huv : u * v = 4 * t ^ 2 := by
        calc u * v = (1 + 2 * t) ^ 2 - r ^ 2 := by ring
          _ = 4 * t ^ 2 := by rw [hr_sq]; ring
      have hv_nonneg : 0 ≤ v :=
        nonneg_of_mul_nonneg_right (by rw [huv]; positivity : 0 ≤ u * v) hu_pos
      have hvu_le : v ≤ u := by linarith
      have hpow_le : v ^ n ≤ u ^ n := pow_le_pow_left₀ hv_nonneg hvu_le n
      rw [eval_mlotkowskiS_one_add_one_eq_sqrt_of_gt n s ht_gt]
      have hid :
          (1 + 2 * s + r) * u ^ n - (1 + 2 * s - r) * v ^ n =
            (1 + 2 * s + r) * (u ^ n - v ^ n) + 2 * r * v ^ n := by ring
      rw [hid]
      have hsub_nonneg : 0 ≤ u ^ n - v ^ n := sub_nonneg.mpr hpow_le
      positivity

/-- Positive-semidefinite characterization for the one-indexed infinite matrix
`pnatMinShiftDiag s t`. -/
theorem posSemidef_pnatMinShiftDiag_iff (s t : ℝ) :
    (pnatMinShiftDiag s t).PosSemidef ↔
      0 ≤ 1 + 4 * t ∧ 0 ≤ 1 + 2 * s + Real.sqrt (1 + 4 * t) := by
  rw [posSemidef_pnatMinShiftDiag_iff_infMinShiftDiag, posSemidef_infMinShiftDiag_iff]

/-- Explicit entry formula for the boundary example $4 A_\infty(-1/2, -1/4)$: diagonal entries
$4 i + 1$ (`1, 5, 9, 13, ...`) and off-diagonal entries $4 \min\{i, j\} + 2$ (`2, 6, 10, ...`). -/
theorem four_smul_infMinShiftDiag_neg_half_neg_quarter_apply (i j : ℕ) :
    ((4 : ℝ) • infMinShiftDiag (-1 / 2) (-1 / 4)) i j =
      4 * (min i j : ℝ) + 2 + if i = j then -1 else 0 := by
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- The boundary infinite matrix $4 A_\infty(-1/2, -1/4)$ is positive semidefinite. -/
theorem posSemidef_four_smul_infMinShiftDiag_neg_half_neg_quarter :
    ((4 : ℝ) • infMinShiftDiag (-1 / 2) (-1 / 4)).PosSemidef := by
  refine ((posSemidef_infMinShiftDiag_iff (-1 / 2) (-1 / 4)).mpr ?_).smul (by norm_num)
  norm_num

end Papers.arxiv_2201_01351
