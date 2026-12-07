module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   infinite frieze patterns with coefficients", arXiv:2207.04120 (v3),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Papers.arxiv_2207_04120.FriezeDeterminant
public import Papers.arxiv_2207_04120.InfiniteFriezeBasic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `k`-th `0`-Frieze, Superdiagonal Compatibility, and Examples

This module constructs the `k`-th `0`-frieze `InfiniteFrieze.kthZeroFrieze` over a
characteristic-zero integral domain, proves diagonal and first-superdiagonal compatibility for
`triangulatedForm` and `subdiagX` on `M^+(k, n)` and `M^-(k, n)` with `kthZeroFrieze`, and
formalizes the infinite frieze and `0`-frieze examples in Subsection `\label{0-friezes}` of
`arXiv:2207.04120v3` (`figureOneInfiniteFrieze`, `periodicRationalInfiniteFrieze` with its
`kthZeroFrieze` evaluations, and `nonPeriodicMinorInfiniteFrieze`), proved under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2207_04120

/-! ### The `k`-th `0`-Frieze `\mathcal{T}_k(\mathcal{F})` -/

private theorem two_ne_zero_fractionRing (R : Type*) [CommRing R] [CharZero R] :
    (2 : FractionRing R) ≠ 0 := by
  intro h2
  have halg : algebraMap R (FractionRing R) 2 = algebraMap R (FractionRing R) 0 := by
    rw [map_ofNat, map_zero]; exact h2
  exact two_ne_zero (IsFractionRing.injective R (FractionRing R) halg)

namespace InfiniteFrieze

section Determinant

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Determinant formula for the positive cone frieze matrix `F.coneMatrixPos k n` (`0 < n`):
`det M^+(k, n) = -(-2)^(n - 2) * f_{k, k + n - 1} * ∏ i < n - 1, x_{k + i}`. -/
theorem det_coneMatrixPos (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} (hn : 0 < n) :
    (F.coneMatrixPos k n).det =
      -((-2 : FractionRing R) ^ ((n : ℤ) - 2)) * F.entry k (k + (n : ℤ) - 1) *
        ∏ i : Fin (n - 1), F.coeffX (k + (i : ℕ)) := by
  rw [(F.isFriezeMatrix_coneMatrixPos k n).det_eq hn,
    F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
    F.entry_congr (show k + ((0 : ℕ) : ℤ) = k by omega)
      (show k + ((n - 1 : ℕ) : ℤ) = k + (n : ℤ) - 1 by omega)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [subdiagX_apply, F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.le_succ _)),
    F.coeffX_apply]
  exact F.entry_congr (by push_cast; ring) (by push_cast; ring)

/-- Determinant formula for the negative cone frieze matrix `F.coneMatrixNeg k n` (`0 < n`):
`det M^-(k, n) = -(-2)^(n - 2) * f_{k - n + 2, k + 1} * ∏ i < n - 1, x_{k - i}`. -/
theorem det_coneMatrixNeg (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} (hn : 0 < n) :
    (F.coneMatrixNeg k n).det =
      -((-2 : FractionRing R) ^ ((n : ℤ) - 2)) * F.entry (k - (n : ℤ) + 2) (k + 1) *
        ∏ i : Fin (n - 1), F.coeffX (k - (i : ℕ)) := by
  rw [(F.isFriezeMatrix_coneMatrixNeg k n).det_eq hn,
    F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
    F.entry_congr (show k - ((n - 1 : ℕ) : ℤ) + 1 = k - (n : ℤ) + 2 by omega)
      (show k - ((0 : ℕ) : ℤ) + 1 = k + 1 by omega)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [subdiagX_apply, F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.le_succ _)),
    F.coeffX_apply]
  exact F.entry_congr (by push_cast; ring) (by push_cast; ring)

end Determinant

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private noncomputable def kthInitU (F : InfiniteFrieze R) (k i : ℤ) : FractionRing R :=
  if i ≤ 2 then -2 * F.coeffX (k + i - 3) else -2 * F.coeffX (k + i - 2)

private noncomputable def kthInitV (F : InfiniteFrieze R) (k i : ℤ) : FractionRing R :=
  if _h1 : i ≤ 1 then
    (-2 * F.entry (k + i - 2) (k + 1) (by omega) * F.coeffX (k + i - 2)) /
      F.entry (k + i - 1) (k + 1) (by omega)
  else if i = 2 then F.coeffX k
  else
    (-2 * F.entry k (k + i - 1) (by omega) * F.coeffX (k + i - 2)) /
      F.entry k (k + i - 2) (by omega)

private theorem kthInitU_ne_zero (F : InfiniteFrieze R) (k i : ℤ) : F.kthInitU k i ≠ 0 := by
  have h2 := neg_ne_zero.mpr (two_ne_zero_fractionRing R)
  unfold kthInitU; split_ifs <;> exact mul_ne_zero h2 (F.coeffX_ne_zero _)

private theorem kthInitV_ne_zero (F : InfiniteFrieze R) (k i : ℤ) : F.kthInitV k i ≠ 0 := by
  have h2 := neg_ne_zero.mpr (two_ne_zero_fractionRing R)
  unfold kthInitV
  split_ifs with h1 h2'
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 (F.ne_zero_of_lt (by omega)))
      (F.coeffX_ne_zero _)) (F.ne_zero_of_lt (by omega))
  · exact F.coeffX_ne_zero k
  · exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 (F.ne_zero_of_lt (by omega)))
      (F.coeffX_ne_zero _)) (F.ne_zero_of_lt (by omega))

/-- The `k`-th `0`-frieze `\mathcal{T}_k(\mathcal{F})` associated to an infinite frieze `F` over a
characteristic-zero integral domain `R`, gluing the triangulated cone data along the `k`-th
south-east and `(k + 1)`-th south-west diagonals. -/
noncomputable def kthZeroFrieze (F : InfiniteFrieze R) (k : ℤ) : ZeroFrieze R :=
  ZeroFrieze.ofInit (F.kthInitU k) (F.kthInitV k) (F.kthInitU_ne_zero k) (F.kthInitV_ne_zero k)

/-- Evaluation of `(F.kthZeroFrieze k).entry i (i - 1)` for `i ≤ 2`. -/
@[simp, grind =]
theorem kthZeroFrieze_entry_sub_one_of_le (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : i ≤ 2)
    (h : i - 1 ≤ i - 1 := by omega) :
    (F.kthZeroFrieze k).entry i (i - 1) h = -2 * F.coeffX (k + i - 3) := by
  unfold kthZeroFrieze; rw [ZeroFrieze.ofInit_entry_sub_one]; unfold kthInitU; simp [hi]

/-- Evaluation of `(F.kthZeroFrieze k).entry i (i - 1)` for `3 ≤ i`. -/
@[simp, grind =]
theorem kthZeroFrieze_entry_sub_one_of_ge (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : 3 ≤ i)
    (h : i - 1 ≤ i - 1 := by omega) :
    (F.kthZeroFrieze k).entry i (i - 1) h = -2 * F.coeffX (k + i - 2) := by
  have hnot : ¬ i ≤ 2 := by omega
  unfold kthZeroFrieze; rw [ZeroFrieze.ofInit_entry_sub_one]; unfold kthInitU; simp [hnot]

/-- Evaluation of `(F.kthZeroFrieze k).rowU i` for `i ≤ 2`. -/
@[grind =]
theorem kthZeroFrieze_rowU_of_le (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : i ≤ 2) :
    (F.kthZeroFrieze k).rowU i = -2 * F.coeffX (k + i - 3) := by
  rw [ZeroFrieze.rowU_apply, F.kthZeroFrieze_entry_sub_one_of_le k hi]

/-- Evaluation of `(F.kthZeroFrieze k).rowU i` for `3 ≤ i`. -/
@[grind =]
theorem kthZeroFrieze_rowU_of_ge (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : 3 ≤ i) :
    (F.kthZeroFrieze k).rowU i = -2 * F.coeffX (k + i - 2) := by
  rw [ZeroFrieze.rowU_apply, F.kthZeroFrieze_entry_sub_one_of_ge k hi]

/-- Evaluation of `(F.kthZeroFrieze k).entry i i` for `i ≤ 1`. -/
@[simp, grind =]
theorem kthZeroFrieze_entry_self_of_le_one (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : i ≤ 1)
    (h : i - 1 ≤ i := by omega) :
    (F.kthZeroFrieze k).entry i i h =
      (-2 * F.entry (k + i - 2) (k + 1) * F.coeffX (k + i - 2)) /
        F.entry (k + i - 1) (k + 1) := by
  unfold kthZeroFrieze; rw [ZeroFrieze.ofInit_entry_self]; unfold kthInitV; simp [hi]

/-- Evaluation of `(F.kthZeroFrieze k).entry 2 2`. -/
@[simp, grind =]
theorem kthZeroFrieze_entry_two_two (F : InfiniteFrieze R) (k : ℤ)
    (h : (2 : ℤ) - 1 ≤ 2 := by omega) :
    (F.kthZeroFrieze k).entry 2 2 h = F.coeffX k := by
  unfold kthZeroFrieze; rw [ZeroFrieze.ofInit_entry_self]; unfold kthInitV; simp

/-- Evaluation of `(F.kthZeroFrieze k).entry i i` for `3 ≤ i`. -/
@[simp, grind =]
theorem kthZeroFrieze_entry_self_of_three_le (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : 3 ≤ i)
    (h : i - 1 ≤ i := by omega) :
    (F.kthZeroFrieze k).entry i i h =
      (-2 * F.entry k (k + i - 1) * F.coeffX (k + i - 2)) / F.entry k (k + i - 2) := by
  have h1 : ¬ i ≤ 1 := by omega
  have h2 : i ≠ 2 := by omega
  unfold kthZeroFrieze; rw [ZeroFrieze.ofInit_entry_self]; unfold kthInitV; simp [h1, h2]

/-- Evaluation of `(F.kthZeroFrieze k).rowV i` for `i ≤ 1`. -/
@[grind =]
theorem kthZeroFrieze_rowV_of_le_one (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : i ≤ 1) :
    (F.kthZeroFrieze k).rowV i =
      (-2 * F.entry (k + i - 2) (k + 1) * F.coeffX (k + i - 2)) /
        F.entry (k + i - 1) (k + 1) := by
  rw [ZeroFrieze.rowV_apply, F.kthZeroFrieze_entry_self_of_le_one k hi]

/-- Evaluation of `(F.kthZeroFrieze k).rowV 2`. -/
@[grind =]
theorem kthZeroFrieze_rowV_two (F : InfiniteFrieze R) (k : ℤ) :
    (F.kthZeroFrieze k).rowV 2 = F.coeffX k := by
  rw [ZeroFrieze.rowV_apply, F.kthZeroFrieze_entry_two_two k]

/-- Evaluation of `(F.kthZeroFrieze k).rowV i` for `3 ≤ i`. -/
@[grind =]
theorem kthZeroFrieze_rowV_of_three_le (F : InfiniteFrieze R) (k : ℤ) {i : ℤ} (hi : 3 ≤ i) :
    (F.kthZeroFrieze k).rowV i =
      (-2 * F.entry k (k + i - 1) * F.coeffX (k + i - 2)) / F.entry k (k + i - 2) := by
  rw [ZeroFrieze.rowV_apply, F.kthZeroFrieze_entry_self_of_three_le k hi]

/-- Recursive zero-diamond relation satisfied by `F.kthZeroFrieze k` for all `i ≤ j`. -/
theorem kthZeroFrieze_zero_diamond (F : InfiniteFrieze R) (k : ℤ) {i j : ℤ} (hij : i ≤ j) :
    (F.kthZeroFrieze k).entry i j * (F.kthZeroFrieze k).entry (i + 1) (j + 1) -
      (F.kthZeroFrieze k).entry (i + 1) j * (F.kthZeroFrieze k).entry i (j + 1) = 0 :=
  (F.kthZeroFrieze k).zero_diamond hij

/-! ### Superdiagonal and Diagonal Cone-Triangulation Compatibility -/

private theorem triangulatedForm_step_right {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {i j j' : Fin n}
    (hi : 1 ≤ (i : ℕ)) (hij : i ≤ j) (hj' : (j' : ℕ) = (j : ℕ) + 1)
    (h0j : M ⟨0, by omega⟩ j ≠ 0) :
    triangulatedForm M hn i j' =
      triangulatedForm M hn i j * (M ⟨0, by omega⟩ j' / M ⟨0, by omega⟩ j) := by
  rcases eq_or_lt_of_le hi with hi1 | hi2
  · rw [triangulatedForm_one M hn hi1.symm, triangulatedForm_one M hn hi1.symm]
    field_simp [h0j]
  · rw [triangulatedForm_of_le M hn hi2 (Fin.le_def.mpr (by omega)),
      triangulatedForm_of_le M hn hi2 hij]
    field_simp [h0j]

private theorem zeroFrieze_entry_pred_left (T : ZeroFrieze R) {a b : ℤ} (hab : a + 1 ≤ b) :
    T.entry a b = T.entry (a + 1) b * (T.rowV a / T.rowU (a + 1)) := by
  rw [T.entry_eq_prod (by omega), T.entry_eq_prod hab]
  have hIcc : Finset.Icc (a + 1) b = insert (a + 1) (Finset.Icc (a + 1 + 1) b) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]; ring

private theorem kthZeroFrieze_rowV_div_rowU_pos (F : InfiniteFrieze R) (k : ℤ) {m : ℕ}
    (hm : 1 ≤ m) :
    (F.kthZeroFrieze k).rowV ((m : ℤ) + 2) / (F.kthZeroFrieze k).rowU ((m : ℤ) + 2) =
      F.entry k (k + m + 1) (by omega) / F.entry k (k + m) (by omega) := by
  have h2 := two_ne_zero_fractionRing R
  have hx := F.coeffX_ne_zero (k + m)
  have he : F.entry k (k + m) (by omega) ≠ 0 := F.ne_zero_of_lt (by omega)
  rw [F.kthZeroFrieze_rowV_of_three_le k (by omega), F.kthZeroFrieze_rowU_of_ge k (by omega),
    show F.entry k (k + ((m : ℤ) + 2) - 1) = F.entry k (k + m + 1) from by congr 1; omega,
    show F.entry k (k + ((m : ℤ) + 2) - 2) = F.entry k (k + m) from by congr 1; omega,
    show F.coeffX (k + ((m : ℤ) + 2) - 2) = F.coeffX (k + m) from by congr 1; omega]
  field_simp [h2, hx, he]

private theorem kthZeroFrieze_rowV_div_rowU_neg (F : InfiniteFrieze R) (k : ℤ) {m : ℕ}
    (hm : 1 ≤ m) :
    (F.kthZeroFrieze k).rowV (2 - (m : ℤ)) / (F.kthZeroFrieze k).rowU (3 - (m : ℤ)) =
      F.entry (k - m) (k + 1) (by omega) / F.entry (k - m + 1) (k + 1) (by omega) := by
  have h2 := two_ne_zero_fractionRing R
  have hx := F.coeffX_ne_zero (k - m)
  have he : F.entry (k - m + 1) (k + 1) (by omega) ≠ 0 := F.ne_zero_of_lt (by omega)
  rw [F.kthZeroFrieze_rowV_of_le_one k (by omega), F.kthZeroFrieze_rowU_of_le k (by omega),
    show F.entry (k + (2 - (m : ℤ)) - 2) (k + 1) = F.entry (k - m) (k + 1) from by
      congr 1; omega,
    show F.entry (k + (2 - (m : ℤ)) - 1) (k + 1) = F.entry (k - m + 1) (k + 1) from by
      congr 1; omega,
    show F.coeffX (k + (2 - (m : ℤ)) - 2) = F.coeffX (k - m) from by congr 1; omega,
    show F.coeffX (k + (3 - (m : ℤ)) - 3) = F.coeffX (k - m) from by congr 1; omega]
  field_simp [h2, hx, he]

/-- Upper-triangular entries (`1 ≤ i ≤ j`) of `triangulatedForm (F.coneMatrixPos k n) hn`
match `(F.kthZeroFrieze k).entry (i + 1) (j + 1)`. -/
theorem triangulatedForm_coneMatrixPos_eq_kthZeroFrieze (F : InfiniteFrieze R) (k : ℤ) {n : ℕ}
    (hn : 2 ≤ n) {i j : Fin n} (hi : 1 ≤ (i : ℕ)) (hij : i ≤ j) :
    triangulatedForm (F.coneMatrixPos k n) hn i j =
      (F.kthZeroFrieze k).entry ((i : ℕ) + 1) ((j : ℕ) + 1)
        (by have : (i : ℕ) ≤ (j : ℕ) := hij; omega) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ (j : ℕ) from hij)
  induction d generalizing j with
  | zero =>
      obtain rfl : i = j := Fin.ext (by omega)
      rcases eq_or_lt_of_le hi with hi1 | hi2
      · rw [triangulatedForm_one (F.coneMatrixPos k n) hn hi1.symm,
          F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _))]; simp [hi1.symm]
      · rw [triangulatedForm_of_le (F.coneMatrixPos k n) hn (by omega) (le_refl i),
          F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
          F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
          F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.sub_le _ _)),
          F.kthZeroFrieze_entry_self_of_three_le k (by omega), coeffX_apply,
          show F.entry (k + (0 : ℕ)) (k + (i : ℕ)) =
            F.entry k (k + (((i : ℕ) : ℤ) + 1) - 1) from by congr 1 <;> omega,
          show F.entry (k + (0 : ℕ)) (k + ((i : ℕ) - 1 : ℕ)) =
            F.entry k (k + (((i : ℕ) : ℤ) + 1) - 2) from by congr 1 <;> omega,
          show F.entry (k + ((i : ℕ) - 1 : ℕ)) (k + (i : ℕ)) =
            F.entry (k + (((i : ℕ) : ℤ) + 1) - 2)
              (k + (((i : ℕ) : ℤ) + 1) - 2 + 1) from by congr 1 <;> omega]
        ring
  | succ d ih =>
      let m : ℕ := (i : ℕ) + d
      let jm : Fin n := ⟨m, by omega⟩
      have hjm : (jm : ℕ) = m := rfl
      have hijm : i ≤ jm := Fin.mk_le_mk.mpr (by omega)
      have h0jm : F.coneMatrixPos k n ⟨0, by omega⟩ jm ≠ 0 :=
        (F.isFriezeMatrix_coneMatrixPos k n).ne_zero_of_ne (by simp [Fin.ext_iff, hjm]; omega)
      have hm_ge : 1 ≤ m := by dsimp [m]; omega
      rw [triangulatedForm_step_right (F.coneMatrixPos k n) hn hi hijm (by omega) h0jm,
        ih hijm rfl, F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
        F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _))]
      have hj_eq : ((j : ℕ) : ℤ) + 1 = ((m : ℤ) + 1) + 1 := by omega
      have hjm_eq : ((jm : ℕ) : ℤ) + 1 = (m : ℤ) + 1 := by rw [hjm]
      rw [(F.kthZeroFrieze k).entry_congr rfl hjm_eq,
        (F.kthZeroFrieze k).entry_congr (j₂ := ((m : ℤ) + 1) + 1) rfl hj_eq,
        (F.kthZeroFrieze k).entry_succ (i := ((i : ℕ) : ℤ) + 1) (j := (m : ℤ) + 1)
          (by dsimp [m]; omega),
        show ((m : ℤ) + 1) + 1 = (m : ℤ) + 2 by omega,
        F.kthZeroFrieze_rowV_div_rowU_pos k hm_ge,
        F.entry_congr (show k + (0 : ℕ) = k by omega)
          (show k + (j : ℕ) = k + m + 1 by omega),
        F.entry_congr (show k + (0 : ℕ) = k by omega)
          (show k + (jm : ℕ) = k + m by rw [hjm])]

/-- Upper-triangular entries (`1 ≤ i ≤ j`) of `triangulatedForm (F.coneMatrixNeg k n) hn`
match `(F.kthZeroFrieze k).entry (3 - j) (3 - i)`. -/
theorem triangulatedForm_coneMatrixNeg_eq_kthZeroFrieze (F : InfiniteFrieze R) (k : ℤ) {n : ℕ}
    (hn : 2 ≤ n) {i j : Fin n} (hi : 1 ≤ (i : ℕ)) (hij : i ≤ j) :
    triangulatedForm (F.coneMatrixNeg k n) hn i j =
      (F.kthZeroFrieze k).entry (3 - (j : ℕ)) (3 - (i : ℕ))
        (by have : (i : ℕ) ≤ (j : ℕ) := hij; omega) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (i : ℕ) ≤ (j : ℕ) from hij)
  induction d generalizing j with
  | zero =>
      obtain rfl : i = j := Fin.ext (by omega)
      rcases eq_or_lt_of_le hi with hi1 | hi2
      · rw [triangulatedForm_one (F.coneMatrixNeg k n) hn hi1.symm,
          F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _))]; simp [hi1.symm]
      · rw [triangulatedForm_of_le (F.coneMatrixNeg k n) hn (by omega) (le_refl i),
          F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
          F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
          F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.sub_le _ _)),
          F.kthZeroFrieze_entry_self_of_le_one k (by omega), coeffX_apply,
          show F.entry (k - (i : ℕ) + 1) (k - (0 : ℕ) + 1) =
            F.entry (k + (3 - (i : ℕ)) - 2) (k + 1) from by congr 1 <;> omega,
          show F.entry (k - ((i : ℕ) - 1 : ℕ) + 1) (k - (0 : ℕ) + 1) =
            F.entry (k + (3 - (i : ℕ)) - 1) (k + 1) from by congr 1 <;> omega,
          show F.entry (k - (i : ℕ) + 1) (k - ((i : ℕ) - 1 : ℕ) + 1) =
            F.entry (k + (3 - (i : ℕ)) - 2)
              (k + (3 - (i : ℕ)) - 2 + 1) from by congr 1 <;> omega]
        ring
  | succ d ih =>
      let m : ℕ := (i : ℕ) + d
      let jm : Fin n := ⟨m, by omega⟩
      have hjm : (jm : ℕ) = m := rfl
      have hijm : i ≤ jm := Fin.mk_le_mk.mpr (by omega)
      have h0jm : F.coneMatrixNeg k n ⟨0, by omega⟩ jm ≠ 0 :=
        (F.isFriezeMatrix_coneMatrixNeg k n).ne_zero_of_ne (by simp [Fin.ext_iff, hjm]; omega)
      have hm_ge : 1 ≤ m := by dsimp [m]; omega
      rw [triangulatedForm_step_right (F.coneMatrixNeg k n) hn hi hijm (by omega) h0jm,
        ih hijm rfl, F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
        F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _))]
      have hj_eq : (3 - ((j : ℕ) : ℤ)) = 2 - (m : ℤ) := by omega
      have hjm_eq : (3 - ((jm : ℕ) : ℤ)) = 3 - (m : ℤ) := by rw [hjm]
      have hm_eq : (2 - (m : ℤ)) + 1 = 3 - (m : ℤ) := by ring
      rw [(F.kthZeroFrieze k).entry_congr hjm_eq rfl,
        (F.kthZeroFrieze k).entry_congr (j₂ := 3 - (i : ℕ)) hj_eq rfl,
        zeroFrieze_entry_pred_left (F.kthZeroFrieze k) (a := 2 - (m : ℤ)) (b := 3 - (i : ℕ))
          (by dsimp [m]; omega),
        (F.kthZeroFrieze k).entry_congr (j₂ := 3 - (i : ℕ)) hm_eq rfl,
        show (2 - (m : ℤ)) + 1 = 3 - (m : ℤ) by omega,
        F.kthZeroFrieze_rowV_div_rowU_neg k hm_ge,
        F.entry_congr (show k - (j : ℕ) + 1 = k - m by omega)
          (show k - (0 : ℕ) + 1 = k + 1 by omega),
        F.entry_congr (show k - (jm : ℕ) + 1 = k - m + 1 by rw [hjm])
          (show k - (0 : ℕ) + 1 = k + 1 by omega)]

/-- Superdiagonal entries of `F.coneMatrixPos k n` (`1 ≤ i`) match `rowU` of `F.kthZeroFrieze k`
after scaling by `-2`. -/
theorem neg_two_mul_subdiagX_coneMatrixPos (F : InfiniteFrieze R) (k : ℤ) {n : ℕ}
    {i : Fin (n - 1)} (hi : 1 ≤ (i : ℕ)) :
    -2 * subdiagX (F.coneMatrixPos k n) i = (F.kthZeroFrieze k).rowU ((i : ℕ) + 2) := by
  rw [subdiagX_apply, F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.le_succ _)),
    F.kthZeroFrieze_rowU_of_ge k (by omega), coeffX_apply]
  simp only [show k + (((i : ℕ) : ℤ) + 2) - 2 = k + (i : ℕ) by omega,
    show k + ((i.1 + 1 : ℕ) : ℤ) = k + (i : ℕ) + 1 by omega]

/-- The leading superdiagonal entry (`i = 0`) of `F.coneMatrixPos k n` matches `rowV 2` of
`F.kthZeroFrieze k`. -/
theorem subdiagX_coneMatrixPos_zero (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    subdiagX (F.coneMatrixPos k n) ⟨0, by omega⟩ = (F.kthZeroFrieze k).rowV 2 := by
  rw [subdiagX_apply, F.coneMatrixPos_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
    F.kthZeroFrieze_rowV_two k, coeffX_apply]
  simp only [show k + (0 : ℕ) = k by omega, show k + (1 : ℕ) = k + 1 by omega]

/-- Superdiagonal entries of `F.coneMatrixNeg k n` (`1 ≤ i`) match `rowU` of `F.kthZeroFrieze k`
after scaling by `-2`. -/
theorem neg_two_mul_subdiagX_coneMatrixNeg (F : InfiniteFrieze R) (k : ℤ) {n : ℕ}
    {i : Fin (n - 1)} (hi : 1 ≤ (i : ℕ)) :
    -2 * subdiagX (F.coneMatrixNeg k n) i = (F.kthZeroFrieze k).rowU (3 - (i : ℕ)) := by
  rw [subdiagX_apply, F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.le_succ _)),
    F.kthZeroFrieze_rowU_of_le k (by omega), coeffX_apply]
  simp only [show k + (3 - ((i : ℕ) : ℤ)) - 3 = k - (i : ℕ) by omega,
    show k - ((i.1 + 1 : ℕ) : ℤ) + 1 = k - (i : ℕ) by omega]

/-- The leading superdiagonal entry (`i = 0`) of `F.coneMatrixNeg k n` matches `rowV 2` of
`F.kthZeroFrieze k`. -/
theorem subdiagX_coneMatrixNeg_zero (F : InfiniteFrieze R) (k : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    subdiagX (F.coneMatrixNeg k n) ⟨0, by omega⟩ = (F.kthZeroFrieze k).rowV 2 := by
  rw [subdiagX_apply, F.coneMatrixNeg_apply_of_le k (Fin.le_def.mpr (Nat.zero_le _)),
    F.kthZeroFrieze_rowV_two k, coeffX_apply]
  simp only [show k - (1 : ℕ) + 1 = k by omega, show k - (0 : ℕ) + 1 = k + 1 by omega]

end InfiniteFrieze

/-! ### Example 2.13 and Figure 1 (`figureOneInfiniteFrieze`) -/

section FigureOne

local instance instNonsquareFiveZF : Zsqrtd.Nonsquare 5 :=
  ⟨fun n hn ↦ by
    have : n < 3 := by nlinarith
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num at hn⟩

local instance instIsDomainZsqrtdFiveZF : IsDomain (ℤ√5) :=
  inferInstanceAs (IsDomain (ℤ√((5 : ℕ) : ℤ)))

/-- Planar vector parametrization in `(FractionRing (ℤ√5))²` generating the infinite frieze
pattern of Figure `\label{Fig:Undfrieze}` via `2 × 2` determinants
`f_{i,j} = (figOneVec i).1 * (figOneVec j).2 - (figOneVec i).2 * (figOneVec j).1`. -/
noncomputable def figOneVec (i : ℤ) : FractionRing (ℤ√5) × FractionRing (ℤ√5) :=
  let s5 : FractionRing (ℤ√5) := algebraMap (ℤ√5) (FractionRing (ℤ√5)) Zsqrtd.sqrtd
  if i ≤ -2 then (1, (i : FractionRing (ℤ√5)) - 10)
  else if i = -1 then (-3, 2)
  else if i = 0 then (-1, 0)
  else if i = 1 then (0, -1)
  else if i = 2 then (-2, -2)
  else if i = 3 then (1, -2)
  else if i = 4 then ((1 : FractionRing (ℤ√5)) / 2, 1)
  else if i = 5 then (-1 / 2 + s5 / 4, 1 + s5 / 2)
  else (1, (i : FractionRing (ℤ√5)) + 10)

private def figOneVecScaled (i : ℤ) : ℤ√5 × ℤ√5 :=
  if i ≤ -2 then (⟨4, 0⟩, ⟨4 * i - 40, 0⟩)
  else if i = -1 then (⟨-12, 0⟩, ⟨8, 0⟩)
  else if i = 0 then (⟨-4, 0⟩, 0)
  else if i = 1 then (0, ⟨-4, 0⟩)
  else if i = 2 then (⟨-8, 0⟩, ⟨-8, 0⟩)
  else if i = 3 then (⟨4, 0⟩, ⟨-8, 0⟩)
  else if i = 4 then (⟨2, 0⟩, ⟨4, 0⟩)
  else if i = 5 then (⟨-2, 1⟩, ⟨4, 2⟩)
  else (⟨4, 0⟩, ⟨4 * i + 40, 0⟩)

private theorem figOneVecScaled_of_six_le {i : ℤ} (hi : 6 ≤ i) :
    figOneVecScaled i = (⟨4, 0⟩, ⟨4 * i + 40, 0⟩) := by
  simp [figOneVecScaled, show ¬ i ≤ -2 by omega, show i ≠ -1 by omega, show i ≠ 0 by omega,
    show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega,
    show i ≠ 5 by omega]

private theorem four_ne_zero_fracZsqrtdFive : (4 : FractionRing (ℤ√5)) ≠ 0 := by
  intro h
  have h0 : algebraMap (ℤ√5) (FractionRing (ℤ√5)) ((4 : ℤ) : ℤ√5) =
      algebraMap (ℤ√5) (FractionRing (ℤ√5)) 0 := by rw [map_intCast, map_zero]; exact_mod_cast h
  have hre := congrArg Zsqrtd.re (IsFractionRing.injective (ℤ√5) (FractionRing (ℤ√5)) h0)
  norm_num at hre

private theorem algebraMap_zsqrtd_pair (a b : ℤ) :
    algebraMap (ℤ√5) (FractionRing (ℤ√5)) ⟨a, b⟩ =
      (a : FractionRing (ℤ√5)) +
        algebraMap (ℤ√5) (FractionRing (ℤ√5)) Zsqrtd.sqrtd * (b : FractionRing (ℤ√5)) := by
  rw [show (⟨a, b⟩ : ℤ√5) = (a : ℤ√5) + Zsqrtd.sqrtd * (b : ℤ√5) by apply Zsqrtd.ext <;> simp,
    map_add, map_mul, map_intCast, map_intCast]

private theorem figOneVec_eq_scaled (i : ℤ) :
    (figOneVec i).1 = algebraMap (ℤ√5) (FractionRing (ℤ√5)) (figOneVecScaled i).1 / 4 ∧
      (figOneVec i).2 = algebraMap (ℤ√5) (FractionRing (ℤ√5)) (figOneVecScaled i).2 / 4 := by
  have h4 := four_ne_zero_fracZsqrtdFive
  have h2 : (2 : FractionRing (ℤ√5)) ≠ 0 := fun h ↦ h4 (by linear_combination 2 * h)
  have hzero : (0 : ℤ√5) = ⟨0, 0⟩ := rfl
  dsimp [figOneVec, figOneVecScaled]
  split_ifs <;> constructor <;>
    first
    | (rw [map_zero, zero_div])
    | ((conv_rhs => rw [algebraMap_zsqrtd_pair]); push_cast; field_simp [h2, h4]; ring)

private theorem figOneDetScaled_ne_zero_core :
    ∀ i ∈ Finset.Icc (-1 : ℤ) 5, ∀ j ∈ Finset.Icc (-1 : ℤ) 5, i < j →
      (figOneVecScaled i).1 * (figOneVecScaled j).2 -
        (figOneVecScaled i).2 * (figOneVecScaled j).1 ≠ 0 := by decide

private theorem zsqrtd_ne_zero_of_re_ne {z : ℤ√5} (h : z.re ≠ 0) : z ≠ 0 :=
  fun hz ↦ h (by rw [hz]; rfl)

private theorem figOneDetScaled_ne_zero {i j : ℤ} (hij : i < j) :
    (figOneVecScaled i).1 * (figOneVecScaled j).2 -
      (figOneVecScaled i).2 * (figOneVecScaled j).1 ≠ 0 := by
  by_cases hi_low : i ≤ -2
  · by_cases hj_low : j ≤ -2
    · exact zsqrtd_ne_zero_of_re_ne (by simp [figOneVecScaled, hi_low, hj_low]; omega)
    · by_cases hj_high : 6 ≤ j
      · apply zsqrtd_ne_zero_of_re_ne
        rw [figOneVecScaled_of_six_le hj_high]; simp [figOneVecScaled, hi_low]; omega
      · interval_cases j <;>
          (apply zsqrtd_ne_zero_of_re_ne; simp [figOneVecScaled, hi_low]) <;> omega
  · by_cases hj_high : 6 ≤ j
    · rw [figOneVecScaled_of_six_le hj_high]
      by_cases hi_high : 6 ≤ i
      · exact zsqrtd_ne_zero_of_re_ne (by rw [figOneVecScaled_of_six_le hi_high]; simp; omega)
      · interval_cases i <;>
          (apply zsqrtd_ne_zero_of_re_ne; simp [figOneVecScaled]) <;> omega
    · exact figOneDetScaled_ne_zero_core i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hij

/-- Every strictly ordered pair `(i, j)` (`i < j`) gives a non-zero `2 × 2` determinant in
`figOneVec`. -/
theorem figOneVec_det_ne_zero :
    ∀ {i j : ℤ}, i < j →
      (figOneVec i).1 * (figOneVec j).2 - (figOneVec i).2 * (figOneVec j).1 ≠ 0 := by
  intro i j hij h0
  have hi := figOneVec_eq_scaled i
  have hj := figOneVec_eq_scaled j
  have h4 := four_ne_zero_fracZsqrtdFive
  rw [hi.1, hi.2, hj.1, hj.2] at h0
  have hmap : algebraMap (ℤ√5) (FractionRing (ℤ√5))
      ((figOneVecScaled i).1 * (figOneVecScaled j).2 -
        (figOneVecScaled i).2 * (figOneVecScaled j).1) = 0 := by
    rw [map_sub, map_mul, map_mul]; field_simp [h4] at h0; linear_combination h0
  rw [← map_zero (algebraMap (ℤ√5) (FractionRing (ℤ√5)))] at hmap
  exact figOneDetScaled_ne_zero hij (IsFractionRing.injective (ℤ√5) (FractionRing (ℤ√5)) hmap)

/-- The infinite frieze pattern over `ℤ√5` extending Figure `\label{Fig:Undfrieze}` and
Example `\label{exM}`. -/
noncomputable def figureOneInfiniteFrieze : InfiniteFrieze (ℤ√5) where
  toFun p := (figOneVec p.1.1).1 * (figOneVec p.1.2).2 - (figOneVec p.1.1).2 * (figOneVec p.1.2).1
  eq_zero_iff_aux p := by
    rcases eq_or_lt_of_le p.2 with h_eq | h_lt
    · exact ⟨fun _ ↦ h_eq, fun _ ↦ by rw [h_eq]; ring⟩
    · exact ⟨fun h ↦ absurd h (figOneVec_det_ne_zero h_lt), fun h ↦ absurd h h_lt.ne⟩
  diamond_aux i j _hij := by ring

/-- Entry evaluation for `figureOneInfiniteFrieze`. -/
@[simp, grind =]
theorem figureOneInfiniteFrieze_entry (i j : ℤ) (h : i ≤ j := by omega) :
    figureOneInfiniteFrieze.entry i j h =
      (figOneVec i).1 * (figOneVec j).2 - (figOneVec i).2 * (figOneVec j).1 := by
  rw [InfiniteFrieze.entry_def]; rfl

/-- Evaluation of `figureOneInfiniteFrieze.coneMatrixPos 2 3` (Example 2.13). -/
theorem figureOneInfiniteFrieze_coneMatrixPos_two_three :
    figureOneInfiniteFrieze.coneMatrixPos 2 3 =
      Matrix.of ![![0, 6, -1], ![6, 0, 2], ![-1, 2, 0]] := by
  have h2 : (2 : FractionRing (ℤ√5)) ≠ 0 :=
    fun h ↦ four_ne_zero_fracZsqrtdFive (by linear_combination 2 * h)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [InfiniteFrieze.coneMatrixPos_apply_of_le, InfiniteFrieze.coneMatrixPos_apply_of_ge,
      figOneVec] <;> · field_simp [h2]; ring

/-- Evaluation of `figureOneInfiniteFrieze.coneMatrixNeg 2 3` (Example 2.13). -/
theorem figureOneInfiniteFrieze_coneMatrixNeg_two_three :
    figureOneInfiniteFrieze.coneMatrixNeg 2 3 =
      Matrix.of ![![0, 6, 1], ![6, 0, -2], ![1, -2, 0]] := by
  have h2 : (2 : FractionRing (ℤ√5)) ≠ 0 :=
    fun h ↦ four_ne_zero_fracZsqrtdFive (by linear_combination 2 * h)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [InfiniteFrieze.coneMatrixNeg_apply_of_le, InfiniteFrieze.coneMatrixNeg_apply_of_ge,
      figOneVec] <;> · field_simp [h2]; ring

/-- Evaluation of `figureOneInfiniteFrieze.coneMatrixPos 0 6` matching `exampleFriezeMatrixSix`
(Example 2.4 and Figure `\label{Fig:Undfrieze}`). -/
theorem figureOneInfiniteFrieze_coneMatrixPos_zero_six :
    figureOneInfiniteFrieze.coneMatrixPos 0 6 = exampleFriezeMatrixSix := by
  have h2 : (2 : FractionRing (ℤ√5)) ≠ 0 :=
    fun h ↦ four_ne_zero_fracZsqrtdFive (by linear_combination 2 * h)
  have h4 := four_ne_zero_fracZsqrtdFive
  ext i j; rw [exampleFriezeMatrixSix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [InfiniteFrieze.coneMatrixPos_apply_of_le, InfiniteFrieze.coneMatrixPos_apply_of_ge,
      figOneVec] <;> · field_simp [h2, h4]; ring

end FigureOne

/-! ### Example 2.15 and Non-Periodic Witness -/

/-- Auxiliary integer sequence `u_0 = 0`, `u_1 = 1`, `u_{d+2} = 3 u_{d+1} - 4 u_d` parametrizing
the periodic rational infinite frieze with `x_i = 2` and `y_i = 3`. -/
def periodicRationalSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | d + 2 => 3 * periodicRationalSeq (d + 1) - 4 * periodicRationalSeq d

/-- For every `1 ≤ d`, `periodicRationalSeq d` is odd. -/
theorem odd_periodicRationalSeq {d : ℕ} (hd : 1 ≤ d) : Odd (periodicRationalSeq d) := by
  have hall : ∀ k : ℕ, Odd (periodicRationalSeq (k + 1)) ∧ Odd (periodicRationalSeq (k + 2)) := by
    intro k
    induction k with
    | zero => exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩
    | succ k ih =>
        rcases ih.2 with ⟨m, hm⟩
        refine ⟨⟨m, hm⟩, 3 * m + 1 - 2 * periodicRationalSeq (k + 1), ?_⟩
        change 3 * periodicRationalSeq (k + 2) - 4 * periodicRationalSeq (k + 1) = _
        rw [hm]; ring
  rw [show d = (d - 1) + 1 by omega]; exact (hall (d - 1)).1

/-- For every `1 ≤ d`, `periodicRationalSeq d ≠ 0`. -/
theorem periodicRationalSeq_ne_zero {d : ℕ} (hd : 1 ≤ d) : periodicRationalSeq d ≠ 0 := by
  rcases odd_periodicRationalSeq hd with ⟨m, hm⟩; omega

/-- Hankel determinant identity `u_d^2 - u_{d-1} u_{d+1} = 4^{d-1}` for `1 ≤ d`. -/
theorem periodicRationalSeq_sq_sub {d : ℕ} (hd : 1 ≤ d) :
    periodicRationalSeq d ^ 2 - periodicRationalSeq (d - 1) * periodicRationalSeq (d + 1) =
      (4 : ℤ) ^ (d - 1) := by
  suffices hall : ∀ k : ℕ,
      periodicRationalSeq (k + 1) ^ 2 -
        periodicRationalSeq k * periodicRationalSeq (k + 2) = (4 : ℤ) ^ k by
    have h := hall (d - 1)
    rw [show d - 1 + 1 = d by omega, show d - 1 + 2 = d + 1 by omega] at h; exact h
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      have h1 : periodicRationalSeq (k + 2) =
          3 * periodicRationalSeq (k + 1) - 4 * periodicRationalSeq k := rfl
      have h2 : periodicRationalSeq (k + 3) =
          3 * periodicRationalSeq (k + 2) - 4 * periodicRationalSeq (k + 1) := rfl
      calc
        periodicRationalSeq (k + 2) ^ 2 - periodicRationalSeq (k + 1) * periodicRationalSeq (k + 3)
          = 4 * (periodicRationalSeq (k + 1) ^ 2 -
              periodicRationalSeq k * periodicRationalSeq (k + 2)) := by
            rw [h2, sq]; nth_rw 1 [h1]; ring
        _ = (4 : ℤ) ^ (k + 1) := by rw [ih, pow_succ']

section Examples

local instance instCharZeroFractionRingInt : CharZero (FractionRing ℤ) :=
  ⟨fun a b h ↦ Int.ofNat.inj <| IsFractionRing.injective ℤ (FractionRing ℤ) <| by simpa using h⟩

/-- The 1-periodic infinite frieze pattern over `ℤ` with constant initial rows `x_i = 2` and
`y_i = 3`, exhibiting genuine non-integer rational entries (`5/2`, `3/4`, `-11/8`, ...). -/
noncomputable def periodicRationalInfiniteFrieze : InfiniteFrieze ℤ where
  toFun p :=
    4 * algebraMap ℤ (FractionRing ℤ) (periodicRationalSeq (p.1.2 - p.1.1).toNat) /
      (2 : FractionRing ℤ) ^ (p.1.2 - p.1.1).toNat
  eq_zero_iff_aux p := by
    rcases eq_or_lt_of_le p.2 with h_eq | h_lt
    · simp [h_eq, periodicRationalSeq]
    · have h1 : 1 ≤ (p.1.2 - p.1.1).toNat := by
        rcases p with ⟨⟨a, b⟩, hab⟩; dsimp at h_lt ⊢; omega
      have hu : algebraMap ℤ (FractionRing ℤ)
          (periodicRationalSeq (p.1.2 - p.1.1).toNat) ≠ 0 := fun h0 ↦
        periodicRationalSeq_ne_zero h1
          (IsFractionRing.injective ℤ (FractionRing ℤ) (by simpa using h0))
      have hne : 4 * algebraMap ℤ (FractionRing ℤ)
          (periodicRationalSeq (p.1.2 - p.1.1).toNat) /
            (2 : FractionRing ℤ) ^ (p.1.2 - p.1.1).toNat ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) hu) (pow_ne_zero _ (by norm_num))
      exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h h_lt.ne⟩
  diamond_aux i j hij := by
    let k : ℕ := (j - (i + 1)).toNat
    rw [show (j - i).toNat = k + 1 by omega, show (j + 1 - (i + 1)).toNat = k + 1 by omega,
      show (j - (i + 1)).toNat = k from rfl, show (j + 1 - i).toNat = k + 2 by omega,
      show (i + 1 - i).toNat = 1 by omega, show (j + 1 - j).toNat = 1 by omega]
    have hsqF : (algebraMap ℤ (FractionRing ℤ) (periodicRationalSeq (k + 1))) ^ 2 -
        algebraMap ℤ (FractionRing ℤ) (periodicRationalSeq k) *
          algebraMap ℤ (FractionRing ℤ) (periodicRationalSeq (k + 2)) =
        (4 : FractionRing ℤ) ^ k := by
      simpa using congr_arg (algebraMap ℤ (FractionRing ℤ))
        (periodicRationalSeq_sq_sub (d := k + 1) (by omega))
    have h4k : (4 : FractionRing ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hp1 : (2 : FractionRing ℤ) ^ (k + 1) * (2 : FractionRing ℤ) ^ (k + 1) =
        4 * (4 : FractionRing ℤ) ^ k := by
      rw [pow_succ, mul_mul_mul_comm, ← mul_pow]; norm_num; ring
    have hp2 : (2 : FractionRing ℤ) ^ k * (2 : FractionRing ℤ) ^ (k + 2) =
        4 * (4 : FractionRing ℤ) ^ k := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num; ring
    change 4 * _ / _ * (4 * _ / _) - 4 * _ / _ * (4 * _ / _) =
      (4 * algebraMap ℤ (FractionRing ℤ) 1 / 2 ^ 1) *
        (4 * algebraMap ℤ (FractionRing ℤ) 1 / 2 ^ 1)
    rw [map_one, div_mul_div_comm, div_mul_div_comm, hp1, hp2]
    have h4_ne : (4 : FractionRing ℤ) ≠ 0 := by norm_num
    field_simp [h4k, h4_ne]; linear_combination 4 * hsqF

/-- Entry evaluation for `periodicRationalInfiniteFrieze`. -/
@[simp, grind =]
theorem periodicRationalInfiniteFrieze_entry (i j : ℤ) (h : i ≤ j := by omega) :
    periodicRationalInfiniteFrieze.entry i j h =
      4 * algebraMap ℤ (FractionRing ℤ) (periodicRationalSeq (j - i).toNat) /
        (2 : FractionRing ℤ) ^ (j - i).toNat := by
  rw [InfiniteFrieze.entry_def]; rfl

private theorem periodicRational_entry_of_sub {i j : ℤ} {d : ℕ} (hd : j - i = d)
    {h : i ≤ j} :
    periodicRationalInfiniteFrieze.entry i j h =
      4 * algebraMap ℤ (FractionRing ℤ) (periodicRationalSeq d) / (2 : FractionRing ℤ) ^ d := by
  rw [periodicRationalInfiniteFrieze_entry i j h, show (j - i).toNat = d by omega]

/-- First non-trivial row of `periodicRationalInfiniteFrieze`: `coeffX i = 2`. -/
theorem periodicRationalInfiniteFrieze_coeffX (i : ℤ) :
    periodicRationalInfiniteFrieze.coeffX i = 2 := by
  rw [InfiniteFrieze.coeffX_apply, periodicRational_entry_of_sub (d := 1) (by omega)]
  dsimp [periodicRationalSeq]; norm_num

/-- Second non-trivial row of `periodicRationalInfiniteFrieze`: `coeffY i = 3`. -/
theorem periodicRationalInfiniteFrieze_coeffY (i : ℤ) :
    periodicRationalInfiniteFrieze.coeffY i = 3 := by
  rw [InfiniteFrieze.coeffY_apply, periodicRational_entry_of_sub (d := 2) (by omega)]
  dsimp [periodicRationalSeq]; norm_num

/-- Non-integer rational entry `f_{0,3} = 5/2` of `periodicRationalInfiniteFrieze`. -/
theorem periodicRationalInfiniteFrieze_entry_zero_three :
    periodicRationalInfiniteFrieze.entry 0 3 = 5 / 2 := by
  simp [periodicRationalSeq]; norm_num

/-- Non-integer rational entry `f_{0,4} = 3/4` of `periodicRationalInfiniteFrieze`. -/
theorem periodicRationalInfiniteFrieze_entry_zero_four :
    periodicRationalInfiniteFrieze.entry 0 4 = 3 / 4 := by
  simp [periodicRationalSeq]; norm_num

/-- Non-integer rational entry `f_{0,5} = -11/8` of `periodicRationalInfiniteFrieze`. -/
theorem periodicRationalInfiniteFrieze_entry_zero_five :
    periodicRationalInfiniteFrieze.entry 0 5 = -11 / 8 := by
  simp [periodicRationalSeq]; norm_num

/-- `periodicRationalInfiniteFrieze` has period `1`. -/
theorem hasPeriod_one_periodicRationalInfiniteFrieze :
    periodicRationalInfiniteFrieze.HasPeriod 1 := by
  refine (InfiniteFrieze.hasPeriod_iff _ _).mpr ⟨zero_lt_one, fun i j hij ↦ ?_⟩
  simp only [periodicRationalInfiniteFrieze_entry,
    show (j + (1 : ℕ) - (i + (1 : ℕ))).toNat = (j - i).toNat by omega]

/-- `periodicRationalInfiniteFrieze` is periodic. -/
theorem isPeriodic_periodicRationalInfiniteFrieze :
    periodicRationalInfiniteFrieze.IsPeriodic :=
  (InfiniteFrieze.isPeriodic_iff _).mpr ⟨1, hasPeriod_one_periodicRationalInfiniteFrieze⟩

/-- The minimum period of `periodicRationalInfiniteFrieze` is `1`. -/
theorem period_periodicRationalInfiniteFrieze :
    periodicRationalInfiniteFrieze.period isPeriodic_periodicRationalInfiniteFrieze = 1 := by
  have hpos := periodicRationalInfiniteFrieze.period_pos isPeriodic_periodicRationalInfiniteFrieze
  have hle := periodicRationalInfiniteFrieze.period_le_of_hasPeriod
    isPeriodic_periodicRationalInfiniteFrieze hasPeriod_one_periodicRationalInfiniteFrieze
  omega

/-- The `6 × 6` cone matrix `periodicRationalInfiniteFrieze.coneMatrixPos 0 6` is a genuine frieze
matrix over `FractionRing ℤ` with non-integer rational entries. -/
theorem isFriezeMatrix_periodicRationalConeSix :
    IsFriezeMatrix (periodicRationalInfiniteFrieze.coneMatrixPos 0 6) :=
  periodicRationalInfiniteFrieze.isFriezeMatrix_coneMatrixPos 0 6

/-- Every `rowU` entry of `periodicRationalInfiniteFrieze.kthZeroFrieze k` equals `-4`. -/
theorem periodicRationalZeroFrieze_rowU (k i : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).rowU i = -4 := by
  by_cases hi : i ≤ 2
  · rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowU_of_le k hi,
      periodicRationalInfiniteFrieze_coeffX]; norm_num
  · rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowU_of_ge k (by omega),
      periodicRationalInfiniteFrieze_coeffX]; norm_num

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 2 = 2`. -/
theorem periodicRationalZeroFrieze_rowV_two (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 2 = 2 := by
  rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowV_two k,
    periodicRationalInfiniteFrieze_coeffX]

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 3 = -6`. -/
theorem periodicRationalZeroFrieze_rowV_three (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 3 = -6 := by
  rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowV_of_three_le k (by omega),
    periodicRational_entry_of_sub (d := 2) (by omega),
    periodicRational_entry_of_sub (d := 1) (by omega), InfiniteFrieze.coeffX_apply,
    periodicRational_entry_of_sub (d := 1) (by omega)]; dsimp [periodicRationalSeq]; norm_num

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 1 = -6`. -/
theorem periodicRationalZeroFrieze_rowV_one (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 1 = -6 := by
  rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowV_of_le_one k (by omega),
    periodicRational_entry_of_sub (d := 2) (by omega),
    periodicRational_entry_of_sub (d := 1) (by omega), InfiniteFrieze.coeffX_apply,
    periodicRational_entry_of_sub (d := 1) (by omega)]; dsimp [periodicRationalSeq]; norm_num

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 4 = -10 / 3`. -/
theorem periodicRationalZeroFrieze_rowV_four (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 4 = -10 / 3 := by
  rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowV_of_three_le k (by omega),
    periodicRational_entry_of_sub (d := 3) (by omega),
    periodicRational_entry_of_sub (d := 2) (by omega), InfiniteFrieze.coeffX_apply,
    periodicRational_entry_of_sub (d := 1) (by omega)]; dsimp [periodicRationalSeq]; norm_num

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 0 = -10 / 3`. -/
theorem periodicRationalZeroFrieze_rowV_zero (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).rowV 0 = -10 / 3 := by
  rw [periodicRationalInfiniteFrieze.kthZeroFrieze_rowV_of_le_one k (by omega),
    periodicRational_entry_of_sub (d := 3) (by omega),
    periodicRational_entry_of_sub (d := 2) (by omega), InfiniteFrieze.coeffX_apply,
    periodicRational_entry_of_sub (d := 1) (by omega)]; dsimp [periodicRationalSeq]; norm_num

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).entry 1 2 = 3`. -/
theorem periodicRationalZeroFrieze_entry_one_two (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).entry 1 2 = 3 := by
  rw [(periodicRationalInfiniteFrieze.kthZeroFrieze k).entry_congr rfl
      (show (2 : ℤ) = 1 + 1 from rfl),
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).entry_succ (i := 1) (j := 1) (le_refl _),
    ← ZeroFrieze.rowV_apply, show (1 + 1 : ℤ) = 2 from rfl, periodicRationalZeroFrieze_rowV_one,
    periodicRationalZeroFrieze_rowV_two, periodicRationalZeroFrieze_rowU]; norm_num

/-- Evaluation `(periodicRationalInfiniteFrieze.kthZeroFrieze k).entry 2 3 = 3`. -/
theorem periodicRationalZeroFrieze_entry_two_three (k : ℤ) :
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).entry 2 3 = 3 := by
  rw [(periodicRationalInfiniteFrieze.kthZeroFrieze k).entry_congr rfl
      (show (3 : ℤ) = 2 + 1 from rfl),
    (periodicRationalInfiniteFrieze.kthZeroFrieze k).entry_succ (i := 2) (j := 2) (le_refl _),
    ← ZeroFrieze.rowV_apply, show (2 + 1 : ℤ) = 3 from rfl, periodicRationalZeroFrieze_rowV_two,
    periodicRationalZeroFrieze_rowV_three, periodicRationalZeroFrieze_rowU]; norm_num

/-- A non-periodic infinite frieze pattern over `ℤ` with entry
`(|i| + 1) * (|j| + 1) * (j - i)` for `i ≤ j`. -/
noncomputable def nonPeriodicMinorInfiniteFrieze : InfiniteFrieze ℤ where
  toFun p := algebraMap ℤ (FractionRing ℤ) ((|p.1.1| + 1) * (|p.1.2| + 1) * (p.1.2 - p.1.1))
  eq_zero_iff_aux p := by
    constructor
    · intro h0
      have hint : (|p.1.1| + 1) * (|p.1.2| + 1) * (p.1.2 - p.1.1) = 0 :=
        IsFractionRing.injective ℤ (FractionRing ℤ) (by simpa using h0)
      have hpos1 : 0 < |p.1.1| + 1 := by positivity
      have hpos2 : 0 < |p.1.2| + 1 := by positivity
      rcases mul_eq_zero.mp hint with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2 <;> omega
      · omega
    · intro heq; simp [heq]
  diamond_aux i j hij := by simp only [← map_mul, ← map_sub]; congr 1; ring

/-- Entry evaluation for `nonPeriodicMinorInfiniteFrieze`. -/
@[simp, grind =]
theorem nonPeriodicMinorInfiniteFrieze_entry (i j : ℤ) (h : i ≤ j := by omega) :
    nonPeriodicMinorInfiniteFrieze.entry i j h =
      algebraMap ℤ (FractionRing ℤ) ((|i| + 1) * (|j| + 1) * (j - i)) := by
  rw [InfiniteFrieze.entry_def]; rfl

/-- `nonPeriodicMinorInfiniteFrieze` has non-constant first row (`coeffX 0 ≠ coeffX 1`). -/
theorem nonPeriodicMinorInfiniteFrieze_coeffX_ne :
    nonPeriodicMinorInfiniteFrieze.coeffX 0 ≠ nonPeriodicMinorInfiniteFrieze.coeffX 1 := by
  intro h; simp at h

/-- `nonPeriodicMinorInfiniteFrieze` is not periodic. -/
theorem not_isPeriodic_nonPeriodicMinorInfiniteFrieze :
    ¬ nonPeriodicMinorInfiniteFrieze.IsPeriodic := by
  intro hper
  obtain ⟨P, hP⟩ := (InfiniteFrieze.isPeriodic_iff _).mp hper
  obtain ⟨_hPpos, hshift⟩ := (InfiniteFrieze.hasPeriod_iff _ _).mp hP
  have h01 := hshift 0 1 (by omega)
  simp only [nonPeriodicMinorInfiniteFrieze_entry] at h01
  have hint :
      (|(0 : ℤ)| + 1) * (|(1 : ℤ)| + 1) * (1 - 0) =
        (|(0 + (P : ℤ))| + 1) * (|(1 + (P : ℤ))| + 1) * (1 + (P : ℤ) - (0 + (P : ℤ))) :=
    IsFractionRing.injective ℤ (FractionRing ℤ) h01
  rw [show |(0 + (P : ℤ))| = (P : ℤ) by rw [zero_add]; exact abs_of_nonneg (by positivity),
    show |(1 + (P : ℤ))| = 1 + (P : ℤ) from abs_of_nonneg (by positivity)] at hint
  norm_num at hint; nlinarith

end Examples

end Papers.arxiv_2207_04120
