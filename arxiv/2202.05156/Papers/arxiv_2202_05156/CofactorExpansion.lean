module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "A simple sum
   for simplices", arXiv:2202.05156 (v1), https://arxiv.org/abs/2202.05156. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05156.Defs

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Omitted-Vertex Expansion of Simplex Determinants

Formalization of the cofactor / omitted-vertex expansion of $\Delta_i = \det M_i$ and the
independence of $\Delta_i$ from the $i$-th vertex $A_i$ from Section 3 ("Proof of the Theorem")
of Christian Aebi and Grant Cairns, "A simple sum for simplices" (`arXiv:2202.05156v1`).

## Main declarations

* `Papers.arxiv_2202_05156.simplexDet_eq_sum_omitted`: Section 3 omitted-vertex expansion of
  $\Delta_i$.
* `Papers.arxiv_2202_05156.simplexOmittedMatrix_update_self`: independence of omitted-vertex
  matrices from the $i$-th vertex $A_i$.
* `Papers.arxiv_2202_05156.simplexDet_update_self`: independence of $\Delta_i$ from $A_i$.

## Source correspondence

* Section 3, omitted-vertex expansion of $\Delta_i$
  (`higherdims.tex:214-227`).
* Section 3, independence of $\Delta_i$ from $A_i$
  (`higherdims.tex:213`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05156

section CofactorExpansion

private lemma mod_lt_two_mul_aux {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  have hm : 0 < m := by omega
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc
      a % m = ((a - m) + m) % m := by congr 1; omega
      _ = (a - m) % m := Nat.add_mod_right _ _
      _ = a - m := Nat.mod_eq_of_lt (by omega)

private lemma det_submatrix_col_aux {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    (M.submatrix id σ).det = Equiv.Perm.sign σ * M.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]

private def partialSubMatrix {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2))
    (k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r (c : Fin n) ↦
    if c.val < k then cyclicPoint A (i.val + c.val + 2) r - cyclicPoint A (i.val + 1) r
    else cyclicPoint A (i.val + c.val + 2) r

private def colReplacedMatrix {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2))
    (m : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r (c : Fin n) ↦
    if c = m then cyclicPoint A (i.val + 1) r
    else cyclicPoint A (i.val + c.val + 2) r

private theorem colReplacedMatrix_submatrix_cycleIcc_symm {n : ℕ}
    (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) (m : Fin n) :
    have : NeZero n := ⟨by have := m.isLt; omega⟩
    (colReplacedMatrix A i m).submatrix id (Fin.cycleIcc (0 : Fin n) m).symm =
      simplexOmittedMatrix A i m.succ := by
  have : NeZero n := ⟨by have := m.isLt; omega⟩
  ext r c
  simp only [Matrix.submatrix_apply, id_eq, colReplacedMatrix, simplexOmittedMatrix_apply,
    Matrix.of_apply]
  by_cases hc0 : c = 0
  · have hsymm : (Fin.cycleIcc (0 : Fin n) m).symm 0 = m :=
      (Equiv.symm_apply_eq _).mpr (Fin.cycleIcc_of_last (Fin.zero_le m)).symm
    rw [hc0, hsymm]
    simp
  · have hcpos : 0 < c.val := Nat.pos_of_ne_zero (fun h ↦ hc0 (Fin.ext h))
    by_cases hcm : c ≤ m
    · have hlt1 : c.val - 1 < c.val := by omega
      let c1 : Fin n := ⟨c.val - 1, lt_trans hlt1 c.isLt⟩
      have hsymm : (Fin.cycleIcc (0 : Fin n) m).symm c = c1 := by
        rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_ge_of_lt (Fin.zero_le c1) (by
          rw [Fin.lt_def]; dsimp [c1]; omega)]
        ext
        have hn2 : 2 ≤ n := by have := m.isLt; omega
        simp [c1, Fin.val_add, Nat.mod_eq_of_lt hn2,
          Nat.mod_eq_of_lt (by omega : c.val - 1 + 1 < n)]
        omega
      have hne : c1 ≠ m := by
        intro h; have := congrArg Fin.val h; dsimp [c1] at this; omega
      have hsuccAbove : (m.succ).succAbove c = c.castSucc := by
        apply Fin.succAbove_of_castSucc_lt
        rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        have := Fin.le_iff_val_le_val.mp hcm; omega
      rw [hsymm, ite_eq_right (fun h ↦ absurd h hne), hsuccAbove]
      congr 1
      dsimp [c1]
      omega
    · have hgt : m < c := lt_of_not_ge hcm
      have hsymm : (Fin.cycleIcc (0 : Fin n) m).symm c = c := by
        rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_gt hgt]
      have hne : c ≠ m := ne_of_gt hgt
      have hsuccAbove : (m.succ).succAbove c = c.succ := by
        apply Fin.succAbove_of_le_castSucc
        rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
        have := Fin.lt_def.mp hgt; omega
      rw [hsymm, ite_eq_right (fun h ↦ absurd h hne), hsuccAbove]
      congr 1
      simp only [Fin.val_succ]
      omega

private theorem det_colReplacedMatrix {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ))
    (i : Fin (n + 2)) (m : Fin n) :
    (colReplacedMatrix A i m).det = (-1 : ℝ) ^ m.val * (simplexOmittedMatrix A i m.succ).det := by
  have : NeZero n := ⟨by have := m.isLt; omega⟩
  have hperm := det_submatrix_col_aux (colReplacedMatrix A i m) (Fin.cycleIcc (0 : Fin n) m).symm
  rw [colReplacedMatrix_submatrix_cycleIcc_symm, Equiv.Perm.sign_symm,
    Fin.sign_cycleIcc_of_le (Fin.zero_le m)] at hperm
  simp only [Fin.val_zero, Nat.sub_zero, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Int.cast_pow, Int.cast_neg, Int.cast_one] at hperm
  calc
    (colReplacedMatrix A i m).det =
        (-1 : ℝ) ^ m.val * ((-1 : ℝ) ^ m.val * (colReplacedMatrix A i m).det) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    _ = (-1 : ℝ) ^ m.val * (simplexOmittedMatrix A i m.succ).det := by rw [← hperm]

private theorem det_updateCol_add_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {c m : Fin n} (hcm : c ≠ m) :
    (M.updateCol c ((fun r ↦ M r c) + (fun r ↦ M r m))).det = M.det := by
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_eq_zero hcm.symm, add_zero,
    Matrix.updateCol_eq_self]

private def prefixSubColReplaced {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2))
    (m : Fin n) (s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r (c : Fin n) ↦
    if c = m then cyclicPoint A (i.val + 1) r
    else if c.val < s then cyclicPoint A (i.val + c.val + 2) r - cyclicPoint A (i.val + 1) r
    else cyclicPoint A (i.val + c.val + 2) r

private theorem det_prefixSubColReplaced {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ))
    (i : Fin (n + 2)) (m : Fin n) (s : ℕ) (hs : s ≤ m.val) :
    (prefixSubColReplaced A i m s).det = (colReplacedMatrix A i m).det := by
  induction s with
  | zero =>
    have h0 : prefixSubColReplaced A i m 0 = colReplacedMatrix A i m := by
      ext r c; simp [prefixSubColReplaced, colReplacedMatrix]
    rw [h0]
  | succ s ih =>
    let c₀ : Fin n := ⟨s, lt_trans (lt_of_lt_of_le (Nat.lt_succ_self s) hs) m.isLt⟩
    have hc₀m : c₀ ≠ m := by
      intro h; have := congrArg Fin.val h; dsimp [c₀] at this; omega
    have hstep : prefixSubColReplaced A i m s =
        (prefixSubColReplaced A i m (s + 1)).updateCol c₀
          ((fun r ↦ prefixSubColReplaced A i m (s + 1) r c₀) +
            (fun r ↦ prefixSubColReplaced A i m (s + 1) r m)) := by
      ext r c
      simp only [Matrix.updateCol_apply, Pi.add_apply, prefixSubColReplaced, Matrix.of_apply]
      by_cases hcc₀ : c = c₀
      · subst hcc₀
        simp [hc₀m, c₀]
      · by_cases hcm : c = m
        · subst hcm; simp [hc₀m.symm]
        · have hne : c.val ≠ s := fun h ↦ hcc₀ (Fin.ext h)
          have hltiff : c.val < s ↔ c.val < s + 1 := by omega
          simp [hcc₀, hcm, hltiff]
    rw [← ih (Nat.le_of_succ_le hs), hstep, det_updateCol_add_self _ hc₀m]

private theorem det_partialSubMatrix {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ))
    (i : Fin (n + 2)) (k : ℕ) (hk : k ≤ n) :
    (partialSubMatrix A i k).det =
      (simplexOmittedMatrix A i 0).det +
        ∑ c ∈ Finset.univ.filter (fun c : Fin n ↦ c.val < k),
          (-1 : ℝ) ^ (c.val + 1) * (simplexOmittedMatrix A i c.succ).det := by
  induction k with
  | zero =>
    have h0 : partialSubMatrix A i 0 = simplexOmittedMatrix A i 0 := by
      ext r c
      simp only [partialSubMatrix, simplexOmittedMatrix_apply, Matrix.of_apply, not_lt_zero,
        ↓reduceIte, Fin.succAbove_zero, Fin.val_succ]
      congr 1
      omega
    simp [h0]
  | succ k ih =>
    let m : Fin n := ⟨k, hk⟩
    have hupdate : partialSubMatrix A i (k + 1) =
        (partialSubMatrix A i k).updateCol m
          ((fun r ↦ cyclicPoint A (i.val + k + 2) r) +
            ((-1 : ℝ) • fun r ↦ cyclicPoint A (i.val + 1) r)) := by
      ext r c
      simp only [partialSubMatrix, Matrix.of_apply, Matrix.updateCol_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hcm : c = m
      · subst hcm
        simp only [↓reduceIte, m, lt_add_iff_pos_right, zero_lt_one]
        ring
      · have hne : c.val ≠ k := fun h ↦ hcm (Fin.ext h)
        rw [ite_eq_right (fun h ↦ absurd h hcm)]
        have hltiff : c.val < k + 1 ↔ c.val < k := by omega
        simp [hltiff]
    have h1 : (partialSubMatrix A i k).updateCol m (fun r ↦ cyclicPoint A (i.val + k + 2) r) =
        partialSubMatrix A i k := by
      ext r c
      simp only [Matrix.updateCol_apply, partialSubMatrix, Matrix.of_apply]
      by_cases hcm : c = m
      · subst hcm; simp [m]
      · rw [ite_eq_right (fun h ↦ absurd h hcm)]
    have h2 : (partialSubMatrix A i k).updateCol m (fun r ↦ cyclicPoint A (i.val + 1) r) =
        prefixSubColReplaced A i m k := by
      ext r c
      simp only [Matrix.updateCol_apply, partialSubMatrix, prefixSubColReplaced, Matrix.of_apply]
    have hfilter : Finset.univ.filter (fun c : Fin n ↦ c.val < k + 1) =
        insert m (Finset.univ.filter (fun c : Fin n ↦ c.val < k)) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp [m]
      omega
    have hmnotmem : m ∉ Finset.univ.filter (fun c : Fin n ↦ c.val < k) := by
      simp [m]
    rw [hupdate, Matrix.det_updateCol_add, Matrix.det_updateCol_smul, h1, h2,
      det_prefixSubColReplaced A i m k (le_refl k), det_colReplacedMatrix,
      ih (Nat.le_of_succ_le hk), hfilter, Finset.sum_insert hmnotmem]
    dsimp [m]
    ring

/-- Section 3 cofactor/omitted-vertex expansion: for every $i \in \{0, \dots, n+1\}$,
$$\Delta_i = \sum_{j=0}^{n} (-1)^j
  \det[A_{i+1} \mid \dots \mid \widehat{A_{i+1+j}} \mid \dots \mid A_{i+n+1}].$$ -/
theorem simplexDet_eq_sum_omitted {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) :
    simplexDet A i =
      ∑ j : Fin (n + 1), (-1 : ℝ) ^ j.val * (simplexOmittedMatrix A i j).det := by
  have hn : partialSubMatrix A i n = simplexEdgeMatrix A i := by
    ext r c
    simp [partialSubMatrix, simplexEdgeMatrix_apply]
  have hfilter : Finset.univ.filter (fun c : Fin n ↦ c.val < n) = Finset.univ := by
    ext c; simp
  rw [simplexDet_def, ← hn, det_partialSubMatrix A i n (le_refl n), hfilter, Fin.sum_univ_succ]
  simp

private theorem omitted_idx_ne_self {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) (c : Fin n) :
    (⟨(i.val + 1 + (j.succAbove c).val) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) ≠ i := by
  intro h
  have hmod : (i.val + 1 + (j.succAbove c).val) % (n + 2) = i.val := congrArg Fin.val h
  have hi := i.isLt
  have hc := (j.succAbove c).isLt
  rw [mod_lt_two_mul_aux (by omega)] at hmod
  split_ifs at hmod <;> omega

/-- Each omitted-vertex matrix determinant is independent of the $i$-th point $A_i$. -/
theorem simplexOmittedMatrix_update_self {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) (j : Fin (n + 1)) (x : Fin n → ℝ) :
    simplexOmittedMatrix (Function.update A i x) i j = simplexOmittedMatrix A i j := by
  ext r c
  simp only [simplexOmittedMatrix_apply, cyclicPoint_def, Function.update_apply]
  rw [ite_eq_right (fun h ↦ absurd h (omitted_idx_ne_self i j c))]

/-- Section 3: $\Delta_i(A_0, \dots, A_{n+1})$ does not depend on $A_i$. -/
theorem simplexDet_update_self {n : ℕ} [DecidableEq (Fin (n + 2))]
    (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) (x : Fin n → ℝ) :
    simplexDet (Function.update A i x) i = simplexDet A i := by
  simp only [simplexDet_eq_sum_omitted, simplexOmittedMatrix_update_self]

end CofactorExpansion

end Papers.arxiv_2202_05156

end
