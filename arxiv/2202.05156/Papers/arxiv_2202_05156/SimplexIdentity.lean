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

public import Papers.arxiv_2202_05156.AlternatingCriteria
public import Papers.arxiv_2202_05156.CofactorMultilinearity

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# A Simple Sum for Simplices

Formalization of the Main Theorem, Corollary, and the alternating-symmetry
and dimension-vanishing steps of Section 3 of Christian Aebi and Grant Cairns,
"A simple sum for simplices" (`arXiv:2202.05156v1`).

## Main declarations

* `Papers.arxiv_2202_05156.simplexEdgeMatrix_finRotate`: cyclic shift covariance of $M_i$.
* `Papers.arxiv_2202_05156.simplexDet_finRotate`: cyclic shift covariance of $\Delta_i$.
* `Papers.arxiv_2202_05156.simplexVectorSum_isCyclicEquivariant`: condition (a) for $f$.
* `Papers.arxiv_2202_05156.simplexDet_eq_zero_of_two_le_of_eq_zero_one`: vanishing of $\Delta_i$
  for $i \ge 2$ when $A_0 = A_1$.
* `Papers.arxiv_2202_05156.simplexDet_zero_add_eq_zero_of_eq_zero_one`: cancellation
  $\Delta_0 + (-1)^{n+1} \Delta_1 = 0$ when $A_0 = A_1$.
* `Papers.arxiv_2202_05156.simplexVectorSum_vanishesOfEqZeroOne`: condition (b') for $f$.
* `Papers.arxiv_2202_05156.simplexVectorSumAlternating`: bundling $f$ as an alternating
  $(n+2)$-linear map $(\mathbb{R}^n)^{n+2} \to \mathbb{R}^n$.
* `Papers.arxiv_2202_05156.simplex_vector_sum_eq_zero`: Main Theorem,
  $\sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i A_i = 0$.
* `Papers.arxiv_2202_05156.simplex_det_alternating_sum_eq_zero`: Corollary,
  $\sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i = 0$, together with odd-$n$, even-$n$, and
  signed-volume forms.

## Source correspondence

* Section 1, Main Theorem
  (`higherdims.tex:138-142`).
* Section 1, Corollary, signed-volume interpretation, and odd/even dimension cases
  (`higherdims.tex:170-178`).
* Section 3, conditions (a) and (b') (`higherdims.tex:213-245`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05156

section Helpers

private lemma mod_lt_two_mul {a m : ℕ} (ha : a < 2 * m) :
    a % m = if a < m then a else a - m := by
  have hm : 0 < m := by omega
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · calc
      a % m = ((a - m) + m) % m := by congr 1; omega
      _ = (a - m) % m := Nat.add_mod_right _ _
      _ = a - m := Nat.mod_eq_of_lt (by omega)

private lemma neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  rw [ha, hb, h, pow_add, pow_add, pow_mul, pow_mul]
  norm_num

private lemma det_submatrix_col {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) :
    (M.submatrix id σ).det = Equiv.Perm.sign σ * M.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]

end Helpers

section SymmetryConditions

/-- Cyclic shift covariance of `simplexEdgeMatrix`. -/
theorem simplexEdgeMatrix_finRotate {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) :
    simplexEdgeMatrix (A ∘ finRotate (n + 2)) i = simplexEdgeMatrix A (finRotate (n + 2) i) := by
  ext r c
  simp only [simplexEdgeMatrix_apply, cyclicPoint_finRotate]
  congr 1
  · exact congrFun (cyclicPoint_eq_of_mod_eq A (by
      rw [finRotate_apply]
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      have hi := i.isLt
      rw [mod_lt_two_mul (a := i.val + 1) (m := n + 2) (by omega)]
      split_ifs
      · rw [mod_lt_two_mul (a := i.val + c.val + 2 + 1) (m := n + 2) (by omega),
          mod_lt_two_mul (a := i.val + 1 + c.val + 2) (m := n + 2) (by omega)]
        split_ifs <;> omega
      · rw [mod_lt_two_mul (a := i.val + c.val + 2 + 1) (m := n + 2) (by omega),
          mod_lt_two_mul (a := i.val + 1 - (n + 2) + c.val + 2) (m := n + 2) (by omega)]
        split_ifs <;> omega)) r
  · exact congrFun (cyclicPoint_eq_of_mod_eq A (by
      rw [finRotate_apply]
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      have hi := i.isLt
      rw [mod_lt_two_mul (a := i.val + 1) (m := n + 2) (by omega)]
      split_ifs
      · rw [mod_lt_two_mul (a := i.val + 1 + 1) (m := n + 2) (by omega)]
      · rw [mod_lt_two_mul (a := i.val + 1 + 1) (m := n + 2) (by omega),
          mod_lt_two_mul (a := i.val + 1 - (n + 2) + 1) (m := n + 2) (by omega)]
        split_ifs <;> omega)) r

/-- Cyclic shift covariance of `simplexDet`:
$\Delta_i(A_1, \dots, A_{n+1}, A_0) = \Delta_{i+1}(A_0, \dots, A_{n+1})$. -/
theorem simplexDet_finRotate {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) (i : Fin (n + 2)) :
    simplexDet (A ∘ finRotate (n + 2)) i = simplexDet A (finRotate (n + 2) i) := by
  rw [simplexDet_def, simplexDet_def, simplexEdgeMatrix_finRotate]

/-- Section 3, condition (a): $f(A_1, \dots, A_{n+1}, A_0) = (-1)^{n+1} f(A_0, \dots, A_{n+1})$. -/
theorem simplexVectorSum_isCyclicEquivariant (n : ℕ) :
    IsCyclicEquivariant (simplexVectorSumMultilinear n) := by
  rw [isCyclicEquivariant_iff]
  intro A
  simp only [simplexVectorSumMultilinear_apply, simplexVectorSum_def, simplexDet_finRotate,
    Function.comp_apply, Finset.smul_sum]
  have hrhs : ∑ i : Fin (n + 2), (-1 : ℝ) ^ (n + 2 - 1) • (-1 : ℝ) ^ (i.val * (n + 1)) •
      simplexDet A i • A i =
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (n + 2 - 1) •
      (-1 : ℝ) ^ ((finRotate (n + 2) i).val * (n + 1)) •
      simplexDet A (finRotate (n + 2) i) • A (finRotate (n + 2) i) :=
    (Equiv.sum_comp (finRotate (n + 2))
      (fun i : Fin (n + 2) ↦ (-1 : ℝ) ^ (n + 2 - 1) •
        (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i)).symm
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (-1 : ℝ) ^ (i.val * (n + 1)) =
      (-1 : ℝ) ^ (n + 2 - 1) * (-1 : ℝ) ^ ((finRotate (n + 2) i).val * (n + 1)) := by
    rw [← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    rw [finRotate_apply]
    simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    have hi := i.isLt
    rw [mod_lt_two_mul (a := i.val + 1) (m := n + 2) (by omega)]
    split_ifs with hlt
    · have h1 : (i.val + 1) * (n + 1) = i.val * (n + 1) + (n + 1) := by ring
      rw [h1]
      omega
    · have h1 : (i.val + 1 - (n + 2)) * (n + 1) = 0 := by
        have : i.val + 1 - (n + 2) = 0 := by omega
        simp [this]
      rw [h1]
      have h2 : i.val = n + 1 := by omega
      rw [h2]
      have h3 : n + 2 - 1 + 0 = n + 1 := by omega
      rw [h3, Nat.mul_mod]
      have hmod : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by omega
      rcases hmod with hm | hm <;> simp [hm]
  calc
    (-1 : ℝ) ^ (i.val * (n + 1)) •
        simplexDet A (finRotate (n + 2) i) • A (finRotate (n + 2) i) =
      ((-1 : ℝ) ^ (n + 2 - 1) * (-1 : ℝ) ^ ((finRotate (n + 2) i).val * (n + 1))) •
        simplexDet A (finRotate (n + 2) i) • A (finRotate (n + 2) i) := by
      rw [hexp]
    _ = (-1 : ℝ) ^ (n + 2 - 1) •
        (-1 : ℝ) ^ ((finRotate (n + 2) i).val * (n + 1)) •
        simplexDet A (finRotate (n + 2) i) • A (finRotate (n + 2) i) := by
      module

/-- Section 3 (line 241): when $A_0 = A_1$, $\Delta_i = 0$ for every $i \ge 2$. -/
theorem simplexDet_eq_zero_of_two_le_of_eq_zero_one {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ))
    (h01 : A 0 = A 1) {i : Fin (n + 2)} (hi : 2 ≤ i.val) :
    simplexDet A i = 0 := by
  by_cases hilast : i.val = n + 1
  · have hn0 : 0 < n := by omega
    let c₀ : Fin n := ⟨0, hn0⟩
    rw [simplexDet_def]
    apply Matrix.det_eq_zero_of_column_eq_zero c₀
    intro r
    simp only [simplexEdgeMatrix_apply, c₀, hilast]
    have h1 : cyclicPoint A (n + 1 + 0 + 2) = A 1 := by
      have hmod : (n + 1 + 0 + 2) % (n + 2) = 1 := by
        have : n + 1 + 0 + 2 = 1 + (n + 2) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp [cyclicPoint_def, hmod]
    have h0 : cyclicPoint A (n + 1 + 1) = A 0 := by
      have hmod : (n + 1 + 1) % (n + 2) = 0 := by
        have : n + 1 + 1 = n + 2 := by omega
        rw [this, Nat.mod_self]
      simp [cyclicPoint_def, hmod]
    rw [h1, h0, h01, sub_self]
  · have hile : i.val ≤ n := by have := i.isLt; omega
    let c₀ : Fin n := ⟨n - i.val, by omega⟩
    let c₁ : Fin n := ⟨n + 1 - i.val, by omega⟩
    have hc01 : c₀ ≠ c₁ := by
      intro h; have := congrArg Fin.val h; dsimp [c₀, c₁] at this; omega
    rw [simplexDet_def]
    apply Matrix.det_zero_of_column_eq hc01
    intro r
    simp only [simplexEdgeMatrix_apply]
    have hcol0 : cyclicPoint A (i.val + c₀.val + 2) = A 0 := by
      have hsum : i.val + c₀.val + 2 = n + 2 := by dsimp [c₀]; omega
      simp [cyclicPoint_def, hsum]
    have hcol1 : cyclicPoint A (i.val + c₁.val + 2) = A 1 := by
      have hsum : i.val + c₁.val + 2 = 1 + (n + 2) := by dsimp [c₁]; omega
      simp [cyclicPoint_def, hsum]
    rw [hcol0, hcol1, h01]

/-- Section 3 (lines 229–241): when $A_0 = A_1$, $\Delta_0 + (-1)^{n+1} \Delta_1 = 0$. -/
theorem simplexDet_zero_add_eq_zero_of_eq_zero_one {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ))
    (h01 : A 0 = A 1) :
    simplexDet A 0 + (-1 : ℝ) ^ (n + 1) * simplexDet A 1 = 0 := by
  suffices hrel : simplexDet A 1 = (-1 : ℝ) ^ n * simplexDet A 0 by
    rw [hrel, ← mul_assoc, ← pow_add]
    have hexp : n + 1 + n = 1 + 2 * n := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  rw [simplexDet_eq_sum_omitted A 1, simplexDet_eq_sum_omitted A 0,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
  have hlast : (-1 : ℝ) ^ (Fin.last n).val * (simplexOmittedMatrix A 1 (Fin.last n)).det =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (0 : Fin (n + 1)).val * (simplexOmittedMatrix A 0 0).det) := by
    have hmat : simplexOmittedMatrix A 1 (Fin.last n) = simplexOmittedMatrix A 0 0 := by
      ext r c
      simp only [simplexOmittedMatrix_apply, Fin.val_one', Fin.val_zero,
        Nat.mod_eq_of_lt (by omega : 1 < n + 2),
        Fin.succAbove_last, Fin.succAbove_zero, Fin.val_castSucc, Fin.val_succ]
      rw [show 1 + 1 + c.val = 0 + 1 + (c.val + 1) by omega]
    rw [hmat]
    simp
  rw [add_comm, hlast]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hnpos : 0 < n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact m.elim0)
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hnpos⟩
  have hsub : (simplexOmittedMatrix A 1 m.castSucc).submatrix id (finRotate n).symm =
      simplexOmittedMatrix A 0 m.succ := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, simplexOmittedMatrix_apply, Fin.val_one',
      Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    by_cases hc0 : c = 0
    · subst hc0
      have hsymm : (finRotate n).symm 0 = ⟨n - 1, by omega⟩ := by
        rw [Equiv.symm_apply_eq, finRotate_apply]
        ext
        have hk2 : 2 ≤ n ∨ n = 1 := by omega
        rcases hk2 with hk2 | rfl
        · simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk2]
          rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
          rfl
        · exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
      rw [hsymm]
      have h1 : (m.castSucc.succAbove ⟨n - 1, by omega⟩).val = n := by
        rw [Fin.succAbove_of_le_castSucc]
        · simp; omega
        · rw [Fin.le_iff_val_le_val]; simp; omega
      have h2 : (m.succ.succAbove 0).val = 0 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · simp
        · rw [Fin.lt_def]; simp
      rw [h1, h2]
      have hidx1 : 1 + 1 + n = n + 2 := by omega
      have hidx0 : 0 + 1 + 0 = 1 := rfl
      rw [hidx1, hidx0]
      simp [cyclicPoint_def, h01]
    · have hcpos : 0 < c.val := Nat.pos_of_ne_zero (fun h ↦ hc0 (Fin.ext h))
      let c1 : Fin n := ⟨c.val - 1, by omega⟩
      have hsymm : (finRotate n).symm c = c1 := by
        rw [Equiv.symm_apply_eq, finRotate_apply]
        ext
        have hk2 : 2 ≤ n ∨ n = 1 := by omega
        rcases hk2 with hk2 | rfl
        · simp only [c1, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk2]
          rw [Nat.sub_add_cancel hcpos, Nat.mod_eq_of_lt c.isLt]
        · omega
      rw [hsymm]
      have hsucc : (m.succ.succAbove c).val = (m.castSucc.succAbove c1).val + 1 := by
        by_cases hcm : c1 < m
        · have hcm' : c.castSucc < m.succ := by
            rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
            have := Fin.lt_def.mp hcm; dsimp [c1] at this; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hcm', Fin.succAbove_of_castSucc_lt _ _ hcm]
          simp [c1]
          omega
        · have hcm' : m.succ ≤ c.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
            have := Fin.le_iff_val_le_val.mp (le_of_not_gt hcm); dsimp [c1] at this; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hcm',
            Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hcm)]
          simp [c1]
          omega
      rw [hsucc, show 1 + 1 + (m.castSucc.succAbove c1).val =
        0 + 1 + ((m.castSucc.succAbove c1).val + 1) by omega]
  have hperm := det_submatrix_col (simplexOmittedMatrix A 1 m.castSucc) (finRotate n).symm
  rw [hsub, Equiv.Perm.sign_symm, sign_finRotate] at hperm
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hperm
  have hdet1 : (simplexOmittedMatrix A 1 m.castSucc).det =
      (-1 : ℝ) ^ (n - 1) * (simplexOmittedMatrix A 0 m.succ).det := by
    calc
      (simplexOmittedMatrix A 1 m.castSucc).det =
          (-1 : ℝ) ^ (n - 1) *
            ((-1 : ℝ) ^ (n - 1) * (simplexOmittedMatrix A 1 m.castSucc).det) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      _ = (-1 : ℝ) ^ (n - 1) * (simplexOmittedMatrix A 0 m.succ).det := by rw [← hperm]
  rw [hdet1]
  simp only [Fin.val_castSucc, Fin.val_succ]
  have hexp : (-1 : ℝ) ^ m.val * ((-1 : ℝ) ^ (n - 1) * (simplexOmittedMatrix A 0 m.succ).det) =
      (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (m.val + 1) * (simplexOmittedMatrix A 0 m.succ).det) := by
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [← pow_add, ← pow_add]
    apply neg_one_pow_eq_of_mod_two_eq
    omega
  exact hexp

/-- Section 3, condition (b'): $f(A_0, A_0, A_2, \dots, A_{n+1}) = 0$. -/
theorem simplexVectorSum_vanishesOfEqZeroOne (n : ℕ) :
    VanishesOfEqZeroOne (simplexVectorSumMultilinear n) := by
  rw [vanishesOfEqZeroOne_iff]
  intro A h01
  simp only [simplexVectorSumMultilinear_apply, simplexVectorSum_def]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ x : Fin n,
      (-1 : ℝ) ^ (x.succ.succ.val * (n + 1)) •
        simplexDet A x.succ.succ • A x.succ.succ = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hge : 2 ≤ x.succ.succ.val := by simp
    rw [simplexDet_eq_zero_of_two_le_of_eq_zero_one A h01 hge, zero_smul, smul_zero]
  rw [hrest, add_zero]
  have h1eq : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
  rw [h1eq, ← h01]
  simp only [Fin.val_zero, zero_mul, pow_zero, one_smul, Fin.val_one',
    Nat.mod_eq_of_lt (by omega : 1 < n + 2), one_mul]
  have hcomb : simplexDet A 0 • A 0 + (-1 : ℝ) ^ (n + 1) • simplexDet A 1 • A 0 =
      (simplexDet A 0 + (-1 : ℝ) ^ (n + 1) * simplexDet A 1) • A 0 := by
    module
  rw [hcomb, simplexDet_zero_add_eq_zero_of_eq_zero_one A h01, zero_smul]

/-- The vector sum $f : (\mathbb{R}^n)^{n+2} \to \mathbb{R}^n$ bundled as an alternating
$(n+2)$-linear map. -/
def simplexVectorSumAlternating (n : ℕ) :
    (Fin n → ℝ) [⋀^Fin (n + 2)]→ₗ[ℝ] (Fin n → ℝ) :=
  toAlternatingMapOfCyclic (simplexVectorSumMultilinear n)
    (simplexVectorSum_isCyclicEquivariant n)
    (simplexVectorSum_vanishesOfEqZeroOne n)

@[simp]
theorem simplexVectorSumAlternating_apply (n : ℕ) (A : Fin (n + 2) → (Fin n → ℝ)) :
    simplexVectorSumAlternating n A = simplexVectorSum n A := by
  rw [simplexVectorSumAlternating, toAlternatingMapOfCyclic_apply,
    simplexVectorSumMultilinear_apply]

end SymmetryConditions

section MainTheorems

/-- **Main Theorem** ( of `arXiv:2202.05156v1`): for any $n + 2$ points
$A_0, \dots, A_{n+1} \in \mathbb{R}^n$ (including $n = 0$ as well as all $n \ge 1$),
$$\sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i A_i = 0.$$ -/
theorem simplex_vector_sum_eq_zero {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) :
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i = 0 := by
  rw [← simplexVectorSum_def, ← simplexVectorSumMultilinear_apply]
  have hfin : Module.finrank ℝ (Fin n → ℝ) < n + 2 := by
    rw [Module.finrank_fin_fun]
    omega
  exact eq_zero_of_cyclic_and_eqZeroOne_of_finrank_lt hfin
    (simplexVectorSumMultilinear n)
    (simplexVectorSum_isCyclicEquivariant n)
    (simplexVectorSum_vanishesOfEqZeroOne n) A

/-- **Corollary** (Section 1 of `arXiv:2202.05156v1`): for any $n + 2$ points
$A_0, \dots, A_{n+1} \in \mathbb{R}^n$,
$$\sum_{i=0}^{n+1} (-1)^{i(n+1)} \Delta_i = 0.$$ -/
theorem simplex_det_alternating_sum_eq_zero {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) :
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) * simplexDet A i = 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [Fin.sum_univ_two]
    have h0 : simplexDet A 0 = 1 := by
      rw [simplexDet_def, Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
    have h1 : simplexDet A 1 = 1 := by
      rw [simplexDet_def, Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
    simp [h0, h1]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    let T : Fin n → ℝ := Pi.single ⟨0, hnpos⟩ 1
    have htrans := simplex_vector_sum_eq_zero (fun j ↦ A j + T)
    have horig := simplex_vector_sum_eq_zero A
    have hdiff : (∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) * simplexDet A i) • T = 0 := by
      calc
        (∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) * simplexDet A i) • T =
            ∑ i : Fin (n + 2), ((-1 : ℝ) ^ (i.val * (n + 1)) * simplexDet A i) • T :=
          Finset.sum_smul
        _ = ∑ i : Fin (n + 2),
              ((-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (fun j ↦ A j + T) i • (A i + T) -
                (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [simplexDet_translate, smul_add]
          module
        _ = (∑ i : Fin (n + 2),
              (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (fun j ↦ A j + T) i • (A i + T)) -
            (∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i) :=
          Finset.sum_sub_distrib (f := fun i : Fin (n + 2) ↦
            (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet (fun j ↦ A j + T) i • (A i + T))
            (g := fun i : Fin (n + 2) ↦ (-1 : ℝ) ^ (i.val * (n + 1)) • simplexDet A i • A i)
        _ = 0 := by rw [htrans, horig, sub_self]
    have hcoord := congrFun hdiff ⟨0, hnpos⟩
    simpa [T] using hcoord

/-- Odd-dimension specialization of the Corollary (Section 1, line 177): when $n$ is odd, the sum
of the signed volume determinants of the $n$-simplices is zero, $\sum_{i=0}^{n+1} \Delta_i = 0$. -/
theorem simplex_det_sum_eq_zero_of_odd {n : ℕ} (hn : Odd n)
    (A : Fin (n + 2) → (Fin n → ℝ)) :
    ∑ i : Fin (n + 2), simplexDet A i = 0 := by
  have hcor := simplex_det_alternating_sum_eq_zero A
  have heven : Even (n + 1) := hn.add_odd odd_one
  have hterms : ∀ i : Fin (n + 2),
      (-1 : ℝ) ^ (i.val * (n + 1)) * simplexDet A i = simplexDet A i := by
    intro i
    rw [(heven.mul_left i.val).neg_one_pow, one_mul]
  simpa only [hterms] using hcor

/-- Even-dimension specialization of the Corollary (Section 1, line 177): when $n$ is even, the
alternating sum of the signed volume determinants of the $n$-simplices is zero,
$\sum_{i=0}^{n+1} (-1)^i \Delta_i = 0$. -/
theorem simplex_det_alternating_sum_eq_zero_of_even {n : ℕ} (hn : Even n)
    (A : Fin (n + 2) → (Fin n → ℝ)) :
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ i.val * simplexDet A i = 0 := by
  have hcor := simplex_det_alternating_sum_eq_zero A
  have hodd : Odd (n + 1) := hn.add_odd odd_one
  have hterms : ∀ i : Fin (n + 2),
      (-1 : ℝ) ^ (i.val * (n + 1)) * simplexDet A i = (-1 : ℝ) ^ i.val * simplexDet A i := by
    intro i
    congr 1
    rw [mul_comm, pow_mul, hodd.neg_one_pow]
  simpa only [hterms] using hcor

/-- Signed-volume form of the Corollary (Section 1, lines 173–177): the signed volumes
`signedSimplexVolume A i = Δ_i / n!` satisfy
$\sum_{i=0}^{n+1} (-1)^{i(n+1)} \mathrm{vol}_i = 0$. -/
theorem signedSimplexVolume_alternating_sum_eq_zero {n : ℕ} (A : Fin (n + 2) → (Fin n → ℝ)) :
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i.val * (n + 1)) * signedSimplexVolume A i = 0 := by
  simp only [signedSimplexVolume_def, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul,
    simplex_det_alternating_sum_eq_zero, zero_mul]

end MainTheorems

end Papers.arxiv_2202_05156

end
