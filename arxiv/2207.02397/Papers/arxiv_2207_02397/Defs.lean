module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrthogonalArray.Basic
public import PaperLib.Combinatorics.OrthogonalArray.FactorialDesign
public import PaperLib.Combinatorics.OrthogonalArray.Hadamard
public import PaperLib.Combinatorics.OrthogonalArray.Linear
public import PaperLib.Combinatorics.OrthogonalArray.RaoBound
public import Mathlib.Algebra.IsPrimePow

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Row-Column Factorial Designs, Introductory Bounds, and Abelian Sums

Foundational RCFD equivalence and columnwise-rearrangement invariances, admissibility and Hadamard /
Rao bounds, ternary $I_4(9, 9, 3, 2)$ witness, and abelian `C ⊞ R` theory built on
`OrthogonalArray.{IsRowColFactorialDesign, IsRCFD, ExistsRCFD}` for Fahim Rahim and Nicholas J.
Cavenagh, *Row-column factorial designs with strength at least $2$* (`arXiv:2207.02397`), formalized
under standard Lean axioms.

## Main declarations

Under `namespace Papers.arxiv_2207_02397`:
- `IsRCFDEquiv`, `IsRCFDEquiv.isRCFD_iff`, `RowColFactorialDesign.rearrangeCols`,
  `IsRowColFactorialDesign.isRCFD_rearrangeCols`.
- `IsAdmissibleRCFD`, `ExistsRCFD.isAdmissible`, `IsAdmissibleRCFD.triviality`,
  `existsOA_two_and_three_iff_existsHadamardMatrix`, `ExistsRCFD.degree_le_div_two`,
  `ExistsRCFD.existsHadamardMatrix_of_pred`, `two_mul_le_of_existsOA_three_binary`,
  `isStrengthOA_three_oddWeight_rcfd`, `existsOA_two_pow_pred_three_iff_four_le`,
  `erratum_3strong_bound_counterexample`, `erratum_3strong_parity_counterexample`.
- `RowColFactorialDesign.boxplus`, `isRCFD_boxplus_iff_isRowColFactorialDesign`,
  `ExistsAbelianRCFD`, `ExistsAbelianRCFD.of_field`, `existsRCFD_pow_of_existsOA`,
  `existsAbelianRCFD_pow_of_existsOA`, `RowColFactorialDesign.table1`, `isRCFD_table1`,
  `existsRCFD_four_nine_nine_three_two`.

## Source correspondence

`main.tex` (`lines 97–258, 361–386, 939, 1056, 1195`):
- Section 1 (`lines 97–159`): built on `OrthogonalArray.{cellFiberCount, IsRowColFactorialDesign,
  IsRCFD, ExistsRCFD, rcfdTranspose, ExistsRCFD.symm, existsRCFD_comm}` from
  `PaperLib.Combinatorics.OrthogonalArray.FactorialDesign`; equivalence `IsRCFDEquiv`,
  `IsRCFDEquiv.isRCFD_iff`; Table 1: `RowColFactorialDesign.table1`,
  `isRCFD_table1`, `existsRCFD_four_nine_nine_three_two`.
- Lemmas 1–4 (, , , ,
  `lines 171–235`): `IsAdmissibleRCFD.triviality`, `ExistsRCFD.isAdmissible`,
  `existsOA_two_and_three_iff_existsHadamardMatrix`,
  `existsOA_two_and_three_iff_existsHadamardMatrix_of_four_le`, `ExistsRCFD.rao_bound_two`,
  `ExistsRCFD.degree_le_div_two`, `ExistsRCFD.existsHadamardMatrix_of_pred`,
  `two_mul_le_of_existsOA_three_binary`, `degree_le_div_two_of_existsOA_three_binary`,
  `isStrengthOA_three_oddWeight_rcfd`, `existsOA_two_pow_pred_three_iff_four_le`,
  `erratum_3strong_bound_counterexample`, `erratum_3strong_parity_counterexample`.
- Abelian sums (`lines 237–245`), Lemmas 8–9 (,
  , `lines 363–385`), and rearrangement (`lines 939, 1056, 1195`):
  `RowColFactorialDesign.boxplus`, `isRCFD_boxplus_iff_isRowColFactorialDesign`,
  `ExistsAbelianRCFD`, `ExistsAbelianRCFD.of_field`, `existsRCFD_pow_of_existsOA`,
  `existsAbelianRCFD_pow_of_existsOA`, `RowColFactorialDesign.rearrangeCols`,
  `IsRowColFactorialDesign.isRCFD_rearrangeCols`.

## Formalization Notes

- Lemma 4 (, `lines 232–235`): (1) states $m \le 2^{n - 1}$ for an
  $\mathrm{OA}(m, n, 2, 3)$ instead of Rao's bound $2n \le m$, refuted at $(m, n) = (8, 3)$ in
  `erratum_3strong_bound_counterexample` and repaired in `two_mul_le_of_existsOA_three_binary`;
  (2) omits $n \ge 4$ for the odd-weight parity $\mathrm{OA}(2^{n - 1}, n, 2, 3)$, refuted at
  $n = 3$ in `erratum_3strong_parity_counterexample` and repaired in
  `isStrengthOA_three_oddWeight_rcfd` and `existsOA_two_pow_pred_three_iff_four_le`.
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix

/-! ### Equivalence, transpose, carrier transfer, and columnwise cell rearrangement -/

/-- Equivalence of arrays under global bijections of (a) rows, (b) columns, (c) levels, and
(d) factor positions. -/
def IsRCFDEquiv {R R' C C' α α' : Type*} {k : ℕ}
    (D : R → C → (Fin k → α)) (D' : R' → C' → (Fin k → α')) : Prop :=
  ∃ (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α') (τ : Fin k ≃ Fin k),
    ∀ i' j' c, D' i' j' c = π (D (σR i') (σC j') (τ c))
lemma isRCFDEquiv_def {R R' C C' α α' : Type*} {k : ℕ}
    (D : R → C → (Fin k → α)) (D' : R' → C' → (Fin k → α')) :
    IsRCFDEquiv D D' = ∃ (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α') (τ : Fin k ≃ Fin k),
      ∀ i' j' c, D' i' j' c = π (D (σR i') (σC j') (τ c)) := by rfl
@[simp, grind =] lemma isRCFDEquiv_iff {R R' C C' α α' : Type*} {k : ℕ}
    {D : R → C → (Fin k → α)} {D' : R' → C' → (Fin k → α')} :
    IsRCFDEquiv D D' ↔ ∃ (σR : R' ≃ R) (σC : C' ≃ C) (π : α ≃ α') (τ : Fin k ≃ Fin k),
      ∀ i' j' c, D' i' j' c = π (D (σR i') (σC j') (τ c)) := by rfl

namespace IsRCFDEquiv
/-- Reflexivity of `IsRCFDEquiv`. -/
theorem refl {R C α : Type*} {k : ℕ} (D : R → C → (Fin k → α)) : IsRCFDEquiv D D :=
  ⟨Equiv.refl R, Equiv.refl C, Equiv.refl α, Equiv.refl (Fin k), fun _ _ _ ↦ rfl⟩
/-- Symmetry of `IsRCFDEquiv`. -/
theorem symm {R R' C C' α α' : Type*} {k : ℕ}
    {D : R → C → (Fin k → α)} {D' : R' → C' → (Fin k → α')} (h : IsRCFDEquiv D D') :
    IsRCFDEquiv D' D := by
  obtain ⟨σR, σC, π, τ, hEq⟩ := h
  refine ⟨σR.symm, σC.symm, π.symm, τ.symm, fun i j c ↦ ?_⟩
  have hval := hEq (σR.symm i) (σC.symm j) (τ.symm c)
  rw [σR.apply_symm_apply, σC.apply_symm_apply, τ.apply_symm_apply] at hval
  exact π.eq_symm_apply.mpr hval.symm
end IsRCFDEquiv

/-- Equivalent arrays satisfy `IsRCFD t` simultaneously. -/
theorem IsRCFDEquiv.isRCFD_iff {R R' C C' α α' : Type*} [Fintype R] [Fintype R'] [Fintype C]
    [Fintype C'] [Fintype α] [Fintype α'] {k t : ℕ} {D : R → C → (Fin k → α)}
    {D' : R' → C' → (Fin k → α')} (h : IsRCFDEquiv D D') :
    IsRCFD t D ↔ IsRCFD t D' := by
  obtain ⟨σR, σC, π, τ, hEq⟩ := h
  rw [show D' = fun i' j' c ↦ π (D (σR i') (σC j') (τ c)) from funext₃ hEq, isRCFD_map_equiv_iff]

namespace RowColFactorialDesign
section Rearrange
variable {R C β α : Type*} {k : ℕ}
/-- Columnwise cell rearrangement permuting entries in each column `j` by `σ j : Equiv.Perm R`. -/
def rearrangeCols (D : R → C → β) (σ : C → Equiv.Perm R) : R → C → β := fun i j ↦ D (σ j i) j
lemma rearrangeCols_def (D : R → C → β) (σ : C → Equiv.Perm R) :
    rearrangeCols D σ = fun i j ↦ D (σ j i) j := by rfl
@[simp, grind =] lemma rearrangeCols_apply (D : R → C → β) (σ : C → Equiv.Perm R) (i : R)
    (j : C) : rearrangeCols D σ i j = D (σ j i) j := by rfl
@[simp] theorem cellFiberCount_rearrangeCols
    (D : R → C → (Fin k → α)) (σ : C → Equiv.Perm R) (v : Fin k → α) :
    cellFiberCount (rearrangeCols D σ) v = cellFiberCount D v := by
  rw [cellFiberCount_def, cellFiberCount_def]
  let equiv : R × C ≃ R × C :=
    { toFun := fun p ↦ (σ p.2 p.1, p.2), invFun := fun p ↦ ((σ p.2).symm p.1, p.2)
      left_inv := fun ⟨i, j⟩ ↦ Prod.ext ((σ j).symm_apply_apply i) rfl
      right_inv := fun ⟨i, j⟩ ↦ Prod.ext ((σ j).apply_symm_apply i) rfl }
  exact Nat.card_congr (Equiv.subtypeEquiv equiv fun _ ↦ Iff.rfl)
end Rearrange
end RowColFactorialDesign

open RowColFactorialDesign

/-- Permuting cells within each column preserves each column's `IsStrengthOA t` property. -/
theorem isStrengthOA_col_rearrangeCols_iff
    {R C α : Type*} [Fintype R] [Fintype α] {k t : ℕ}
    (D : R → C → (Fin k → α)) (σ : C → Equiv.Perm R) (j : C) :
    IsStrengthOA t (fun i ↦ rearrangeCols D σ i j) ↔ IsStrengthOA t (fun i ↦ D i j) :=
  isStrengthOA_comp_row_equiv_iff (A := fun i ↦ D i j) (σ j)

section RearrangeInvariance
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k t : ℕ}
/-- Permuting cells within each column preserves `IsRowColFactorialDesign`. -/
theorem isRowColFactorialDesign_rearrangeCols_iff
    (D : R → C → (Fin k → α)) (σ : C → Equiv.Perm R) :
    IsRowColFactorialDesign (rearrangeCols D σ) ↔ IsRowColFactorialDesign D := by
  simp [isRowColFactorialDesign_iff]
/-- Columnwise rearrangement constructor: if `D` is full-factorial with strength-`t` columns and
`rearrangeCols D σ` has strength-`t` rows, then `rearrangeCols D σ` satisfies `IsRCFD t`. -/
theorem IsRowColFactorialDesign.isRCFD_rearrangeCols {D : R → C → (Fin k → α)}
    (hD : IsRowColFactorialDesign D) {σ : C → Equiv.Perm R}
    (hcol : ∀ j : C, IsStrengthOA t (fun i ↦ D i j))
    (hrow : ∀ i : R, IsStrengthOA t (rearrangeCols D σ i)) :
    IsRCFD t (rearrangeCols D σ) :=
  IsRCFD.mk ((isRowColFactorialDesign_rearrangeCols_iff D σ).mpr hD) hrow
    fun j ↦ (isStrengthOA_col_rearrangeCols_iff D σ j).mpr (hcol j)
end RearrangeInvariance

/-! ### Admissibility, Hadamard equivalences, and Rao bounds for strengths `2` and `3` -/

/-- `(k, m, n, q, t)` is admissible when `q ^ k ∣ m * n`, `ExistsOA m k q t`, `ExistsOA n k q t`. -/
def IsAdmissibleRCFD (k m n q t : ℕ) : Prop :=
  q ^ k ∣ m * n ∧ ExistsOA m k q t ∧ ExistsOA n k q t
lemma isAdmissibleRCFD_def (k m n q t : ℕ) :
    IsAdmissibleRCFD k m n q t = (q ^ k ∣ m * n ∧ ExistsOA m k q t ∧ ExistsOA n k q t) := by rfl
@[simp, grind =] lemma isAdmissibleRCFD_iff {k m n q t : ℕ} :
    IsAdmissibleRCFD k m n q t ↔ q ^ k ∣ m * n ∧ ExistsOA m k q t ∧ ExistsOA n k q t := by rfl
namespace IsAdmissibleRCFD
variable {k m n q t : ℕ}
/-- Symmetry of `IsAdmissibleRCFD` in `m` and `n`. -/
theorem symm (h : IsAdmissibleRCFD k m n q t) : IsAdmissibleRCFD k n m q t :=
  ⟨mul_comm m n ▸ h.1, h.2.2, h.2.1⟩
/-- Admissibility implies `0 < m`. -/
theorem pos_rows (h : IsAdmissibleRCFD k m n q t) : 0 < m := h.2.1.pos_left
/-- Admissibility implies `0 < n`. -/
theorem pos_cols (h : IsAdmissibleRCFD k m n q t) : 0 < n := h.2.2.pos_left
/-- Admissibility implies `0 < q`. -/
theorem pos_levels (h : IsAdmissibleRCFD k m n q t) : 0 < q := h.2.1.pos_levels
/-- Necessary divisibility and degree bounds for admissible `(k, m, n, q, t)`. -/
theorem triviality (h : IsAdmissibleRCFD k m n q t) :
    q ^ t ∣ m ∧ q ^ t ∣ n ∧ q ^ k ∣ m * n ∧ t ≤ k :=
  ⟨h.2.1.pow_dvd, h.2.2.pow_dvd, h.1, h.2.1.le_degree⟩
end IsAdmissibleRCFD
namespace ExistsRCFD
/-- Existence of $I_k(m, n, q, t)$ implies admissibility of `(k, m, n, q, t)`. -/
theorem isAdmissible {k m n q t : ℕ} (h : ExistsRCFD k m n q t) : IsAdmissibleRCFD k m n q t := by
  obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  have hFF := hD.isRowColFactorialDesign
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hFF.card_rows_pos
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hFF.card_cols_pos
  exact ⟨by simpa using hFF.pow_dvd_mul, ⟨fun i ↦ D i j₀, hD.col_oa j₀⟩, ⟨D i₀, hD.row_oa i₀⟩⟩
/-- Division-free Bose-Bush / Rao strength-`2` bound `k * (q - 1) + 1 ≤ m` on `m`. -/
theorem rao_bound_two {k m n q : ℕ} (h : ExistsRCFD k m n q 2) : k * (q - 1) + 1 ≤ m :=
  (ExistsRCFD.isAdmissible h).2.1.rao_bound_two
/-- Bose-Bush / Rao strength-`2` degree bound `k ≤ (m - 1) / (q - 1)` when `2 ≤ q`. -/
theorem degree_le_div_two {k m n q : ℕ} (hq : 2 ≤ q) (h : ExistsRCFD k m n q 2) :
    k ≤ (m - 1) / (q - 1) := (ExistsRCFD.isAdmissible h).2.1.degree_le_div_two hq
/-- Extremal binary strength-`2` Hadamard necessity for $I_{m - 1}(m, n, 2, 2)$. -/
theorem existsHadamardMatrix_of_pred {m n : ℕ} (h : ExistsRCFD (m - 1) m n 2 2) :
    4 ≤ m ∧ 4 ∣ m ∧ ExistsHadamardMatrix m :=
  (ExistsRCFD.isAdmissible h).2.1.existsHadamardMatrix_of_pred
end ExistsRCFD

/-- For `1 ≤ m`, $\mathrm{OA}(4m, 4m - 1, 2, 2)$ and $\mathrm{OA}(8m, 4m, 2, 3)$ both exist iff a
Hadamard matrix of order `4 * m` exists. -/
theorem existsOA_two_and_three_iff_existsHadamardMatrix {m : ℕ} (hm : 1 ≤ m) :
    ExistsOA (4 * m) (4 * m - 1) 2 2 ∧ ExistsOA (8 * m) (4 * m) 2 3 ↔
      ExistsHadamardMatrix (4 * m) := by
  rw [← existsHadamardMatrix_four_mul_iff_existsOA_two hm,
    ← existsHadamardMatrix_four_mul_iff_existsOA_three hm, and_self]
/-- Specialization of `existsOA_two_and_three_iff_existsHadamardMatrix` to `4 ≤ m`. -/
theorem existsOA_two_and_three_iff_existsHadamardMatrix_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    ExistsOA (4 * m) (4 * m - 1) 2 2 ∧ ExistsOA (8 * m) (4 * m) 2 3 ↔
      ExistsHadamardMatrix (4 * m) :=
  existsOA_two_and_three_iff_existsHadamardMatrix (by omega)
/-- Rao's binary strength-`3` lower bound `2 * n ≤ m` for $\mathrm{OA}(m, n, 2, 3)$. -/
theorem two_mul_le_of_existsOA_three_binary {m n : ℕ} (h : ExistsOA m n 2 3) : 2 * n ≤ m :=
  h.rao_bound_three_binary
/-- Quotient form `n ≤ m / 2` of Rao's binary strength-`3` bound on $\mathrm{OA}(m, n, 2, 3)$. -/
theorem degree_le_div_two_of_existsOA_three_binary {m n : ℕ} (h : ExistsOA m n 2 3) : n ≤ m / 2 :=
  h.degree_le_div_two_of_binary_three
/-- For `4 ≤ n`, the odd-weight vectors in `Fin n → ZMod 2` form a binary strength-`3` OA. -/
theorem isStrengthOA_three_oddWeight_rcfd {n : ℕ} (hn : 4 ≤ n) :
    IsStrengthOA 3
      (fun (y : {x : Fin n → ZMod 2 // ∑ j : Fin n, x j = 1}) (j : Fin n) ↦ y.1 j) :=
  isStrengthOA_three_oddWeight hn
/-- Exact threshold: $\mathrm{OA}(2^{n - 1}, n, 2, 3)$ exists iff `4 ≤ n`. -/
theorem existsOA_two_pow_pred_three_iff_four_le {n : ℕ} : ExistsOA (2 ^ (n - 1)) n 2 3 ↔ 4 ≤ n :=
  existsOA_two_pow_pred_three_iff
/-- Counterexample to $m \le 2^{n - 1}$ for $\mathrm{OA}(m, n, 2, 3)$ at $(m, n) = (8, 3)$. -/
theorem erratum_3strong_bound_counterexample : ExistsOA 8 3 2 3 ∧ ¬ (8 ≤ 2 ^ (3 - 1)) :=
  ⟨existsOA_pow_self (q := 2) (k := 3) (by decide) le_rfl, by decide⟩
/-- Counterexample to unguarded $\mathrm{OA}(2^{n - 1}, n, 2, 3)$ existence at `n = 3`. -/
theorem erratum_3strong_parity_counterexample : ¬ ExistsOA (2 ^ (3 - 1)) 3 2 3 :=
  not_existsOA_two_pow_pred_three le_rfl

/-! ### Abelian designs (`C ⊞ R`) over additive groups and finite fields -/

namespace RowColFactorialDesign
/-- Outer vector sum `(A ⊞ B) i j c = A i c + B j c` of two row arrays `A` and `B`. -/
def boxplus {R₁ R₂ C α : Type*} [Add α] (A : R₁ → C → α) (B : R₂ → C → α) : R₁ → R₂ → C → α :=
  fun i j c ↦ A i c + B j c
lemma boxplus_def {R₁ R₂ C α : Type*} [Add α] (A : R₁ → C → α) (B : R₂ → C → α) :
    boxplus A B = fun i j c ↦ A i c + B j c := by rfl
@[simp, grind =] lemma boxplus_apply {R₁ R₂ C α : Type*} [Add α]
    (A : R₁ → C → α) (B : R₂ → C → α) (i : R₁) (j : R₂) (c : C) :
    boxplus A B i j c = A i c + B j c := by rfl
end RowColFactorialDesign

section BoxplusGroup
/-- Over a finite additive group `α`, every row `boxplus A B i` inherits strength `t` from `B`. -/
theorem isStrengthOA_row_boxplus {R₁ R₂ C α : Type*} [Fintype R₂] [Fintype C]
    [Fintype α] [AddGroup α] {t : ℕ} {B : R₂ → C → α} (hB : IsStrengthOA t B)
    (A : R₁ → C → α) (i : R₁) : IsStrengthOA t (boxplus A B i) := hB.add_left (A i)
/-- Over a finite additive group `α`, every column of `boxplus A B` inherits strength `t`. -/
theorem isStrengthOA_col_boxplus {R₁ R₂ C α : Type*} [Fintype R₁] [Fintype C]
    [Fintype α] [AddGroup α] {t : ℕ} {A : R₁ → C → α} (hA : IsStrengthOA t A)
    (B : R₂ → C → α) (j : R₂) : IsStrengthOA t (fun i ↦ boxplus A B i j) := hA.add_right (B j)
/-- For strength-`t` orthogonal arrays `A, B`, `boxplus A B` satisfies `IsRCFD t` iff
full-factorial. -/
theorem isRCFD_boxplus_iff_isRowColFactorialDesign
    {R₁ R₂ α : Type*} [Fintype R₁] [Fintype R₂] [Fintype α] [AddGroup α] {k t : ℕ}
    {A : R₁ → Fin k → α} {B : R₂ → Fin k → α}
    (hA : IsStrengthOA t A) (hB : IsStrengthOA t B) :
    IsRCFD t (boxplus A B) ↔ IsRowColFactorialDesign (boxplus A B) :=
  ⟨IsRCFD.isRowColFactorialDesign,
    fun h ↦ IsRCFD.mk h (isStrengthOA_row_boxplus hB A) (isStrengthOA_col_boxplus hA B)⟩
private lemma isRowColFactorialDesign_boxplus_fullFactorialArray
    {R₁ α : Type*} [Fintype R₁] [Nonempty R₁] [Fintype α] [AddGroup α] {k : ℕ}
    (A : R₁ → Fin k → α) :
    IsRowColFactorialDesign (boxplus A (fullFactorialArray (Fin k) α)) := by
  refine isRowColFactorialDesign_iff_exists_pos_forall_cellFiberCount_eq.mpr
    ⟨Fintype.card_pos, Fintype.card R₁, Fintype.card_pos, fun v ↦ ?_⟩
  let equiv : {p : R₁ × (Fin k → α) //
      boxplus A (fullFactorialArray (Fin k) α) p.1 p.2 = v} ≃ R₁ :=
    { toFun := fun x ↦ x.1.1
      invFun := fun i ↦ ⟨(i, fun c ↦ -(A i c) + v c), funext fun c ↦ add_neg_cancel_left _ _⟩
      left_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext <| Prod.ext rfl <| funext fun c ↦
        (eq_neg_add_of_add_eq (congr_fun hx c)).symm
      right_inv := fun _ ↦ rfl }
  rw [cellFiberCount_def, Nat.card_congr equiv, Nat.card_eq_fintype_card]
end BoxplusGroup

/-- Existence of an abelian design $C \boxplus R$ of type $I_k(m, n, q, t)$ over a `Field (Fin q)`
whose zero is `⟨0, hq⟩` and whose arrays `C` and `R` have zero first row. -/
def ExistsAbelianRCFD (k m n q t : ℕ) : Prop :=
  ∃ (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (inst : Field (Fin q))
    (C : Fin m → Fin k → Fin q) (R : Fin n → Fin k → Fin q),
    @Zero.zero (Fin q) inst.toZero = ⟨0, hq⟩ ∧ IsStrengthOA t C ∧ IsStrengthOA t R ∧
      (∀ c, C ⟨0, hm⟩ c = @Zero.zero (Fin q) inst.toZero) ∧
      (∀ c, R ⟨0, hn⟩ c = @Zero.zero (Fin q) inst.toZero) ∧
      IsRCFD t (@boxplus _ _ _ _ inst.toAdd C R)
lemma existsAbelianRCFD_def (k m n q t : ℕ) :
    ExistsAbelianRCFD k m n q t = ∃ (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (inst : Field (Fin q))
      (C : Fin m → Fin k → Fin q) (R : Fin n → Fin k → Fin q),
      @Zero.zero (Fin q) inst.toZero = ⟨0, hq⟩ ∧ IsStrengthOA t C ∧ IsStrengthOA t R ∧
        (∀ c, C ⟨0, hm⟩ c = @Zero.zero (Fin q) inst.toZero) ∧
        (∀ c, R ⟨0, hn⟩ c = @Zero.zero (Fin q) inst.toZero) ∧
        IsRCFD t (@boxplus _ _ _ _ inst.toAdd C R) := by rfl
@[simp, grind =] lemma existsAbelianRCFD_iff {k m n q t : ℕ} :
    ExistsAbelianRCFD k m n q t ↔ ∃ (hm : 0 < m) (hn : 0 < n) (hq : 0 < q) (inst : Field (Fin q))
      (C : Fin m → Fin k → Fin q) (R : Fin n → Fin k → Fin q),
      @Zero.zero (Fin q) inst.toZero = ⟨0, hq⟩ ∧ IsStrengthOA t C ∧ IsStrengthOA t R ∧
        (∀ c, C ⟨0, hm⟩ c = @Zero.zero (Fin q) inst.toZero) ∧
        (∀ c, R ⟨0, hn⟩ c = @Zero.zero (Fin q) inst.toZero) ∧
        IsRCFD t (@boxplus _ _ _ _ inst.toAdd C R) := by rfl

namespace ExistsAbelianRCFD
/-- Every abelian row-column factorial design witnesses `ExistsRCFD k m n q t`. -/
theorem existsRCFD {k m n q t : ℕ} (h : ExistsAbelianRCFD k m n q t) : ExistsRCFD k m n q t := by
  obtain ⟨_, _, _, inst, C, R, _, _, _, _, _, hRCFD⟩ := h
  exact existsRCFD_iff.mpr ⟨@boxplus _ _ _ _ inst.toAdd C R, hRCFD⟩
/-- Symmetry of `ExistsAbelianRCFD` in `m` and `n`. -/
theorem symm {k m n q t : ℕ} (h : ExistsAbelianRCFD k m n q t) : ExistsAbelianRCFD k n m q t := by
  obtain ⟨hm, hn, hq, inst, C, R, hz, hC, hR, hC₀, hR₀, hRCFD⟩ := h
  refine ⟨hn, hm, hq, inst, R, C, hz, hR, hC, hR₀, hC₀, ?_⟩
  have hEq : @boxplus _ _ _ _ inst.toAdd R C =
      rcfdTranspose (@boxplus _ _ _ _ inst.toAdd C R) := by
    funext j i c
    rw [rcfdTranspose_apply, @boxplus_apply _ _ _ _ inst.toAdd,
      @boxplus_apply _ _ _ _ inst.toAdd]
    exact @add_comm (Fin q) inst.toAddCommMagma (R j c) (C i c)
  rw [hEq]; exact hRCFD.transpose
/-- Constructing `ExistsAbelianRCFD k m n q t` from strength-`t` orthogonal arrays `C, R` over any
finite field `F` of cardinality `q` when `boxplus C R` is full-factorial. -/
theorem of_field {F R₁ R₂ : Type*} [Field F] [Fintype F] [Fintype R₁] [Fintype R₂]
    {k m n q t : ℕ} {C : R₁ → Fin k → F} {R : R₂ → Fin k → F} (hC : IsStrengthOA t C)
    (hR : IsStrengthOA t R) (hD : IsRowColFactorialDesign (boxplus C R))
    (hm : Fintype.card R₁ = m) (hn : Fintype.card R₂ = n) (hq : Fintype.card F = q) :
    ExistsAbelianRCFD k m n q t := by
  have hm_pos : 0 < m := hm ▸ hC.card_rows_pos; have hn_pos : 0 < n := hn ▸ hR.card_rows_pos
  have hq_pos : 0 < q := hq ▸ Fintype.card_pos
  let eR₁ : Fin m ≃ R₁ := (Fintype.equivFinOfCardEq hm).symm
  let eR₂ : Fin n ≃ R₂ := (Fintype.equivFinOfCardEq hn).symm
  let i₀ : R₁ := eR₁ ⟨0, hm_pos⟩; let j₀ : R₂ := eR₂ ⟨0, hn_pos⟩
  let C₀ : R₁ → Fin k → F := fun i c ↦ C i c + -C i₀ c
  let R₀ : R₂ → Fin k → F := fun j c ↦ R j c + -R j₀ c
  have hC₀ : IsStrengthOA t C₀ := hC.add_right (fun c ↦ -C i₀ c)
  have hR₀ : IsStrengthOA t R₀ := hR.add_right (fun c ↦ -R j₀ c)
  have hBoxEq : boxplus C₀ R₀ =
      fun i j c ↦ Equiv.addRight (-(C i₀ c + R j₀ c)) (boxplus C R i j c) := by
    funext i j c
    change (C i c + -C i₀ c) + (R j c + -R j₀ c) = (C i c + R j c) + -(C i₀ c + R j₀ c); ring
  have hRCFD₀ : IsRCFD t (boxplus C₀ R₀) := (isRCFD_boxplus_iff_isRowColFactorialDesign hC₀ hR₀).mpr
    (hBoxEq ▸ (isRowColFactorialDesign_isotopism_perm_iff (Equiv.refl R₁) (Equiv.refl R₂)
      (fun c ↦ Equiv.addRight (-(C i₀ c + R j₀ c))) (Equiv.refl (Fin k))).mpr hD)
  let e₀ : F ≃ Fin q := Fintype.equivFinOfCardEq hq
  let e : F ≃ Fin q := e₀.trans (Equiv.swap (e₀ 0) ⟨0, hq_pos⟩)
  let inst : Field (Fin q) := e.symm.field
  let C' : Fin m → Fin k → Fin q := fun i c ↦ e (C₀ (eR₁ i) c)
  let R' : Fin n → Fin k → Fin q := fun j c ↦ e (R₀ (eR₂ j) c)
  refine ⟨hm_pos, hn_pos, hq_pos, inst, C', R', Equiv.swap_apply_left (e₀ 0) ⟨0, hq_pos⟩,
    hC₀.map_equiv eR₁ (Equiv.refl (Fin k)) e, hR₀.map_equiv eR₂ (Equiv.refl (Fin k)) e,
    fun c ↦ by change e (C i₀ c + -C i₀ c) = e 0; rw [add_neg_cancel],
    fun c ↦ by change e (R j₀ c + -R j₀ c) = e 0; rw [add_neg_cancel], ?_⟩
  have hTransEq : @boxplus _ _ _ _ inst.toAdd C' R' =
      fun i j c ↦ e (boxplus C₀ R₀ (eR₁ i) (eR₂ j) c) := by
    funext i j c
    change e (e.symm (e (C₀ (eR₁ i) c)) + e.symm (e (R₀ (eR₂ j) c))) =
      e (C₀ (eR₁ i) c + R₀ (eR₂ j) c)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [hTransEq]; exact hRCFD₀.map_equiv eR₁ eR₂ e (Equiv.refl (Fin k))
end ExistsAbelianRCFD

section FullFactorialRow
/-- If an orthogonal array $\mathrm{OA}(m, k, q, t)$ exists, then $I_k(m, q^k, q, t)$ exists. -/
theorem existsRCFD_pow_of_existsOA {m k q t : ℕ} (h : ExistsOA m k q t) :
    ExistsRCFD k m (q ^ k) q t := by
  have hNeZero : NeZero q := ⟨h.pos_levels.ne'⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.pos_left
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp h.pos_levels
  obtain ⟨C, hC⟩ := h
  have hR : IsStrengthOA t (fullFactorialArray (Fin k) (Fin q)) :=
    isStrengthOA_fullFactorialArray_of_le (Fin k) (Fin q) hC.le_card_cols
  exact ((isRCFD_boxplus_iff_isRowColFactorialDesign hC hR).mpr
    (isRowColFactorialDesign_boxplus_fullFactorialArray C)).existsRCFD_of_card_eq
    (by simp) (by simp) (by simp)
/-- For any prime power `q`, `ExistsOA m k q t` yields `ExistsAbelianRCFD k m (q ^ k) q t`. -/
theorem existsAbelianRCFD_pow_of_existsOA {m k q t : ℕ} (hq : IsPrimePow q)
    (h : ExistsOA m k q t) : ExistsAbelianRCFD k m (q ^ k) q t := by
  obtain ⟨p, e, hp, he, hpe⟩ := hq
  have : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p e; let _ : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne', hpe]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp h.pos_left
  obtain ⟨C, hC⟩ := (existsOA_iff_of_card_eq (Fintype.card_fin m) (Fintype.card_fin k) hcardF).mp h
  have hR : IsStrengthOA t (fullFactorialArray (Fin k) F) :=
    isStrengthOA_fullFactorialArray_of_le (Fin k) F (by simpa using h.le_degree)
  exact ExistsAbelianRCFD.of_field hC hR (isRowColFactorialDesign_boxplus_fullFactorialArray C)
    (Fintype.card_fin m) (by simp [hcardF]) hcardF
end FullFactorialRow

/-! ### Explicit `9 × 9` ternary strength-`2` witness (`I_4(9, 9, 3, 2)`) -/

namespace RowColFactorialDesign
/-- The `9 × 9` ternary array of length-`4` vectors where for `i = 3 a₁ + a₀` and `j = 3 b₁ + b₀`
in `Fin 9` the cell entry in `Fin 4 → Fin 3` is
`(a₁ + b₀, a₀ + b₁, 2 a₁ + a₀ + b₁ + b₀, a₁ + a₀ + 2 b₁ + b₀)`. -/
def table1 (i j : Fin 9) : Fin 4 → Fin 3 :=
  let a₁ : Fin 3 := ⟨i.val / 3, by omega⟩; let a₀ : Fin 3 := ⟨i.val % 3, by omega⟩
  let b₁ : Fin 3 := ⟨j.val / 3, by omega⟩; let b₀ : Fin 3 := ⟨j.val % 3, by omega⟩
  fun | 0 => a₁ + b₀ | 1 => a₀ + b₁ | 2 => 2 * a₁ + a₀ + b₁ + b₀ | 3 => a₁ + a₀ + 2 * b₁ + b₀
lemma table1_def : table1 = fun (i j : Fin 9) ↦
    let a₁ : Fin 3 := ⟨i.val / 3, by omega⟩; let a₀ : Fin 3 := ⟨i.val % 3, by omega⟩
    let b₁ : Fin 3 := ⟨j.val / 3, by omega⟩; let b₀ : Fin 3 := ⟨j.val % 3, by omega⟩
    fun | 0 => a₁ + b₀ | 1 => a₀ + b₁ | 2 => 2 * a₁ + a₀ + b₁ + b₀
        | 3 => a₁ + a₀ + 2 * b₁ + b₀ := by rfl
private lemma table1_eq_boxplus : table1 = boxplus (fun i ↦ table1 i 0) (table1 0) := by
  have hcoord : ∀ c : Fin 4, ∀ p : Fin 9 × Fin 9,
      table1 p.1 p.2 c = table1 p.1 0 c + table1 0 p.2 c := by intro c; fin_cases c <;> decide
  funext i j c; exact hcoord c (i, j)
private def invTable1 (v : Fin 4 → Fin 3) : Fin 9 × Fin 9 :=
  let a₁ : Fin 3 := v 2 - v 0 - v 1; let b₀ : Fin 3 := v 0 - a₁
  let b₁ : Fin 3 := v 3 - v 0 - v 1; let a₀ : Fin 3 := v 1 - b₁
  (⟨3 * a₁.val + a₀.val, by omega⟩, ⟨3 * b₁.val + b₀.val, by omega⟩)
private lemma leftInverse_invTable1 :
    Function.LeftInverse invTable1 (fun p : Fin 9 × Fin 9 ↦ table1 p.1 p.2) := by
  intro p; revert p; decide
private lemma isStrengthOA_two_of_pair_inj {A : Fin 9 → Fin 4 → Fin 3}
    (hinj : ∀ c₁ c₂ : Fin 4, c₁ ≠ c₂ →
      Function.Injective (fun i : Fin 9 ↦ (A i c₁, A i c₂))) : IsStrengthOA 2 A := by
  refine isStrengthOA_iff.mpr ⟨by decide, by decide, by decide, fun e w ↦ ?_⟩
  have hbij : Function.Bijective (fun i : Fin 9 ↦ (A i (e 0), A i (e 1))) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj (e 0) (e 1) (e.injective.ne (by decide)), by decide⟩
  obtain ⟨i₀, hi₀, huniq⟩ := hbij.existsUnique (w 0, w 1)
  have hne : Nonempty {i : Fin 9 // ∀ j : Fin 2, A i (e j) = w j} :=
    ⟨⟨i₀, Fin.forall_fin_two.mpr (Prod.mk.inj hi₀)⟩⟩
  have hsub : Subsingleton {i : Fin 9 // ∀ j : Fin 2, A i (e j) = w j} :=
    ⟨fun ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ ↦ Subtype.ext <|
      (huniq i₁ (Prod.ext (h₁ 0) (h₁ 1))).trans (huniq i₂ (Prod.ext (h₂ 0) (h₂ 1))).symm⟩
  rw [subtupleFiberCount_def, Nat.card_unique]; decide
private lemma isStrengthOA_table1_col0 : IsStrengthOA 2 (fun i ↦ table1 i 0) :=
  isStrengthOA_two_of_pair_inj fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂; all_goals first | exact (hne rfl).elim | decide
private lemma isStrengthOA_table1_row0 : IsStrengthOA 2 (table1 0) :=
  isStrengthOA_two_of_pair_inj fun c₁ c₂ hne ↦ by
    fin_cases c₁ <;> fin_cases c₂; all_goals first | exact (hne rfl).elim | decide
private lemma isRowColFactorialDesign_table1 : IsRowColFactorialDesign table1 :=
  isRowColFactorialDesign_of_bijective
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨leftInverse_invTable1.injective, by decide⟩)
end RowColFactorialDesign

/-- The `9 × 9` ternary array `RowColFactorialDesign.table1` is a strength-`2` design of type
$I_4(9, 9, 3, 2)$. -/
theorem isRCFD_table1 : IsRCFD 2 table1 := by
  have hD := RowColFactorialDesign.isRowColFactorialDesign_table1
  rw [RowColFactorialDesign.table1_eq_boxplus] at hD ⊢
  exact (isRCFD_boxplus_iff_isRowColFactorialDesign
    RowColFactorialDesign.isStrengthOA_table1_col0
    RowColFactorialDesign.isStrengthOA_table1_row0).mpr hD
/-- Explicit parameter existence `ExistsRCFD 4 9 9 3 2`. -/
theorem existsRCFD_four_nine_nine_three_two : ExistsRCFD 4 9 9 3 2 :=
  existsRCFD_iff.mpr ⟨table1, isRCFD_table1⟩

end Papers.arxiv_2207_02397
