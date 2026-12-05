module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rajendra Bhatia and Rajesh Sharma, "Eigenvalues and Diagonal Elements", arXiv:2205.02756
(2022-04-03), https://arxiv.org/abs/2205.02756. Original paper copyright (c) 2022 Rajendra Bhatia
and Rajesh Sharma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Papers.arxiv_2205_02756.Defs

/-!
# Spectral Tools: Splitting, Weyl's Inequality, Cauchy Interlacing, and 3 × 3 Criterion

This module formalizes the diagonal/off-diagonal splitting lemmas, spectral inequalities, and
$3 \times 3$ determinant–eigenvalue criterion used in Rajendra Bhatia and Rajesh Sharma,
*Eigenvalues and Diagonal Elements* (`arXiv:2205.02756`):

- **Diagonal/off-diagonal splitting (`Equation (8)`)**: additive decomposition
  `A = diagPart A + offDiagPart A`, Hermiticity preservation, diagonal vanishing, and preservation
  of `HasNonnegOffDiag` ($\mathcal{P}$) and `HasPureImagOffDiag` ($\mathcal{I}$).
- **Weyl's additive eigenvalue inequalities (`Equation (6)`)**: ascending upper bound
  $\lambda_j(A + B) \le \lambda_j(A) + \lambda_n(B)$, dual lower bound
  $\lambda_j(A) + \lambda_1(B) \le \lambda_j(A + B)$, and specialization to adding a real monotone
  diagonal matrix.
- **Cauchy's interlacing principle (`Equation (7)`)**: $\lambda_j(A) \le \lambda_j(A_r)$ for every
  principal submatrix $A_r$ of $A$, specialized also to leading $r \times r$ principal submatrices.
- **Trace and determinant spectral formulas**: $\mathrm{tr}(A) = \sum \lambda_i(A)$ and
  $\det(A) = \prod \lambda_i(A)$ in terms of `Matrix.IsHermitian.eigenvaluesInc`.
- **Zero-diagonal $3 \times 3$ Hermitian criterion**:
  $\det M_3 = 2 \mathrm{Re}(a_{12} a_{23} \overline{a_{13}})$ and the implication
  $\mathrm{tr}(M_3) = 0 \land \det M_3 \ge 0 \implies \lambda_2(M_3) \le 0$.

## Main declarations

- `diagPart_add_offDiagPart`, `offDiagPart_add_diagPart`, `isHermitian_diagPart`,
  `isHermitian_offDiagPart`, `offDiagPart_apply_self`, `offDiagPart_apply_ne`,
  `HasNonnegOffDiag.offDiagPart`, `HasPureImagOffDiag.offDiagPart`.
- `eigenvaluesInc_add_le` (Equation `(6)`), `le_eigenvaluesInc_add`,
  `eigenvaluesInc_add_diagonal_le`.
- `eigenvaluesInc_le_submatrix` (Equation `(7)`), `eigenvaluesInc_le_leadingSubmatrix`.
- `trace_eq_sum_eigenvaluesInc`, `det_eq_prod_eigenvaluesInc`.
- `det_fin_three_of_isHermitian_zeroDiag`, `eigenvaluesInc_one_le_zero_of_fin_three`,
  `eigenvaluesInc_one_le_zero_of_zeroDiag_fin_three`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02756

open Finset Matrix
open scoped BigOperators Matrix

/-! ### Diagonal/Off-Diagonal Splitting (`Equation (8)`) -/

section Splitting

variable {𝕜 n : Type*} [RCLike 𝕜]

/-- Additive decomposition `A = D + M` into real diagonal and off-diagonal parts. -/
theorem diagPart_add_offDiagPart [DecidableEq n] (A : Matrix n n 𝕜) :
    diagPart A + offDiagPart A = A := by
  rw [offDiagPart_def, add_sub_cancel]

/-- Additive decomposition `A = M + D` into off-diagonal and real diagonal parts. -/
theorem offDiagPart_add_diagPart [DecidableEq n] (A : Matrix n n 𝕜) :
    offDiagPart A + diagPart A = A := by
  rw [offDiagPart_def, sub_add_cancel]

/-- The real diagonal part of a square matrix is Hermitian. -/
theorem isHermitian_diagPart [DecidableEq n] (A : Matrix n n 𝕜) :
    (diagPart A).IsHermitian := by
  rw [diagPart_def]
  exact isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)

/-- The off-diagonal part of a Hermitian matrix is Hermitian. -/
theorem isHermitian_offDiagPart [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    (offDiagPart A).IsHermitian := by
  rw [offDiagPart_def]
  exact hA.sub (isHermitian_diagPart A)

/-- Every diagonal entry of the off-diagonal part of a Hermitian matrix vanishes. -/
@[simp, grind =]
theorem offDiagPart_apply_self [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (i : n) : offDiagPart A i i = 0 := by
  rw [offDiagPart_def, Matrix.sub_apply, diagPart_apply_self, hA.coe_re_apply_self i, sub_self]

/-- Off-diagonal entries are preserved by `offDiagPart`. -/
@[simp, grind =]
theorem offDiagPart_apply_ne [DecidableEq n] (A : Matrix n n 𝕜) {i j : n} (h : i ≠ j) :
    offDiagPart A i j = A i j := by
  simp [offDiagPart_def, h]

/-- Extracting the off-diagonal part preserves nonnegative real off-diagonal entries. -/
theorem HasNonnegOffDiag.offDiagPart [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : HasNonnegOffDiag A) : HasNonnegOffDiag (offDiagPart A) := by
  rw [hasNonnegOffDiag_def] at hA ⊢
  intro i j hij
  rw [offDiagPart_apply_ne A hij]
  exact hA hij

/-- Extracting the off-diagonal part preserves purely imaginary off-diagonal entries. -/
theorem HasPureImagOffDiag.offDiagPart [DecidableEq n] {A : Matrix n n ℂ}
    (hA : HasPureImagOffDiag A) : HasPureImagOffDiag (offDiagPart A) := by
  rw [hasPureImagOffDiag_iff] at hA ⊢
  intro i j hij
  rw [offDiagPart_apply_ne A hij]
  exact hA hij

end Splitting

/-! ### Weyl's Additive Inequalities (`Equation (6)`) -/

section Weyl

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Weyl's inequality (upper bound)** (`Equation (6)`): for any two nonempty Hermitian matrices
`A, B : Matrix n n 𝕜`, $\lambda_j(A + B) \le \lambda_j(A) + \lambda_n(B)$. -/
theorem eigenvaluesInc_add_le [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin (Fintype.card n)) :
    (hA.add hB).eigenvaluesInc j ≤
      hA.eigenvaluesInc j +
        hB.eigenvaluesInc ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  simpa using Matrix.IsHermitian.eigenvaluesInc_add_le hA hB (hA.add hB) j (j := 0) j.isLt

/-- **Weyl's inequality (lower bound)** (`Equation (6)`): for any two nonempty Hermitian matrices
`A, B : Matrix n n 𝕜`, $\lambda_j(A) + \lambda_1(B) \le \lambda_j(A + B)$. -/
theorem le_eigenvaluesInc_add [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j : Fin (Fintype.card n)) :
    hA.eigenvaluesInc j + hB.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      (hA.add hB).eigenvaluesInc j := by
  simpa using Matrix.IsHermitian.le_eigenvaluesInc_add hA hB (hA.add hB)
    j ⟨0, Fintype.card_pos⟩ (Fin.zero_le j)

/-- Adding a real monotone diagonal matrix shifts every ascending eigenvalue up by at most the
largest diagonal entry. -/
theorem eigenvaluesInc_add_diagonal_le {r : ℕ}
    {A : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜} (hA : A.IsHermitian)
    {d : Fin (r + 1) → ℝ} (hd : Monotone d) (j : Fin (Fintype.card (Fin (r + 1)))) :
    (hA.add (isHermitian_diagonal_of_self_adjoint (fun i ↦ (d i : 𝕜)) (by
      ext i; simp))).eigenvaluesInc j ≤
      hA.eigenvaluesInc j + d (Fin.last r) := by
  set D : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  have hweyl := eigenvaluesInc_add_le hA hD j
  have hlast : hD.eigenvaluesInc
      ⟨Fintype.card (Fin (r + 1)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      d (Fin.last r) := by
    rw [hD.eigenvaluesInc_diagonal hd]
    congr 1
    ext; simp [Fin.last]
  rwa [hlast] at hweyl

end Weyl

/-! ### Cauchy's Interlacing Principle (`Equation (7)`) -/

section CauchyInterlacing

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Cauchy's interlacing principle** (`Equation (7)`): for any principal submatrix
`A.submatrix f f` of a Hermitian matrix `A`, $\lambda_j(A) \le \lambda_j(A_r)$. -/
theorem eigenvaluesInc_le_submatrix {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (f : m ↪ n) (j : Fin (Fintype.card m)) :
    hA.eigenvaluesInc (Fin.castLE (Fintype.card_le_of_embedding f) j) ≤
      (hA.submatrix f).eigenvaluesInc j :=
  (Matrix.Interlaces.submatrix hA f).le_eigenvaluesInc j

/-- Cauchy interlacing specialized to the leading `r × r` principal submatrix of a Hermitian matrix
indexed by `Fin n`. -/
theorem eigenvaluesInc_le_leadingSubmatrix {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hr : r ≤ n) (j : Fin r) :
    hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm (Fin.castLE hr j)) ≤
      (hA.submatrix (Fin.castLEEmb hr)).eigenvaluesInc
        (Fin.cast (Fintype.card_fin r).symm j) := by
  have hinter := eigenvaluesInc_le_submatrix hA (Fin.castLEEmb hr)
    (Fin.cast (Fintype.card_fin r).symm j)
  refine le_trans (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext ?_))) hinter
  simp

end CauchyInterlacing

/-! ### Spectral Trace/Determinant Identities and the 3 × 3 Determinant Criterion -/

section FinThreeCriterion

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The trace of a Hermitian matrix equals the sum of its ascending eigenvalues. -/
theorem trace_eq_sum_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.trace = ∑ i : Fin (Fintype.card n), (hA.eigenvaluesInc i : 𝕜) := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp_rw [Matrix.IsHermitian.eigenvalues, ← hA.eigenvaluesInc_rev_eq_eigenvalues₀,
    ← Fin.revPerm_apply]
  exact Equiv.sum_comp
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm.trans Fin.revPerm)
    fun i ↦ (hA.eigenvaluesInc i : 𝕜)

/-- The determinant of a Hermitian matrix equals the product of its ascending eigenvalues. -/
theorem det_eq_prod_eigenvaluesInc {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    A.det = ∏ i : Fin (Fintype.card n), (hA.eigenvaluesInc i : 𝕜) := by
  rw [hA.det_eq_prod_eigenvalues]
  simp_rw [Matrix.IsHermitian.eigenvalues, ← hA.eigenvaluesInc_rev_eq_eigenvalues₀,
    ← Fin.revPerm_apply]
  exact Equiv.prod_comp
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm.trans Fin.revPerm)
    fun i ↦ (hA.eigenvaluesInc i : 𝕜)

/-- For a $3 \times 3$ zero-diagonal Hermitian matrix `M`,
$\det M = 2 \mathrm{Re}(M_{0,1} M_{1,2} \overline{M_{0,2}})$. -/
theorem det_fin_three_of_isHermitian_zeroDiag {M : Matrix (Fin 3) (Fin 3) 𝕜}
    (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0) :
    M.det = ((2 * RCLike.re (M 0 1 * M 1 2 * star (M 0 2)) : ℝ) : 𝕜) := by
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  have h20 : M 2 0 = star (M 0 2) := (hM.apply 2 0).symm
  have h21 : M 2 1 = star (M 1 2) := (hM.apply 2 1).symm
  rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2]
  simp only [zero_mul, mul_zero, sub_zero]
  rw [h10, h20, h21]
  have hconj :
      M 0 2 * star (M 0 1) * star (M 1 2) = star (M 0 1 * M 1 2 * star (M 0 2)) := by
    simp only [star_mul, star_star]
    ring
  rw [zero_add, hconj, RCLike.star_def, RCLike.add_conj]
  push_cast
  ring

/-- If a $3 \times 3$ Hermitian matrix `M` has $\mathrm{tr}(M) = 0$ and $\mathrm{Re}(\det M) \ge 0$,
then its middle eigenvalue satisfies $\lambda_2(M) \le 0$. -/
theorem eigenvaluesInc_one_le_zero_of_fin_three {M : Matrix (Fin 3) (Fin 3) 𝕜}
    (hM : M.IsHermitian) (htr : M.trace = 0) (hdet : 0 ≤ RCLike.re M.det) :
    hM.eigenvaluesInc ⟨1, by decide⟩ ≤ 0 := by
  let l0 : ℝ := hM.eigenvaluesInc ⟨0, by decide⟩
  let l1 : ℝ := hM.eigenvaluesInc ⟨1, by decide⟩
  let l2 : ℝ := hM.eigenvaluesInc ⟨2, by decide⟩
  have hsum : l0 + l1 + l2 = 0 := by
    have htr' := congrArg RCLike.re (trace_eq_sum_eigenvaluesInc hM)
    rw [htr, map_zero, map_sum] at htr'
    simp only [RCLike.ofReal_re] at htr'
    let f : Fin 3 → ℝ := fun i ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm i)
    have hf : ∑ i : Fin (Fintype.card (Fin 3)), hM.eigenvaluesInc i = ∑ i : Fin 3, f i :=
      Equiv.sum_comp (finCongr (Fintype.card_fin 3).symm) hM.eigenvaluesInc
    rw [hf, Fin.sum_univ_three] at htr'
    have hf0 : f 0 = l0 := rfl
    have hf1 : f 1 = l1 := rfl
    have hf2 : f 2 = l2 := rfl
    rw [hf0, hf1, hf2] at htr'
    linarith
  have hprod : RCLike.re M.det = l0 * l1 * l2 := by
    have hd' := congrArg RCLike.re (det_eq_prod_eigenvaluesInc hM)
    have hcast : (∏ i : Fin (Fintype.card (Fin 3)), (hM.eigenvaluesInc i : 𝕜)) =
        ((∏ i : Fin (Fintype.card (Fin 3)), hM.eigenvaluesInc i : ℝ) : 𝕜) := by
      push_cast; rfl
    rw [hcast, RCLike.ofReal_re] at hd'
    let f : Fin 3 → ℝ := fun i ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm i)
    have hf : ∏ i : Fin (Fintype.card (Fin 3)), hM.eigenvaluesInc i = ∏ i : Fin 3, f i :=
      Equiv.prod_comp (finCongr (Fintype.card_fin 3).symm) hM.eigenvaluesInc
    rw [hf, Fin.prod_univ_three] at hd'
    have hf0 : f 0 = l0 := rfl
    have hf1 : f 1 = l1 := rfl
    have hf2 : f 2 = l2 := rfl
    rw [hf0, hf1, hf2] at hd'
    exact hd'
  have h12 : l1 ≤ l2 := hM.eigenvaluesInc_mono (by decide)
  by_contra! hl1_pos
  have hl2_pos : 0 < l2 := lt_of_lt_of_le hl1_pos h12
  have hl0_neg : l0 < 0 := by linarith
  have hprod_neg : l0 * l1 * l2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hl0_neg hl1_pos) hl2_pos
  linarith

/-- If a $3 \times 3$ zero-diagonal Hermitian matrix `M` satisfies
$0 \le \mathrm{Re}(M_{0,1} M_{1,2} \overline{M_{0,2}})$, then $\lambda_2(M) \le 0$. -/
theorem eigenvaluesInc_one_le_zero_of_zeroDiag_fin_three
    {M : Matrix (Fin 3) (Fin 3) 𝕜} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    (hdet : 0 ≤ RCLike.re (M 0 1 * M 1 2 * star (M 0 2))) :
    hM.eigenvaluesInc ⟨1, by decide⟩ ≤ 0 := by
  have htr : M.trace = 0 := by
    rw [Matrix.trace_fin_three, hdiag 0, hdiag 1, hdiag 2, add_zero, add_zero]
  have hdet' : 0 ≤ RCLike.re M.det := by
    rw [det_fin_three_of_isHermitian_zeroDiag hM hdiag, RCLike.ofReal_re]
    linarith
  exact eigenvaluesInc_one_le_zero_of_fin_three hM htr hdet'

end FinThreeCriterion

end Papers.arxiv_2205_02756

end
