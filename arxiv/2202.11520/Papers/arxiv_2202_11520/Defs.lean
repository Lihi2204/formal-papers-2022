module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruściński, Gen Kimura, Hiromichi
   Ohno, Tanmay Singal, "Bounding the Frobenius norm of a q-deformed commutator",
   arXiv:2202.11520, https://arxiv.org/abs/2202.11520, DOI:
   https://doi.org/10.1016/j.laa.2022.03.021. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Vec

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Foundational Definitions for Bounding the Frobenius Norm of a $q$-Deformed Commutator

Core matrix-analytic definitions and identities for Chruściński, Kimura, Ohno, and Singal,
*Bounding the Frobenius norm of a $q$-deformed commutator* (`arXiv:2202.11520`,
`arxiv.tex`): the $q$-deformed commutator `[A, B]_q`, the Ky Fan
`(2),2` norm `‖A‖_{(2),2}`, the optimal Frobenius commutator constant `c(n)`, and the Kronecker
vectorization operator `M_A = 1 ⊗ₖ A - q • (Aᵀ ⊗ₖ 1)`.

## Main declarations

- `qCommutator`, `qCommutator_def`, `trace_qCommutator`, `qCommutator_conjTranspose`,
  `qCommutator_star_unitary_conj`, `frobenius_norm_qCommutator_star_unitary_conj`,
  `frobenius_norm_sq_qCommutator_le_of_star_unitary_conj`, `qCommutator_reindex`,
  `frobenius_norm_reindex`.
- `frobenius_norm_eq_sqrt_trace_mul_conjTranspose_re`, `l2_opNorm_eq_singularValues_zero`,
  `frobenius_norm_eq_sqrt_sum_sq_singularValues`, `kyFanTwoTwoNorm`, `sq_kyFanTwoTwoNorm`,
  `kyFanTwoTwoNorm_star_unitary_conj`, `kyFanTwoTwoNorm_reindex`,
  `l2_opNorm_le_kyFanTwoTwoNorm`, `kyFanTwoTwoNorm_le_frobenius_norm`,
  `kyFanTwoTwoNorm_eq_frobenius_norm_of_card_le_two`,
  `norm_sq_add_ite_le_sq_kyFanTwoTwoNorm_diagonal`,
  `sq_kyFanTwoTwoNorm_diagonal_of_support_pair`.
- `qCommutatorRatioSet`, `qCommutatorOptimalBound`, `frobenius_norm_qCommutator_le_add_abs`,
  `bddAbove_qCommutatorRatioSet`, `frobenius_norm_sq_qCommutator_le_optimalBound`,
  `qCommutatorOptimalBound_le_iff`, `qCommutatorOptimalBound_congr_equiv`.
- `qCommutatorKronecker`, `qCommutatorKronecker_zero`, `vec_qCommutator_eq_mulVec`,
  `norm_sq_toLp_vec_eq_frobenius_norm_sq`, `norm_toLp_vec_eq_frobenius_norm`,
  `forall_frobenius_norm_sq_qCommutator_le_iff_l2_opNorm_sq_le`,
  `forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le`.

## Source correspondence

-  (ll. 146–149): `qCommutator`, `qCommutator_zero_param`, `qCommutator_one_param`,
  `qCommutator_neg_one_param`.
- Notation & norm hierarchy (ll. 142, 215–217):
  `frobenius_norm_eq_sqrt_trace_mul_conjTranspose_re`, `l2_opNorm_eq_singularValues_zero`,
  `frobenius_norm_eq_sqrt_sum_sq_singularValues`, `kyFanTwoTwoNorm`,
  `l2_opNorm_le_kyFanTwoTwoNorm`, `kyFanTwoTwoNorm_le_frobenius_norm`,
  `norm_sq_add_ite_le_sq_kyFanTwoTwoNorm_diagonal`.
- ,  (ll. 151–157): `qCommutatorRatioSet`,
  `qCommutatorOptimalBound`, `frobenius_norm_sq_qCommutator_le_optimalBound`,
  `qCommutatorOptimalBound_le_iff`.
- , , , ,
   (ll. 380–400): `qCommutatorKronecker`, `qCommutatorKronecker_zero`,
  `vec_qCommutator_eq_mulVec`, `norm_sq_toLp_vec_eq_frobenius_norm_sq`,
  `forall_frobenius_norm_sq_qCommutator_le_iff_l2_opNorm_sq_le`,
  `forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11520

open Matrix
open scoped ComplexConjugate InnerProductSpace Matrix

/-! ### 1. The $q$-Deformed Commutator -/

section QCommutatorAlgebra
variable {ι : Type*} [Fintype ι]

/-- For $q \in \mathbb{R}$ and $A, B \in M_\iota(\mathbb{C})$, the $q$-deformed commutator is
$[A, B]_q = A B - q B A$. -/
def qCommutator (q : ℝ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ := A * B - (q : ℂ) • (B * A)

theorem qCommutator_def (q : ℝ) (A B : Matrix ι ι ℂ) :
    qCommutator q A B = A * B - (q : ℂ) • (B * A) := by rfl

@[simp] theorem qCommutator_apply (q : ℝ) (A B : Matrix ι ι ℂ) (i j : ι) :
    qCommutator q A B i j = (A * B) i j - (q : ℂ) * (B * A) i j := by simp [qCommutator_def]
@[simp] theorem qCommutator_zero_left (q : ℝ) (B : Matrix ι ι ℂ) :
    qCommutator q 0 B = 0 := by simp [qCommutator_def]
@[simp] theorem qCommutator_zero_right (q : ℝ) (A : Matrix ι ι ℂ) :
    qCommutator q A 0 = 0 := by simp [qCommutator_def]

/-- At $q = 0$, $[A, B]_0 = A B$. -/
@[simp] theorem qCommutator_zero_param (A B : Matrix ι ι ℂ) :
    qCommutator 0 A B = A * B := by simp [qCommutator_def]
/-- At $q = 1$, $[A, B]_1 = A B - B A$ is the ordinary matrix commutator. -/
@[simp] theorem qCommutator_one_param (A B : Matrix ι ι ℂ) :
    qCommutator 1 A B = A * B - B * A := by simp [qCommutator_def]
/-- At $q = -1$, $[A, B]_{-1} = A B + B A$ is the matrix anti-commutator. -/
@[simp] theorem qCommutator_neg_one_param (A B : Matrix ι ι ℂ) :
    qCommutator (-1) A B = A * B + B * A := by simp [qCommutator_def]

/-- Left additivity of `qCommutator`: $[A_1 + A_2, B]_q = [A_1, B]_q + [A_2, B]_q$. -/
theorem qCommutator_add_left (q : ℝ) (A₁ A₂ B : Matrix ι ι ℂ) :
    qCommutator q (A₁ + A₂) B = qCommutator q A₁ B + qCommutator q A₂ B := by
  simp only [qCommutator_def, add_mul, mul_add, smul_add]; abel

/-- Right additivity of `qCommutator`: $[A, B_1 + B_2]_q = [A, B_1]_q + [A, B_2]_q$. -/
theorem qCommutator_add_right (q : ℝ) (A B₁ B₂ : Matrix ι ι ℂ) :
    qCommutator q A (B₁ + B₂) = qCommutator q A B₁ + qCommutator q A B₂ := by
  simp only [qCommutator_def, mul_add, add_mul, smul_add]; abel

@[simp] theorem qCommutator_neg_left (q : ℝ) (A B : Matrix ι ι ℂ) :
    qCommutator q (-A) B = -qCommutator q A B := by
  simp only [qCommutator_def, neg_mul, mul_neg, smul_neg]; abel
@[simp] theorem qCommutator_neg_right (q : ℝ) (A B : Matrix ι ι ℂ) :
    qCommutator q A (-B) = -qCommutator q A B := by
  simp only [qCommutator_def, mul_neg, neg_mul, smul_neg]; abel

/-- Left subtraction identity for `qCommutator`:
$[A_1 - A_2, B]_q = [A_1, B]_q - [A_2, B]_q$. -/
theorem qCommutator_sub_left (q : ℝ) (A₁ A₂ B : Matrix ι ι ℂ) :
    qCommutator q (A₁ - A₂) B = qCommutator q A₁ B - qCommutator q A₂ B := by
  rw [sub_eq_add_neg, qCommutator_add_left, qCommutator_neg_left, ← sub_eq_add_neg]

/-- Right subtraction identity for `qCommutator`:
$[A, B_1 - B_2]_q = [A, B_1]_q - [A, B_2]_q$. -/
theorem qCommutator_sub_right (q : ℝ) (A B₁ B₂ : Matrix ι ι ℂ) :
    qCommutator q A (B₁ - B₂) = qCommutator q A B₁ - qCommutator q A B₂ := by
  rw [sub_eq_add_neg, qCommutator_add_right, qCommutator_neg_right, ← sub_eq_add_neg]

/-- Complex scalar homogeneity of `qCommutator` in the first argument:
$[c \cdot A, B]_q = c \cdot [A, B]_q$. -/
theorem qCommutator_smul_left (q : ℝ) (c : ℂ) (A B : Matrix ι ι ℂ) :
    qCommutator q (c • A) B = c • qCommutator q A B := by
  rw [qCommutator_def, qCommutator_def, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_comm (q : ℂ) c]

/-- Complex scalar homogeneity of `qCommutator` in the second argument:
$[A, c \cdot B]_q = c \cdot [A, B]_q$. -/
theorem qCommutator_smul_right (q : ℝ) (c : ℂ) (A B : Matrix ι ι ℂ) :
    qCommutator q A (c • B) = c • qCommutator q A B := by
  rw [qCommutator_def, qCommutator_def, mul_smul_comm, smul_mul_assoc, smul_sub,
    smul_comm (q : ℂ) c]

/-- For commuting matrices $A$ and $B$, $[A, B]_q = (1 - q) A B$. -/
theorem qCommutator_of_commute (q : ℝ) {A B : Matrix ι ι ℂ} (h : Commute A B) :
    qCommutator q A B = (1 - (q : ℂ)) • (A * B) := by
  rw [qCommutator_def, h.symm.eq, sub_smul, one_smul]
/-- Self-$q$-commutator identity $[A, A]_q = (1 - q) A^2$. -/
theorem qCommutator_self (q : ℝ) (A : Matrix ι ι ℂ) :
    qCommutator q A A = (1 - (q : ℂ)) • (A * A) := qCommutator_of_commute q (Commute.refl A)
/-- Trace of the $q$-deformed commutator: $\mathrm{tr}([A, B]_q) = (1 - q)\, \mathrm{tr}(A B)$. -/
theorem trace_qCommutator (q : ℝ) (A B : Matrix ι ι ℂ) :
    (qCommutator q A B).trace = (1 - (q : ℂ)) * (A * B).trace := by
  rw [qCommutator_def, trace_sub, trace_smul, trace_mul_comm B A, smul_eq_mul, sub_mul, one_mul]
/-- Conjugate transpose of `qCommutator`: $([A, B]_q)^H = [B^H, A^H]_q$. -/
theorem qCommutator_conjTranspose (q : ℝ) (A B : Matrix ι ι ℂ) :
    (qCommutator q A B)ᴴ = qCommutator q Bᴴ Aᴴ := by
  rw [qCommutator_def, qCommutator_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul,
    conjTranspose_mul, Complex.star_def, Complex.conj_ofReal]
/-- Transpose of `qCommutator`: $([A, B]_q)^T = [B^T, A^T]_q$. -/
theorem qCommutator_transpose (q : ℝ) (A B : Matrix ι ι ℂ) :
    (qCommutator q A B)ᵀ = qCommutator q Bᵀ Aᵀ := by
  rw [qCommutator_def, qCommutator_def, transpose_sub, transpose_mul, transpose_smul, transpose_mul]
end QCommutatorAlgebra

section QCommutatorReindexAndFrobenius
open scoped Matrix.Norms.Frobenius

/-- Reindexing rows and columns along an equivalence commutes with `qCommutator`. -/
theorem qCommutator_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (q : ℝ) (A B : Matrix ι ι ℂ) :
    reindex e e (qCommutator q A B) = qCommutator q (reindex e e A) (reindex e e B) := by
  ext i j; simp only [qCommutator_apply, reindex_apply, submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp e.symm (fun k ↦ A (e.symm i) k * B k (e.symm j)),
    ← Equiv.sum_comp e.symm (fun k ↦ B (e.symm i) k * A k (e.symm j))]

/-- Reindexing rows and columns along an equivalence preserves the Frobenius norm. -/
theorem frobenius_norm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : ‖reindex e e A‖ = ‖A‖ := by
  rw [frobenius_norm_def, frobenius_norm_def]; congr 1
  refine Equiv.sum_comp e.symm (fun i ↦ ∑ j : κ, ‖A i (e.symm j)‖ ^ (2 : ℝ)) |>.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e.symm (fun j ↦ ‖A i j‖ ^ (2 : ℝ))

/-- Conjugate transposition reverses and preserves the Frobenius norm of `qCommutator`. -/
theorem frobenius_norm_qCommutator_conjTranspose {ι : Type*} [Fintype ι]
    (q : ℝ) (A B : Matrix ι ι ℂ) : ‖qCommutator q Bᴴ Aᴴ‖ = ‖qCommutator q A B‖ := by
  rw [← qCommutator_conjTranspose, frobenius_norm_conjTranspose]
end QCommutatorReindexAndFrobenius

section QCommutatorUnitary
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unitary similarity `X ↦ star U * X * U` commutes with `qCommutator`. -/
theorem qCommutator_star_unitary_conj (q : ℝ) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A B : Matrix ι ι ℂ) :
    qCommutator q (star U * A * U) (star U * B * U) = star U * qCommutator q A B * U := by
  have hU_mul : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have hprod (X Y : Matrix ι ι ℂ) : (star U * X * U) * (star U * Y * U) = star U * (X * Y) * U := by
    calc (star U * X * U) * (star U * Y * U) = star U * X * (U * star U) * Y * U := by
          simp only [Matrix.mul_assoc]
      _ = star U * (X * Y) * U := by rw [hU_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [qCommutator_def, qCommutator_def, hprod A B, hprod B A, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc]

/-- Unitary conjugation `X ↦ U * X * Uᴴ` commutes with `qCommutator`. -/
theorem qCommutator_unitary_conj (q : ℝ) (U : unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    qCommutator q ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
        ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * qCommutator q A B * (U : Matrix ι ι ℂ)ᴴ := by
  simpa only [Unitary.coe_star, star_star, star_eq_conjTranspose, conjTranspose_conjTranspose]
    using qCommutator_star_unitary_conj q (star U).2 A B

/-- Unitary similarity `X ↦ star U * X * U` preserves the Frobenius norm of `qCommutator`. -/
theorem frobenius_norm_qCommutator_star_unitary_conj (q : ℝ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    ‖qCommutator q (star U * A * U) (star U * B * U)‖ = ‖qCommutator q A B‖ := by
  rw [qCommutator_star_unitary_conj q hU A B]; let U' : unitaryGroup ι ℂ := ⟨U, hU⟩
  simpa only [U', Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using
    frobenius_norm_unitary_conj (star U') (qCommutator q A B)

/-- Unitary similarity `X ↦ star U * X * U` preserves the squared Frobenius norm of
`qCommutator`. -/
theorem frobenius_norm_sq_qCommutator_star_unitary_conj (q : ℝ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (A B : Matrix ι ι ℂ) :
    ‖qCommutator q (star U * A * U) (star U * B * U)‖ ^ 2 = ‖qCommutator q A B‖ ^ 2 := by
  rw [frobenius_norm_qCommutator_star_unitary_conj q hU A B]

/-- Unitary conjugation `X ↦ U * X * Uᴴ` preserves the Frobenius norm of `qCommutator`. -/
theorem frobenius_norm_qCommutator_unitary_conj (q : ℝ) (U : unitaryGroup ι ℂ)
    (A B : Matrix ι ι ℂ) :
    ‖qCommutator q ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ)
        ((U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)ᴴ)‖ = ‖qCommutator q A B‖ := by
  rw [qCommutator_unitary_conj, frobenius_norm_unitary_conj]

/-- Reduction of the squared Frobenius $q$-commutator bound by unitary similarity
`X ↦ star U * X * U`. -/
theorem frobenius_norm_sq_qCommutator_le_of_star_unitary_conj {q c : ℝ} {U A B : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ)
    (h : ‖qCommutator q (star U * A * U) (star U * B * U)‖ ^ 2 ≤
      c * ‖star U * A * U‖ ^ 2 * ‖star U * B * U‖ ^ 2) :
    ‖qCommutator q A B‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  have hcomm := frobenius_norm_sq_qCommutator_star_unitary_conj q hU A B
  have hfA : ‖star U * A * U‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [star_eq_conjTranspose]; exact frobenius_norm_sq_conj_unitary U A hU
  have hfB : ‖star U * B * U‖ ^ 2 = ‖B‖ ^ 2 := by
    rw [star_eq_conjTranspose]; exact frobenius_norm_sq_conj_unitary U B hU
  rwa [hcomm, hfA, hfB] at h
end QCommutatorUnitary

/-! ### 2. Matrix Norms and the Ky Fan $(2),2$ Norm -/

section FrobeniusNormTrace
open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, the Frobenius norm of a complex square matrix equals
`√((A * Aᴴ).trace.re)`. -/
theorem frobenius_norm_eq_sqrt_trace_mul_conjTranspose_re {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) : ‖A‖ = √((A * Aᴴ).trace.re) := by
  have hsq : ((‖A‖ ^ 2 : ℝ) : ℂ) = (A * Aᴴ).trace := by
    rw [← trace_mul_comm Aᴴ A, ← frobenius_inner_eq_trace_conjTranspose_mul,
      inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hre : ‖A‖ ^ 2 = (A * Aᴴ).trace.re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re hsq
  rw [← hre, Real.sqrt_sq (norm_nonneg A)]
end FrobeniusNormTrace

section KyFanTwoTwoNorm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For $A \in M_\iota(\mathbb{C})$, the Ky Fan $(2),2$ norm $\|A\|_{(2),2} =
\sqrt{s_0(A)^2 + s_1(A)^2}$ is the Euclidean norm of its two largest singular values. -/
noncomputable def kyFanTwoTwoNorm (A : Matrix ι ι ℂ) : ℝ :=
  √((toEuclideanLin A).singularValues 0 ^ 2 + (toEuclideanLin A).singularValues 1 ^ 2)

theorem kyFanTwoTwoNorm_def (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm A =
      √((toEuclideanLin A).singularValues 0 ^ 2 + (toEuclideanLin A).singularValues 1 ^ 2) := by
  rfl

/-- `kyFanTwoTwoNorm` is nonnegative for every complex square matrix. -/
theorem kyFanTwoTwoNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ kyFanTwoTwoNorm A := Real.sqrt_nonneg _

/-- Squared Ky Fan $(2),2$ norm as the sum of the squares of the two largest singular values. -/
theorem sq_kyFanTwoTwoNorm (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm A ^ 2 =
      (toEuclideanLin A).singularValues 0 ^ 2 + (toEuclideanLin A).singularValues 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem kyFanTwoTwoNorm_zero : kyFanTwoTwoNorm (0 : Matrix ι ι ℂ) = 0 := by
  simp [kyFanTwoTwoNorm_def]

/-- `kyFanTwoTwoNorm A` vanishes if and only if `A = 0`. -/
@[simp] theorem kyFanTwoTwoNorm_eq_zero_iff {A : Matrix ι ι ℂ} :
    kyFanTwoTwoNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ kyFanTwoTwoNorm_zero⟩
  have hsq : (toEuclideanLin A).singularValues 0 ^ 2 +
      (toEuclideanLin A).singularValues 1 ^ 2 = 0 := by simpa [h] using (sq_kyFanTwoTwoNorm A).symm
  have hs0 : (toEuclideanLin A).singularValues 0 = 0 := sq_eq_zero_iff.mp
    (le_antisymm (by linarith [sq_nonneg ((toEuclideanLin A).singularValues 1)]) (sq_nonneg _))
  have hall : (toEuclideanLin A).singularValues = 0 := by
    ext k
    exact le_antisymm (((toEuclideanLin A).singularValues_antitone (Nat.zero_le k)).trans_eq hs0)
      ((toEuclideanLin A).singularValues_nonneg k)
  exact toEuclideanLin.map_eq_zero_iff.mp ((toEuclideanLin A).singularValues_eq_zero_iff.mp hall)

/-- Absolute homogeneity of `kyFanTwoTwoNorm` under complex scalar multiplication. -/
theorem kyFanTwoTwoNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm (c • A) = ‖c‖ * kyFanTwoTwoNorm A := by
  rw [kyFanTwoTwoNorm_def, kyFanTwoTwoNorm_def, map_smul, LinearMap.singularValues_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hfactor : (‖c‖ * (toEuclideanLin A).singularValues 0) ^ 2 +
      (‖c‖ * (toEuclideanLin A).singularValues 1) ^ 2 =
      ‖c‖ ^ 2 * ((toEuclideanLin A).singularValues 0 ^ 2 +
        (toEuclideanLin A).singularValues 1 ^ 2) := by ring
  rw [hfactor, Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

@[simp] theorem kyFanTwoTwoNorm_neg (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm (-A) = kyFanTwoTwoNorm A := by simpa using kyFanTwoTwoNorm_smul (-1 : ℂ) A
@[simp] theorem kyFanTwoTwoNorm_conjTranspose (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm Aᴴ = kyFanTwoTwoNorm A := by
  rw [kyFanTwoTwoNorm_def, kyFanTwoTwoNorm_def, toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]
/-- Left multiplication by a unitary matrix preserves `kyFanTwoTwoNorm`. -/
theorem kyFanTwoTwoNorm_unitary_mul (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm ((U : Matrix ι ι ℂ) * A) = kyFanTwoTwoNorm A := by
  rw [kyFanTwoTwoNorm_def, kyFanTwoTwoNorm_def, singularValues_toEuclideanLin_unitary_mul]

/-- Right multiplication by a unitary matrix preserves `kyFanTwoTwoNorm`. -/
theorem kyFanTwoTwoNorm_mul_unitary (A : Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) :
    kyFanTwoTwoNorm (A * (U : Matrix ι ι ℂ)) = kyFanTwoTwoNorm A := by
  rw [kyFanTwoTwoNorm_def, kyFanTwoTwoNorm_def, singularValues_toEuclideanLin_mul_unitary]

/-- Unitary similarity `A ↦ star U * A * U` preserves `kyFanTwoTwoNorm`. -/
theorem kyFanTwoTwoNorm_star_unitary_conj {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : kyFanTwoTwoNorm (star U * A * U) = kyFanTwoTwoNorm A :=
  let U' : unitaryGroup ι ℂ := ⟨U, hU⟩
  (kyFanTwoTwoNorm_mul_unitary (star U * A) U').trans (kyFanTwoTwoNorm_unitary_mul (star U') A)

/-- Unitary conjugation `A ↦ U * A * Uᴴ` preserves `kyFanTwoTwoNorm`. -/
theorem kyFanTwoTwoNorm_unitary_conj (U : unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm ((U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)ᴴ) = kyFanTwoTwoNorm A :=
  (kyFanTwoTwoNorm_mul_unitary _ (star U)).trans (kyFanTwoTwoNorm_unitary_mul U A)

private lemma singularValues_toEuclideanLin_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    (toEuclideanLin (reindex e e A)).singularValues = (toEuclideanLin A).singularValues := by
  let W : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
    { toFun := fun x ↦ WithLp.toLp 2 (x.ofLp ∘ e.symm)
      invFun := fun y ↦ WithLp.toLp 2 (y.ofLp ∘ e)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext k; simp
      map_add' := fun x y ↦ by ext k; simp
      map_smul' := fun c x ↦ by ext k; simp
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp e.symm (fun i ↦ ‖x.ofLp i‖ ^ 2) }
  have hconj : toEuclideanLin (reindex e e A) =
      (W : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ κ) ∘ₗ
        toEuclideanLin A ∘ₗ (W.symm : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι) := by
    ext x k; change ((reindex e e A) *ᵥ x.ofLp) k = (A *ᵥ (x.ofLp ∘ e)) (e.symm k)
    simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply]
    simpa only [Equiv.apply_symm_apply] using
      Equiv.sum_comp e.symm (fun i ↦ A (e.symm k) i * x.ofLp (e i))
  rw [hconj, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

/-- Reindexing rows and columns along an equivalence preserves `kyFanTwoTwoNorm`. -/
theorem kyFanTwoTwoNorm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) : kyFanTwoTwoNorm (reindex e e A) = kyFanTwoTwoNorm A := by
  rw [kyFanTwoTwoNorm_def, kyFanTwoTwoNorm_def, singularValues_toEuclideanLin_reindex]

/-- The matrix `L2Operator` norm equals the largest singular value:
`‖A‖_op = (toEuclideanLin A).singularValues 0`. -/
theorem l2_opNorm_eq_singularValues_zero (A : Matrix ι ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) instL2OpNormedAddCommGroup.toNorm A =
      (toEuclideanLin A).singularValues 0 := by
  have hcoe : toEuclideanCLM (n := ι) (𝕜 := ℂ) A =
      LinearMap.toContinuousLinearMap (toEuclideanLin A) := by ext x; rfl
  change ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ = _
  rw [hcoe, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

/-- The Euclidean operator norm of `toEuclideanCLM A` is at most `kyFanTwoTwoNorm A`. -/
theorem norm_toEuclideanCLM_le_kyFanTwoTwoNorm (A : Matrix ι ι ℂ) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ≤ kyFanTwoTwoNorm A := by
  have hcoe : toEuclideanCLM (n := ι) (𝕜 := ℂ) A =
      LinearMap.toContinuousLinearMap (toEuclideanLin A) := by ext x; rfl
  rw [hcoe, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero, kyFanTwoTwoNorm_def]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- The matrix `L2Operator` norm is bounded above by `kyFanTwoTwoNorm`. -/
theorem l2_opNorm_le_kyFanTwoTwoNorm (A : Matrix ι ι ℂ) :
    @Norm.norm (Matrix ι ι ℂ) instL2OpNormedAddCommGroup.toNorm A ≤ kyFanTwoTwoNorm A :=
  norm_toEuclideanCLM_le_kyFanTwoTwoNorm A

section KyFanVsFrobenius
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_card_sq_singularValues (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ k ∈ Finset.range (Fintype.card ι),
      (toEuclideanLin A).singularValues k ^ 2 := by
  let b := EuclideanSpace.basisFun ι ℂ
  have hmat : (toEuclideanLin A).toMatrix b.toBasis b.toBasis = A := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hfrob : ‖A‖ ^ 2 = ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
      (toEuclideanLin A).singularValues k ^ 2 := by
    conv_lhs => rw [← hmat]
    rw [LinearMap.frobenius_norm_toMatrix (toEuclideanLin A) b b,
      LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  rw [hfrob, Fin.sum_univ_eq_sum_range (fun k ↦ (toEuclideanLin A).singularValues k ^ 2),
    finrank_euclideanSpace]

/-- Under `Matrix.Norms.Frobenius`, the Frobenius norm equals the square root of the sum of the
squares of the singular values:
`‖A‖ = √(∑ k ∈ Finset.range (Fintype.card ι), (toEuclideanLin A).singularValues k ^ 2)`. -/
theorem frobenius_norm_eq_sqrt_sum_sq_singularValues (A : Matrix ι ι ℂ) :
    ‖A‖ = √(∑ k ∈ Finset.range (Fintype.card ι),
      (toEuclideanLin A).singularValues k ^ 2) := by
  rw [← frobenius_norm_sq_eq_sum_card_sq_singularValues, Real.sqrt_sq (norm_nonneg A)]

private lemma frobenius_norm_sq_eq_sum_range_sq_singularValues (A : Matrix ι ι ℂ) :
    ‖A‖ ^ 2 = ∑ k ∈ Finset.range (max (Fintype.card ι) 2),
      (toEuclideanLin A).singularValues k ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_card_sq_singularValues]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun k _ hk ↦ ?_
  have hle : Module.finrank ℂ (EuclideanSpace ℂ ι) ≤ k := by
    rw [finrank_euclideanSpace]
    exact not_lt.mp (Finset.mem_range.not.mp hk)
  rw [(toEuclideanLin A).singularValues_of_finrank_le hle, sq, zero_mul]

/-- The squared Ky Fan $(2),2$ norm is bounded above by the squared Frobenius norm. -/
theorem sq_kyFanTwoTwoNorm_le_frobenius_norm_sq (A : Matrix ι ι ℂ) :
    kyFanTwoTwoNorm A ^ 2 ≤ ‖A‖ ^ 2 := by
  rw [sq_kyFanTwoTwoNorm, frobenius_norm_sq_eq_sum_range_sq_singularValues]
  have hr2 : (toEuclideanLin A).singularValues 0 ^ 2 + (toEuclideanLin A).singularValues 1 ^ 2 =
      ∑ k ∈ Finset.range 2, (toEuclideanLin A).singularValues k ^ 2 := by
    simp [Finset.sum_range_succ]
  rw [hr2]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (le_max_right _ _)) fun _ _ _ ↦ sq_nonneg _

/-- The Ky Fan $(2),2$ norm is bounded above by the Frobenius norm: `‖A‖_{(2),2} ≤ ‖A‖_F`. -/
theorem kyFanTwoTwoNorm_le_frobenius_norm (A : Matrix ι ι ℂ) : kyFanTwoTwoNorm A ≤ ‖A‖ :=
  (sq_le_sq₀ (kyFanTwoTwoNorm_nonneg A) (norm_nonneg A)).mp
    (sq_kyFanTwoTwoNorm_le_frobenius_norm_sq A)

/-- When `Fintype.card ι ≤ 2`, the Ky Fan $(2),2$ norm coincides with the Frobenius norm. -/
theorem kyFanTwoTwoNorm_eq_frobenius_norm_of_card_le_two (h : Fintype.card ι ≤ 2)
    (A : Matrix ι ι ℂ) : kyFanTwoTwoNorm A = ‖A‖ := by
  refine (sq_eq_sq₀ (kyFanTwoTwoNorm_nonneg A) (norm_nonneg A)).mp ?_
  rw [sq_kyFanTwoTwoNorm, frobenius_norm_sq_eq_sum_range_sq_singularValues, max_eq_right h]
  simp [Finset.sum_range_succ]
end KyFanVsFrobenius

/-- For any diagonal matrix `diagonal d` and indices `i, j`, the sum of squared moduli at `i`
and (when `i ≠ j`) `j` is bounded above by `kyFanTwoTwoNorm (diagonal d) ^ 2`. -/
theorem norm_sq_add_ite_le_sq_kyFanTwoTwoNorm_diagonal (d : ι → ℂ) (i j : ι) :
    ‖d i‖ ^ 2 + (if i = j then 0 else ‖d j‖ ^ 2) ≤ kyFanTwoTwoNorm (diagonal d) ^ 2 := by
  rw [sq_kyFanTwoTwoNorm]
  let e₀ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let π : Fin (Fintype.card ι) ≃ ι := (Tuple.sortDesc (fun k ↦ ‖d (e₀ k)‖)).trans e₀
  have hanti : Antitone fun k : Fin (Fintype.card ι) ↦ ‖d (π k)‖ :=
    Tuple.antitone_sortDesc (fun k ↦ ‖d (e₀ k)‖)
  have hdiag (k : Fin (Fintype.card ι)) :
      (toEuclideanLin (diagonal d)).singularValues k = ‖d (π k)‖ := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun ι ℂ) d π hanti k
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, add_zero]
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have h0le : (⟨0, hpos⟩ : Fin (Fintype.card ι)) ≤ π.symm i := Fin.le_def.mpr (Nat.zero_le _)
    have hle : ‖d i‖ ≤ (toEuclideanLin (diagonal d)).singularValues 0 := by
      simpa only [Fin.val_mk, hdiag ⟨0, hpos⟩, Equiv.apply_symm_apply] using hanti h0le
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans (le_add_of_nonneg_right (sq_nonneg _))
  · simp only [hij, ↓reduceIte]
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij⟩
    rw [hdiag ⟨0, by omega⟩, hdiag ⟨1, hcard⟩]
    have hpair {u v : Fin (Fintype.card ι)} (huv : u.val < v.val) :
        ‖d (π u)‖ ^ 2 + ‖d (π v)‖ ^ 2 ≤
          ‖d (π ⟨0, by omega⟩)‖ ^ 2 + ‖d (π ⟨1, hcard⟩)‖ ^ 2 := by
      have hu : ‖d (π u)‖ ≤ ‖d (π ⟨0, by omega⟩)‖ := hanti (Fin.le_def.mpr (Nat.zero_le _))
      have hv : ‖d (π v)‖ ≤ ‖d (π ⟨1, hcard⟩)‖ :=
        hanti (Fin.le_def.mpr (by change 1 ≤ v.val; omega))
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hu 2)
        (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    rcases lt_trichotomy (π.symm i) (π.symm j) with hlt | heq | hgt
    · simpa only [Equiv.apply_symm_apply] using hpair hlt
    · exact absurd (π.symm.injective heq) hij
    · rw [add_comm (‖d i‖ ^ 2)]; simpa only [Equiv.apply_symm_apply] using hpair hgt

/-- If `d : ι → ℂ` vanishes outside a pair of distinct indices `i ≠ j`, then
`kyFanTwoTwoNorm (diagonal d) ^ 2 = ‖d i‖ ^ 2 + ‖d j‖ ^ 2`. -/
theorem sq_kyFanTwoTwoNorm_diagonal_of_support_pair (d : ι → ℂ) {i j : ι} (hij : i ≠ j)
    (hd : ∀ k, k ≠ i → k ≠ j → d k = 0) :
    kyFanTwoTwoNorm (diagonal d) ^ 2 = ‖d i‖ ^ 2 + ‖d j‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  refine le_antisymm ?_ (by simpa [hij] using norm_sq_add_ite_le_sq_kyFanTwoTwoNorm_diagonal d i j)
  refine (sq_kyFanTwoTwoNorm_le_frobenius_norm_sq (diagonal d)).trans_eq ?_
  rw [frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
  have hsub : ∑ k : ι, ‖d k‖ ^ 2 = ∑ k ∈ ({i, j} : Finset ι), ‖d k‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [hd k hk.1 hk.2]
  rw [hsub, Finset.sum_pair hij]
end KyFanTwoTwoNorm

/-! ### 3. Optimal Frobenius Commutator Bound $c(n)$ -/

section OptimalBoundDefs
open scoped Matrix.Norms.Frobenius

/-- Set of Frobenius commutator ratios $\|[A, B]_q\|_F^2 / (\|A\|_F^2 \|B\|_F^2)$ over all nonzero
complex matrices $A, B \in M_\iota(\mathbb{C})$. -/
noncomputable def qCommutatorRatioSet (ι : Type*) [Fintype ι] (q : ℝ) : Set ℝ :=
  {r : ℝ | ∃ A B : Matrix ι ι ℂ, A ≠ 0 ∧ B ≠ 0 ∧
    r = ‖qCommutator q A B‖ ^ 2 / (‖A‖ ^ 2 * ‖B‖ ^ 2)}

theorem qCommutatorRatioSet_def (ι : Type*) [Fintype ι] (q : ℝ) :
    qCommutatorRatioSet ι q = {r : ℝ | ∃ A B : Matrix ι ι ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      r = ‖qCommutator q A B‖ ^ 2 / (‖A‖ ^ 2 * ‖B‖ ^ 2)} := by rfl
@[simp] theorem mem_qCommutatorRatioSet_iff {ι : Type*} [Fintype ι] {q r : ℝ} :
    r ∈ qCommutatorRatioSet ι q ↔ ∃ A B : Matrix ι ι ℂ, A ≠ 0 ∧ B ≠ 0 ∧
      r = ‖qCommutator q A B‖ ^ 2 / (‖A‖ ^ 2 * ‖B‖ ^ 2) := by rfl

/-- Optimal constant $c(|\iota|)$ in $\|[A, B]_q\|_F^2 \le c(|\iota|)\, \|A\|_F^2 \|B\|_F^2$,
defined as the supremum of `qCommutatorRatioSet ι q`. -/
noncomputable def qCommutatorOptimalBound (ι : Type*) [Fintype ι] (q : ℝ) : ℝ :=
  sSup (qCommutatorRatioSet ι q)

theorem qCommutatorOptimalBound_def (ι : Type*) [Fintype ι] (q : ℝ) :
    qCommutatorOptimalBound ι q = sSup (qCommutatorRatioSet ι q) := by rfl

/-- Submultiplicativity and triangle-inequality bound `‖[A, B]_q‖_F ≤ (1 + |q|) * ‖A‖_F * ‖B‖_F`. -/
theorem frobenius_norm_qCommutator_le_add_abs {ι : Type*} [Fintype ι]
    (q : ℝ) (A B : Matrix ι ι ℂ) : ‖qCommutator q A B‖ ≤ (1 + |q|) * ‖A‖ * ‖B‖ := by
  calc ‖qCommutator q A B‖ = ‖A * B - (q : ℂ) • (B * A)‖ := by rw [qCommutator_def]
    _ ≤ ‖A * B‖ + ‖(q : ℂ) • (B * A)‖ := norm_sub_le _ _
    _ = ‖A * B‖ + |q| * ‖B * A‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖A‖ * ‖B‖ + |q| * (‖B‖ * ‖A‖) := add_le_add (frobenius_norm_mul A B)
          (mul_le_mul_of_nonneg_left (frobenius_norm_mul B A) (abs_nonneg q))
    _ = (1 + |q|) * ‖A‖ * ‖B‖ := by ring

/-- `qCommutatorRatioSet ι q` is bounded above by `(1 + |q|) ^ 2`. -/
theorem bddAbove_qCommutatorRatioSet (ι : Type*) [Fintype ι] (q : ℝ) :
    BddAbove (qCommutatorRatioSet ι q) := by
  refine ⟨(1 + |q|) ^ 2, fun r ⟨A, B, hA, hB, hr⟩ ↦ ?_⟩; subst hr
  rw [div_le_iff₀ (mul_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos (norm_pos_iff.mpr hB) 2))]
  exact (pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_qCommutator_le_add_abs q A B) 2).trans_eq
    (by ring)

/-- Over a nonempty finite index type, `qCommutatorRatioSet ι q` is nonempty. -/
theorem qCommutatorRatioSet_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] (q : ℝ) :
    (qCommutatorRatioSet ι q).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; let M : Matrix ι ι ℂ := Matrix.of fun _ _ ↦ 1
  exact ⟨_, M, M, fun h ↦ one_ne_zero (congr_fun₂ h i₀ i₀),
    fun h ↦ one_ne_zero (congr_fun₂ h i₀ i₀), rfl⟩

/-- `qCommutatorOptimalBound ι q` is nonnegative. -/
theorem qCommutatorOptimalBound_nonneg (ι : Type*) [Fintype ι] (q : ℝ) :
    0 ≤ qCommutatorOptimalBound ι q :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ by positivity

section OptimalBoundProps
variable {ι : Type*} [Fintype ι]

/-- Every nonzero matrix pair `(A, B)` gives a lower bound on `qCommutatorOptimalBound`. -/
theorem le_qCommutatorOptimalBound_of_ne_zero (q : ℝ) {A B : Matrix ι ι ℂ} (hA : A ≠ 0)
    (hB : B ≠ 0) : ‖qCommutator q A B‖ ^ 2 / (‖A‖ ^ 2 * ‖B‖ ^ 2) ≤ qCommutatorOptimalBound ι q :=
  le_csSup (bddAbove_qCommutatorRatioSet ι q) ⟨A, B, hA, hB, rfl⟩

/-- Universal Frobenius $q$-commutator inequality with constant `qCommutatorOptimalBound ι q`. -/
theorem frobenius_norm_sq_qCommutator_le_optimalBound (q : ℝ) (A B : Matrix ι ι ℂ) :
    ‖qCommutator q A B‖ ^ 2 ≤ qCommutatorOptimalBound ι q * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rcases eq_or_ne A 0 with rfl | hA; · simp
  rcases eq_or_ne B 0 with rfl | hB; · simp
  have hpos : 0 < ‖A‖ ^ 2 * ‖B‖ ^ 2 :=
    mul_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos (norm_pos_iff.mpr hB) 2)
  linarith [(div_le_iff₀ hpos).mp (le_qCommutatorOptimalBound_of_ne_zero q hA hB)]

/-- Least-upper-bound characterization of `qCommutatorOptimalBound` for `0 ≤ c`. -/
theorem qCommutatorOptimalBound_le_iff (q : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    qCommutatorOptimalBound ι q ≤ c ↔
      ∀ A B : Matrix ι ι ℂ, ‖qCommutator q A B‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  refine ⟨fun h A B ↦ ?_, fun h ↦ Real.sSup_le (fun r ⟨A, B, hA, hB, hr⟩ ↦ ?_) hc⟩
  · linarith [frobenius_norm_sq_qCommutator_le_optimalBound q A B,
      mul_le_mul_of_nonneg_right h (show 0 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 by positivity)]
  · subst hr
    rw [div_le_iff₀ (mul_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos (norm_pos_iff.mpr hB) 2))]
    linarith [h A B]

/-- Over a nonempty finite index type, `qCommutatorOptimalBound ι q ≤ c` holds without an a priori
sign condition on `c` iff `‖qCommutator q A B‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2` for all `A, B`. -/
theorem qCommutatorOptimalBound_le_iff_of_nonempty [Nonempty ι] (q : ℝ) {c : ℝ} :
    qCommutatorOptimalBound ι q ≤ c ↔
      ∀ A B : Matrix ι ι ℂ, ‖qCommutator q A B‖ ^ 2 ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  refine ⟨fun h ↦ (qCommutatorOptimalBound_le_iff q
    ((qCommutatorOptimalBound_nonneg ι q).trans h)).mp h, fun h ↦ ?_⟩
  refine csSup_le (qCommutatorRatioSet_nonempty ι q) fun r ⟨A, B, hA, hB, hr⟩ ↦ ?_; subst hr
  rw [div_le_iff₀ (mul_pos (pow_pos (norm_pos_iff.mpr hA) 2) (pow_pos (norm_pos_iff.mpr hB) 2))]
  linarith [h A B]
end OptimalBoundProps

private lemma qCommutatorRatioSet_subset_of_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (q : ℝ) : qCommutatorRatioSet ι q ⊆ qCommutatorRatioSet κ q := by
  rintro r ⟨A, B, hA, hB, rfl⟩
  have hne {X : Matrix ι ι ℂ} (hX : X ≠ 0) : reindex e e X ≠ 0 := fun h0 ↦ hX <| by
    ext i j; simpa using congr_fun₂ h0 (e i) (e j)
  refine ⟨reindex e e A, reindex e e B, hne hA, hne hB, ?_⟩
  rw [← qCommutator_reindex, frobenius_norm_reindex, frobenius_norm_reindex,
    frobenius_norm_reindex]

/-- `qCommutatorOptimalBound` depends on the index type only through its cardinality. -/
theorem qCommutatorOptimalBound_congr_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (q : ℝ) : qCommutatorOptimalBound ι q = qCommutatorOptimalBound κ q := by
  rw [qCommutatorOptimalBound_def, qCommutatorOptimalBound_def,
    Set.Subset.antisymm (qCommutatorRatioSet_subset_of_equiv e q)
      (qCommutatorRatioSet_subset_of_equiv e.symm q)]
end OptimalBoundDefs

/-! ### 4. Vectorization and the Kronecker Operator $M_A$ -/

section KroneckerDefs
open scoped Kronecker
variable {ι : Type*} [DecidableEq ι]

/-- Kronecker matrix $M_A = I \otimes A - q\, A^T \otimes I \in M_{\iota \times \iota}(\mathbb{C})$
implementing $B \mapsto [A, B]_q$ in column-stacked vectorized coordinates. -/
def qCommutatorKronecker (q : ℝ) (A : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ A - (q : ℂ) • (Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ))

theorem qCommutatorKronecker_def (q : ℝ) (A : Matrix ι ι ℂ) :
    qCommutatorKronecker q A =
      (1 : Matrix ι ι ℂ) ⊗ₖ A - (q : ℂ) • (Aᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) := by rfl
@[simp] theorem qCommutatorKronecker_apply (q : ℝ) (A : Matrix ι ι ℂ) (ij kl : ι × ι) :
    qCommutatorKronecker q A ij kl = (1 : Matrix ι ι ℂ) ij.1 kl.1 * A ij.2 kl.2 -
      (q : ℂ) * (A kl.1 ij.1 * (1 : Matrix ι ι ℂ) ij.2 kl.2) := by simp [qCommutatorKronecker_def]

/-- The Kronecker commutator matrix of the zero matrix vanishes: $M_0 = 0$. -/
@[simp] theorem qCommutatorKronecker_zero (q : ℝ) :
    qCommutatorKronecker q (0 : Matrix ι ι ℂ) = 0 := by
  ext ij kl; simp

/-- Conjugate transposition commutes with `qCommutatorKronecker`: $(M_A)^H = M_{A^H}$. -/
theorem conjTranspose_qCommutatorKronecker (q : ℝ) (A : Matrix ι ι ℂ) :
    (qCommutatorKronecker q A)ᴴ = qCommutatorKronecker q Aᴴ := by
  rw [qCommutatorKronecker_def, qCommutatorKronecker_def, conjTranspose_sub,
    conjTranspose_kronecker, conjTranspose_smul, conjTranspose_kronecker, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]
  simp only [conjTranspose_transpose, transpose_conjTranspose]
end KroneckerDefs

section FrobeniusVecIsometry
open scoped Matrix.Norms.Frobenius

/-- Squared Euclidean `ℓ²` norm of `B.vec` equals the squared Frobenius norm of `B`. -/
theorem norm_sq_toLp_vec_eq_frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) : ‖WithLp.toLp 2 B.vec‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm,
    frobenius_norm_sq_eq_sum_normSq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (Complex.normSq_eq_norm_sq (B i j)).symm

/-- Vectorization `B ↦ WithLp.toLp 2 B.vec` is an isometry from the Frobenius norm to `ℓ²`. -/
theorem norm_toLp_vec_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℂ) : ‖WithLp.toLp 2 B.vec‖ = ‖B‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_toLp_vec_eq_frobenius_norm_sq B)
end FrobeniusVecIsometry

section KroneckerOpNorm
open scoped Matrix.Norms.Frobenius
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vectorization identity $\mathrm{vec}([A, B]_q) = M_A\, \mathrm{vec}(B)$. -/
theorem vec_qCommutator_eq_mulVec (q : ℝ) (A B : Matrix ι ι ℂ) :
    (qCommutator q A B).vec = qCommutatorKronecker q A *ᵥ B.vec := by
  have hsmul (c : ℂ) (M : Matrix (ι × ι) (ι × ι) ℂ) (v : ι × ι → ℂ) :
      (c • M) *ᵥ v = c • (M *ᵥ v) := by ext ij; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [qCommutator_def, qCommutatorKronecker_def, vec_sub, vec_smul, sub_mulVec, hsmul,
    vec_mul_eq_mulVec A B, kronecker_mulVec_vec (1 : Matrix ι ι ℂ) B Aᵀ,
    Matrix.one_mul, transpose_transpose]

/-- The `ℓ²` norm of `qCommutatorKronecker q A *ᵥ B.vec` equals `‖qCommutator q A B‖_F`. -/
theorem norm_toLp_qCommutatorKronecker_mulVec_eq_frobenius_norm (q : ℝ) (A B : Matrix ι ι ℂ) :
    ‖WithLp.toLp 2 (qCommutatorKronecker q A *ᵥ B.vec)‖ = ‖qCommutator q A B‖ := by
  rw [← vec_qCommutator_eq_mulVec, norm_toLp_vec_eq_frobenius_norm]

/-- For `0 ≤ c`, `‖[A, B]_q‖_F ^ 2 ≤ c * ‖B‖_F ^ 2` holds for all `B` iff the squared
`L2Operator` norm of `qCommutatorKronecker q A` is at most `c`. -/
theorem forall_frobenius_norm_sq_qCommutator_le_iff_l2_opNorm_sq_le
    (q : ℝ) (A : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c) :
    (∀ B : Matrix ι ι ℂ, ‖qCommutator q A B‖ ^ 2 ≤ c * ‖B‖ ^ 2) ↔
      @Norm.norm (Matrix (ι × ι) (ι × ι) ℂ) instL2OpNormedAddCommGroup.toNorm
        (qCommutatorKronecker q A) ^ 2 ≤ c := by
  let M : Matrix (ι × ι) (ι × ι) ℂ := qCommutatorKronecker q A
  let T : EuclideanSpace ℂ (ι × ι) →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
    toEuclideanCLM (n := ι × ι) (𝕜 := ℂ) M
  change (∀ B : Matrix ι ι ℂ, ‖qCommutator q A B‖ ^ 2 ≤ c * ‖B‖ ^ 2) ↔ ‖T‖ ^ 2 ≤ c
  constructor
  · intro h; rw [← Real.sq_sqrt hc]
    refine pow_le_pow_left₀ (norm_nonneg T) (T.opNorm_le_bound (Real.sqrt_nonneg c) fun x ↦ ?_) 2
    let B : Matrix ι ι ℂ := Matrix.of fun i j ↦ x.ofLp (j, i)
    have hBx : WithLp.toLp 2 B.vec = x := rfl
    have hTx : T x = WithLp.toLp 2 (M *ᵥ B.vec) := hBx ▸ toEuclideanCLM_toLp M B.vec
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg x))).mp ?_
    rw [hTx, norm_toLp_qCommutatorKronecker_mulVec_eq_frobenius_norm, mul_pow, Real.sq_sqrt hc,
      ← hBx, norm_sq_toLp_vec_eq_frobenius_norm_sq]
    exact h B
  · intro h B
    let x : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 B.vec
    have hTx : T x = WithLp.toLp 2 (M *ᵥ B.vec) := toEuclideanCLM_toLp M B.vec
    rw [← norm_toLp_qCommutatorKronecker_mulVec_eq_frobenius_norm, ← hTx,
      ← norm_sq_toLp_vec_eq_frobenius_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2).trans
      ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_right h (sq_nonneg _)))

/-- Specialization to `(1 + q ^ 2) * ‖A‖_F ^ 2`: `‖[A, B]_q‖_F ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2 *
‖B‖_F ^ 2` holds for all `B` iff `‖M_A‖_op ^ 2 ≤ (1 + q ^ 2) * ‖A‖_F ^ 2`. -/
theorem forall_frobenius_norm_sq_qCommutator_le_bw_iff_l2_opNorm_sq_le
    (q : ℝ) (A : Matrix ι ι ℂ) :
    (∀ B : Matrix ι ι ℂ, ‖qCommutator q A B‖ ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 * ‖B‖ ^ 2) ↔
      @Norm.norm (Matrix (ι × ι) (ι × ι) ℂ) instL2OpNormedAddCommGroup.toNorm
        (qCommutatorKronecker q A) ^ 2 ≤ (1 + q ^ 2) * ‖A‖ ^ 2 :=
  forall_frobenius_norm_sq_qCommutator_le_iff_l2_opNorm_sq_le q A (by positivity)

/-- In the `L2Operator` norm, `‖qCommutatorKronecker q A‖ ^ 2 = ‖M_A * M_Aᴴ‖`. -/
theorem l2_opNorm_sq_qCommutatorKronecker_eq_mul_conjTranspose (q : ℝ) (A : Matrix ι ι ℂ) :
    @Norm.norm (Matrix (ι × ι) (ι × ι) ℂ) instL2OpNormedAddCommGroup.toNorm
        (qCommutatorKronecker q A) ^ 2 =
      @Norm.norm (Matrix (ι × ι) (ι × ι) ℂ) instL2OpNormedAddCommGroup.toNorm
        (qCommutatorKronecker q A * (qCommutatorKronecker q A)ᴴ) := by
  open scoped Matrix.Norms.L2Operator in
  rw [sq, ← l2_opNorm_conjTranspose (qCommutatorKronecker q A),
    ← l2_opNorm_conjTranspose_mul_self (qCommutatorKronecker q A)ᴴ, conjTranspose_conjTranspose]
end KroneckerOpNorm

end Papers.arxiv_2202_11520
