module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Group
   inverse for anti-triangular block operator matrices", arXiv:2203.09086v1,
   https://arxiv.org/abs/2203.09086. Original paper copyright (c) 2022 Huanyin Chen, Marjan
   Sheibani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.PolynomialIndex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Section 1 Foundations: Block Operator Matrices, Peirce Representations, and Duality

This module formalizes Section 1 of Huanyin Chen and Marjan Sheibani,
*"Group inverse for anti-triangular block operator matrices"* (`arXiv:2203.09086v1`), establishing
the operator-matrix carriers, Peirce representation, similarity units, opposite-ring transpose
duality, and product Banach-space operator isomorphism used throughout Sections 2 and 3:

1. **Drazin inverse, group inverse, and spectral idempotent**: built on the canonical
   `PaperLib.RingTheory.GeneralizedInverse` carriers (`IsDrazinInverseOf`, `IsDrazinInvertible`,
   `IsGroupInvertible`, `drazinInverse`, `drazinIndex`, `drazinSpectralIdempotent`), together with
   the paper's group-inverse alias `groupInverse` ($T^{\#} = T^D$ for group-invertible $T$) and
   index-$1$ absorption identities (`mul_drazinInverse_mul_eq_self`, `sq_mul_drazinInverse_eq_self`,
   `drazinInverse_mul_sq_eq_self`, and `drazinSpectralIdempotent_mul_eq_zero`, i.e., $T T^{\pi}
   = 0$,
   $T^{\pi} T = 0$, $T^2 T^{\#} = T$).
2. **Peirce representation**: the four-term Peirce decomposition
   $T = p T p + p T (1 - p) + (1 - p) T p + (1 - p) T (1 - p)$ and the $2 \times 2$ Peirce operator
   matrix `peirceBlockMatrix p T` induced by an idempotent $p$.
3. **Anti-triangular block operator matrices and product Banach-space bridge**: the $2 \times 2$
   block matrices `antiTriangularRightId E F` ($\begin{pmatrix} E & I \\ F & 0 \end{pmatrix}$),
   `antiTriangularLeftId E F` ($\begin{pmatrix} E & F \\ I & 0 \end{pmatrix}$), and
   `identicalSubblockMatrix E F` ($\begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$), the similarity
   unit `antiTriangularSimUnit E` ($P = \begin{pmatrix} 0 & I \\ I & -E \end{pmatrix}$), the
   opposite-ring transpose `opTranspose`, and the ring isomorphism `prodCLMRingEquiv` between
   `Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)` and `(X × X) →L[𝕜] (X × X)`.
-/

@[expose] public section

namespace Papers.arxiv_2203_09086

open Matrix MulOpposite

/-! ### 1. Group Inverse and Spectral Idempotent Preliminaries -/

section GroupInversePreliminaries

variable {R : Type*} [Ring R]

/-- The group inverse $T^{\#}$ of $T \in R$, coinciding with `drazinInverse T` ($T^D$) when $T$ is
group invertible (has Drazin index $\le 1$). -/
noncomputable abbrev groupInverse (T : R) : R := drazinInverse T

@[simp]
theorem groupInverse_eq_drazinInverse (T : R) : groupInverse T = drazinInverse T := rfl

/-- In any monoid with zero, $a^D = (a^D)^2 a$. -/
theorem drazinInverse_eq_sq_mul (T : R) : drazinInverse T = drazinInverse T ^ 2 * T := by
  simpa only [pow_one] using
    eq_pow_succ_mul_pow_of_commute_of_mul_self (commute_drazinInverse T)
      (drazinInverse_mul_self T) 1

/-- In any monoid with zero, $a^D = a (a^D)^2$. -/
theorem drazinInverse_eq_mul_sq (T : R) : drazinInverse T = T * drazinInverse T ^ 2 := by
  simpa only [pow_one] using
    eq_pow_mul_pow_succ_of_commute_of_mul_self (commute_drazinInverse T)
      (drazinInverse_mul_self T) 1

/-- If $T \in R$ is group invertible, then `drazinInverse T` ($T^{\#}$) is a Drazin inverse of $T$
of index $1$. -/
theorem isDrazinInverseOf_drazinInverse_one {T : R} (hT : IsGroupInvertible T) :
    IsDrazinInverseOf T (drazinInverse T) 1 := by
  rcases hT with ⟨S, hS⟩
  rwa [← hS.eq_drazinInverse]

/-- If $T \in R$ is group invertible, then $T T^{\#} T = T$. -/
theorem mul_drazinInverse_mul_eq_self {T : R} (hT : IsGroupInvertible T) :
    T * drazinInverse T * T = T := by
  simpa only [pow_one] using (isDrazinInverseOf_drazinInverse_one hT).pow_mul_self

/-- If $T \in R$ is group invertible, then $T^2 T^{\#} = T$. -/
theorem sq_mul_drazinInverse_eq_self {T : R} (hT : IsGroupInvertible T) :
    T ^ 2 * drazinInverse T = T := by
  simpa only [pow_one] using (isDrazinInverseOf_drazinInverse_one hT).pow_succ_mul_eq_pow le_rfl

/-- If $T \in R$ is group invertible, then $T^{\#} T^2 = T$. -/
theorem drazinInverse_mul_sq_eq_self {T : R} (hT : IsGroupInvertible T) :
    drazinInverse T * T ^ 2 = T := by
  simpa only [pow_one] using (isDrazinInverseOf_drazinInverse_one hT).mul_pow_succ_eq_pow le_rfl

/-- If $T \in R$ is group invertible, then $T T^{\pi} = 0$. -/
theorem mul_drazinSpectralIdempotent_eq_zero {T : R}
    (hT : IsGroupInvertible T) : T * drazinSpectralIdempotent T = 0 := by
  rw [mul_drazinSpectralIdempotent_eq_sub_sq_mul_drazinInverse,
    sq_mul_drazinInverse_eq_self hT, sub_self]

/-- If $T \in R$ is group invertible, then $T^{\pi} T = 0$. -/
theorem drazinSpectralIdempotent_mul_eq_zero {T : R}
    (hT : IsGroupInvertible T) : drazinSpectralIdempotent T * T = 0 := by
  rw [← (commute_drazinSpectralIdempotent T).eq, mul_drazinSpectralIdempotent_eq_zero hT]

/-- If $T \in R$ is Drazin invertible, then $T$ is group invertible iff $T T^{\pi} = 0$. -/
theorem isGroupInvertible_iff_mul_drazinSpectralIdempotent_eq_zero {T : R}
    (hT : IsDrazinInvertible T) :
    IsGroupInvertible T ↔ T * drazinSpectralIdempotent T = 0 := by
  rw [hT.isGroupInvertible_iff_drazinIndex_le_one,
    ← hT.mul_drazinSpectralIdempotent_pow_eq_zero_iff le_rfl, pow_one]

/-- If $T \in R$ is Drazin invertible, then $T$ is group invertible iff $T^{\pi} T = 0$. -/
theorem isGroupInvertible_iff_drazinSpectralIdempotent_mul_eq_zero {T : R}
    (hT : IsDrazinInvertible T) :
    IsGroupInvertible T ↔ drazinSpectralIdempotent T * T = 0 := by
  rw [← (commute_drazinSpectralIdempotent T).eq,
    isGroupInvertible_iff_mul_drazinSpectralIdempotent_eq_zero hT]

/-- If $T \in R$ is Drazin invertible and $T = T^2 X$ for some $X \in R$, then $T$ is group
invertible. -/
theorem isGroupInvertible_of_eq_sq_mul {T X : R}
    (hT : IsDrazinInvertible T) (hTX : T = T ^ 2 * X) : IsGroupInvertible T := by
  rw [isGroupInvertible_iff_drazinSpectralIdempotent_mul_eq_zero hT]
  have hpow : ∀ n : ℕ, drazinSpectralIdempotent T * T =
      drazinSpectralIdempotent T * T ^ (n + 1) * X ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : drazinSpectralIdempotent T * T ^ n * T =
          drazinSpectralIdempotent T * T ^ n * (T ^ 2 * X) :=
        congrArg (drazinSpectralIdempotent T * T ^ n * ·) hTX
      calc drazinSpectralIdempotent T * T
          = (drazinSpectralIdempotent T * T ^ n * T) * X ^ n := by
            rw [ih, pow_succ T n]; simp only [mul_assoc]
        _ = drazinSpectralIdempotent T * T ^ n * (T ^ 2 * X) * X ^ n := by
            rw [hstep]
        _ = drazinSpectralIdempotent T * T ^ (n + 2) * X ^ (n + 1) := by
            rw [pow_add T n 2, pow_succ' X n]; simp only [mul_assoc]
  have hnil : (drazinSpectralIdempotent T * T) ^ (drazinIndex T + 1) = 0 := by
    rw [← (commute_drazinSpectralIdempotent T).eq]
    exact (hT.mul_drazinSpectralIdempotent_pow_eq_zero_iff (Nat.succ_pos _)).mpr
      (Nat.le_succ _)
  have hnil' : drazinSpectralIdempotent T * T ^ (drazinIndex T + 1) = 0 := by
    have hcomm : Commute (drazinSpectralIdempotent T) T :=
      (commute_drazinSpectralIdempotent T).symm
    have h1 : (drazinSpectralIdempotent T * T) ^ (drazinIndex T + 1) =
        drazinSpectralIdempotent T * T ^ (drazinIndex T + 1) := by
      rw [hcomm.mul_pow,
        (isIdempotentElem_drazinSpectralIdempotent T).pow_succ_eq (drazinIndex T)]
    rwa [← h1]
  rw [hpow (drazinIndex T), hnil', zero_mul]

/-- If $T \in R$ is Drazin invertible and $T = X T^2$ for some $X \in R$, then $T$ is group
invertible. -/
theorem isGroupInvertible_of_eq_mul_sq {T X : R}
    (hT : IsDrazinInvertible T) (hTX : T = X * T ^ 2) : IsGroupInvertible T := by
  rw [isGroupInvertible_iff_mul_drazinSpectralIdempotent_eq_zero hT]
  have hpow : ∀ n : ℕ, T * drazinSpectralIdempotent T =
      X ^ n * (T ^ (n + 1) * drazinSpectralIdempotent T) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : T * (T ^ n * drazinSpectralIdempotent T) =
          (X * T ^ 2) * (T ^ n * drazinSpectralIdempotent T) :=
        congrArg (· * (T ^ n * drazinSpectralIdempotent T)) hTX
      calc T * drazinSpectralIdempotent T
          = X ^ n * (T * (T ^ n * drazinSpectralIdempotent T)) := by
            rw [ih, pow_succ' T n]; simp only [mul_assoc]
        _ = X ^ n * ((X * T ^ 2) * (T ^ n * drazinSpectralIdempotent T)) := by
            rw [hstep]
        _ = X ^ (n + 1) * (T ^ (n + 2) * drazinSpectralIdempotent T) := by
            rw [pow_succ X n, show n + 2 = 2 + n by omega, pow_add T 2 n]
            simp only [mul_assoc]
  have hnil : (T * drazinSpectralIdempotent T) ^ (drazinIndex T + 1) = 0 :=
    (hT.mul_drazinSpectralIdempotent_pow_eq_zero_iff (Nat.succ_pos _)).mpr (Nat.le_succ _)
  have hnil' : T ^ (drazinIndex T + 1) * drazinSpectralIdempotent T = 0 := by
    have hcomm : Commute T (drazinSpectralIdempotent T) := commute_drazinSpectralIdempotent T
    have h1 : (T * drazinSpectralIdempotent T) ^ (drazinIndex T + 1) =
        T ^ (drazinIndex T + 1) * drazinSpectralIdempotent T := by
      rw [hcomm.mul_pow,
        (isIdempotentElem_drazinSpectralIdempotent T).pow_succ_eq (drazinIndex T)]
    rwa [← h1]
  rw [hpow (drazinIndex T), hnil', mul_zero]

end GroupInversePreliminaries

/-! ### 2. $2 \times 2$ Block Matrix Helpers and Peirce Representation (Section 1) -/

section MatrixFin2Helpers

/-- Helper tactic-friendly extensionality for $2 \times 2$ matrices over `Fin 2`. -/
theorem matrix_fin2_ext {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

variable {R : Type*} [Ring R]

/-- Product formula for two explicit $2 \times 2$ matrices `!![a, b; c, d] * !![e, f; g, h]`. -/
theorem mul_eta_fin2 (a b c d e f g h : R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp

/-- The $2 \times 2$ identity matrix as `!![1, 0; 0, 1]`. -/
theorem one_eta_fin2 : (1 : Matrix (Fin 2) (Fin 2) R) = !![1, 0; 0, 1] := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl

/-- Four-term Peirce decomposition $T = p T p + p T (1 - p) + (1 - p) T p + (1 - p) T (1 - p)$
from Section 1 of `arXiv:2203.09086`. -/
theorem peirce_four_sum_eq (p T : R) :
    p * T * p + p * T * (1 - p) + (1 - p) * T * p + (1 - p) * T * (1 - p) = T := by
  noncomm_ring

/-- The $2 \times 2$ Peirce representation matrix
$\begin{pmatrix} p T p & p T (1 - p) \\ (1 - p) T p & (1 - p) T (1 - p) \end{pmatrix}_p$
of $T \in R$ with respect to an idempotent $p \in R$ (Section 1 of `arXiv:2203.09086`). -/
def peirceBlockMatrix (p T : R) : Matrix (Fin 2) (Fin 2) R :=
  !![p * T * p, p * T * (1 - p);
     (1 - p) * T * p, (1 - p) * T * (1 - p)]

/-- Sum of the four entries of `peirceBlockMatrix p T` recovers $T$. -/
theorem sum_entries_peirceBlockMatrix (p T : R) :
    peirceBlockMatrix p T 0 0 + peirceBlockMatrix p T 0 1 +
      peirceBlockMatrix p T 1 0 + peirceBlockMatrix p T 1 1 = T :=
  peirce_four_sum_eq p T

/-- For an idempotent $p \in R$, `peirceBlockMatrix p` respects multiplication:
$(S T)_p = S_p T_p$. -/
theorem peirceBlockMatrix_mul {p : R} (hp : IsIdempotentElem p) (S T : R) :
    peirceBlockMatrix p (S * T) = peirceBlockMatrix p S * peirceBlockMatrix p T := by
  have hsum : p * p + (1 - p) * (1 - p) = 1 := by
    calc p * p + (1 - p) * (1 - p) = 1 - p + (p * p - p) + p * p := by noncomm_ring
      _ = 1 := by rw [hp.eq, sub_self, add_zero, sub_add_cancel]
  dsimp [peirceBlockMatrix]
  rw [mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_
  · change p * (S * T) * p = p * S * p * (p * T * p) + p * S * (1 - p) * ((1 - p) * T * p)
    calc p * (S * T) * p = p * S * (p * p + (1 - p) * (1 - p)) * T * p := by
          rw [hsum]; noncomm_ring
      _ = p * S * p * (p * T * p) + p * S * (1 - p) * ((1 - p) * T * p) := by noncomm_ring
  · change p * (S * T) * (1 - p) =
      p * S * p * (p * T * (1 - p)) + p * S * (1 - p) * ((1 - p) * T * (1 - p))
    calc p * (S * T) * (1 - p) = p * S * (p * p + (1 - p) * (1 - p)) * T * (1 - p) := by
          rw [hsum]; noncomm_ring
      _ = p * S * p * (p * T * (1 - p)) + p * S * (1 - p) * ((1 - p) * T * (1 - p)) := by
          noncomm_ring
  · change (1 - p) * (S * T) * p =
      (1 - p) * S * p * (p * T * p) + (1 - p) * S * (1 - p) * ((1 - p) * T * p)
    calc (1 - p) * (S * T) * p = (1 - p) * S * (p * p + (1 - p) * (1 - p)) * T * p := by
          rw [hsum]; noncomm_ring
      _ = (1 - p) * S * p * (p * T * p) + (1 - p) * S * (1 - p) * ((1 - p) * T * p) := by
          noncomm_ring
  · change (1 - p) * (S * T) * (1 - p) =
      (1 - p) * S * p * (p * T * (1 - p)) + (1 - p) * S * (1 - p) * ((1 - p) * T * (1 - p))
    calc (1 - p) * (S * T) * (1 - p) =
        (1 - p) * S * (p * p + (1 - p) * (1 - p)) * T * (1 - p) := by
          rw [hsum]; noncomm_ring
      _ = (1 - p) * S * p * (p * T * (1 - p)) +
            (1 - p) * S * (1 - p) * ((1 - p) * T * (1 - p)) := by
          noncomm_ring

end MatrixFin2Helpers

/-! ### 3. Anti-Triangular Block Matrices, Similarity Units, and Transpose Duality -/

section BlockMatrixCarriers

variable {R : Type*} [Ring R]

/-- The anti-triangular $2 \times 2$ block matrix
$M = \begin{pmatrix} E & I \\ F & 0 \end{pmatrix}$ studied in Theorem 2.1 and Corollary 2.4. -/
def antiTriangularRightId (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![E, 1; F, 0]

/-- The anti-triangular $2 \times 2$ block matrix
$M = \begin{pmatrix} E & F \\ I & 0 \end{pmatrix}$ studied in Corollary 2.2, Theorem 2.3, and
Corollary 2.5. -/
def antiTriangularLeftId (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![E, F; 1, 0]

/-- The anti-triangular $2 \times 2$ block matrix with identical subblocks
$M = \begin{pmatrix} E & F \\ F & 0 \end{pmatrix}$ studied in Section 3 (Theorem 3.1 and
Corollaries 3.2–3.4). -/
def identicalSubblockMatrix (E F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![E, F; F, 0]

/-- The similarity unit $P = \begin{pmatrix} 0 & I \\ I & -E \end{pmatrix}$ with inverse
$P^{-1} = \begin{pmatrix} E & I \\ I & 0 \end{pmatrix}$ used in the proofs of Corollary 2.2
and Corollary 2.4. -/
def antiTriangularSimUnit (E : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, -E]
  inv := !![E, 1; 1, 0]
  val_inv := by
    rw [mul_eta_fin2, one_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring
  inv_val := by
    rw [mul_eta_fin2, one_eta_fin2]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring

@[simp]
theorem antiTriangularSimUnit_val (E : R) :
    (antiTriangularSimUnit E : Matrix (Fin 2) (Fin 2) R) = !![0, 1; 1, -E] := rfl

@[simp]
theorem antiTriangularSimUnit_inv_val (E : R) :
    (↑(antiTriangularSimUnit E)⁻¹ : Matrix (Fin 2) (Fin 2) R) = !![E, 1; 1, 0] := rfl

/-- Similarity identity $M = P^{-1} N P$ relating `antiTriangularLeftId E F` and
`antiTriangularRightId E F` (proof of Corollary 2.2, line 354 of `arXiv:2203.09086`). -/
theorem antiTriangularLeftId_eq_inv_mul_antiTriangularRightId_mul (E F : R) :
    antiTriangularLeftId E F =
      (↑(antiTriangularSimUnit E)⁻¹ : Matrix (Fin 2) (Fin 2) R) *
        antiTriangularRightId E F * (antiTriangularSimUnit E : Matrix (Fin 2) (Fin 2) R) := by
  simp only [antiTriangularLeftId, antiTriangularRightId, antiTriangularSimUnit_val,
    antiTriangularSimUnit_inv_val, mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring

/-- Similarity identity $M = P N P^{-1}$ relating `antiTriangularRightId E F` and
`antiTriangularLeftId E F` (proof of Corollary 2.4, line 464 of `arXiv:2203.09086`). -/
theorem antiTriangularRightId_eq_mul_antiTriangularLeftId_mul_inv (E F : R) :
    antiTriangularRightId E F =
      (antiTriangularSimUnit E : Matrix (Fin 2) (Fin 2) R) *
        antiTriangularLeftId E F * (↑(antiTriangularSimUnit E)⁻¹ : Matrix (Fin 2) (Fin 2) R) := by
  simp only [antiTriangularLeftId, antiTriangularRightId, antiTriangularSimUnit_val,
    antiTriangularSimUnit_inv_val, mul_eta_fin2]
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> noncomm_ring

/-- Opposite-ring transpose of a $2 \times 2$ block matrix:
$M^T = \begin{pmatrix} \mathrm{op}(M_{00}) & \mathrm{op}(M_{10}) \\
\mathrm{op}(M_{01}) & \mathrm{op}(M_{11}) \end{pmatrix} \in M_2(R^{\mathrm{op}})$. -/
def opTranspose (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) Rᵐᵒᵖ :=
  !![op (M 0 0), op (M 1 0); op (M 0 1), op (M 1 1)]

/-- `opTranspose` reverses multiplication order: $(M N)^T = N^T M^T$. -/
theorem opTranspose_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    opTranspose (M * N) = opTranspose N * opTranspose M := by
  have hM : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
    refine matrix_fin2_ext rfl rfl rfl rfl
  have hN : N = !![N 0 0, N 0 1; N 1 0, N 1 1] := by
    refine matrix_fin2_ext rfl rfl rfl rfl
  conv_lhs => rw [hM, hN, mul_eta_fin2]
  dsimp [opTranspose]
  rw [mul_eta_fin2]

/-- Bundled ring equivalence $M_2(R) \simeq+* M_2(R^{\mathrm{op}})^{\mathrm{op}}$ given by
$M \mapsto \mathrm{op}(M^T)$, formalizing the transpose duality used in Theorem 2.3 and
Corollary 3.2 of `arXiv:2203.09086`. -/
def opTransposeRingEquiv :
    Matrix (Fin 2) (Fin 2) R ≃+* (Matrix (Fin 2) (Fin 2) Rᵐᵒᵖ)ᵐᵒᵖ where
  toFun M := op (opTranspose M)
  invFun M :=
    let N := unop M
    !![unop (N 0 0), unop (N 1 0); unop (N 0 1), unop (N 1 1)]
  left_inv M := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl
  right_inv M := by
    apply unop_injective
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl
  map_mul' M N := by
    rw [← op_mul, opTranspose_mul]
  map_add' M N := by
    apply unop_injective
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl

/-- `op : R → Rᵐᵒᵖ` preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_op_iff {a x : R} {k : ℕ} :
    IsDrazinInverseOf (op a) (op x) k ↔ IsDrazinInverseOf a x k := by
  simp only [isDrazinInverseOf_iff, Commute, SemiconjBy, ← op_mul, ← op_pow, op_inj]
  refine ⟨fun ⟨hc, hxax, hpow⟩ ↦ ?_, fun ⟨hc, hxax, hpow⟩ ↦ ?_⟩
  · have hc' : Commute a x := hc.symm
    refine ⟨hc', by rwa [mul_assoc], ?_⟩
    calc a ^ k * x * a = a ^ k * (a * x) := by rw [mul_assoc, hc'.eq]
      _ = (a ^ k * a) * x := by rw [mul_assoc]
      _ = (a * a ^ k) * x := by rw [← pow_succ, ← pow_succ']
      _ = a * (x * a ^ k) := by rw [mul_assoc, (hc'.pow_left k).eq]
      _ = a ^ k := hpow
  · have hc' : Commute a x := hc
    refine ⟨hc.symm, by rwa [← mul_assoc], ?_⟩
    calc a * (x * a ^ k) = a * (a ^ k * x) := by rw [(hc'.pow_left k).eq]
      _ = (a * a ^ k) * x := by rw [mul_assoc]
      _ = (a ^ k * a) * x := by rw [← pow_succ', ← pow_succ]
      _ = a ^ k * (x * a) := by rw [mul_assoc, hc'.eq]
      _ = a ^ k * x * a := by rw [mul_assoc]
      _ = a ^ k := hpow

@[scoped simp]
theorem isDrazinInvertible_op_iff {a : R} :
    IsDrazinInvertible (op a) ↔ IsDrazinInvertible a :=
  ⟨fun ⟨y, k, hy⟩ ↦ ⟨unop y, k, isDrazinInverseOf_op_iff.mp hy⟩,
   fun ⟨x, k, hx⟩ ↦ ⟨op x, k, isDrazinInverseOf_op_iff.mpr hx⟩⟩

@[scoped simp]
theorem isGroupInvertible_op_iff {a : R} :
    IsGroupInvertible (op a) ↔ IsGroupInvertible a :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨unop y, isDrazinInverseOf_op_iff.mp hy⟩,
   fun ⟨x, hx⟩ ↦ ⟨op x, isDrazinInverseOf_op_iff.mpr hx⟩⟩

@[scoped simp]
theorem drazinInverse_op (a : R) : drazinInverse (op a) = op (drazinInverse a) := by
  by_cases ha : IsDrazinInvertible a
  · exact (isDrazinInverseOf_op_iff.mpr
      ha.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have ha' : ¬ IsDrazinInvertible (op a) := by rwa [isDrazinInvertible_op_iff]
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha,
      drazinInverse_eq_zero_of_not_isDrazinInvertible ha', op_zero]

@[scoped simp]
theorem drazinSpectralIdempotent_op (a : R) :
    drazinSpectralIdempotent (op a) = op (drazinSpectralIdempotent a) := by
  rw [drazinSpectralIdempotent_def, drazinSpectralIdempotent_def, drazinInverse_op,
    op_sub, op_one, ← op_mul, (commute_drazinInverse a).eq]

/-- `opTranspose` preserves and reflects `IsDrazinInverseOf`. -/
theorem isDrazinInverseOf_opTranspose_iff {M X : Matrix (Fin 2) (Fin 2) R} {k : ℕ} :
    IsDrazinInverseOf (opTranspose M) (opTranspose X) k ↔ IsDrazinInverseOf M X k := by
  rw [← isDrazinInverseOf_op_iff (R := Matrix (Fin 2) (Fin 2) Rᵐᵒᵖ)]
  exact isDrazinInverseOf_map_iff_of_injective opTransposeRingEquiv.injective

@[simp]
theorem isDrazinInvertible_opTranspose_iff {M : Matrix (Fin 2) (Fin 2) R} :
    IsDrazinInvertible (opTranspose M) ↔ IsDrazinInvertible M :=
  ⟨fun ⟨Y, k, hY⟩ ↦
    let X : Matrix (Fin 2) (Fin 2) R :=
      !![unop (Y 0 0), unop (Y 1 0); unop (Y 0 1), unop (Y 1 1)]
    have hXY : opTranspose X = Y := by
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl
    ⟨X, k, isDrazinInverseOf_opTranspose_iff.mp (hXY ▸ hY)⟩,
   fun ⟨X, k, hX⟩ ↦ ⟨opTranspose X, k, isDrazinInverseOf_opTranspose_iff.mpr hX⟩⟩

@[simp]
theorem isGroupInvertible_opTranspose_iff {M : Matrix (Fin 2) (Fin 2) R} :
    IsGroupInvertible (opTranspose M) ↔ IsGroupInvertible M :=
  ⟨fun ⟨Y, hY⟩ ↦
    let X : Matrix (Fin 2) (Fin 2) R :=
      !![unop (Y 0 0), unop (Y 1 0); unop (Y 0 1), unop (Y 1 1)]
    have hXY : opTranspose X = Y := by
      refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl
    ⟨X, isDrazinInverseOf_opTranspose_iff.mp (hXY ▸ hY)⟩,
   fun ⟨X, hX⟩ ↦ ⟨opTranspose X, isDrazinInverseOf_opTranspose_iff.mpr hX⟩⟩

@[simp]
theorem drazinInverse_opTranspose (M : Matrix (Fin 2) (Fin 2) R) :
    drazinInverse (opTranspose M) = opTranspose (drazinInverse M) := by
  by_cases hM : IsDrazinInvertible M
  · exact (isDrazinInverseOf_opTranspose_iff.mpr
      hM.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm
  · have hM' : ¬ IsDrazinInvertible (opTranspose M) := by rwa [isDrazinInvertible_opTranspose_iff]
    rw [drazinInverse_eq_zero_of_not_isDrazinInvertible hM,
      drazinInverse_eq_zero_of_not_isDrazinInvertible hM']
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl

@[simp]
theorem opTranspose_antiTriangularLeftId (E F : R) :
    opTranspose (antiTriangularLeftId E F) = antiTriangularRightId (op E) (op F) := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl

@[simp]
theorem opTranspose_antiTriangularRightId (E F : R) :
    opTranspose (antiTriangularRightId E F) = antiTriangularLeftId (op E) (op F) := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl

@[simp]
theorem opTranspose_identicalSubblockMatrix (E F : R) :
    opTranspose (identicalSubblockMatrix E F) = identicalSubblockMatrix (op E) (op F) := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> rfl

end BlockMatrixCarriers

/-! ### 4. Product Banach-Space Bounded Linear Operator Representation -/

section ProductOperatorMatrix

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Action of a $2 \times 2$ block operator matrix `M : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)` as a
bounded linear operator on the product normed space $X \times X$. -/
def toProdCLM (M : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)) : (X × X) →L[𝕜] (X × X) :=
  ((M 0 0).comp (ContinuousLinearMap.fst 𝕜 X X) +
    (M 0 1).comp (ContinuousLinearMap.snd 𝕜 X X)).prod
  ((M 1 0).comp (ContinuousLinearMap.fst 𝕜 X X) +
    (M 1 1).comp (ContinuousLinearMap.snd 𝕜 X X))

@[simp]
theorem toProdCLM_apply (M : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)) (v : X × X) :
    toProdCLM M v = (M 0 0 v.1 + M 0 1 v.2, M 1 0 v.1 + M 1 1 v.2) := rfl

/-- Extraction of the $2 \times 2$ block operator matrix in `Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)`
from a bounded linear operator `T : (X × X) →L[𝕜] (X × X)`. -/
def ofProdCLM (T : (X × X) →L[𝕜] (X × X)) : Matrix (Fin 2) (Fin 2) (X →L[𝕜] X) :=
  !![(ContinuousLinearMap.fst 𝕜 X X).comp (T.comp (ContinuousLinearMap.inl 𝕜 X X)),
     (ContinuousLinearMap.fst 𝕜 X X).comp (T.comp (ContinuousLinearMap.inr 𝕜 X X));
     (ContinuousLinearMap.snd 𝕜 X X).comp (T.comp (ContinuousLinearMap.inl 𝕜 X X)),
     (ContinuousLinearMap.snd 𝕜 X X).comp (T.comp (ContinuousLinearMap.inr 𝕜 X X))]

/-- Canonical ring isomorphism between $2 \times 2$ block operator matrices
`Matrix (Fin 2) (Fin 2) (X →L[𝕜] X)` and bounded linear operators `(X × X) →L[𝕜] (X × X)`. -/
def prodCLMRingEquiv :
    Matrix (Fin 2) (Fin 2) (X →L[𝕜] X) ≃+* ((X × X) →L[𝕜] (X × X)) where
  toFun := toProdCLM
  invFun := ofProdCLM
  left_inv M := by
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    · ext x; simp [ofProdCLM, toProdCLM]
  right_inv T := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    have hxy : (x, y) = (x, 0) + (0, y) := by simp
    have hT : T (x, y) = T (x, 0) + T (0, y) := by rw [hxy, map_add]
    rw [hT]
    ext <;> simp [toProdCLM, ofProdCLM]
  map_mul' M N := by
    have hM : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
      refine matrix_fin2_ext rfl rfl rfl rfl
    have hN : N = !![N 0 0, N 0 1; N 1 0, N 1 1] := by
      refine matrix_fin2_ext rfl rfl rfl rfl
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    conv_lhs => rw [hM, hN, mul_eta_fin2]
    ext <;> simp [toProdCLM, add_assoc, add_left_comm, add_comm]
  map_add' M N := by
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    ext <;> simp [toProdCLM, add_left_comm, add_comm]

/-- Action of a finite matrix `M : Matrix (Fin n) (Fin n) 𝕜` as a bounded linear operator on
`Fin n → 𝕜`. -/
def matrixToCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) :
    (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin n, M i j • ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin n ↦ 𝕜) j

@[simp]
theorem matrixToCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝕜) (v : Fin n → 𝕜) (i : Fin n) :
    matrixToCLM M v i = ∑ j : Fin n, M i j * v j := by
  simp [matrixToCLM, smul_eq_mul]

/-- Matrix representation of a bounded linear operator `T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)`. -/
def clmToMatrix {n : ℕ} (T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ T (Pi.single j 1) i

/-- Canonical ring isomorphism between `Matrix (Fin n) (Fin n) 𝕜` and bounded linear operators
`(Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)`. -/
def matrixToCLMRingEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 ≃+* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) where
  toFun := matrixToCLM
  invFun := clmToMatrix
  left_inv M := by
    ext i j
    simp [clmToMatrix, matrixToCLM_apply, Pi.single_apply]
  right_inv T := by
    apply ContinuousLinearMap.ext; intro v; ext i
    have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : 𝕜) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp [matrixToCLM_apply, clmToMatrix, map_sum, map_smul, Finset.sum_apply, mul_comm]
  map_mul' M N := by
    apply ContinuousLinearMap.ext; intro v; ext i
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, matrixToCLM_apply,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  map_add' M N := by
    apply ContinuousLinearMap.ext; intro v; ext i
    simp [matrixToCLM_apply, add_mul, Finset.sum_add_distrib]

end ProductOperatorMatrix

end Papers.arxiv_2203_09086
