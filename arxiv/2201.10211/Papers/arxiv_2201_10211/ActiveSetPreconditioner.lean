module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Jacek Gondzio, and
   Dionysios S. Kalogerias, "An active-set method for sparse approximations. Part I: Separable
   $\ell_1$ terms", arXiv:2201.10211v2, https://arxiv.org/abs/2201.10211. Original paper copyright
   (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2201_10211.ProximalMultiplier
public import Papers.arxiv_2201_10211.SaddlePreconditioner

import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Active-Set Semismooth Newton Schur Reduction and Diagonal-Dropping Preconditioning

This module formalizes under standard Lean axioms the active-set block reduction, exact Schur
elimination, diagonal-dropping block-diagonal preconditioner, and penalty-robust spectral
enclosures for the semismooth Newton (`SSN`) linear systems in Spyridon Pougkakiotis, Jacek
Gondzio, and Dionysios S. Kalogerias, *An active-set method for sparse approximations. Part I:
Separable $\ell_1$ terms* (`arXiv:2201.10211v2`, Sections 3.1–3.2):

1. **Explicit Clarke-choice matrices, regularized Hessian, and full SSN saddle system**:
   `ssnBoxDiag`, `ssnProxDiag`, `ssnHessian`, `ssnPrimalBlock`, `ssnSaddleMatrix`, and
   `ssnSaddleRHS`, proving diagonal idempotence, symmetry, and positive definiteness of
   `ssnHessian` under $Q \succeq 0$, $\beta > 0$, and $\rho > 0$.
2. **Active/inactive partition, orthogonal permutation, and exact SQD Schur reduction**:
   `ssnActiveIndices`, `ssnInactiveIndices`, `ssnPermEquiv`, `ssnPermMatrix`, `ssnInactiveDir`,
   `ssnReducedMatrix`, and `ssnReducedRHS`, establishing orthogonality of `ssnPermMatrix`, permuted
   block identities, nonsingularity of the symmetric quasi-definite reduced matrix, the exact
   equivalence `ssn_saddle_system_iff_reduced_system`, and unique solvability of the full SSN
   saddle system.
3. **Diagonal-dropping preconditioner, approximate Schur bounds, and preconditioned spectrum**:
   `ssnInteriorActiveSet`, `ssnDropDiagMatrix`, `ssnApproxSchurFull`, `ssnApproxSchurDropped`, and
   `ssnBlockPrecond`, proving `ssn_schur_eigenvalue_bounds`,
   `ssn_preconditioned_spectrum_enclosure`, `ssn_preconditioned_spectrum_empty_active`,
   `ssn_preconditioned_spectrum_uniform_bound`, and `exists_ssn_active_set_preconditioner_witness`.

## Main declarations

- `ssnBoxDiag`, `ssnProxDiag`, `ssnProxDiag_mul_self`, `ssnHessian`, `isSymm_ssnHessian`,
  `posDef_ssnHessian`, `ssnPrimalBlock`, `ssnSaddleMatrix`, `ssnSaddleRHS`.
- `ssnActiveIndices`, `ssnInactiveIndices`, `ssnPermEquiv`, `ssnPermMatrix`,
  `ssnPermMatrix_transpose_mul_self`, `ssnPermMatrix_mul_transpose_self`,
  `mul_ssnProxDiag_mul_ssnPermMatrix`, `ssnPermMatrix_transpose_mul_ssnPrimalBlock_mul`,
  `ssnInactiveDir`, `ssnReducedMatrix`, `ssnReducedRHS`, `isSymm_ssnReducedMatrix`,
  `isUnit_ssnReducedMatrix`, `ssn_saddle_system_iff_reduced_system`, `isUnit_ssnSaddleMatrix`,
  `existsUnique_ssn_saddle_system`.
- `ssnInteriorActiveSet`, `ssnDropDiagMatrix`, `ssnDropDiagMatrix_apply_self_eq_ite_open_interval`,
  `ssnApproxSchurFull`, `ssnApproxSchurDropped`, `ssnApproxSchurDropped_eq_mul_ssnDropDiagMatrix`,
  `ssnBlockPrecond`, `posDef_ssnBlockPrecond`, `ssn_schur_complex_spectrum_real`,
  `ssn_schur_eigenvalue_bounds`, `ssn_preconditioned_complex_spectrum_real`,
  `ssn_preconditioned_spectrum_enclosure`, `ssn_preconditioned_spectrum_empty_active`,
  `ssn_preconditioned_spectrum_uniform_bound`, `exists_ssn_active_set_preconditioner_witness`.

## Source correspondence

Anchored to `SSN_PMM_report.tex` (`arXiv:2201.10211v2`, Sections 3.1–3.2):
- Equations `(3.5)` (`\label{eqn: Clarke subdifferential of projection choice}`) and `(3.6)`
  (`\label{eqn: explicit SSN linear system}`): `ssnBoxDiag`, `ssnProxDiag`, `ssnHessian`,
  `ssnPrimalBlock`, `ssnSaddleMatrix`, `ssnSaddleRHS`.
- Active/inactive partition, permutation identities, and reduced SQD system `(3.7)`
  (`\label{eqn: detailed explicit SSN linear system}`): `ssnActiveIndices`, `ssnInactiveIndices`,
  `ssnPermEquiv`, `ssnPermMatrix`, `ssnInactiveDir`, `ssnReducedMatrix`, `ssnReducedRHS`,
  `ssn_saddle_system_iff_reduced_system`, `isUnit_ssnSaddleMatrix`.
- Section 3.2 preconditioner `(3.8)` (`\label{eqn: preconditioner for explicit SSN linear system}`),
  dropping matrix `(3.9)` (`\label{eqn: preconditioner dropping matrix E}`), Lemma 3.1
  (`\label{lemma: spectral properties of approximate preconditioned Schur complement}`), Theorem 3.2
  (`\label{thm: spectral properties of preconditioned matrix}`), and penalty-robustness remark:
  `ssnInteriorActiveSet`, `ssnDropDiagMatrix`, `ssnApproxSchurFull`, `ssnApproxSchurDropped`,
  `ssnBlockPrecond`, `ssn_schur_eigenvalue_bounds`, `ssn_preconditioned_spectrum_enclosure`,
  `ssn_preconditioned_spectrum_empty_active`, `ssn_preconditioned_spectrum_uniform_bound`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators InnerProductSpace MatrixOrder

namespace Papers.arxiv_2201_10211

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "SqMat " n:arg => Matrix (Fin n) (Fin n) ℝ
local notation "Mat[" m ", " n "]" => Matrix (Fin m) (Fin n) ℝ

/-! ### 1. Explicit SSN Clarke-Choice Matrices, Regularized Hessian, and Full Saddle System -/

section ExplicitSSNMatrices

variable {n m : ℕ}

/-- Diagonal indicator matrix $B_{k_j}$ selecting coordinates where $\beta^{-1} z_k + x$ lies
strictly inside the open box $(l_i, u_i)$. -/
noncomputable def ssnBoxDiag (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) : SqMat n :=
  Matrix.diagonal fun i ↦
    if l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i then (1 : ℝ) else 0

theorem ssnBoxDiag_def (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) :
    ssnBoxDiag l u β zk x = Matrix.diagonal fun i ↦
      if l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i then (1 : ℝ)
      else 0 := rfl

@[simp, grind =] theorem ssnBoxDiag_apply_self (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n)
    (i : Fin n) : ssnBoxDiag l u β zk x i i =
      if l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i then (1 : ℝ)
      else 0 := Matrix.diagonal_apply_eq _ _

@[simp, grind =] theorem ssnBoxDiag_apply_of_ne (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n)
    {i j : Fin n} (h : i ≠ j) : ssnBoxDiag l u β zk x i j = 0 := Matrix.diagonal_apply_ne _ h

/-- `ssnBoxDiag` is a diagonal matrix. -/
theorem isDiag_ssnBoxDiag (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) :
    (ssnBoxDiag l u β zk x).IsDiag := Matrix.isDiag_diagonal _

/-- `ssnBoxDiag` is symmetric. -/
theorem isSymm_ssnBoxDiag (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) :
    (ssnBoxDiag l u β zk x).IsSymm := Matrix.isSymm_diagonal _

/-- `ssnBoxDiag` is an orthogonal diagonal projector (`B * B = B`). -/
@[simp, grind =] theorem ssnBoxDiag_mul_self (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) :
    ssnBoxDiag l u β zk x * ssnBoxDiag l u β zk x = ssnBoxDiag l u β zk x := by
  rw [ssnBoxDiag_def, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> ring

/-- Every diagonal entry of `ssnBoxDiag` is either `1` or `0`. -/
theorem ssnBoxDiag_diag_eq_one_or_zero (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) (i : Fin n) :
    ssnBoxDiag l u β zk x i i = 1 ∨ ssnBoxDiag l u β zk x i i = 0 := by
  rw [ssnBoxDiag_apply_self]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Every diagonal entry of `ssnBoxDiag` lies in `[0, 1]`. -/
theorem ssnBoxDiag_diag_bounds (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) (i : Fin n) :
    0 ≤ ssnBoxDiag l u β zk x i i ∧ ssnBoxDiag l u β zk x i i ≤ 1 := by
  rcases ssnBoxDiag_diag_eq_one_or_zero l u β zk x i with h | h <;> rw [h] <;> norm_num

theorem ssnBoxDiag_diag_eq_one_iff (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) (i : Fin n) :
    ssnBoxDiag l u β zk x i i = 1 ↔
      l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i := by
  rw [ssnBoxDiag_apply_self]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hp ↦ (h hp).elim⟩

theorem ssnBoxDiag_diag_eq_zero_iff (l u : Fin n → EReal) (β : ℝ) (zk x : Euc n) (i : Fin n) :
    ssnBoxDiag l u β zk x i i = 0 ↔
      ¬ (l i < ((β⁻¹ • zk + x) i : EReal) ∧ ((β⁻¹ • zk + x) i : EReal) < u i) := by
  rw [ssnBoxDiag_apply_self]; split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hn ↦ (hn h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- Diagonal indicator matrix $\widehat{B}_{k_j}$ selecting active proximal soft-thresholding
coordinates where $|(x - \zeta r(x, y))_i| > \zeta D_{i,i}$ or $D_{i,i} = 0$. -/
noncomputable def ssnProxDiag (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : SqMat n :=
  Matrix.diagonal fun i ↦
    if ζ * D i i < |(x - ζ • pmmResidual c Q l u A ρ β xk zk x y) i| ∨ D i i = 0 then (1 : ℝ)
    else 0

theorem ssnProxDiag_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnProxDiag c Q D l u A ρ β ζ xk zk x y = Matrix.diagonal fun i ↦
      if ζ * D i i < |(x - ζ • pmmResidual c Q l u A ρ β xk zk x y) i| ∨ D i i = 0 then (1 : ℝ)
      else 0 := rfl

@[simp, grind =] theorem ssnProxDiag_apply_self (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (i : Fin n) :
    ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i =
      if ζ * D i i < |(x - ζ • pmmResidual c Q l u A ρ β xk zk x y) i| ∨ D i i = 0 then (1 : ℝ)
      else 0 := Matrix.diagonal_apply_eq _ _

@[simp, grind =] theorem ssnProxDiag_apply_of_ne (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) {i j : Fin n} (h : i ≠ j) :
    ssnProxDiag c Q D l u A ρ β ζ xk zk x y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- `ssnProxDiag` is a diagonal matrix. -/
theorem isDiag_ssnProxDiag (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    (ssnProxDiag c Q D l u A ρ β ζ xk zk x y).IsDiag := Matrix.isDiag_diagonal _

/-- `ssnProxDiag` is symmetric. -/
theorem isSymm_ssnProxDiag (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    (ssnProxDiag c Q D l u A ρ β ζ xk zk x y).IsSymm := Matrix.isSymm_diagonal _

/-- Idempotence $\widehat{B}_{k_j}^2 = \widehat{B}_{k_j}$ of `ssnProxDiag`. -/
@[simp, grind =] theorem ssnProxDiag_mul_self (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnProxDiag c Q D l u A ρ β ζ xk zk x y * ssnProxDiag c Q D l u A ρ β ζ xk zk x y =
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y := by
  rw [ssnProxDiag_def, Matrix.diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> ring

/-- Every diagonal entry of `ssnProxDiag` is either `1` or `0`. -/
theorem ssnProxDiag_diag_eq_one_or_zero (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (i : Fin n) :
    ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i = 1 ∨
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i = 0 := by
  rw [ssnProxDiag_apply_self]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Every diagonal entry of `ssnProxDiag` lies in `[0, 1]`. -/
theorem ssnProxDiag_diag_bounds (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (i : Fin n) :
    0 ≤ ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i ∧
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i ≤ 1 := by
  rcases ssnProxDiag_diag_eq_one_or_zero c Q D l u A ρ β ζ xk zk x y i with h | h <;>
    rw [h] <;> norm_num

private lemma mul_ssnProxDiag_apply {ι : Type*} (M : Matrix ι (Fin n) ℝ) (c : Euc n)
    (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n)
    (y : Euc m) (k : ι) (j : Fin n) :
    (M * ssnProxDiag c Q D l u A ρ β ζ xk zk x y) k j =
      M k j * ssnProxDiag c Q D l u A ρ β ζ xk zk x y j j := by
  rw [ssnProxDiag_def, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]

private lemma ssnProxDiag_mul_apply {ι : Type*} (M : Matrix (Fin n) ι ℝ) (c : Euc n)
    (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n)
    (y : Euc m) (i : Fin n) (k : ι) :
    (ssnProxDiag c Q D l u A ρ β ζ xk zk x y * M) i k =
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i * M i k := by
  rw [ssnProxDiag_def, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]

private lemma ssnProxDiag_mulVec_apply (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (v : Fin n → ℝ) (i : Fin n) :
    (ssnProxDiag c Q D l u A ρ β ζ xk zk x y *ᵥ v) i =
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i * v i := by
  rw [ssnProxDiag_def, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

/-- Regularized SSN primal Hessian $H_{k_j} = Q + (\beta + \rho^{-1}) I_n - \beta B_{k_j}$. -/
noncomputable def ssnHessian (Q : SqMat n) (l u : Fin n → EReal) (ρ β : ℝ)
    (zk x : Euc n) : SqMat n :=
  Q + (β + ρ⁻¹) • 1 - β • ssnBoxDiag l u β zk x

theorem ssnHessian_def (Q : SqMat n) (l u : Fin n → EReal) (ρ β : ℝ) (zk x : Euc n) :
    ssnHessian Q l u ρ β zk x = Q + (β + ρ⁻¹) • 1 - β • ssnBoxDiag l u β zk x := rfl

@[simp, grind =] theorem ssnHessian_apply_self (Q : SqMat n) (l u : Fin n → EReal) (ρ β : ℝ)
    (zk x : Euc n) (i : Fin n) :
    ssnHessian Q l u ρ β zk x i i = Q i i + (β + ρ⁻¹) - β * ssnBoxDiag l u β zk x i i := by
  simp [ssnHessian_def]

@[simp, grind =] theorem ssnHessian_apply_of_ne (Q : SqMat n) (l u : Fin n → EReal) (ρ β : ℝ)
    (zk x : Euc n) {i j : Fin n} (h : i ≠ j) :
    ssnHessian Q l u ρ β zk x i j = Q i j := by simp [ssnHessian_def, Matrix.one_apply_ne h, h]

/-- Off-diagonal entries of `ssnHessian` coincide identically with `offDiagPart Q`. -/
@[simp, grind =] theorem offDiagPart_ssnHessian (Q : SqMat n) (l u : Fin n → EReal) (ρ β : ℝ)
    (zk x : Euc n) : offDiagPart (ssnHessian Q l u ρ β zk x) = offDiagPart Q := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- If `Q` is symmetric, then `ssnHessian Q l u ρ β zk x` is symmetric. -/
theorem isSymm_ssnHessian {Q : SqMat n} (hQ : Q.IsSymm) (l u : Fin n → EReal) (ρ β : ℝ)
    (zk x : Euc n) : (ssnHessian Q l u ρ β zk x).IsSymm :=
  (hQ.add (Matrix.isSymm_one.smul (β + ρ⁻¹))).sub ((isSymm_ssnBoxDiag l u β zk x).smul β)

/-- Diagonal lower bound $Q_{i,i} + \rho^{-1} \le (H_{k_j})_{i,i}$ whenever $0 \le \beta$. -/
theorem ssnHessian_diag_ge (Q : SqMat n) (l u : Fin n → EReal) (ρ : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (zk x : Euc n) (i : Fin n) : Q i i + ρ⁻¹ ≤ ssnHessian Q l u ρ β zk x i i := by
  rw [ssnHessian_apply_self]
  linarith [mul_le_mul_of_nonneg_left (ssnBoxDiag_diag_bounds l u β zk x i).2 hβ]

/-- If `Q` is positive semidefinite, `0 < ρ`, and `0 < β`, then `ssnHessian Q l u ρ β zk x` is
positive definite. -/
theorem posDef_ssnHessian {Q : SqMat n} (hQ : Q.PosSemidef) (l u : Fin n → EReal)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (zk x : Euc n) :
    (ssnHessian Q l u ρ β zk x).PosDef := by
  let d : Fin n → ℝ := fun i ↦ β + ρ⁻¹ - β * ssnBoxDiag l u β zk x i i
  have hsplit : ssnHessian Q l u ρ β zk x = Q + Matrix.diagonal d := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [d, add_sub_assoc]
    · simp [hij]
  have hd_pos : ∀ i : Fin n, 0 < d i := fun i ↦ by
    have hb := mul_le_mul_of_nonneg_left (ssnBoxDiag_diag_bounds l u β zk x i).2 hβ.le
    dsimp [d]; linarith [inv_pos.mpr hρ]
  rw [hsplit]; exact Matrix.PosDef.posSemidef_add hQ (Matrix.PosDef.diagonal hd_pos)

/-- Primal top-left block $G_{k_j} = (I_n - \widehat{B}_{k_j}) + \zeta \widehat{B}_{k_j} H_{k_j}$
of the explicit SSN linear system. -/
noncomputable def ssnPrimalBlock (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : SqMat n :=
  (1 - ssnProxDiag c Q D l u A ρ β ζ xk zk x y) +
    ζ • (ssnProxDiag c Q D l u A ρ β ζ xk zk x y * ssnHessian Q l u ρ β zk x)

theorem ssnPrimalBlock_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnPrimalBlock c Q D l u A ρ β ζ xk zk x y =
      (1 - ssnProxDiag c Q D l u A ρ β ζ xk zk x y) +
        ζ • (ssnProxDiag c Q D l u A ρ β ζ xk zk x y * ssnHessian Q l u ρ β zk x) := rfl

/-- Full $(n + m) \times (n + m)$ saddle-point coefficient matrix $M_{k_j}$ of the explicit SSN
linear system. -/
noncomputable def ssnSaddleMatrix (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (-ssnPrimalBlock c Q D l u A ρ β ζ xk zk x y)
    (ζ • (ssnProxDiag c Q D l u A ρ β ζ xk zk x y * Aᵀ)) (ζ • A) ((ζ * β⁻¹) • 1)

theorem ssnSaddleMatrix_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y =
      Matrix.fromBlocks (-ssnPrimalBlock c Q D l u A ρ β ζ xk zk x y)
        (ζ • (ssnProxDiag c Q D l u A ρ β ζ xk zk x y * Aᵀ)) (ζ • A) ((ζ * β⁻¹) • 1) := rfl

/-- Right-hand side vector of the explicit $(n + m) \times (n + m)$ SSN saddle-point system. -/
noncomputable def ssnSaddleRHS (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    Fin n ⊕ Fin m → ℝ :=
  Sum.elim (x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)).ofLp
    (ζ • (b - A.toEuclideanLin x - β⁻¹ • (y - yk))).ofLp

theorem ssnSaddleRHS_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y =
      Sum.elim (x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)).ofLp
        (ζ • (b - A.toEuclideanLin x - β⁻¹ • (y - yk))).ofLp := rfl

@[simp, grind =] theorem ssnSaddleRHS_inl (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (i : Fin n) : ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y (Sum.inl i) =
      (x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)) i := rfl

@[simp, grind =] theorem ssnSaddleRHS_inr (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (k : Fin m) : ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y (Sum.inr k) =
      (ζ • (b - A.toEuclideanLin x - β⁻¹ • (y - yk))) k := rfl

end ExplicitSSNMatrices

/-! ### 2. Active/Inactive Partition, Orthogonal Permutation, and Reduced SQD System -/

section ActiveSetReduction

variable {n m : ℕ}

/-- Active proximal index set $\widehat{\mathcal{B}}_j = \{i \in \{1, \ldots, n\} \mid
\widehat{B}_{k_j,(i,i)} = 1\}$. -/
def ssnActiveIndices (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : Set (Fin n) :=
  {i : Fin n | ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i = 1}

/-- Inactive proximal index set $\widehat{\mathcal{N}}_j = \{1, \ldots, n\} \setminus
\widehat{\mathcal{B}}_j$. -/
def ssnInactiveIndices (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : Set (Fin n) :=
  (ssnActiveIndices c Q D l u A ρ β ζ xk zk x y)ᶜ

local notation "BSet" => ssnActiveIndices
local notation "NSet" => ssnInactiveIndices

/-- Classical decidability of membership in `ssnActiveIndices`. -/
noncomputable instance instDecidablePredSSNActiveIndices (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    DecidablePred (· ∈ BSet c Q D l u A ρ β ζ xk zk x y) := Classical.decPred _

/-- Classical decidability of membership in `ssnInactiveIndices`. -/
noncomputable instance instDecidablePredSSNInactiveIndices (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    DecidablePred (· ∈ NSet c Q D l u A ρ β ζ xk zk x y) := Classical.decPred _

theorem ssnActiveIndices_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnActiveIndices c Q D l u A ρ β ζ xk zk x y =
      {i : Fin n | ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i = 1} := rfl

theorem ssnInactiveIndices_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnInactiveIndices c Q D l u A ρ β ζ xk zk x y =
      (ssnActiveIndices c Q D l u A ρ β ζ xk zk x y)ᶜ := rfl

@[simp, grind =] theorem mem_ssnActiveIndices_iff {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m} {i : Fin n} :
    i ∈ ssnActiveIndices c Q D l u A ρ β ζ xk zk x y ↔
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i = 1 := Iff.rfl

theorem mem_ssnActiveIndices_iff_cond {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m} {i : Fin n} :
    i ∈ ssnActiveIndices c Q D l u A ρ β ζ xk zk x y ↔
      ζ * D i i < |(x - ζ • pmmResidual c Q l u A ρ β xk zk x y) i| ∨ D i i = 0 := by
  rw [mem_ssnActiveIndices_iff, ssnProxDiag_apply_self]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hp ↦ (h hp).elim⟩

theorem mem_ssnInactiveIndices_iff_notMem {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m} {i : Fin n} :
    i ∈ ssnInactiveIndices c Q D l u A ρ β ζ xk zk x y ↔
      i ∉ ssnActiveIndices c Q D l u A ρ β ζ xk zk x y := Iff.rfl

@[simp, grind =] theorem mem_ssnInactiveIndices_iff {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m} {i : Fin n} :
    i ∈ ssnInactiveIndices c Q D l u A ρ β ζ xk zk x y ↔
      ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i = 0 := by
  rw [mem_ssnInactiveIndices_iff_notMem, mem_ssnActiveIndices_iff]
  rcases ssnProxDiag_diag_eq_one_or_zero c Q D l u A ρ β ζ xk zk x y i with h | h <;>
    rw [h] <;> norm_num

private lemma active_ne_inactive {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal} {A : Mat[m, n]}
    {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m} (i : BSet c Q D l u A ρ β ζ xk zk x y)
    (j : NSet c Q D l u A ρ β ζ xk zk x y) : i.1 ≠ j.1 := fun h ↦
  (mem_ssnInactiveIndices_iff_notMem.mp j.2) (h ▸ i.2)

/-- Canonical partition equivalence $\widehat{\mathcal{B}}_j \oplus \widehat{\mathcal{N}}_j
\simeq \mathrm{Fin}\, n$. -/
noncomputable def ssnPermEquiv (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    BSet c Q D l u A ρ β ζ xk zk x y ⊕ NSet c Q D l u A ρ β ζ xk zk x y ≃ Fin n :=
  Equiv.Set.sumCompl (BSet c Q D l u A ρ β ζ xk zk x y)

theorem ssnPermEquiv_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnPermEquiv c Q D l u A ρ β ζ xk zk x y =
      Equiv.Set.sumCompl (BSet c Q D l u A ρ β ζ xk zk x y) := rfl

@[simp, grind =] theorem ssnPermEquiv_inl (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : BSet c Q D l u A ρ β ζ xk zk x y) :
    ssnPermEquiv c Q D l u A ρ β ζ xk zk x y (Sum.inl i) = i.1 := rfl

@[simp, grind =] theorem ssnPermEquiv_inr (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : NSet c Q D l u A ρ β ζ xk zk x y) :
    ssnPermEquiv c Q D l u A ρ β ζ xk zk x y (Sum.inr i) = i.1 := rfl

@[simp, grind =] theorem ssnPermEquiv_symm_of_active (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) {k : Fin n}
    (hk : k ∈ BSet c Q D l u A ρ β ζ xk zk x y) :
    (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).symm k = Sum.inl ⟨k, hk⟩ :=
  (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).injective (by simp)

@[simp, grind =] theorem ssnPermEquiv_symm_of_inactive (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) {k : Fin n}
    (hk : k ∈ NSet c Q D l u A ρ β ζ xk zk x y) :
    (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).symm k = Sum.inr ⟨k, hk⟩ :=
  (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).injective (by simp)

/-- Orthogonal active/inactive column-permutation matrix $\mathscr{P}$. -/
noncomputable def ssnPermMatrix (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    Matrix (Fin n) (BSet c Q D l u A ρ β ζ xk zk x y ⊕ NSet c Q D l u A ρ β ζ xk zk x y) ℝ :=
  Matrix.submatrix (1 : SqMat n) id (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y)

theorem ssnPermMatrix_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnPermMatrix c Q D l u A ρ β ζ xk zk x y =
      Matrix.submatrix (1 : SqMat n) id (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y) := rfl

@[simp, grind =] theorem ssnPermMatrix_apply (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (i : Fin n)
    (s : BSet c Q D l u A ρ β ζ xk zk x y ⊕ NSet c Q D l u A ρ β ζ xk zk x y) :
    ssnPermMatrix c Q D l u A ρ β ζ xk zk x y i s =
      if i = ssnPermEquiv c Q D l u A ρ β ζ xk zk x y s then 1 else 0 := by
  rw [ssnPermMatrix_def, Matrix.submatrix_apply, id_eq, Matrix.one_apply]

private lemma mul_ssnPermMatrix_apply {ι : Type*} (M : Matrix ι (Fin n) ℝ) (c : Euc n)
    (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : ι) (s : BSet c Q D l u A ρ β ζ xk zk x y ⊕ NSet c Q D l u A ρ β ζ xk zk x y) :
    (M * ssnPermMatrix c Q D l u A ρ β ζ xk zk x y) i s =
      M i (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y s) := by
  simp [Matrix.mul_apply, ssnPermMatrix_apply]

private lemma ssnPermMatrix_transpose_mul_apply {ι : Type*} (M : Matrix (Fin n) ι ℝ) (c : Euc n)
    (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (r : BSet c Q D l u A ρ β ζ xk zk x y ⊕ NSet c Q D l u A ρ β ζ xk zk x y) (j : ι) :
    ((ssnPermMatrix c Q D l u A ρ β ζ xk zk x y)ᵀ * M) r j =
      M (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y r) j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, ssnPermMatrix_apply]

/-- Left orthogonality $\mathscr{P}^\top \mathscr{P} = I$ of `ssnPermMatrix`. -/
@[simp, grind =] theorem ssnPermMatrix_transpose_mul_self (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    (ssnPermMatrix c Q D l u A ρ β ζ xk zk x y)ᵀ * ssnPermMatrix c Q D l u A ρ β ζ xk zk x y =
      1 := by
  ext r s; rw [ssnPermMatrix_transpose_mul_apply, ssnPermMatrix_apply]
  by_cases hrs : r = s <;>
    simp [hrs, (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).injective.ne, Matrix.one_apply]

/-- Right orthogonality $\mathscr{P} \mathscr{P}^\top = I_n$ of `ssnPermMatrix`. -/
@[simp, grind =] theorem ssnPermMatrix_mul_transpose_self (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnPermMatrix c Q D l u A ρ β ζ xk zk x y * (ssnPermMatrix c Q D l u A ρ β ζ xk zk x y)ᵀ =
      1 := by
  ext i j; rw [Matrix.mul_apply, ← (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).symm.sum_comp]
  simp [Matrix.transpose_apply, ssnPermMatrix_apply, Matrix.one_apply]

/-- Column-partition identity $A \mathscr{P} = [A_{\widehat{\mathcal{B}}_j}\;
A_{\widehat{\mathcal{N}}_j}]$. -/
theorem mul_ssnPermMatrix_eq_fromCols (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    A * ssnPermMatrix c Q D l u A ρ β ζ xk zk x y =
      Matrix.fromCols (colSubmatrix A (BSet c Q D l u A ρ β ζ xk zk x y))
        (colSubmatrix A (NSet c Q D l u A ρ β ζ xk zk x y)) := by
  ext k (j | j) <;> simp [mul_ssnPermMatrix_apply]

/-- Permuted active-column projection identity $A \widehat{B}_{k_j} \mathscr{P} =
[A_{\widehat{\mathcal{B}}_j}\; 0]$. -/
theorem mul_ssnProxDiag_mul_ssnPermMatrix (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    A * ssnProxDiag c Q D l u A ρ β ζ xk zk x y * ssnPermMatrix c Q D l u A ρ β ζ xk zk x y =
      Matrix.fromCols (colSubmatrix A (BSet c Q D l u A ρ β ζ xk zk x y)) 0 := by
  ext k (j | j)
  · rw [mul_ssnPermMatrix_apply, mul_ssnProxDiag_apply, ssnPermEquiv_inl, j.2, mul_one]; rfl
  · rw [mul_ssnPermMatrix_apply, mul_ssnProxDiag_apply, ssnPermEquiv_inr,
      mem_ssnInactiveIndices_iff.mp j.2, mul_zero]; rfl

/-- Factored active-column identity $A \widehat{B}_{k_j} = [A_{\widehat{\mathcal{B}}_j}\; 0]
\mathscr{P}^\top$. -/
theorem mul_ssnProxDiag_eq_fromCols_mul_transpose (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    A * ssnProxDiag c Q D l u A ρ β ζ xk zk x y =
      Matrix.fromCols (colSubmatrix A (BSet c Q D l u A ρ β ζ xk zk x y)) 0 *
        (ssnPermMatrix c Q D l u A ρ β ζ xk zk x y)ᵀ := by
  rw [← mul_ssnProxDiag_mul_ssnPermMatrix c Q D l u A ρ β ζ xk zk x y, Matrix.mul_assoc,
    ssnPermMatrix_mul_transpose_self, Matrix.mul_one]

/-- Block upper-triangularization of $G_{k_j}$ under `ssnPermMatrix`. -/
theorem ssnPermMatrix_transpose_mul_ssnPrimalBlock_mul (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    let Bset := BSet c Q D l u A ρ β ζ xk zk x y
    let H := ssnHessian Q l u ρ β zk x
    (ssnPermMatrix c Q D l u A ρ β ζ xk zk x y)ᵀ *
        ssnPrimalBlock c Q D l u A ρ β ζ xk zk x y *
        ssnPermMatrix c Q D l u A ρ β ζ xk zk x y =
      Matrix.fromBlocks (ζ • prinSubmatrix H Bset) (ζ • H.submatrix Subtype.val Subtype.val)
        0 1 := by
  intro Bset H
  have hG_entry (i j : Fin n) :
      ssnPrimalBlock c Q D l u A ρ β ζ xk zk x y i j =
        (1 - ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i) * (if i = j then 1 else 0) +
          ζ * (ssnProxDiag c Q D l u A ρ β ζ xk zk x y i i * H i j) := by
    rw [ssnPrimalBlock_def, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, ssnProxDiag_mul_apply]
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
        ssnProxDiag_apply_of_ne _ _ _ _ _ _ _ _ _ _ _ _ _ hij]; ring
  ext (i | i) (j | j) <;>
    rw [mul_ssnPermMatrix_apply, ssnPermMatrix_transpose_mul_apply, hG_entry]
  · have hi : ssnProxDiag c Q D l u A ρ β ζ xk zk x y i.1 i.1 = 1 := i.2
    rw [ssnPermEquiv_inl, ssnPermEquiv_inl, hi]; simp
  · have hi : ssnProxDiag c Q D l u A ρ β ζ xk zk x y i.1 i.1 = 1 := i.2
    rw [ssnPermEquiv_inl, ssnPermEquiv_inr, hi]; simp
  · have hi : ssnProxDiag c Q D l u A ρ β ζ xk zk x y i.1 i.1 = 0 :=
      mem_ssnInactiveIndices_iff.mp i.2
    rw [ssnPermEquiv_inr, ssnPermEquiv_inl, hi]; simp [(active_ne_inactive j i).symm]
  · have hi : ssnProxDiag c Q D l u A ρ β ζ xk zk x y i.1 i.1 = 0 :=
      mem_ssnInactiveIndices_iff.mp i.2
    rw [ssnPermEquiv_inr, ssnPermEquiv_inr, hi]; simp [Subtype.ext_iff, Matrix.one_apply]

/-- Closed-form inactive primal Newton step
$d_{x,\widehat{\mathcal{N}}_j} =
-(x - \mathbf{prox}_{\zeta g}(x - \zeta r(x, y)))_{\widehat{\mathcal{N}}_j}$. -/
noncomputable def ssnInactiveDir (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : NSet c Q D l u A ρ β ζ xk zk x y → ℝ :=
  fun i ↦ -(x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)) i.1

theorem ssnInactiveDir_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnInactiveDir c Q D l u A ρ β ζ xk zk x y =
      fun i ↦ -(x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)) i.1 := rfl

@[simp, grind =] theorem ssnInactiveDir_apply (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : NSet c Q D l u A ρ β ζ xk zk x y) :
    ssnInactiveDir c Q D l u A ρ β ζ xk zk x y i =
      -(x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)) i.1 := rfl

/-- On inactive coordinates, soft-thresholding vanishes identically so `ssnInactiveDir i = -x i.1`.
-/
theorem ssnInactiveDir_eq_neg_coord (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : NSet c Q D l u A ρ β ζ xk zk x y) :
    ssnInactiveDir c Q D l u A ρ β ζ xk zk x y i = -x i.1 := by
  have hi_not := mt mem_ssnActiveIndices_iff_cond.mpr (mem_ssnInactiveIndices_iff_notMem.mp i.2)
  push Not at hi_not
  rw [ssnInactiveDir_apply, PiLp.sub_apply, softThreshold_apply,
    max_eq_right (sub_nonpos.mpr hi_not.1), zero_mul, sub_zero]

/-- Reduced symmetric quasi-definite saddle-point matrix
$\widehat{M}_{k_j} = \begin{bmatrix} -H_{\widehat{\mathcal{B}}_j, \widehat{\mathcal{B}}_j} &
A_{\widehat{\mathcal{B}}_j}^\top \\ A_{\widehat{\mathcal{B}}_j} & \beta^{-1} I_m \end{bmatrix}$. -/
noncomputable def ssnReducedMatrix (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    Matrix (BSet c Q D l u A ρ β ζ xk zk x y ⊕ Fin m)
      (BSet c Q D l u A ρ β ζ xk zk x y ⊕ Fin m) ℝ :=
  let Bset := BSet c Q D l u A ρ β ζ xk zk x y
  sqdSaddleMatrix (prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset) (colSubmatrix A Bset) (β⁻¹ • 1)

theorem ssnReducedMatrix_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y =
      sqdSaddleMatrix (prinSubmatrix (ssnHessian Q l u ρ β zk x)
        (BSet c Q D l u A ρ β ζ xk zk x y))
        (colSubmatrix A (BSet c Q D l u A ρ β ζ xk zk x y)) (β⁻¹ • 1) := rfl

/-- Right-hand side vector of the reduced symmetric quasi-definite SSN saddle-point system. -/
noncomputable def ssnReducedRHS (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    BSet c Q D l u A ρ β ζ xk zk x y ⊕ Fin m → ℝ :=
  let Bset := BSet c Q D l u A ρ β ζ xk zk x y
  let Nset := NSet c Q D l u A ρ β ζ xk zk x y
  let r := x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)
  let dxN := ssnInactiveDir c Q D l u A ρ β ζ xk zk x y
  let HBN : Matrix Bset Nset ℝ := (ssnHessian Q l u ρ β zk x).submatrix Subtype.val Subtype.val
  Sum.elim (ζ⁻¹ • (fun i : Bset ↦ r i.1) + HBN *ᵥ dxN)
    ((b - A.toEuclideanLin x - β⁻¹ • (y - yk)).ofLp - colSubmatrix A Nset *ᵥ dxN)

theorem ssnReducedRHS_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (b : Euc m) (ρ β ζ : ℝ) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ssnReducedRHS c Q D l u A b ρ β ζ xk yk zk x y =
      let Bset := BSet c Q D l u A ρ β ζ xk zk x y
      let Nset := NSet c Q D l u A ρ β ζ xk zk x y
      let r := x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)
      let dxN := ssnInactiveDir c Q D l u A ρ β ζ xk zk x y
      let HBN : Matrix Bset Nset ℝ := (ssnHessian Q l u ρ β zk x).submatrix Subtype.val Subtype.val
      Sum.elim (ζ⁻¹ • (fun i : Bset ↦ r i.1) + HBN *ᵥ dxN)
        ((b - A.toEuclideanLin x - β⁻¹ • (y - yk)).ofLp - colSubmatrix A Nset *ᵥ dxN) := rfl

/-- If `Q` is symmetric, then `ssnReducedMatrix` is symmetric. -/
theorem isSymm_ssnReducedMatrix (c : Euc n) {Q : SqMat n} (hQ : Q.IsSymm) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    (ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y).IsSymm :=
  isSymm_sqdSaddleMatrix (isSymm_prinSubmatrix (isSymm_ssnHessian hQ l u ρ β zk x) _) _
    (Matrix.isSymm_one.smul β⁻¹)

/-- If `Q` is positive semidefinite, `0 < ρ`, and `0 < β`, then the symmetric quasi-definite
matrix `ssnReducedMatrix` is nonsingular (`IsUnit`). -/
theorem isUnit_ssnReducedMatrix (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) : IsUnit (ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y) :=
  isUnit_sqdSaddleMatrix _ (posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) _)
    (Matrix.PosDef.one.smul (inv_pos.mpr hβ))

private lemma sum_active_inactive {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m} (f : Fin n → ℝ) :
    (∑ k : Fin n, f k) = (∑ i : BSet c Q D l u A ρ β ζ xk zk x y, f i.1) +
      (∑ j : NSet c Q D l u A ρ β ζ xk zk x y, f j.1) := by
  rw [← (ssnPermEquiv c Q D l u A ρ β ζ xk zk x y).sum_comp, Fintype.sum_sum_type]; rfl

private lemma ssn_saddle_mulVec_iff_reduced_gen
    (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (xk zk x : Euc n) (y : Euc m)
    (dx : Fin n → ℝ) (dy : Fin m → ℝ) (r₁ : Fin n → ℝ) (r₂ : Fin m → ℝ) :
    let Bset := BSet c Q D l u A ρ β ζ xk zk x y
    let Nset := NSet c Q D l u A ρ β ζ xk zk x y
    let HBN : Matrix Bset Nset ℝ := (ssnHessian Q l u ρ β zk x).submatrix Subtype.val Subtype.val
    ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ Sum.elim dx dy = Sum.elim r₁ (ζ • r₂) ↔
      (fun i : Nset ↦ dx i.1) = (fun i : Nset ↦ -r₁ i.1) ∧
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ Sum.elim (fun i : Bset ↦ dx i.1) dy =
        Sum.elim (ζ⁻¹ • (fun i : Bset ↦ r₁ i.1) + HBN *ᵥ (fun i : Nset ↦ -r₁ i.1))
          (r₂ - colSubmatrix A Nset *ᵥ (fun i : Nset ↦ -r₁ i.1)) := by
  intro Bset Nset HBN
  let BHat := ssnProxDiag c Q D l u A ρ β ζ xk zk x y
  let H := ssnHessian Q l u ρ β zk x
  let G := ssnPrimalBlock c Q D l u A ρ β ζ xk zk x y
  have hlhs :
      ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ Sum.elim dx dy = Sum.elim r₁ (ζ • r₂) ↔
        (∀ i : Bset, (-(G *ᵥ dx) + (ζ • (BHat * Aᵀ)) *ᵥ dy) i.1 = r₁ i.1) ∧
        (∀ i : Nset, (-(G *ᵥ dx) + (ζ • (BHat * Aᵀ)) *ᵥ dy) i.1 = r₁ i.1) ∧
        (∀ k : Fin m, ((ζ • A) *ᵥ dx + ((ζ * β⁻¹) • (1 : SqMat m)) *ᵥ dy) k = (ζ • r₂) k) := by
    rw [ssnSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec]
    refine ⟨fun h ↦ ⟨fun i ↦ congrFun h (Sum.inl i.1), fun i ↦ congrFun h (Sum.inl i.1),
      fun k ↦ congrFun h (Sum.inr k)⟩, fun ⟨hB, hN, hm⟩ ↦ ?_⟩
    ext (k | k); exacts [if hk : k ∈ Bset then hB ⟨k, hk⟩ else hN ⟨k, hk⟩, hm k]
  have hrow_active (i : Bset) :
      (-(G *ᵥ dx) + (ζ • (BHat * Aᵀ)) *ᵥ dy) i.1 =
        ζ * (-(prinSubmatrix H Bset *ᵥ fun j : Bset ↦ dx j.1) i -
          (HBN *ᵥ fun j : Nset ↦ dx j.1) i + ((colSubmatrix A Bset)ᵀ *ᵥ dy) i) := by
    have hi : ssnProxDiag c Q D l u A ρ β ζ xk zk x y i.1 i.1 = 1 := i.2
    have hGdx : (G *ᵥ dx) i.1 = ζ * ((prinSubmatrix H Bset *ᵥ fun j : Bset ↦ dx j.1) i +
        (HBN *ᵥ fun j : Nset ↦ dx j.1) i) := by
      change (((1 - BHat) + ζ • (BHat * H)) *ᵥ dx) i.1 = _
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, BHat]
      rw [ssnProxDiag_mulVec_apply, ← Matrix.mulVec_mulVec, ssnProxDiag_mulVec_apply, hi, one_mul,
        one_mul, sub_self, zero_add]; congr 1
      simp only [Matrix.mulVec, dotProduct, prinSubmatrix_apply, HBN, Matrix.submatrix_apply]
      exact sum_active_inactive fun k ↦ H i.1 k * dx k
    have hATdy : ((ζ • (BHat * Aᵀ)) *ᵥ dy) i.1 = ζ * ((colSubmatrix A Bset)ᵀ *ᵥ dy) i := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
      dsimp only [BHat]
      rw [ssnProxDiag_mulVec_apply, hi, one_mul]; simp [Matrix.mulVec, dotProduct]
    simp only [Pi.add_apply, Pi.neg_apply, hGdx, hATdy]; ring
  have hrow_inactive (i : Nset) : (-(G *ᵥ dx) + (ζ • (BHat * Aᵀ)) *ᵥ dy) i.1 = -dx i.1 := by
    have hi : ssnProxDiag c Q D l u A ρ β ζ xk zk x y i.1 i.1 = 0 :=
      mem_ssnInactiveIndices_iff.mp i.2
    have hGdx : (G *ᵥ dx) i.1 = dx i.1 := by
      change (((1 - BHat) + ζ • (BHat * H)) *ᵥ dx) i.1 = dx i.1
      rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, BHat]
      rw [ssnProxDiag_mulVec_apply, ← Matrix.mulVec_mulVec, ssnProxDiag_mulVec_apply, hi,
        zero_mul, zero_mul, sub_zero, mul_zero, add_zero]
    have hATdy : ((ζ • (BHat * Aᵀ)) *ᵥ dy) i.1 = 0 := by
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
      dsimp only [BHat]; rw [ssnProxDiag_mulVec_apply, hi, zero_mul, mul_zero]
    simp [hGdx, hATdy]
  have hrow_dual (k : Fin m) :
      ((ζ • A) *ᵥ dx + ((ζ * β⁻¹) • (1 : SqMat m)) *ᵥ dy) k =
        ζ * ((colSubmatrix A Bset *ᵥ fun j : Bset ↦ dx j.1) k +
          (colSubmatrix A Nset *ᵥ fun j : Nset ↦ dx j.1) k + β⁻¹ * dy k) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hAsplit : (A *ᵥ dx) k = (colSubmatrix A Bset *ᵥ fun j : Bset ↦ dx j.1) k +
        (colSubmatrix A Nset *ᵥ fun j : Nset ↦ dx j.1) k := by
      simp only [Matrix.mulVec, dotProduct, colSubmatrix_apply]
      exact sum_active_inactive fun j ↦ A k j * dx j
    rw [hAsplit]; ring
  have hrhs :
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ Sum.elim (fun i : Bset ↦ dx i.1) dy =
        Sum.elim (ζ⁻¹ • (fun i : Bset ↦ r₁ i.1) + HBN *ᵥ (fun i : Nset ↦ -r₁ i.1))
          (r₂ - colSubmatrix A Nset *ᵥ (fun i : Nset ↦ -r₁ i.1)) ↔
      (∀ i : Bset, -(prinSubmatrix H Bset *ᵥ fun j : Bset ↦ dx j.1) i +
        ((colSubmatrix A Bset)ᵀ *ᵥ dy) i =
        ζ⁻¹ * r₁ i.1 + (HBN *ᵥ fun j : Nset ↦ -r₁ j.1) i) ∧
      (∀ k : Fin m, (colSubmatrix A Bset *ᵥ fun j : Bset ↦ dx j.1) k + β⁻¹ * dy k =
        r₂ k - (colSubmatrix A Nset *ᵥ fun j : Nset ↦ -r₁ j.1) k) := by
    rw [ssnReducedMatrix_def, sqdSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun k ↦ ?_⟩, fun ⟨hB, hm⟩ ↦ ?_⟩
    · simpa [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, H] using congrFun h (Sum.inl i)
    · simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using congrFun h (Sum.inr k)
    · ext (i | k)
      · simpa [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, H] using hB i
      · simpa [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] using hm k
  rw [hlhs, hrhs]; simp_rw [hrow_active, hrow_inactive, hrow_dual]
  have hN_iff : (∀ i : Nset, -dx i.1 = r₁ i.1) ↔
      (fun i : Nset ↦ dx i.1) = (fun i : Nset ↦ -r₁ i.1) := by
    rw [funext_iff]; exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨fun ⟨hB, hN, hm⟩ ↦ ?_, fun ⟨hdxN, hB, hm⟩ ↦ ?_⟩
  · have hdxN := hN_iff.mp hN
    refine ⟨hdxN, fun i ↦ ?_, fun k ↦ ?_⟩
    · have hi := congrArg (ζ⁻¹ * ·) (hB i)
      rw [← mul_assoc, inv_mul_cancel₀ hζ, one_mul, hdxN] at hi; linarith
    · have hk := hm k; simp only [Pi.smul_apply, smul_eq_mul] at hk
      have hk' := mul_left_cancel₀ hζ hk; rw [hdxN] at hk'; linarith
  · refine ⟨fun i ↦ ?_, hN_iff.mpr hdxN, fun k ↦ ?_⟩
    · rw [hdxN]
      have hi' : -(prinSubmatrix H Bset *ᵥ fun j : Bset ↦ dx j.1) i -
          (HBN *ᵥ fun j : Nset ↦ -r₁ j.1) i + ((colSubmatrix A Bset)ᵀ *ᵥ dy) i =
          ζ⁻¹ * r₁ i.1 := by linarith [hB i]
      rw [hi', ← mul_assoc, mul_inv_cancel₀ hζ, one_mul]
    · simp only [Pi.smul_apply, smul_eq_mul]; rw [hdxN]
      have hk' : (colSubmatrix A Bset *ᵥ fun j : Bset ↦ dx j.1) k +
          (colSubmatrix A Nset *ᵥ fun j : Nset ↦ -r₁ j.1) k + β⁻¹ * dy k = r₂ k := by
        linarith [hm k]
      rw [hk']

/-- **Exact active-set Schur reduction of the explicit SSN linear system**: for any nonzero step
size `ζ ≠ 0`, `(dx, dy)` solves the $(n + m) \times (n + m)$ system
`ssnSaddleMatrix ... *ᵥ Sum.elim dx.ofLp dy.ofLp = ssnSaddleRHS ...` if and only if its inactive
primal components equal `ssnInactiveDir` and its active primal and dual components solve the
$(|\widehat{\mathcal{B}}_j| + m) \times (|\widehat{\mathcal{B}}_j| + m)$ symmetric quasi-definite
system `ssnReducedMatrix ... *ᵥ Sum.elim ... = ssnReducedRHS ...`. -/
theorem ssn_saddle_system_iff_reduced_system
    (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    (ρ β : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m)
    (dx : Euc n) (dy : Euc m) :
    ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ Sum.elim dx.ofLp dy.ofLp =
        ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y ↔
      (fun i : NSet c Q D l u A ρ β ζ xk zk x y ↦ dx i.1) =
        ssnInactiveDir c Q D l u A ρ β ζ xk zk x y ∧
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ
          Sum.elim (fun i : BSet c Q D l u A ρ β ζ xk zk x y ↦ dx i.1) dy.ofLp =
        ssnReducedRHS c Q D l u A b ρ β ζ xk yk zk x y := by
  simpa only [ssnSaddleRHS_def, ssnReducedRHS_def, ssnInactiveDir_def, WithLp.ofLp_smul] using
    ssn_saddle_mulVec_iff_reduced_gen c Q D l u A ρ β hζ xk zk x y dx.ofLp dy.ofLp
      (x - softThreshold D ζ (x - ζ • pmmResidual c Q l u A ρ β xk zk x y)).ofLp
      (b - A.toEuclideanLin x - β⁻¹ • (y - yk)).ofLp

/-- If `Q` is positive semidefinite, `0 < ρ`, `0 < β`, and `ζ ≠ 0` (in particular for `0 < ζ`),
the full $(n + m) \times (n + m)$ SSN coefficient matrix `ssnSaddleMatrix` is nonsingular. -/
theorem isUnit_ssnSaddleMatrix (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : ζ ≠ 0)
    (xk zk x : Euc n) (y : Euc m) :
    IsUnit (ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y) := by
  set M := ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y
  have hRed_unit := isUnit_ssnReducedMatrix c hQ D l u A hρ hβ ζ xk zk x y
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro z₁ z₂ hz
  have hker : M *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
  let dx : Fin n → ℝ := (z₁ - z₂) ∘ Sum.inl; let dy : Fin m → ℝ := (z₁ - z₂) ∘ Sum.inr
  have hsum : Sum.elim dx dy = z₁ - z₂ := by ext (i | k) <;> rfl
  have h0 : M *ᵥ Sum.elim dx dy = Sum.elim (0 : Fin n → ℝ) (ζ • (0 : Fin m → ℝ)) := by
    rw [hsum, hker, smul_zero]; ext (i | k) <;> rfl
  obtain ⟨hdxN, hRed0⟩ :=
    (ssn_saddle_mulVec_iff_reduced_gen c Q D l u A ρ β hζ xk zk x y dx dy 0 0).mp h0
  have hzeroN : (fun i : NSet c Q D l u A ρ β ζ xk zk x y ↦ -(0 : Fin n → ℝ) i.1) = 0 := by
    ext; simp
  rw [hzeroN] at hdxN hRed0
  have hRed0' : ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ
      Sum.elim (fun i ↦ dx i.1) dy = 0 := by rw [hRed0]; ext (i | k) <;> simp [Matrix.mulVec_zero]
  have hBy_zero := (Matrix.mulVec_injective_iff_isUnit.mpr hRed_unit)
    (hRed0'.trans (Matrix.mulVec_zero _).symm)
  apply sub_eq_zero.mp; rw [← hsum]; ext (k | k)
  · exact if hk : k ∈ BSet c Q D l u A ρ β ζ xk zk x y
      then congrFun hBy_zero (Sum.inl ⟨k, hk⟩) else congrFun hdxN ⟨k, hk⟩
  · exact congrFun hBy_zero (Sum.inr k)

/-- Unique solvability of the explicit $(n + m) \times (n + m)$ SSN linear system for
`Q.PosSemidef`, `0 < ρ`, `0 < β`, and `0 < ζ`. -/
theorem existsUnique_ssn_saddle_system (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (b : Euc m)
    {ρ β ζ : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (hζ : 0 < ζ)
    (xk : Euc n) (yk : Euc m) (zk x : Euc n) (y : Euc m) :
    ∃! d : PrimalDualPair n m,
      ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y *ᵥ
          Sum.elim (pairX d).ofLp (pairY d).ofLp =
        ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y := by
  set M := ssnSaddleMatrix c Q D l u A ρ β ζ xk zk x y
  set rhs := ssnSaddleRHS c Q D l u A b ρ β ζ xk yk zk x y
  have hM_unit : IsUnit M := isUnit_ssnSaddleMatrix c hQ D l u A hρ hβ hζ.ne' xk zk x y
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  let sol : Fin n ⊕ Fin m → ℝ := M⁻¹ *ᵥ rhs
  let dStar : PrimalDualPair n m :=
    mkPair (WithLp.toLp 2 (sol ∘ Sum.inl)) (WithLp.toLp 2 (sol ∘ Sum.inr))
  have hsol_elim : Sum.elim (pairX dStar).ofLp (pairY dStar).ofLp = sol := by ext (i | k) <;> rfl
  refine ⟨dStar, ?_, fun d hd ↦ ?_⟩
  · dsimp only
    rw [hsol_elim, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]
  · have heq : Sum.elim (pairX d).ofLp (pairY d).ofLp =
        Sum.elim (pairX dStar).ofLp (pairY dStar).ofLp :=
      (Matrix.mulVec_injective_iff_isUnit.mpr hM_unit) <| by
        rw [hd, hsol_elim, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_det, Matrix.one_mulVec]
    ext i; exacts [congrFun heq (Sum.inl i), congrFun heq (Sum.inr i)]

end ActiveSetReduction

/-! ### 3. Diagonal-Dropping Preconditioner, Schur Eigenvalue Bounds, and Spectral Enclosures -/

section PreconditionerAndSpectrum

variable {n m : ℕ}

local notation "BSet" => ssnActiveIndices
local notation "NSet" => ssnInactiveIndices

/-- Subset $\mathcal{B} = \{i \in \widehat{\mathcal{B}}_j \mid B_{k_j,(i,i)} = 1\}$ of active
proximal indices whose box-projection argument lies strictly inside $(l_i, u_i)$. -/
def ssnInteriorActiveSet (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : Set (BSet c Q D l u A ρ β ζ xk zk x y) :=
  {i | ssnBoxDiag l u β zk x i.1 i.1 = 1}

local notation "ISet" => ssnInteriorActiveSet

/-- Classical decidability of membership in `ssnInteriorActiveSet`. -/
noncomputable instance instDecidablePredSSNInteriorActiveSet (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    DecidablePred (· ∈ ISet c Q D l u A ρ β ζ xk zk x y) := Classical.decPred _

theorem ssnInteriorActiveSet_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ISet c Q D l u A ρ β ζ xk zk x y = {i | ssnBoxDiag l u β zk x i.1 i.1 = 1} := rfl

@[simp, grind =] theorem mem_ssnInteriorActiveSet_iff {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m}
    {i : BSet c Q D l u A ρ β ζ xk zk x y} :
    i ∈ ISet c Q D l u A ρ β ζ xk zk x y ↔ ssnBoxDiag l u β zk x i.1 i.1 = 1 := Iff.rfl

/-- Characterization of `ssnInteriorActiveSet` by the open-box condition
$\beta^{-1} z_{k,i} + x_i \in (l_i, u_i)$. -/
theorem mem_ssnInteriorActiveSet_iff_open_interval {c : Euc n} {Q D : SqMat n}
    {l u : Fin n → EReal} {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m}
    {i : BSet c Q D l u A ρ β ζ xk zk x y} :
    i ∈ ISet c Q D l u A ρ β ζ xk zk x y ↔
      l i.1 < ((β⁻¹ • zk + x) i.1 : EReal) ∧ ((β⁻¹ • zk + x) i.1 : EReal) < u i.1 :=
  ssnBoxDiag_diag_eq_one_iff l u β zk x i.1

theorem notMem_ssnInteriorActiveSet_iff {c : Euc n} {Q D : SqMat n} {l u : Fin n → EReal}
    {A : Mat[m, n]} {ρ β ζ : ℝ} {xk zk x : Euc n} {y : Euc m}
    {i : BSet c Q D l u A ρ β ζ xk zk x y} :
    i ∉ ISet c Q D l u A ρ β ζ xk zk x y ↔ ssnBoxDiag l u β zk x i.1 i.1 = 0 := by
  rw [mem_ssnInteriorActiveSet_iff]
  rcases ssnBoxDiag_diag_eq_one_or_zero l u β zk x i.1 with h | h <;> rw [h] <;> norm_num

/-- Sparsifying diagonal-dropping matrix $E_{k_j}$ retaining inverse diagonal Hessian entries on
`ssnInteriorActiveSet` and dropping active box-boundary/exterior entries to zero. -/
noncomputable def ssnDropDiagMatrix (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    Matrix (BSet c Q D l u A ρ β ζ xk zk x y) (BSet c Q D l u A ρ β ζ xk zk x y) ℝ :=
  let Bset := BSet c Q D l u A ρ β ζ xk zk x y
  let Iset := ISet c Q D l u A ρ β ζ xk zk x y
  Matrix.diagonal fun i ↦
    if i ∈ Iset then (prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset i i)⁻¹ else 0

theorem ssnDropDiagMatrix_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnDropDiagMatrix c Q D l u A ρ β ζ xk zk x y = Matrix.diagonal fun i ↦
      if i ∈ ISet c Q D l u A ρ β ζ xk zk x y then
        (prinSubmatrix (ssnHessian Q l u ρ β zk x) (BSet c Q D l u A ρ β ζ xk zk x y) i i)⁻¹
      else 0 := rfl

@[simp, grind =] theorem ssnDropDiagMatrix_apply_self (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : BSet c Q D l u A ρ β ζ xk zk x y) :
    ssnDropDiagMatrix c Q D l u A ρ β ζ xk zk x y i i =
      if i ∈ ISet c Q D l u A ρ β ζ xk zk x y then (ssnHessian Q l u ρ β zk x i.1 i.1)⁻¹ else 0 :=
  by rw [ssnDropDiagMatrix_def, Matrix.diagonal_apply_eq, prinSubmatrix_apply]

@[simp, grind =] theorem ssnDropDiagMatrix_apply_of_ne (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    {i j : BSet c Q D l u A ρ β ζ xk zk x y} (h : i ≠ j) :
    ssnDropDiagMatrix c Q D l u A ρ β ζ xk zk x y i j = 0 := Matrix.diagonal_apply_ne _ h

/-- Equivalence between the `ssnInteriorActiveSet` definition of `ssnDropDiagMatrix` and the
piecewise open-interval formula using `diagPart` of the active Hessian block. -/
theorem ssnDropDiagMatrix_apply_self_eq_ite_open_interval (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    (i : BSet c Q D l u A ρ β ζ xk zk x y) :
    ssnDropDiagMatrix c Q D l u A ρ β ζ xk zk x y i i =
      if l i.1 < ((β⁻¹ • zk + x) i.1 : EReal) ∧ ((β⁻¹ • zk + x) i.1 : EReal) < u i.1 then
        (diagPart (prinSubmatrix (ssnHessian Q l u ρ β zk x)
          (BSet c Q D l u A ρ β ζ xk zk x y)) i i)⁻¹
      else 0 := by
  rw [ssnDropDiagMatrix_apply_self, diagPart_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    prinSubmatrix_apply]
  by_cases hi : i ∈ ISet c Q D l u A ρ β ζ xk zk x y
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
      ite_eq_left_iff.mpr fun h ↦ (h (mem_ssnInteriorActiveSet_iff_open_interval.mp hi)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hi (mem_ssnInteriorActiveSet_iff_open_interval.mpr h)).elim]

/-- Full diagonal-approximated SSN Schur complement
$\widehat{S}_{k_j} = A_{\widehat{\mathcal{B}}_j}
\widetilde{H}_{k_j,(\widehat{\mathcal{B}}_j,\widehat{\mathcal{B}}_j)}^{-1}
A_{\widehat{\mathcal{B}}_j}^\top + \beta^{-1} I_m$. -/
noncomputable def ssnApproxSchurFull (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : SqMat m :=
  let Bset := BSet c Q D l u A ρ β ζ xk zk x y
  approxSchurFull A Bset (prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset).diag β

/-- Sparsified diagonal-dropping SSN Schur complement
$\widetilde{S}_{k_j} = A_{\widehat{\mathcal{B}}_j} E_{k_j} A_{\widehat{\mathcal{B}}_j}^\top +
\beta^{-1} I_m$. -/
noncomputable def ssnApproxSchurDropped (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) : SqMat m :=
  let Bset := BSet c Q D l u A ρ β ζ xk zk x y
  approxSchurDropped A Bset (prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset).diag
    (ISet c Q D l u A ρ β ζ xk zk x y) β

theorem ssnApproxSchurFull_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnApproxSchurFull c Q D l u A ρ β ζ xk zk x y =
      approxSchurFull A (BSet c Q D l u A ρ β ζ xk zk x y)
        (prinSubmatrix (ssnHessian Q l u ρ β zk x) (BSet c Q D l u A ρ β ζ xk zk x y)).diag β := rfl

theorem ssnApproxSchurDropped_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y =
      approxSchurDropped A (BSet c Q D l u A ρ β ζ xk zk x y)
        (prinSubmatrix (ssnHessian Q l u ρ β zk x) (BSet c Q D l u A ρ β ζ xk zk x y)).diag
        (ISet c Q D l u A ρ β ζ xk zk x y) β := rfl

/-- Exact matrix identification $\widetilde{S}_{k_j} = A_{\widehat{\mathcal{B}}_j} E_{k_j}
A_{\widehat{\mathcal{B}}_j}^\top + \beta^{-1} I_m$ in terms of `ssnDropDiagMatrix`. -/
theorem ssnApproxSchurDropped_eq_mul_ssnDropDiagMatrix (c : Euc n) (Q D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    let Bset := BSet c Q D l u A ρ β ζ xk zk x y
    ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y =
      colSubmatrix A Bset * ssnDropDiagMatrix c Q D l u A ρ β ζ xk zk x y *
        (colSubmatrix A Bset)ᵀ + β⁻¹ • 1 := rfl

private lemma ssnHessian_active_diag_pos (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (ζ : ℝ) (xk zk x : Euc n) (y : Euc m) (i : BSet c Q D l u A ρ β ζ xk zk x y) :
    0 < (prinSubmatrix (ssnHessian Q l u ρ β zk x) (BSet c Q D l u A ρ β ζ xk zk x y)).diag i :=
  (posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) _).diag_pos

/-- Exact matrix identification $\widehat{S}_{k_j} = A_{\widehat{\mathcal{B}}_j}
\widetilde{H}_{k_j,(\widehat{\mathcal{B}}_j,\widehat{\mathcal{B}}_j)}^{-1}
A_{\widehat{\mathcal{B}}_j}^\top + \beta^{-1} I_m$ when `Q.PosSemidef`, `0 < ρ`, and `0 < β`. -/
theorem ssnApproxSchurFull_eq_mul_inv (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) :
    let Bset := BSet c Q D l u A ρ β ζ xk zk x y
    let Hsub := prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset
    ssnApproxSchurFull c Q D l u A ρ β ζ xk zk x y =
      colSubmatrix A Bset * (diagPart Hsub)⁻¹ * (colSubmatrix A Bset)ᵀ + β⁻¹ • 1 := by
  intro Bset Hsub
  have hdH := ssnHessian_active_diag_pos c hQ D l u A hρ hβ ζ xk zk x y
  have hdiag_inv : (diagPart Hsub)⁻¹ = Matrix.diagonal fun i ↦ (Hsub.diag i)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [diagPart_def, Matrix.diagonal_mul_diagonal,
      show (fun i : Bset ↦ Hsub.diag i * (Hsub.diag i)⁻¹) = fun _ ↦ 1 from
        funext fun i ↦ mul_inv_cancel₀ (hdH i).ne']
    exact Matrix.diagonal_one
  rw [ssnApproxSchurFull_def, approxSchurFull_def, hdiag_inv]

/-- `ssnApproxSchurFull` is positive definite for `Q.PosSemidef`, `0 < ρ`, and `0 < β`. -/
theorem posDef_ssnApproxSchurFull (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) : (ssnApproxSchurFull c Q D l u A ρ β ζ xk zk x y).PosDef :=
  posDef_approxSchurFull A _ (ssnHessian_active_diag_pos c hQ D l u A hρ hβ ζ xk zk x y) hβ

/-- `ssnApproxSchurDropped` is positive definite for `Q.PosSemidef`, `0 < ρ`, and `0 < β`. -/
theorem posDef_ssnApproxSchurDropped (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) : (ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y).PosDef :=
  posDef_approxSchurDropped A _ (ssnHessian_active_diag_pos c hQ D l u A hρ hβ ζ xk zk x y) _ hβ

/-- Positive-definite block-diagonal preconditioner
$\widetilde{M}_{k_j} = \begin{bmatrix}
\mathrm{Diag}(H_{\widehat{\mathcal{B}}_j,\widehat{\mathcal{B}}_j}) & 0 \\
0 & \widetilde{S}_{k_j} \end{bmatrix}$ for the reduced SSN saddle-point system. -/
noncomputable def ssnBlockPrecond (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    Matrix (BSet c Q D l u A ρ β ζ xk zk x y ⊕ Fin m)
      (BSet c Q D l u A ρ β ζ xk zk x y ⊕ Fin m) ℝ :=
  let Bset := BSet c Q D l u A ρ β ζ xk zk x y
  sqdBlockPrecond (diagPart (prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset))
    (ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y)

theorem ssnBlockPrecond_def (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y =
      sqdBlockPrecond (diagPart (prinSubmatrix (ssnHessian Q l u ρ β zk x)
        (BSet c Q D l u A ρ β ζ xk zk x y)))
        (ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y) := rfl

/-- `ssnBlockPrecond` is unconditionally symmetric. -/
theorem isSymm_ssnBlockPrecond (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n])
    (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m) :
    (ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y).IsSymm :=
  isSymm_sqdBlockPrecond (isSymm_diagPart _) (isSymm_approxSchurDropped _ _ _ _ _)

/-- `ssnBlockPrecond` is positive definite whenever `Q.PosSemidef`, `0 < ρ`, and `0 < β`. -/
theorem posDef_ssnBlockPrecond (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) : (ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y).PosDef :=
  posDef_sqdBlockPrecond
    (posDef_diagPart (posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) _))
    (posDef_ssnApproxSchurDropped c hQ D l u A hρ hβ ζ xk zk x y)

/-- `ssnBlockPrecond` is nonsingular whenever `Q.PosSemidef`, `0 < ρ`, and `0 < β`. -/
theorem isUnit_ssnBlockPrecond (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) : IsUnit (ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y) :=
  (posDef_ssnBlockPrecond c hQ D l u A hρ hβ ζ xk zk x y).isUnit

private lemma ssnHessian_dropped_diag_ge (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) (ρ β ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    {i : BSet c Q D l u A ρ β ζ xk zk x y} (hi : i ∉ ISet c Q D l u A ρ β ζ xk zk x y) :
    β + ρ⁻¹ ≤ (prinSubmatrix (ssnHessian Q l u ρ β zk x)
      (BSet c Q D l u A ρ β ζ xk zk x y)).diag i := by
  change β + ρ⁻¹ ≤ ssnHessian Q l u ρ β zk x i.1 i.1
  rw [ssnHessian_apply_self, notMem_ssnInteriorActiveSet_iff.mp hi, mul_zero, sub_zero]
  linarith [hQ.diag_nonneg (i := i.1)]

/-- Every complex eigenvalue of the preconditioned approximate Schur matrix
$\widetilde{S}_{k_j}^{-1} \widehat{S}_{k_j}$ is real and belongs to its real spectrum. -/
theorem ssn_schur_complex_spectrum_real (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (ζ : ℝ) (xk zk x : Euc n) (y : Euc m) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ (((ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y)⁻¹ *
      ssnApproxSchurFull c Q D l u A ρ β ζ xk zk x y).map Complex.ofReal)) :
    ν.im = 0 ∧ ν.re ∈ spectrum ℝ ((ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y)⁻¹ *
      ssnApproxSchurFull c Q D l u A ρ β ζ xk zk x y) :=
  spectrum_complex_approxSchur_real A _
    (ssnHessian_active_diag_pos c hQ D l u A hρ hβ ζ xk zk x y) _ hβ hν

/-- **Eigenvalue bounds for the preconditioned SSN approximate Schur complement**: for
`Q.PosSemidef`, `0 < β_k ≤ β_inf`, and `0 < τ_inf ≤ τ_k` (with $\rho_k = \beta_k / \tau_k$),
every eigenvalue $\mu \in \sigma_{\mathbb{R}}(\widetilde{S}_{k_j}^{-1} \widehat{S}_{k_j})$
satisfies
$1 \le \mu \le 1 + \sigma_0(A)^2 (1 + \beta_\infty^{-2} \tau_\infty)^{-1} \le 1 + \sigma_0(A)^2$.
-/
theorem ssn_schur_eigenvalue_bounds (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n)
    (l u : Fin n → EReal) (A : Mat[m, n]) {β_k β_inf τ_k τ_inf : ℝ}
    (hβ : 0 < β_k) (hβ_le : β_k ≤ β_inf) (hτ_inf : 0 < τ_inf) (hτ_le : τ_inf ≤ τ_k)
    (ζ : ℝ) (xk zk x : Euc n) (y : Euc m) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ ((ssnApproxSchurDropped c Q D l u A (β_k / τ_k) β_k ζ xk zk x y)⁻¹ *
      ssnApproxSchurFull c Q D l u A (β_k / τ_k) β_k ζ xk zk x y)) :
    1 ≤ μ ∧
      μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 *
        (1 / (1 + β_inf⁻¹ ^ 2 * τ_inf)) ∧
      μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 :=
  mem_spectrum_approxSchur_bounds_mono A _
    (ssnHessian_active_diag_pos c hQ D l u A (div_pos hβ (hτ_inf.trans_le hτ_le)) hβ ζ xk zk x y)
    _ hβ hβ_le hτ_inf hτ_le
    (fun _ hi ↦ ssnHessian_dropped_diag_ge c hQ D l u A (β_k / τ_k) β_k ζ xk zk x y hi) hμ

/-- Every complex eigenvalue of the preconditioned reduced SSN saddle-point matrix
$\widetilde{M}_{k_j}^{-1} \widehat{M}_{k_j}$ is real and belongs to its real spectrum. -/
theorem ssn_preconditioned_complex_spectrum_real (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef)
    (D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (ζ : ℝ) (xk zk x : Euc n) (y : Euc m) {ν : ℂ}
    (hν : ν ∈ spectrum ℂ (((ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y)⁻¹ *
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y).map Complex.ofReal)) :
    ν.im = 0 ∧ ν.re ∈ spectrum ℝ ((ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y)⁻¹ *
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y) :=
  spectrum_complex_sqdPrecond_real _
    (isSymm_prinSubmatrix (isSymm_ssnHessian hQ.isHermitian.isSymm l u ρ β zk x) _)
    (Matrix.isSymm_one.smul β⁻¹)
    (posDef_diagPart (posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) _))
    (posDef_ssnApproxSchurDropped c hQ D l u A hρ hβ ζ xk zk x y) hν

/-- **Spectral enclosure for the preconditioned reduced SSN saddle-point matrix**: when
`[Nonempty (Fin m)]` and `[Nonempty (ssnActiveIndices ...)]`, for `Q.PosSemidef`, `0 < β_k`, and
`0 < τ_k` ($\rho_k = \beta_k / \tau_k$), the normalized primal and Schur matrices satisfy
$0 < \alpha_H \le 1 \le \beta_H$, $1 \le \alpha_{NE} \le \beta_{NE} \le 1 + \sigma_0(A)^2$, and
every real eigenvalue of $\widetilde{M}_{k_j}^{-1} \widehat{M}_{k_j}$ lies in
$[-\beta_H - \sqrt{\beta_{NE}}, -\alpha_H] \cup [1 / (1 + \beta_H), 1 + \sqrt{\beta_{NE} - 1}]$.
-/
theorem ssn_preconditioned_spectrum_enclosure
    (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) [Nonempty (Fin m)] {β_k τ_k : ℝ} (hβ : 0 < β_k) (hτ : 0 < τ_k) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m)
    [Nonempty (BSet c Q D l u A (β_k / τ_k) β_k ζ xk zk x y)] :
    let Bset := BSet c Q D l u A (β_k / τ_k) β_k ζ xk zk x y
    let Hsub := prinSubmatrix (ssnHessian Q l u (β_k / τ_k) β_k zk x) Bset
    let Shat := ssnApproxSchurFull c Q D l u A (β_k / τ_k) β_k ζ xk zk x y
    let Stilde := ssnApproxSchurDropped c Q D l u A (β_k / τ_k) β_k ζ xk zk x y
    let Hbar := normPrimalMatrix Hsub (diagPart Hsub)
      (posDef_diagPart (posDef_prinSubmatrix
        (posDef_ssnHessian hQ l u (div_pos hβ hτ) hβ zk x) Bset))
    let Sbar := normDualMatrix Shat Stilde
      (posDef_ssnApproxSchurDropped c hQ D l u A (div_pos hβ hτ) hβ ζ xk zk x y)
    let α_H := minRealEig Hbar; let β_H := maxRealEig Hbar
    let α_NE := minRealEig Sbar; let β_NE := maxRealEig Sbar
    (0 < α_H ∧ α_H ≤ 1 ∧ 1 ≤ β_H) ∧ (1 ≤ α_NE ∧ α_NE ≤ β_NE) ∧
      β_NE ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 ∧
      ∀ μ ∈ spectrum ℝ ((ssnBlockPrecond c Q D l u A (β_k / τ_k) β_k ζ xk zk x y)⁻¹ *
          ssnReducedMatrix c Q D l u A (β_k / τ_k) β_k ζ xk zk x y),
        μ ∈ Set.Icc (-β_H - Real.sqrt β_NE) (-α_H) ∪
          Set.Icc (1 / (1 + β_H)) (1 + Real.sqrt (β_NE - 1)) := by
  intro Bset Hsub Shat Stilde Hbar Sbar α_H β_H α_NE β_NE
  have hρ : 0 < β_k / τ_k := div_pos hβ hτ
  have hHsub : Hsub.PosDef := posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) Bset
  have hHt : (diagPart Hsub).PosDef := posDef_diagPart hHsub
  have hC : (β_k⁻¹ • (1 : SqMat m)).PosDef := Matrix.PosDef.one.smul (inv_pos.mpr hβ)
  have hSt : Stilde.PosDef := posDef_ssnApproxSchurDropped c hQ D l u A hρ hβ ζ xk zk x y
  have hdH := ssnHessian_active_diag_pos c hQ D l u A hρ hβ ζ xk zk x y
  have hH_bounds : 0 < α_H ∧ α_H ≤ 1 ∧ 1 ≤ β_H :=
    normPrimalMatrix_diagPart_eig_bounds hHsub hHt rfl
  have hShat_eq : colSubmatrix A Bset * (diagPart Hsub)⁻¹ * (colSubmatrix A Bset)ᵀ + β_k⁻¹ • 1 =
      Shat := (ssnApproxSchurFull_eq_mul_inv c hQ D l u A hρ hβ ζ xk zk x y).symm
  have hC_le : (Stilde - β_k⁻¹ • 1).PosSemidef :=
    posSemidef_approxSchurDropped_sub_reg A Bset hdH _ β_k
  have hSt_le :
      (colSubmatrix A Bset * (diagPart Hsub)⁻¹ * (colSubmatrix A Bset)ᵀ + β_k⁻¹ • 1 -
        Stilde).PosSemidef := by
    rw [hShat_eq]; exact posSemidef_approxSchurFull_sub_dropped A Bset hdH _ β_k
  have hberg := bergamaschi_sqd_precond_spectrum_enclosure
    hHsub hHt hC hSt hC_le hSt_le hH_bounds.2.2
  dsimp only at hberg
  have hSbar_eq :
      normDualMatrix
          (colSubmatrix A Bset * (diagPart Hsub)⁻¹ * (colSubmatrix A Bset)ᵀ + β_k⁻¹ • 1)
          Stilde hSt = Sbar := by dsimp [Sbar]; congr 1
  rw [hSbar_eq] at hberg
  have hSbar_normSchur : Sbar = normSchurMatrix A Bset hdH
      (ISet c Q D l u A (β_k / τ_k) β_k ζ xk zk x y) hβ := rfl
  have hSbar_symm : Sbar.IsSymm := hSbar_normSchur ▸ isSymm_normSchurMatrix A Bset hdH _ hβ
  obtain ⟨_, _, hmax_mem, _⟩ := minRealEig_and_maxRealEig_mem_spectrum hSbar_symm
  have hmax_schur : β_NE ∈ spectrum ℝ (Stilde⁻¹ * Shat) := by
    change maxRealEig Sbar ∈ spectrum ℝ (Stilde⁻¹ * Shat); dsimp only [Shat, Stilde]
    rw [ssnApproxSchurDropped_def, ssnApproxSchurFull_def,
      spectrum_approxSchur_eq_normSchurMatrix A Bset hdH _ hβ, ← hSbar_normSchur]
    exact hmax_mem
  have hβNE_le : β_NE ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 :=
    (ssn_schur_eigenvalue_bounds c hQ D l u A hβ le_rfl hτ le_rfl ζ xk zk x y hmax_schur).2.2
  exact ⟨hH_bounds, ⟨hberg.1, hberg.2.1⟩, hβNE_le, hberg.2.2⟩

/-- **Empty-active-set preconditioned spectrum**: when `[Nonempty (Fin m)]` and the active set
`ssnActiveIndices` is empty (`IsEmpty`), for any `0 < β`, the preconditioned matrix equals the
identity and its real spectrum collapses to `{1}`. -/
theorem ssn_preconditioned_spectrum_empty_active
    (c : Euc n) (Q D : SqMat n) (l u : Fin n → EReal) (A : Mat[m, n]) [Nonempty (Fin m)]
    (ρ : ℝ) {β : ℝ} (hβ : 0 < β) (ζ : ℝ) (xk zk x : Euc n) (y : Euc m)
    [IsEmpty (BSet c Q D l u A ρ β ζ xk zk x y)] :
    spectrum ℝ ((ssnBlockPrecond c Q D l u A ρ β ζ xk zk x y)⁻¹ *
      ssnReducedMatrix c Q D l u A ρ β ζ xk zk x y) = {1} := by
  have hSt_eq : ssnApproxSchurDropped c Q D l u A ρ β ζ xk zk x y = β⁻¹ • 1 := by
    rw [ssnApproxSchurDropped_def, approxSchurDropped_def]
    have hzero : colSubmatrix A (BSet c Q D l u A ρ β ζ xk zk x y) *
        Matrix.diagonal (fun i ↦
          if i ∈ ISet c Q D l u A ρ β ζ xk zk x y then
            ((prinSubmatrix (ssnHessian Q l u ρ β zk x)
              (BSet c Q D l u A ρ β ζ xk zk x y)).diag i)⁻¹
          else 0) *
        (colSubmatrix A (BSet c Q D l u A ρ β ζ xk zk x y))ᵀ = 0 := by
      ext k₁ k₂; simp [Matrix.mul_apply]
    rw [hzero, zero_add]
  exact spectrum_sqdPrecond_eq_singleton_one_of_isEmpty _ _ _
    (Matrix.PosDef.one.smul (inv_pos.mpr hβ)).isUnit hSt_eq

private lemma normPrimal_maxRealEig_le_of_diag_lower
    (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m) {c_Q : ℝ} (hcQ_pos : 0 < c_Q) (hcQ : ∀ i : Fin n, c_Q ≤ Q i i)
    [Nonempty (BSet c Q D l u A ρ β ζ xk zk x y)] :
    let Bset := BSet c Q D l u A ρ β ζ xk zk x y
    let Hsub := prinSubmatrix (ssnHessian Q l u ρ β zk x) Bset
    let hHt := posDef_diagPart (posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) Bset)
    maxRealEig (normPrimalMatrix Hsub (diagPart Hsub) hHt) ≤
      1 + c_Q⁻¹ * ‖(offDiagPart Q).toEuclideanLin.toContinuousLinearMap‖ := by
  intro Bset Hsub hHt
  set Hbar := normPrimalMatrix Hsub (diagPart Hsub) hHt
  set Qoff := offDiagPart Q
  set QoffCLM := Qoff.toEuclideanLin.toContinuousLinearMap
  have hHsub : Hsub.PosDef := posDef_prinSubmatrix (posDef_ssnHessian hQ l u hρ hβ zk x) Bset
  have hHbar : Hbar.PosDef := posDef_normPrimalMatrix hHsub hHt
  have hd_ge (i : Bset) : c_Q ≤ Hsub i i :=
    (hcQ i.1).trans ((le_add_of_nonneg_right (inv_nonneg.mpr hρ.le)).trans
      (ssnHessian_diag_ge Q l u ρ hβ.le zk x i.1))
  have hd_pos (i : Bset) : 0 < Hsub.diag i := hHsub.diag_pos
  have hinvSqrt : hHt.invSqrt = Matrix.diagonal fun i : Bset ↦ (Real.sqrt (Hsub.diag i))⁻¹ :=
    invSqrt_diagonal hd_pos hHt
  have hoff_sub : offDiagPart Hsub = prinSubmatrix Qoff Bset := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Qoff]
    · have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
      simp [Hsub, offDiagPart_apply_of_ne _ hij, Qoff, hij_val]
  have hHbar_split : Hbar = 1 + hHt.invSqrt * prinSubmatrix Qoff Bset * hHt.invSqrt := by
    have h1 : Hsub = diagPart Hsub + prinSubmatrix Qoff Bset := by
      rw [← hoff_sub, diagPart_add_offDiagPart]
    have hmul : hHt.invSqrt * Hsub * hHt.invSqrt =
        hHt.invSqrt * (diagPart Hsub + prinSubmatrix Qoff Bset) * hHt.invSqrt := by rw [← h1]
    change hHt.invSqrt * Hsub * hHt.invSqrt = _
    rw [hmul, Matrix.mul_add, Matrix.add_mul, hHt.invSqrt_mul_self_mul_invSqrt]
  have hquad_bound (vE : EuclideanSpace ℝ Bset) :
      ⟪vE, Hbar.toEuclideanLin vE⟫_ℝ ≤ (1 + c_Q⁻¹ * ‖QoffCLM‖) * ‖vE‖ ^ 2 := by
    let w : EuclideanSpace ℝ Bset := WithLp.toLp 2 fun i ↦ (Real.sqrt (Hsub.diag i))⁻¹ * vE i
    let wExt : Euc n := WithLp.toLp 2 fun k ↦ if hk : k ∈ Bset then w ⟨k, hk⟩ else 0
    have hwExt_act (i : Bset) : wExt i.1 = w i := by
      change (if hk : i.1 ∈ Bset then w ⟨i.1, hk⟩ else 0) = w i
      split_ifs with hk; exacts [rfl, (hk i.2).elim]
    have hwExt_inact (j : NSet c Q D l u A ρ β ζ xk zk x y) : wExt j.1 = 0 :=
      dite_eq_right_iff.mpr fun hk ↦ (mem_ssnInactiveIndices_iff_notMem.mp j.2 hk).elim
    have hw_norm_sq : ‖w‖ ^ 2 ≤ c_Q⁻¹ * ‖vE‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      change ‖(Real.sqrt (Hsub.diag i))⁻¹ * vE i‖ ^ 2 ≤ c_Q⁻¹ * ‖vE i‖ ^ 2
      rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hd_pos i).le]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hcQ_pos (hd_ge i)) (sq_nonneg _)
    have hwExt_norm_sq : ‖wExt‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        @sum_active_inactive n m c Q D l u A ρ β ζ xk zk x y]
      have hact : (∑ i : Bset, ‖wExt i.1‖ ^ 2) = ∑ i : Bset, ‖w i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hwExt_act i]
      have hinact : (∑ j : NSet c Q D l u A ρ β ζ xk zk x y, ‖wExt j.1‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hwExt_inact j, norm_zero, zero_pow two_ne_zero]
      rw [hact, hinact, add_zero]
    have hw_quad :
        ⟪vE, (hHt.invSqrt * prinSubmatrix Qoff Bset * hHt.invSqrt).toEuclideanLin vE⟫_ℝ =
          ⟪wExt, Qoff.toEuclideanLin wExt⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, star_trivial]
      change ((hHt.invSqrt * prinSubmatrix Qoff Bset * hHt.invSqrt) *ᵥ vE.ofLp) ⬝ᵥ vE.ofLp =
        (Qoff *ᵥ wExt.ofLp) ⬝ᵥ wExt.ofLp
      have hinv_v : hHt.invSqrt *ᵥ vE.ofLp = w.ofLp := by
        rw [hinvSqrt]; ext i; simp [w, Matrix.mulVec_diagonal]
      rw [dotProduct_comm _ vE.ofLp, ← Matrix.mulVec_mulVec, hinv_v, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec,
        show vE.ofLp ᵥ* hHt.invSqrt = w.ofLp by
          rw [← hHt.isSymm_invSqrt.eq, Matrix.vecMul_transpose, hinv_v],
        dotProduct_comm _ wExt.ofLp]
      simp only [dotProduct, Matrix.mulVec, prinSubmatrix_apply]
      rw [@sum_active_inactive n m c Q D l u A ρ β ζ xk zk x y]
      have hinact_outer :
          (∑ j : NSet c Q D l u A ρ β ζ xk zk x y, wExt j.1 * ∑ k : Fin n, Qoff j.1 k * wExt k) =
            0 := Finset.sum_eq_zero fun j _ ↦ by rw [hwExt_inact j, zero_mul]
      rw [hinact_outer, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hwExt_act i]; congr 1
      rw [@sum_active_inactive n m c Q D l u A ρ β ζ xk zk x y]
      have hinact_inner :
          (∑ j : NSet c Q D l u A ρ β ζ xk zk x y, Qoff i.1 j.1 * wExt j.1) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hwExt_inact j, mul_zero]
      rw [hinact_inner, add_zero]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hwExt_act j]
    have hQoff_le : ⟪wExt, Qoff.toEuclideanLin wExt⟫_ℝ ≤ (c_Q⁻¹ * ‖QoffCLM‖) * ‖vE‖ ^ 2 := by
      calc ⟪wExt, Qoff.toEuclideanLin wExt⟫_ℝ
          ≤ ‖wExt‖ * ‖QoffCLM wExt‖ := real_inner_le_norm wExt _
        _ ≤ ‖wExt‖ * (‖QoffCLM‖ * ‖wExt‖) :=
            mul_le_mul_of_nonneg_left (QoffCLM.le_opNorm wExt) (norm_nonneg wExt)
        _ = ‖QoffCLM‖ * ‖w‖ ^ 2 := by rw [← hwExt_norm_sq]; ring
        _ ≤ ‖QoffCLM‖ * (c_Q⁻¹ * ‖vE‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hw_norm_sq (norm_nonneg QoffCLM)
        _ = (c_Q⁻¹ * ‖QoffCLM‖) * ‖vE‖ ^ 2 := by ring
    have hsplit_v : Hbar.toEuclideanLin vE =
        vE + (hHt.invSqrt * prinSubmatrix Qoff Bset * hHt.invSqrt).toEuclideanLin vE := by
      apply WithLp.ofLp_injective 2
      change Hbar *ᵥ vE.ofLp = vE.ofLp + _
      rw [hHbar_split, Matrix.add_mulVec, Matrix.one_mulVec]; rfl
    rw [hsplit_v, inner_add_right, real_inner_self_eq_norm_sq, hw_quad]; linarith
  obtain ⟨_, _, hmax_mem, _⟩ := minRealEig_and_maxRealEig_mem_spectrum hHbar.isHermitian.isSymm
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hmax_mem
  obtain ⟨v, hv_ne, hv_eig⟩ := hmax_mem
  let vE : EuclideanSpace ℝ Bset := WithLp.toLp 2 v
  have hv_pos : 0 < ‖vE‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr fun h0 ↦ hv_ne (congrArg (WithLp.ofLp (p := 2)) h0)) 2
  have hv_quad : ⟪vE, Hbar.toEuclideanLin vE⟫_ℝ = maxRealEig Hbar * ‖vE‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, EuclideanSpace.norm_sq_eq]
    change (Hbar *ᵥ v) ⬝ᵥ v = maxRealEig Hbar * ∑ i : Bset, ‖v i‖ ^ 2
    rw [hv_eig, smul_dotProduct, smul_eq_mul]; congr 1
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  exact le_of_mul_le_mul_right (hv_quad ▸ hquad_bound vE) hv_pos

/-- **Penalty-robustness of the SSN diagonal-dropping preconditioner**: for `Q.PosSemidef`,
`0 < β_k`, and `0 < τ_k` ($\rho_k = \beta_k / \tau_k$), the positive-branch upper spectral endpoint
$1 + \sqrt{\beta_{NE} - 1}$ is uniformly bounded above by $1 + \sigma_0(A)$ independently of
$(\beta_k, \tau_k)$; moreover, whenever $Q$ has a positive diagonal lower bound
`∀ i, c_Q ≤ Q i i` (`0 < c_Q`), $\beta_H \le 1 + c_Q^{-1} \|\mathrm{Off}(Q)\|_2$ holds uniformly
for all $\beta_k, \tau_k > 0$, enclosing the positive spectral branch in the penalty-independent
compact interval $[1 / (2 + c_Q^{-1} \|\mathrm{Off}(Q)\|_2),\, 1 + \sigma_0(A)]$ and bounding the
negative branch below by $-(1 + c_Q^{-1} \|\mathrm{Off}(Q)\|_2) - \sqrt{1 + \sigma_0(A)^2}$. -/
theorem ssn_preconditioned_spectrum_uniform_bound
    (c : Euc n) {Q : SqMat n} (hQ : Q.PosSemidef) (D : SqMat n) (l u : Fin n → EReal)
    (A : Mat[m, n]) [Nonempty (Fin m)] {β_k τ_k : ℝ} (hβ : 0 < β_k) (hτ : 0 < τ_k) (ζ : ℝ)
    (xk zk x : Euc n) (y : Euc m)
    [Nonempty (BSet c Q D l u A (β_k / τ_k) β_k ζ xk zk x y)] :
    let Bset := BSet c Q D l u A (β_k / τ_k) β_k ζ xk zk x y
    let Hsub := prinSubmatrix (ssnHessian Q l u (β_k / τ_k) β_k zk x) Bset
    let Shat := ssnApproxSchurFull c Q D l u A (β_k / τ_k) β_k ζ xk zk x y
    let Stilde := ssnApproxSchurDropped c Q D l u A (β_k / τ_k) β_k ζ xk zk x y
    let Hbar := normPrimalMatrix Hsub (diagPart Hsub)
      (posDef_diagPart (posDef_prinSubmatrix
        (posDef_ssnHessian hQ l u (div_pos hβ hτ) hβ zk x) Bset))
    let Sbar := normDualMatrix Shat Stilde
      (posDef_ssnApproxSchurDropped c hQ D l u A (div_pos hβ hτ) hβ ζ xk zk x y)
    let β_H := maxRealEig Hbar; let β_NE := maxRealEig Sbar
    let σA := (Matrix.toEuclideanLin A).singularValues 0
    let normOffQ := ‖(offDiagPart Q).toEuclideanLin.toContinuousLinearMap‖
    1 + Real.sqrt (β_NE - 1) ≤ 1 + σA ∧
      (∀ {c_Q : ℝ}, 0 < c_Q → (∀ i : Fin n, c_Q ≤ Q i i) →
        β_H ≤ 1 + c_Q⁻¹ * normOffQ ∧
        ∀ μ ∈ spectrum ℝ ((ssnBlockPrecond c Q D l u A (β_k / τ_k) β_k ζ xk zk x y)⁻¹ *
            ssnReducedMatrix c Q D l u A (β_k / τ_k) β_k ζ xk zk x y),
          μ ∈ Set.Icc (-(1 + c_Q⁻¹ * normOffQ) - Real.sqrt (1 + σA ^ 2)) 0 ∪
            Set.Icc (1 / (2 + c_Q⁻¹ * normOffQ)) (1 + σA)) := by
  intro Bset Hsub Shat Stilde Hbar Sbar β_H β_NE σA normOffQ
  obtain ⟨hH_bds, _, hβNE_le, hspec⟩ :=
    ssn_preconditioned_spectrum_enclosure c hQ D l u A hβ hτ ζ xk zk x y
  have hσA_nonneg : 0 ≤ σA := by
    open scoped Matrix.Norms.L2Operator in
    have hAT_norm : ‖Aᵀ‖ = σA := by
      rw [Matrix.l2_opNorm_eq_singularValues_zero (Aᵀ),
        ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    rw [← hAT_norm]; exact norm_nonneg _
  have hpos_upper : 1 + Real.sqrt (β_NE - 1) ≤ 1 + σA := by
    have hsqrt : Real.sqrt (β_NE - 1) ≤ σA := by
      rw [← Real.sqrt_sq hσA_nonneg]; exact Real.sqrt_le_sqrt (by linarith)
    linarith
  refine ⟨hpos_upper, fun {c_Q} hcQ_pos hcQ ↦ ?_⟩
  have hβH_ub : β_H ≤ 1 + c_Q⁻¹ * normOffQ :=
    normPrimal_maxRealEig_le_of_diag_lower c hQ D l u A (div_pos hβ hτ) hβ ζ xk zk x y hcQ_pos hcQ
  refine ⟨hβH_ub, fun μ hμ ↦ ?_⟩
  rcases hspec μ hμ with ⟨hneg_low, hneg_high⟩ | ⟨hpos_low, hpos_high⟩
  · refine Or.inl ⟨?_, by linarith [hH_bds.1]⟩
    linarith [Real.sqrt_le_sqrt hβNE_le]
  · refine Or.inr ⟨?_, hpos_high.trans hpos_upper⟩
    have hden_pos : 0 < 1 + β_H := by linarith [hH_bds.2.2]
    calc 1 / (2 + c_Q⁻¹ * normOffQ)
        = 1 / (1 + (1 + c_Q⁻¹ * normOffQ)) := by ring
      _ ≤ 1 / (1 + β_H) := one_div_le_one_div_of_le hden_pos (by linarith)
      _ ≤ μ := hpos_low

end PreconditionerAndSpectrum

/-! ### 4. Intended-Domain Non-Vacuity Witness on Non-Diagonal Box-Constrained $\ell_1$-QP -/

section NonVacuityWitness

/-- Joint intended-domain non-vacuity witness (`n = 3`, `m = 2`) with non-diagonal positive
definite `Q`, nonzero diagonal $\ell_1$-weight `D`, bounded extended box `K = [-1, 1]^3`, and an
SSN iterate simultaneously exhibiting: (i) nonempty active and inactive sets `Bset`, `Nset`,
(ii) nonempty interior active and dropped boundary subsets `Iset`, `Bset \ Iset`, (iii) unique
solvability of the SSN saddle system, and (iv) all Schur, preconditioned SQD, and penalty-uniform
spectral enclosures. -/
theorem exists_ssn_active_set_preconditioner_witness :
    ∃ (c : Euc 3) (Q D : SqMat 3) (l u : Fin 3 → EReal) (A : Mat[2, 3]) (b : Euc 2)
      (xk : Euc 3) (yk : Euc 2) (zk x : Euc 3) (y : Euc 2),
      let Bset := ssnActiveIndices c Q D l u A 1 1 1 xk zk x y
      let Nset := ssnInactiveIndices c Q D l u A 1 1 1 xk zk x y
      let Iset := ssnInteriorActiveSet c Q D l u A 1 1 1 xk zk x y
      Q 0 1 ≠ 0 ∧ Q.PosDef ∧ D.PosSemidef ∧ D.IsDiag ∧ BoxProjection.IsExtendedBox l u ∧
      Bset.Nonempty ∧ Nset.Nonempty ∧ Iset.Nonempty ∧ Isetᶜ.Nonempty ∧
      (∃! d : PrimalDualPair 3 2, ssnSaddleMatrix c Q D l u A 1 1 1 xk zk x y *ᵥ
          Sum.elim (pairX d).ofLp (pairY d).ofLp = ssnSaddleRHS c Q D l u A b 1 1 1 xk yk zk x y) ∧
      (∀ μ ∈ spectrum ℝ ((ssnApproxSchurDropped c Q D l u A (1 / 1) 1 1 xk zk x y)⁻¹ *
          ssnApproxSchurFull c Q D l u A (1 / 1) 1 1 xk zk x y),
        1 ≤ μ ∧ μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / 2)) ∧
      (∀ μ ∈ spectrum ℝ ((ssnBlockPrecond c Q D l u A (1 / 1) 1 1 xk zk x y)⁻¹ *
          ssnReducedMatrix c Q D l u A (1 / 1) 1 1 xk zk x y),
        μ ∈ Set.Icc
            (-(1 + (2 : ℝ)⁻¹ * ‖(offDiagPart Q).toEuclideanLin.toContinuousLinearMap‖) -
              Real.sqrt (1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2)) 0 ∪
          Set.Icc (1 / (2 + (2 : ℝ)⁻¹ * ‖(offDiagPart Q).toEuclideanLin.toContinuousLinearMap‖))
            (1 + (Matrix.toEuclideanLin A).singularValues 0)) := by
  let c : Euc 3 := WithLp.toLp 2 ![(-5 : ℝ), -5, 0]
  let Q : SqMat 3 := Matrix.of ![![3, 1, 0], ![1, 3, 0], ![0, 0, 2]]
  let D : SqMat 3 := Matrix.diagonal ![1, 1, 1]
  let l : Fin 3 → EReal := fun _ ↦ ((-1 : ℝ) : EReal)
  let u : Fin 3 → EReal := fun _ ↦ ((1 : ℝ) : EReal)
  let A : Mat[2, 3] := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
  let b : Euc 2 := 0; let xk : Euc 3 := 0; let yk : Euc 2 := 0
  let zk : Euc 3 := WithLp.toLp 2 ![0, 2, 0]; let x : Euc 3 := 0; let y : Euc 2 := 0
  have hQ01 : Q 0 1 ≠ 0 := by simp [Q]
  have hQ_symm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ_herm : Q.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQ_row (i : Fin 3) : Q.offDiagRowSum i ≤ 1 := by
    fin_cases i <;> norm_num [Q, Matrix.offDiagRowSum_def, Fin.sum_univ_three]
  have hQ_pos : Q.PosDef := hQ_herm.posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ by fin_cases i <;> norm_num [Q])
    (fun i ↦ (hQ_row i).trans_lt (by fin_cases i <;> norm_num [Q]))
  have hcQ : ∀ i : Fin 3, (2 : ℝ) ≤ Q i i := fun i ↦ by fin_cases i <;> norm_num [Q]
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_diag : D.IsDiag := Matrix.isDiag_diagonal _
  have hBox : BoxProjection.IsExtendedBox l u := fun _ ↦
    ⟨EReal.coe_le_coe_iff.mpr (by norm_num), EReal.coe_ne_top (-1 : ℝ), EReal.coe_ne_bot (1 : ℝ)⟩
  let v : Euc 3 := (1 : ℝ)⁻¹ • zk + x
  have hv0 : v 0 = 0 := by simp [v, zk, x]
  have hv1 : v 1 = 2 := by simp [v, zk, x]
  have hv2 : v 2 = 0 := by simp [v, zk, x]
  have hpv0 : BoxProjection.extendedEuclideanBoxProj l u v 0 = 0 := by
    change max (min (v 0) 1) (-1) = 0; rw [hv0]; norm_num
  have hpv1 : BoxProjection.extendedEuclideanBoxProj l u v 1 = 1 := by
    change max (min (v 1) 1) (-1) = 1; rw [hv1]; norm_num
  have hpv2 : BoxProjection.extendedEuclideanBoxProj l u v 2 = 0 := by
    change max (min (v 2) 1) (-1) = 0; rw [hv2]; norm_num
  have hr_eval (idx : Fin 3) : pmmResidual c Q l u A 1 1 xk zk x y idx =
      c idx + zk idx - BoxProjection.extendedEuclideanBoxProj l u v idx := by
    rw [pmmResidual_def]
    have hQx : (Q.toEuclideanLin x) idx = 0 := by simp [x]
    have hAy : (Aᵀ.toEuclideanLin y) idx = 0 := by simp [y]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, hQx, hAy, smul_eq_mul]
    change c idx + 0 - 0 + (zk idx + 1 * x idx) -
      1 * BoxProjection.extendedEuclideanBoxProj l u v idx + 1⁻¹ * (x idx - xk idx) = _
    simp [x, xk]
  have hr0 : pmmResidual c Q l u A 1 1 xk zk x y 0 = -5 := by rw [hr_eval, hpv0]; norm_num [c, zk]
  have hr1 : pmmResidual c Q l u A 1 1 xk zk x y 1 = -4 := by rw [hr_eval, hpv1]; norm_num [c, zk]
  have hr2 : pmmResidual c Q l u A 1 1 xk zk x y 2 = 0 := by rw [hr_eval, hpv2]; norm_num [c, zk]
  have h0_act : (0 : Fin 3) ∈ ssnActiveIndices c Q D l u A 1 1 1 xk zk x y := by
    rw [mem_ssnActiveIndices_iff_cond]; left; simp [D, x, hr0]
  have h1_act : (1 : Fin 3) ∈ ssnActiveIndices c Q D l u A 1 1 1 xk zk x y := by
    rw [mem_ssnActiveIndices_iff_cond]; left; simp [D, x, hr1]
  have h2_inact : (2 : Fin 3) ∈ ssnInactiveIndices c Q D l u A 1 1 1 xk zk x y := by
    rw [mem_ssnInactiveIndices_iff_notMem, mem_ssnActiveIndices_iff_cond]; simp [D, x, hr2]
  let i0 : ssnActiveIndices c Q D l u A 1 1 1 xk zk x y := ⟨0, h0_act⟩
  let i1 : ssnActiveIndices c Q D l u A 1 1 1 xk zk x y := ⟨1, h1_act⟩
  have hi0_int : i0 ∈ ssnInteriorActiveSet c Q D l u A 1 1 1 xk zk x y := by
    rw [mem_ssnInteriorActiveSet_iff_open_interval]
    change l 0 < (v 0 : EReal) ∧ (v 0 : EReal) < u 0
    rw [hv0]; exact ⟨EReal.coe_lt_coe_iff.mpr (by norm_num), EReal.coe_lt_coe_iff.mpr (by norm_num)⟩
  have hi1_drop : i1 ∈ (ssnInteriorActiveSet c Q D l u A 1 1 1 xk zk x y)ᶜ := by
    rw [Set.mem_compl_iff, mem_ssnInteriorActiveSet_iff_open_interval]
    change ¬ (l 1 < (v 1 : EReal) ∧ (v 1 : EReal) < u 1)
    rw [hv1]; rintro ⟨_, hlt⟩; exact absurd (EReal.coe_lt_coe_iff.mp hlt) (by norm_num)
  have : Nonempty (ssnActiveIndices c Q D l u A (1 / 1) 1 1 xk zk x y) := by
    rw [div_one]; exact ⟨i0⟩
  have hSchur :
      ∀ μ ∈ spectrum ℝ ((ssnApproxSchurDropped c Q D l u A (1 / 1) 1 1 xk zk x y)⁻¹ *
          ssnApproxSchurFull c Q D l u A (1 / 1) 1 1 xk zk x y),
        1 ≤ μ ∧ μ ≤ 1 + (Matrix.toEuclideanLin A).singularValues 0 ^ 2 * (1 / 2) := by
    intro μ hμ
    obtain ⟨h1, h2, _⟩ := ssn_schur_eigenvalue_bounds c hQ_pos.posSemidef D l u A zero_lt_one le_rfl
      zero_lt_one le_rfl 1 xk zk x y hμ
    rw [show (1 : ℝ) / (1 + (1 : ℝ)⁻¹ ^ 2 * 1) = 1 / 2 by norm_num] at h2; exact ⟨h1, h2⟩
  have hunif := (ssn_preconditioned_spectrum_uniform_bound c hQ_pos.posSemidef D l u A
    zero_lt_one zero_lt_one 1 xk zk x y).2 (by norm_num : (0 : ℝ) < 2) hcQ
  exact ⟨c, Q, D, l, u, A, b, xk, yk, zk, x, y,
    hQ01, hQ_pos, hD_psd, hD_diag, hBox, ⟨0, h0_act⟩, ⟨2, h2_inact⟩, ⟨i0, hi0_int⟩, ⟨i1, hi1_drop⟩,
    existsUnique_ssn_saddle_system c hQ_pos.posSemidef D l u A b zero_lt_one zero_lt_one zero_lt_one
      xk yk zk x y,
    hSchur, hunif.2⟩

end NonVacuityWitness

end Papers.arxiv_2201_10211
