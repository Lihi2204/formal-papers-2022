module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongping Li, Xiuying Zhang, Hongjiong Tian,
   "A low-rank algorithm for solving Lyapunov operator $\varphi$-functions within the
   matrix-valued exponential integrators", arXiv:2212.02408, https://arxiv.org/abs/2212.02408.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.Substepping
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Lyapunov Operators and Operator $\varphi$-Functions

This module formalizes the Lyapunov operator $\mathcal{L}_A[X] = A X + X A^T$, its powers,
the operator $\varphi$-functions $\varphi_l(\mathcal{L}_A)$, and the variation-of-constants
representation for linear matrix differential equations.

## Main declarations

- `lyapunovLinearMap`: the $R$-linear Lyapunov operator $X \mapsto A X + X A^T$.
- `lyapunovCLM`: the continuous $\mathbb{R}$-linear Lyapunov operator on `EuclideanSpace ℝ (n × n)`
  induced by matrix vectorization and the Frobenius inner product.
- `IsLyapunovOperator`: predicate characterizing elements of $\mathrm{Lyap}(n)$.
- `lyapunovLinearMap_pow_apply`: binomial expansion of $\mathcal{L}_A^p[X]$.
- `lyapunovPhi` and `lyapunovPhiApply`: the operator $\varphi$-function $\varphi_l(\mathcal{L}_A)$
  and its matrix action $\varphi_l(\mathcal{L}_A)[X]$.
- `lyapunovPhiApply_zero`: the exponential congruence identity
  $\varphi_0(\mathcal{L}_A)[X] = e^A X (e^A)^T$.
- `lyapunovCLM_pow_mul_lyapunovPhi` and `lyapunovPhi_eq_inv_pow_mul`: closed-form identities
  for $\varphi_l(\mathcal{L}_A)$.
- `hasDerivAt_linearMDE`: exact solution of the matrix differential equation
  $X'(t) = A X(t) + X(t) A^T + Q$ via $\varphi_1$.

## Source correspondence

- `arXiv:2212.02408v2`, Section 1 (`\label{sec:1}`): Equations `\label{1.1}`, `\label{1.1b}`,
  `\label{1.1a}`, `\label{1.2}`, `\label{1.3}`, `\label{1.4}`, `\label{1.5}`, `\label{1.6}`.
- `arXiv:2212.02408v2`, Section 2.2 (`\label{sec:2.2}`): Equation `\label{2.28}`.
- `arXiv:2212.02408v2`, Section 3 (`\label{sec:3}`): Equation `\label{3.11}`.
- `arXiv:2212.02408v2`, Section 4 (`\label{exa1}`): Equation `\label{5.2c}`.
-/

public section

namespace Papers.arxiv_2212_02408

open scoped Matrix
open NumericalAnalysis

section Algebraic

variable {n R : Type*} [CommRing R] [Fintype n]

/-- The algebraic Lyapunov operator $\mathcal{L}_A[X] = A X + X A^T$ on square matrices. -/
@[expose]
def lyapunovLinearMap (A : Matrix n n R) : Matrix n n R →ₗ[R] Matrix n n R where
  toFun X := A * X + X * Aᵀ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, add_add_add_comm]
  map_smul' c X := by simp [Matrix.smul_mul, Matrix.mul_smul, smul_add]

theorem lyapunovLinearMap_def (A : Matrix n n R) :
    lyapunovLinearMap A =
      Matrix.mulLeftLinearMap R n A + Matrix.mulRightLinearMap R n Aᵀ := by
  ext X i j
  simp [lyapunovLinearMap, Matrix.mulLeftLinearMap_apply, Matrix.mulRightLinearMap_apply]

@[simp]
theorem lyapunovLinearMap_apply (A X : Matrix n n R) :
    lyapunovLinearMap A X = A * X + X * Aᵀ := rfl

@[simp]
theorem lyapunovLinearMap_zero :
    lyapunovLinearMap (0 : Matrix n n R) = 0 := by
  ext X i j
  simp

@[simp]
theorem lyapunovLinearMap_add (A B : Matrix n n R) :
    lyapunovLinearMap (A + B) = lyapunovLinearMap A + lyapunovLinearMap B := by
  ext X i j
  simp [Matrix.add_mul, Matrix.mul_add]
  ring

@[simp]
theorem lyapunovLinearMap_smul (c : R) (A : Matrix n n R) :
    lyapunovLinearMap (c • A) = c • lyapunovLinearMap A := by
  ext X i j
  simp [Matrix.smul_mul, Matrix.mul_smul]
  ring

theorem lyapunovLinearMap_eq_sylvesterMap (A : Matrix n n R) :
    lyapunovLinearMap A = Matrix.sylvesterMap A (-Aᵀ) := by
  ext X i j
  simp [Matrix.sylvesterMap_apply, sub_eq_add_neg]

theorem lyapunovLinearMap_pow_apply [DecidableEq n] (A X : Matrix n n R) (p : ℕ) :
    (lyapunovLinearMap A ^ p) X =
      ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : R) • (A ^ j * X * (A ^ (p - j))ᵀ) := by
  have hcomm : Commute (Matrix.mulLeftLinearMap R n A) (Matrix.mulRightLinearMap R n Aᵀ) :=
    Matrix.commute_mulLeftLinearMap_mulRightLinearMap A Aᵀ
  rw [lyapunovLinearMap_def, hcomm.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← (Nat.cast_comm (p.choose j) _), ← nsmul_eq_mul, LinearMap.smul_apply,
    Nat.cast_smul_eq_nsmul, mul_apply_eq_comp, Matrix.mulLeftLinearMap_pow,
    Matrix.mulRightLinearMap_pow, Matrix.mulLeftLinearMap_apply,
    Matrix.mulRightLinearMap_apply, ← Matrix.transpose_pow, Matrix.mul_assoc]

end Algebraic

section Continuous

/-- Vectorized linear equivalence between `Matrix n n ℝ` and `EuclideanSpace ℝ (n × n)`. -/
@[expose]
noncomputable def matrixEuclideanEquiv (n : Type*) :
    Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
  (Matrix.vecLinearEquiv ℝ n n).trans (WithLp.linearEquiv 2 ℝ (n × n → ℝ)).symm

@[simp]
theorem matrixEuclideanEquiv_apply {n : Type*} (X : Matrix n n ℝ) :
    matrixEuclideanEquiv n X = WithLp.toLp 2 X.vec := by
  ext ij
  simp [matrixEuclideanEquiv, Matrix.vecLinearEquiv_apply]

@[simp]
theorem matrixEuclideanEquiv_symm_toLp_vec {n : Type*} (X : Matrix n n ℝ) :
    (matrixEuclideanEquiv n).symm (WithLp.toLp 2 X.vec) = X := by
  apply (matrixEuclideanEquiv n).injective
  simp

variable {n : Type*} [Fintype n]

/-- The continuous $\mathbb{R}$-linear Lyapunov operator $\mathcal{L}_A[X] = A X + X A^T$
on `EuclideanSpace ℝ (n × n)`. -/
@[expose]
noncomputable def lyapunovCLM (A : Matrix n n ℝ) :
    EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
  LinearMap.toContinuousLinearMap ((matrixEuclideanEquiv n).conj (lyapunovLinearMap A))

theorem lyapunovCLM_def (A : Matrix n n ℝ) :
    lyapunovCLM A =
      LinearMap.toContinuousLinearMap ((matrixEuclideanEquiv n).conj (lyapunovLinearMap A)) :=
  rfl

@[simp]
theorem lyapunovCLM_apply (A : Matrix n n ℝ) (x : EuclideanSpace ℝ (n × n)) :
    lyapunovCLM A x =
      matrixEuclideanEquiv n (lyapunovLinearMap A ((matrixEuclideanEquiv n).symm x)) := by
  simp [lyapunovCLM_def]

theorem lyapunovCLM_apply_equiv (A X : Matrix n n ℝ) :
    lyapunovCLM A (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n (A * X + X * Aᵀ) := by
  simp [lyapunovCLM_apply]

@[simp]
theorem lyapunovCLM_zero :
    lyapunovCLM (0 : Matrix n n ℝ) = 0 := by
  ext x ij
  simp

@[simp]
theorem lyapunovCLM_add (A B : Matrix n n ℝ) :
    lyapunovCLM (A + B) = lyapunovCLM A + lyapunovCLM B := by
  ext x ij
  simp

@[simp]
theorem lyapunovCLM_smul (c : ℝ) (A : Matrix n n ℝ) :
    lyapunovCLM (c • A) = c • lyapunovCLM A := by
  ext x ij
  simp

theorem lyapunovCLM_pow_apply_equiv [DecidableEq n] (A X : Matrix n n ℝ) (p : ℕ) :
    (lyapunovCLM A ^ p) (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n
        (∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) • (A ^ j * X * (A ^ (p - j))ᵀ)) := by
  have h : (lyapunovCLM A ^ p) (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n ((lyapunovLinearMap A ^ p) X) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, lyapunovCLM_apply_equiv, pow_succ',
        mul_apply_eq_comp, lyapunovLinearMap_apply]
  rw [h, lyapunovLinearMap_pow_apply]

/-- Membership in $\mathrm{Lyap}(n)$: an operator $L$ is a Lyapunov operator $\mathcal{L}_A$
for some matrix $A$. -/
@[expose]
def IsLyapunovOperator (L : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) : Prop :=
  ∃ A : Matrix n n ℝ, L = lyapunovCLM A

theorem isLyapunovOperator_def
    (L : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :
    IsLyapunovOperator L = ∃ A : Matrix n n ℝ, L = lyapunovCLM A := rfl

@[simp]
theorem isLyapunovOperator_iff
    {L : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)} :
    IsLyapunovOperator L ↔ ∃ A : Matrix n n ℝ, L = lyapunovCLM A := Iff.rfl

theorem isLyapunovOperator_lyapunovCLM (A : Matrix n n ℝ) :
    IsLyapunovOperator (lyapunovCLM A) := ⟨A, rfl⟩

/-- The operator $\varphi$-function $\varphi_l(\mathcal{L}_A)$ on `EuclideanSpace ℝ (n × n)`. -/
@[expose]
noncomputable def lyapunovPhi (l : ℕ) (A : Matrix n n ℝ) :
    EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
  phiSeries l (lyapunovCLM A)

/-- The matrix action $\varphi_l(\mathcal{L}_A)[X] \in \mathbb{R}^{n \times n}$. -/
@[expose]
noncomputable def lyapunovPhiApply (l : ℕ) (A X : Matrix n n ℝ) : Matrix n n ℝ :=
  (matrixEuclideanEquiv n).symm (lyapunovPhi l A (matrixEuclideanEquiv n X))

theorem lyapunovPhi_def (l : ℕ) (A : Matrix n n ℝ) :
    lyapunovPhi l A = phiSeries l (lyapunovCLM A) := rfl

theorem lyapunovPhiApply_def (l : ℕ) (A X : Matrix n n ℝ) :
    lyapunovPhiApply l A X =
      (matrixEuclideanEquiv n).symm (lyapunovPhi l A (matrixEuclideanEquiv n X)) := rfl

theorem matrixEuclideanEquiv_lyapunovPhiApply (l : ℕ) (A X : Matrix n n ℝ) :
    matrixEuclideanEquiv n (lyapunovPhiApply l A X) =
      lyapunovPhi l A (matrixEuclideanEquiv n X) :=
  (matrixEuclideanEquiv n).apply_symm_apply _

theorem lyapunovPhi_eq_tsum (l : ℕ) (A : Matrix n n ℝ) :
    lyapunovPhi l A = ∑' k : ℕ, (((k + l).factorial : ℝ)⁻¹) • (lyapunovCLM A ^ k) :=
  phiSeries_eq_tsum ℝ l (lyapunovCLM A)

@[simp]
theorem lyapunovPhi_zero (A : Matrix n n ℝ) :
    lyapunovPhi 0 A = NormedSpace.exp (lyapunovCLM A) :=
  phiSeries_zero (lyapunovCLM A)

theorem lyapunovPhi_succ_eq_integral (l : ℕ) (A : Matrix n n ℝ) :
    lyapunovPhi (l + 1) A =
      ∫ θ in (0 : ℝ)..1,
        (θ ^ l / (l.factorial : ℝ)) • NormedSpace.exp ((1 - θ) • lyapunovCLM A) :=
  phiSeries_succ_eq_integral l (lyapunovCLM A)

theorem lyapunovCLM_mul_lyapunovPhi_succ (l : ℕ) (A : Matrix n n ℝ) :
    lyapunovCLM A * lyapunovPhi (l + 1) A =
      lyapunovPhi l A -
        ((l.factorial : ℝ)⁻¹) •
          (1 : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :=
  ContinuousLinearMap.ext fun x ↦ apply_phiSeries_succ (lyapunovCLM A) l x

theorem lyapunovPhiApply_succ (l : ℕ) (A X : Matrix n n ℝ) :
    lyapunovPhiApply l A X =
      lyapunovLinearMap A (lyapunovPhiApply (l + 1) A X) + ((l.factorial : ℝ)⁻¹) • X := by
  apply (matrixEuclideanEquiv n).injective
  have h := congr_arg (fun T ↦ T (matrixEuclideanEquiv n X))
    (lyapunovCLM_mul_lyapunovPhi_succ l A)
  simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self] at h
  rw [matrixEuclideanEquiv_lyapunovPhiApply, eq_add_of_sub_eq h.symm, map_add, map_smul,
    ← matrixEuclideanEquiv_lyapunovPhiApply (l + 1)]
  simp

/-- Cleared-denominator closed-form identity for $\varphi_l(\mathcal{L}_A)$:
$\mathcal{L}_A^l \varphi_l(\mathcal{L}_A) =
  e^{\mathcal{L}_A} - \sum_{j=0}^{l-1} \mathcal{L}_A^j / j!$. -/
theorem lyapunovCLM_pow_mul_lyapunovPhi (l : ℕ) (A : Matrix n n ℝ) :
    lyapunovCLM A ^ l * lyapunovPhi l A =
      NormedSpace.exp (lyapunovCLM A) -
        ∑ j ∈ Finset.range l, ((j.factorial : ℝ)⁻¹) • (lyapunovCLM A ^ j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc, lyapunovCLM_mul_lyapunovPhi_succ, mul_sub, ih,
      Finset.sum_range_succ, mul_smul_comm, mul_one, sub_sub]

/-- Invertible closed-form identity for $\varphi_l(\mathcal{L}_A)$ when $\mathcal{L}_A$ is a unit:
$\varphi_l(\mathcal{L}_A) =
  \mathcal{L}_A^{-l} \left(e^{\mathcal{L}_A} - \sum_{j=0}^{l-1} \mathcal{L}_A^j / j!\right)$. -/
theorem lyapunovPhi_eq_inv_pow_mul (l : ℕ) (A : Matrix n n ℝ)
    (hL : IsUnit (lyapunovCLM A)) :
    lyapunovPhi l A =
      ((hL.unit⁻¹ : (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n))ˣ) :
        EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) ^ l *
        (NormedSpace.exp (lyapunovCLM A) -
          ∑ j ∈ Finset.range l, ((j.factorial : ℝ)⁻¹) • (lyapunovCLM A ^ j)) := by
  rw [← lyapunovCLM_pow_mul_lyapunovPhi, ← mul_assoc]
  have hcancel :
      ((hL.unit⁻¹ : (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n))ˣ) :
        EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) ^ l * lyapunovCLM A ^ l = 1 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ, pow_succ', ← mul_assoc, mul_assoc (_ ^ l),
        show ((hL.unit⁻¹ : (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n))ˣ) :
          EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) * lyapunovCLM A = 1 by
          conv_lhs => rhs; rw [← hL.unit_spec]
          exact Units.inv_mul _,
        mul_one, ih]
  rw [hcancel, one_mul]

/-- The matrix congruence representation of the Lyapunov exponential:
$e^{\mathcal{L}_A}[X] = e^A X (e^A)^T$. -/
theorem exp_lyapunovCLM_apply_equiv [DecidableEq n] (A X : Matrix n n ℝ) :
    NormedSpace.exp (lyapunovCLM A) (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n (NormedSpace.exp A * X * (NormedSpace.exp A)ᵀ) := by
  open scoped Matrix.Norms.Operator in
  let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let Lmul : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
    LinearMap.toContinuousLinearMap
      ((matrixEuclideanEquiv n).conj (Matrix.mulLeftLinearMap ℝ n A))
  let Rmul : EuclideanSpace ℝ (n × n) →L[ℝ] EuclideanSpace ℝ (n × n) :=
    LinearMap.toContinuousLinearMap
      ((matrixEuclideanEquiv n).conj (Matrix.mulRightLinearMap ℝ n Aᵀ))
  have hsplit : lyapunovCLM A = Lmul + Rmul := by
    ext x ij
    simp [Lmul, Rmul, lyapunovCLM_apply, lyapunovLinearMap_def]
  have hcomm : Commute Lmul Rmul := by
    ext x ij
    simp [Lmul, Rmul, mul_apply_eq_comp, Matrix.mulLeftLinearMap_apply,
      Matrix.mulRightLinearMap_apply, Matrix.mul_assoc]
  have hexpL : ∀ (Y : Matrix n n ℝ) (k : ℕ), (Lmul ^ k) (matrixEuclideanEquiv n Y) =
      matrixEuclideanEquiv n (A ^ k * Y) := by
    intro Y k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp [Lmul, pow_succ', Matrix.mul_assoc]
  have hexpR : ∀ k : ℕ, (Rmul ^ k) (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n (X * (A ^ k)ᵀ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      simp [Rmul, pow_succ', Matrix.transpose_mul, Matrix.mul_assoc]
  have hL_apply : ∀ Y : Matrix n n ℝ, NormedSpace.exp Lmul (matrixEuclideanEquiv n Y) =
      matrixEuclideanEquiv n (NormedSpace.exp A * Y) := by
    intro Y
    have hsum1 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((Lmul ^ k) (matrixEuclideanEquiv n Y)))
        (NormedSpace.exp Lmul (matrixEuclideanEquiv n Y)) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (n × n))
          (matrixEuclideanEquiv n Y)).hasSum
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Lmul)
    have hsum2 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • matrixEuclideanEquiv n (A ^ k * Y))
        (matrixEuclideanEquiv n (NormedSpace.exp A * Y)) := by
      let f : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ (n × n) :=
        LinearMap.toContinuousLinearMap
          ((matrixEuclideanEquiv n).toLinearMap ∘ₗ LinearMap.mulRight ℝ Y)
      exact ((NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A).mapL f).congr_fun fun k ↦ by
        simp [f, NormedSpace.expSeries_apply_eq]
    simp_rw [hexpL] at hsum1
    exact hsum1.unique hsum2
  have hR_apply : NormedSpace.exp Rmul (matrixEuclideanEquiv n X) =
      matrixEuclideanEquiv n (X * (NormedSpace.exp A)ᵀ) := by
    have hsum1 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((Rmul ^ k) (matrixEuclideanEquiv n X)))
        (NormedSpace.exp Rmul (matrixEuclideanEquiv n X)) := by
      simpa [NormedSpace.expSeries_apply_eq] using
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (n × n))
          (matrixEuclideanEquiv n X)).hasSum
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Rmul)
    have hsum2 : HasSum
        (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • matrixEuclideanEquiv n (X * (A ^ k)ᵀ))
        (matrixEuclideanEquiv n (X * (NormedSpace.exp A)ᵀ)) := by
      let g : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
        { toFun := fun M ↦ X * Mᵀ
          map_add' := fun M₁ M₂ ↦ by simp [Matrix.transpose_add, Matrix.mul_add]
          map_smul' := fun c M ↦ by simp [Matrix.transpose_smul] }
      let f : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ (n × n) :=
        LinearMap.toContinuousLinearMap ((matrixEuclideanEquiv n).toLinearMap ∘ₗ g)
      exact ((NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) A).mapL f).congr_fun fun k ↦ by
        simp [f, g, NormedSpace.expSeries_apply_eq]
    simp_rw [hexpR] at hsum1
    exact hsum1.unique hsum2
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp, hR_apply, hL_apply,
    Matrix.mul_assoc]

/-- Equation `\label{3.11}` (corrected with transpose):
$\varphi_0(\mathcal{L}_A)[X] = e^A X (e^A)^T$. -/
theorem lyapunovPhiApply_zero [DecidableEq n] (A X : Matrix n n ℝ) :
    lyapunovPhiApply 0 A X = NormedSpace.exp A * X * (NormedSpace.exp A)ᵀ := by
  rw [lyapunovPhiApply_def, lyapunovPhi_zero, exp_lyapunovCLM_apply_equiv,
    LinearEquiv.symm_apply_apply]

/-- Algebraic identity for constant-inhomogeneity linear differential Lyapunov equations:
$e^{t \mathcal{L}_A}[X_0] + t \varphi_1(t \mathcal{L}_A)[Q] =
  X_0 + t \varphi_1(t \mathcal{L}_A)[\mathcal{L}_A[X_0] + Q]$. -/
theorem exp_lyapunov_add_phi1_eq (A X₀ Q : Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
        t • phiSeries 1 (t • lyapunovCLM A) (matrixEuclideanEquiv n Q) =
      matrixEuclideanEquiv n X₀ +
        t • phiSeries 1 (t • lyapunovCLM A)
          (matrixEuclideanEquiv n (lyapunovLinearMap A X₀ + Q)) := by
  have h1 := phiSeries_succ_apply_smul (lyapunovCLM A) 0 t (matrixEuclideanEquiv n X₀)
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    phiSeries_zero, map_smul] at h1
  have h0 : NormedSpace.exp (t • lyapunovCLM A) (matrixEuclideanEquiv n X₀) =
      matrixEuclideanEquiv n X₀ +
        t • phiSeries 1 (t • lyapunovCLM A) (lyapunovCLM A (matrixEuclideanEquiv n X₀)) := by
    have := eq_add_of_sub_eq h1.symm
    rw [this, add_comm]
  rw [h0, add_assoc, ← smul_add, ← map_add, lyapunovCLM_apply_equiv, ← map_add]
  rfl

/-- The exact solution trajectory
$X(t) = e^{(t - t_0)\mathcal{L}_A}[X_0] + (t - t_0) \varphi_1((t - t_0)\mathcal{L}_A)[Q]$
satisfies the linear matrix differential equation $X'(t) = A X(t) + X(t) A^T + Q$. -/
theorem hasDerivAt_linearMDE (A X₀ Q : Matrix n n ℝ) (t₀ t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
        (s - t₀) • phiSeries 1 ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n Q))
      (lyapunovCLM A
          (NormedSpace.exp ((t - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
            (t - t₀) • phiSeries 1 ((t - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n Q)) +
        matrixEuclideanEquiv n Q) t := by
  let v : Fin 2 → EuclideanSpace ℝ (n × n) :=
    ![matrixEuclideanEquiv n X₀, matrixEuclideanEquiv n Q]
  have htraj : ∀ s : ℝ,
      NormedSpace.exp ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
        (s - t₀) • phiSeries 1 ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n Q) =
      phiCombTraj (lyapunovCLM A) v (s - t₀) := by
    intro s
    rw [phiCombTraj_def, Fin.sum_univ_two]
    simp [v]
  have heq : (fun s : ℝ ↦ NormedSpace.exp ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n X₀) +
      (s - t₀) • phiSeries 1 ((s - t₀) • lyapunovCLM A) (matrixEuclideanEquiv n Q)) =
      fun s : ℝ ↦ phiCombTraj (lyapunovCLM A) v (s - t₀) :=
    funext htraj
  rw [heq, htraj t]
  have hd := (hasDerivAt_phiCombTraj (lyapunovCLM A) v (t - t₀)).scomp t
    ((hasDerivAt_id t).sub_const t₀)
  simp only [Function.comp_def, id_eq, Fin.sum_univ_one, Fin.val_zero, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, one_smul, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero, v] at hd
  exact hd

end Continuous

end Papers.arxiv_2212_02408
