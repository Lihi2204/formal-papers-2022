module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Baranzini, Ivan Beschastnyi, "Morse
   index and determinant of block Jacobi matrices via optimal control", arXiv:2212.07642v1,
   https://arxiv.org/abs/2212.07642. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2212_07642.Defs
public import Papers.arxiv_2212_07642.LagrangeMultiplier
public import Papers.arxiv_2212_07642.DeterminantFormula
import Mathlib.Algebra.Order.Star.Real

/-!
# Characteristic Polynomial Degree and Nondegeneracy (`arXiv:2212.07642v1`, Sections 2 & 4)

This module formalizes the remaining analytical and spectral results of Stefano Baranzini and
Ivan Beschastnyi, *Morse index and determinant of block Jacobi matrices via optimal control*
(`arXiv:2212.07642v1`):

1. **Positive definiteness and symmetric square root of $T$** (`LQRSystem.posDef_jacobiT`,
   `LQRSystem.isHermitian_jacobiT`, `LQRSystem.jacobiTSqrt`, `LQRSystem.jacobiTInvSqrt`,
   Section 4).
2. **Eigenvalue factorization of $\det(T - X Q)$ and Lemma 5 exact polynomial degree**
   (`LQRSystem.normalizedJacobiQ`, `LQRSystem.det_jacobiMatrixPoly_eq_prod_eigenvalues`,
   `LQRSystem.natDegree_det_jacobiMatrixPoly`, `LQRSystem.natDegree_flow3Poly`).
3. **Section 2 characterization of $\tau = \frac{1}{2}$ not being an eigenvalue of $\mathcal{J}$**
   (`LQRSystem.half_not_eigenvalue_iff_all_Q_invertible`).
4. **Non-vacuity witness** (`nonvacuity_blockJacobi_n2_N2`) exhibiting a genuine $n = 2, N = 2$
   block Jacobi system with non-diagonal invertible $R_k$ and indefinite symmetric $S_k$
   satisfying both Assumption 1 and symmetric $Q_k$.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2212_07642

open Matrix Finset Polynomial

noncomputable section

/-! ### 1. Private spectral and matrix rank helpers over $\mathbb{R}$ -/

private theorem unitary_transpose_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) :
    (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff'.mp U.2)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem unitary_mul_transpose_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℝ) :
    (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff.mp U.2)
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private theorem isHermitian_spectral_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h

private theorem rank_mul_left_of_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q A : Matrix ι ι ℝ) (hQP : Q * P = 1) :
    (P * A).rank = A.rank := by
  have hPinj : Function.Injective P.mulVecLin := fun x y hxy ↦ by
    have h1 := congrArg (Q *ᵥ ·) hxy
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hQP] using h1
  change Module.finrank ℝ (LinearMap.range (P * A).mulVecLin) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  exact (Submodule.equivMapOfInjective P.mulVecLin hPinj
    (LinearMap.range A.mulVecLin)).finrank_eq.symm

private theorem rank_mul_right_of_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q A : Matrix ι ι ℝ) (hPQ : P * Q = 1) :
    (A * P).rank = A.rank := by
  have hPsurj : Function.Surjective P.mulVecLin := fun y ↦
    ⟨Q *ᵥ y, by simp [Matrix.mulVec_mulVec, hPQ]⟩
  change Module.finrank ℝ (LinearMap.range (A * P).mulVecLin) =
    Module.finrank ℝ (LinearMap.range A.mulVecLin)
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr hPsurj)]

private theorem one_sub_C_mul_X_ne_zero (c : ℝ) :
    (1 - Polynomial.C c * Polynomial.X : ℝ[X]) ≠ 0 := by
  intro h0
  have hev := congrArg (Polynomial.eval 0) h0
  simp at hev

private theorem natDegree_one_sub_C_mul_X (c : ℝ) :
    (1 - Polynomial.C c * Polynomial.X : ℝ[X]).natDegree = if c = 0 then 0 else 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    have hrew : (1 - Polynomial.C c * Polynomial.X : ℝ[X]) =
        Polynomial.C (-c) * Polynomial.X + Polynomial.C 1 := by
      simp [sub_eq_add_neg, add_comm]
    have hdeg1 : (Polynomial.C (-c) * Polynomial.X : ℝ[X]).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X (-c) (neg_ne_zero.mpr hc)
    rw [hrew, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hdeg1
    · rw [Polynomial.natDegree_C, hdeg1]; decide

private theorem natDegree_prod_one_sub_C_mul_X {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∏ i : ι, (1 - Polynomial.C (f i) * Polynomial.X : ℝ[X])).natDegree =
      Fintype.card { i : ι // f i ≠ 0 } := by
  rw [Polynomial.natDegree_prod _ _ (fun i _ ↦ one_sub_C_mul_X_ne_zero (f i))]
  simp only [natDegree_one_sub_C_mul_X]
  classical
  have hsum : (∑ i : ι, if f i = 0 then 0 else 1) = ∑ i : ι, if f i ≠ 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : f i = 0 <;> simp [h]
  rw [hsum, ← Finset.card_filter, Fintype.card_subtype]

private theorem poly_ext_eval {p q : ℝ[X]} (h : ∀ s : ℝ, p.eval s = q.eval s) : p = q :=
  p.eq_of_infinite_eval_eq q (by simpa [h] using Set.infinite_univ)

namespace LQRSystem

variable {n : ℕ}

/-! ### 2. Positive definiteness and symmetric square root of $T$ (Section 4) -/

/-- Under Assumption 1, the state-to-control matrix $L$ has unit determinant. -/
theorem isUnit_det_stateToControlMatrix {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    IsUnit (sys.stateToControlMatrix N).det := by
  rw [sys.det_stateToControlMatrix N]
  refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun i _ ↦ ?_
  rw [Matrix.det_nonsing_inv]
  exact (h.isUnit_det_B i.val).ringInverse

/-- Under Assumption 1, the tridiagonal matrix $T = \mathcal{I}_0$ is positive definite
(Section 4). -/
theorem posDef_jacobiT {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiT N).PosDef := by
  rw [sys.jacobiT_eq_stateToControl_factorization h N]
  have hF : ((sys.resolveMatrix N)ᵀ * sys.resolveMatrix N).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (sys.resolveMatrix N)
  have hMid : (1 + (sys.resolveMatrix N)ᵀ * sys.resolveMatrix N).PosDef :=
    Matrix.PosDef.one.add_posSemidef hF
  have hLinj : Function.Injective (sys.stateToControlMatrix N).mulVec := fun x y hxy ↦ by
    have hL := sys.isUnit_det_stateToControlMatrix h N
    have h1 := congrArg ((sys.stateToControlMatrix N)⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hMid.conjTranspose_mul_mul_same hLinj

/-- Under Assumption 1, the tridiagonal matrix $T = \mathcal{I}_0$ is symmetric (Hermitian). -/
theorem isHermitian_jacobiT {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiT N).IsHermitian :=
  (sys.posDef_jacobiT h N).isHermitian

/-- The positive definite symmetric square root $T^{1/2}$ of $T = \mathcal{I}_0$, constructed via
the spectral theorem for real symmetric matrices (Section 4). -/
def jacobiTSqrt (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  let hT := sys.isHermitian_jacobiT h N
  (hT.eigenvectorUnitary : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hT.eigenvalues i)) *
    (hT.eigenvectorUnitary : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)ᵀ

theorem jacobiTSqrt_def (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.jacobiTSqrt h N =
      ((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
          Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt ((sys.isHermitian_jacobiT h N).eigenvalues i)) *
        ((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
          Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)ᵀ := by rfl

/-- The positive definite symmetric inverse square root $T^{-1/2}$ of $T = \mathcal{I}_0$
(Section 4). -/
def jacobiTInvSqrt (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  let hT := sys.isHermitian_jacobiT h N
  (hT.eigenvectorUnitary : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hT.eigenvalues i))⁻¹) *
    (hT.eigenvectorUnitary : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)ᵀ

theorem jacobiTInvSqrt_def (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.jacobiTInvSqrt h N =
      ((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
          Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt ((sys.isHermitian_jacobiT h N).eigenvalues i))⁻¹) *
        ((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
          Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)ᵀ := by rfl

/-- The square root $T^{1/2}$ is positive definite (Section 4). -/
theorem posDef_jacobiTSqrt {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiTSqrt h N).PosDef := by
  rw [jacobiTSqrt_def]
  have hT := sys.posDef_jacobiT h N
  have hD : (Matrix.diagonal
      (fun i ↦ Real.sqrt ((sys.isHermitian_jacobiT h N).eigenvalues i))).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ Real.sqrt_pos.mpr (hT.eigenvalues_pos i)
  have hU := unitary_mul_transpose_self (sys.isHermitian_jacobiT h N).eigenvectorUnitary
  have hUinj : Function.Injective
      ((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
        Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)ᵀ.mulVec := fun x y hxy ↦ by
    have h1 := congrArg
      (((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
        Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hU] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.conjTranspose_mul_mul_same hUinj

/-- The square root $T^{1/2}$ is symmetric (Section 4). -/
theorem isSymm_jacobiTSqrt {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiTSqrt h N).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (sys.posDef_jacobiTSqrt h N).isHermitian

/-- The inverse square root $T^{-1/2}$ is positive definite (Section 4). -/
theorem posDef_jacobiTInvSqrt {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiTInvSqrt h N).PosDef := by
  rw [jacobiTInvSqrt_def]
  have hT := sys.posDef_jacobiT h N
  have hD : (Matrix.diagonal
      (fun i ↦ (Real.sqrt ((sys.isHermitian_jacobiT h N).eigenvalues i))⁻¹)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hT.eigenvalues_pos i))
  have hU := unitary_mul_transpose_self (sys.isHermitian_jacobiT h N).eigenvectorUnitary
  have hUinj : Function.Injective
      ((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
        Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)ᵀ.mulVec := fun x y hxy ↦ by
    have h1 := congrArg
      (((sys.isHermitian_jacobiT h N).eigenvectorUnitary :
        Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, hU] using h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.conjTranspose_mul_mul_same hUinj

/-- The inverse square root $T^{-1/2}$ is symmetric (Section 4). -/
theorem isSymm_jacobiTInvSqrt {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    (sys.jacobiTInvSqrt h N).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (sys.posDef_jacobiTInvSqrt h N).isHermitian

/-- The square root identity $T^{1/2} T^{1/2} = T$ (Section 4). -/
theorem jacobiTSqrt_mul_self {sys : LQRSystem n} (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.jacobiTSqrt h N * sys.jacobiTSqrt h N = sys.jacobiT N := by
  have hT := sys.posDef_jacobiT h N
  have hH := sys.isHermitian_jacobiT h N
  let U : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := (hH.eigenvectorUnitary : _)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary
  have hsq : (fun i ↦ Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues i)) =
      hH.eigenvalues := funext fun i ↦ Real.mul_self_sqrt (le_of_lt (hT.eigenvalues_pos i))
  rw [jacobiTSqrt_def]
  calc U * Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * Uᵀ *
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * Uᵀ)
      = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i))) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
    _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, hsq]
    _ = sys.jacobiT N := (isHermitian_spectral_real hH).symm

/-- Cancellation $T^{1/2} T^{-1/2} = I$. -/
theorem jacobiTSqrt_mul_jacobiTInvSqrt {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.jacobiTSqrt h N * sys.jacobiTInvSqrt h N = 1 := by
  have hT := sys.posDef_jacobiT h N
  have hH := sys.isHermitian_jacobiT h N
  let U : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := (hH.eigenvectorUnitary : _)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := unitary_mul_transpose_self hH.eigenvectorUnitary
  rw [jacobiTSqrt_def, jacobiTInvSqrt_def]
  calc U * Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * Uᵀ *
        (U * Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹) * Uᵀ)
      = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) * (Uᵀ * U) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i)) *
          Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i))⁻¹)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]
    _ = U * 1 * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ Real.sqrt (hH.eigenvalues i) * (Real.sqrt (hH.eigenvalues i))⁻¹) =
              fun _ ↦ (1 : ℝ) := funext fun i ↦
            mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hT.eigenvalues_pos i)))
          rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hUUt]

/-- Cancellation $T^{-1/2} T^{1/2} = I$. -/
theorem jacobiTInvSqrt_mul_jacobiTSqrt {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.jacobiTInvSqrt h N * sys.jacobiTSqrt h N = 1 := by
  have hmul := congrArg Matrix.transpose (sys.jacobiTSqrt_mul_jacobiTInvSqrt h N)
  rw [Matrix.transpose_mul, Matrix.transpose_one, (sys.isSymm_jacobiTSqrt h N).eq,
    (sys.isSymm_jacobiTInvSqrt h N).eq] at hmul
  exact hmul

/-! ### 3. Eigenvalue factorization of $\det(T - X Q)$ and Lemma 5 exact degree -/

/-- Under standing symmetry of $Q_k$, the block-diagonal matrix $Q = \mathrm{diag}(Q_1, \dots, Q_N)$
is symmetric. -/
theorem isSymm_jacobiQ {sys : LQRSystem n} (hQ : sys.IsSymmetricQ) (N : ℕ) :
    (sys.jacobiQ N).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, jacobiQ_apply]
  by_cases hij : j = i
  · subst hij
    have hQa := congrFun (congrFun ((sys.isSymmetricQ_iff.mp hQ) (j.val + 1)) a) b
    simpa [Matrix.transpose_apply] using hQa
  · simp [hij, Ne.symm hij]

/-- The symmetric normalized matrix $M = T^{-1/2} Q T^{-1/2}$ appearing in the proof of Lemma 5
(Section 4). -/
def normalizedJacobiQ (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
  sys.jacobiTInvSqrt h N * sys.jacobiQ N * sys.jacobiTInvSqrt h N

theorem normalizedJacobiQ_def (sys : LQRSystem n) (h : sys.InvertibilityAssumption) (N : ℕ) :
    sys.normalizedJacobiQ h N =
      sys.jacobiTInvSqrt h N * sys.jacobiQ N * sys.jacobiTInvSqrt h N := by rfl

/-- When every $Q_k$ is symmetric, the normalized matrix $M = T^{-1/2} Q T^{-1/2}$ is symmetric
(Hermitian). -/
theorem isHermitian_normalizedJacobiQ {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (N : ℕ) :
    (sys.normalizedJacobiQ h N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, normalizedJacobiQ_def,
    Matrix.transpose_mul, Matrix.transpose_mul, (sys.isSymm_jacobiTInvSqrt h N).eq,
    (sys.isSymm_jacobiQ hQ N).eq, Matrix.mul_assoc]

/-- Eigenvalue factorization of $\det(T - X Q)$ in Lemma 5 (`\label{lemma:char_polynomial}`,
Section 4):
$\det(T - X Q) = \det(T) \prod_i (1 - \lambda_i X)$, where $\lambda_i$ are the eigenvalues of
$M = T^{-1/2} Q T^{-1/2}$. -/
theorem det_jacobiMatrixPoly_eq_prod_eigenvalues {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (N : ℕ) :
    (sys.jacobiMatrixPoly N).det =
      Polynomial.C (sys.jacobiT N).det *
        ∏ i : Fin N × Fin n,
          (1 - Polynomial.C ((sys.isHermitian_normalizedJacobiQ h hQ N).eigenvalues i) *
            Polynomial.X) := by
  let hM := sys.isHermitian_normalizedJacobiQ h hQ N
  let V : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := (hM.eigenvectorUnitary : _)
  have hVVt : V * Vᵀ = 1 := unitary_mul_transpose_self hM.eigenvectorUnitary
  have hMspec : sys.normalizedJacobiQ h N = V * Matrix.diagonal hM.eigenvalues * Vᵀ :=
    isHermitian_spectral_real hM
  apply poly_ext_eval
  intro s
  rw [sys.eval_det_jacobiMatrixPoly N s, sys.jacobiMatrix_eq_jacobiT_sub_smul_jacobiQ N s,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  have hconj : sys.jacobiT N - s • sys.jacobiQ N =
      sys.jacobiTSqrt h N * (1 - s • sys.normalizedJacobiQ h N) * sys.jacobiTSqrt h N := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, sys.jacobiTSqrt_mul_self h N,
      normalizedJacobiQ_def, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    symm
    calc sys.jacobiTSqrt h N * (sys.jacobiTInvSqrt h N * sys.jacobiQ N * sys.jacobiTInvSqrt h N) *
          sys.jacobiTSqrt h N
        = (sys.jacobiTSqrt h N * sys.jacobiTInvSqrt h N) * sys.jacobiQ N *
            (sys.jacobiTInvSqrt h N * sys.jacobiTSqrt h N) := by simp only [Matrix.mul_assoc]
      _ = sys.jacobiQ N := by
          rw [sys.jacobiTSqrt_mul_jacobiTInvSqrt h N, sys.jacobiTInvSqrt_mul_jacobiTSqrt h N,
            Matrix.one_mul, Matrix.mul_one]
  have hdiag : 1 - s • sys.normalizedJacobiQ h N =
      V * Matrix.diagonal (fun i ↦ 1 - hM.eigenvalues i * s) * Vᵀ := by
    conv_lhs => rw [hMspec]
    calc (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) -
          s • (V * Matrix.diagonal hM.eigenvalues * Vᵀ)
        = V * 1 * Vᵀ - V * (s • Matrix.diagonal hM.eigenvalues) * Vᵀ := by
          rw [Matrix.mul_one, hVVt, Matrix.mul_smul, Matrix.smul_mul]
      _ = V * (1 - s • Matrix.diagonal hM.eigenvalues) * Vᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = V * Matrix.diagonal (fun i ↦ 1 - hM.eigenvalues i * s) * Vᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [mul_comm]
          · simp [hij]
  rw [hconj, Matrix.det_mul, Matrix.det_mul,
    show (sys.jacobiTSqrt h N).det * (1 - s • sys.normalizedJacobiQ h N).det *
        (sys.jacobiTSqrt h N).det =
      ((sys.jacobiTSqrt h N).det * (sys.jacobiTSqrt h N).det) *
        (1 - s • sys.normalizedJacobiQ h N).det by ring,
    ← Matrix.det_mul, sys.jacobiTSqrt_mul_self h N, hdiag, Matrix.det_mul, Matrix.det_mul,
    show V.det * (Matrix.diagonal (fun i ↦ 1 - hM.eigenvalues i * s)).det * Vᵀ.det =
      (V.det * Vᵀ.det) * (Matrix.diagonal (fun i ↦ 1 - hM.eigenvalues i * s)).det by ring,
    ← Matrix.det_mul, hVVt, Matrix.det_one, one_mul, Matrix.det_diagonal]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

private theorem curry_jacobiQ_mulVec (sys : LQRSystem n) {N : ℕ}
    (x : Fin N × Fin n → ℝ) (k : Fin N) :
    Function.curry (sys.jacobiQ N *ᵥ x) k = sys.Q (k.val + 1) *ᵥ Function.curry x k := by
  ext a
  simp only [Function.curry_apply, Matrix.mulVec, dotProduct, jacobiQ_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Ne.symm hjk]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private def kerJacobiQEquiv (sys : LQRSystem n) (N : ℕ) :
    LinearMap.ker (sys.jacobiQ N).mulVecLin ≃ₗ[ℝ]
      ∀ k : Fin N, LinearMap.ker (sys.Q (k.val + 1)).mulVecLin where
  toFun x k := ⟨Function.curry x.1 k, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← sys.curry_jacobiQ_mulVec x.1 k]
    have hx : sys.jacobiQ N *ᵥ x.1 = 0 := LinearMap.mem_ker.mp x.2
    rw [hx]; rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Function.uncurry (fun k ↦ (f k).1), by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext ⟨k, a⟩
    have h := congrFun (sys.curry_jacobiQ_mulVec (Function.uncurry (fun j ↦ (f j).1)) k) a
    simp only [Function.curry_apply, Function.curry_uncurry] at h
    rw [h]
    exact congrFun (LinearMap.mem_ker.mp (f k).2) a⟩
  left_inv x := Subtype.ext (Function.uncurry_curry x.1)
  right_inv f := funext fun k ↦ Subtype.ext rfl

/-- The kernel dimension of the block-diagonal matrix $Q = \mathrm{diag}(Q_1, \dots, Q_N)$ is the
sum of the kernel dimensions of the blocks $Q_1, \dots, Q_N$. -/
theorem finrank_ker_jacobiQ (sys : LQRSystem n) (N : ℕ) :
    Module.finrank ℝ (LinearMap.ker (sys.jacobiQ N).mulVecLin) =
      ∑ k ∈ Finset.Icc 1 N, Module.finrank ℝ (LinearMap.ker (sys.Q k).mulVecLin) := by
  rw [(sys.kerJacobiQEquiv N).finrank_eq, Module.finrank_pi_fintype,
    Fin.sum_univ_eq_sum_range (fun k ↦ Module.finrank ℝ (LinearMap.ker (sys.Q (k + 1)).mulVecLin))
      N]
  refine Finset.sum_bij (fun i _ ↦ i + 1)
    (fun i hi ↦ by simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

/-- **Lemma 5** (exact degree of $\det(T - X Q)$, Section 4):
$\deg \det(T - X Q) = n N - \sum_{k=1}^N \dim(\ker Q_k)$. -/
theorem natDegree_det_jacobiMatrixPoly {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (N : ℕ) :
    (sys.jacobiMatrixPoly N).det.natDegree =
      n * N - ∑ k ∈ Finset.Icc 1 N, Module.finrank ℝ (LinearMap.ker (sys.Q k).mulVecLin) := by
  let hM := sys.isHermitian_normalizedJacobiQ h hQ N
  have hTdet : (sys.jacobiT N).det ≠ 0 := ne_of_gt (sys.posDef_jacobiT h N).det_pos
  rw [sys.det_jacobiMatrixPoly_eq_prod_eigenvalues h hQ N,
    Polynomial.natDegree_C_mul hTdet,
    natDegree_prod_one_sub_C_mul_X hM.eigenvalues,
    ← hM.rank_eq_card_non_zero_eigs]
  have hrank : (sys.normalizedJacobiQ h N).rank = (sys.jacobiQ N).rank := by
    rw [normalizedJacobiQ_def,
      rank_mul_right_of_inv (sys.jacobiTInvSqrt h N) (sys.jacobiTSqrt h N) _
        (sys.jacobiTInvSqrt_mul_jacobiTSqrt h N),
      rank_mul_left_of_inv (sys.jacobiTInvSqrt h N) (sys.jacobiTSqrt h N) _
        (sys.jacobiTSqrt_mul_jacobiTInvSqrt h N)]
  rw [hrank]
  have hrn := LinearMap.finrank_range_add_finrank_ker (sys.jacobiQ N).mulVecLin
  have hdim : Module.finrank ℝ (Fin N × Fin n → ℝ) = n * N := by
    rw [Module.finrank_pi_fintype]
    simp [mul_comm]
  rw [hdim, sys.finrank_ker_jacobiQ N] at hrn
  change Module.finrank ℝ (LinearMap.range (sys.jacobiQ N).mulVecLin) = _
  omega

/-- **Lemma 5** (exact degree of $\det(\Phi_{N+1}^3(X))$,
Section 4): $\deg \det(\Phi_{N+1}^3(X)) = n N - \sum_{k=1}^N \dim(\ker Q_k)$. -/
theorem natDegree_flow3Poly {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (N : ℕ) :
    (sys.flow3Poly N).natDegree =
      n * N - ∑ k ∈ Finset.Icc 1 N, Module.finrank ℝ (LinearMap.ker (sys.Q k).mulVecLin) := by
  have hc : IsUnit ((sys.propagator 0 (N + 1)).det *
      ∏ k ∈ Finset.range (N + 1), (sys.GammaInv k).det) := by
    refine (sys.isUnit_det_propagator h 0 (N + 1)).mul ?_
    exact Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun k _ ↦ sys.isUnit_det_GammaInv h k
  have hdeg := congrArg Polynomial.natDegree (sys.det_jacobiMatrixPoly h N)
  rw [Polynomial.natDegree_C_mul hc.ne_zero] at hdeg
  rw [← hdeg]
  exact sys.natDegree_det_jacobiMatrixPoly h hQ N

/-! ### 4. Section 2 eigenvalue-$\frac{1}{2}$ nondegeneracy characterization -/

private theorem sum_Icc_dotProduct_Q_eq_jacobiQ (sys : LQRSystem n) (N : ℕ)
    (u v : ControlSpace n N) :
    (∑ i ∈ Finset.Icc 1 N,
        dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v)) =
      dotProduct (sys.interiorStateMap N u)
        (sys.jacobiQ N *ᵥ sys.interiorStateMap N v) := by
  have hIcc : (∑ i ∈ Finset.Icc 1 N,
        dotProduct (sys.endpointMap N i u) (sys.Q i *ᵥ sys.endpointMap N i v)) =
      ∑ k : Fin N,
        dotProduct (sys.endpointMap N (k.val + 1) u)
          (sys.Q (k.val + 1) *ᵥ sys.endpointMap N (k.val + 1) v) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ dotProduct (sys.endpointMap N (i + 1) u)
        (sys.Q (i + 1) *ᵥ sys.endpointMap N (i + 1) v)) N]
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi; simp only [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by simp only [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by
        simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by
        simp only [Finset.mem_Icc] at hi
        rw [show i - 1 + 1 = i by omega])
  rw [hIcc]
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [interiorStateMap_apply]
  congr 1
  have hcur := congrFun (sys.curry_jacobiQ_mulVec (sys.interiorStateMap N v) k) a
  have hfv : Function.curry (sys.interiorStateMap N v) k = sys.endpointMap N (k.val + 1) v := by
    ext b; simp [Function.curry_apply]
  rw [hfv] at hcur
  exact hcur.symm

/-- **Section 2 eigenvalue-$\frac{1}{2}$ characterization**: $\tau = \frac{1}{2}$ is not an
eigenvalue of $\mathcal{J}$ on $\ker E^{N+1}$ if and only if every weight matrix $Q_k$
($1 \le k \le N$) is nondegenerate ($\det Q_k$ is a unit). -/
theorem half_not_eigenvalue_iff_all_Q_invertible {sys : LQRSystem n}
    (h : sys.InvertibilityAssumption) (hQ : sys.IsSymmetricQ) (N : ℕ) :
    (∀ u ∈ sys.constrainedSubspace N N,
      (∀ v ∈ sys.constrainedSubspace N N,
        sys.functionalBilin N 1 N u v =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1),
            dotProduct (controlAt u i) (controlAt v i)) → u = 0) ↔
      ∀ k ∈ Finset.Icc 1 N, IsUnit (sys.Q k).det := by
  have hmem_iff : ∀ w : ControlSpace n N,
      w ∈ sys.constrainedSubspace N N ↔ w ∈ LinearMap.ker (sys.endpointMap N (N + 1)) := fun w ↦ by
    rw [mem_constrainedSubspace_iff, controlFiltration_top, and_iff_right Submodule.mem_top,
      LinearMap.mem_ker]
  have heq_iff : ∀ u v : ControlSpace n N,
      (sys.functionalBilin N 1 N u v =
        (1 / 2 : ℝ) * ∑ i ∈ Finset.range (N + 1), dotProduct (controlAt u i) (controlAt v i)) ↔
      dotProduct (sys.interiorStateMap N u)
        (sys.jacobiQ N *ᵥ sys.interiorStateMap N v) = 0 := fun u v ↦ by
    rw [functionalBilin_apply, one_mul, sys.sum_Icc_dotProduct_Q_eq_jacobiQ N u v]
    constructor <;> intro heq <;> linarith
  have hQsymm : (sys.jacobiQ N)ᵀ = sys.jacobiQ N := (sys.isSymm_jacobiQ hQ N).eq
  constructor
  · intro hne k hk
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨z, hz_ne, hz⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := sys.Q k)).mpr hdet
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    let k0 : Fin N := ⟨k - 1, by omega⟩
    let x : Fin N × Fin n → ℝ := fun p ↦ if p.1 = k0 then z p.2 else 0
    have hQx : sys.jacobiQ N *ᵥ x = 0 := by
      ext ⟨j, a⟩
      have hcur := congrFun (sys.curry_jacobiQ_mulVec x j) a
      simp only [Function.curry_apply] at hcur
      rw [hcur]
      by_cases hj : j = k0
      · subst hj
        have hxj : Function.curry x k0 = z := by ext b; simp [x]
        have hk0 : k0.val + 1 = k := by dsimp [k0]; omega
        rw [hxj, hk0, hz]; rfl
      · have hxj : Function.curry x j = 0 := by ext b; simp [x, hj]
        rw [hxj, Matrix.mulVec_zero]; rfl
    let u : ControlSpace n N := sys.controlOfState N x
    have hu_mem : u ∈ sys.constrainedSubspace N N :=
      (hmem_iff u).mpr (sys.controlOfState_mem_ker h x)
    have hu_state : sys.interiorStateMap N u = x := sys.interiorStateMap_controlOfState h x
    have hu_zero : u = 0 := hne u hu_mem fun v _ ↦ by
      rw [heq_iff, hu_state, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm, hQx,
        zero_dotProduct]
    have hx_zero : x = 0 := by rw [← hu_state, hu_zero, map_zero]
    apply hz_ne
    ext a
    have hxa := congrFun hx_zero (k0, a)
    simpa [x] using hxa
  · intro hall u hu hrad
    have hu_ker : u ∈ LinearMap.ker (sys.endpointMap N (N + 1)) := (hmem_iff u).mp hu
    have hdot_all : ∀ y : Fin N × Fin n → ℝ,
        dotProduct (sys.interiorStateMap N u) (sys.jacobiQ N *ᵥ y) = 0 := by
      intro y
      let v : ControlSpace n N := sys.controlOfState N y
      have hv_mem : v ∈ sys.constrainedSubspace N N :=
        (hmem_iff v).mpr (sys.controlOfState_mem_ker h y)
      have hv_state : sys.interiorStateMap N v = y := sys.interiorStateMap_controlOfState h y
      have h1 := (heq_iff u v).mp (hrad v hv_mem)
      rwa [hv_state] at h1
    have hQx : sys.jacobiQ N *ᵥ sys.interiorStateMap N u = 0 := by
      have hself := hdot_all (sys.jacobiQ N *ᵥ sys.interiorStateMap N u)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm] at hself
      exact dotProduct_self_eq_zero.mp hself
    have hx_zero : sys.interiorStateMap N u = 0 := by
      ext ⟨k, a⟩
      have hcur := sys.curry_jacobiQ_mulVec (sys.interiorStateMap N u) k
      rw [hQx] at hcur
      have hQk : sys.Q (k.val + 1) *ᵥ Function.curry (sys.interiorStateMap N u) k = 0 :=
        hcur.symm
      have hk_mem : k.val + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hdet : IsUnit (sys.Q (k.val + 1)).det := hall (k.val + 1) hk_mem
      have h0 := congrArg ((sys.Q (k.val + 1))⁻¹ *ᵥ ·) hQk
      rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
        Matrix.one_mulVec] at h0
      exact congrFun h0 a
    rw [← sys.controlOfState_interiorStateMap h hu_ker, hx_zero, map_zero]

end LQRSystem

/-! ### 5. Non-vacuity witness on genuine $n = 2, N = 2$ carriers -/

/-- Non-vacuity witness: there exists a genuine $n = 2, N = 2$ block Jacobi system with
indefinite symmetric diagonal blocks $S_k$ and non-diagonal invertible superdiagonal blocks $R_k$
whose associated LQR system `LQRSystem.ofBlockJacobi S R` jointly satisfies
`InvertibilityAssumption` and `IsSymmetricQ`. -/
theorem nonvacuity_blockJacobi_n2_N2 :
    ∃ (S R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ k, (S k).IsSymm) ∧
      (∀ k, ∃ v w : Fin 2 → ℝ,
        0 < dotProduct v (S k *ᵥ v) ∧ dotProduct w (S k *ᵥ w) < 0) ∧
      (∀ k, R k 0 1 ≠ 0) ∧
      (∀ k, IsUnit (R k).det) ∧
      (LQRSystem.ofBlockJacobi S R).InvertibilityAssumption ∧
      (LQRSystem.ofBlockJacobi S R).IsSymmetricQ := by
  let S : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then !![(1 : ℝ), 0; 0, -1] else !![(0 : ℝ), 1; 1, 0]
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if k = 0 then !![(1 : ℝ), 1; 0, 1] else !![(2 : ℝ), 1; 1, 1]
  have hS : ∀ k, (S k).IsSymm := fun k ↦ by
    fin_cases k <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [S])
  have hSindef : ∀ k, ∃ v w : Fin 2 → ℝ,
      0 < dotProduct v (S k *ᵥ v) ∧ dotProduct w (S k *ᵥ w) < 0 := fun k ↦ by
    fin_cases k
    · refine ⟨![1, 0], ![0, 1], ?_, ?_⟩ <;>
        norm_num [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · refine ⟨![1, 1], ![1, -1], ?_, ?_⟩ <;>
        norm_num [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hRnondiag : ∀ k, R k 0 1 ≠ 0 := fun k ↦ by
    fin_cases k <;> norm_num [R]
  have hRunit : ∀ k, IsUnit (R k).det := fun k ↦ by
    fin_cases k <;>
      · rw [Matrix.det_fin_two]
        norm_num [R]
  exact ⟨S, R, hS, hSindef, hRnondiag, hRunit,
    LQRSystem.invertibilityAssumption_ofBlockJacobi S R hRunit,
    LQRSystem.isSymmetricQ_ofBlockJacobi S R hS⟩

end

end Papers.arxiv_2212_07642
