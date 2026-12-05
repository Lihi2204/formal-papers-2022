module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Krolicki, Sarang Sutavani, and Umesh Vaidya, "Koopman-based Policy Iteration for Robust
Optimal Control", arXiv:2204.10987 (v1), https://arxiv.org/abs/2204.10987v1. Original paper
copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Extended Dynamic Mode Decomposition and Koopman Policy Iteration Steps

This module formalizes the finite-dimensional Extended Dynamic Mode Decomposition (EDMD)
approximation of the Koopman operator and generator from snapshot data, together with the
least-squares cost regression and Galerkin-projected policy iteration steps of Koopman Policy
Iteration (KPI) from Krolicki, Sutavani, and Vaidya (`arXiv:2204.10987v1`):

1. **EDMD empirical Gram/cross-covariance matrices and finite-dimensional Koopman approximation**:
   lifted snapshot matrix `liftedMatrix`, empirical covariance matrices `edmdG` and `edmdA`,
   Moore–Penrose EDMD Koopman operator `edmdMatrix = G⁺ A`, and generator `edmdGenerator K Δt =
   Δt⁻¹ • (K - 1)`. We prove symmetry, positive semidefiniteness, positive definiteness under full
   column rank of the lifted snapshots, exactness of the normal equations `G * (G⁺ * A) = A` for
   arbitrary nonempty snapshot sets (even when `G` is singular), simultaneous Frobenius optimality
   for both `min_K ‖G * K - A‖_F` and `min_K ‖Ψ_X * K - Ψ_Y‖_F`, uniqueness under invertible `G`,
   and exact recovery on Koopman-invariant subspaces.
2. **KPI cost least-squares regression and finite-dimensional policy iteration**: the stage-cost
   regression target `costRegressionTarget`, Moore–Penrose coefficient vector `kpiCostCoeff`,
   Euclidean least-squares optimality, unique minimum-norm characterization, full-column-rank
   uniqueness, exact recovery when the cost lies in the span of the basis, linear value-function
   approximation `basisApprox` with its gradient formula, control and adversary policy updates
   `kpiControlUpdate` and `kpiAdversaryUpdate`, linear generator step `IsKPILinearStep`, and exact
   PDE recovery on Koopman-invariant subspaces.
3. **Concrete `Fin 2` recovery witnesses**: explicit two-dimensional linear diagonal dynamics and
   cost regression examples verifying exact recovery of `K`, `L`, and the cost coefficient vector.

## Main declarations

- `Papers.arxiv_2204_10987.liftedMatrix`, `Papers.arxiv_2204_10987.edmdG`,
  `Papers.arxiv_2204_10987.edmdA`, `Papers.arxiv_2204_10987.edmdMatrix`,
  `Papers.arxiv_2204_10987.edmdGenerator`: EDMD snapshot matrix, empirical covariance matrices,
  pseudoinverse Koopman approximation, and generator approximation.
- `Papers.arxiv_2204_10987.edmdG_eq_lifted_transpose_mul`,
  `Papers.arxiv_2204_10987.isSymm_edmdG`, `Papers.arxiv_2204_10987.posSemidef_edmdG`,
  `Papers.arxiv_2204_10987.posDef_edmdG_of_mulVec_injective`,
  `Papers.arxiv_2204_10987.edmdA_eq_lifted_transpose_mul`: algebraic and positivity properties of
  `edmdG` and `edmdA`.
- `Papers.arxiv_2204_10987.edmdMatrix_isMatrixLeastSquaresSol`,
  `Papers.arxiv_2204_10987.edmdMatrix_unique_of_isUnit_edmdG`,
  `Papers.arxiv_2204_10987.edmdG_mul_edmdMatrix_eq_edmdA`,
  `Papers.arxiv_2204_10987.edmdMatrix_isMatrixLeastSquaresSol_lifted`,
  `Papers.arxiv_2204_10987.edmdMatrix_exact_of_invariant_subspace`,
  `Papers.arxiv_2204_10987.edmdGenerator_exact_of_invariant_subspace`: Frobenius optimality,
  normal-equation exactness, and invariant-subspace recovery for EDMD.
- `Papers.arxiv_2204_10987.costRegressionTarget`, `Papers.arxiv_2204_10987.kpiCostCoeff`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_isLeastSquaresSol`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_min_norm`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_unique_of_mulVec_injective`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_exact_of_in_span`: KPI cost regression least-squares
  theory.
- `Papers.arxiv_2204_10987.basisApprox`, `Papers.arxiv_2204_10987.gradient_basisApprox`,
  `Papers.arxiv_2204_10987.kpiControlUpdate`, `Papers.arxiv_2204_10987.kpiControlUpdate_eq_sum`,
  `Papers.arxiv_2204_10987.kpiAdversaryUpdate`,
  `Papers.arxiv_2204_10987.kpiAdversaryUpdate_eq_sum`,
  `Papers.arxiv_2204_10987.IsKPILinearStep`,
  `Papers.arxiv_2204_10987.existsUnique_isKPILinearStep_of_isUnit`,
  `Papers.arxiv_2204_10987.kpi_exact_galerkin_recovery`: value-function approximation, policy
  updates, and exact Galerkin recovery of the policy-evaluation PDE.
- `Papers.arxiv_2204_10987.edmd_exact_recovery_fin_two`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_exact_recovery_fin_two`: concrete `Fin 2` witnesses.

## Source correspondence

- `root.tex`, Section II.B,
  Eqs. `\eqref{data}`, `\eqref{edmd_formula}`, `\eqref{Gene_def}`:
  `Papers.arxiv_2204_10987.liftedMatrix`, `Papers.arxiv_2204_10987.edmdG`,
  `Papers.arxiv_2204_10987.edmdA`, `Papers.arxiv_2204_10987.edmdMatrix`,
  `Papers.arxiv_2204_10987.edmdGenerator`,
  `Papers.arxiv_2204_10987.edmdMatrix_isMatrixLeastSquaresSol`,
  `Papers.arxiv_2204_10987.edmdMatrix_isMatrixLeastSquaresSol_lifted`,
  `Papers.arxiv_2204_10987.edmdMatrix_exact_of_invariant_subspace`,
  `Papers.arxiv_2204_10987.edmdGenerator_exact_of_invariant_subspace`.
- `root.tex`, Section IV.A,
  Eqs. `\eqref{ls_cost}`, `\eqref{ls_cost_sol}`, `\eqref{aa1}` and policy update equations:
  `Papers.arxiv_2204_10987.costRegressionTarget`, `Papers.arxiv_2204_10987.kpiCostCoeff`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_isLeastSquaresSol`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_min_norm`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_unique_of_mulVec_injective`,
  `Papers.arxiv_2204_10987.kpiCostCoeff_exact_of_in_span`,
  `Papers.arxiv_2204_10987.basisApprox`, `Papers.arxiv_2204_10987.gradient_basisApprox`,
  `Papers.arxiv_2204_10987.kpiControlUpdate`, `Papers.arxiv_2204_10987.kpiAdversaryUpdate`,
  `Papers.arxiv_2204_10987.IsKPILinearStep`,
  `Papers.arxiv_2204_10987.existsUnique_isKPILinearStep_of_isUnit`,
  `Papers.arxiv_2204_10987.kpi_exact_galerkin_recovery`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2204_10987

/-! ### 1. EDMD lifted snapshot matrices and empirical Gram/cross-covariance matrices -/

section LiftedMatrix

variable {X M N : Type*}

/-- The lifted snapshot matrix `Ψ_X : Matrix M N ℝ` whose `(m, j)` entry evaluates the `j`-th
observable `Ψ · j` at the `m`-th snapshot `xs m`. -/
def liftedMatrix (Ψ : X → N → ℝ) (xs : M → X) : Matrix M N ℝ :=
  Matrix.of fun m j ↦ Ψ (xs m) j

/-- Definitional formula for `Papers.arxiv_2204_10987.liftedMatrix`. -/
theorem liftedMatrix_def (Ψ : X → N → ℝ) (xs : M → X) :
    liftedMatrix Ψ xs = Matrix.of fun m j ↦ Ψ (xs m) j := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2204_10987.liftedMatrix`. -/
@[simp, grind =]
theorem liftedMatrix_apply (Ψ : X → N → ℝ) (xs : M → X) (m : M) (j : N) :
    liftedMatrix Ψ xs m j = Ψ (xs m) j := by rfl

end LiftedMatrix

section EDMDGramAndCross

variable {X M N : Type*} [Fintype M]

/-- The empirical EDMD Gram matrix
`G = (|M|)⁻¹ • ∑ m : M, Ψ(x_m) Ψ(x_m)ᵀ : Matrix N N ℝ` formed from snapshots `xs`. -/
noncomputable def edmdG (Ψ : X → N → ℝ) (xs : M → X) : Matrix N N ℝ :=
  ((Fintype.card M : ℝ)⁻¹) • ∑ m : M, Matrix.vecMulVec (Ψ (xs m)) (Ψ (xs m))

/-- Definitional formula for `Papers.arxiv_2204_10987.edmdG`. -/
theorem edmdG_def (Ψ : X → N → ℝ) (xs : M → X) :
    edmdG Ψ xs = ((Fintype.card M : ℝ)⁻¹) • ∑ m : M, Matrix.vecMulVec (Ψ (xs m)) (Ψ (xs m)) := by
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2204_10987.edmdG`. -/
@[simp, grind =]
theorem edmdG_apply (Ψ : X → N → ℝ) (xs : M → X) (i j : N) :
    edmdG Ψ xs i j = ((Fintype.card M : ℝ)⁻¹) * ∑ m : M, Ψ (xs m) i * Ψ (xs m) j := by
  simp [edmdG, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical EDMD Gram matrix factors as `(|M|)⁻¹ • (Ψ_Xᵀ * Ψ_X)`. -/
theorem edmdG_eq_lifted_transpose_mul (Ψ : X → N → ℝ) (xs : M → X) :
    edmdG Ψ xs = ((Fintype.card M : ℝ)⁻¹) • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs) := by
  ext i j
  simp [edmdG_apply, Matrix.mul_apply]

/-- The empirical EDMD Gram matrix `edmdG Ψ xs` is symmetric. -/
theorem isSymm_edmdG (Ψ : X → N → ℝ) (xs : M → X) : (edmdG Ψ xs).IsSymm := by
  rw [edmdG_eq_lifted_transpose_mul]
  ext i j
  simp [Matrix.mul_apply, mul_comm]

/-- The empirical EDMD Gram matrix `edmdG Ψ xs` is positive semidefinite. -/
theorem posSemidef_edmdG [Finite N] (Ψ : X → N → ℝ) (xs : M → X) : (edmdG Ψ xs).PosSemidef := by
  let _ : Fintype N := Fintype.ofFinite N
  rw [edmdG_eq_lifted_transpose_mul]
  have hpsd : ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (liftedMatrix Ψ xs)
  exact hpsd.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The empirical EDMD cross-covariance matrix
`A = (|M|)⁻¹ • ∑ m : M, Ψ(x_m) Ψ(y_m)ᵀ : Matrix N N ℝ` formed from paired snapshots `(xs, ys)`. -/
noncomputable def edmdA (Ψ : X → N → ℝ) (xs ys : M → X) : Matrix N N ℝ :=
  ((Fintype.card M : ℝ)⁻¹) • ∑ m : M, Matrix.vecMulVec (Ψ (xs m)) (Ψ (ys m))

/-- Definitional formula for `Papers.arxiv_2204_10987.edmdA`. -/
theorem edmdA_def (Ψ : X → N → ℝ) (xs ys : M → X) :
    edmdA Ψ xs ys =
      ((Fintype.card M : ℝ)⁻¹) • ∑ m : M, Matrix.vecMulVec (Ψ (xs m)) (Ψ (ys m)) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2204_10987.edmdA`. -/
@[simp, grind =]
theorem edmdA_apply (Ψ : X → N → ℝ) (xs ys : M → X) (i j : N) :
    edmdA Ψ xs ys i j = ((Fintype.card M : ℝ)⁻¹) * ∑ m : M, Ψ (xs m) i * Ψ (ys m) j := by
  simp [edmdA, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical EDMD cross-covariance matrix factors as `(|M|)⁻¹ • (Ψ_Xᵀ * Ψ_Y)`. -/
theorem edmdA_eq_lifted_transpose_mul (Ψ : X → N → ℝ) (xs ys : M → X) :
    edmdA Ψ xs ys = ((Fintype.card M : ℝ)⁻¹) • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ ys) := by
  ext i j
  simp [edmdA_apply, Matrix.mul_apply]

end EDMDGramAndCross

section EDMDMatrix

variable {X M N : Type*} [Fintype M] [Fintype N]

/-- If there is at least one snapshot (`0 < Fintype.card M`) and the lifted snapshot matrix
`liftedMatrix Ψ xs` has injective `mulVec` (full column rank), then `edmdG Ψ xs` is positive
definite. -/
theorem posDef_edmdG_of_mulVec_injective {Ψ : X → N → ℝ} {xs : M → X}
    (hM : 0 < Fintype.card M) (hinj : Function.Injective (liftedMatrix Ψ xs).mulVec) :
    (edmdG Ψ xs).PosDef := by
  rw [edmdG_eq_lifted_transpose_mul]
  have hpd : ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posDef_conjTranspose_mul_self_of_mulVec_injective hinj
  exact hpd.smul (inv_pos.mpr (Nat.cast_pos.mpr hM))

/-- The finite-dimensional EDMD Koopman matrix `K_edmd = G⁺ * A : Matrix N N ℝ`. -/
noncomputable def edmdMatrix (Ψ : X → N → ℝ) (xs ys : M → X) : Matrix N N ℝ :=
  (edmdG Ψ xs).pinv * edmdA Ψ xs ys

/-- Definitional formula for `Papers.arxiv_2204_10987.edmdMatrix`. -/
theorem edmdMatrix_def (Ψ : X → N → ℝ) (xs ys : M → X) :
    edmdMatrix Ψ xs ys = (edmdG Ψ xs).pinv * edmdA Ψ xs ys := by rfl

/-- `edmdMatrix Ψ xs ys` minimizes the Frobenius objective `‖edmdG Ψ xs * K - edmdA Ψ xs ys‖_F`
over all `K : Matrix N N ℝ`. -/
theorem edmdMatrix_isMatrixLeastSquaresSol (Ψ : X → N → ℝ) (xs ys : M → X) :
    (edmdG Ψ xs).IsMatrixLeastSquaresSol (edmdA Ψ xs ys) (edmdMatrix Ψ xs ys) :=
  Matrix.isMatrixLeastSquaresSol_pinv_mul (edmdG Ψ xs) (edmdA Ψ xs ys)

/-- When the empirical Gram matrix `edmdG Ψ xs` is invertible, `edmdMatrix Ψ xs ys` is the unique
Frobenius minimizer of `‖edmdG Ψ xs * K - edmdA Ψ xs ys‖_F`. -/
theorem edmdMatrix_unique_of_isUnit_edmdG [DecidableEq N] {Ψ : X → N → ℝ} {xs ys : M → X}
    (hG : IsUnit (edmdG Ψ xs)) :
    ∃! K : Matrix N N ℝ, (edmdG Ψ xs).IsMatrixLeastSquaresSol (edmdA Ψ xs ys) K := by
  have hinj : Function.Injective (edmdG Ψ xs).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hG
  exact Matrix.existsUnique_isMatrixLeastSquaresSol_of_mulVec_injective hinj (edmdA Ψ xs ys)

private lemma mul_pinv_mul_transpose_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • (Bᵀ * B)) * (c • (Bᵀ * B)).pinv * Bᵀ = Bᵀ := by
  classical
  let G : Matrix n n ℝ := c • (Bᵀ * B)
  let P : Matrix n n ℝ := G * G.pinv
  have hPherm : Pᴴ = P := (Matrix.isHermitian_mul_pinv G).eq
  have hGmul : (1 - P) * G = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  have hD : ((1 - P) * Bᵀ) * ((1 - P) * Bᵀ)ᴴ = 0 := by
    have hPsub : (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPherm]
    have hBB : Bᵀ * B = c⁻¹ • G := by
      simp [G, smul_smul, inv_mul_cancel₀ hc]
    calc ((1 - P) * Bᵀ) * ((1 - P) * Bᵀ)ᴴ
        = (1 - P) * (Bᵀ * B) * (1 - P) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
              Matrix.transpose_transpose, hPsub]
            simp only [Matrix.mul_assoc]
      _ = c⁻¹ • (((1 - P) * G) * (1 - P)) := by
            rw [hBB, Matrix.mul_smul, Matrix.smul_mul]
      _ = 0 := by rw [hGmul, Matrix.zero_mul, smul_zero]
  have hzero : ((1 - P) * Bᵀ)ᴴ = 0 := by
    have hD' : (((1 - P) * Bᵀ)ᴴ)ᴴ * ((1 - P) * Bᵀ)ᴴ = 0 := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hD
    exact Matrix.conjTranspose_mul_self_eq_zero.mp hD'
  have hsub : (1 - P) * Bᵀ = 0 := by
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hzero
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hsub
  exact hsub.symm

/-- Exact EDMD normal-equation identity: for any nonempty snapshot index type `M` (without
requiring `edmdG Ψ xs` to be invertible), `edmdG Ψ xs * edmdMatrix Ψ xs ys = edmdA Ψ xs ys`. -/
theorem edmdG_mul_edmdMatrix_eq_edmdA [Nonempty M]
    (Ψ : X → N → ℝ) (xs ys : M → X) :
    edmdG Ψ xs * edmdMatrix Ψ xs ys = edmdA Ψ xs ys := by
  have hc : ((Fintype.card M : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [edmdMatrix_def, edmdG_eq_lifted_transpose_mul, edmdA_eq_lifted_transpose_mul]
  calc
    ((Fintype.card M : ℝ)⁻¹ • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs)) *
        (((Fintype.card M : ℝ)⁻¹ • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs)).pinv *
          ((Fintype.card M : ℝ)⁻¹ • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ ys)))
      = (Fintype.card M : ℝ)⁻¹ •
          ((((Fintype.card M : ℝ)⁻¹ • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs)) *
            ((Fintype.card M : ℝ)⁻¹ • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ xs)).pinv *
              (liftedMatrix Ψ xs)ᵀ) * liftedMatrix Ψ ys) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (Fintype.card M : ℝ)⁻¹ • ((liftedMatrix Ψ xs)ᵀ * liftedMatrix Ψ ys) := by
          rw [mul_pinv_mul_transpose_eq (liftedMatrix Ψ xs) hc]

/-- For any nonempty snapshot index type `M`, the EDMD matrix `edmdMatrix Ψ xs ys` is also a
Frobenius least-squares minimizer of the direct lifted-snapshot regression objective
`‖liftedMatrix Ψ xs * K - liftedMatrix Ψ ys‖_F`. -/
theorem edmdMatrix_isMatrixLeastSquaresSol_lifted [Nonempty M]
    (Ψ : X → N → ℝ) (xs ys : M → X) :
    (liftedMatrix Ψ xs).IsMatrixLeastSquaresSol (liftedMatrix Ψ ys) (edmdMatrix Ψ xs ys) := by
  rw [Matrix.isMatrixLeastSquaresSol_iff_conjTranspose_mul_eq,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  have hG := edmdG_mul_edmdMatrix_eq_edmdA Ψ xs ys
  rw [edmdG_eq_lifted_transpose_mul, edmdA_eq_lifted_transpose_mul, Matrix.smul_mul] at hG
  have hc : ((Fintype.card M : ℝ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact smul_right_injective (Matrix N N ℝ) hc hG

/-- **Exact EDMD recovery on a Koopman-invariant subspace.** If the lifted snapshots evolve
linearly as `Ψ (ys m) = Kᵀ *ᵥ Ψ (xs m)` for every `m` and the empirical Gram matrix `edmdG Ψ xs`
is invertible, then `edmdMatrix Ψ xs ys = K`. -/
theorem edmdMatrix_exact_of_invariant_subspace [DecidableEq N] {Ψ : X → N → ℝ} {xs ys : M → X}
    {K : Matrix N N ℝ} (hinv : ∀ m : M, Ψ (ys m) = Kᵀ *ᵥ Ψ (xs m))
    (hG : IsUnit (edmdG Ψ xs)) :
    edmdMatrix Ψ xs ys = K := by
  have hY : liftedMatrix Ψ ys = liftedMatrix Ψ xs * K := by
    ext m j
    have hm := congrFun (hinv m) j
    simpa [liftedMatrix_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hm
  have hA : edmdA Ψ xs ys = edmdG Ψ xs * K := by
    rw [edmdA_eq_lifted_transpose_mul, edmdG_eq_lifted_transpose_mul, hY, Matrix.smul_mul,
      Matrix.mul_assoc]
  rw [edmdMatrix_def, hA, Matrix.IsUnit.pinv_eq_inv hG, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.one_mul]

end EDMDMatrix

section EDMDGenerator

variable {X M N : Type*}

/-- The finite-dimensional EDMD approximation of the Koopman generator `L = Δt⁻¹ • (K - 1)`. -/
noncomputable def edmdGenerator [DecidableEq N] (K : Matrix N N ℝ) (Δt : ℝ) : Matrix N N ℝ :=
  Δt⁻¹ • (K - 1)

/-- Definitional formula for `Papers.arxiv_2204_10987.edmdGenerator`. -/
theorem edmdGenerator_def [DecidableEq N] (K : Matrix N N ℝ) (Δt : ℝ) :
    edmdGenerator K Δt = Δt⁻¹ • (K - 1) := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2204_10987.edmdGenerator`. -/
@[simp, grind =]
theorem edmdGenerator_apply [DecidableEq N] (K : Matrix N N ℝ) (Δt : ℝ) (i j : N) :
    edmdGenerator K Δt i j = Δt⁻¹ * (K i j - (1 : Matrix N N ℝ) i j) := by rfl

/-- **Exact EDMD generator recovery.** Under the hypotheses of
`edmdMatrix_exact_of_invariant_subspace`, if `K = 1 + Δt • L` with `Δt ≠ 0`, then
`edmdGenerator (edmdMatrix Ψ xs ys) Δt = L`. -/
theorem edmdGenerator_exact_of_invariant_subspace [Fintype M] [Fintype N] [DecidableEq N]
    {Ψ : X → N → ℝ} {xs ys : M → X} {K L : Matrix N N ℝ} {Δt : ℝ}
    (hinv : ∀ m : M, Ψ (ys m) = Kᵀ *ᵥ Ψ (xs m))
    (hG : IsUnit (edmdG Ψ xs)) (hK : K = 1 + Δt • L) (hΔt : Δt ≠ 0) :
    edmdGenerator (edmdMatrix Ψ xs ys) Δt = L := by
  rw [edmdMatrix_exact_of_invariant_subspace hinv hG, edmdGenerator_def, hK, add_sub_cancel_left,
    smul_smul, inv_mul_cancel₀ hΔt, one_smul]

end EDMDGenerator

/-! ### 2. KPI cost least-squares regression and policy iteration steps -/

section KPICostTarget

variable {X M : Type*}

/-- The stage-cost regression right-hand side vector in `EuclideanSpace ℝ M` whose `m`-th entry is
`-q(x_m) - r * k(x_m) ^ 2 + γ ^ 2 * l(x_m) ^ 2`. -/
def costRegressionTarget (q k l : X → ℝ) (r γ : ℝ) (xs : M → X) : EuclideanSpace ℝ M :=
  WithLp.toLp 2 fun m ↦ -(q (xs m)) - r * (k (xs m)) ^ 2 + γ ^ 2 * (l (xs m)) ^ 2

/-- Definitional formula for `Papers.arxiv_2204_10987.costRegressionTarget`. -/
theorem costRegressionTarget_def (q k l : X → ℝ) (r γ : ℝ) (xs : M → X) :
    costRegressionTarget q k l r γ xs =
      WithLp.toLp 2 fun m ↦ -(q (xs m)) - r * (k (xs m)) ^ 2 + γ ^ 2 * (l (xs m)) ^ 2 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2204_10987.costRegressionTarget`. -/
@[simp, grind =]
theorem costRegressionTarget_apply (q k l : X → ℝ) (r γ : ℝ) (xs : M → X) (m : M) :
    costRegressionTarget q k l r γ xs m =
      -(q (xs m)) - r * (k (xs m)) ^ 2 + γ ^ 2 * (l (xs m)) ^ 2 := by rfl

end KPICostTarget

section KPICostRegression

variable {X M N : Type*} [Fintype M] [Fintype N]

/-- The Moore–Penrose least-squares cost coefficient vector
`b = Ψ_X⁺ (-q̄ - r k̄ + γ² l̄) : EuclideanSpace ℝ N`. -/
noncomputable def kpiCostCoeff (Ψ : X → N → ℝ) (q k l : X → ℝ) (r γ : ℝ)
    (xs : M → X) : EuclideanSpace ℝ N :=
  WithLp.toLp 2 ((liftedMatrix Ψ xs).pinv *ᵥ (costRegressionTarget q k l r γ xs).ofLp)

/-- Definitional formula for `Papers.arxiv_2204_10987.kpiCostCoeff`. -/
theorem kpiCostCoeff_def (Ψ : X → N → ℝ) (q k l : X → ℝ) (r γ : ℝ) (xs : M → X) :
    kpiCostCoeff Ψ q k l r γ xs =
      WithLp.toLp 2 ((liftedMatrix Ψ xs).pinv *ᵥ (costRegressionTarget q k l r γ xs).ofLp) := by
  rfl

/-- When `M` has decidable equality, `kpiCostCoeff` coincides with `(liftedMatrix Ψ xs).pinv`
applied via `Matrix.toEuclideanLin` to `costRegressionTarget`. -/
theorem kpiCostCoeff_eq_toEuclideanLin [DecidableEq M] (Ψ : X → N → ℝ) (q k l : X → ℝ)
    (r γ : ℝ) (xs : M → X) :
    kpiCostCoeff Ψ q k l r γ xs =
      (liftedMatrix Ψ xs).pinv.toEuclideanLin (costRegressionTarget q k l r γ xs) := by rfl

/-- `kpiCostCoeff Ψ q k l r γ xs` is a Euclidean least-squares minimizer of the KPI cost
regression objective `‖liftedMatrix Ψ xs * b - costRegressionTarget q k l r γ xs‖₂`. -/
theorem kpiCostCoeff_isLeastSquaresSol [DecidableEq N]
    (Ψ : X → N → ℝ) (q k l : X → ℝ) (r γ : ℝ) (xs : M → X) :
    (liftedMatrix Ψ xs).IsLeastSquaresSol (costRegressionTarget q k l r γ xs)
      (kpiCostCoeff Ψ q k l r γ xs) := by
  classical
  rw [kpiCostCoeff_eq_toEuclideanLin]
  exact Matrix.isLeastSquaresSol_pinv (liftedMatrix Ψ xs) (costRegressionTarget q k l r γ xs)

/-- **Minimum-norm uniqueness of `kpiCostCoeff`.** `kpiCostCoeff Ψ q k l r γ xs` is the unique
Euclidean least-squares minimizer of minimal `ℓ²` norm for the KPI cost regression problem. -/
theorem kpiCostCoeff_min_norm [DecidableEq N] (Ψ : X → N → ℝ) (q k l : X → ℝ) (r γ : ℝ)
    (xs : M → X) :
    ∃! b : EuclideanSpace ℝ N,
      (liftedMatrix Ψ xs).IsLeastSquaresSol (costRegressionTarget q k l r γ xs) b ∧
        ∀ y : EuclideanSpace ℝ N,
          (liftedMatrix Ψ xs).IsLeastSquaresSol (costRegressionTarget q k l r γ xs) y →
            ‖b‖ ≤ ‖y‖ :=
  Matrix.existsUnique_isLeastSquaresSol_norm_eq (liftedMatrix Ψ xs)
    (costRegressionTarget q k l r γ xs)

/-- When the lifted snapshot matrix `liftedMatrix Ψ xs` has full column rank (injective `mulVec`),
`kpiCostCoeff Ψ q k l r γ xs` is the unique Euclidean least-squares minimizer. -/
theorem kpiCostCoeff_unique_of_mulVec_injective [DecidableEq N] {Ψ : X → N → ℝ}
    {q k l : X → ℝ} {r γ : ℝ} {xs : M → X}
    (hinj : Function.Injective (liftedMatrix Ψ xs).mulVec) :
    ∃! b : EuclideanSpace ℝ N,
      (liftedMatrix Ψ xs).IsLeastSquaresSol (costRegressionTarget q k l r γ xs) b := by
  refine ⟨kpiCostCoeff Ψ q k l r γ xs, kpiCostCoeff_isLeastSquaresSol Ψ q k l r γ xs, ?_⟩
  intro b hb
  have h1 := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp hb
  have h2 := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp
    (kpiCostCoeff_isLeastSquaresSol Ψ q k l r γ xs)
  have hgram : IsUnit ((liftedMatrix Ψ xs)ᴴ * liftedMatrix Ψ xs) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (liftedMatrix Ψ xs)).mpr hinj
  have hgram_inj : Function.Injective ((liftedMatrix Ψ xs)ᴴ * liftedMatrix Ψ xs).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hgram
  exact WithLp.ofLp_injective 2 (hgram_inj (h1.trans h2.symm))

/-- **Exact KPI cost recovery.** If the stage cost equals `∑ j, b j * Ψ (xs m) j` at every
snapshot `xs m` and `liftedMatrix Ψ xs` has injective `mulVec`, then the recovered coefficient
vector satisfies `(kpiCostCoeff Ψ q k l r γ xs).ofLp = b`. -/
theorem kpiCostCoeff_exact_of_in_span {Ψ : X → N → ℝ} {q k l : X → ℝ}
    {r γ : ℝ} {xs : M → X} {b : N → ℝ}
    (hspan : ∀ m : M,
      -(q (xs m)) - r * (k (xs m)) ^ 2 + γ ^ 2 * (l (xs m)) ^ 2 = ∑ j : N, b j * Ψ (xs m) j)
    (hinj : Function.Injective (liftedMatrix Ψ xs).mulVec) :
    (kpiCostCoeff Ψ q k l r γ xs).ofLp = b := by
  classical
  have htarget : (liftedMatrix Ψ xs).toEuclideanLin (WithLp.toLp 2 b) =
      costRegressionTarget q k l r γ xs := by
    apply WithLp.ofLp_injective 2
    ext m
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      liftedMatrix_apply, costRegressionTarget_apply, mul_comm] using (hspan m).symm
  have hb_sol : (liftedMatrix Ψ xs).IsLeastSquaresSol (costRegressionTarget q k l r γ xs)
      (WithLp.toLp 2 b) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq htarget
  obtain ⟨c, _, huniq⟩ := kpiCostCoeff_unique_of_mulVec_injective (q := q) (k := k) (l := l)
    (r := r) (γ := γ) hinj
  have heq : kpiCostCoeff Ψ q k l r γ xs = WithLp.toLp 2 b :=
    (huniq _ (kpiCostCoeff_isLeastSquaresSol Ψ q k l r γ xs)).trans (huniq _ hb_sol).symm
  exact congrArg WithLp.ofLp heq

end KPICostRegression

/-! ### 3. Linear value-function approximation, KPI policy updates, and Galerkin recovery -/

section BasisApproxAndLinearStep

variable {X N : Type*} [Fintype N]

/-- Finite-dimensional linear value-function approximation `V(x) = v ⬝ᵥ Ψ(x)` in the basis `Ψ`. -/
def basisApprox (Ψ : X → N → ℝ) (v : N → ℝ) (x : X) : ℝ :=
  v ⬝ᵥ Ψ x

/-- Definitional formula for `Papers.arxiv_2204_10987.basisApprox`. -/
theorem basisApprox_def (Ψ : X → N → ℝ) (v : N → ℝ) (x : X) :
    basisApprox Ψ v x = v ⬝ᵥ Ψ x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.basisApprox`. -/
@[simp, grind =]
theorem basisApprox_apply (Ψ : X → N → ℝ) (v : N → ℝ) (x : X) :
    basisApprox Ψ v x = v ⬝ᵥ Ψ x := by rfl

/-- The finite-dimensional linear policy-evaluation step `L *ᵥ v = b` of Koopman Policy
Iteration. -/
def IsKPILinearStep (L : Matrix N N ℝ) (b v : N → ℝ) : Prop :=
  L *ᵥ v = b

/-- Definitional equivalence for `Papers.arxiv_2204_10987.IsKPILinearStep`. -/
theorem isKPILinearStep_def (L : Matrix N N ℝ) (b v : N → ℝ) :
    IsKPILinearStep L b v ↔ L *ᵥ v = b := by rfl

/-- Simplification characterization of `Papers.arxiv_2204_10987.IsKPILinearStep`. -/
@[simp, grind =]
theorem isKPILinearStep_iff {L : Matrix N N ℝ} {b v : N → ℝ} :
    IsKPILinearStep L b v ↔ L *ᵥ v = b := by rfl

/-- When the finite-dimensional Koopman generator matrix `L` is invertible, the linear KPI step
`L *ᵥ v = b` admits the unique solution `v = L⁻¹ *ᵥ b`. -/
theorem existsUnique_isKPILinearStep_of_isUnit [DecidableEq N] {L : Matrix N N ℝ} (hL : IsUnit L)
    (b : N → ℝ) :
    ∃! v : N → ℝ, IsKPILinearStep L b v := by
  have hdet : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL
  refine ⟨L⁻¹ *ᵥ b, ?_, fun v hv ↦ ?_⟩
  · change L *ᵥ (L⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv L hdet, Matrix.one_mulVec]
  · calc v = (L⁻¹ * L) *ᵥ v := by rw [Matrix.nonsing_inv_mul L hdet, Matrix.one_mulVec]
      _ = L⁻¹ *ᵥ (L *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = L⁻¹ *ᵥ b := by rw [isKPILinearStep_iff.mp hv]

end BasisApproxAndLinearStep

section KPIPolicyUpdates

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype N]

/-- Linearity of the gradient of a finite basis expansion `basisApprox Ψ v`: if each basis
observable `y ↦ Ψ y j` is differentiable at `x`, then
`gradient (basisApprox Ψ v) x = ∑ j, v j • gradient (fun y ↦ Ψ y j) x`. -/
theorem gradient_basisApprox {Ψ : E → N → ℝ} (v : N → ℝ) {x : E}
    (hdiff : ∀ j : N, DifferentiableAt ℝ (fun y ↦ Ψ y j) x) :
    gradient (basisApprox Ψ v) x = ∑ j : N, v j • gradient (fun y ↦ Ψ y j) x := by
  have hhas : HasFDerivAt (fun y ↦ ∑ j : N, v j * Ψ y j)
      (∑ j : N, v j • fderiv ℝ (fun y ↦ Ψ y j) x) x :=
    HasFDerivAt.fun_sum fun j _ ↦ ((hdiff j).hasFDerivAt).const_smul (v j)
  have hfun : (fun y ↦ ∑ j : N, v j * Ψ y j) = basisApprox Ψ v := rfl
  rw [hfun] at hhas
  have hgrad : HasGradientAt (basisApprox Ψ v) (∑ j : N, v j • gradient (fun y ↦ Ψ y j) x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : (InnerProductSpace.toDual ℝ E) (∑ j : N, v j • gradient (fun y ↦ Ψ y j) x) =
        ∑ j : N, v j • fderiv ℝ (fun y ↦ Ψ y j) x := by
      simp [map_sum, map_smul, toDual_gradient]
    rw [hdual]
    exact hhas
  exact hgrad.gradient

/-- KPI control policy update
`k'(x) = -(1 / 2) * r⁻¹ * ⟪g(x), ∇ (basisApprox Ψ v)(x)⟫_ℝ`. -/
noncomputable def kpiControlUpdate (r : ℝ) (g : E → E) (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) : ℝ :=
  -(1 / 2 : ℝ) * r⁻¹ * ⟪g x, gradient (basisApprox Ψ v) x⟫_ℝ

/-- Definitional formula for `Papers.arxiv_2204_10987.kpiControlUpdate`. -/
theorem kpiControlUpdate_def (r : ℝ) (g : E → E) (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    kpiControlUpdate r g Ψ v x = -(1 / 2 : ℝ) * r⁻¹ * ⟪g x, gradient (basisApprox Ψ v) x⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.kpiControlUpdate`. -/
@[simp, grind =]
theorem kpiControlUpdate_apply (r : ℝ) (g : E → E) (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    kpiControlUpdate r g Ψ v x = -(1 / 2 : ℝ) * r⁻¹ * ⟪g x, gradient (basisApprox Ψ v) x⟫_ℝ := by
  rfl

/-- Expansion of `kpiControlUpdate` as a weighted sum over basis directional derivatives. -/
theorem kpiControlUpdate_eq_sum {Ψ : E → N → ℝ} (r : ℝ) (g : E → E) (v : N → ℝ) {x : E}
    (hdiff : ∀ j : N, DifferentiableAt ℝ (fun y ↦ Ψ y j) x) :
    kpiControlUpdate r g Ψ v x =
      -(1 / 2 : ℝ) * r⁻¹ * ∑ j : N, v j * ⟪g x, gradient (fun y ↦ Ψ y j) x⟫_ℝ := by
  rw [kpiControlUpdate_def, gradient_basisApprox v hdiff, inner_sum]
  simp [inner_smul_right]

/-- KPI adversarial policy update
`l'(x) = (1 / (2 * γ ^ 2)) * ⟪h(x), ∇ (basisApprox Ψ v)(x)⟫_ℝ`. -/
noncomputable def kpiAdversaryUpdate (γ : ℝ) (h : E → E) (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    ℝ :=
  (1 / (2 * γ ^ 2)) * ⟪h x, gradient (basisApprox Ψ v) x⟫_ℝ

/-- Definitional formula for `Papers.arxiv_2204_10987.kpiAdversaryUpdate`. -/
theorem kpiAdversaryUpdate_def (γ : ℝ) (h : E → E) (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    kpiAdversaryUpdate γ h Ψ v x = (1 / (2 * γ ^ 2)) * ⟪h x, gradient (basisApprox Ψ v) x⟫_ℝ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2204_10987.kpiAdversaryUpdate`. -/
@[simp, grind =]
theorem kpiAdversaryUpdate_apply (γ : ℝ) (h : E → E) (Ψ : E → N → ℝ) (v : N → ℝ) (x : E) :
    kpiAdversaryUpdate γ h Ψ v x = (1 / (2 * γ ^ 2)) * ⟪h x, gradient (basisApprox Ψ v) x⟫_ℝ := by
  rfl

/-- Expansion of `kpiAdversaryUpdate` as a weighted sum over basis directional derivatives. -/
theorem kpiAdversaryUpdate_eq_sum {Ψ : E → N → ℝ} (γ : ℝ) (h : E → E) (v : N → ℝ) {x : E}
    (hdiff : ∀ j : N, DifferentiableAt ℝ (fun y ↦ Ψ y j) x) :
    kpiAdversaryUpdate γ h Ψ v x =
      (1 / (2 * γ ^ 2)) * ∑ j : N, v j * ⟪h x, gradient (fun y ↦ Ψ y j) x⟫_ℝ := by
  rw [kpiAdversaryUpdate_def, gradient_basisApprox v hdiff, inner_sum]
  simp [inner_smul_right]

/-- **Exact Galerkin recovery of the policy-evaluation PDE.** If `L` represents the exact
infinitesimal Koopman generator of `f_c` on `basisApprox Ψ v`, `IsKPILinearStep L b v` holds, and
`b ⬝ᵥ Ψ x` matches the closed-loop running cost `-q x - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2`
everywhere, then `V := basisApprox Ψ v` satisfies the exact policy-evaluation PDE
`⟪f_c x, gradient V x⟫_ℝ = -q x - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2` at every state `x : E`. -/
theorem kpi_exact_galerkin_recovery {f_c : E → E} {Ψ : E → N → ℝ} {L : Matrix N N ℝ}
    {b v : N → ℝ} {q k l : E → ℝ} {r γ : ℝ}
    (hgen : ∀ x : E, ⟪f_c x, gradient (basisApprox Ψ v) x⟫_ℝ = (L *ᵥ v) ⬝ᵥ Ψ x)
    (hstep : IsKPILinearStep L b v)
    (hcost : ∀ x : E, b ⬝ᵥ Ψ x = -(q x) - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2) :
    ∀ x : E,
      ⟪f_c x, gradient (basisApprox Ψ v) x⟫_ℝ = -(q x) - r * (k x) ^ 2 + γ ^ 2 * (l x) ^ 2 := by
  intro x
  rw [hgen x, isKPILinearStep_iff.mp hstep, hcost x]

end KPIPolicyUpdates

/-! ### 4. Concrete `Fin 2` exact-recovery witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness for exact EDMD Koopman and generator recovery on the 2D diagonal
linear dynamics `x ↦ diag(1 - Δt, 1 - 2 Δt) x` with coordinate basis `Ψ x = x`, time step
`Δt = 1 / 2`, and standard-basis snapshots `e₀, e₁`: `edmdG` is invertible, `edmdMatrix` recovers
`K = diag(1 / 2, 0)`, and `edmdGenerator` recovers `L = diag(-1, -2)`. -/
theorem edmd_exact_recovery_fin_two :
    let Ψ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    let xs : Fin 2 → (Fin 2 → ℝ) := ![![(1 : ℝ), 0], ![0, 1]]
    let ys : Fin 2 → (Fin 2 → ℝ) := ![![(1 / 2 : ℝ), 0], ![0, 0]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -2]]
    let Δt : ℝ := 1 / 2
    IsUnit (edmdG Ψ xs) ∧
      edmdMatrix Ψ xs ys = K ∧
      edmdGenerator (edmdMatrix Ψ xs ys) Δt = L := by
  intro Ψ xs ys K L Δt
  have hlifted : liftedMatrix Ψ xs = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ψ, xs, liftedMatrix_apply]
  have hGeq : edmdG Ψ xs = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [edmdG_eq_lifted_transpose_mul, hlifted, Matrix.transpose_one, Matrix.one_mul]
    norm_num
  have hGunit : IsUnit (edmdG Ψ xs) := by
    rw [hGeq, Matrix.isUnit_iff_isUnit_det]
    simp
  have hinv : ∀ m : Fin 2, Ψ (ys m) = Kᵀ *ᵥ Ψ (xs m) := by
    intro m
    ext j
    fin_cases m <;> fin_cases j <;>
      simp [Ψ, xs, ys, K, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hKeq : K = 1 + Δt • L := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [K, L, Δt]
  have hΔt : Δt ≠ 0 := by norm_num [Δt]
  exact ⟨hGunit, edmdMatrix_exact_of_invariant_subspace hinv hGunit,
    edmdGenerator_exact_of_invariant_subspace hinv hGunit hKeq hΔt⟩

/-- Concrete `Fin 2` witness for exact KPI cost least-squares regression: for coordinate basis
`Ψ x = x`, snapshots `e₀, e₁`, state cost `q x = 2 x₀ + 3 x₁`, zero policies `k = l = 0`, and
weights `r = 1`, `γ = 2`, the Moore–Penrose coefficient vector `kpiCostCoeff` recovers `(-2, -3)`
exactly. -/
theorem kpiCostCoeff_exact_recovery_fin_two :
    let Ψ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ x
    let xs : Fin 2 → (Fin 2 → ℝ) := ![![(1 : ℝ), 0], ![0, 1]]
    let q : (Fin 2 → ℝ) → ℝ := fun x ↦ 2 * x 0 + 3 * x 1
    let k : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let l : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    (kpiCostCoeff Ψ q k l 1 2 xs).ofLp = ![(-2 : ℝ), -3] := by
  intro Ψ xs q k l
  have hlifted : liftedMatrix Ψ xs = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ψ, xs, liftedMatrix_apply]
  have hinj : Function.Injective (liftedMatrix Ψ xs).mulVec := by
    rw [hlifted]
    intro u v huv
    simpa using huv
  refine kpiCostCoeff_exact_of_in_span ?_ hinj
  intro m
  fin_cases m <;> norm_num [Ψ, xs, q, k, l, Fin.sum_univ_two]

end Witnesses

end Papers.arxiv_2204_10987
